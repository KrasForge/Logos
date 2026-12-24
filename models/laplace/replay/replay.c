/* Replays a schedule of SuperblockRecovery against Laplace's own kernel/snapshot_store.c.
 *
 * The block device below is a drive with a write cache: what the store writes stays pending until the
 * schedule says that the drive put it on the platter or the store flushes, and a power cut loses the rest.
 * Input, a line per event: "begin", "clear", "write <sector>", "barrier", "quiesce", "evict <sector>", "tear <sector>",
 * "power_cut", "reboot". Sectors: superA, superB, header0, data0, header1, data1.
 * Built with -DNO_BARRIER the store's flushes do nothing, as before Laplace's #281. Exit code 0: the last durable checkpoint survived, 1: it did
 * not, 2: the store does not write what the schedule expects.
 */
#include <stdint.h>
#include <stdbool.h>

typedef __SIZE_TYPE__ size_t;
extern void *malloc(size_t);
extern void free(void *);
extern void *memcpy(void *, const void *, size_t);
extern void *memset(void *, int, size_t);
extern int strcmp(const char *, const char *);
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern void exit(int);

void *kmalloc(size_t size) { return malloc(size); }
void kfree(void *p) { free(p); }

#include "snapshot_store.h"
#include "snapshot_store.c"

#define SLOT_SECTORS 10
#define SECTORS (SNAPSHOT_SB_SECTORS + 2 * SLOT_SECTORS)
#define EVENTS 256

static uint8_t disk[SECTORS][512], cache[SECTORS][512];
static bool pending[SECTORS];
static char ops[EVENTS][16], targets[EVENTS][16];
static int count, at;
static uint64_t epoch, durable, newest; /* the newest durable commit: a checkpoint or a clear */
static bool clearing;
static snapshot_store_t store;

static const char *class_of(uint32_t sector) {
    static const char *names[] = {"header0", "data0", "header1", "data1"};
    if (sector < SNAPSHOT_SB_SECTORS) return sector ? "superB" : "superA";
    uint32_t slot = (sector - SNAPSHOT_SB_SECTORS) / SLOT_SECTORS, inside = (sector - SNAPSHOT_SB_SECTORS) % SLOT_SECTORS;
    return names[2 * slot + (inside ? 1 : 0)];
}

static int drive_read(void *d, uint32_t sector, uint32_t n, void *out) {
    (void)d;
    for (uint32_t i = 0; i < n; i++)
        memcpy((uint8_t *)out + 512 * i, pending[sector + i] ? cache[sector + i] : disk[sector + i], 512);
    return 0;
}

static void persist(const char *target) {
    for (uint32_t s = 0; s < SECTORS; s++)
        if (pending[s] && (!target || !strcmp(class_of(s), target))) {
            memcpy(disk[s], cache[s], 512);
            pending[s] = false;
        }
}

/* Half of the sector arrives before the power goes. */
static void tear(const char *target) {
    for (uint32_t s = 0; s < SECTORS; s++)
        if (pending[s] && !strcmp(class_of(s), target)) memcpy(disk[s], cache[s], 256);
}

int ab_store_barrier(fat_block_device_t *dev) {
    (void)dev;
#ifndef NO_BARRIER
    persist(0);
#endif
    return 0;
}

static fat_block_device_t drive;

static void finish_after_power_cut(void) {
    memset(pending, 0, sizeof pending);
    snapshot_reader_t reader;
    snapshot_store_init(&store, &drive, 0, SLOT_SECTORS);
    int rc = snapshot_store_load(&store, &reader);
    uint64_t found = rc == SNAPSHOT_OK ? reader.epoch : 0;
    printf("after the power cut: load returns %d, epoch %lu; epoch %lu was durable\n", rc, (unsigned long)found, (unsigned long)durable);
    if (at == count) exit(found >= durable && (!found || found >= newest) ? 0 : 1);
    durable = found;
}

static void begin(void);

/* Everything up to the next write by the store. */
static void drain(void) {
    while (at < count && strcmp(ops[at], "write")) {
        const char *op = ops[at], *target = targets[at];
        at++;
        if (!strcmp(op, "evict")) persist(target);
        else if (!strcmp(op, "tear")) tear(target);
        else if (!strcmp(op, "quiesce")) { persist(0); durable = clearing ? 0 : epoch; newest = epoch; }
        else if (!strcmp(op, "power_cut")) {
            finish_after_power_cut();
            if (at < count && !strcmp(ops[at], "reboot")) at++;
            begin();
        }
        /* A barrier in the schedule says nothing: the store flushes by itself, or it does not. */
        else if (!strcmp(op, "begin") || !strcmp(op, "clear")) { at--; return; }
    }
    if (at == count) { printf("the schedule ends without a power cut\n"); exit(2); }
}

static int drive_write(void *d, uint32_t sector, uint32_t n, const void *data) {
    (void)d;
    static const char *last = "";
    const char *name = class_of(sector);
    if (strcmp(name, last) || (at < count && !strcmp(ops[at], "write") && !strcmp(targets[at], name))) {
        if (at >= count || strcmp(ops[at], "write") || strcmp(targets[at], name)) {
            printf("the store writes %s, the schedule expects %s %s\n", name, at < count ? ops[at] : "nothing", at < count ? targets[at] : "");
            exit(2);
        }
        at++;
    }
    last = name;
    for (uint32_t i = 0; i < n; i++) {
        memcpy(cache[sector + i], (const uint8_t *)data + 512 * i, 512);
        pending[sector + i] = true;
    }
    if (sector < SNAPSHOT_SB_SECTORS || (sector - SNAPSHOT_SB_SECTORS) % SLOT_SECTORS != 1) drain(); /* the metadata sector is the first half of the data */
    return 0;
}

static void begin(void) {
    for (;;) {
        drain();
        clearing = !strcmp(ops[at], "clear");
        if (!clearing && strcmp(ops[at], "begin")) { printf("the schedule expects begin or clear, not %s\n", ops[at]); exit(2); }
        at++;
        epoch++;
        if (clearing) {
            durable = 0;
            drain(); /* what the schedule has before the one write of a clear */
            if (snapshot_store_clear(&store)) { printf("the store refuses to clear\n"); exit(2); }
            continue;
        }
        static uint8_t page[SNAPSHOT_PAGE_SIZE];
        memset(page, (int)epoch, sizeof page);
        snapshot_writer_t writer;
        if (snapshot_store_begin(&store, epoch, &writer) || snapshot_writer_add_page(&writer, 1, 0x400000, 0, page) || snapshot_store_commit(&writer)) {
            printf("the store refuses to write\n");
            exit(2);
        }
    }
}

int main(void) {
    while (count < EVENTS && scanf("%15s %15s", ops[count], targets[count]) == 2) count++;
    drive.read_sectors = drive_read;
    drive.write_sectors = drive_write;
    drive.sector_size = 512;
    drive.total_sectors = SECTORS;
    snapshot_store_init(&store, &drive, 0, SLOT_SECTORS);
    begin();
    return 2;
}
