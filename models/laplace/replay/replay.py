"""Runs a fault transcript of SuperblockRecovery against the snapshot store of a Laplace checkout.

    python models/laplace/replay/replay.py transcript.json path/to/Laplace [--no-barrier]

With --no-barrier the store's flushes do nothing. Exit code 1 when the real code loses the checkpoint as the model
says, 0 when it does not, 2 when they do not fit.
"""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

OPERATIONS = {"Begin": "begin", "Clear": "clear", "WriteData": "write", "WriteHeader": "write", "WriteSuper": "write", "FlushSlot": "barrier",
              "Quiesce": "quiesce", "Evict": "evict", "PowerCut": "power_cut", "Reboot": "reboot"}


def schedule(transcript):
    schema = transcript.get("schema")
    if schema == "laplace.fault-transcript-v1":
        events = transcript.get("scenario", {}).get("events", [])
    elif schema == "fault-transcript-v1":
        events = transcript.get("events", [])
    else:
        raise SystemExit("this replays only transcripts of SuperblockRecovery")
    if transcript.get("source", {}).get("model") != "SuperblockRecovery":
        raise SystemExit("this replays only transcripts of SuperblockRecovery")
    lines = []
    for event in events:
        op = OPERATIONS[event["op"]]
        target = "-"
        if op in ("write", "evict"):
            (target,) = event["changes"]["cache"]
        if op == "power_cut":
            lines += [f"tear {sector}\n" for sector in event["changes"].get("disk", {})]
        lines.append(f"{op} {target}\n")
    return "".join(lines)


def replay(transcript, laplace, barrier=True):
    with tempfile.TemporaryDirectory() as directory:
        program = Path(directory) / "replay"
        subprocess.run([shutil.which("cc") or "gcc", "-w", *([] if barrier else ["-DNO_BARRIER"]), "-o", program, "-I", Path(laplace) / "include", "-I", Path(laplace) / "kernel",
                        Path(__file__).with_name("replay.c")], check=True)
        return subprocess.run([program], input=schedule(transcript), capture_output=True, text=True, timeout=30)


if __name__ == "__main__":
    done = replay(json.loads(Path(sys.argv[1]).read_text()), sys.argv[2], "--no-barrier" not in sys.argv[3:])
    print(done.stdout, end="")
    sys.exit(done.returncode)
