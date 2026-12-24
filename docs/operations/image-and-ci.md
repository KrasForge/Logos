---
type: "operations"
title: "Image and CI"
description: "How the container image is built with all solvers and stored receipts, how it is tested offline, and what CI runs."
tags: ["docker", "image", "ci", "offline"]
verified:
  - by: openwiki/0.11.0
    at: 2026-12-23T23:37:38.757Z
sources:
  - id: openwiki-source-164e2da859b5277df81c7d94
    resource: repo://.github/workflows/ci.yml
  - id: openwiki-source-6f5d0d2ce650448ea4bb2ac4
    resource: repo://.github/workflows/image.yml
  - id: openwiki-source-bb1ebe868e35e9e500714501
    resource: repo://Dockerfile
  - id: openwiki-source-fd111cf6a35b4577a91d12f8
    resource: repo://scripts/offline.sh
generated: { by: "claude-code", at: "2026-12-23T23:37:38.757Z" }
---

# Image and CI

## The image

The image holds Logos with every solver. It needs no network, neither to start nor to prove. It runs
`logos serve --http` as user 1000 on port 8300.

The `Dockerfile` has these stages:

1. `toolchain` downloads and verifies the solvers and removes what checking does not need. Lean, for example, loses its
   compiler and linker.
2. `app` installs the package with the extra `server` from `uv.lock`.
3. `receipts` runs every proof once, with the copies in `tests/fixtures/upstream` as Oikos and Modulo.
4. `runtime` is what ships: the package, the solvers, `models/` and the receipts.
5. `test` adds the development packages and the tests. It is not shipped.

### Why receipts are stored

The pod has no checkout of Oikos or Modulo, so the Z3 models cannot run there. Their receipts are made during the build
and name the digests of the files they are about. A caller whose files differ learns that the proof is stale. If the
fixtures are behind the upstream repository, a gate therefore stops, which is why they are refreshed with each rebind.

The build accepts exit code 1, because a refuted proof is a result that its receipt states and no gate accepts. A proof
without an answer breaks the build.

## The offline test

`scripts/offline.sh [IMAGE]` runs all models and sabotage tests in the image as the cluster would: no network, a read-only
file system, no capabilities. It also checks that the image starts and that there really is no network, and says whether
Bubblewrap works there. All of it has to finish within 90 seconds; `LOGOS_OFFLINE_SECONDS` changes that.

Docker's default profile stops Bubblewrap, so the script loosens seccomp, AppArmor and the masked `/proc` for these runs.
In the cluster, Oikos gives the pod a user namespace and a seccomp profile instead.

## Workflows

- `ci.yml` runs ruff, mypy and all tests on Python 3.11 and 3.14, the oldest and the newest that work. It enables user
  namespaces for Bubblewrap and caches the solvers by the lock file.
- `image.yml` calls the publish workflow of Oikos. It builds the image on pull requests with `scripts/offline.sh` as its
  test. On `main` the image is also pushed, signed and described with an SBOM. The cluster admits only images published
  that way.

A release reaches the cluster when Oikos pins the new digest; merging here deploys nothing.
