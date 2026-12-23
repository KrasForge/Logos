#!/usr/bin/env bash
# LOGOS-010: every model and every way it is known to break, in the image, without a network and in time.
#   scripts/offline.sh [IMAGE]   builds the test stage; IMAGE is the shipped image, checked to start and to be closed.
set -euo pipefail
cd "$(dirname "$0")/.."
most=${LOGOS_OFFLINE_SECONDS:-90}
image=${1:-}
if [[ -z $image ]]; then image=logos:offline; docker build --quiet --tag "$image" . >/dev/null; fi
docker build --quiet --target test --tag logos:offline-test . >/dev/null
# As in the cluster: no network, no root, nothing writable but /tmp. Bubblewrap needs what Docker's default profile
# and masked /proc refuse; Oikos gives the pod a user namespace and a seccomp profile for that instead.
# shellcheck disable=SC2054 # the commas belong to --tmpfs
closed=(--rm --network=none --read-only --tmpfs /tmp:exec,size=4g --cap-drop ALL --security-opt no-new-privileges)
nested=(--security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined)

docker run "${closed[@]}" "$image" sh -ec '
  if python -c "import socket; socket.create_connection((\"1.1.1.1\", 53), 3)" 2>/dev/null; then echo "there is a network"; exit 1; fi
  logos toolchain status'
if docker run "${closed[@]}" "${nested[@]}" "$image" python -c 'import sys; from logos.runners import process; sys.exit(process.sandbox() != "bwrap")'; then
  echo "solvers run in Bubblewrap"
else
  echo "no Bubblewrap here: solvers run with resource limits only"
fi

start=$SECONDS
# Exit code 1: a proof is refuted. The tests know which one and why; anything above is a broken image.
docker run "${closed[@]}" "${nested[@]}" logos:offline-test sh -c '
  logos check --all --jobs 4 --upstream Oikos=tests/fixtures/upstream/Oikos --upstream Modulo=tests/fixtures/upstream/Modulo > /tmp/models.txt; code=$?
  cat /tmp/models.txt; test $code -le 1 || exit $code
  if grep UNKNOWN_OR_TIMEOUT /tmp/models.txt; then exit 3; fi
  python -m pytest -p no:cacheprovider -n 6 tests/sabotage'
took=$((SECONDS - start))
echo "models/ and tests/sabotage/ took $took s without a network (at most $most)"
((took < most))
