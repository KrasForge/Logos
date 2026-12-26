# syntax=docker/dockerfile:1
# Logos with every solver inside: it needs no network, neither to start nor to prove.
FROM python:3.12-slim@sha256:d348349087e79cfc52b4a3eda389c62ff9cee8f71f01cafb9e0f4e3e7eb70c14 AS base
RUN apt-get update \
 && apt-get install -y --no-install-recommends bubblewrap openjdk-21-jre-headless libffi8 libgomp1 libncurses6 libsqlite3-0 zlib1g zstd binutils \
 && rm -rf /var/lib/apt/lists/*
ENV PYTHONDONTWRITEBYTECODE=1 LOGOS_TOOLCHAIN=/opt/logos/toolchain

# Each download is checked against the digest in toolchain.lock.json.
FROM base AS toolchain-raw
COPY toolchain.lock.json /build/
COPY src/logos/toolchain.py src/logos/contracts.py src/logos/__init__.py /build/src/logos/
COPY schemas /build/schemas
RUN pip install --no-cache-dir "jsonschema>=4.23,<5" \
 && cd /build && PYTHONPATH=src python -c "from logos import toolchain; toolchain.install()"

# LOGOS-010: pre-built Lean Mathlib .olean caches fetched via Lake cache and packaged without Lake/git/sources.
# Pass --build-arg INCLUDE_MATHLIB=0 for a slim image without Mathlib.
FROM toolchain-raw AS mathlib
ARG INCLUDE_MATHLIB=1
ARG MATHLIB_REF=v4.37.1
RUN mkdir -p /opt/logos/mathlib/lib/lean \
 && if [ "$INCLUDE_MATHLIB" = "1" ]; then \
      apt-get update \
      && apt-get install -y --no-install-recommends ca-certificates curl git \
      && rm -rf /var/lib/apt/lists/* \
      && LEAN_BIN="$(dirname "$(ls "$LOGOS_TOOLCHAIN"/lean-*/lean-*-linux/bin/lean)")" \
      && export PATH="$LEAN_BIN:$PATH" \
      && mkdir -p /tmp/mathlib-cache && cd /tmp/mathlib-cache \
      && printf 'name = "logos_mathlib_cache"\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "%s"\n' "$MATHLIB_REF" > lakefile.toml \
      && lake update mathlib \
      && lake exe cache get \
      && for dir in .lake/packages/*/build/lib/lean .lake/build/lib/lean; do \
           if [ -d "$dir" ]; then \
             (cd "$dir" && find . -type f \( -name '*.olean' -o -name '*.olean.private' -o -name '*.olean.server' \) -exec cp --parents {} /opt/logos/mathlib/lib/lean/ \;); \
           fi; \
         done \
      && rm -rf /tmp/mathlib-cache; \
    fi

FROM toolchain-raw AS toolchain
COPY --from=mathlib /opt/logos/mathlib "$LOGOS_TOOLCHAIN"/mathlib
# Lean checks proofs here and compiles nothing: without its C compiler, linker, static libraries, build tool and sources.
RUN cd "$LOGOS_TOOLCHAIN"/lean-*/lean-*-linux \
 && find . -name '*.a' -delete \
 && find bin -type f ! -name lean ! -name leanchecker -delete && find bin -xtype l -delete \
 && rm -rf src share include lib/lean/Lake lib/lean/Lake.* lib/libclang* lib/libLLVM* lib/clang lib/glibc \
 && find lib -name '*.ilean' -delete \
 && rm -f "$LOGOS_TOOLCHAIN"/souffle-*/*.tar.* "$LOGOS_TOOLCHAIN"/souffle-*/debian-binary \
 && bin/lean --version && "$LOGOS_TOOLCHAIN"/souffle-*/usr/bin/souffle --version

FROM base AS app
COPY --from=ghcr.io/astral-sh/uv:0.11.30 /uv /usr/local/bin/uv
WORKDIR /opt/logos
COPY pyproject.toml uv.lock README.md toolchain.lock.json ./
COPY schemas schemas
COPY packs packs
COPY src src
ENV UV_COMPILE_BYTECODE=1 UV_LINK_MODE=copy UV_PYTHON_DOWNLOADS=never
RUN uv sync --frozen --no-editable --extra server --no-cache

# ADR-0021 Plane 1 (LOGOS-222/223): AOT-compile canonical Souffle 2.5 rule packs when g++ is available
# and bind pinned solver binary SHA-256 digests under hermetic --unshare-net Bubblewrap.
FROM app AS packs-aot
RUN --mount=type=bind,from=toolchain,source=/opt/logos/toolchain,target=/opt/logos/toolchain \
    mkdir -p /opt/logos/packs-aot \
 && SOUFFLE_BIN="$(ls "$LOGOS_TOOLCHAIN"/souffle-*/usr/bin/souffle | head -n 1)" \
 && if command -v g++ >/dev/null 2>&1 && [ -x "$SOUFFLE_BIN" ]; then \
      for pack in packs/*.dl; do \
        base="$(basename "$pack" .dl)"; \
        "$SOUFFLE_BIN" --no-preprocessor -o "/opt/logos/packs-aot/$base" "$pack" || true; \
      done; \
    fi

# Runs every proof once. The receipts of those that read another repository's files are kept, because the pod has no
# checkout of it: they speak about the files whose digests they name, and a caller with other files learns that they are stale.
FROM app AS receipts
COPY models models
COPY tests/fixtures/upstream /upstream
ENV LOGOS_ROOT=/opt/logos
# 1: a proof is refuted, which its receipt says and which no gate accepts. A proof without an answer is a broken build.
# The solvers are mounted, not copied: they take 3 GB, and a runner of GitHub has little room.
RUN --mount=type=bind,from=toolchain,source=/opt/logos/toolchain,target=/opt/logos/toolchain \
    .venv/bin/logos check --all --jobs 4 --upstream Oikos=/upstream/Oikos --upstream Modulo=/upstream/Modulo --receipts receipts || test $? -eq 1; \
    test "$(ls receipts | wc -l)" -eq "$(ls models/*/*.tla models/*/*.lean models/*/*.py | wc -l)" && ! grep -l UNKNOWN_OR_TIMEOUT receipts/*

FROM app AS runtime
RUN rm /usr/local/bin/uv && apt-get purge -y --auto-remove binutils zstd >/dev/null
COPY --from=toolchain /opt/logos/toolchain toolchain
COPY --from=packs-aot /opt/logos/packs-aot packs-aot
COPY models models
COPY --from=receipts /opt/logos/receipts receipts
ENV PATH=/opt/logos/.venv/bin:$PATH LOGOS_ROOT=/opt/logos LOGOS_RECEIPTS=/opt/logos/receipts LOGOS_PACKS_AOT=/opt/logos/packs-aot LOGOS_MATHLIB=/opt/logos/toolchain/mathlib/lib/lean HOME=/tmp
RUN useradd --uid 1000 --no-create-home logos
USER 1000:1000
WORKDIR /tmp
EXPOSE 8300
CMD ["logos", "serve", "--http"]

# scripts/offline.sh: every model, and every way it is known to break, without a network.
FROM app AS test-packages
RUN uv sync --frozen --no-editable --all-extras --no-cache

FROM runtime AS test
COPY --from=test-packages /opt/logos/.venv /opt/logos/.venv
COPY pyproject.toml /opt/logos/
COPY tests /opt/logos/tests
WORKDIR /opt/logos

FROM runtime
