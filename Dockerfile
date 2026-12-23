# syntax=docker/dockerfile:1
# Logos with every solver inside: it needs no network, neither to start nor to prove.
FROM python:3.12-slim@sha256:d348349087e79cfc52b4a3eda389c62ff9cee8f71f01cafb9e0f4e3e7eb70c14 AS base
RUN apt-get update \
 && apt-get install -y --no-install-recommends bubblewrap openjdk-21-jre-headless libffi8 libgomp1 libncurses6 libsqlite3-0 zlib1g zstd binutils \
 && rm -rf /var/lib/apt/lists/*
ENV PYTHONDONTWRITEBYTECODE=1 LOGOS_TOOLCHAIN=/opt/logos/toolchain

# Each download is checked against the digest in toolchain.lock.json.
FROM base AS toolchain
COPY toolchain.lock.json /build/
COPY src/logos/toolchain.py src/logos/contracts.py src/logos/__init__.py /build/src/logos/
COPY schemas /build/schemas
RUN pip install --no-cache-dir "jsonschema>=4.23,<5" \
 && cd /build && PYTHONPATH=src python -c "from logos import toolchain; toolchain.install()" \
 # Lean checks proofs here and compiles nothing: without its C compiler, linker, static libraries, build tool and sources.
 && cd "$LOGOS_TOOLCHAIN"/lean-*/lean-*-linux \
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
COPY src src
ENV UV_COMPILE_BYTECODE=1 UV_LINK_MODE=copy UV_PYTHON_DOWNLOADS=never
RUN uv sync --frozen --no-editable --extra server --no-cache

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
COPY models models
COPY --from=receipts /opt/logos/receipts receipts
ENV PATH=/opt/logos/.venv/bin:$PATH LOGOS_ROOT=/opt/logos LOGOS_RECEIPTS=/opt/logos/receipts HOME=/tmp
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
