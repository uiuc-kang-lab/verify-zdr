#!/usr/bin/env bash
# Build the cover admission classifier at a reproducible path and verify its source.
set -euo pipefail
root=$(git rev-parse --show-toplevel)
dest=$(realpath -m "$1")
mkdir -p "$dest"
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
    -v "$root:/work:ro" -v "$dest:/out" -w /work "$image" bash -ec '
        source scripts/env.sh
        "$ZDR_VERUS" --no-cheating --edition=2021 --compile -C opt-level=3 -C strip=debuginfo \
            -C target-feature=+crt-static -C panic=abort --crate-name v3_owner_admission \
            proof/v3-oblivious-inference/owner_admission_main.rs -o /out/v3-owner-admission'
sha256sum "$dest/v3-owner-admission"
python3 -B "$root/proof/v3-oblivious-inference/check_owner_admission.py" "$dest/v3-owner-admission"
