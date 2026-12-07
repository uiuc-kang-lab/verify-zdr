#!/usr/bin/env bash
# Reconstruct the precise framed source and apply only the direct K/V candidate.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=${1:?usage: prepare.sh NEW_DIRECTORY}
mkdir -- "$work"
work=$(cd "$work" && pwd -P)
git -C "$root" archive 8fa4bc66f97e42e260d6318de1d5e1a1e2bdf611 | tar -x -C "$work"
git -C "$work" init -q
git -C "$work" apply "$root/experiments/static-sha256/candidate.patch"
git -C "$work" add .
test "$(git -C "$work" write-tree)" = 48c1006bb8de155e193e53126e508801519764df
git -C "$work" apply "$here/direct-publication.patch"
git -C "$work" add .
test "$(git -C "$work" write-tree)" = 49183ae8a4706b31a9d7a4dba6ebda34e6beef0b
ln -s "$root/.tools" "$work/.tools"
printf 'Reconstructed direct K/V candidate at %s\n' "$work"
