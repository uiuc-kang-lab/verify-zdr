#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
source_tree=${1:?usage: prepare.sh NEW_DIRECTORY}
"$here/../direct-kv/prepare.sh" "$source_tree"
git -C "$source_tree" apply --index "$here/clear-head.patch"
test "$(git -C "$source_tree" write-tree)" = 4e22df1331d193623c090ffdf7d45b6205e1f36e
