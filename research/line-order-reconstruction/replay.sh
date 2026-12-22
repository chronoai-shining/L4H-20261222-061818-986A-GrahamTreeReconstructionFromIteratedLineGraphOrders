#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: %s /path/to/pinned/lean/environment\n' "$0" >&2
  exit 2
fi
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(cd -- "$source_dir/../.." && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
cd -- "$1"

test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake env lean --version | grep -F 'version 4.35.0,'
cp "$repo_dir/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$source_dir/StarReconstruction.lean" "$build_dir/"
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$build_dir" --trust=0 -DwarningAsError=true \
  -o "$build_dir/Target.olean" "$build_dir/Target.lean"
lake env lean --root="$build_dir" --trust=0 -DwarningAsError=true "$build_dir/StarReconstruction.lean"
