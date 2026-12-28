#!/usr/bin/env bash
# Use either Lake or an existing directory of built packages, read-only.
set -euo pipefail
case $# in
    0) packages= ;;
    1) packages=$(cd "$1" && pwd) ;;
    *) echo "usage: bash check.sh [directory-of-built-Lake-packages]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
modules=(AstraWilliams AstraWilliamsCorrection AstraWilliamsSieve
         AstraWilliamsFourier AstraWilliamsSwitch AstraNeighborCoupling
         WilliamsRows WilliamsTests WilliamsCongruences Prove2Me.Goals
         WilliamsResults WilliamsFrobenius WilliamsConditioning WilliamsMoments
         WilliamsPrefixes WilliamsReserve WilliamsLocal WilliamsLength
         WilliamsAlgebra WilliamsProgressions WilliamsCommon WilliamsLifts
         WilliamsReciprocal WilliamsCubics
         WilliamsAnalyticInputs WilliamsSmooth WilliamsSieveBound
         WilliamsWindows WilliamsProductGroup WilliamsKummer WilliamsNewPrime
         WilliamsAssemblyBridge WilliamsExactLength WilliamsFrobeniusClass
         WilliamsMainTheorems)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
if [[ -z $packages ]]; then
    lake build
    runner=(lake env)
else
    # Match the locked revisions, even if other packages share this cache.
    export LEAN_PATH=$build
    while read -r name rev; do
        pkg="$packages/$name"
        if [[ ! -d $pkg ]] || [[ $(git -C "$pkg" rev-parse HEAD) != "$rev" ]]; then
            printf 'Expected %s at %s in %s\n' "$name" "$rev" "$packages" >&2
            exit 1
        fi
        LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
    done < <(python3 -c 'import json; print("\n".join(p["name"]+" "+p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]))')
    runner=()
    mkdir -p "$build/Prove2Me"
    lean --version
    for module in "${modules[@]}"; do
        printf 'Checking %s\n' "$module"
        file=${module//./\/}
        lean --root=. -o "$build/$file.olean" "$file.lean"
    done
fi
"${runner[@]}" lean Audit.lean
for module in "${modules[@]}"; do
    LEAN_NUM_THREADS=1 "${runner[@]}" leanchecker -v "$module"
done
echo "Axiom audit and ${#modules[@]} kernel replays passed."
