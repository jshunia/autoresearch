#!/bin/sh
# Fetch the RVM source tree used in the checked manuscript proofs.
set -eu
cd "$(dirname "$0")"
checkout=.lake/openai-math
revision=4eaee87548250b2682affda7d05d947c05554bae

if [ ! -d "$checkout/.git" ]; then
    git init -q "$checkout"
    git -C "$checkout" remote add origin https://github.com/openai/math.git
fi
git -C "$checkout" sparse-checkout set --no-cone '/LICENSE' '/lean/OAI/Analysis/VlasovMaxwell/'
if ! git -C "$checkout" cat-file -e "$revision^{commit}" 2>/dev/null; then
    git -C "$checkout" fetch --depth=1 --filter=blob:none origin "$revision"
fi
git -C "$checkout" checkout --quiet --detach "$revision"
git -C "$checkout" diff --quiet HEAD -- lean/OAI/Analysis/VlasovMaxwell
