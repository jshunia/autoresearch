"""Trace file-level imports in the pinned gln checkout. Uses Python only."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
ROOTS = {
    "codes": "GaussianModel.Foundations.Assembly.RiemannHypothesis",
    "rank_one": "GaussianModel.AllRanks.CuspForms.RankOne",
    "rank_two": "GaussianModel.RankTwo.Main",
    "tempered": "GaussianModel.Ramanujan.Main",
    "cusp_forms": "GaussianModel.AllRanks.CuspForms.Main",
    "shtukas": "GaussianModel.AllRanks.ModeratePlaces.Main",
    "series": "GaussianModel.AllRanks.GeneratingSeries.Main",
    "contradiction": "GaussianModel.AllRanks.HodgeSign.Main",
    "all_ranks": "GaussianModel.AllRanks.Main",
    "assembly": "Results.Clauses.LFunctions.GrandRiemannHypothesis.Assembly",
    "results": "Results.Main",
}
EXTERNAL = {"Mathlib", "Batteries", "Lean", "Std", "Init", "Aesop", "Qq"}
# This checkout uses one unindented import command per line.
IMPORT = re.compile(rb"^(?:(?:public|meta|private)[ \t]+)*import[ \t]+([^\n]+)", re.M)


def analyze(root, selection):
    @lru_cache(None)
    def read(module):
        if module.split(".")[0] in EXTERNAL:
            return (), 0, ""
        path = root / (module.replace(".", "/") + ".lean")
        data = path.read_bytes()
        names = []
        for line in IMPORT.findall(data):
            words = line.decode().split("--")[0].split()
            names.extend(name for name in words if name != "all")
        count = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        return names, count, sha256(data).hexdigest()

    def closure(name):
        seen, todo = set(), [name]
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            todo.extend(read(module)[0])
        return {m for m in seen if read(m)[2]}

    def report(files):
        # The digest is over the sorted SHA-256 manifest, paths included.
        digest = sha256()
        for m in sorted(files):
            path = m.replace(".", "/") + ".lean"
            line = read(m)[2] + "  " + path + "\n"
            if selection:
                print(line, end="")
            digest.update(line.encode())
        return digest.hexdigest()

    if selection:
        report(closure(ROOTS[selection]))
        return

    groups = {key: closure(module) for key, module in ROOTS.items()}
    print("root\tlocal files\tlines")
    for key, files in groups.items():
        print(key, len(files), sum(read(m)[1] for m in files), sep="\t")
    all_ranks = groups["all_ranks"]
    print("AllRanks.Main by directory")
    counts = Counter(".".join(m.split(".")[:2]) for m in all_ranks)
    for directory, count in sorted(counts.items()):
        print(directory, count, sep="\t")
    print("AllRanks.Main by direct import (disjoint counts)")
    direct = ["contradiction", "series", "shtukas"]
    if set(read(ROOTS["all_ranks"])[0]) != {ROOTS[key] for key in direct}:
        sys.exit("The direct imports of AllRanks.Main have changed.")
    counts = Counter("+".join(key for key in direct if m in groups[key]) or "root"
                     for m in all_ranks)
    for name, count in sorted(counts.items()):
        print(name, count, sep="\t")
    for left, right in [("all_ranks", "results"), ("rank_two", "tempered"),
                        ("rank_one", "all_ranks"), ("codes", "rank_one"),
                        ("tempered", "all_ranks"), ("all_ranks", "tempered")]:
        print(f"{left} outside {right}", len(groups[left] - groups[right]), sep="\t")
    print("SHA-256 of sorted manifests")
    for key in ["rank_one", "tempered", "all_ranks", "results"]:
        print(key, report(groups[key]), sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, default=HERE.parents[1],
                        help="path to the gln source directory")
    parser.add_argument("--manifest", choices=ROOTS, help="print only this root's checksum manifest")
    args = parser.parse_args()
    root = args.repo.resolve()
    if not (root / "GaussianModel/AllRanks/Main.lean").is_file():
        parser.error("pass the path of a gln checkout")
    analyze(root, args.manifest)
