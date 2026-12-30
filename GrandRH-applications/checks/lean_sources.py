"""Check the pinned source links using git show only. This does not run Lean."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PIN = "9924a353b78b2920c20fdf585ae0e302d6206451"
FILES = {
    "gln": ("Challenge.lean",
            "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"),
    "results": ("Results/Main.lean",
                "599bf0ba865b92d95304347f4a60b05341647eb760510a9b2c9b4d1a0bef1cca"),
}
# Named source ranges for the papers and source guide, including the original drafts.
EXPECTED = {
    "9833-L9836": "Completes",
    "19619-L19623": "HasArtinConductor IsArtinExponent",
    "19933-L19934": "PrimeSum",
    "23632": "Ramanujan Tempered",
    "24120-L24162": "Factors.gamma IsSerreFactors IsCompleted",
    "25450-L25464": "Sums joint Untwisted Groups product",
    "21822-L21825": "Occurs",
    "22046-L22067": "IsConductor Riemann GrandRiemannCuspidal",
    "22046-L22073": "Riemann GrandRiemannIsobaric GrandRiemannPairs",
    "22067-L22073": "GrandRiemannCuspidal GrandRiemannPairs",
    "23065-L23089": "IsParameter LocalMaps Bijection",
    "23104-L23107": "Galois IsArtinType",
    "23109-L23113": "Characters IsCC",
    "23120-L23133": "OverField GlobalCorrespondence",
    "23206-L23218": "IsWeilDeligneOf WeilDeligneParameters",
    "24120-L24157": "Factors.gamma HasWeights IsSerreFactors",
    "24158-L24162": "IsCompleted Completes zeros",
    "24169-L24181": "IsTateMultiplicity Occurs IsAnalytic",
    "24241-L24267": "IsLFunction IsCompatible IsGaloisSide HasArtinConductor",
    "24284-L24285": "PureRepresentations IsGaloisSide",
    "25415-L25425": "Untwisted Distribution PrimeSum",
    "25430-L25437": "Twists FiniteDet Dihedral",
    "25450-L25455": "Sums joint Untwisted",
    "25457-L25464": "Groups product Dihedral",
    "25540-L25545": "OverField Sums",
    "37630-L37637": "ramanujan_selberg riemann_hypothesis_standard_and_pairs",
    "127-L130": "ramanujan_selberg",
    "132-L136": "riemann_hypothesis_standard_and_pairs GrandRiemannPairs",
    "146-L150": "purity_and_riemann_hypothesis PureRepresentations",
    "157-L163": "cusp_forms_equiv_irreducible_representations WeilDeligneParameters",
    "178-L187": "riemann_hypothesis_automorphic_and_sato_tate Joint.Groups Name.OverField",
    "211-L216": "weights_zero_one_iff_abelian_varieties AbelGeometry.Clauses",
}


def main(repo):
    by_macro = {}
    for macro, (file, digest) in FILES.items():
        content = subprocess.check_output(["git", "-C", repo, "show", PIN + ":" + file])
        if hashlib.sha256(content).hexdigest() != digest:
            raise SystemExit("Unexpected file hash for " + file)
        print("SHA-256 verified", file)
        by_macro[macro] = content.decode("utf-8").splitlines()
    locations = {}
    for anchor, words in EXPECTED.items():
        bounds = anchor.split("-L")
        left, right = int(bounds[0]), int(bounds[-1])
        macro = "results" if left < 500 else "gln"
        lines, file = by_macro[macro], FILES[macro][0]
        if not (1 <= left <= right <= len(lines)):
            raise SystemExit("Bad source range " + anchor)
        excerpt = "\n".join(lines[left-1:right])
        for word in words.split():
            if word not in excerpt:
                raise SystemExit(f"Missing {word} in {file} L{anchor}")
        if macro == "results" and not excerpt.startswith("theorem "):
            raise SystemExit("Bad theorem location " + anchor)
        locations[anchor] = file
    print(len(locations), "distinct pinned ranges verified in the source map")
    for name in ("hecke-signs.tex", "joint-sato-tate.tex", "nagao.tex",
                 "legendre.tex", "original/prime-intervals.tex"):
        tex = ROOT/name
        contents = tex.read_text()
        if PIN not in contents:
            raise SystemExit("Missing revision in " + str(tex))
        matches = re.findall(r"\\(gln|results)\{(\d+-L\d+)\}", contents)
        for macro, anchor in matches:
            file = FILES[macro][0]
            if PIN + "/" + file + r"\#L#1" not in contents or locations.get(anchor) != file:
                raise SystemExit("Wrong link target in " + str(tex))
        print(name, "revision checked,", len(matches), "direct line links")
    guide = (ROOT/"SOURCES.md").read_text()
    links = re.findall(r"github.com/constantterm/gln/blob/([0-9a-f]+)/([^#)]+)#L([0-9L-]+)", guide)
    if not links:
        raise SystemExit("No links in the source guide")
    for revision, file, anchor in links:
        if revision != PIN or locations.get(anchor) != file:
            raise SystemExit(f"Unhandled guide link to {file} L{anchor}")
    print(len(links), "line links in SOURCES.md. No Lean build or kernel check.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gln", type=Path, help="local constantterm/gln clone containing the pinned commit")
    main(parser.parse_args().gln)

