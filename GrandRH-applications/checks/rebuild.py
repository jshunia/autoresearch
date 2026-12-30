"""Test single-file builds of the four papers without writing to the source tree.

The default checks extracted text, embedded fonts and links against the copies in
output/pdf. Use --out DIR to create fresh PDF files in a different directory.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ("hecke-signs", "joint-sato-tate", "nagao", "legendre")
ORIGINAL = {
    "prime-intervals.tex": "163594db6f256ec473f7b1e7c21193bbd04a8be8553af946ef801597b67933bc",
    "prime-intervals.pdf": "23c8f4bf4ec6e2f564442395cdb2807209df25b5345ac38184f08d6e50eda784",
}


def run(cwd, *cmd):
    env = os.environ.copy()
    for key in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
        env.pop(key, None)
    env.update(SOURCE_DATE_EPOCH="1798526966", FORCE_SOURCE_DATE="1", TZ="UTC", LC_ALL="C")
    result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    log = result.stdout.decode(errors="replace")
    if result.returncode:
        raise SystemExit(str(cmd[0]) + " failed\n" + log[-2600:])
    return log


def inspect(pdf):
    folder, name = pdf.parent, pdf.name
    doc = run(folder, "pdftotext", "-layout", name, "-")
    if "??" in doc or "\ufffd" in doc:
        raise SystemExit(f"Unresolved reference or bad encoding in {pdf}")
    pages = [p for p in doc.split("\f") if p.strip()]
    if any(len(p.strip()) < 160 for p in pages) or not pages:
        raise SystemExit(f"Check page breaks in {pdf}")
    fonts = run(folder, "pdffonts", name).splitlines()[2:]
    if not fonts or any("Type 3" in f or f.split()[-5] != "yes" for f in fonts):
        raise SystemExit(f"Non-embedded or Type 3 font in {pdf}")
    urls = set(re.findall(r"https?://\S+", run(folder, "pdfinfo", "-url", name)))
    if not any("github.com/constantterm/gln/" in x and "9924a353b78b" in x for x in urls):
        raise SystemExit(f"No link to the pinned repository in {pdf}")
    return len(pages), doc, urls


def main(out):
    for name, digest in ORIGINAL.items():
        if sha256((ROOT/"original"/name).read_bytes()).hexdigest() != digest:
            raise SystemExit("Archived note has changed: " + name)
    print("Both archived files match the original SHA-256 hashes.")
    nagao = (ROOT/"nagao.tex").read_text()
    snippets = re.findall(r"\\begin\{lstlisting\}[^\n]*\n(.*?)\\end\{lstlisting\}", nagao, re.S)
    if snippets:
        if len(snippets) != 2 or snippets[0] != (ROOT/"checks/kummer.py").read_text():
            raise SystemExit("Inspect the Kummer script in the Nagao appendix.")
        if snippets[1] != run(ROOT, sys.executable, "checks/kummer.py"):
            raise SystemExit("The printed numerical output in the appendix differs.")
        print("Nagao appendix code and output match checks/kummer.py exactly.")
    if out:
        out.mkdir(parents=True, exist_ok=True)
    for paper in PAPERS:
        with TemporaryDirectory(prefix="rh-check-") as tmp:
            build = Path(tmp)
            tex = paper + ".tex"
            shutil.copyfile(ROOT/tex, build/tex)
            for _ in range(3):
                run(build, "pdflatex", "-no-shell-escape", "-file-line-error",
                    "-halt-on-error", "-interaction=nonstopmode", tex)
            log = (build/(paper+".log")).read_text(errors="replace")
            errors = [line for line in log.splitlines()
                      if re.search(r"Warning|Overfull|Underfull|Missing character|^!", line)]
            if errors:
                raise SystemExit(paper + "\n" + "\n".join(errors))
            pdf = build/(paper+".pdf")
            pages, doc, urls = inspect(pdf)
            if out:
                with open(out/pdf.name, "xb") as stream:
                    stream.write(pdf.read_bytes())
            else:
                existing = ROOT/"output"/"pdf"/pdf.name
                if inspect(existing) != (pages, doc, urls):
                    raise SystemExit(f"{existing} differs in page text or links. "
                                     "Rebuild using the local TeX setup and inspect both versions.")
            print(paper, pages, "pages,", len(urls), "distinct external links, clean build")
    print("No Lean build. A matching PDF does not establish mathematical correctness.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write fresh PDFs here, refusing to overwrite")
    main(parser.parse_args().out)

