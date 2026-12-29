"""Build the paper and verify the arXiv archive in an empty directory."""
import gzip
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
OUT = HERE / "output"
PDF = OUT / "pdf" / "grand-riemann-hypothesis.pdf"
ARXIV = OUT / "grand-rh-arxiv.tar.gz"
COMPANION = OUT / "grand-rh-companion.zip"
EPOCH = 1798526966  # Commit timestamp for the cited revision of gln
TEX = ("pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
       "-file-line-error", "-halt-on-error", "main.tex")
ARCHIVE_SOURCES = ("main.tex", "links.tex", "main.bbl")
COMPANION_SOURCES = ("README.md", "arxiv-fields.txt", ".gitignore", "build.py",
                     "references.bib", *ARCHIVE_SOURCES, "companion/audit.py",
                     "companion/imports.py", "companion/weights.py", "companion/index.md",
                     "companion/imports.txt", "companion/source.sha256", "companion/targets.txt",
                     PDF.relative_to(HERE).as_posix())


def run(directory, *command):
    env = os.environ.copy()
    # Limit local inputs to the staging directory and the TeX installation.
    for name in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
        env.pop(name, None)
    env.update(SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE="1", TZ="UTC")
    proc = subprocess.run(command, cwd=directory, env=env, capture_output=True)
    lines = (proc.stdout + proc.stderr).decode(errors="replace")
    if proc.returncode:
        sys.exit(" ".join(command) + "\n" + lines[-3000:])
    return lines


def inspect(directory):
    log = (directory / "main.log").read_text(errors="replace")
    issues = [x for x in log.splitlines() if re.search(r"Warning|Overfull|Underfull|Missing character|^!", x)]
    if issues:
        sys.exit("\n".join(issues))
    fonts = run(directory, "pdffonts", "main.pdf").splitlines()[2:]
    if not fonts or any(f.split()[-5] != "yes" or "Type 3" in f for f in fonts):
        sys.exit("Check font embedding in main.pdf")
    listing = run(directory, "pdfinfo", "-url", "main.pdf")
    text = run(directory, "pdftotext", "-layout", "main.pdf", "-")
    details = run(directory, "pdfinfo", "main.pdf")
    pages = int(re.search(r"Pages:\s+(\d+)", details).group(1))
    title = re.search(r"Title:\s+([^\n]+)", details).group(1)
    author = re.search(r"Author:\s+([^\n]+)", details).group(1)
    if "??" in text or "References" not in text or not listing.count("gln/blob/"):
        sys.exit("Check PDF references and hyperlinks")
    print(f"{pages} pages and {len(fonts)} embedded fonts. No TeX warnings.")
    return pages, title, author, text, listing


def write_archive(directory):
    with ARXIV.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb",
                                               mtime=EPOCH) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as arc:
            for name in ARCHIVE_SOURCES:
                entry = tarfile.TarInfo(name)
                entry.mtime = EPOCH
                entry.size = (directory / name).stat().st_size
                with (directory / name).open("rb") as data:
                    arc.addfile(entry, data)


def write_metadata(pages, title, author):
    tex = (HERE / "main.tex").read_text(encoding="utf-8")
    abstract = tex.split(r"\begin{abstract}", 1)[1].split(r"\end{abstract}", 1)[0].strip()
    abstract = abstract.replace(r"\texttt{constantterm/gln}", "constantterm/gln")
    abstract = abstract.replace(r"\GL", r"\mathrm{GL}")
    abstract = " ".join(abstract.split())
    if len(abstract) > 1920:
        sys.exit("Abstract needs shortening for the submission form.")
    fields = (
        f"Title\n{title}\n\nAuthor\n{author}\n\nPrimary category\nmath.NT\n\n"
        f"Abstract\n{abstract}\n\nComments\n{pages} pages. "
        "Includes a correspondence with Lean declarations at a fixed source revision.\n\n"
        "MSC 2020\n11M41 (primary), 11F66, 11M26, 11R42 (secondary)\n"
    )
    (HERE / "arxiv-fields.txt").write_text(fields, encoding="ascii")


def build():
    PDF.parent.mkdir(parents=True, exist_ok=True)
    run(HERE, sys.executable, "companion/weights.py")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for name in ("main.tex", "links.tex", "references.bib"):
            shutil.copyfile(HERE / name, work / name)
        run(work, *TEX)
        biblog = run(work, "bibtex", "main")
        if "Warning" in biblog:
            sys.exit(biblog)
        for _ in range(3):
            run(work, *TEX)
        original = inspect(work)
        write_archive(work)
        clean = work / "clean"
        clean.mkdir()
        with tarfile.open(ARXIV, "r:gz") as arc:
            if tuple(arc.getnames()) != ARCHIVE_SOURCES:
                sys.exit("Unexpected submission files.")
            for name in ARCHIVE_SOURCES:
                (clean / name).write_bytes(arc.extractfile(name).read())
        for _ in range(3):
            run(clean, *TEX)
        if inspect(clean) != original:
            sys.exit("The two builds differ in metadata, text or links.")
        print("Clean archive build matches the original text, page count and links.")
        shutil.copyfile(clean / "main.pdf", PDF)
        shutil.copyfile(clean / "main.pdf", HERE / "main.pdf")
        shutil.copyfile(work / "main.bbl", HERE / "main.bbl")
        write_metadata(*original[:3])
    with zipfile.ZipFile(COMPANION, "w", compression=zipfile.ZIP_DEFLATED) as arc:
        for name in COMPANION_SOURCES:
            entry = zipfile.ZipInfo("grand-rh/" + name, (2026, 12, 29, 6, 49, 26))
            entry.external_attr = 0o100644 << 16
            arc.writestr(entry, (HERE / name).read_bytes(), compress_type=zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(COMPANION) as arc:
        if arc.testzip() is not None:
            sys.exit("Companion zip check failed.")
    for path in (PDF, ARXIV, COMPANION):
        print(sha256(path.read_bytes()).hexdigest(), path.relative_to(HERE))


if __name__ == "__main__":
    build()
