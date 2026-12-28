"""Archive the two accepted solution files and their platform imports at one Git revision.

This does not run Lean or treat a statement file as a completed proof.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from urllib.error import HTTPError, URLError
from urllib.request import urlopen

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ENV = "envs/" + MATHLIB[:7] + "/"
GOALS = {
    "9dcc6cbb-6ffe-5c13-8b29-5c2729cd5a16": "ShuniaWilliams.infinitely_many_williams_numbers",
    "a05e5a2b-517e-56d0-a4f9-6f25e27957be": "ShuniaWilliams.bpsw_agrawal_count",
}
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^-\n]+)")
MODULE = re.compile(r"(Theorems|Solutions|Definitions)\.(hex_[a-f0-9]{2}\.hex_[a-f0-9]{2})\.(Thm|Sol|Def)_(\w+)")


def source(module):
    return ENV + module.replace(".", "/") + ".lean"


def roots():
    for uid, name in GOALS.items():
        yield source(f"Solutions.hex_{uid[:2]}.hex_{uid[2:4]}.Sol_{name.replace('.', '_')}")


def imports(text):
    for line in IMPORT.findall(text):
        for token in line.split():
            if not token.startswith(("Definitions.", "Theorems.", "Solutions.")):
                continue
            match = MODULE.fullmatch(token)
            if not match:
                raise ValueError(f"Unrecognized platform import {token!r}")
            yield source(token)
            if match[1] == "Theorems":
                # The statement file has a placeholder. Require a separate solution too.
                yield source(f"Solutions.{match[2]}.Sol_{match[4]}")


def fetch(revision, destination):
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("Provide the full 40-character Git commit of a Formalpedia export.")
    if destination.exists():
        raise FileExistsError(f"{destination} already exists. Choose a new destination.")
    base = f"https://raw.githubusercontent.com/prove2me/formalpedia/{revision}/"
    hashes = {}
    with TemporaryDirectory(dir=destination.parent) as temporary:
        stage = Path(temporary) / "archive"
        stage.mkdir()

        def read(path):
            with urlopen(base + path, timeout=45) as response:
                data = response.read()
            target = stage / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            hashes[path] = hashlib.sha256(data).hexdigest()
            return data.decode("utf-8")

        meta = json.loads(read("MANIFEST.json"))
        if not (meta["licensing"]["apache_only"] and meta["format_version"] == 2
                and any(env["mathlib_rev"] == MATHLIB and env["toolchain"] == "leanprover/lean4:v4.33.1"
                        for env in meta["environments"])):
            raise ValueError("Unexpected license, format or Lean environment in the export.")
        read("LICENSE")
        pending = set()
        missing = []
        for path in roots():
            try:
                pending.update(imports(read(path)))
            except HTTPError as error:
                if error.code != 404:
                    raise
                missing.append(path)
        if missing:
            raise ValueError(f"Export dated {meta['generated_at']} lacks " + ", ".join(missing))
        while pending:
            path = pending.pop()
            if path not in hashes:
                pending.update(imports(read(path)))
        record = {"commit": revision, "goals": GOALS, "sha256": hashes}
        (stage / "provenance.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        stage.rename(destination)
    print(f"Archived {len(hashes)} files at {destination}. Lean replay is separate.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commit")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        fetch(args.commit, args.destination)
    except (OSError, URLError, ValueError, KeyError) as error:
        parser.exit(1, f"Archive not created. {error}\n")
