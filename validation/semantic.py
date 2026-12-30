"""Check the three kernels against a well-formed proof of the wrong proposition."""

import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path


def main():
    here = Path(__file__).resolve().parent
    tools = Path(sys.argv[1]).resolve()
    ron = tools / "con-ron/target/release/con-ron"
    nano = tools / "nanoda_lib/target/release/nanoda_bin"
    leche = tools / "con-leche/.lake/build/bin/con-leche"
    config = json.loads((here / "nanoda.json").read_text())
    raw = subprocess.check_output(["zstd", "-qdc", here / "separation.ndjson.zst"])
    if (
        hashlib.sha256(raw).hexdigest()
        != (here / "export.sha256").read_text().split()[0]
    ):
        raise ValueError("Unexpected export")

    # The indices below are local to the pinned export.
    for record in (
        b'{"in":580,"str":{"pre":0,"str":"True"}}',
        b'{"in":581,"str":{"pre":580,"str":"intro"}}',
        b'{"const":{"name":581,"us":[]},"ie":2450}',
        b'{"in":94045,"str":{"pre":0,"str":"Separation"}}',
        b'{"in":170953,"str":{"pre":94045,"str":"separation_1034"}}',
    ):
        if raw.count(record + b"\n") != 1:
            raise ValueError(record)
    old = b'{"thm":{"all":[170953],"levelParams":[],"name":170953,"type":2650176,"value":2650196}}'
    if raw.count(old + b"\n") != 1:
        raise ValueError("Missing theorem")
    new = old.replace(b'"value":2650196', b'"value":2450')
    commands = [
        (
            [ron, "--verified", "--jobs=4", "separation.ndjson"],
            1,
            b"type mismatch in theorem [at theorem Separation.separation_1034,",
        ),
        ([nano, "nanoda.json"], 101, b"self.def_eq(u, v)"),
        (
            [leche, "--verified", "--jobs=4", "--", "separation.ndjson"],
            1,
            b"type mismatch in theorem Separation.separation_1034",
        ),
    ]
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp / "nanoda.json").write_text(json.dumps(config))
        for wrong in (False, True):
            content = raw.replace(old, new, 1) if wrong else raw
            (tmp / "separation.ndjson").write_bytes(content)
            print(
                "True.intro" if wrong else "original",
                hashlib.sha256(content).hexdigest(),
                flush=True,
            )
            for command, failure, diagnostic in commands:
                run = subprocess.run(
                    command,
                    check=False,
                    cwd=tmp,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                if run.returncode != (failure if wrong else 0) or (
                    wrong and diagnostic not in run.stdout
                ):
                    raise RuntimeError(
                        (command[0].name, run.returncode, run.stdout[-1200:])
                    )
                print(
                    command[0].name,
                    run.returncode,
                    "rejected" if wrong else "accepted",
                    flush=True,
                )


if __name__ == "__main__":
    main()
