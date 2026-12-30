"""Check anchors, target lists and the order of dependencies in the claim map."""
import json
import re
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    here = Path(__file__).resolve().parent
    root = here.parent
    article = (root / "double.tex").read_text(encoding="utf-8")
    targets = (here / "targets.txt").read_text().splitlines()
    require(len(set(targets)) == len(targets) == 108, "Invalid target list")
    for file, prefix in (
        ("Checks", "#print axioms "),
        ("Inventory", "#print axioms "),
        ("Statements", "#check "),
    ):
        source = (root / f"lean/{file}.lean").read_text()
        printed = [s[len(prefix):] for s in source.splitlines() if s.startswith(prefix)]
        require(printed == targets, file)
    types = (here / "report/statements.txt").read_text()
    axioms = (here / "report/axioms.log").read_text().splitlines()
    require(len(axioms) == len(targets), "Axiom inventory length")
    for name, line in zip(targets, axioms):
        require(re.search("^" + re.escape(name) + r"(?= |\.|$)", types, re.M), name)
        require(line.startswith(f"'{name}' depends on axioms: [") and line.endswith("]"), name)
        require(
            set(line.split("[", 1)[1][:-1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
            line,
        )
    seen, mapped = set(), set()
    claims = json.loads((here / "claims.json").read_text())
    for item in claims:
        key, name = item["key"], item["declaration"]
        require(re.fullmatch("[a-z][a-z0-9_]*", key) and key not in seen, key)
        require(name in targets and name not in mapped, name)
        require(article.count(item["quote"]) == 1, f"Check source anchor for {key}")
        require(set(item["dependencies"]) <= seen and item["statement"], key)
        seen.add(key)
        mapped.add(name)
    require(len(seen) == 11, "Incomplete claim map")
    print(f"Matched {len(claims)} unique article passages and {len(targets)} theorem entries")


if __name__ == "__main__":
    main()

