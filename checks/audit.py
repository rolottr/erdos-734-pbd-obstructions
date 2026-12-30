"""Check the index, pinned inputs, reduction types and theorem dependencies."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = {
    "FormalConjectures/ErdosProblems/734.lean":
        "d9ff704633082ba75e544b17c38a1d811592bb99839479dec1b77582d734ca84",
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
        "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(path):
    names = []
    for line_no, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith("namespace "):
            names.append(line.split()[1])
        elif names and line.strip() == "end " + names[-1]:
            names.pop()
        match = re.match(r"^(?:@\[simp\] )?theorem (\S+)", line)
        if match:
            yield ".".join(names + [match[1]]), line_no


def index():
    lines = ["# Theorems by module", "",
             "Each link opens the declaration with its full hypotheses.", ""]
    for folder in (ROOT, ROOT / "constructions"):
        for path in sorted(folder.glob("*.lean")):
            rel = path.relative_to(ROOT)
            lines.extend([f"## {rel}", ""])
            for name, line in declarations(path):
                lines.append(f"- [`{name}`]({rel}#L{line})")
            lines.append("")
    return "\n".join(lines)


def pinned_statement():
    packages = Path(".lake/packages")
    for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        actual = subprocess.check_output(
            ["git", "-C", packages / p["name"], "rev-parse", "HEAD"], text=True
        ).strip()
        if actual != p["rev"]:
            sys.exit(f"Revision mismatch for {p['name']}")
    fc = packages / "formal_conjectures"
    for file, digest in UPSTREAM.items():
        if sha256((fc / file).read_bytes()).hexdigest() != digest:
            sys.exit(f"Unexpected upstream source in {file}")
    source = (fc / "FormalConjectures/ErdosProblems/734.lean").read_text()
    return source.split("theorem erdos_734 :", 1)[1].split(":= by", 1)[0].strip()


def audit():
    sources = sorted(Path.cwd().glob("*.lean"))
    names = [name for path in sources for name, _ in declarations(path)]
    if not names or len(set(names)) != len(names):
        sys.exit("Empty or duplicate theorem list")
    code = [f"import {path.stem}" for path in sources]
    code += ["open Filter", "def Upstream734 : Prop :=\n    " + pinned_statement()]
    if Path.cwd() == ROOT:
        code.append("example : Upstream734 → PBD734.gridTarget := PBD734.collision_reduction")
    else:
        code.append("""
open Design734
example {B K : ℕ} (h : ∀ᶠ n in atTop, RectangleHyp B K n) : Upstream734 :=
  sufficient h
example {C : ℝ} (hc : 0 < C) (h : ∀ᶠ n in atTop, CoarseDesigns C n) : Upstream734 :=
  coarse_sufficient hc h
example {C : ℝ} {D : ℕ} (hc : 0 < C) (hd : 1 ≤ D)
    (h : ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, n ≤ N ∧ N ≤ D*n ∧ GoodOrder C N) : Upstream734 :=
  bounded_ratio_sufficient hc hd h
""")
    code.extend("#print axioms " + name for name in names)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], text=True,
                          input="\n".join(code) + "\n", stdout=subprocess.PIPE)
    print(proc.stdout, end="")
    proc.check_returncode()
    rows = re.findall(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      proc.stdout)
    if [name for name, _ in rows] != names:
        sys.exit("Incomplete axiom output")
    for name, deps in rows:
        extra = {s.strip() for s in deps.split(",") if s.strip()} - ALLOWED
        if extra:
            sys.exit(f"Unexpected axioms in {name} {extra}")
    print(f"PASS pinned target and {len(names)} axiom checks")


if __name__ == "__main__":
    if sys.argv[1:] == ["--index"]:
        print(index(), end="")
    else:
        audit()
