#!/usr/bin/env python3
"""Local consistency checks for the two declarations. No network access."""
from pathlib import Path
import json, re

root = Path(__file__).resolve().parents[1]

def read(p):
    return (root / p).read_text(encoding="utf-8")

targets = ["BUFM.uniform_kernel", "BUFM.of_tests"]
cfg = json.loads(read("comparator.json"))
assert cfg["theorem_names"] == targets
assert cfg.get("definition_names", []) == []
assert set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
assert "external_kernels" not in cfg

challenge = read("Challenge.lean")
solution = read("Solution.lean")
statements = read("BUFM/Statements.lean").removesuffix("end BUFM\nend\n\n")
assert challenge.startswith(statements)
assert len(challenge.encode("utf-8")) <= 100 * 1024
assert len(challenge.splitlines()) <= 1000
assert challenge.count("  sorry\n") == 2
assert all(t.startswith("Mathlib.") for t in
           re.findall(r"^(?:public )?import (\S+)", challenge, re.M))
for target in targets:
    name = target.split(".")[-1]
    sig = r"^theorem " + name + r"\b[\s\S]*? := by\n"
    decl = re.findall(sig, challenge, re.M)
    assert len(decl) == 1 and decl == re.findall(sig, solution, re.M), target

imports = set()
files = sorted(root.glob("*.lean")) + sorted((root/"BUFM").rglob("*.lean"))
for path in files:
    assert not path.is_symlink(), path
    s = read(path)
    assert s.startswith("module\n") and len(s.splitlines()) <= 10000, path
    if path.name != "Challenge.lean":
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", s), path
        assert not re.search(r"^(?:public )?import Challenge\b", s, re.M), path
    imports.update(re.findall(r"^(?:public )?import (Mathlib\.\S+)", s, re.M))

assert imports == set(read("scripts/mathlib-modules.txt").split())
print(f"{len(files)} Lean files, {len(imports)} direct Mathlib imports, two matching statements")
