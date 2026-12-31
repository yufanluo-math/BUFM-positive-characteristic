#!/usr/bin/env python3
"""Check the source inventory, the import closures and the Lean 4.19 reports."""
from pathlib import Path
import argparse
import graphlib
import hashlib
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILD = ROOT / ".build"
MODULE = re.compile(r"^(?:public )?import[ \t]+([A-Za-z0-9_'.]+)", re.M)
LIBRARIES = {"Mathlib", "Lean", "Init", "Std"}
OPTIONS = ["--trust=0", "-s65536", "-j1", "-DautoImplicit=false"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def source_map():
    modules = json.loads((ROOT / "sources.json").read_text(encoding="utf-8"))
    graph = {}
    files = {}
    for name, digest in modules.items():
        path = Path(*name.split(".")).with_suffix(".lean")
        file = ROOT / path
        require(file.is_file() and not file.is_symlink(), f"Missing source {name}")
        raw = file.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == digest, f"Changed source {name}")
        files[name] = path
        deps = MODULE.findall(raw.decode("utf-8"))
        graph[name] = {d for d in deps if d.split(".")[0] not in LIBRARIES}
        unresolved = graph[name] - modules.keys()
        require(not unresolved, f"Unknown dependencies for {name}: {sorted(unresolved)}")
    list(graphlib.TopologicalSorter(graph).static_order())
    expected = json.loads((HERE / "closures.json").read_text(encoding="utf-8"))
    for target, closure in expected.items():
        seen = set()
        work = [target]
        while work:
            node = work.pop()
            if node not in seen:
                seen.add(node)
                work.extend(graph[node])
        require(sorted(seen) == closure, f"Import closure changed for {target}")
        print(f"{target}: {len(seen)} modules")
    print(f"Checked {len(files)} source digests and {len(expected)} import closures.")
    return files, modules, graph


def compare(label, a, b):
    # A terminal can change line endings and the amount of trailing whitespace.
    def content(s):
        return [x.rstrip() for x in s.strip().splitlines()]
    require(content(a) == content(b), f"Different output for {label}")
    print(f"Matched {label}.")


def reports(files, modules, graph):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(BUILD), env.get("LEAN_PATH")]))
    lean = env.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    require("version 4.19.0," in version, "Use the toolchain named in lean-toolchain.")
    seed = (version + " ".join(OPTIONS) +
            (ROOT / "lean-toolchain").read_text(encoding="utf-8") +
            (ROOT / "lakefile.lean").read_text(encoding="utf-8"))
    signatures = {}
    for name in graphlib.TopologicalSorter(graph).static_order():
        inputs = "".join(signatures[n] for n in sorted(graph[name]))
        signatures[name] = hashlib.sha256((seed + modules[name] + inputs).encode()).hexdigest()
        src = files[name]
        obj = BUILD / src.with_suffix(".olean")
        log = obj.with_suffix(".log")
        stamp = obj.with_suffix(".stamp")
        require(all(f.is_file() for f in (obj, stamp, log)), f"Build missing for {name}")
        tag = stamp.read_text(encoding="utf-8")
        require(tag == signatures[name] + hashlib.sha256(obj.read_bytes()).hexdigest(),
                f"Changed build object for {name}")
        output = log.read_text(encoding="utf-8", errors="replace")
        require(not any(s in output for s in ("error:", "declaration uses 'sorry'",
                                              "PANIC", "uncaught exception")),
                f"Check {log}")
    print(f"Checked {len(files)} local object digests and build logs.")
    for name in ("BostonFromOrigins", "AuditBoston"):
        compare(name, (BUILD / (name + ".log")).read_text(encoding="utf-8"),
                (HERE / (name + ".txt")).read_text(encoding="utf-8"))
    out = subprocess.run([lean, *OPTIONS, "--stdin"], cwd=ROOT, env=env,
                         input=QUERY, encoding="utf-8", stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    require(out.returncode == 0, out.stdout)
    compare("local comparison types", out.stdout,
            (HERE / "Comparison.txt").read_text(encoding="utf-8"))


# Only inspection commands. The proof modules are built by rebuild.py.
QUERY = r"""import FullDiscComparison
set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean HypothesisTransfer
set_option maxRecDepth 65000
set_option maxHeartbeats 2000000000
set_option Elab.async false
run_cmd Lean.Elab.Command.liftCoreM do
  let info ← CMReduction.theoremAt (← Lean.getEnv) `BUFM.Theorem13.via_origins
  let (xs,q) := HypothesisTransfer.expose info.type `inspected
  for x in xs do logInfo m!"parameter {x.n} {x.d.getAppFn.constName?.getD `expr}"
  logInfo m!"conclusion {q.getAppFn.constName?.getD `expr}"

#check @BUFM.PoleProof.Jacobi.Local.odd_local
#print axioms BUFM.PoleProof.Jacobi.Local.odd_local
#check @BUFM.PoleProof.Jacobi.Local.even_local
#print axioms BUFM.PoleProof.Jacobi.Local.even_local
#check @BUFM.PositiveBG.AtCoefficient.FlagCriterion.crystals_iff
#print axioms BUFM.PositiveBG.AtCoefficient.FlagCriterion.crystals_iff

"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true",
                        help="omit checks requiring a completed local Lean build")
    args = parser.parse_args()
    inventory = source_map()
    if not args.sources_only:
        reports(*inventory)
