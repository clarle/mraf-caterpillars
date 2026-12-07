#!/usr/bin/env python3
"""Rebuild the project, its standalone source, and the axiom audit."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    "AmplificationDefs", "ResourceRank", "Amplification", "Inflation",
    "Optimum", "Caterpillar", "Gap", "Reduction", "Uniform", "Example",
]
REPORTS = ROOT / "verification"
REPORTS.mkdir(exist_ok=True)

environment = os.environ.copy()
local_bin = ROOT / ".toolchain" / "lean-4.19.0-linux" / "bin"
if local_bin.is_dir():
    environment["PATH"] = str(local_bin) + os.pathsep + environment.get("PATH", "")
lake = shutil.which("lake", path=environment.get("PATH"))
if not lake:
    sys.exit("Lake was not found. Install Lean/elan and rerun this script.")

header = """import Mathlib

/-!
# MRAF on caterpillars: standalone verified source

Generated from the modular project. Lean/mathlib v4.19.0.
The exact permutation amplification theorem is unconditional.
The final caterpillar reduction takes the published upper comparison as the
explicit argument `hcomparison : CaterpillarComparison`. Graph-tree/quartet
equivalence and complexity-theoretic NP-hardness are not formalized here.
Read README.md and AUDIT.md for the precise scope.
-/
"""
parts = [header]
for name in MODULES:
    text = (ROOT / "Mraf" / f"{name}.lean").read_text()
    body = "\n".join(line for line in text.splitlines() if not line.startswith("import "))
    parts.append(f"\n-- Module: Mraf.{name}\n{body}\n")
combined = ROOT / "MrafCaterpillar.lean"
combined.write_text("\n".join(parts))

steps = [
    ("build", [lake, "build"]),
    ("axioms", [lake, "env", "lean", "Verify.lean"]),
    ("standalone", [lake, "env", "lean", "MrafCaterpillar.lean"]),
]
results = {}
for name, command in steps:
    print(f"Checking {name}...", flush=True)
    result = subprocess.run(command, cwd=ROOT, env=environment,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True)
    (REPORTS / f"{name}.log").write_text(result.stdout)
    results[name] = {"exit_code": result.returncode, "log": f"verification/{name}.log"}
    if result.returncode != 0:
        print(result.stdout, end="")
        sys.exit(result.returncode)
    if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        sys.exit(f"Unexpected proof placeholder in {name} output")
    print(f"{name}: passed", flush=True)

axiom_text = (REPORTS / "axioms.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
dependencies = {}
for theorem, listed in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", axiom_text):
    axioms = {item.strip() for item in listed.split(",") if item.strip()}
    if not axioms <= allowed:
        sys.exit(f"Unexpected axioms for {theorem}: {sorted(axioms - allowed)}")
    dependencies[theorem] = sorted(axioms)
if len(dependencies) < 20:
    sys.exit("Axiom audit did not report every requested theorem")

tracked = [ROOT / "Mraf" / f"{name}.lean" for name in MODULES]
tracked += [ROOT / name for name in [
    "Mraf.lean", "MrafCaterpillar.lean", "Verify.lean", "README.md", "AUDIT.md",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/verify.py",
]]
hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
          for path in tracked}
report = {
    "status": "Verified amplification; reduction conditional on CaterpillarComparison",
    "lean": "4.19.0",
    "mathlib": "v4.19.0",
    "mathlib_revision": "c44e0c8ee63ca166450922a373c7409c5d26b00b",
    "steps": results,
    "axiom_dependencies": dependencies,
    "unproved_external_proposition": "Mraf.CaterpillarComparison",
    "remaining_external_obligations": [
        "Published upper comparison for the quartet objective",
        "Graph-defined binary caterpillars and quartet characterization",
        "Encoded PIMS NP-hardness, empty-instance handling, and polynomial runtime",
        "NP membership for an NP-completeness claim",
    ],
    "sha256": hashes,
}
(REPORTS / "report.json").write_text(json.dumps(report, indent=2) + "\n")
print(f"Checked {len(dependencies)} theorem axiom reports; only standard foundations.")
print("All verification steps passed.")
