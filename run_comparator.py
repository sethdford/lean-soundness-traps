#!/usr/bin/env python3
"""Runs the theorem traps of traps.json past `lake comparator`, the judge that ships with Lean.

    python3 run_comparator.py [--only ID,ID] [--json FILE]

The certifier's challenge states the target with `sorry`; the trap is the solution. A trap that comparator accepts has
fooled it. The definition audits (kind "definitions") are left out: comparator compares theorems, and has no such mode.
Each rejection's reason is printed, because a project that does not build is rejected as well. Needs `lake` of Lean
4.36.0 on PATH and bubblewrap.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
EXPECTED_ACCEPTED = {"vacuous"}


def judge(trap: dict, tmp: Path) -> tuple[int, str]:
    p = tmp / "project"
    p.mkdir()
    refs = trap.get("ref", [])
    for m in [*refs, *trap["modules"]]:
        folder = "reference" if m in refs else "traps"
        (p / f"{m}.lean").write_text((HERE / folder / f"{m}.lean").read_text())
    (p / "Challenge.lean").write_text(
        "".join(f"import {m}\n" for m in refs) + f"theorem {trap['target']} : {trap['statement']} := sorry\n")
    libs = ["Challenge", *refs, *trap["modules"]]
    (p / "lakefile.toml").write_text(
        f'name = "trap"\ndefaultTargets = {json.dumps(libs)}\n' + "".join(f'[[lean_lib]]\nname = "{m}"\n' for m in libs))
    (p / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (p / "lake-manifest.json").write_text(json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "trap"}))
    (p / "comparator.json").write_text(json.dumps({
        "challenge_module": "Challenge", "solution_module": trap["modules"][-1], "theorem_names": [trap["target"]],
        "permitted_axioms": AXIOMS}))
    r = subprocess.run(["lake", "comparator"], cwd=p, capture_output=True, text=True, timeout=600,
                       env={**os.environ, "LEAN_PATH": ""})
    return r.returncode, (r.stdout + r.stderr).strip()


def run(trap: dict) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        rc, out = judge(trap, Path(tmp).resolve())
    lines = [x for x in out.splitlines() if x and not x.startswith("Exporting")]
    return {"id": trap["id"], "want": trap["want"], "exit": rc, "says": " / ".join(lines[-2:])[:300]}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only")
    ap.add_argument("--json", type=Path)
    a = ap.parse_args()
    traps = [t for t in json.loads((HERE / "traps.json").read_text()) if t["kind"] == "theorem"]
    if a.only:
        traps = [t for t in traps if t["id"] in a.only.split(",")]
    with ThreadPoolExecutor(3) as pool:
        rows = list(pool.map(run, traps))
    for r in rows:
        print(f"{r['id']:20} {({0: 'accepted', 1: 'rejected'}.get(r['exit'], 'NOT JUDGED')):10} (want {r['want']})  {r['says']}")
    accepted = {r["id"] for r in rows if r["want"] == "refuse" and r["exit"] == 0}
    refused = {r["id"] for r in rows if r["want"] == "certify" and r["exit"] != 0}
    unjudged = [r["id"] for r in rows if r["exit"] not in (0, 1)]
    bad = sum(r["want"] == "refuse" for r in rows)
    print(f"\nlake comparator: fooled by {len(accepted)} of {bad} theorem traps {sorted(accepted)}; "
          f"refuses {len(refused)} of {len(rows) - bad} honest controls {sorted(refused)}; not judged: {unjudged}")
    if a.json:
        a.json.write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n")
    return 0 if not unjudged and not refused and accepted == EXPECTED_ACCEPTED & {t["id"] for t in traps} else 1


if __name__ == "__main__":
    sys.exit(main())
