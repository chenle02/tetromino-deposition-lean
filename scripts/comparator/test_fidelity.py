#!/usr/bin/env python3
"""Run after building Challenge and Solution with lake env python3 scripts/comparator/test_fidelity.py.

The controls compile under the original module names in a temporary directory.
Only these child processes see the modified modules. Check both a changed model
and a changed theorem, then rerun on the original objects.
"""

import json
import os
from pathlib import Path
import subprocess
import tempfile


def check(env=None, mismatch=None):
    result = subprocess.run(
        ["lean", "--run", "scripts/comparator/CheckFidelity.lean"],
        env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )
    if mismatch is None:
        if result.returncode or "Fidelity check passed" not in result.stdout:
            raise SystemExit(result.stdout or "No fidelity check result")
        print(result.stdout.strip().splitlines()[-1])
    elif not result.returncode or mismatch not in result.stdout:
        raise SystemExit(f"Expected {mismatch!r}, got {result.stdout}")
    else:
        print("Caught", mismatch)


def mutation(module, before, after, expected):
    src = Path(module + ".lean")
    content = src.read_text(encoding="utf-8")
    if content.count(before) != 1:
        raise SystemExit(f"Expected one mutation site in {src}, found {content.count(before)}")
    with tempfile.TemporaryDirectory() as directory:
        dest = Path(directory) / src
        dest.write_text(content.replace(before, after), encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + os.environ["LEAN_PATH"])
        subprocess.run(["lean", "-o", module + ".olean", str(src)], env=env, cwd=directory, check=True)
        check(env, expected)


if __name__ == "__main__":
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    theorem, = [x for x in config["theorem_names"] if x.endswith(".Mix.noSpatialLimit")]
    check()
    mutation("ChallengeDefs", "def realUpdate (sticky : Bool) (left here right : ℝ) : ℝ :=\n  if sticky then max (here + 1) (max left right) else here + 1\n",
             "def realUpdate (sticky : Bool) (left here right : ℝ) : ℝ :=\n  if sticky then max (here + 2) (max left right) else here + 1\n",
             "MISMATCH TetrominoDepositionDefs.Mix.realUpdate (value)")
    ty = "TetrominoDepositionDefs.Mix.NoSpatialLimit.{u,v}"
    mutation("Challenge", ty, f"({ty} ∧ True)", f"MISMATCH {theorem} (type)")
    check()
