#!/usr/bin/env python3
"""Check the witness, rebuild the Queen75 proofs or audit selected calculations."""
from __future__ import annotations
import argparse
import ast
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
PAPER = ROOT / "paper"


def require(value: bool, msg: str) -> None:
    if not value:
        raise RuntimeError(msg)


def integrity() -> None:
    names = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        target = ROOT / name
        require(target.resolve().is_relative_to(ROOT), "Path outside package")
        require(hashlib.sha256(target.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        names.add(name)
    for f in (LEAN / "Queen75").glob("*.lean"):
        require(f.relative_to(ROOT).as_posix() in names, f"Unlisted source {f}")
    print(f"SHA-256 verified for {len(names)} files.", flush=True)


def read(p: Path) -> str:
    return p.read_text(encoding="utf-8")


def witness() -> None:
    tex = read(PAPER / "introduction.tex").split(r"\label{eq:witness}", 1)[1]
    block = tex.split(r"\end{equation}", 1)[0]
    paper = [(int(x), int(y)) for x, y in re.findall(r"\((\d+),(\d+)\)", block)]
    src = read(LEAN / "Queen75/Witness.lean")
    near = ast.literal_eval(src.split("def near : List Cell :=")[1].split("def witness")[0].strip())
    extra = re.search(r"def witness := (\(.*?\)) :: near", src)
    require(extra is not None, "Cannot read the extra queen from Witness.lean")
    addition = ast.literal_eval(extra[1])
    require(paper == near + [addition] and addition == (37, 0), "Witness text differs from Lean")
    require(len(paper) == len(set(paper)) == 39, "Expected 39 distinct queens")
    require(all(0 <= x < 75 and 0 <= y < 75 for x, y in paper), "Queen outside the board")
    for k, misses in ((38, [(16, 0), (58, 0)]), (39, [])):
        q = paper[:k]
        uncovered = [(a, b) for a in range(75) for b in range(75)
                     if not any(x == a or y == b or abs(x-a) == abs(y-b) for x,y in q)]
        require(uncovered == misses, "Incorrect coverage")
        print(f"{k} queens: {5625 - len(uncovered):,}/5,625 covered. Uncovered: {uncovered}")


def arithmetic() -> None:
    require(__debug__, "Assertions must be enabled")
    witness()
    programs = ["first_checks.py", "check_middle.py", "third_audit.py --algebra",
                "four_audit.py", "unequal_checks.py --algebra", "fourth_audit.py", "recheck.py"]
    for spec in programs:
        print(f"Running {spec}", flush=True)
        call = subprocess.run([sys.executable, "-B", *("tools/"+spec).split()],
                              cwd=LEAN, text=True, encoding="utf-8", stdout=subprocess.PIPE, check=True)
        print(call.stdout, end="")
        if spec.startswith("third_audit.py"):
            computed = re.findall(r"^[ ]*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)[ ]*$", call.stdout, re.M)
            table = read(PAPER / "third.tex").split("cert.}&")[-1]
            printed = re.findall(r"(\d+)&(\d+)&(\d+)&(\d+)&(\d+)",table)
            require(len(computed) == 14 and sorted(computed) == sorted(printed), "Section 5 table mismatch")
        if spec == "fourth_audit.py":
            computed = re.findall(r"Common \d+ (\d+) (\d+) (\d+)", call.stdout)
            table = read(PAPER / "common.tex").split("Least surplus")[1].split("Total")[0]
            printed = re.findall(r"&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)", table)
            require(len(computed) == 4 and computed == printed, "Common-pair table mismatch")
        if spec == "recheck.py":
            require("Worked example c24_0" in call.stdout, "Missing worked example")
            rows = re.findall(r"Summary (\w+) (\d+) (\d+) (\d+) (\d+)", call.stdout)
            table = read(PAPER / "exceptional.tex").split(r"\label{tab:marks}")[1].split(r"\end{table}")[0]
            printed = re.findall(r"&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)", table)
            require([r[0] for r in rows] == ["FourthABC", "UnequalABC", "Odd"], "Missing family")
            require([r[1:] for r in rows] == printed, "The exceptional table differs from the arithmetic")
    print("The printed witness, the 14 radius rows and both final charge tables agree with the source data.")


def formal() -> None:
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "2")
    version = subprocess.check_output(["lean","--version"], cwd=LEAN, env=env, text=True)
    print(version, end="", flush=True)
    require("version 4.19.0," in version, "Use the Lean version pinned in lean-toolchain")
    subprocess.run(["lake", "build"], cwd=LEAN, env=env, check=True)
    for name in ("Check", "AuditPath", "Audit", "Map", "BoardCheck", "Distinct"):
        print(f"Running {name}.lean", flush=True)
        result = subprocess.run(["lake","env","lean",name+".lean"], cwd=LEAN, env=env, check=True,
                                text=True, encoding="utf-8", stdout=subprocess.PIPE)
        print(result.stdout, end="")
        require("sorryAx" not in result.stdout, "Unexpected placeholder axiom")
        if name in ("BoardCheck", "Distinct"):
            deps = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
            require(len(deps)==1 and {s.strip() for s in deps[0].split(",")} ==
                    {"propext","Classical.choice","Quot.sound"}, f"Check the axioms of {name}")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("mode", choices=("integrity", "witness", "formal", "arithmetic", "all"),
                        default="formal", nargs="?", help="check to run (default: formal)")
    selected = args.parse_args().mode
    integrity()
    if selected == "witness":
        witness()
    if selected in ("arithmetic", "all"):
        arithmetic()
    if selected in ("formal", "all"):
        formal()
    print("Completed", selected, flush=True)
