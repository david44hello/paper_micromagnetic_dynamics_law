#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the statement inventory and the axiom dependencies of every mapped result."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LIB = "MicromagneticDynamicsLaw"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b")
REPORT = re.compile(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", re.M)
NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def source_check(source, path, goals=0):
    if goals:
        source, count = re.subn(r":= by sorry[ \t]*$", ":=", source, flags=re.M)
        ensure(count == goals, f"{path} has {count} open proofs, expected {goals}")
    hit = FORBIDDEN.search(source)
    ensure(not hit, f"Unexpected proof command in {path} near {hit}")


def check_inventory():
    settings = json.loads((ROOT / "comparator.json").read_text())
    expected = settings["theorem_names"]
    ensure(expected and len(expected) == len(set(expected)), "Missing or duplicate comparison targets")
    ensure(set(settings["permitted_axioms"]) == PERMITTED, "Axiom list changed")
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    names = [row["lean_declaration"] for row in rows]
    ensure(names and len(set(names)) == len(names), "Missing or duplicate map names")
    ensure(all(NAME.fullmatch(name) and name.startswith(LIB+".") for name in names), "Invalid name")
    mapped = {row["lean_declaration"] for row in rows if row["comparator"] == "yes"}
    ensure(mapped == set(expected), f"Comparison mismatch {mapped ^ set(expected)}")
    for row in rows:
        ensure(row["comparator"] in {"yes", "no"}, "Missing comparison flag")
        ensure(row["scope_class"] == "PROVED" or row["scope_class"].startswith("PROVED GIVEN "),
               f"Unclassified result {row['lean_declaration']}")
        module = row["module"]
        ensure(ROOT.joinpath(*module.split(".")).with_suffix(".lean").is_file(), f"Missing {module}")
    for path in [*ROOT.glob("*.lean"), *(ROOT / LIB).rglob("*.lean")]:
        source_check(path.read_text(), path, len(expected) if path.name == "RegistryChallenge.lean" else 0)
    print(f"{len(rows)} mapped declarations. {len(expected)} comparison targets.")
    return names


def parse_report(output, names):
    reports = REPORT.findall(output)
    ensure([name for name, _ in reports] == list(names), "The printed axiom list did not match the map")
    for name, raw in reports:
        used = set(raw.replace("\n", " ").replace(",", " ").split())
        ensure(used <= PERMITTED, f"{name} depends on {used - PERMITTED}")


def check_axioms(names):
    commands = ["import RegistrySolution", *(f"#print axioms {name}" for name in names)]
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as folder:
        path = Path(folder) / "Mapped.lean"
        path.write_text("\n".join(commands) + "\n")
        result = subprocess.run(["lake","env","lean",str(path)], cwd=ROOT,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    parse_report(result.stdout, names)
    print("All mapped results use at most the three standard axioms.")


def self_test():
    source_check("theorem t : True := by sorry\n", "statement", 1)
    parse_report("'a' depends on axioms: [propext,\n Classical.choice]\n", ["a"])
    cases = [
        (source_check, ("theorem t : True := by sorry", "solution")),
        (source_check, ("theorem t : True := by admit", "solution")),
        (source_check, ("theorem t : True := by sorry", "statement", 2)),
        (parse_report, ("'a' depends on axioms: [sorryAx]", ["a"])),
        (parse_report, ("", ["a"])),
    ]
    for check, args in cases:
        try:
            check(*args)
        except ValueError:
            continue
        raise ValueError(f"Negative test accepted {args}")
    print("PASS. Audit self-test.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--test", action="store_true")
    group.add_argument("--scan", action="store_true")
    opts = parser.parse_args()
    if opts.test:
        self_test()
        return
    names = check_inventory()
    if not opts.scan:
        check_axioms(names)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
