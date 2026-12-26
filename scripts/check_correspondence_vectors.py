#!/usr/bin/env python3
"""Drift gate for the Lean <-> Go Multi-Krum correspondence vectors.

`correspondence_vectors.json` is generated from the Lean spec by
`scripts/gen_correspondence_vectors.lean` (run with `lake env lean --run`).
The checked-in JSON is the committed expectation; `--check` regenerates it and
fails if it differs, so a Lean-side change that moves a selection fails CI
instead of drifting silently. `--write` regenerates and rewrites the file for
an intentional spec change.

`--compare-upstream PATH` additionally diffs the shared keys against another
generated file (e.g. upstream's `proofs/correspondence_vectors.json`). Keys
present in only one file are reported, not failed, unless `--strict` is given.

Usage:
    python3 scripts/check_correspondence_vectors.py --check
    python3 scripts/check_correspondence_vectors.py --write
    python3 scripts/check_correspondence_vectors.py --compare-upstream PATH [--strict]

Exit codes: 0 ok, 1 mismatch/missing/generation failure.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GENERATOR = ROOT / "scripts" / "gen_correspondence_vectors.lean"
VEC_FILE = ROOT / "correspondence_vectors.json"


class GenerationError(RuntimeError):
    pass


def generate() -> dict[str, str]:
    if not GENERATOR.exists():
        raise GenerationError(f"generator not found: {GENERATOR}")
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", str(GENERATOR)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise GenerationError(f"generator failed ({proc.returncode}):\n{proc.stderr}")
    vectors: dict[str, str] = {}
    for lineno, raw in enumerate(proc.stdout.splitlines(), 1):
        line = raw.rstrip("\r")
        if not line.strip():
            continue
        if line.count("\t") != 1:
            raise GenerationError(f"line {lineno}: expected one TAB, got {line!r}")
        key, value = line.split("\t")
        if not key or not value:
            raise GenerationError(f"line {lineno}: empty key or value: {line!r}")
        if key in vectors:
            raise GenerationError(f"line {lineno}: duplicate key {key!r}")
        vectors[key] = value
    if not vectors:
        raise GenerationError("generator produced no vectors")
    return vectors


def write_json(vectors: dict[str, str]) -> None:
    VEC_FILE.write_text(
        json.dumps(vectors, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )


def load_json() -> dict[str, str]:
    if not VEC_FILE.exists():
        raise GenerationError(f"missing {VEC_FILE.relative_to(ROOT)} (run with --write)")
    try:
        data = json.loads(VEC_FILE.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise GenerationError(f"{VEC_FILE} is not valid JSON: {exc}") from exc
    if not isinstance(data, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in data.items()
    ):
        raise GenerationError(f"{VEC_FILE} must be an object of string -> string")
    return data


def diff_values(expected: dict[str, str], actual: dict[str, str]) -> list[str]:
    problems = []
    for key in sorted(set(expected) | set(actual)):
        if key not in actual:
            problems.append(f"  + missing in regenerated: {key} = {expected[key]!r}")
        elif key not in expected:
            problems.append(f"  - new in regenerated:   {key} = {actual[key]!r}")
        elif expected[key] != actual[key]:
            problems.append(
                f"  ! changed: {key}: {expected[key]!r} -> {actual[key]!r}"
            )
    return problems


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="regenerate and diff (default)")
    ap.add_argument("--write", action="store_true", help="regenerate and write the JSON")
    ap.add_argument("--compare-upstream", metavar="PATH", default=None,
                    help="diff shared keys against another generated JSON")
    ap.add_argument("--strict", action="store_true",
                    help="with --compare-upstream, fail on keys present in only one file")
    ap.add_argument("--prefix", action="append", default=None, metavar="PREFIX",
                    help="with --compare-upstream, compare only keys starting with "
                         "PREFIX (repeatable)")
    args = ap.parse_args()

    try:
        regenerated = generate()
    except GenerationError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.write:
        write_json(regenerated)
        print(f"wrote {VEC_FILE.relative_to(ROOT)} ({len(regenerated)} vectors)")
        return 0

    try:
        committed = load_json()
    except GenerationError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    problems = diff_values(committed, regenerated)
    if problems:
        print("correspondence vectors DRIFT:")
        print("\n".join(problems))
        print(f"({VEC_FILE.relative_to(ROOT)} is stale; run with --write for an intentional change)")
        return 1
    print(f"OK: {len(regenerated)} vectors match {VEC_FILE.name}")

    if args.compare_upstream:
        upstream_path = Path(args.compare_upstream)
        if not upstream_path.exists():
            print(f"ERROR: upstream file not found: {upstream_path}", file=sys.stderr)
            return 1
        try:
            upstream = json.loads(upstream_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            print(f"ERROR: {upstream_path} is not valid JSON: {exc}", file=sys.stderr)
            return 1
        prefixes = args.prefix or []
        keep = (lambda ks: {k: v for k, v in ks.items()
                            if any(k.startswith(p) for p in prefixes)}) if prefixes else (lambda ks: ks)
        reg_cmp = keep(regenerated)
        up_cmp = keep(upstream)
        shared = sorted(set(up_cmp) & set(reg_cmp))
        mismatches = [k for k in shared if up_cmp[k] != reg_cmp[k]]
        only_upstream = sorted(set(up_cmp) - set(reg_cmp))
        only_lean = sorted(set(reg_cmp) - set(up_cmp))
        if mismatches:
            print(f"UPSTREAM MISMATCH on {len(mismatches)} shared key(s):")
            for k in mismatches:
                print(f"  ! {k}: upstream={upstream[k]!r} lean={regenerated[k]!r}")
        if only_upstream:
            print(f"note: {len(only_upstream)} key(s) only in upstream (not covered here):")
            for k in only_upstream:
                print(f"  ? {k} = {upstream[k]!r}")
        if only_lean:
            print(f"note: {len(only_lean)} key(s) only in Lean (not in upstream):")
            for k in only_lean:
                print(f"  + {k} = {regenerated[k]!r}")
        if mismatches or (args.strict and (only_upstream or only_lean)):
            return 1
        print(f"OK: {len(shared)} shared key(s) agree with {upstream_path.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())