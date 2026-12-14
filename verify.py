#!/usr/bin/env python3
"""Check one portable Lean project, or verify file digests across projects.

Usage and trust assumptions are explained in VERIFICATION.md.
Nothing is downloaded by the files mode. Build commands execute the code
of the checked-out project and its dependencies. Use a disposable directory.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent
PROJECTS = json.loads((ROOT / "verification/projects.json").read_text(encoding="utf-8"))
FOUNDATION = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_files(base, plan):
    catalog = base / "SHA256SUMS"
    require(digest(catalog) == plan["manifest"], f"Changed manifest in {base.name}")
    hashed = set()
    for line in catalog.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        p = base / name
        require(not p.is_symlink() and p.resolve().is_relative_to(base.resolve()),
                f"Path escapes project or is a symbolic link: {name}")
        require(name not in hashed and digest(p) == expected, f"Bad hash or duplicate: {name}")
        hashed.add(name)
    cfg = json.loads((base / "nanoda.json").read_text(encoding="utf-8"))
    require(cfg["unpermitted_axiom_hard_error"] is True and
            set(cfg["permitted_axioms"]) == FOUNDATION and cfg["use_stdin"] is True,
            "The kernel policy changed")
    targets = plan["targets"]
    require(len(targets) == len(set(targets)) and all(
        re.fullmatch(r"[\w.']+", n) for n in targets), "Bad target list")
    proof_modules = {f[:-5].replace("/", ".") for f in hashed
                     if f.endswith(".lean") and not f.startswith("bridge/")}
    require(len(proof_modules) == plan["modules"], "Unexpected module count")
    for field in ("check", "combined"):
        if field in plan:
            path, count = ((plan["check"], plan["declarations"]) if field == "check"
                           else ("checks/combined.txt", plan["combined"]))
            require(f"Checked {count} declarations with no errors" in
                    (base / path).read_text(encoding="utf-8"), f"Missing record in {path}")
    if "applications" in plan:
        require((base / "clients.txt").read_text().split() == plan["applications"],
                "Unexpected list of applications")
    if (base / "targets.txt").exists():
        require((base / "targets.txt").read_text().split() == targets,
                "Unexpected list of proof targets")
    print(f"{base.name}: {len(hashed)} file digests OK. "
          f"{len(targets)} targets, {len(proof_modules)} local modules.", flush=True)
    return proof_modules


def run(cmd, base, **kw):
    print("+", *cmd, flush=True)
    return sp.run(cmd, cwd=base, check=True, **kw)


def build(base, plan, modules):
    run(["lake", "build", "+" + plan["entry"]], base)
    commands = ["import " + plan["entry"]] + ["#print axioms " + n for n in plan["targets"]]
    result = run(["lake", "env", "lean", "--stdin"], base, text=True, encoding="utf-8",
                 input="\n".join(commands) + "\n", stdout=sp.PIPE, stderr=sp.STDOUT)
    print(result.stdout, end="", flush=True)
    seen = set()
    for name, deps in re.findall(
            r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            result.stdout):
        axioms = {s.strip() for s in deps.split(",") if s.strip()}
        require(axioms <= FOUNDATION, f"Additional axioms for {name}: {axioms - FOUNDATION}")
        seen.add(name)
    require(seen == set(plan["targets"]), f"Unexpected target names: {seen ^ set(plan['targets'])}")
    result = run(["lake", "env", "leanchecker", "-v", *plan["replay"]], base,
                 text=True, encoding="utf-8", stdout=sp.PIPE, stderr=sp.STDOUT)
    print(result.stdout, end="", flush=True)
    checked = set(re.findall(r"^replaying (\S+)", result.stdout, re.M))
    require(checked == modules, f"Different replay set: {checked ^ modules}")
    print(f"Imported {len(seen)} named declarations. Replayed {len(checked)} modules.", flush=True)


def tool(name):
    value = os.environ.get(name)
    require(value and Path(value).is_absolute() and Path(value).is_file(),
            f"Set {name} to the absolute path to the executable")
    return value


def kernel(base, plan):
    # Feed the proof directly into Nanoda without storing a large uncompressed file.
    export = ["lake", "env", tool("LEAN4EXPORT"), plan["entry"], "--", *plan["targets"]]
    check = [tool("NANODA"), "nanoda.json"]
    print(f"Exporting {len(plan['targets'])} targets to Nanoda.", flush=True)
    with sp.Popen(export, cwd=base, stdout=sp.PIPE) as producer:
        with sp.Popen(check, cwd=base, stdin=producer.stdout, stdout=sp.PIPE) as consumer:
            producer.stdout.close()
            output = consumer.communicate()[0].decode("utf-8")
            print(output, end="", flush=True)
            require(consumer.returncode == 0, f"Checker exited {consumer.returncode}")
        require(producer.wait() == 0, "Proof export failed")
    match = re.search(r"Checked (\d+) declarations with no errors", output)
    require(match, "Missing independent check confirmation")
    if "declarations" in plan:
        require(int(match[1]) == plan["declarations"], "Checked size differs from release")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["files", "lean", "kernel", "linked"])
    parser.add_argument("project", nargs="?", choices=list(PROJECTS))
    parser.add_argument("--cache", action="store_true", help="Run lake exe cache get before the build")
    args = parser.parse_args()
    if args.mode != "files" and not args.project:
        parser.error("Choose one project to build")
    if args.cache and args.mode == "files":
        parser.error("--cache requires a build")
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    os.environ.setdefault("RUST_MIN_STACK", "134217728")
    work = [args.project] if args.project else list(PROJECTS)
    for project in work:
        base = ROOT / "projects" / project
        plan = PROJECTS[project]
        modules = check_files(base, plan)
        if args.mode == "files":
            continue
        if args.mode == "linked":
            require("combined" in plan, "This project has no separate proof export to join")
        if args.mode in ("kernel", "linked"):
            tool("LEAN4EXPORT")
            tool("NANODA")
        if args.cache:
            run(["lake", "exe", "cache", "get"], base)
        build(base, plan, modules)
        if args.mode == "kernel":
            kernel(base, plan)
        elif args.mode == "linked":
            run(["bash", "check.sh", "rebuild"], base)
        check_files(base, plan)
    print(f"{args.mode} passed for {len(work)} project(s).")


if __name__ == "__main__":
    try:
        main()
    except sp.CalledProcessError as e:
        if e.stdout:
            print(e.stdout, file=sys.stderr)
        raise
