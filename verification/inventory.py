#!/usr/bin/env python3
"""Display Lean's inferred types and source positions for a built project.

Run from the root with python3 verification/inventory.py lower-limit.
Output is Markdown on stdout. Only the local, already built Lean project
is needed. No proof results are inferred from the index.
"""
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROJECTS = json.loads((HERE / "projects.json").read_text(encoding="utf-8"))


def get_info(slug):
    plan = PROJECTS[slug]
    base = ROOT / "projects" / slug
    modules = {}
    manifest = (base / "SHA256SUMS").read_text(encoding="utf-8")
    for line in manifest.splitlines():
        p = line.split("  ", 1)[1]
        if p.endswith(".lean") and not p.startswith("bridge/"):
            modules[p[:-5].replace("/", ".")] = p
    if len(modules) != plan["modules"]:
        raise ValueError(f"{slug} has a different number of modules")
    prelude = (HERE / "TargetInfo.lean").read_text(encoding="utf-8")
    names = plan["targets"]
    if not all(re.fullmatch(r"[\w.']+", n) for n in names):
        raise ValueError("Invalid name")
    prelude = prelude.replace("import Lean", "import Lean\n\ndef reportModules : Array String := #" +
                              json.dumps(list(modules), ensure_ascii=False))
    calls = [f"#eval show MetaM Unit from reportTarget reportModules `{name}" for name in names]
    script = "\n".join(["import " + plan["entry"], prelude, *calls, ""])
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=base,
                          input=script, encoding="utf-8", stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        proc.check_returncode()
    rows = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith('{"')]
    if [row["name"] for row in rows] != names:
        raise ValueError("The declaration list differs from the release list")
    return base, modules, rows


def show(slug):
    base, modules, rows = get_info(slug)
    prefix = f"../../projects/{slug}/"

    def link(d):
        file = modules[d["module"]]
        return f"[`{d['name']}`]({prefix}{file}#L{d['line']})"

    print(f"# Statements in {slug}\n")
    print(f"[Project]({prefix}) · [All statements](README.md) · "
          "[How to check](../../VERIFICATION.md)\n")
    print(f"Lean reported these {len(rows)} types after importing `{PROJECTS[slug]['entry']}`. "
          "The theorem names link to their declarations. A short name can stand for "
          "a long proposition. Follow the definition links for the full "
          "quantifiers and assumptions. Lean’s display omits some implicit arguments.\n")
    for i, d in enumerate(rows, 1):
        print(f"## {i}. {link(d)}\n")
        print(f"```lean\n{d['type']}\n```")
        if i < len(rows) or d["refs"]:
            print()
        refs = sorted(d["refs"], key=lambda r: (r["module"], r["line"]))
        if refs:
            print("Local references include " + ", ".join(map(link, refs)) + ".")
            if i < len(rows):
                print()
        questions = [r for r in refs if r["module"] in ("Questions", "Question")]
        if len(questions) == 1:
            ref = questions[0]
            text = (base / modules[ref["module"]]).read_text(encoding="utf-8").splitlines()
            block = text[ref["line"]-1:ref["end"]]
            if 1 < len(block) <= 42 and "def " in block[0]:
                if i == len(rows):
                    print()
                print("<details>\n<summary>Read the definition in the question file</summary>\n")
                print("```lean\n" + "\n".join(block).rstrip() + "\n```\n\n</details>")
                if i < len(rows):
                    print()


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in PROJECTS:
        raise SystemExit("Supply one of " + ", ".join(PROJECTS))
    show(sys.argv[1])
