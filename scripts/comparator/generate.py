#!/usr/bin/env python3
"""Reproduce the shared definitions and the statements from the library.

Run from the package root after building Solution. The default checks the
committed files without changing them. PyYAML reads the same claims file as
lean-pkg. No statement comes from a pretty-printer.
"""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

import yaml


PROJECT = "TetrominoDeposition"
COPY = "TetrominoDepositionDefs"
AUDIT = "TetrominoDepositionAudit"
SPANS = "scripts/comparator/CopySpans.lean"


def plan(text):
    """Keep the outer range of each reached command, including inductive constructors."""
    reached = defaultdict(set)
    declared = defaultdict(dict)
    parents = defaultdict(list)
    for record in text.splitlines():
        tag, name, module, a, b = record.split("\t")
        if tag not in ("REACH", "ALL") or not module.startswith(PROJECT + "."):
            raise ValueError(record)
        if a == "-":
            if not re.search(r"\._proof_\d+$", name):
                parents[module].append(name)
            continue
        span = (int(a), int(b))
        if tag == "ALL":
            declared[module][name] = span
        else:
            reached[module].add(span)
    for module, children in parents.items():
        for name in children:
            parent = name
            while "." in parent:
                parent = parent.rsplit(".", 1)[0]
                if parent in declared[module]:
                    reached[module].add(declared[module][parent])
                    break
            else:
                raise ValueError(f"No source declaration for {name}")
    if not reached or set(reached) != set(declared):
        raise ValueError("The reachable declarations and source files disagree")
    # Module loading order varies with the importer. Sort the source files
    # by their own dependencies so any importer yields identical bytes.
    for module in dependency_order(declared):
        table = declared[module]
        outer = {}
        for a, b in sorted(reached[module], key=lambda r: (r[0], -r[1])):
            if not outer or a > next(reversed(outer.values())):
                outer[a] = b
            elif b > next(reversed(outer.values())):
                raise ValueError(f"Overlapping commands in {module}")
        yield module, outer, table


def dependency_order(modules):
    ordered = []
    seen = set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        path = Path(module.replace(".", "/") + ".lean")
        for line in path.read_text(encoding="utf-8").splitlines():
            match = re.fullmatch(r"(?:public )?import (TetrominoDeposition\.\S+)", line)
            if match:
                visit(match[1])
        if module in modules:
            ordered.append(module)

    for module in sorted(modules):
        visit(module)
    return ordered


def copy_name(text):
    return re.sub(r"(?<!\w)" + PROJECT + r"(?!\w)", COPY, text)


def fragment(module, selected, table):
    """Preserve namespaces, binders and notation scopes local to each source."""
    path = Path(module.replace(".", "/") + ".lean")
    src = [""] + path.read_text(encoding="utf-8").splitlines()
    imports = [m[1] for line in src
               if (m := re.fullmatch(r"(?:public )?import (Mathlib\.\S+)", line))]
    inside = {i for a, b in table.values() for i in range(a, b + 1)}
    out = [f"-- From {path}", "section"]
    stack = [""]
    i = src.index("@[expose] public section") + 1
    while i <= max(selected.values()):
        line = src[i]
        if i in selected:
            block = "\n".join(src[i:selected[i] + 1])
            block = re.sub(r"^/--.*?-/\s*", "", block, count=1, flags=re.S)
            block = re.sub(r"(?m)^ *-- [^\n]*\n", "", block)
            if not re.match(r"^(?:(?:noncomputable|public) )*(def|abbrev|inductive|instance) ", block):
                raise ValueError(f"Unexpected selected command in {module} at line {i}")
            if i > 1 and src[i - 1].startswith("open ") and src[i - 1].endswith(" in"):
                block = src[i - 1] + "\n" + block
            out.extend(["", copy_name(block)])
            i = selected[i] + 1
            continue
        i += 1
        if i - 1 in inside or not line or line.endswith(" in"):
            continue
        if line.startswith(("namespace ", "section ", "noncomputable section")):
            stack.append(line.split()[-1] if line != "noncomputable section" else "")
            out.append("")
        elif line == "end" or line.startswith("end "):
            if stack.pop() != line[3:].strip():
                raise ValueError(f"Unbalanced scope in {module}")
            out.append("")
        elif line.startswith("variable "):
            out.append("")
            while i < len(src) and src[i].startswith("  "):
                line += "\n" + src[i]
                i += 1
        elif not line.startswith(("open ", "universe ", "set_option ")):
            continue
        out.append(copy_name(line))
    out.append("")
    for scope in reversed(stack):
        out.append("end " + copy_name(scope) if scope else "end")
    return imports, "\n".join(out)


def definitions(modules):
    imports = set()
    parts = []
    for module, selected, table in modules:
        deps, source = fragment(module, selected, table)
        imports.update(deps)
        parts.append(source)
    head = ["/- Shared definitions for the comparator. Generated by scripts/comparator/generate.py. -/",
            "module", ""]
    head.extend("public import " + x for x in sorted(imports))
    head.extend(["", "@[expose] public section", ""])
    return "\n".join(head) + "\n" + "\n\n".join(parts) + "\n"


def configured(claims_file):
    """The configuration must cover the reusable theorem claims exactly once."""
    doc = yaml.safe_load(Path(claims_file).read_text(encoding="utf-8"))
    rows = [d for d in doc["claims"] if d["status"] == "reusable" and d["kind"] == "theorem"]
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    names = config["theorem_names"]
    by_name = {AUDIT + "." + d["decl"]: d for d in rows}
    if len(names) != len(rows) or len(set(names)) != len(rows) or set(names) != set(by_name):
        raise ValueError("Challenge theorem names and reusable claims disagree")
    return [by_name[n] for n in names]


def headers(rows, modules):
    """Qualify the project identifiers in the original theorem types."""
    lookup = defaultdict(set)
    for module, selected, table in modules:
        for name, (a, b) in table.items():
            if selected.get(a) == b:
                lookup[name.rsplit(".", 1)[-1]].add(name)
    for row in rows:
        decl = row["decl"]
        short = decl.rsplit(".", 1)[-1]
        text = Path(row["file"]).read_text(encoding="utf-8")
        pattern = (r"^(?:public )?theorem\s+" + re.escape(short)
                   + r"(\.\{[\w, ]+\})?\s*:\s*(.+?)(?=\s*:=)")
        (explicit, raw), = re.findall(pattern, text, re.M | re.S)
        parameters = [u.strip() for group in re.findall(r"\.\{([\w, ]+)\}", raw)
                      for u in group.split(",") if not u.strip().isdigit()]
        levels = explicit or (".{" + ",".join(dict.fromkeys(parameters)) + "}" if parameters else "")

        def qualify(match):
            word = match[0]
            if word not in lookup:
                return word
            name, = lookup[word]
            return copy_name(name)

        statement = re.sub(r"\b[A-Za-z]\w*\b", qualify, raw)
        if COPY + "." not in statement:
            raise ValueError(f"Unresolved statement {decl}")
        yield decl, levels, statement


def challenge(items):
    parts = ["/- Statements over the shared copies. The proof holes are intentional here. -/\n"
             "import ChallengeDefs\n\nopen MeasureTheory"]
    for decl, levels, statement in items:
        parts.append(f"theorem {AUDIT}.{decl}{levels} :\n    {statement} := by\n  sorry")
    return "\n\n".join(parts) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--claims", default="claims.yaml", type=Path)
    parser.add_argument("--spans", type=Path, help="read an existing CopySpans listing")
    parser.add_argument("--write", action="store_true", help="replace the two generated files")
    args = parser.parse_args()
    rows = configured(args.claims)
    if args.spans:
        listing = args.spans.read_text(encoding="utf-8")
    else:
        listing = subprocess.check_output(["lake", "env", "lean", "--run", SPANS, "Solution",
                                            *[row["decl"] for row in rows]], text=True)
    modules = list(plan(listing))
    items = list(headers(rows, modules))
    for file, text in [("ChallengeDefs.lean", definitions(modules)),
                       ("Challenge.lean", challenge(items))]:
        path = Path(file)
        if args.write:
            path.write_bytes(text.encode())
        elif path.read_bytes() != text.encode():
            raise SystemExit(f"Generated file differs from {file}")
    count = sum(len(selected) for _, selected, _ in modules)
    print(f"{len(items)} statements and {count} declarations from {len(modules)} modules")


if __name__ == "__main__":
    main()
