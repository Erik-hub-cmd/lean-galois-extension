#!/usr/bin/env python3
"""Fill STATEMENTS.template.md with the statements copied verbatim from the Lean sources.

Usage: python3 scripts/make_statements.py   (from the repository root)

A line `@@name@@` is replaced by a ```lean block with the declaration `name`: for a theorem or
lemma its statement up to `:=`, for a definition the whole definition.
"""
import os
import re
import sys

ROOTS = ["LeanGalois", "GaloisUtv"]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|inductive|abbrev|structure)\s+(\S+)")
STOP = re.compile(r"^(theorem|lemma|def|end|section|namespace|open|variable|instance|example|/-|set_option)\b")


def lean_files():
    for root in ROOTS:
        for dp, _, fs in os.walk(root):
            for f in sorted(fs):
                if f.endswith(".lean"):
                    yield os.path.join(dp, f)


def find(name):
    hits = []
    for path in lean_files():
        lines = open(path, encoding="utf-8").read().split("\n")
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if not m or m.group(2) != name:
                continue
            kind, out = m.group(1), []
            for j in range(i, len(lines)):
                s = lines[j]
                if kind in ("theorem", "lemma"):
                    if ":= by" in s:
                        k = s.find(":= by")
                    elif s.rstrip().endswith(":="):
                        k = s.rstrip().rfind(":=")
                    elif " := " in s and "let " not in s:
                        k = s.find(" := ")
                    else:
                        k = -1
                    if k >= 0:
                        head = s[:k].rstrip()
                        if head:
                            out.append(head)
                        break
                    out.append(s)
                else:
                    if j > i and (s.strip() == "" or STOP.match(s)):
                        break
                    out.append(s)
            hits.append((path, "\n".join(out)))
    if len(hits) != 1:
        sys.exit(f"{name}: found {len(hits)} declarations")
    return hits[0]


def generate():
    text = open("STATEMENTS.template.md", encoding="utf-8").read()

    def repl(m):
        path, body = find(m.group(1))
        return f"```lean\n{body}\n```\n<sub>`{path}`</sub>"

    return re.sub(r"^@@(\S+)@@$", repl, text, flags=re.M)


def main():
    open("STATEMENTS.md", "w", encoding="utf-8").write(generate())


if __name__ == "__main__":
    main()
