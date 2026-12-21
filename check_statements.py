#!/usr/bin/env python3
"""Check that Challenge.lean copies the definitions word for word and states what Solution.lean proves.

Text comparison (whitespace-normalised), run by verify.sh. Nothing here is a Lean check: the kernel
checks are `lake build`, `leanchecker` and the out-of-band axiom audit of gate/lean_gate.py, and the
statement match between Challenge.lean and Solution.lean that a registry makes is `lake comparator`.
Five negative controls at the end show that the comparison fails on a changed statement, a missing
statement, a changed definition, a Solution that differs from the Challenge, and a changed `open` context.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DEFS, CORE, RANGE = "Bounded/Defs.lean", "Bounded/Core.lean", "Bounded/Range.lean"
# public name (Challenge.lean, Solution.lean) -> source file of its backing theorem NAME_thm
BACKING = {"transfer": CORE, "pair190": CORE, "examples": CORE,
           "bounded": RANGE, "exclusion": RANGE, "excludedPositions": RANGE}
# definition -> source file
DEFINITIONS = {"deficiency": DEFS, "Good": CORE, "Target": CORE, "cap": CORE,
               "test": CORE, "Candidate": CORE, "Family": CORE}


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def blank(text):
    """Comments replaced by blank lines of the same length (declarations keep their lines)."""
    return re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)


def decl(text, name):
    """A definition, from its keyword line through its indented continuation."""
    m = re.search(r"(?m)^(?:noncomputable )?def " + re.escape(name) + r"(?![\w.'])", text)
    assert m, "definition %s not found" % name
    lines = text[m.start():].split("\n")
    out = [lines[0]]
    for i, l in enumerate(lines[1:]):
        if l.startswith((" ", "\t")) or (not l.strip() and i + 2 < len(lines) and lines[i + 2].startswith((" ", "\t"))):
            out.append(l)
        else:
            break
    return norm("\n".join(out))


def documented_block(text, name):
    """A definition together with the doc comment right above it, exactly as written (None without one)."""
    lines = text.split("\n")
    i = next(n for n, l in enumerate(lines) if re.match(r"^(?:noncomputable )?def %s(?![\w.'])" % re.escape(name), l))
    if not i or lines[i - 1].strip() != "-/":
        return None                                  # the doc comment, if any, ends right above the definition
    start = i - 1
    while not lines[start].startswith("/--"):        # back to the opener of that doc comment
        start -= 1
        assert i - start < 500, "no doc comment opener above %s" % name
    end = i + 1
    while end < len(lines) and lines[end].startswith((" ", "\t")):
        end += 1
    return "\n".join(lines[start:end])


def opens_at(text, pattern):
    """The `open` lines in effect at the first declaration matching `pattern`: those of its section,
    namespace and file (a `section`, `namespace` or `... section` line opens a scope, `end` closes one)."""
    text = blank(text)
    m = re.search(pattern, text, re.M)
    assert m, pattern
    stack = [[]]
    for l in text[:m.start()].split("\n"):
        s = l.strip()
        if re.match(r"^(namespace\s+\S+|(?:@\[[^\]]*\]\s+)?(?:public\s+)?section\b)", s):
            stack.append([])
        elif re.match(r"^end\b", s):
            assert len(stack) > 1, "unbalanced `end` before %s" % pattern
            stack.pop()
        elif re.match(r"^open\b", s) and not s.endswith(" in"):
            stack[-1].append(s)
    return [x for scope in stack for x in scope]


def challenge_statements(text):
    """name -> statement of every `theorem NAME ... := by / sorry` of Challenge.lean."""
    return {m.group(1): norm(m.group(2)) for m in
            re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", blank(text), re.S)}


def solution_statements(text):
    """name -> statement of every `theorem NAME ... := / NAME_thm ...` of Solution.lean."""
    return {m.group(1): norm(m.group(2)) for m in
            re.finditer(r"(?m)^theorem (\w+) (.*?) :=\n  \1_thm[^\n]*$", blank(text), re.S)}


def backing_statement(src, name):
    m = re.search(r"(?m)^theorem " + re.escape(name) + r"_thm(?![\w.'])(.*?):= by$", blank(src), re.S)
    assert m, "%s: missing %s_thm" % (BACKING[name], name)
    return norm(m.group(1))


def check(challenge_text, solution_text, root=ROOT):
    challenge, solution = blank(challenge_text), blank(solution_text)

    # 1. the definitions the statements reach: Challenge.lean == source file, `open` context included;
    #    the upstream definition is identical together with its doc comment
    for name, source in DEFINITIONS.items():
        src = (root / source).read_text(encoding="utf-8")
        assert decl(src, name) == decl(challenge, name), \
            "Challenge.lean: definition %s differs from %s" % (name, source)
        assert opens_at(challenge_text, r"^(?:noncomputable )?def %s(?![\w.'])" % re.escape(name)) == \
            opens_at(src, r"^(?:noncomputable )?def %s(?![\w.'])" % re.escape(name)), \
            "Challenge.lean: definition %s is not in the `open` context of %s" % (name, source)
    print("PASS: the %d definitions are identical in Challenge.lean and the project files, "
          "in the same `open` contexts" % len(DEFINITIONS))
    upstream = documented_block((root / DEFS).read_text(encoding="utf-8"), "deficiency")
    assert upstream is not None and upstream == documented_block(challenge_text, "deficiency"), \
        "Challenge.lean: deficiency and its doc comment differ from %s" % DEFS
    print("PASS: deficiency is identical to %s, doc comment included" % DEFS)

    # 2. the statements: Challenge.lean == Solution.lean == backing theorem, `open` context included
    c = challenge_statements(challenge_text)
    s = solution_statements(solution_text)
    expected = sorted(BACKING)
    assert sorted(c) == expected, "Challenge.lean states %s" % sorted(c)
    assert sorted(s) == expected, "Solution.lean proves %s" % sorted(s)
    for name in expected:
        src = (root / BACKING[name]).read_text(encoding="utf-8")
        b = backing_statement(src, name)
        assert c[name] == s[name] == b, (name, c[name], s[name], b)
        pc = opens_at(challenge_text, r"^theorem %s(?![\w.'])" % re.escape(name))
        ps = opens_at(solution_text, r"^theorem %s(?![\w.'])" % re.escape(name))
        pb = opens_at(src, r"^theorem %s_thm(?![\w.'])" % re.escape(name))
        assert pc == ps == pb, (name, pc, ps, pb)
    print("PASS: the %d statements are identical in Challenge.lean, Solution.lean and the backing "
          "theorems, in the same `open` contexts" % len(expected))


def mutate(pattern, repl):
    """A control that replaces the first match of `pattern` (it must exist)."""
    def apply(text):
        out, n = re.subn(pattern, repl, text, count=1, flags=re.M | re.S)
        assert n == 1, "control found nothing to change: %s" % pattern
        return out
    return apply


def main(root=ROOT):
    challenge_text = (root / "Challenge.lean").read_text(encoding="utf-8")
    solution_text = (root / "Solution.lean").read_text(encoding="utf-8")
    check(challenge_text, solution_text, root)
    if "--no-controls" in sys.argv:
        return
    # negative controls: each changed copy must be rejected
    controls = [
        ("a changed statement (201 <= k -> 202 <= k in bounded)", "challenge",
         mutate(r"(^theorem bounded \{k n : ℕ\} \(lo : )201( ≤ k\))", r"\g<1>202\g<2>")),
        ("a missing statement (examples dropped)", "challenge",
         mutate(r"^/--[^\n]*examples_thm[^\n]*\ntheorem examples .*?:= by\n  sorry\n\n", "")),
        ("a changed definition (k < p -> k <= p in Good)", "challenge",
         mutate(r"n\.choose k → k < p", "n.choose k → k ≤ p")),
        ("Solution differing from Challenge (k + 10^9 -> k + 10^9 + 1 in exclusion)", "solution",
         mutate(r"\(hb : n ≤ k \+ 1000000000\)", "(hb : n ≤ k + 1000000001)")),
        ("a changed `open` context (open Nat Erdos1093 dropped in Solution.lean)", "solution",
         mutate(r"\nopen Nat Erdos1093\n", "\n")),
    ]
    for label, which, change in controls:
        c2 = change(challenge_text) if which == "challenge" else challenge_text
        s2 = change(solution_text) if which == "solution" else solution_text
        try:
            check(c2, s2, root)
        except AssertionError as e:
            print("PASS: negative control rejected (%s): %s" % (label, str(e)[:110]))
        else:
            raise AssertionError("negative control NOT rejected: %s" % label)


if __name__ == "__main__":
    main()
