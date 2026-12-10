#!/usr/bin/env python3
"""Prose <-> corpus reconciliation for verified-economics.

The axiom gate (scripts/check.sh) speaks only for `.lean` files. Everything README.md
and docs/ say ABOUT those files is a citation whose source is the file, and until now
it was verified by me remembering to look. These rules close the part of that gap I
can close mechanically. Each rule exists because of a failure that actually happened
or very nearly did.

P1  A fold-out names the file it shows, and every declaration it shows is that file's,
    byte-identical modulo whitespace and the house `:=` cut. PREFIX IS NOT PASS: a quote
    that stops short of the file's statement is legal only if the file continues with
    `:=` at that point -- otherwise the quote dropped a hypothesis or a conjunct, which
    is how a truncated theorem once shipped in a fold-out. The section's own
    "(N results)" count must equal what it actually shows.
P1b docs/ledger.md's declaration column must be declarations.
P1c Every theorem the corpus counts must be quoted in some fold-out. A result that is
    in the headline number but nowhere a reader can see it is a number, not a claim.
P2  The headline count reconciles with the PER-FILE numbers stated in the README, and
    each of those with the file it names -- never with a glob. A glob total stays right
    when two per-file numbers go wrong in opposite directions.
P3  No visible paragraph may claim a quotation is verbatim while carrying the warning
    sign that marks a reconstructed source. docs/citations.md did exactly that.
P4  The headline's spelled-out theorem count must equal the machine-readable marker.
    The two live in the same paragraph and nothing reconciled them; a landing that
    bumped the marker left the words stating the old number.

Exit 0 = every prose claim resolves to an artifact. Exit 1 = at least one does not.
"""
import argparse
import pathlib
import re
import sys

DECL_HEAD = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:public\s+)?(?:noncomputable\s+|private\s+|protected\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance)\s+"
    r"([^\s:=(,{\[]+)"
    r"(?=\s*(?:[=(:,{\[]|where$|$))"
)
COUNTED = ("theorem", "lemma")
FILE_MENTION = re.compile(r"`((?:Econ|Verified)/[A-Za-z0-9_]+\.lean)`")
WARN = "\N{WARNING SIGN}"


def code_mask(lines):
    """True on lines carrying code, so docstring prose that starts with 'theorem'
    at column 0 cannot be mistaken for a declaration -- the exact false positive
    that inflated my first version of this checker by two phantom theorems."""
    mask, depth = [], 0
    for line in lines:
        i, code = 0, False
        while i < len(line):
            if depth > 0:
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
                continue
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif line.startswith("--"):
                break
            else:
                code = True
                i += 1
        mask.append(code)
    return mask

VERBATIM_CLAIMS = [
    "verbatim", "word for word", "exactly as written", "quote exactly",
    "near-verbatim", "in his own words", "in their own words", "in his words",
    "in her own words", "quoted exactly", "his own words",
]
# language that limits a quotation claim to what it can actually cover. A paragraph
# carrying these has already done the disclosure P3 is asking for.
QUALIFIERS = [
    "reconstruct", "not recoverable", "re-verify", "re-check", "check the pdf",
    "not verified", "lossy extraction", "recovered from", "glyph",
]


def norm(text):
    text = re.sub(r"@\[[^\]]*\]\s*", "", text)          # attributes are not claims
    text = "\n".join(re.sub(r"\s+--.*$", "", l) for l in text.split("\n"))
    return re.sub(r"\s+", " ", text).strip()


def strip_attrs(text):
    """Drop a leading `@[...] ` attribute prefix, whether it sits on its own line or
    inline before `def` -- deleting the whole line would eat the declaration head."""
    return "\n".join(re.sub(r"^@\[[^\]]*\]\s*(?=\S)", "", l) for l in text.split("\n"))


def statement_part(text):
    i = text.find(":=")
    return text[:i].strip() if i >= 0 else text.strip()


def words_to_int(phrase):
    """Read an English number-word phrase ('One hundred and eighty-two') as an int, or
    None if it holds a word this cannot parse. Returning None rather than a wrong number
    is the point: P4 would rather fail loudly on an unreadable headline than compare a
    miscount it invented."""
    s = phrase.lower().replace("-", " ")
    units = {"zero": 0, "one": 1, "two": 2, "three": 3, "four": 4, "five": 5, "six": 6,
             "seven": 7, "eight": 8, "nine": 9, "ten": 10, "eleven": 11, "twelve": 12,
             "thirteen": 13, "fourteen": 14, "fifteen": 15, "sixteen": 16,
             "seventeen": 17, "eighteen": 18, "nineteen": 19}
    tens = {"twenty": 20, "thirty": 30, "forty": 40, "fifty": 50, "sixty": 60,
            "seventy": 70, "eighty": 80, "ninety": 90}
    total = current = 0
    seen = False
    for w in s.split():
        if w == "and":
            continue
        if w in units:
            current += units[w]; seen = True
        elif w in tens:
            current += tens[w]; seen = True
        elif w == "hundred":
            current = (current or 1) * 100; seen = True
        elif w in ("thousand", "million"):
            scale = 1000 if w == "thousand" else 1000000
            total += (current or 1) * scale; current = 0; seen = True
        else:
            return None
    return total + current if seen else None


def parse_source(path):
    """name -> {kind, text}: text runs from the declaration head to its end."""
    lines = path.read_text(encoding="utf-8").split("\n")
    mask = code_mask(lines)
    heads = [i for i, l in enumerate(lines) if mask[i] and DECL_HEAD.match(l)]
    out = {}
    for k, i in enumerate(heads):
        end = heads[k + 1] if k + 1 < len(heads) else len(lines)
        chunk = lines[i:end]
        for p, line in enumerate(chunk):
            if p and (line.startswith("#print") or line.startswith("/-!")
                      or line.startswith("/--") or line.startswith("--")):
                chunk = chunk[:p]
                break
        m = DECL_HEAD.match(lines[i])
        out[m.group(2)] = {"kind": m.group(1), "text": "\n".join(chunk).strip()}
    return out


def parse_fences(text):
    """Every ```lean fence, split into the declarations it shows."""
    out = []
    for fence in re.findall(r"```lean\n(.*?)\n```", text, re.S):
        lines = fence.split("\n")
        heads = [i for i, l in enumerate(lines) if DECL_HEAD.match(l)]
        for k, i in enumerate(heads):
            end = heads[k + 1] if k + 1 < len(heads) else len(lines)
            for p, line in enumerate(lines[i:end]):
                if p and line.lstrip().startswith("--"):
                    end = i + p          # a prose comment ends the quoted declaration
                    break
            m = DECL_HEAD.match(lines[i])
            out.append({"kind": m.group(1), "name": m.group(2),
                        "text": "\n".join(lines[i:end]).strip()})
    return out


def sections(md):
    parts = re.split(r"(?m)^(#{2,3} .*)$", md)
    return [(parts[i].strip(), parts[i + 1]) for i in range(1, len(parts) - 1, 2)]


def compare(quoted, source_text, kind):
    """Return None if the quote is the file's declaration, else a reason string.
    Theorems are compared on their STATEMENT (fold-outs cut at `:=`); definitions are
    compared in full, body included -- cutting a def at `:=` on one side only would
    flag every definition in the corpus."""
    want_src = strip_attrs(source_text)
    if kind in COUNTED:
        want = norm(statement_part(want_src))
        got = norm(statement_part(strip_attrs(quoted)))
    else:
        want = norm(want_src)
        got = norm(strip_attrs(quoted))
    if got == want:
        return None
    if want.startswith(got) and len(got) < len(want):
        tail = want[len(got):].strip()
        if tail.startswith(":="):
            return None            # house convention: statements are cut at `:=`
        return f"TRUNCATED, the file continues with {tail[:110]!r}"
    if got.startswith(want):
        return f"carries text the file does not have: {got[len(want):][:110]!r}"
    i = next((j for j in range(min(len(got), len(want))) if got[j] != want[j]), 0)
    return (f"differs at char {i}\n        file: ...{want[max(0, i - 40):i + 70]!r}\n"
            f"        quote: ...{got[max(0, i - 40):i + 70]!r}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--prose-root", default=".")
    ap.add_argument("--corpus-root", default=".")
    args = ap.parse_args()
    prose, corpus = pathlib.Path(args.prose_root), pathlib.Path(args.corpus_root)

    readme_p = prose / "README.md"
    if not readme_p.exists():
        print(f"  FAIL P1: no README.md under {prose}")
        return 1
    readme = readme_p.read_text(encoding="utf-8")

    sources = {}
    for pat in ("Econ/*.lean", "Verified/*.lean"):
        for f in sorted(corpus.glob(pat)):
            rel = str(f.relative_to(corpus))
            decls = parse_source(f)
            sources[rel] = {"decls": decls,
                            "counted": {n for n, d in decls.items() if d["kind"] in COUNTED}}
    if not sources:
        print(f"  FAIL: no corpus .lean files under {corpus} -- this check is blind")
        return 1
    owner = {n: rel for rel, s in sources.items() for n in s["decls"]}
    fails = 0

    # ------------------------------------------------------------------ P1 fold-outs
    print("== P1 each fold-out is the file it names ==")
    foldout_shown = {}
    foldout_sections = 0
    for heading, body in sections(readme):
        fences = list(re.finditer(r"```lean\n.*?\n```", body, re.S))
        fences = [fz for fz in fences if parse_fences(fz.group(0))]
        if not fences:
            continue
        foldout_sections += 1
        label = heading[:64]
        shown_counted = set()
        for fz in fences:
            blocks = parse_fences(fz.group(0))
            # each code block belongs to the file named nearest before it (house
            # convention: "File: [`Econ/X.lean`](Econ/X.lean)." then the block),
            # falling back to the first file named after it
            before = [f for f in FILE_MENTION.findall(body[:fz.start()]) if f in sources]
            after = [f for f in FILE_MENTION.findall(body[fz.end():]) if f in sources]
            rel = before[-1] if before else (after[0] if after else None)
            if rel is None:
                print(f"  FAIL P1 [{label}]: a fold-out shows {len(blocks)} declaration(s) "
                      f"but no corpus file is named beside it, so nothing in it can be "
                      f"traced to a source")
                fails += 1
                continue
            src = sources[rel]
            for b in blocks:
                foldout_shown.setdefault(rel, set()).add(b["name"])
                if b["name"] not in src["decls"]:
                    other = owner.get(b["name"])
                    print(f"  FAIL P1 [{label}] {b['name']}: shown under {rel} but that "
                          f"file does not declare it"
                          + (f" (it lives in {other})" if other else " -- it exists nowhere"))
                    fails += 1
                    continue
                d = src["decls"][b["name"]]
                why = compare(b["text"], d["text"], d["kind"])
                if why:
                    print(f"  FAIL P1 [{label}] {b['name']}: quote does not match {rel} "
                          f"-- {why}")
                    fails += 1
                if d["kind"] in COUNTED:
                    shown_counted.add(b["name"])
        claim = re.search(r"<summary><b>Exact statement and axioms \((\d+) results\)</b>", body)
        if claim and int(claim.group(1)) != len(shown_counted):
            print(f"  FAIL P1 [{label}]: the fold-out says {claim.group(1)} results and "
                  f"shows {len(shown_counted)}")
            fails += 1
    if not foldout_sections:
        print("  FAIL P1: README contains no fold-out blocks -- nothing to trace")
        fails += 1

    # ----------------------------------------------------------------- P1c coverage
    print("== P1c every counted theorem is quoted somewhere in the README ==")
    hidden = []
    for rel, s in sources.items():
        miss = sorted(s["counted"] - foldout_shown.get(rel, set()))
        if miss:
            hidden.append((rel, miss))
    if hidden:
        for rel, miss in hidden:
            print(f"  FAIL P1c {rel}: {len(miss)} counted theorem(s) appear in no fold-out: "
                  f"{miss[:8]}{' ...' if len(miss) > 8 else ''}")
        fails += 1
    elif foldout_sections:
        tot = sum(len(s["counted"]) for s in sources.values())
        print(f"  OK: all {tot} counted theorems are quoted in a fold-out")

    # --------------------------------------------------------------------- P2 counts
    print("== P2 headline == per-file numbers == the files ==")
    marker = re.search(r"<!--\s*theorem-count:\s*(\d+)\s*-->", readme)
    if not marker:
        print("  FAIL P2: README has no '<!-- theorem-count: N -->' marker")
        fails += 1
    stated = {}
    for m in re.finditer(r"`((?:Econ|Verified)/[A-Za-z0-9_]+\.lean)`\s*(?:\((\d+)\))?", readme):
        rel, n = m.group(1), m.group(2)
        if n is not None:
            stated.setdefault(rel, set()).add(int(n))
    total = 0
    for rel, s in sorted(sources.items()):
        if rel not in stated:
            print(f"  FAIL P2: {rel} declares {len(s['counted'])} results but the README "
                  f"never states a number for it, so the headline does not decompose")
            fails += 1
            continue
        nums = stated[rel]
        if len(nums) > 1:
            print(f"  FAIL P2: README states {sorted(nums)} different counts for {rel}")
            fails += 1
        n = next(iter(nums))
        if n != len(s["counted"]):
            print(f"  FAIL P2: README says {rel} has {n} results; the file declares "
                  f"{len(s['counted'])}")
            fails += 1
        total += n
    for rel in sorted(set(stated) - set(sources)):
        print(f"  FAIL P2: README gives a count for {rel}, which is not in the corpus")
        fails += 1
    if marker:
        claim, real = int(marker.group(1)), sum(len(s["counted"]) for s in sources.values())
        if claim != real:
            print(f"  FAIL P2: headline claims {claim}, corpus declares {real}")
            fails += 1
        elif claim != total:
            print(f"  FAIL P2: headline {claim} and the files {real} agree, but the "
                  f"per-file numbers in the README add to {total} -- they match by luck, "
                  f"not by construction")
            fails += 1
        else:
            print(f"  OK: headline {claim} == files {real} == per-file numbers {total}, "
                  f"across all {len(sources)} corpus files")

    # ------------------------------------------------------------------- P1b ledger
    print("== P1b docs/ledger.md names ==")
    ledger = prose / "docs/ledger.md"
    if ledger.exists():
        rows = re.findall(
                r"(?m)^\|\s*`([^`\s]+)`\s*\|", ledger.read_text(encoding="utf-8"))
        # A ledger row may name a declaration through its module (`Medium.eight_ways`).
        # The corpus declares bare names inside a namespace, so strip a leading module
        # name that matches a corpus file before the lookup. Until 2026-12-04 the name
        # pattern was ASCII-only, so every qualified row failed to match AT ALL and 27
        # names went unchecked while P1b printed a green "all names exist". A rule that
        # silently skips its hardest inputs is worse than a missing rule.
        modules = {pathlib.Path(rel).stem for rel in sources}

        def declared(nm: str) -> bool:
            if nm in owner:
                return True
            head, _, tail = nm.partition(".")
            return head in modules and tail in owner

        ghosts = sorted({r for r in rows if not declared(r)})
        if ghosts:
            print(f"  FAIL P1b: ledger.md cites {len(ghosts)} name(s) the corpus does not "
                  f"declare: {ghosts}")
            fails += 1
        else:
            print(f"  OK: all {len(set(rows))} ledger names exist in the corpus")

    # ---------------------------------------------------------------------- P3 warning
    print(f"== P3 no unqualified verbatim claim beside a {WARN}-flagged source ==")
    hits = 0
    for md in [readme_p] + sorted((prose / "docs").glob("*.md")):
        for para in re.split(r"\n\s*\n", md.read_text(encoding="utf-8")):
            if WARN not in para:
                continue
            low = para.lower()
            claims = [w for w in VERBATIM_CLAIMS if w in low]
            if not claims:
                continue
            # A paragraph that says its own scope -- "formulas are reconstructions",
            # "not recoverable from the extraction" -- is doing the disclosure the rule
            # exists to force. Punishing that sentence would delete the disclosure.
            if any(q in low for q in QUALIFIERS):
                continue
            hits += 1
            head = para.strip().split("\n")[0][:120]
            print(f"  FAIL P3 {md.name}: paragraph claims {claims} next to a "
                  f"{WARN}-flagged source with no statement of scope: {head!r}")
            fails += 1
    if not hits:
        print(f"  OK: every paragraph that both carries a {WARN} flag and claims a "
              f"quotation verbatim also states its own scope")

    # ------------------------------------------------- P4 headline spelled-out count
    # The visible headline states the count in WORDS; the marker beside it is digits.
    # Nothing reconciled the two, and on 2026-12-10 the PriceBits landing bumped the
    # marker to 182 while the headline still read "seventy-one" -- a false number in
    # the first sentence a reader sees, invisible to R6 and P2 because both parse only
    # the marker. This closes the word-form escape.
    print("== P4 the headline's spelled-out count equals the marker ==")
    marker4 = re.search(r"<!--\s*theorem-count:\s*(\d+)\s*-->", readme)
    head_line = next((l for l in readme.split("\n") if "theorems about" in l), None)
    if head_line is None:
        print("  NOTE P4: no line states a count before 'theorems about'; this rule is "
              "blind to the headline as reworded")
    else:
        mm = re.match(r"^((?:[A-Za-z]+(?:[ -][A-Za-z]+)*)|\d[\d,]*)\s+theorems about\b",
                      head_line)
        if not mm:
            print("  FAIL P4: a line carries 'theorems about' but no count phrase this "
                  "can read sits before it")
            fails += 1
        else:
            phrase = mm.group(1)
            n = int(phrase.replace(",", "")) if phrase[0].isdigit() else words_to_int(phrase)
            if n is None:
                print(f"  FAIL P4: the headline count {phrase!r} is not a number this "
                      f"can read")
                fails += 1
            elif marker4 and n != int(marker4.group(1)):
                print(f"  FAIL P4: the headline reads {phrase!r} (= {n}) but the marker "
                      f"says {marker4.group(1)} -- the spelled-out count drifted from "
                      f"the machine-readable one")
                fails += 1
            elif marker4:
                print(f"  OK: headline {phrase!r} == marker {marker4.group(1)}")

    print(f"== prose: {'CLEAN' if fails == 0 else str(fails) + ' DISAGREEMENT(S)'} ==")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
