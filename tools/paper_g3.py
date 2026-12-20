#!/usr/bin/env python3
"""Build papers/g3-radial-limits/main.tex (and main.pdf).

Sources, as for tools/paper_irrationality.py (whose LaTeX helpers are used here):
  - papers/g3-radial-limits/front.md   (introduction; hand-written)
  - the proof sections of docs/addendum-v238.md and docs/addendum-v242.md (each found by its first words, up to the
    next '## ' heading), with the repository labels and equation numbers renamed (LABELS, TAGS), the references to
    the repository removed (EDITS, DROP), and the displays of v238, which are written there as indented plain text
    with Unicode symbols, converted to TeX (function display_tex)
  - papers/g3-radial-limits/back.md    (computations, remarks, AI statement, references)

main.tex is generated: change the sources or the tables here, not main.tex.
The script stops if a segment or an edit no longer fits its addendum.
It also writes hexagon-submission.zip: main.tex and, under anc/, the programs of psi_star/v238, v242 with their logs.

Usage (from the repository root): python3 tools/paper_g3.py [--list]     (--list: show what is left to edit, no build)
"""
import re, subprocess, sys, pathlib, zipfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import paper_irrationality as base

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "papers" / "g3-radial-limits"
base.OUT = OUT
NL = "\n"

SEG = {   # key: (addendum, first words of the first line)
    "238a": ("238", "**Lemma P317 (proved).**"),
    "238b": ("238", "**Lemma P318 (proved).**"),
    "238c": ("238", "**Corollary 102 (proved).**"),
    "238d": ("238", "Let $a, b, A, B \\in \\mathbb{Z}$ with $b, B > 0$"),
    "242a": ("242", "**Lemma P326 (proved"),
    "242b": ("242", "**Lemma P327 (proved"),
    "242c": ("242", "**Theorem 260 (proved"),
}

LABELS = [
    ("Lemma P317", "Lemma 2.1"), ("Lemma P318", "Lemma 3.1"), ("Theorem 250", "Theorem 3.2"), ("Corollary 102", "Corollary 4.1"),
    ("Lemma P319", "Lemma 5.1"), ("Theorem 251", "Theorem 5.2"), ("Corollary 103", "Corollary 5.3"),
    ("Lemma P326", "Lemma 6.1"), ("Lemma P327", "Lemma 7.1"), ("Theorem 260", "Theorem 7.2"), ("Corollary 104", "Corollary 7.3"),
]
TAGS = {"238": {"1.1": "2.1", "2.1": "3.1", "3.1": "4.1", "3.2": "4.2", "3.3": "4.3"},
        "242": {"1.1": "6.1", "1.2": "6.2"}}
for _i in range(1, 10): TAGS["238"]["4.%d" % _i] = "5.%d" % _i

# paragraphs that are dropped: the reports on the programs of the addenda (the paper has its own section on them)
DROP = [r"^\*Checks? [^\n]*\n?"]

# replacements applied to every segment (regular expressions), after the labels and equation numbers
GLOBAL = [
    (r"\^\{(tail|fwd|Sch)\}", r"^{\\mathrm{\1}}"),
    (r"Jang–Löbrich(?:'s own|'s)? (Theorem|Remark|Lemma|Conjecture) (\d\.\d)", r"\\cite[\1 \2]{JL}"),
    (r"Jang–Löbrich(?:'s own|'s)? eq\. \((\d)\)", r"\\cite[(\1)]{JL}"),
    (r"Jang–Löbrich §(\d(?:\.\d)?)", r"\\cite[§\1]{JL}"),
    (r"`v238` (?=(?:Theorem|Lemma|Corollary))", ""), (r" of `v238`", ""), (r" of v238", ""),
]
EDITS = {
    "238b": [("Schneider, arXiv:1608.07842v5, (18) and (35)–(37)", "Schneider \\cite[(18) and (35)–(37)]{Sch}", 1)],
    "238c": [("*Remark 1 (", "*Remark 4.2 (", 1), ("Conjecture 2.8 of Jang–Löbrich.)", "Conjecture 2.8 of \\cite{JL}.)", 1),
             ("(Disproof of the misprinted version in arXiv:1504.05365v3, p. 5.)", "(The printed version, \\cite[p. 5]{JL}.)", 1),
             ("(as printed in Conjecture 2.8 of arXiv:1504.05365v3)", "(as printed in \\cite[Conjecture 2.8]{JL})", 1),
             ("a transcription misprint in arXiv:1504.05365v3 (and *Check 3* confirms that", "a misprint in \\cite{JL} (a computation confirms that", 1)],
    "238d": [("*Remark 2 (", "*Remark 5.4 (", 1), ("*Remark 3 (", "*Remark 5.5 (", 1), ("into the identity of Jang–Löbrich (arXiv:1504.05365v3, Proof of Lemma 3.6, p. 8, combining their (2)–(5);", "into the identity of \\cite[proof of Lemma 3.6, p. 8]{JL} (which combines (2)–(5) there;", 1),
             ("(arXiv:1504.05365v3, Question 1.2)", "\\cite[Question 1.2]{JL}", 1),
             ("In Theorem 2.2 of arXiv:1504.05365v3", "In \\cite[Theorem 2.2]{JL}", 1),
             ("(as Jang–Löbrich note on p. 4)", "(as noted in \\cite[p. 4]{JL})", 1),
             ("Choi–Lim–Rhoades (arXiv:1504.05365v3, Remark 1.3)", "Choi, Lim and Rhoades \\cite{CLR} (see \\cite[Remark 1.3]{JL})", 1),
             ("left open in Jang–Löbrich §2 and §4.4", "left open in \\cite[§2 and §4.4]{JL}", 1)],
    "242a": [('$$s_A := \\sum_{i=0}^{m-1} \\left(\\frac{X_0 q_0^i}{1 - X_0 q_0^i} - \\frac{X_0^{-1} q_0^{i+1}}{1 - X_0^{-1} q_0^{i+1}}\\right), \\qquad s_B := \\sum_{i=0}^{m-1} \\left(\\frac{i\\, X_0 q_0^i}{1 - X_0 q_0^i} + \\frac{(i+1)\\, X_0^{-1} q_0^{i+1}}{1 - X_0^{-1} q_0^{i+1}}\\right),$$', '$$\\begin{aligned}s_A &:= \\sum_{i=0}^{m-1} \\left(\\frac{X_0 q_0^i}{1 - X_0 q_0^i} - \\frac{X_0^{-1} q_0^{i+1}}{1 - X_0^{-1} q_0^{i+1}}\\right), \\\\ s_B &:= \\sum_{i=0}^{m-1} \\left(\\frac{i\\, X_0 q_0^i}{1 - X_0 q_0^i} + \\frac{(i+1)\\, X_0^{-1} q_0^{i+1}}{1 - X_0^{-1} q_0^{i+1}}\\right),\\end{aligned}$$', 1)],
    "242b": [("(`v238` (4.2))", "(by (5.2))", 1), ("In the notation of `v238` §4, assume", "In the notation of Section 5, assume", 1)],
    "242c": [("the exact identity `v238` (4.3) holds", "the identity (5.3) holds", 1), ("**cancel identically**!", "cancel identically.", 1),
             ("$$2\\Sigma(t) = -\\frac{1}{X_0} + \\sum_{s=0}^{S_1} e^{-\\frac{1}{2} s^2 T} \\Bigl[ -\\Bigl(1 + \\frac{2(s_B B + s_A A)}{(k')^2 B}\\Bigr) S_{\\mathrm{fwd}}(1)\\, s T - \\frac{2}{3} S_{\\mathrm{fwd}}(1)\\, s^3 T^2 - \\frac{1}{k'}\\left. Y \\frac{d}{dY}(S_{\\mathrm{fwd}} + S_{\\mathrm{tail}})\\right|_{Y=1} s T \\Bigr] + R_{\\mathrm{err}}(t),$$",
              "$$\\begin{aligned}2\\Sigma(t) = -\\frac{1}{X_0} + \\sum_{s=0}^{S_1} e^{-\\frac{1}{2} s^2 T} \\Bigl[ &-\\Bigl(1 + \\frac{2(s_B B + s_A A)}{(k')^2 B}\\Bigr) S_{\\mathrm{fwd}}(1)\\, s T - \\frac{2}{3} S_{\\mathrm{fwd}}(1)\\, s^3 T^2 \\\\ &- \\frac{1}{k'}\\, Y \\frac{d}{dY}(S_{\\mathrm{fwd}} + S_{\\mathrm{tail}})\\Big|_{Y=1} s T \\Bigr] + R_{\\mathrm{err}}(t),\\end{aligned}$$", 1),
             ("Rhoades' Question 1.2 (arXiv:1504.05365v3) completely", "Rhoades' Question 1.2 \\cite{JL} completely", 1)],
}

NOTATION2 = r"""Throughout Sections 2 to 4, $m\ge1$ is an integer and $q$ is a primitive $m$-th root of unity. Let $\Delta_m(x)=(1-x^m)(1-x^{-m})=2-x^m-x^{-m}$, so that $1-\Delta_m(x)=x^m+x^{-m}-1=x^{-m}(1-x^m+x^{2m})$, and define four rational functions in $\mathbb{Q}(q)(x)$:
\begin{align*}
G_m(x;q)&=\frac{N_m(x;q)}{1+x^{3m}},\qquad N_m(x;q)=\sum_{j=1}^m(-1)^jx^{3j-2}q^{-(3j+1)j/2}\,(q^j+x),\\
F_m^{\mathrm{tail}}(x;q)&=-x^{-1}+\frac{x^{-2}}{1-\Delta_m(x)}\sum_{j=1}^m(q/x;q)_{j-1}(x;q)_j\,q^j,\\
F_m^{\mathrm{fwd}}(x;q)&=\frac1{1-\Delta_m(x)^{-1}}\sum_{j=1}^m\frac{q^{j(j-1)}}{(x,q/x;q)_j},\\
F_m^{\mathrm{Sch}}(x;q)&=\frac1{1-x^m-x^{-m}}\sum_{n=0}^{m-1}q^n(x;q)_n(q/x;q)_n.
\end{align*}
Here $F_m^{\mathrm{fwd}}$ is the block-resummed formula of \cite[Theorem 2.5]{JL}, $F_m^{\mathrm{tail}}$ at $x^m=1$ (where $\Delta_m(x)=0$) is the right-hand side of \cite[Theorem 2.2 and Conjecture 2.8]{JL}, and $F_m^{\mathrm{Sch}}$ is the finite formula of Schneider \cite[Theorem 6]{Sch}."""

SECTIONS = [
    ("front", None),
    ("tex", "\\section{The cyclic shift equation}\n\n" + NOTATION2), ("seg", "238a"),
    ("tex", "\\section{Two telescoping identities and the four expressions}"), ("seg", "238b"),
    ("tex", "\\section{The conjecture of Jang and L\\\"obrich}"), ("seg", "238c"),
    ("tex", "\\section{Radial limits for $\\|\\alpha\\|<\\frac16$}"), ("seg", "238d"),
    ("tex", "\\section{A product formula on the Fermat curve}\n\nIn Sections 6 and 7, for $q_0$ a primitive $m$-th root of unity, $\\Delta_m(x_1,x_2):=(1-x_1^m)(1-x_2^m)$, so that $\\Delta_m(x)=\\Delta_m(x,x^{-1})$ in the notation of Section 2. Part (a) of the following lemma is a limiting case of a formula of Kashaev, Mangazeev and Stroganov \\cite[(C.8)]{KMS}, the $m$-th power of their star–square relation, with the same constant; see Remark 8.2. The proof given here is a direct one."), ("seg", "242a"),
    ("tex", "\\section{The boundary case $\\|\\alpha\\|=\\frac16$}"), ("seg", "242b"), ("seg", "242c"),
    ("back", None),
]

CHARS = {"−": "-", "·": "\\cdot ", "Σ": "\\sum", "Π": "\\prod", "∈": "\\in ", "ℤ": "\\mathbb{Z}", "≤": "\\le ", "≥": "\\ge ", "→": "\\to ",
         "ε": "\\varepsilon ", "α": "\\alpha ", "ζ": "\\zeta", "Δ": "\\Delta", "π": "\\pi ", "′": "'", "‖": "\\|", "∞": "\\infty", "⁺": "^+",
         "²": "^2", "³": "^3", "⁴": "^4", "₀": "_0", "₁": "_1", "₃": "_3", "…": "\\ldots ", "g̃": "\\tilde g", "□": "\\qquad\\square ",
         "τ": "\\tau ", "ϑ": "\\vartheta ", "θ": "\\theta ", "½": "\\tfrac12 ", "≠": "\\ne ", "×": "\\times ", "±": "\\pm ", "≡": "\\equiv ",
         "⁻¹": "^{-1}", "σ": "\\sigma ", "λ": "\\lambda ", "ℝ": "\\mathbb{R}", "ℂ": "\\mathbb{C}", "∫": "\\int", "∉": "\\notin ", "⌊": "\\lfloor ", "⌋": "\\rfloor ", "√": "\\sqrt", "₂": "_2", "ℚ": "\\mathbb{Q}", "≈": "\\approx ", "∪": "\\cup ", "φ": "\\varphi ", "δ": "\\delta ", "ν": "\\nu ", "μ": "\\mu "}


OVERRIDE = {   # displays of v238 that are set as fractions; key: the first characters of the line
    "M_{a,b,A,B}^{ε}(q) := (q^B; q^B)_∞²": r"M_{a,b,A,B}^{\varepsilon}(q) := \frac{(q^B; q^B)_\infty^2\; j(\varepsilon q^{B/2}, q^B)^2}{\zeta_b^a q^A\; j(\varepsilon \zeta_b^a q^{A + B/2}, q^B)^2\; j(\zeta_b^a q^A, q^B)} \qquad (\varepsilon \in \{+1, -1\}). \tag{4.1}",
    "AL_ε(X, Q) := ( j(X, Q) /": r"\mathrm{AL}_\varepsilon(X, Q) := \frac{j(X, Q)}{X^3\, (Q; Q)_\infty\, j(X Q_h, Q)} \sum_{n \in \mathbb{Z}} \frac{(-X)^n Q_h^{n^2}}{1 - X^{-1} Q_h^{-1} Q^n}. \tag{4.4}",
}
USED = set()


def display_tex(line):
    """One line of an indented plain-text display of v238 -> TeX (without the $$)."""
    s = line.strip()
    for k, v in OVERRIDE.items():
        if s.startswith(k):
            USED.add(k); return v
    tag = ""
    m = re.search(r"\s{2,}\((\d\.\d)\)$", s)
    if m: tag, s = " \\tag{%s}" % m.group(1), s[:m.start()].rstrip()
    s = s.replace("g̃", "\\tilde g ")
    for u, t in CHARS.items(): s = s.replace(u, t)
    s = s.replace(":= { ", ":= \\{ ").replace(" } \\in", " \\} \\in").replace("\\in  {+1, -1}", "\\in \\{+1, -1\\}").replace("\\in {+1, -1}", "\\in \\{+1, -1\\}")
    s = re.sub(r"\blim_", r"\\lim_", s); s = re.sub(r"\bexp\(", r"\\exp(", s); s = re.sub(r"\bmin\(", r"\\min(", s)
    s = re.sub(r"\bAL_", r"\\mathrm{AL}_", s)
    s = re.sub(r" {4,}", " \\\\qquad ", s)
    bad = [ch for ch in s if ord(ch) > 127]
    if bad: sys.exit("display not converted (%r): %s" % (sorted(set(bad)), line.strip()[:90]))
    return s + tag


def top_eq(core):
    """Split at ' = ' outside braces, parentheses and brackets."""
    parts, depth, last, i = [], 0, 0, 0
    while i < len(core):
        ch = core[i]
        if ch in "{([": depth += 1
        elif ch in "})]": depth -= 1
        elif depth == 0 and core.startswith(" = ", i):
            parts.append(core[last:i]); last = i + 3; i += 2
        i += 1
    parts.append(core[last:])
    return parts


def convert_displays(s):
    L = s.split(NL); out = []; i = 0
    while i < len(L):
        ln = L[i]
        if re.match(r"^ {4,}\S", ln) and not re.match(r"^ *(\d+\.|[-*]) ", ln) and i > 0 and L[i - 1].strip() == "":
            j = i
            while j < len(L) and re.match(r"^ {4,}\S", L[j]): j += 1
            ind = " " * (len(ln) - len(ln.lstrip()) - 4)
            rows = [display_tex(x) for x in L[i:j]]
            if len(rows) == 1:
                r0 = rows[0]; tg = re.search(r" \\tag\{[^}]*\}$", r0); core = r0[:tg.start()] if tg else r0
                parts = top_eq(core)
                if len(core) > 100 and len(parts) >= 3 and "\\qquad" not in core:      # a long chain of equalities: one per line
                    core = "\\begin{aligned}" + parts[0] + " &= " + " \\\\ &= ".join(parts[1:]) + "\\end{aligned}"
                    r0 = core + (tg.group(0) if tg else "")
                out.append(ind + "$$" + r0 + "$$")
            else:
                tags = [re.search(r" \\tag\{[^}]*\}$", r) for r in rows]
                rows = [re.sub(r" \\tag\{[^}]*\}$", "", r) for r in rows]
                cont = all(r.startswith("=") or r.startswith("+") for r in rows[1:])     # '+' rows: a sum over several lines
                if cont:
                    if " = " in rows[0]: rows = [re.sub(r"^(.*?) = ", r"\1 &= ", rows[0], count=1)] + [("&" if r.startswith("=") else "&\\quad ") + r for r in rows[1:]]
                    else: rows = ["&" + rows[0]] + ["&\\quad " + r for r in rows[1:]]
                    out.append(ind + "$$\\begin{aligned}" + " \\\\ ".join(rows) + "\\end{aligned}" + "".join(t.group(0) for t in tags if t) + "$$")
                else:
                    for r, t in zip(rows, tags):
                        out.append(ind + "$$" + r + (t.group(0) if t else "") + "$$"); out.append("")
                    out.pop()
            i = j
        else:
            out.append(ln); i += 1
    return NL.join(out)


def segment(key, listing=False):
    v, first = SEG[key]
    L = (ROOT / "docs" / ("addendum-v%s.md" % v)).read_text(encoding="utf-8").split(NL)
    starts = [i for i, ln in enumerate(L) if ln.startswith(first)]
    if len(starts) != 1: sys.exit("segment %s: %d lines of addendum v%s start with %r, expected one" % (key, len(starts), v, first))
    end = next((i for i in range(starts[0], len(L)) if L[i].startswith("## ")), len(L))
    s = NL.join(ln for ln in L[starts[0]:end] if ln.strip() != "---").rstrip()
    for pat in DROP: s = re.sub("(?m)" + pat, "", s)
    s = convert_displays(s)
    s = re.sub(r"\*\*(Lemma|Theorem|Corollary) (P?\d+) \((?:proved)[^)]*\)\.\*\*", r"**\1 \2.**", s)
    for old, new in LABELS:
        kind, num = old.split(" ")
        s = s.replace(old, new)
        if kind == "Lemma": s = re.sub(r"\b%s\b" % num, new.split(" ")[1], s)
    for old, new, n in EDITS.get(key, []):                      # before the equation numbers, so that '`v238` (4.2)' can be edited
        c = s.count(old)
        if c != n: sys.exit("segment %s: %r occurs %d times, expected %d" % (key, old[:60], c, n))
        s = s.replace(old, new)
    s = re.sub(r"\\tag\{(\d\.\d)\}", lambda m: "\\tag{%s}" % TAGS[v][m.group(1)], s)
    s = re.sub(r"\((\d\.\d)\)", lambda m: "(%s)" % TAGS[v].get(m.group(1), m.group(1)), s)
    s = re.sub(r"\((\d\.\d)\)–\((\d\.\d)\)", lambda m: "(%s)–(%s)" % (m.group(1), m.group(2)), s)
    for pat, rep in GLOBAL: s = re.sub(pat, rep, s)
    s = s.replace("$\\square$", "\\qed")
    s = re.sub(r"\*\*((?:Lemma|Theorem|Corollary|Proposition) [\d.]+\.)\*\*", "\x01\\1\x02", s)      # headers set aside
    s = re.sub(r"\*\*((?:(?!\*\*).)+?:)\*\*", r"*\1*", s)
    s = re.sub(r"\*\*((?:(?!\*\*).)+?)\*\*", r"\1", s)
    s = s.replace("\x01", "**").replace("\x02", "**")
    left = re.findall(r"`[^`]*`|\bv2\d\d\b|P3\d\d|Theorem 2[56]\d|Corollary 10\d|Observation M\d+|arXiv:\d{4}\.\d{5}(?:v\d)?|Jang–Löbrich|Check \d|errata|(?<!\\)!", s)
    if listing:
        print("== %s: %d characters; left over: %s" % (key, len(s), sorted(set(left))))
        for m in re.finditer(r"`[^`]*`|\bv2\d\d\b|P3\d\d|Theorem 2[56]\d|Corollary 10\d|arXiv:\d{4}\.\d{5}(?:v\d)?|Jang–Löbrich|Check \d|errata|(?<!\\)!", s):
            print("   …%s…" % s[max(0, m.start() - 70):m.end() + 50].replace(NL, " "))
        return s
    if left: sys.exit("segment %s: left over %r" % (key, sorted(set(left))))
    return s


def main():
    if "--list" in sys.argv:
        for k in SEG: segment(k, listing=True)
        return
    
    parts = []
    for kind, arg in SECTIONS:
        if kind == "front": parts.append((OUT / "front.md").read_text(encoding="utf-8"))
        elif kind == "back": parts.append((OUT / "back.md").read_text(encoding="utf-8"))
        elif kind == "tex": parts.append(arg)
        else: parts.append(segment(arg))
    if USED != set(OVERRIDE): sys.exit("display overrides not used: %r" % sorted(set(OVERRIDE) - USED))
    md = (NL + NL).join(parts)
    r = subprocess.run(["pandoc", "-f", "markdown-auto_identifiers+tex_math_dollars+raw_tex-smart+lists_without_preceding_blankline", "-t", "latex", "--wrap=none"],
                       input=md, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr[-2000:])
    body = r.stdout
    for u, t in base.UNI.items(): body = body.replace(u, t)
    body = body.replace("\\textquotesingle ", "'").replace("\\textquotesingle{}", "'")
    bad = [ch for ch in sorted(set(ch for ch in body if ord(ch) > 127)) if ch not in set("äöüéèÄÖÜáó")]
    if bad: sys.exit("characters not handled: %r" % bad)
    tex = (OUT / "preamble.tex").read_text(encoding="utf-8") + body + NL + "\\end{document}" + NL
    wide = base.compile_tex(tex, keep=False)[1]
    lines = tex.split(NL)
    for n in sorted(set(wide)):
        lines[n - 1] = re.sub(r"\\\[(.*?)\\\]", lambda m: base.split_display(m.group(1)), lines[n - 1], flags=re.S)
    tex = NL.join(lines)
    (OUT / "main.tex").write_text(tex, encoding="utf-8")
    log, wide = base.compile_tex(tex, keep=True)
    over = re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\)", log)
    pages = re.search(r"Output written on main.pdf \((\d+) pages", log)
    print("main.tex, main.pdf written: %s pages; overfull boxes: %d (largest %s pt); undefined references: %d" % (
        pages.group(1) if pages else "?", len(over), max(map(float, over)) if over else 0, log.count("undefined")))
    for m in re.finditer(r"Overfull \\hbox \(([\d.]+)pt too wide\) (?:in paragraph at lines (\d+)|detected at line (\d+)|in alignment at lines (\d+))", log):
        if float(m.group(1)) > 10: print("  overfull %s pt at line %s" % (m.group(1), m.group(2) or m.group(3) or m.group(4)))
    ANC = [("v238/g3_radial_limits.py", "v238_g3_radial_limits.py"), ("v238/run_log.txt", "v238_g3_radial_limits.log"),
           ("v238/check_v238.py", "v238_check.py"), ("v238/run_log_check_v238.txt", "v238_check.log"),
           ("v238/check_v238b.py", "v238_check_b.py"), ("v238/run_log_check_v238b.txt", "v238_check_b.log"),
           ("v242/g3_boundary_limits.py", "v242_g3_boundary_limits.py"), ("v242/run_log.txt", "v242_g3_boundary_limits.log"),
           ("v242/check_v242.py", "v242_check.py"), ("v242/run_log_check_v242.txt", "v242_check.log"),
           ("v242/check_v242_jl44.py", "v242_check_jl44.py"), ("v242/run_log_check_v242_jl44.txt", "v242_check_jl44.log"),
           ("v253/factor.py", "v253_factor.py"), ("v253/run_log.txt", "v253_factor.log"),
           ("v253/kms.py", "v253_kms.py"), ("v253/run_log_kms.txt", "v253_kms.log"),
           ("v253/fm.py", "v253_fm.py"), ("v253/run_log_fm.txt", "v253_fm.log"),
           ("v253/check_fm.py", "v253_check_fm.py"), ("v253/run_log_check_fm.txt", "v253_check_fm.log")]
    with zipfile.ZipFile(OUT / "hexagon-submission.zip", "w", zipfile.ZIP_DEFLATED) as z:
        info = zipfile.ZipInfo("main.tex", date_time=(2026, 12, 20, 0, 0, 0)); info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info, tex.encode("utf-8"))
        for src, dst in ANC:
            info = zipfile.ZipInfo("anc/" + dst, date_time=(2026, 12, 20, 0, 0, 0)); info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, (ROOT / "psi_star" / src).read_bytes())
    print("hexagon-submission.zip written: main.tex and %d files under anc/" % len(ANC))


if __name__ == "__main__":
    main()
