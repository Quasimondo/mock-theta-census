#!/usr/bin/env python3
"""Build papers/irrationality-exponents/main.tex (and main.pdf).

The paper has three sources:
  - papers/irrationality-exponents/front.md  (introduction; hand-written)
  - the proof sections of docs/addendum-v239.md, -v240.md, -v243.md (each found by its first words, up to the next '## ' heading),
    with the repository labels renamed to the numbering of the paper (table LABELS) and
    the references to the repository removed (table EDITS)
  - papers/irrationality-exponents/back.md   (computations, remarks, AI statement, references)

main.tex is generated: change the sources or the tables here, not main.tex.
The script stops if a segment or an edit no longer fits its addendum.

It also writes hexagon-submission.zip: main.tex and, under anc/, the programs of psi_star/v239, v240, v243
with their logs (renamed, since the repository of Hexagon takes .py and .log there).

Usage (from the repository root): python3 tools/paper_irrationality.py
Needs pandoc and pdflatex (amsart, booktabs, enumitem, hyperref).
"""
import re, subprocess, sys, pathlib, tempfile, shutil, zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "papers" / "irrationality-exponents"
NL = "\n"

# (addendum, first line, last line, first words of the first line). A segment is found by its first words and runs
# to the next heading '## '; the line numbers are not used, so lines may be added or removed inside a segment.
SEG = {
    "239a": ("239", 60, 88, "**Lemma P320 (proved).**"),
    "239b": ("239", 93, 151, "Let $\\delta \\in \\{1, 2\\}$"),
    "239c": ("239", 156, 227, "For $a = 0$ and $Q = q^\\delta$"),
    "239d": ("239", 232, 354, "We now turn to $a = -q^s$"),
    "240a": ("240", 47, 85, "**Lemma P323 (proved).**"),
    "240b": ("240", 90, 138, "**Theorem 255 (proved"),
    "240c": ("240", 143, 189, "We now settle Observation M100(c)"),
    "243a": ("243", 66, 156, "**Lemma P328 (proved).**"),
    "243b": ("243", 161, 234, "**Theorem 261 (proved"),
    "243c": ("243", 239, 293, "**Theorem 262 (proved"),
}

LABELS = [  # repository label -> label in the paper
    ("Lemma P320", "Lemma 2.1"), ("Lemma P321", "Lemma 2.2"), ("Theorem 252", "Theorem 2.3"), ("Theorem 253", "Theorem 2.4"),
    ("Lemma P322", "Lemma 3.1"), ("Theorem 254", "Proposition 3.2"),
    ("Lemma P323", "Lemma 4.1"), ("Theorem 255", "Theorem 4.2"), ("Theorem 256", "Theorem 4.3"), ("Lemma P324", "Lemma 4.4"), ("Theorem 257", "Proposition 4.5"),
    ("Lemma P328", "Lemma 5.1"), ("Theorem 261", "Theorem 5.2"), ("Theorem 262", "Theorem 5.3"), ("Corollary 105", "Corollary 5.4"),
]
TAGS239 = {"2.1": "2.1", "2.2": "2.2", "2.3": "2.3", "3.1": "2.4", "3.2": "2.5", "3.3": "2.6", "4.1": "3.1", "4.2": "3.2", "4.3": "3.3"}

# exact replacements, each must occur the stated number of times in its segment (after the label renaming)
EDITS = {
    "239c": [("for **all** $x \\ge 1$!", "for all $x \\ge 1$.", 1), ("Therefore BOTH $B_{M, k}", "Therefore both $B_{M, k}", 1)],
    "239d": [("\n(`v206`) are both irrational and satisfy", "\nare both irrational and satisfy", 1),
             ("From the recursion in §2:", "From the recursion in Section 2.2:", 1),
             ("we keep $\\kappa = 1$ for its clean closed form.", "we keep $\\kappa = 1$ here. The optimisation over $\\kappa$, with the larger divisor of Lemma 4.4, is Theorem 5.2(e).", 1),
             (" — **identical leading coefficient $c = 2/\\pi^2$!**", ", with the same leading coefficient $c = 2/\\pi^2$.", 1)],
    "240c": [("We now settle Observation M100(c) of `v239` by including", "We now enlarge the window divisor of Lemma 3.1 by including", 1),
             (" (`v206`, `v239` Proposition 3.2) satisfy", " satisfy", 1),
             ("By eq. (3.3) of `v239` with", "By (2.6) with", 1),
             ("+ o(1)$ from `v239` gives", "+ o(1)$ from the proof of Proposition 3.2 gives", 1)],
    "240b": [("By (3.3)", "By (2.6)", None)],
    "243a": [("are Matala-aho–Väänänen (2000, Lemma 1, case $a = b = d = 1$); we include the 3-line verification for completeness.",
              "are those of Matala-aho and Väänänen \\cite[Lemma 1]{MV} (the case $a = b = d = 1$); we include the short verification for completeness.", 1)],
    "243b": [("constructions of `v239`–`v240`, and let", "constructions of Sections 2 to 4, and let", 1),
             (" — **strict improvement** of `v240` Proposition 4.5.)*", "; an improvement of Proposition 4.5.)*", 1),
             ("exact polynomial computation in `python-flint` at", "exact polynomial computation at", 1)],
    "243c": [("(Fine, *Basic Hypergeometric Series and Applications*, Ch. 3, §§26–27; Matala-aho–Väänänen 2000, §5 for $f, \\chi$)",
              "(Fine \\cite[Ch. 3, §§26–27]{Fi}; Matala-aho and Väänänen \\cite[§5]{MV} for $f, \\chi$)", 1),
             ("strictly improving the prior bounds of Matala-aho–Väänänen (2000) (", "improving the bounds of Matala-aho and Väänänen \\cite{MV} (", 1),
             ("which are not named by Matala-aho–Väänänen but are contained in their case 2 in the forms used here.", "which are not named in \\cite{MV} but are contained in its case $\\sum z^n/(c;q)_n$ in the forms used here.", 1)],
}

SECTIONS = [  # raw LaTeX between the segments
    ("front", None),
    ("tex", "\\section{The series $G_a$: Euler's product and $\\sigma^*$}\n\n\\subsection{Pad\\'e approximants}"), ("seg", "239a"),
    ("tex", "\\subsection{Iteration, cyclotomic divisibility and the criterion}"), ("seg", "239b"),
    ("tex", "\\subsection{Degrees, sizes and the two theorems}"), ("seg", "239c"),
    ("tex", "\\section{The series $W_2$ and $L$: a first bound}"), ("seg", "239d"),
    ("tex", "\\section{The series $H_u$: $\\psi$, $\\phi$, $\\nu$ and $\\Psi_3$; $W_2$ and $L$ again}\n\n\\subsection{Pad\\'e approximants and rationality modulo $\\Phi_d^N$}"), ("seg", "240a"),
    ("tex", "\\subsection{The mock theta functions $\\psi$, $\\phi$, $\\nu$ and the false theta function $\\Psi_3$}"), ("seg", "240b"),
    ("tex", "\\subsection{A larger window divisor for $W_2$ and $L$}"), ("seg", "240c"),
    ("tex", "\\section{The series $F_c$, the number of iterations, and negative bases}\n\n\\subsection{The criterion over $\\mathbb{Z}[\\omega_3]$, Pad\\'e approximants of $F_c$, and a resonance}"), ("seg", "243a"),
    ("tex", "\\subsection{The number of iterations and negative bases}"), ("seg", "243b"),
    ("tex", "\\subsection{The mock theta functions $f$, $\\omega$, $\\chi$, $\\rho$}"), ("seg", "243c"),
    ("back", None),
]

PREAMBLE = r"""\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\usepackage[a4paper,margin=1.1in]{geometry}
\usepackage{booktabs}
\usepackage{enumitem}
\usepackage[colorlinks=true,linkcolor=black,citecolor=black,urlcolor=black]{hyperref}
\providecommand{\tightlist}{\setlength{\itemsep}{2pt}\setlength{\parskip}{0pt}}
\setlist{leftmargin=2em}
\setlist[enumerate,1]{wide}   % parts (a), (b), (c) and numbered steps are set like paragraphs, as (a1), (b2) are
\tolerance=1500
\emergencystretch=3em
\allowdisplaybreaks[2]
\numberwithin{equation}{section}
\makeatletter
\def\subsection{\@startsection{subsection}{2}{\z@}{.8\linespacing\@plus.4\linespacing}{.4\linespacing}{\normalfont\bfseries}}
\makeatother

\title[Irrationality exponents of Euler's product and of mock theta values]{Irrationality exponents of Euler's infinite product $\prod_{n\ge1}(1-b^{-n})$, of Ramanujan's third-order mock theta functions and of related $q$-series at $q=\pm1/b$}
\author{Mario Klingemann}
\address{Munich, Germany}
\date{18 December 2026}
\subjclass[2020]{Primary 11J82; Secondary 11J72, 33D15, 11F37, 41A21}
\keywords{irrationality exponent, Euler's infinite product, $q$-Pochhammer symbol, mock theta functions, false theta functions, $q$-series, Pad\'e approximation, cyclotomic polynomials}

\begin{document}

\begin{abstract}
We prove upper bounds for the irrationality exponents of values of classical $q$-series at $q=1/b$, for every integer $b$ with $|b|\ge2$. For Euler's product we obtain $\mu\bigl(\prod_{n\ge1}(1-b^{-n})\bigr)\le 41\pi^2/(21\pi^2-30)=2.2828\ldots$, where the best earlier bound we know is Bundschuh's $7/3$. For the seven third-order mock theta functions of Ramanujan and Watson we obtain $\mu\le3$ for $f,\phi,\psi,\nu,\omega$ and $\mu\le168/53$ for $\chi,\rho$, where the earlier bounds of Matala-aho and V\"a\"an\"anen are $7/2$ and $2+\sqrt2$. We also obtain $\mu\le2.8420\ldots$ for Cohen's function $\sigma^*$, $\mu\le7/3$ for the false theta function $\Psi_3$, and $\mu\le6.5038\ldots$ for two $q$-series attached to Maass forms of $\mathbb{Q}(\sqrt2)$. The proofs use the Pad\'e approximants of Matala-aho and V\"a\"an\"anen and, following Krisman, divide them by common cyclotomic factors; we find further sources of such factors, one of which rests on $1+\omega_3+\omega_3^2=0$ and approximants over the Eisenstein integers.
\end{abstract}

\maketitle

"""

UNI = {"−": "-", "–": "--", "—": "---", "’": "'", "“": "``", "”": "''", "§": "\\S ", "…": "\\ldots{}", "×": "$\\times$", "≤": "$\\le$", "≥": "$\\ge$", "ℤ": "$\\mathbb{Z}$", "ℚ": "$\\mathbb{Q}$"}


def segment(key):
    v, a, b, first = SEG[key]          # a, b: the line numbers on 18 Dec 2026, for orientation only
    L = (ROOT / "docs" / ("addendum-v%s.md" % v)).read_text(encoding="utf-8").split(NL)
    starts = [i for i, ln in enumerate(L) if ln.startswith(first)]
    if len(starts) != 1:
        sys.exit("segment %s: %d lines of addendum v%s start with %r, expected one" % (key, len(starts), v, first))
    end = next((i for i in range(starts[0], len(L)) if L[i].startswith("## ")), len(L))
    s = NL.join(ln for ln in L[starts[0]:end] if ln.strip() != "---").rstrip()      # the rules between statements are dropped
    # statement headers: drop the status in parentheses
    s = re.sub(r"\*\*(Lemma|Theorem|Corollary) (P?\d+) \((?:proved)[^)]*\)\.\*\*", r"**\1 \2.**", s)
    for old, new in LABELS:
        kind, num = old.split(" ")
        s = s.replace(old, new)
        if kind == "Lemma":
            s = re.sub(r"\b%s\b" % num, new.split(" ")[1], s)          # 'Lemmas P320, P321'
    if v == "239":
        s = re.sub(r"\\tag\{(\d\.\d)\}", lambda m: "\\tag{%s}" % TAGS239[m.group(1)], s)
        s = re.sub(r"\((\d\.\d)\)", lambda m: "(%s)" % TAGS239.get(m.group(1), m.group(1)), s)
    for old, new, n in EDITS.get(key, []):
        c = s.count(old)
        if (n is None and c == 0) or (n is not None and c != n):
            if n is None: continue
            sys.exit("segment %s: %r occurs %d times, expected %d" % (key, old[:60], c, n))
        s = s.replace(old, new)
    s = re.sub(r"`v2\d\d` (?=(Theorem|Lemma|Proposition|Corollary))", "", s)
    s = re.sub(r" of `v2\d\d`", "", s)
    s = s.replace("$\\square$", "\\qed")
    s = re.sub(r"(?m)^(\s*)\*\((Short derivation.*)\)\*$", r"\1(\2)", s)      # long notes in italics read badly: roman
    # bold carried over from the addenda: labels ending in ':' become italic, other emphasis becomes plain text;
    # the statement headers (**Lemma 2.1.** etc.) stay bold
    s = re.sub(r"\*\*((?:(?!\*\*).)+?:)\*\*", r"*\1*", s)
    s = re.sub(r"\*\*(?!(?:Lemma|Theorem|Corollary|Proposition) [\d.]+\.\*\*)((?:(?!\*\*).)+?)\*\*", r"\1", s)
    left = re.findall(r"`[^`]*`|P3\d\d|Theorem 2[56]\d|Observation M\d+", s)
    if left: sys.exit("segment %s: left over %r" % (key, sorted(set(left))))
    return s


def main():
    parts = []
    for kind, arg in SECTIONS:
        if kind == "front": parts.append((OUT / "front.md").read_text(encoding="utf-8"))
        elif kind == "back": parts.append((OUT / "back.md").read_text(encoding="utf-8"))
        elif kind == "tex": parts.append(arg)
        else: parts.append(segment(arg))
    md = (NL + NL).join(parts)
    r = subprocess.run(["pandoc", "-f", "markdown-auto_identifiers+tex_math_dollars+raw_tex-smart+lists_without_preceding_blankline", "-t", "latex", "--wrap=none"],
                       input=md, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr[-2000:])
    body = r.stdout
    for u, t in UNI.items(): body = body.replace(u, t)
    body = body.replace("\\textquotesingle ", "'").replace("\\textquotesingle{}", "'")   # pandoc -smart writes a straight quote as \textquotesingle
    body = body.replace("\\texttt{anc/", "\\texttt{anc/")
    rest = sorted(set(ch for ch in body if ord(ch) > 127))
    allowed = set("äöüéèÄÖÜáó")
    bad = [ch for ch in rest if ch not in allowed]
    if bad: sys.exit("characters not handled: %r" % bad)
    tex = PREAMBLE + body + NL + "\\end{document}" + NL
    # first pass: find the lines with displays that are too wide, and break those displays at their \\qquad
    wide = compile_tex(tex, keep=False)[1]
    lines = tex.split(NL)
    for n in sorted(set(wide)):
        lines[n - 1] = re.sub(r"\\\[(.*?)\\\]", lambda m: split_display(m.group(1)), lines[n - 1], flags=re.S)
    tex = NL.join(lines)
    (OUT / "main.tex").write_text(tex, encoding="utf-8")
    log, wide = compile_tex(tex, keep=True)
    over = re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\)", log)
    pages = re.search(r"Output written on main.pdf \((\d+) pages", log)
    print("main.tex, main.pdf written: %s pages; overfull boxes: %d (largest %s pt); undefined references: %d" % (
        pages.group(1) if pages else "?", len(over), max(map(float, over)) if over else 0, log.count("undefined")))
    for m in re.finditer(r"Overfull \\hbox \(([\d.]+)pt too wide\) (?:in paragraph at lines (\d+)|detected at line (\d+)|in alignment at lines (\d+))", log):
        if float(m.group(1)) > 10: print("  overfull %s pt at line %s" % (m.group(1), m.group(2) or m.group(3) or m.group(4)))

    ANC = [("v239/cyclotomic_irrationality.py", "v239_cyclotomic_irrationality.py"), ("v239/run_log.txt", "v239_cyclotomic_irrationality.log"),
           ("v239/check_v239.py", "v239_check.py"), ("v239/run_log_check_v239.txt", "v239_check.log"),
           ("v240/mock_theta_irrationality.py", "v240_mock_theta_irrationality.py"), ("v240/run_log.txt", "v240_mock_theta_irrationality.log"),
           ("v240/check_v240.py", "v240_check.py"), ("v240/run_log_check_v240.txt", "v240_check.log"),
           ("v243/opt_and_third_order.py", "v243_opt_and_third_order.py"), ("v243/run_log.txt", "v243_opt_and_third_order.log"),
           ("v243/check_v243.py", "v243_check.py"), ("v243/run_log_check_v243.txt", "v243_check.log")]
    with zipfile.ZipFile(OUT / "hexagon-submission.zip", "w", zipfile.ZIP_DEFLATED) as z:
        info = zipfile.ZipInfo("main.tex", date_time=(2026, 12, 18, 0, 0, 0)); info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info, tex.encode("utf-8"))
        for src, dst in ANC:
            info = zipfile.ZipInfo("anc/" + dst, date_time=(2026, 12, 18, 0, 0, 0)); info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, (ROOT / "psi_star" / src).read_bytes())
    print("hexagon-submission.zip written: main.tex and %d files under anc/" % len(ANC))


def compile_tex(tex, keep):
    """Run pdflatex; return the log and the source lines whose displays are too wide."""
    with tempfile.TemporaryDirectory() as tmp:
        (pathlib.Path(tmp) / "main.tex").write_text(tex, encoding="utf-8")
        log = ""
        for _ in range(3 if keep else 1):
            p = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"], cwd=tmp, capture_output=True, text=True, errors="replace")
            log = p.stdout
            if p.returncode: sys.exit(log[-2500:])
        if keep: shutil.copy(pathlib.Path(tmp) / "main.pdf", OUT / "main.pdf")
    wide = [int(m.group(2)) for m in re.finditer(r"Overfull \\hbox \(([\d.]+)pt too wide\) detected at line (\d+)", log) if float(m.group(1)) > 2]
    return log, wide


def top_split(d, seps, parens=False):
    """Split d at the separators outside braces, left-right pairs and environments (and outside ( ) [ ] if parens).
    Returns the pieces and the separators found."""
    if isinstance(seps, str): seps = [seps]
    parts, found, depth, env, par, i, cur = [], [], 0, 0, 0, 0, ""
    while i < len(d):
        if d.startswith("\\begin{", i) or d.startswith("\\left", i): env += 1
        if d.startswith("\\end{", i) or d.startswith("\\right", i): env -= 1
        ch = d[i]
        if ch == "{": depth += 1
        if ch == "}": depth -= 1
        if parens and ch in "([": par += 1
        if parens and ch in ")]": par = max(0, par - 1)
        hit = None
        if depth == 0 and env == 0 and par == 0:
            for sp in seps:
                if d.startswith(sp, i): hit = sp; break
        if hit:
            parts.append(cur); found.append(hit); cur = ""; i += len(hit); continue
        cur += ch; i += 1
    parts.append(cur)
    return parts, found


LONG = 125   # characters of TeX above which a line of a display is broken further
RELS = [" := ", " = ", " \\ge ", " \\le ", " \\equiv "]


def break_sum(x):
    """Break a long sum in the middle, at a + outside all brackets."""
    pl, _ = top_split(x, " + ", parens=True)
    if len(x) <= LONG or len(pl) < 3: return [x]
    h = (len(pl) + 1) // 2
    return [" + ".join(pl[:h]), "\\qquad + " + " + ".join(pl[h:])]


def split_display(d):
    """Break a display that is too wide: at its top-level qquad, then long lines at their relation signs, then long sums."""
    parts = [x.strip() for x in top_split(d, "\\qquad")[0] if x.strip()]
    if len(parts) > 1 and parts[-1] in ("\\square", "\\qed"):
        last = parts.pop(); parts[-1] += " \\qquad " + last
    out = []
    for x in parts:
        if len(x) <= LONG: out.append(x); continue
        tag = "".join(re.findall(r"\\tag\{[^}]*\}", x))        # a tag cannot stand inside aligned
        x0, x = x, re.sub(r"\s*\\tag\{[^}]*\}", "", x)
        pieces, rels = top_split(x, RELS, parens=True)
        rows = []
        for n, pc in enumerate(pieces):
            sub = break_sum(pc.strip())
            if n == 0:
                rows += ["& " + sub[0]] + ["& " + y for y in sub[1:]]
            else:
                rows += ["&\\quad " + rels[n - 1].strip() + " " + sub[0]] + ["&\\quad " + y for y in sub[1:]]
        if len(rows) == 1: out.append(x0); continue
        # short neighbours stay on one line
        merged = [rows[0]]
        for r in rows[1:]:
            if len(merged[-1]) + len(r) < 95 and not r.startswith("&\\quad \\qquad"): merged[-1] += " " + r[len("&\\quad "):]
            else: merged.append(r)
        out.append("\\begin{aligned} " + " \\\\ ".join(merged) + " \\end{aligned}" + (" " + tag if tag else ""))
    if len(out) == 1 and out[0] == d.strip(): return "\\[" + d + "\\]"
    return "\\begin{gather*}" + " \\\\ ".join(out) + "\\end{gather*}"


if __name__ == "__main__":
    main()
