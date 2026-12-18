#!/usr/bin/env python3
"""Build a LaTeX version (amsart) of a draft announcement from its markdown source, and its PDF.

Usage: python3 tools/draft_tex.py docs/draft-odd-even-partitions-v4.md
Writes the .tex next to the .md and runs pdflatex twice (the .pdf next to it; auxiliary files in a temporary folder).

The markdown source is the one of tools/draft_html.py: LaTeX formulas in $...$ and in fenced blocks ```math.
What this script does with it:
- the line "# ..." is the title; the paragraphs before "## Abstract" (the draft line, the authorship line, the
  status, the keywords) give the date, the keywords and an unnumbered section "Authorship and status";
- the section "## Abstract" is the abstract; "## N. Title" are numbered sections; "## References" becomes the
  bibliography, and [KEY] or [KEY, detail] in the text becomes a citation; "## How to cite" is left out (it cites
  the web page);
- a paragraph that starts with **Theorem 1 (title).** (also Conjecture, Proposition, Lemma, Corollary, with any
  label, title optional) opens a statement set in italics; it extends over the displays and the paragraphs that
  follow as long as these start with a lower-case letter or "(" (the continuation of a sentence), or up to a
  line <!--/statement--> in the source;
- everything else (lists, tables, links, code) is converted by pandoc.
Needs pandoc and a TeX installation with amsart, lmodern, microtype, booktabs, longtable, hyperref, newunicodechar.
"""
import sys, re, subprocess, pathlib, tempfile, shutil

KINDS = "Theorem|Conjecture|Proposition|Lemma|Corollary"
SHORT = {   # running heads (the file name without its version)
    "draft-odd-even-partitions": "A parity term in the number of odd-even partitions",
    "draft-zfamily": "A two-variable family containing the fifth-order mock theta functions",
    "draft-blr-negative-coefficients": "Negative coefficients of q-hypergeometric Maass forms",
}
PREAMBLE = r"""\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage{microtype}
\usepackage{amsmath,amssymb,amsthm}
\usepackage[a4paper,margin=1.15in]{geometry}
\usepackage{booktabs,longtable,array,calc}
\usepackage{enumitem}
\usepackage{etoolbox}
\usepackage{needspace}
% a section does not start in the last lines of a page: see the \needspace before each section in the body
\raggedbottom
\AtBeginEnvironment{longtable}{\small}
\usepackage{xcolor}
\usepackage[colorlinks=true,linkcolor=black,citecolor=black,urlcolor=blue!50!black]{hyperref}
\usepackage{newunicodechar}
\newunicodechar{−}{\ensuremath{-}}
\newunicodechar{≤}{\ensuremath{\le}}
\newunicodechar{≥}{\ensuremath{\ge}}
\newunicodechar{′}{\ensuremath{'}}
\newunicodechar{½}{\ensuremath{\tfrac12}}
\newunicodechar{≈}{\ensuremath{\approx}}
\newunicodechar{·}{\ensuremath{\cdot}}
\providecommand{\tightlist}{\setlength{\itemsep}{2pt}\setlength{\parskip}{0pt}}
\setlist{leftmargin=2em}
\newenvironment{statement}[2]{\par\medskip\noindent\textbf{#1}\if\relax\detokenize{#2}\relax\else\ \textup{(#2)}\fi\textbf{.}\ \itshape}{\par\medskip}
\tolerance=1200
\emergencystretch=3em
\allowdisplaybreaks[2]
\renewcommand{\arraystretch}{1.15}
"""

def pandoc(md):
    r = subprocess.run(["pandoc", "-f", "markdown-auto_identifiers+pipe_tables+tex_math_dollars", "-t", "latex", "--wrap=none", "--columns=100000"],
                       input=md, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr[-2000:])
    return r.stdout

def blocks_of(text):
    """Split into blocks at blank lines; a fenced block is one block."""
    out, cur, fence = [], [], False
    for line in text.split("\n"):
        if line.startswith("```"):
            fence = not fence; cur.append(line)
            if not fence: out.append("\n".join(cur)); cur = []
            continue
        if fence: cur.append(line); continue
        if line.strip() == "":
            if cur: out.append("\n".join(cur)); cur = []
        else: cur.append(line)
    if cur: out.append("\n".join(cur))
    return out

def is_math(b): return b.startswith("```math")
def math_md(b): return "$$\n" + b[len("```math"):].rsplit("```", 1)[0].strip("\n") + "\n$$"

def mathify(text):
    """In running text (outside formulas, code and link targets) set OE(n) and the single letters n, N, j, k, m as mathematics."""
    parts = re.split(r"(\$[^$\n]+?\$|`[^`\n]*`|\]\([^)\s]*\)|https?://\S+)", text)
    def num(t): return re.sub(r"(?<=\d) (?=\d)", r"\\,", t)
    for i in range(0, len(parts), 2):
        t = parts[i]
        t = re.sub(r"\bOE\(([0-9nN ,+\-−]*[0-9nN])\)", lambda m: "$\\mathrm{OE}(%s)$" % num(m.group(1)).replace("−", "-"), t)
        t = re.sub(r"(?<![\w$\\/.\-])([nN]) (=|≤|≥|<|>) (\d[\d ]*\d|\d)(?![\d])", lambda m: "$%s%s%s$" % (m.group(1), {"=": "=", "≤": "\\le ", "≥": "\\ge ", "<": "<", ">": ">"}[m.group(2)], num(m.group(3))), t)
        t = re.sub(r"(?<![\w$\\/.\-*(])([nNjkm])(?![\w$'’/\-*])", r"$\1$", t)
        parts[i] = t
    return "".join(parts)

def statements(blocks):
    """Mark the statements by placeholders; returns the new blocks and the list of (label) of the statements."""
    out, labels, i = [], [], 0
    head = re.compile(r"^\*\*((?:%s) [^(*]*?)(?: \((.*?)\))?\.\*\*\s*" % KINDS)        # **Theorem 1 (title).** text
    head2 = re.compile(r"^\*\*((?:%s) [^(*]*?)\*\*\s*" % KINDS)                         # **Theorem 1** (note). text
    def parse(b):
        m = head.match(b)
        if m: return m.group(1).strip(), m.group(2) or "", b[m.end():]
        m = head2.match(b)
        if not m: return None
        rest = b[m.end():]; note = ""
        if rest.startswith("("):
            depth = 0
            for j, ch in enumerate(rest):
                depth += ch == "("; depth -= ch == ")"
                if depth == 0: break
            note, rest = rest[1:j], rest[j + 1:]
        if not rest.startswith("."): return None
        return m.group(1).strip(), note, rest[1:].lstrip()
    while i < len(blocks):
        b = blocks[i]; p = parse(b)
        if not p: out.append(b); i += 1; continue
        k = len(labels); labels.append(p[0])
        out.append("STMTBEGIN%dX %s STMTMID%dX %s" % (k, p[1], k, p[2]))
        i += 1
        while i < len(blocks):
            c = blocks[i]
            if c.strip() == "<!--/statement-->": i += 1; break
            if is_math(c) or re.match(r"^[a-z(]", c): out.append(c); i += 1
            elif re.match(r"^(- |\d+\. )", c) and out[-1].rstrip().endswith(":"): out.append(c); i += 1      # a list announced by a colon
            else: break
        out.append("STMTEND%dX" % k)
    return out, labels

def convert(blocks):
    blocks, labels = statements(blocks)
    md = "\n\n".join(math_md(b) if is_math(b) else mathify(b) for b in blocks)
    tex = pandoc(md)
    tex = re.sub(r"\\texttt\{((?:[^{}\\]|\\.)*)\}", lambda m: "\\texttt{%s}" % m.group(1).replace("/", "/\\allowbreak ").replace("\\_", "\\_\\allowbreak ").replace("-", "-\\allowbreak "), tex)   # paths may break
    tex = re.sub(r"\n\n+\\\[", r"\n\\[", tex)                            # a display belongs to the paragraph before it
    tex = re.sub(r"\\\]\n\n+(?=[a-z(])", r"\\]\n", tex)                     # and a lower-case continuation to the display
    for k, lab in enumerate(labels):
        tex = re.sub(r"STMTBEGIN%dX ?(.*?) ?STMTMID%dX ?" % (k, k), lambda m: "\\begin{statement}{%s}{%s}" % (lab, m.group(1).strip()), tex, flags=re.S)
        tex = re.sub(r"\n*STMTEND%dX" % k, lambda m: "\n\\end{statement}", tex)
    return tex

def cites(tex, keys):
    for key in sorted(keys, key=len, reverse=True):
        tex = re.sub(r"\{\[\}%s, ([^\]{}]*(?:\{[^{}]*\}[^\]{}]*)*?)\{\]\}" % re.escape(key), lambda m: "\\cite[%s]{%s}" % (m.group(1), key), tex)
        tex = tex.replace("{[}%s{]}" % key, "\\cite{%s}" % key)
    return tex

def main(path):
    src = pathlib.Path(path); text = src.read_text(encoding="utf-8")
    blocks = blocks_of(text)
    title = next(b for b in blocks if b.startswith("# "))[2:].strip()
    # sections
    secs, cur = [("FRONT", [])], None
    for b in blocks:
        if b.startswith("# "): continue
        if b.strip() == "---": continue
        if b.startswith("## "): secs.append((b[3:].strip(), []))
        else: secs[-1][1].append(b)
    front = secs[0][1]; date = ""; keywords = ""; notes = []; msc = None
    for b in front:
        m = re.match(r"^\*\*Research announcement\. (Draft v\d+, [^.*]*?\d{4})", b)
        if m: date = m.group(1); continue
        m = re.match(r"^\*\*Keywords\.\*\*\s*(.*)$", b, re.S)
        if m: keywords = m.group(1).strip().rstrip("."); continue
        m = re.match(r"^\*\*Mathematics Subject Classification \((\d+)\)\.\*\*\s*(.*)$", b, re.S)
        if m: msc = (m.group(1), m.group(2).strip().rstrip(".")); continue
        notes.append(b)
    refs = []; body = []; abstract = []
    for name, bl in secs[1:]:
        if name == "Abstract": abstract = bl
        elif name == "References": refs = bl
        elif name == "How to cite": continue
        else: body.append((re.sub(r"^\d+\.\s*", "", name), bl))
    # bibliography
    items = []
    for b in refs:
        for line in b.split("\n"):
            m = re.match(r"^- \[([^\]]+)\]\s*(.*)$", line)
            if m: items.append((m.group(1), m.group(2)))
            elif items and line.strip(): items[-1] = (items[-1][0], items[-1][1] + " " + line.strip())
    keys = [k for k, _ in items]
    out = [PREAMBLE]
    short = SHORT.get(re.sub(r"-v\d+$", "", src.stem)) or (title if len(title) <= 60 else re.split(r"[,:;]", title)[0])
    out.append("\\title[%s]{%s}" % (pandoc(short).strip(), pandoc(title).strip()))
    out.append("\\author{Mario Klingemann}")
    out.append("\\date{%s}" % date)
    if keywords: out.append("\\keywords{%s}" % pandoc(keywords).strip())
    if msc: out.append("\\subjclass[%s]{%s}" % msc)
    out.append("\\begin{document}")
    out.append("\\begin{abstract}\n" + cites(convert(abstract), keys).strip() + "\n\\end{abstract}")
    out.append("\\maketitle")
    # room that a heading needs below it, in lines; the status section is plain text and may start lower on page 1
    if notes: out.append("\\needspace{6\\baselineskip}\n\\section*{Authorship and status}\n" + cites(convert(notes), keys))
    for name, bl in body:
        out.append("\\needspace{10\\baselineskip}\n\\section{%s}\n" % pandoc(name).strip() + cites(convert(bl), keys))
    if items:
        longest = max(keys, key=len)
        bib = ["\\needspace{8\\baselineskip}\n\\begin{thebibliography}{%s}" % longest]
        for k, t in items: bib.append("\\bibitem[%s]{%s} %s" % (k, k, cites(pandoc(t).strip(), keys)))
        bib.append("\\end{thebibliography}")
        out.append("\n".join(bib))
    out.append("\\end{document}\n")
    tex = "\n\n".join(out)
    dst = src.with_suffix(".tex"); dst.write_text(tex, encoding="utf-8")
    tmp = pathlib.Path(tempfile.mkdtemp())
    for _ in range(2):
        r = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "-output-directory", str(tmp), str(dst.resolve())], capture_output=True, text=True, errors="replace")
        if r.returncode:
            log = r.stdout; i = log.find("\n!"); sys.exit("pdflatex failed:\n" + log[i:i + 1500])
    log = (tmp / (dst.stem + ".log")).read_text(errors="replace")
    over = re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\)", log)
    shutil.copy(tmp / (dst.stem + ".pdf"), src.with_suffix(".pdf"))
    pages = re.search(r"Output written on .*?\((\d+) pages", log.replace("\n", ""))
    print("%s and .pdf written (%s pages); overfull boxes: %d (largest %s pt); undefined: %d" % (dst, pages.group(1) if pages else "?", len(over), max(map(float, over)) if over else 0, log.count("undefined")))
    shutil.rmtree(tmp)

if __name__ == "__main__":
    main(sys.argv[1])
