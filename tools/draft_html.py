#!/usr/bin/env python3
"""Build the HTML page of a draft announcement from its markdown source.

Usage: python3 tools/draft_html.py docs/draft-blr-negative-coefficients-v8.md
Writes the .html next to the .md.

The source has LaTeX formulas: $...$ in the text and fenced blocks ```math for
displays (both are also rendered by GitHub). They are typeset here, at build
time, with KaTeX, so the page is static: no script runs in the browser, and
each formula carries MathML with its TeX source for search engines.

Needs the Python package `markdown`, and node with the package `katex`
(`npm install katex` in some folder, then NODE_PATH=<folder>/node_modules).
"""
import sys, re, json, html, pathlib, subprocess, os
import markdown

NODE = r"""
const katex = require('katex');
const items = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const out = items.map(([tex, display]) => katex.renderToString(tex,
  {displayMode: display, output: 'htmlAndMathml', throwOnError: true, strict: 'error'}));
console.log(JSON.stringify({version: katex.version, html: out}));
"""

def typeset(text):
    """Replace the formulas by placeholders; return the text and the list of formulas."""
    items = []
    def block(m):
        items.append((m.group(1).strip(), True)); return f"\n\nMATHBLOCK{len(items)-1}X\n\n"
    def inline(m):
        items.append((m.group(1).strip(), False)); return f"MATHINLINE{len(items)-1}X"
    text = re.sub(r"```math\n(.*?)\n```", block, text, flags=re.S)
    text = re.sub(r"\$([^$\n]+?)\$", inline, text)
    r = subprocess.run(["node", "-e", NODE], input=json.dumps(items), capture_output=True, text=True, env=os.environ)
    if r.returncode: sys.exit(r.stderr[-1500:])
    res = json.loads(r.stdout)
    return text, res["html"], res["version"]

SITE = "https://quasimondo.github.io/mock-theta-census/"
META = {
    "draft-irrationality-exponents-v1": {
        "description": "Research announcement (draft): upper bounds for irrationality exponents at q = 1/b, b an integer with |b| >= 2. Euler's product prod(1 - b^-n): 41 pi^2/(21 pi^2 - 30) = 2.2828, against 7/3 (Bundschuh 1970). All seven third-order mock theta functions of Ramanujan and Watson: 3 for f, phi, psi, nu, omega and 168/53 for chi, rho. Cohen's sigma*: 2.8420; the false theta function Psi_3: 7/3; two q-series of Maass forms of Q(sqrt 2): 6.5038. Method: Pade approximants of Matala-aho and Vaananen, iterated q-difference equations, and division by common cyclotomic factors (Krisman), with new sources of such factors. Proofs written by AI models, rechecked by a second model, not verified by a mathematician.",
        "keywords": "irrationality exponent, irrationality measure, Euler product, q-Pochhammer symbol, partition generating function, mock theta functions, third-order mock theta functions, Ramanujan, false theta functions, q-series, Pade approximation, q-difference equations, cyclotomic polynomials, Eisenstein integers, Maass forms, Diophantine approximation",
        "author": "Mario Klingemann",
        "date": "2026-12-18",
    },
    "draft-zfamily-v10": {
        "description": "Research announcement (draft): the two-variable q-series F(z,y;q) = sum z^n q^(n(n+1)/2) (y;q)_n contains Ramanujan's fifth-order mock theta functions; an exact formula by state integrals of Faddeev's quantum dilogarithm, growth at roots of unity given by the volume of an ideal tetrahedron, the growth along the radius at every root of unity (a threshold at odd order, a finite limit at even order), the classical transformation laws at z = 1, and a matrix-valued holomorphic quantum modular form with Jacobi variables. Proofs written by AI models, not yet verified by a mathematician.",
        "keywords": "mock theta functions, fifth-order mock theta functions, Ramanujan, state integrals, Faddeev quantum dilogarithm, Nahm sums, quantum modular forms, holomorphic quantum modular forms, Jacobi variable, Mordell integral, false theta functions, ideal tetrahedron, Bloch-Wigner dilogarithm, volume conjecture, resurgence, radial limits at roots of unity",
        "author": "Mario Klingemann",
        "date": "2026-12-22",
    },
    "draft-odd-even-partitions-v5": {
        "description": "Research announcement (draft) on the number OE(n) of odd-even partitions of Andrews: after Jang's main term, a parity term of size exp(sqrt(Cl2 n)) with Cl2 the volume of the regular ideal tetrahedron. Theorem 1: OE(n) = M(n) + (-1)^n W_J(n) + F_4(n) + O(n^(-5/4) exp((sqrt(Cl2)/2) sqrt n)) with a convergent Bessel series M, a second Bessel series cut after floor(sqrt(n)/2) terms and an explicit term of the fourth roots of unity. Theorem 2: the theta-weighted sums c(n) are led by the tetrahedron term, down to the sixth roots of unity. A conjecture for all roots of unity with dual terms. Proofs by AI models, rechecked by a second model, not verified by a mathematician.",
        "keywords": "odd-even partitions, partitions with alternating parity, partition asymptotics, Andrews, Jang, Nahm sums, asymptotics at roots of unity, circle method, Clausen function, ideal tetrahedron volume, state integrals, quantum dilogarithm, Ramanujan lost notebook",
        "author": "Mario Klingemann",
        "date": "2026-12-18",
    },
    "draft-blr-negative-coefficients-v9": {
        "description": "Research announcement (draft): two q-hypergeometric series for every component of the vector-valued Maass forms of Bringmann, Lovejoy and Rolen, the negative coefficients for k = 1 as q-hypergeometric double sums, and the negative coefficients of all components from the same series at 1/q, for every k; the same for their second family F_2, F_4, built on Ramanujan's functions sigma and sigma*. Proofs written by AI models, not yet verified by a mathematician.",
        "keywords": "q-hypergeometric series, Maass forms, mock theta functions, quantum modular forms, Bringmann, Lovejoy, Rolen, Bailey pairs, indefinite theta series, Hecke-type double sums, q-Hermite polynomials, Virasoro minimal models, finitized characters, negative coefficients, Cohen's Maass form, sigma and sigma*, Andrews, Dyson, Hickerson",
        "author": "Mario Klingemann",
        "date": "2026-12-18",
    },
}
CSS = """
:root{color-scheme:dark;--bg:#1a2123;--panel:#222b2e;--ink:#eef0ea;--muted:#a7b1ae;--line:#38454a;--teal:#5fd3c0;--chalk:#f3e9a6}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink)}
body{font:17px/1.6 "IBM Plex Sans",system-ui,"Noto Sans Math","Cambria Math","STIX Two Math",sans-serif;padding:clamp(24px,6vw,64px) max(5vw,16px)}
.wrap{max-width:820px;margin:0 auto}
h1{font:600 clamp(28px,4.6vw,44px)/1.1 Newsreader,Georgia,serif;letter-spacing:-.015em;margin:0 0 18px}
h2{font:600 26px/1.2 Newsreader,Georgia,serif;margin:38px 0 10px}
table{border-collapse:collapse;display:block;overflow-x:auto;margin:14px 0;font-size:.92em}
th,td{border:1px solid var(--line);padding:5px 9px;text-align:left;white-space:nowrap}
th{background:var(--panel)}
p,li{max-width:74ch}
.math{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:6px 16px;margin:16px 0;overflow-x:auto;overflow-y:hidden;color:var(--chalk)}
.math .katex-display{margin:.7em 0;text-align:left}
.math .katex-display>.katex{text-align:left}
.katex{font-size:1.08em}
@media print{:root{color-scheme:light;--bg:#fff;--panel:#fff;--ink:#000;--muted:#444;--line:#bbb;--teal:#064;--chalk:#000}body{font-size:11.5pt;padding:0}.nav{display:none}.math{border:0;padding:0;overflow:visible}h2{break-after:avoid}.math,li{break-inside:avoid}}
code{font-size:.92em}
hr{border:0;border-top:1px solid var(--line);margin:28px 0}
a{color:var(--teal)}
.nav{font-size:14px;color:var(--muted);margin-bottom:26px}
"""

def main(path):
    src = pathlib.Path(path)
    stem = src.stem
    meta = META[stem]
    text = src.read_text(encoding="utf-8")
    title = re.match(r"# (.+)", text).group(1).strip()
    text, maths, kver = typeset(text)
    body = markdown.markdown(text, extensions=["extra"])
    body = re.sub(r"<p>MATHBLOCK(\d+)X</p>", lambda m: '<div class="math">' + maths[int(m.group(1))] + "</div>", body)
    body = re.sub(r"MATHINLINE(\d+)X", lambda m: maths[int(m.group(1))], body)
    assert "MATHBLOCK" not in body and "MATHINLINE" not in body
    url = SITE + stem + ".html"
    ld = {"@context": "https://schema.org", "@type": "ScholarlyArticle", "headline": title,
          "author": {"@type": "Person", "name": meta["author"]}, "datePublished": meta["date"],
          "description": meta["description"], "keywords": meta["keywords"], "url": url,
          "creativeWorkStatus": "Draft", "inLanguage": "en"}
    e = html.escape
    out = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(title)} (research announcement, draft)</title>
<meta name="description" content="{e(meta['description'])}">
<meta name="keywords" content="{e(meta['keywords'])}">
<meta name="author" content="{e(meta['author'])}">
<link rel="canonical" href="{url}">
<meta name="citation_title" content="{e(title)}">
<meta name="citation_author" content="{e(meta['author'])}">
<meta name="citation_publication_date" content="{meta['date'].replace('-', '/')}">
<meta name="citation_pdf_url" content="{SITE}{stem}.pdf">
<meta name="citation_technical_report_institution" content="mock-theta-census (research announcement, draft)">
<meta name="DC.title" content="{e(title)}">
<meta name="DC.creator" content="{e(meta['author'])}">
<meta name="DC.date" content="{meta['date']}">
<meta property="og:type" content="article">
<meta property="og:title" content="{e(title)}">
<meta property="og:description" content="{e(meta['description'])}">
<meta property="og:url" content="{url}">
<link href="https://fonts.googleapis.com/css2?family=Newsreader:opsz,wght@6..72,500;6..72,600&family=IBM+Plex+Sans:wght@400;500;600&display=swap" rel="stylesheet">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@{kver}/dist/katex.min.css">
<script type="application/ld+json">{json.dumps(ld, ensure_ascii=False)}</script>
<style>{CSS}</style>
</head>
<body><div class="wrap">
<div class="nav"><a href="./">mock-theta-census</a> · research announcement · draft</div>
<article>
{body}
</article>
</div></body>
</html>
"""
    dst = src.with_suffix(".html")
    dst.write_text(out, encoding="utf-8")
    print(len(out), "characters written to", dst)

if __name__ == "__main__":
    main(sys.argv[1])
