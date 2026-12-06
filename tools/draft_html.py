#!/usr/bin/env python3
"""Build the HTML page of a draft announcement from its markdown source.

Usage: python3 tools/draft_html.py docs/draft-blr-negative-coefficients-v1.md
Writes the .html next to the .md. Needs the package `markdown`.
The formulas are Unicode text (no script), so the page can be indexed as it is.
"""
import sys, re, json, html, pathlib
import markdown

SITE = "https://quasimondo.github.io/mock-theta-census/"
META = {
    "draft-blr-negative-coefficients-v1": {
        "description": "Research announcement (draft): two q-hypergeometric series for every component of the vector-valued Maass forms of Bringmann, Lovejoy and Rolen, and the negative coefficients of all of them from the same series at 1/q, for every k. Proofs written by AI models, not yet verified by a mathematician.",
        "keywords": "q-hypergeometric series, Maass forms, mock theta functions, quantum modular forms, Bringmann, Lovejoy, Rolen, Bailey pairs, indefinite theta series, Hecke-type double sums, q-Hermite polynomials, Virasoro minimal models, finitized characters, negative coefficients",
        "author": "Mario Klingemann",
        "date": "2026-12-06",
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
p,li{max-width:74ch}
pre{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:14px 16px;overflow-x:auto}
pre code{font:15px/1.7 "DejaVu Sans Mono","Noto Sans Mono","Cambria Math","Noto Sans Math","STIX Two Math",monospace;color:var(--chalk)}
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
    body = markdown.markdown(text, extensions=["extra"])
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
<meta name="citation_technical_report_institution" content="mock-theta-census (research announcement, draft)">
<meta name="DC.title" content="{e(title)}">
<meta name="DC.creator" content="{e(meta['author'])}">
<meta name="DC.date" content="{meta['date']}">
<meta property="og:type" content="article">
<meta property="og:title" content="{e(title)}">
<meta property="og:description" content="{e(meta['description'])}">
<meta property="og:url" content="{url}">
<link href="https://fonts.googleapis.com/css2?family=Newsreader:opsz,wght@6..72,500;6..72,600&family=IBM+Plex+Sans:wght@400;500;600&display=swap" rel="stylesheet">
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
