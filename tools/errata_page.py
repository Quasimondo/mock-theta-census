"""Builds docs/errata-v1.html from docs/errata.md (the page is generated; edit the Markdown file).

Usage (from anywhere):  python3 tools/errata_page.py            writes docs/errata-v1.html
                        python3 tools/errata_page.py --check    only reports whether it is up to date
"""
import os, re, sys, html
import markdown

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "docs", "errata.md")
OUT = os.path.join(ROOT, "docs", "errata-v1.html")
BLOB = "https://github.com/Quasimondo/mock-theta-census/blob/main/"

md = open(SRC, encoding="utf-8").read()
title = md.split("\n", 1)[0].lstrip("# ").strip()
body_md = md.split("\n", 1)[1]


# the formulas use _ and single * as plain characters (subscripts, σ*), not as emphasis
def protect(line):
    if line.startswith("    "): return line                    # indented formula blocks are code
    segs = line.split("`")
    for k in range(0, len(segs), 2):                            # outside code spans only
        t = segs[k].replace("_", r"\_")
        segs[k] = re.sub(r"(?<!\*)\*(?!\*)", r"\\*", t)
    return "`".join(segs)
body_md = "\n".join(protect(l) for l in body_md.split("\n"))
# relative links to Markdown files point into the repository on GitHub (and lose the escapes added above)
def relink(m):
    t = m.group(1).replace("\\_", "_")
    return "](" + (t if re.match(r"https?:|#", t) else BLOB + "docs/" + t) + ")"
body_md = re.sub(r"\]\(([^)]+)\)", relink, body_md)

body = markdown.markdown(body_md, extensions=["tables"])

# code spans that name a file of the repository become links to it
def link_path(m):
    p = html.unescape(m.group(1))
    if re.fullmatch(r"(docs|psi_star|tools|lean|census3)/[\w./\-]+\.(py|md|json|txt|lean)", p):
        return f'<a href="{BLOB}{p}"><code>{m.group(1)}</code></a>'
    return m.group(0)
body = re.sub(r"<code>([^<]+)</code>", link_path, body)

page = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)} · mock-theta-census</title>
<meta name="description" content="Errors we believe we found in published and circulated papers, graded, each with the corrected form and the script that checks it.">
<link href="https://fonts.googleapis.com/css2?family=Newsreader:opsz,wght@6..72,500;6..72,600&family=IBM+Plex+Sans:wght@400;500;600&display=swap" rel="stylesheet">
<style>
:root{{color-scheme:dark;--bg:#1a2123;--panel:#222b2e;--ink:#eef0ea;--muted:#a7b1ae;--line:#38454a;--teal:#5fd3c0;--chalk:#f3e9a6}}
*{{box-sizing:border-box}}
html,body{{margin:0;background:var(--bg);color:var(--ink)}}
body{{font:16px/1.6 "IBM Plex Sans",system-ui,sans-serif;padding:clamp(28px,6vw,72px) max(5vw,18px)}}
.wrap{{max-width:980px;margin:0 auto}}
h1{{font:600 clamp(30px,4.5vw,46px)/1.1 Newsreader,Georgia,serif;letter-spacing:-.02em;margin:0 0 18px}}
h2{{font:600 13px/1.2 "IBM Plex Sans",system-ui,sans-serif;letter-spacing:.08em;text-transform:uppercase;color:var(--muted);margin:40px 0 14px}}
p,li{{max-width:78ch}}
p strong:first-child{{color:var(--chalk)}}
a{{color:var(--teal)}}
code{{font:14px/1.4 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;background:var(--panel);padding:1px 5px;border-radius:4px}}
pre{{background:var(--panel);border-left:3px solid var(--teal);border-radius:0 8px 8px 0;padding:12px 16px;overflow-x:auto}}
pre code{{background:none;padding:0;font-size:15px;color:var(--chalk)}}
.tablewrap{{overflow-x:auto;margin:0 -4px}}
table{{border-collapse:collapse;font-size:14px;width:100%}}
th,td{{border-bottom:1px solid var(--line);padding:8px 8px;text-align:left;vertical-align:top}}
th{{color:var(--muted);font-weight:600}}
.back{{font-size:14px;margin:0 0 26px}}
.gen{{font-size:13px;color:var(--muted);margin-top:40px;border-top:1px solid var(--line);padding-top:14px}}
</style>
</head>
<body><div class="wrap">
<p class="back"><a href="index.html">← mock-theta-census</a></p>
<h1>{html.escape(title)}</h1>
{body.replace("<table>", '<div class="tablewrap"><table>').replace("</table>", "</table></div>")}
<p class="gen">Generated from <a href="{BLOB}docs/errata.md"><code>docs/errata.md</code></a> by <a href="{BLOB}tools/errata_page.py"><code>tools/errata_page.py</code></a>. Corrections to this page are welcome.</p>
</div></body>
</html>
"""

if "--check" in sys.argv:
    same = os.path.exists(OUT) and open(OUT, encoding="utf-8").read() == page
    print("docs/errata-v1.html is", "up to date" if same else "NOT up to date")
    sys.exit(0 if same else 1)
open(OUT, "w", encoding="utf-8").write(page)
print("wrote docs/errata-v1.html,", len(page), "characters")
