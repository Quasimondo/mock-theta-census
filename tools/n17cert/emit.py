import pickle

def fmt_list(L, indent=4, width=97):
    """Lean list literal of naturals (hex), lines <= width."""
    if not L: return "[]"
    items = [hex(x) for x in L]
    lines = []; cur = " " * indent
    for i, it in enumerate(items):
        tok = it + ("," if i < len(items) - 1 else "]")
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur.rstrip()); cur = " " * indent
        cur += tok + " "
    lines.append(cur.rstrip())
    s = "\n".join(lines)
    return "[" + s.lstrip() if len(lines) == 1 and len(s) + 14 < width else "[\n" + s

def fmt_cert(name, C):
    out = [f"/-- The certificate for `(r, ℓ) = ({C['r']}, {C['l']})`. -/",
           f"def {name} : N17Cert where"]
    for key in ['r', 'l', 'f', 'K', 'k', 's', 'mu']:
        out.append(f"  {key} := {C[key]}")
    for key in ['G', 'M', 'U', 'V']:
        out.append(f"  {key} := " + fmt_list(C[key]))
    parts = [f"({q}, {fmt_list(w, 4, 93)})" for q, w in C['inv']]
    inv = "[" + ", ".join(parts) + "]"
    if "\n" in inv or len(inv) + 9 > 99:
        inv = "[\n    " + ",\n    ".join(parts) + "]"
    out.append("  inv := " + inv)
    return "\n".join(out)

if __name__ == '__main__':
    D = pickle.load(open('certs.pkl', 'rb'))
    certs = D['certs']
    import sys
    pairs = [(9, 5), (97, 101), (391, 19), (561, 13), (5, 29)]
    hdr = """import MockTheta.N17Check
open MockTheta.N17
"""
    body = [hdr]
    for i, rl in enumerate(pairs):
        body.append(fmt_cert(f"tc{i}", certs[rl]))
        body.append("")
        body.append("set_option maxRecDepth 100000 in")
        body.append(f"theorem tc{i}_ok : n17_chk tc{i} = true := by decide +kernel\n")
    open('test1.lean', 'w').write("\n".join(body))
    print(max(len(l) for l in "\n".join(body).split("\n")))
