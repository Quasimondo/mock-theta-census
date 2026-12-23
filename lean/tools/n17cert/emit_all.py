"""Writes the data modules lean/MockTheta/N17Dnn.lean from certs.pkl."""
import pickle, sys, os
from emit import fmt_cert
D = pickle.load(open('certs.pkl', 'rb'))
certs = D['certs']
NMOD = int(sys.argv[1]) if len(sys.argv) > 1 else 24
OUT = sys.argv[2] if len(sys.argv) > 2 else '../../lean/MockTheta'
pairs = sorted(certs)
def weight(rl):
    C = certs[rl]; d = (rl[0] - 1) // 2
    return d * (1 + C['f'] * C['K'] / 5000) + 10
tot = sum(weight(p) for p in pairs)
mods = [[] for _ in range(NMOD)]
acc = 0
for p in pairs:
    i = min(NMOD - 1, int(acc / tot * NMOD))
    mods[i].append(p); acc += weight(p)
names = []
for i, ps in enumerate(mods):
    mod = f"N17D{i+1:02d}"
    names.append(mod)
    out = [f"""module

public import MockTheta.N17Check

/-!
# v261 Corollary 125 (4): certificates, part {i+1} of {NMOD}

The certificates for the {len(ps)} pairs `(r, ℓ)` from `({ps[0][0]}, {ps[0][1]})` to
`({ps[-1][0]}, {ps[-1][1]})`, each with the kernel check `n17_chk C = true` (`decide +kernel`).
Generated data (format: `N17Cert` in `N17Check`); the numbers are hexadecimal.
-/

@[expose] public section

namespace MockTheta.N17
"""]
    for (r, l) in ps:
        nm = f"n17_c{r}_{l}"
        out.append(fmt_cert(nm, certs[(r, l)]))
        out.append("")
        out.append("set_option maxRecDepth 100000 in")
        out.append(f"theorem {nm}_ok : n17_chk {nm} = true := by decide +kernel\n")
    tab = f"n17_tab{i+1:02d}"
    out.append("/-- The certificates of this file. -/")
    lst = "[" + ", ".join(f"n17_c{r}_{l}" for r, l in ps) + "]"
    import textwrap
    out.append(f"def {tab} : List N17Cert :=")
    out.append("\n".join(textwrap.wrap(lst, 96, initial_indent="  ", subsequent_indent="   ")))
    out.append("")
    out.append("set_option maxRecDepth 100000 in")
    out.append(f"theorem {tab}_ok : n17_AllOk {tab} :=")
    chain = " <| ".join(f"n17_allOk_cons n17_c{r}_{l}_ok" for r, l in ps) + " <| n17_allOk_nil"
    out.append("\n".join(textwrap.wrap(chain, 96, initial_indent="  ", subsequent_indent="    ")))
    out.append("\nend MockTheta.N17\n\nend\n")
    txt = "\n".join(out)
    assert max(len(x) for x in txt.split("\n")) <= 100
    open(os.path.join(OUT, mod + ".lean"), 'w').write(txt)
    print(mod, len(ps), ps[0], ps[-1], len(txt), round(sum(weight(p) for p in ps)))
pickle.dump([(n, m) for n, m in zip(names, mods)], open('mods.pkl', 'wb'))
