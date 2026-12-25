"""Writes lean/MockTheta/N17Cor125.lean (the list of generic pairs is generated)."""
import pickle, textwrap
D = pickle.load(open('certs.pkl', 'rb'))
mods = pickle.load(open('mods.pkl', 'rb'))
gen = sorted(D['gen'])
n = len(mods)
imports = "\n".join(f"public import MockTheta.{m}" for m, _ in mods)
tabs = [f"n17_tab{i+1:02d}" for i in range(n)]
tab_def = " ++ (".join(tabs) + ")" * (n - 1)
tab_def = "\n".join(textwrap.wrap(tab_def, 96, initial_indent="  ", subsequent_indent="    "))
tab_ok = " <| ".join(f"n17_allOk_append {t}_ok" for t in tabs[:-1]) + f" <| {tabs[-1]}_ok"
tab_ok = "\n".join(textwrap.wrap(tab_ok, 96, initial_indent="  ", subsequent_indent="    "))
gen_def = "[" + ", ".join(f"({r}, {l})" for r, l in gen) + "]"
gen_def = "\n".join(textwrap.wrap(gen_def, 96, initial_indent="  ", subsequent_indent="   "))
ncert = sum(len(m) for _, m in mods)
tpl = open('final_tpl.lean').read()
txt = (tpl.replace("@IMPORTS@", imports).replace("@TABDEF@", tab_def).replace("@TABOK@", tab_ok)
       .replace("@GENDEF@", gen_def).replace("@NGEN@", str(len(gen))).replace("@NCERT@", str(ncert))
       .replace("@NMOD@", str(n)))
assert "@" not in txt.replace("@[expose]", "")
bad = [l for l in txt.split("\n") if len(l) > 100]
assert not bad, bad
open('../../lean/MockTheta/N17Cor125.lean', 'w').write(txt)
print(len(gen), ncert, n)
