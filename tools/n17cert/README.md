# Certificates for v261 Corollaries 125, 127 (4)

Generator of `MockTheta/N17D01.lean` … `N17D24.lean` and `MockTheta/N17Cor125.lean` (from
`final_tpl.lean`): `gen.py` searches one certificate per pair (r, ℓ) (python-flint) and checks it
with a python mirror of the Lean checker `n17_chk` (`MockTheta/N17Check.lean`); `all.py` runs the
search over all pairs needed for odd h ≤ 9999; `emit.py`, `emit_all.py`, `emit_final.py` write the
Lean files. Written by a Claude Fable 5.2 helper on 23 Dec 2026; paths inside the scripts refer to
the scratch folder `tmp/t296/` where they were run.
