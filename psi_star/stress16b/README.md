# Stress test round 16b (own code)

Brief: `docs/psi-star-stress-test-brief-v16b.md`. Report: `docs/psi-star-stress-test-v16b.md`.
Nothing from `psi_star/v108` … `v127` is imported or copied. Reused own code: `stress14a/core14a.py` (Φ_b, F, ω, the closed
form of Theorem 120), `stress14b/cor6.py` (negative cone sums), `stress13b/thm124.py` (the double sums of Theorem 124, ported
to flint in `ray01.py`), `stress15b/t121.py` (the three solutions, generalised in `sol.py`), `stress16a/t107.py` (lattice
values, copied to `lat.py`), `stress16a/ser.py` (exact series). Fixed inputs, no random numbers.

| script | what | time |
|---|---|---|
| `sol.py` | G^(k) = 𝒰_{μ_k} (and 𝒰_μ for any μ), truncations from \|Q\| and the range of z | — |
| `fsol.py` | F and G_k in python-flint (128 bits, radii dropped in long loops); checked against `sol.py` and `core14a` to 10⁻²⁹ | — |
| `t121s.py val / 1.7 / 1` | Theorem 121 on Γ(¼, ¼) at 30° (validation against round 15b), 1.7°, 1°, k = 1, 2, 3: quadrature with periodic piece patterns and G from one period (right ray) or by the equation (left ray); 𝒞_k by one circle per row | 10 s / 40 min / 60 min |
| `t120s.py` | Theorem 120 on Γ(¼, ¼) at 30°, 1.7°, 1° (two \|x\| each); control flipY | 20 min |
| `ray01.py` | the 0.1° control ray of round 13b (Theorem 124's G(±1), G′(±1)), \|t\| = 0.5, 0.3, 0.2; `check` reproduces round 13b on arctan ½ | 5 min |
| `c2.py` | (C₂) of v110: residues of G₂ against the formula; 𝒞₂ by the series against the circle residues, three x | 2 min |
| `p92.py` | Lemma P92 (iii), (iv), Lemma P93, (C₁), (C₃), (★) and its integral form | 3 min |
| `p3exact.py` | Lemmas P94, P95, P96, Observations M19, M21 as exact series to p³⁰⁰ | 30 s |
| `p3num.py` | v117 / Lemma P98 (i)–(iv) at four points, Lemma P100 (i), (ii), Observation M20 at new points | 3 min |
| `m22.py` | Observation M22 at four new cusps (measurement) | 5 min |

`run_all.sh` runs everything; `run_log.txt` is the concatenated output.
