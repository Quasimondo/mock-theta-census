# Stress test, round 13b (brief `docs/psi-star-stress-test-brief-v13b.md`)

Own code only; nothing from `psi_star/v109`–`v127` (check scripts and the certificate of v122 included). Requirements: Python 3,
mpmath, python-flint (arb/acb). No random sampling.

| script | what |
|---|---|
| `thm124.py` | Theorem 124: G(±1), G′(±1) on arg x = arctan ½ against 𝔄_± exp(−iCl₂/t), \|t\| = 0.5 … 0.03, two precisions; control with the other sign; `thm124.py ctl`: the ray 0.1° (did not finish) |
| `cert103.py a` | my own certificate of Lemma P103 (I), (I′) in ball arithmetic (centred form with derivative balls, adaptive bisection) |
| `cert103.py b` | the constants of Theorem 124, Lemmas P101–P103, Corollary 14, as balls (table: `constants.md`) |
| `cert103.py c` | the closed forms of g₁, g₂ against quadrature |
| `radius.py` | Lemma P102 (iii): the growth of G, G′ on the radius |
| `p2small.py` | Lemma P90 (ii) as corrected (grid), Lemma Φ (i) with the half residue |
| `run_all.sh` | runs everything into `logs/` and writes `run_log.txt` |
