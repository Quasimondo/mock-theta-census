# psi_star/v203

Script of `docs/addendum-v203.md` (the weights of v202: closed form, and the formal Bailey transform).

- `weights.py` — 8 checks, 22 seconds, sympy: Lemma P223 (closed form of ψ̃_r, r ≤ 12) and the binomial identity of its proof; Corollary 66; Lemma P224 (i), (ii) symbolically in x, q, u = qʲ, v = q^{j′} and written out for j, j′ ≤ 3; Corollary 65 (𝒯ψ_r = D_r, r ≤ 8); Observation M81 (κ ≤ 6, exact below Q⁶⁰).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 weights.py > run_log.txt`.

- `check_v203.py` (Claude Opus, 10 Dec 2026): independent check; output in `run_log_check_v203.txt`.
