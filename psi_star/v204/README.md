# psi_star/v204

Script of `docs/addendum-v204.md` (the cone sums of the second family are the two halves of the Maass forms of Bringmann, Lovejoy and Rolen for F₂, F₄).

- `maass2.py` — 13 checks, a few seconds, numpy and scipy: (A) 2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)} and F₄(k, ℓ; q) = −𝒩⁺_{(0,β)} as exact power series, k ≤ 3, all ℓ; (B) the weights and phases of Lemma P225 (i) from the quoted definition, k ≤ 4; (C) Observation M82: Φ_{a,b}(−1/τ) against Zwegers' formula (S) with Φ on the right, for the first family (k = 1, 2, a test of the program) and for every component of the second family (k = 1, 2, 3); (D) k = 1: u_{(2,1)}(−1/(32τ)) is the complex conjugate of u_{(2,1)}(τ).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 maass2.py > run_log.txt`.

- `check_v204.py` (Claude Opus, 10 Dec 2026): independent check; output in `run_log_check_v204.txt`.
