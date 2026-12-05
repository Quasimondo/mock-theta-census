# psi_star/v128

Script of `docs/addendum-v128.md` (closed forms for the Laurent polynomials φ_α, ψ_m of Theorem 113; Lemma P104).

- `closed_forms.py` — sympy, exact Laurent polynomials in q and x. 1. The images under 𝒯₁, 𝒯₂ as polynomials in y = x + 1/x and z = 1/x + qx (the note by another model). 2. The closed forms satisfy the defining equations (j ≤ 14, m ≤ 15). 3. φ, ψ from the linear system of the definition, as in v105 and without the note, against the closed forms. 4. The recurrences and the divided differences of the note against the q-binomial coefficients. 5. The identity of Gaussian binomial coefficients behind the proof. 6. The first cases as printed in the consolidated document.
- `run_log.txt` — complete output (about seven minutes).

Run from inside this folder.
- `check_v128.py` — independent check by the second model (Claude Opus), own code: Lemma P104 symbolically, j ≤ 7, m ≤ 8 (8 seconds); `run_log_check.txt`.
