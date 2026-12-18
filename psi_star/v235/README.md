# psi_star/v235

Script for `docs/addendum-v235.md`: mod-4 congruences for Ramanujan's fifth-order mock theta functions ψ₀, ψ₁, f₀, f₁, their link to Hurwitz class numbers H(60n − 1), H(60n + 11) and the Bringmann–Lovejoy–Rolen k = 1 Maass forms F₃(1, 1; q), F₁(1, 1; q), and the complete mod-4 classification of all even coefficients (Lemmas P311–P313, Observation M98, Theorem 246, Corollary 100).

    python mod4_hurwitz.py | tee run_log.txt    # 6 checks; ~7 seconds; sympy

- Check 1: exact identities f₀(2m + 1) = ψ₀(2m + 1) and f₁(2m) = ψ₁(2m) for n < 1000.
- Check 2 (Lemma P311 (a)): modular-half mod-4 theta-product identities for ψ₀(2m + 1) and ψ₁(2m) (m < 500).
- Check 3 (Lemma P311 (b)): exact 5a² − 6b² Hecke–Rogers identities for θ₄(0, q)(F₀(q) − 1) and θ₄(0, q)F₁(q) (m < 500).
- Check 4 (Lemma P312): residue-class sign rule mod 30; exact ℤ[[q]] identities −F₃(1, 1; q) = Σ(A₀ − B₀)qⁿ and F₁(1, 1; q) = Σ(A₁ − B₁)qⁿ, and R(D) = ½Σ_{d|D}(15/d) (n < 2000).
- Check 5 (Observation M98): master mod-4 congruences (M0)–(M1) for all n < 10 000 (19 999 values, D < 600 000).
- Check 6 (Theorem 246, Corollary 100): complete mod-4 classification of all even coefficients and all four congruence families across all 16 coprime residue classes mod 60 for all n ≤ 30 000 (60 001 values).
- `check_v235.py` with `hurwitz_forms.c` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v235.txt`.
