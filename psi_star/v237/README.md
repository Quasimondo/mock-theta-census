# psi_star/v237

Script for `docs/addendum-v237.md`: radial growth of the fixed-z function F(ζ; ζe^{−t}) at 5 | m, h ≡ ±1 (mod 5) (answering v234 §6 item 3; Lemma P316, Theorem 249, Observation M99).

    python fixed_z_growth.py | tee run_log.txt    # 5 checks; ~7 seconds; mpmath, sympy

- Check 1 (Lemma P316 (a)–(c)): exact identities S_{m−1}(ζ⁻¹; ζ) = ζ√5, x·S_m′(ζ⁻¹; ζ) + m/√5 = S_{m−1}′(1; ζ) = (1/φ)Σ(−1)ʲζ^{−j(j+1)/2}S_jS_{j+1}, Ã(h/m; ζ) = y·conj A(h/m; 1), z·dA/dz at z = ζ, and the simplified modulus formula (π/(5m))^{1/2}φ^{1/m}|S_{m−1}′(1; ζ)| across all 28 fractions with odd 5 | m ≤ 35, h ≡ ±1 (mod 5).
- Check 2 (Lemma P316 (d)): exact value S₄′(1; ζ) = ζ⁻¹ − 1 at m = 5.
- Check 3 (Theorem 249): exact complex asymptotic of F(ζ; ζe^{−t}) at 6 cusps (1/5, 4/5, 1/15, 4/15, 1/25, 6/25) and m²t = 0.016, 0.008.
- Check 4 (Observation M99 (a)): S_{m−1}′(1; ζ) ≠ 0 across all 136 fractions with odd 5 | m ≤ 85, h ≡ ±1 (mod 5), and exact 𝔭₅-adic valuations in 𝔽₅[z]/(Φ_m(z)) for m = 5, 15, 25, 35, 45, 55, 75.
- Check 5 (Observation M99 (b)): mirror moving-z perturbation F(e^{−t}; ζe^{−t}) at 5 | m, h ≡ ±2 (mod 5) (h/m = 2/5, 2/15, 7/15).
- `check_v237.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v237.txt`.
