# Mock theta search: addendum v140 (k = 4: the formula for the terms T_ℓ[s, κ], part (a) of Observation M27, proved; with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). Who did what: the proof below is ChatGPT's (the change of variables and the exponent identity; in v136 the formula was its derivation, verified numerically). From this side: the check of the exponent identity by hand, line by line (§2 writes the expansion out), and the script.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v140/check_v137_140.py`, one script for v137 to v140, own code from the texts, v101 §1 and v136; nothing from the scripts of v137–v140 or of ChatGPT; exact, Laurent polynomials in Q; one second). **Theorem 135** against the rule itself: (Q)_κ(Q)_s·T_ℓ[s, κ], collected from the tuples of v101 with j = s and c − j = κ, equals (−1)ˢQ^F·P^{(ℓ)}_{M,κ} with F and P^{(ℓ)} as printed, for ℓ = 1, …, 4, s ≤ 10, κ ≤ 12 (572 cases, 283 of them nonzero; zero exactly when s + κ − χ is odd or negative; with n₁ added to e₀ it fails). The proof (a change of variables) was read.

Labels: **proved** (a complete argument is written here), **verified** (exact, by the script).

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v136: for k = 4 and 1 ≤ ℓ ≤ 4, χ_i = [ℓ > i], χ = χ₁ + χ₂ + χ₃; the rule R_{4,ℓ} is the sum over 0 ≤ n₁ ≤ n₂ ≤ m and 0 ≤ j ≤ c of

    Q^{e₀}·[n₂−n₁+c₁; c₁]·[m−n₂+c₂; c₂]/(Q)_c · (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c},

c₁ = 2n₁ + χ₁, c₂ = 2(n₁+n₂) + χ₁ + χ₂, c = 2(n₁+n₂+m) + χ, e₀ = −Σ(n_i² + n_i) − (n₂−n₁)c₁ − (m−n₂)c₂ + mc (n₃ = m); T_ℓ[s, κ] is the sum of all terms with j = s and c − j = κ. F, H and P^{(ℓ)}_{M,κ} as in Observation M27 (a).

---

## 0. Summary

1. **Theorem 135 (proved; §1, §2).** T_ℓ[s, κ] = (−1)ˢ·Q^{F}·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s) with M = (s + κ − χ)/2, for all ℓ, s, κ; it is zero unless s ≡ κ + χ (mod 2) and M ≥ 0. This is part (a) of Observation M27. The proof is a change of variables and one identity between exponents; no summation is used.
2. **What it settles.** Corollaries 15, 16, 17 (v137 to v139) were proved given this formula. So parts (a), (b), (c) of Observation M27 are proved: for k = 4 the terms of the rule, for all four ℓ and all s, are combinations with coefficients free of κ of the four weights w, w′ (even κ) and v, v′ (odd κ).
3. **What is not settled here.** Part (d) of M27, the passage from the terms to R_{4,ℓ}: done in v141 (Theorem 136). The coefficient series are identified there (Observation M28); the proof is in v142. The statement is about the rule as defined in v101; how the rule represents F₁(4, ℓ) is the subject of v101 and is not touched here.

---

## 1. The statement

**Theorem 135 (proved; the proof is by another model).** Let k = 4, 1 ≤ ℓ ≤ 4, s, κ ≥ 0. If s + κ − χ is odd or negative, T_ℓ[s, κ] = 0. Otherwise, with M = (s + κ − χ)/2,

    T_ℓ[s, κ] = (−1)ˢ·Q^{F}·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s),

    F = M² + M(χ₁ + χ₂ + 2χ₃ − κ) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ − κχ + κ(κ−1)/2,
    P^{(ℓ)}_{M,κ} = Σ_{0≤n₁≤n₂, n₁+2n₂≤M} Q^{H}·[n₁+n₂+χ₁; n₂−n₁]·[M+n₁+χ₁+χ₂; M−n₁−2n₂],
    H = 2n₁² + 2n₁n₂ + 2n₂² + (2χ₁ + χ₂ − κ)n₁ + (χ₁ + 2χ₂ − κ)n₂.

## 2. Proof

**The terms.** j = s and c − j = κ give c = s + κ, so 2(n₁ + n₂ + m) = s + κ − χ: there are no terms unless this is even and non-negative, and then n₁ + n₂ + m = M. Eliminate m = M − n₁ − n₂; the condition n₂ ≤ m becomes n₁ + 2n₂ ≤ M, so the terms are indexed by 0 ≤ n₁ ≤ n₂ with n₁ + 2n₂ ≤ M. The condition j ≤ c is κ ≥ 0.

**The binomials.** By the symmetry [n; k] = [n; n−k]: [n₂−n₁+c₁; c₁] = [n₁+n₂+χ₁; n₂−n₁], and m − n₂ + c₂ = M + n₁ + χ₁ + χ₂ with m − n₂ = M − n₁ − 2n₂, so [m−n₂+c₂; c₂] = [M+n₁+χ₁+χ₂; M−n₁−2n₂]. Further [c; s]/(Q)_c = 1/((Q)_s(Q)_κ), the sign is (−1)ˢ, and u_{j−c} = u_{−κ}.

**The exponent.** It is e₀ + s(s−1)/2 + (1−m)s, and the claim is

    e₀ + s(s−1)/2 + (1 − m)s = F + H + ½·Σ_r χ_r(χ_r − 1)   (m = M − n₁ − n₂, s = 2M + χ − κ),

an identity of polynomials in n₁, n₂, M, κ, χ₁, χ₂, χ₃; the last sum vanishes for χ_r ∈ {0, 1}. Write a = n₁, b = n₂.

- −(b − a)c₁ − (m − b)c₂ = 2a² + 2b² + χ₁a + χ₂b − 2m(a + b) − m(χ₁ + χ₂) (the terms ∓2ab and ∓χ₁b cancel). With −Σ(n_i² + n_i) and mc = m(2M + χ), and 2M − 2(a + b) = 2m: e₀ = a² + b² − a − b + χ₁a + χ₂b + m² + m(χ₃ − 1).
- Add s(s−1)/2 + (1 − m)s: the exponent is a² + b² − a − b + χ₁a + χ₂b + m² − m(1 − χ₃ + s) + s(s+1)/2.
- Insert m = M − a − b: the quadratic part in a, b is 2a² + 2ab + 2b²; the coefficient of a is χ₁ − χ₃ − 2M + s = 2χ₁ + χ₂ − κ, that of b is χ₂ − χ₃ − 2M + s = χ₁ + 2χ₂ − κ. This is H.
- What remains is M² − M(1 − χ₃ + s) + s(s+1)/2. With s = 2M + t, t = χ − κ: it is M² + M(χ₃ + χ − κ) + (t² + t)/2, and (t² + t)/2 = (χ² + χ)/2 − κχ + κ(κ−1)/2. Since χ² = Σχ_r² + 2(χ₁χ₂ + χ₁χ₃ + χ₂χ₃), (χ² + χ)/2 = χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ + ½Σχ_r(χ_r − 1). This is F plus the last sum. ∎

## 3. Numerics

`psi_star/v140/terms.py`. 1. The exponent identity as an identity of polynomials in seven variables (sympy): the difference expands to 0. 2. The terms of the rule summed directly against Q^{F}·P^{(ℓ)}_{M,κ}, as Laurent polynomials in Q (the common factor (−1)ˢ/((Q)_κ(Q)_s) removed), for ℓ = 1, …, 4 and s, κ ≤ 12; and the vanishing for the wrong parity. All pass. v136 had verified the formula at Q = 1/7 for s ≤ 8, κ ≤ 12, and the second instance at three further values of Q for s ≤ 12, κ ≤ 16.

## 4. Open

1. Part (d) of Observation M27: done in v141 (Theorem 136). The four coefficient series for each ℓ: identified in v141 (Observation M28: characters of M(5,9), determinant Q⁻¹) and proved in v142 (Theorems 138, 139).
2. F₃(4, ℓ) and the middle components; k = 5 (the same change of variables should give the terms; the rank statement is not known there).

## Scripts

`psi_star/v140/terms.py` (the two groups of §3), `run_log.txt`, `README.md`.
