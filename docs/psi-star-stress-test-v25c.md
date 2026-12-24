# Stress test, round 25c: g₃ at roots of unity, the q-Padé approximants and the irrationality exponents (v238–v240, v242, v243)

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–25b. Brief: `docs/psi-star-stress-test-brief-v25c.md`. Scripts: `psi_star/stress25c/` (README there). Output: `psi_star/stress25c/run_log.txt`. Branch: `stress-test-v25c`.

**Own code.** Nothing from `psi_star/v238` … `v243` was imported, copied or opened. That includes the check scripts. No papers were read; no literature request was needed for what was tested.

**Tools.** python-flint (fmpz_poly, nmod_poly), mpmath, numpy.

## Summary

- **Nothing is violated.** All of Priority 1 was done, apart from v243 Theorem 262 (χ, ρ over ℤ[ω₃]) and the Eisenstein mechanism of Lemma P328 (c).
- **The Padé identities.** Lemma P320 (b) and Lemma P323 (a) hold exactly, coefficient by coefficient up to z^{2M+4}, at three random rational points (a, Q) resp. (u₀, Q) for every M ≤ 20. That includes the vanishing for M < m ≤ 2M and the closed form of r_m^full for m > 2M.
- **The cyclotomic content, M ≤ 60.** For each of the 14 constructions behind Theorems 252–257 and 261 (e), the claimed divisor g_M divides both A_M and B_M, and deg A_M, deg B_M ≤ D (which is what makes q_M, p_M integers), for every M ≤ 60. The constructions are: σ*, Euler's product, W₂ and L in three versions each, the six third-order values and Ψ₃.
- **Is g_M all of the common content?** I computed the valuations of every Φ_d, d ≤ 4M + 4, and the gcd of A/g, B/g modulo a prime.
  - *Yes* for σ*, Euler, ψ, φ, ν and Ψ₃ at M = 10, …, 60. The gcd modulo p has degree ≤ 1 (degree 1 for ψ(±1/b) at M = 60).
  - *No* for W₂ and L with the divisor of v239: an extra cyclotomic content of degree 388 (W₂) and 348 (L) at M = 60, about 0.1 M², mostly Φ_{2r} with r odd (W₂) and Φ_{4e} (L).
  - The sharpened window of v240 (Lemma P324) removes almost all of it: what remains is degree 71 (W₂: Φ₂, Φ₂₂, Φ₁₂₂, …) and 2 (L: Φ₄) at M = 60, at both k = M and k = ⌊κ*M⌋.
  - So for L the proved divisor is essentially sharp. For W₂ a residue of size O(M) remains, about 0.02 M² at M = 60 and falling relative to M². It does not change the limit constant.
- **The linear forms.** At b = 2, 3, 5, 7 and M = 4, 8, …, 24, I computed L_M = q_M·ξ − p_M directly, with ξ to (D + E)·log₁₀b + 60 digits.
  - L_M ≠ 0 in all 336 cases.
  - |L_M|·b^{E−D}·g_M(b) and |q_M|·g_M(b)/b^D are **constant in M** to 3–4 digits in every case: for example 0.9336 and 0.4194 for ψ(1/2); 1.122 and 0.857 for W₂(1/7) at κ*. This is the Θ(b^{D−E}/g) and O(1) of the proofs, at finite M; the O(M) allowed for |B| is not even used.
- **The exponents.** The finite-M values 1 + α_M/β_M at M = 24 lie below the claimed bounds and rise towards them:
  - σ*: 2.803–2.808 (claimed 2.842);
  - Euler: 2.230–2.233 (2.283);
  - W₂, L: 6.56–6.64 with the window of v239 (claimed 7.275); 5.91–6.10 with that of v240 at k = M (6.559); 5.94–6.11 at κ* (6.504);
  - ψ, φ, ν: 2.90–2.99 (3);
  - Ψ₃: 2.319 (7/3).

  deg g_M/M² at M = 60 is 0.624, 0.771, 0.850, 0.938, 0.911, 0.336, 0.344 and 1.000 against the limits 0.607, 0.745, 0.825, 0.915, 0.891, 1/3, 1/3 and 1. The approach is O(log M/M) from above, as in (3.3) of v239.
- **The constants, recomputed.** α, β and 1 + α/β from D, E and C agree with all printed bounds to 10 digits. Theorem 261 (e): minimising μ(κ) on a grid of 2·10⁵ points of [½, 1] gives 6.5037980901 at κ = 0.934783, the closed forms to 10⁻¹⁰.
- **g₃.**
  - *Theorem 250* holds modulo primes p ≡ 1 mod 3m for every m ≤ 24: all primitive roots, 12 random x, 4320 evaluations, G = F_tail = F_fwd = F_Sch every time. So do (1 + x^m) | N_m and G(x) + G(ωx) + G(ω²x) = 0.
  - *Corollary 102:* (3.1) holds (960 cases), (3.2) at every x with x^{3k} = 1 for k ≤ 8 (1584 cases), and (3.3) for m ≤ 24 (5830 cases). **The printed form of Conjecture 2.8** (q in place of q^j) fails at every point for every k = 2, …, 8 and holds for k = 1, as the erratum says.
- **Radial limits of g₃** (six families (a, b, A, B), all cusps h/k with k ≤ 12; for ‖α‖ < 1/6 only k ≤ 6, because |M| is up to 10²⁵ there and 60-digit arithmetic is needed; Richardson by a cubic in t):
  - ‖α‖ > 1/6, 171 cusps: the limit equals G_{k′}(X₀; Q₀) to 10⁻³, except near the boundary.
  - ‖α‖ < 1/6 (Theorem 251, minus M^ε), 25 cusps: also to 10⁻³, except near the boundary.
  - **The boundary case ‖α‖ = 1/6 of v242 Theorem 260** (minus ½M^ε, limit [u⁰](e^{3(½−A/B)u}G(X₀e^u))), 21 cusps: to 4·10⁻⁸.
  - The exceptions are the twelve cusps of the family (2, 5, 1, 3) with ‖α‖ = 0.2 or 0.133, close to 1/6. There the raw errors at the smallest t are 0.13–0.57 and the extrapolated ones 0.004–0.055, still falling: the convergence rate degenerates as ‖α‖ → 1/6. I take these as pre-asymptotic, not as failures.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v239 Lemma P320 (b), v240 Lemma P323 (a) | exact at random rational points, M ≤ 20 | **holds** |
| 2 | v239 Lemma P321 (a), P322 (b); v240 P323 (b2), P324 | g_M ∣ A_M, B_M, M ≤ 60, 14 constructions | **holds** |
| 3 | degree bounds (3.1), P322 (a), P323 (b1), v243 (e) | deg A, B ≤ D, M ≤ 60 | **holds** |
| 4 | true common content | valuations, gcd mod p | g_M is everything except for W₂, L (extra about 0.1 M² with v239's window, O(M) with v240's) |
| 5 | Theorems 252, 253 (σ*, Euler) | normalised \|L_M\|, \|q_M\|; μ_M | **holds** (μ_24 = 2.80–2.81 and 2.23, below 2.842 and 2.283) |
| 6 | Theorems 254, 257, 261 (e) (W₂, L) | same, k = M and k = ⌊κ*M⌋ | **holds** |
| 7 | Theorem 255 (six values), 256 (Ψ₃) | same | **holds** |
| 8 | Theorem 261 (e) constants | κ*, 6.503798… by minimisation | **holds** |
| 9 | v238 Theorem 250 | mod p, m ≤ 24 | **holds** |
| 10 | v238 Corollary 102 and the erratum | mod p | **holds**; the misprint fails for k ≥ 2 |
| 11 | v238 Theorem 251, Corollary 103 | radial limits, 196 cusps | **holds** (slow convergence near ‖α‖ = 1/6) |
| 12 | v242 Theorem 260 (boundary) | 21 cusps | **holds** (4·10⁻⁸) |
| 13 | v243 Theorem 262, Lemma P328 (c) | — | **could not test** |

## Details

**Constructions** (`pade.py`).
- A_{M,k} = W_k·P_M(z_k) − Q_M(z_k)·U_k and B_{M,k} = Q_M(z_k)·V_k. These are built from e_j, p_m and the recursions for W, U, V exactly as printed, in ℤ[q].
- The divisors are as stated:
  - Theorem 252: odd d, N_d = min(⌊(M+1)/d⌋ + ⌊M/d⌋, ⌊k/d + ½⌋), k = ⌊3M/2⌋;
  - Theorem 253: all d, ⌊k/d⌋;
  - Theorem 254: g⁽⁰⁾ with n₀ = max(⌊M/p⌋, ⌊2M/p⌋ − 2), times g⁽¹⁾;
  - Theorem 257: n₀ = max(⌊M/p⌋, ⌊2M/p⌋ − 1);
  - Theorem 261 (e): the same window with g⁽¹⁾ at k = ⌊κ*M⌋, and D = 4M² + 2k² + 2(s−1)M + (4−s)k + (s−3), E = 2M² + 4Mk + 4M + sk + 1;
  - Theorem 255: the three z₀-classes;
  - Theorem 256: odd d, ⌊M/d + ½⌋.
- q_M and p_M are b^D·B(1/b)/g_M(b) and b^D·A(1/b)/g_M(b), computed exactly as integers. The division is exact in every case, which is checked.

**Common content.** The valuation of each Φ_d (d ≤ 4M + 4) in A/g and B/g is found by repeated division. The rest is the gcd modulo 2³¹ − 1 after removing those factors. Extra content at M = 60:
- W₂ with v239's window: 388;
- L with v239's window: 348;
- W₂ with v240's window: 71, at k = M and at κ*;
- L with v240's window: 2.
- All others: 0.

**Linear forms.** ξ is the defining series (G_a(1/b; 1/b^δ) or H_{u₀}(z₀; 1/b²)), summed to the needed precision.
- The finite-M exponents α_M = log_b|q_M|/M² and β_M = −log_b|L_M|/M² converge slowly, as O(log M/M).
- The normalised sizes in the Summary are the finite-M form of the claims, and they do not drift at all.

**g₃.**
- *Theorem 250* is checked in F_p, where p ≡ 1 mod 3m contains the m-th and third roots of unity. Each of the four functions is evaluated from its definition.
- *Radial limits:* g₃ is summed in log space with numpy complex128 (or mpmath at 60 digits where |M| is large), and M^ε from its theta products. t = T/(k′²B), with T = 0.04, 0.02, 0.01, 0.005 (resp. 0.06 … 0.03 for ‖α‖ < 1/6).
- *The prediction:* G_{k′}(X₀; Q₀), or F_Sch where 1 + X₀^{3k′} = 0. **At those points G is a removable 0/0.** My first run evaluated G there and got a spurious mismatch of size 1–35 for the family (1, 2, 1, 2) (α = ½).
- In the boundary case, [u⁰] is the mean over a circle of radius 0.01 in u.

## Readings

- **Lemma P321 (c)**, the irrationality criterion, read line by line.
  - It is the standard lemma, correctly stated: q_M, p_M integers, L_M ≠ 0 for large M, a_M → ∞ with a_M/a_{M−1} → 1, upper bound α for log|q_M|/a_M, limit β for −log|L_M|/a_M.
  - Both cases of the proof (qp_M − pq_M ≠ 0 or = 0) and the choice of the smallest M with q|L_M| < ½ are right, and give 1 + α/β.
- **Lemma P321 (b):** Φ_d(b) = b^{φ(d)}·Π_{m|d}(1 − b^{−m})^{μ(d/m)}, and the bound by C_b is right.
- **Theorems 252 and 253, the step from Padé to the exponent.**
  - The reversal q^D·B(1/q) is divisible by g(q), because the cyclotomic factors are palindromic up to sign. Then g_M(b) divides b^D·B(1/b) (checked as exact division).
  - |q_M| ≤ O_b(M)·b^D/g_M(b) and |L_M| = Θ_b(b^{D−E}/g_M(b)) (checked: both normalised quantities are constant).
  - deg g_M via (3.3) (checked: the ratio tends to C).
  - So α = D/M² − C and β = (E − D)/M² + C.
- **Theorems 254–257 and 261 (e)** have the same structure. The lemmas they lean on (P322–P324) were tested rather than read line by line. I read only the step from the Padé data to the exponent, the same as above.

## Not tested

- **v243 Theorem 262 and Lemma P328 (c)** (χ, ρ over ℤ[ω₃], f, ω; the Eisenstein resonance).
- **Negative base b ≤ −2** (Theorem 261 (f)).
- The certificates of Theorem 261 (a), (b), (d) (κ-optimality for σ*, Euler, H). Only (e) was recomputed.
- **The g₃ radial limits at cusps with ‖α‖ < 1/6 and 7 ≤ k ≤ 12.** They need 60-digit theta products; not run.
- A line-by-line reading of Lemmas P322–P324.
