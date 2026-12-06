# Mock theta search: addendum v130 (Theorem 69 (b) of v74 proved: the complete asymptotic series of W at the cusp R = −1; the Euler–Maclaurin expansion of the product with a remainder that is uniform on the real line)

Session of 4 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on an attempt by another model (Grok) at a proof of Theorem 69 (b) of `docs/addendum-v74.md`, which was labelled a derivation: the two estimates that a proof needs (the uniformity of the Euler–Maclaurin expansion and the remainders of the Laplace expansion) were named there as not written out. The attempt follows the outline of v74 and asserts both estimates as standard, the first only near the saddle point. That is not yet a proof, but the outline is right, and both estimates can be written out in a few lines. They are written here: the Euler–Maclaurin remainder is uniform on the whole real line (Lemma P106), and with f″ ≤ −1 the Laplace expansion with remainder is elementary. So Theorem 69 (b) is proved, given Theorem 68. Script and output are in `psi_star/v130/`.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v130/check_v129_130.py`, one script for v129 and v130, own code from the texts; nothing from `residues.py`, `expansion.py` or `psi_star/v30/fad.py`; six minutes). **Lemma P106**: the remainder r_N on −30 ≤ u ≤ 30 for N = 2, 4, 6 and ε = 0.2, 0.1, 0.05, with my own product and polylogarithms: the largest |r_N| are those of §3 to the digits printed and below the bound in every case; M₂ = 1, M₄ = 0.3849, M₆ = 0.5870 by quadrature. Step 2: f′(u₀) = 0, f(u₀) = −π²/15, −f″(u₀) = √5·ϕ, f″ ≤ −1 on a grid; ã₀ = ϕ·5^{−1/4}; the constant identity of Step 4. Step 3: ρ̂₀ by quadrature at ε = 0.04, 0.02, 0.01, 0.005, divided by the leading term, extrapolated: a₁ = −0.141996, a₂ = 0.07486 (§3: −0.1420, 0.0749). The proof (Euler–Maclaurin with the offset ½, the Laplace expansion with remainder via the smooth change of variables) was read; it is complete given Theorem 68.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given …**, **verified** (numerics), **classical**.

Notation of v74: ε > 0, P = e^{−ε}; ρ̂₀ = ∫_ℝ ρ_ε(s) ds with ρ_ε(s) = e^{−π²s²/ε+πs}/((1 + e^{2πs})·(−e^{2πs−ε}; e^{−2ε})∞); 𝒞(ε) = √2·(π/ε)^{1/2}·e^{π²/(12ε)−5ε/24}; f(u) = Li₂(−e^u) − u²/2, g(u) = e^{u/2}/(1 + e^u), σ(u) = e^u/(1 + e^u); ϕ = (√5 − 1)/2, u₀ = log ϕ, f(u₀) = −π²/15, A = −f″(u₀) = √5·ϕ; C₀ = √2ϕ/5^{1/4}; β_n = B_n(½)·2^{n−1}/n! with the Bernoulli polynomials B_n. The Corollary of Theorem 68: W(−e^{−ε}) = 𝒞(ε)·ρ̂₀·(1 + δ) + O(ε^{−1/2}e^{−19π²/(12ε)}), |δ| ≤ 2.1·e^{−π²/ε}, for 0 < ε ≤ 2.

---

## 0. Summary

1. **The product, uniformly (Lemma P106; proved; §1).** For all real u, all ε > 0 and every even N ≥ 2:

     log(−Pe^u; P²)∞ = −Li₂(−e^u)/(2ε) − Σ_{n even, 2≤n≤N} β_n·ε^{n−1}·Li_{2−n}(−e^u) + r_N(u, ε),   |r_N(u, ε)| ≤ ((2ε)^{N−1}/N!)·|B_N|·M_N,

   with M_N = ∫_ℝ |(d/dv)^N log(1 + e^v)| dv < ∞. The bound does not depend on u.
2. **Part (b) of Theorem 69 of v74 is proved (given Theorem 68 of v74; §2).** For every K ≥ 0, as ε → 0⁺:

     W(−e^{−ε}) = C₀·e^{π²/(20ε)}·(Σ_{k=0}^{K} b_kεᵏ + O(ε^{K+1})),

   where Σ b_kεᵏ = e^{−5ε/24}·(1 + Σ a_kεᵏ) and the a_k are the coefficients of the Laplace expansion described in v74, in ℚ(√5).
3. **About the attempt.** Its outline is that of v74 §2. It claims the Euler–Maclaurin remainder only on a compact neighbourhood of u₀, although the integral runs over ℝ; it shifts the contour to a path of steepest descent, which is not needed (the phase is real and concave on ℝ) and was not justified; it gives ρ̂₀ the exponent π²/(20ε), which belongs to 𝒞(ε)·ρ̂₀ (ρ̂₀ itself is of the size ε^{1/2}e^{−π²/(30ε)}); and both estimates are asserted, not derived. None of this changes the result.

---

## 1. The Euler–Maclaurin expansion of the product

**Lemma P106 (proved, given the Euler–Maclaurin formula, classical).** The statement of §0 item 1 holds.

*Proof.* Fix u and put F(t) = log(1 + e^{u−t}) for t ≥ 0. Then log(−Pe^u; P²)∞ = Σ_{k≥0} F((2k + 1)ε) = Σ_{k≥0} F((k + ½)h) with h = 2ε. The Euler–Maclaurin formula with the offset ½, for a smooth F on [0, ∞) whose derivatives are integrable and tend to 0:

  h·Σ_{k≥0} F((k + ½)h) = ∫₀^∞ F dt − Σ_{n=1}^{N} (B_n(½)/n!)·hⁿ·F^{(n−1)}(0) − (h^N/N!)·∫₀^∞ B̃_N(½ − t/h)·F^{(N)}(t) dt,

with B̃_N the periodic Bernoulli function (classical). Here B_n(½) = 0 for odd n; ∫₀^∞ F = −Li₂(−e^u); F^{(n−1)}(0) = (−1)^{n−1}·(d/du)^{n−1} log(1 + e^u) = (−1)ⁿ·Li_{2−n}(−e^u), because log(1 + e^u) = −Li₁(−e^u) and (d/du)Li_s(−e^u) = Li_{s−1}(−e^u). Dividing by h = 2ε gives the expansion, with r_N = −((2ε)^{N−1}/N!)·∫₀^∞ B̃_N(½ − t/h)·F^{(N)}(t) dt. For even N, |B̃_N| ≤ |B_N|, and ∫₀^∞ |F^{(N)}(t)| dt = ∫_{−∞}^{u} |(d/dv)^N log(1 + e^v)| dv ≤ M_N. For N ≥ 2, (d/dv)^N log(1 + e^v) is σ(1 − σ) times a polynomial in σ, and σ(1 − σ) = 1/(4cosh²(v/2)) is integrable; so M_N < ∞. ∎

*Remarks.*

1. M₂ = 1, M₄ = 0.3849, M₆ = 0.5870. The actual remainders are much smaller than the bound (§3), because the bound ignores the oscillation of B̃_N; with N + 2 in place of N the remainder is seen to be O(ε^{N+1}).
2. For n ≥ 2, Li_{2−n}(−e^u) is a polynomial in σ(u) without constant term: Li₀(−e^u) = −σ, and σ′ = σ − σ². So these functions and all their derivatives are bounded on ℝ.
3. Lemma P42 of v74 is the case N = 2 in a sharper form (with the sign of the remainder).

---

## 2. Theorem 69 (b)

*The statement (part (b) of Theorem 69 of v74; proved, given Theorem 68 of v74).* As in §0 item 2.

*Proof.* Fix K ≥ 0 and take N = K + 2 or K + 3, whichever is even. All O-terms below are uniform in u ∈ ℝ.

*Step 1: the integrand.* With u = 2πs, as in v74: ρ̂₀ = (1/2π)·∫_ℝ e^{−u²/(4ε)}·g(u)/(−Pe^u; P²)∞ du. By Lemma P106,

  ρ̂₀ = (1/2π)·∫_ℝ e^{f(u)/(2ε)}·g(u)·E(u, ε)·e^{−r_N(u,ε)} du,   E(u, ε) = exp(Σ_{n even, 2≤n≤N} β_nε^{n−1}Li_{2−n}(−e^u)),

and e^{−r_N} = 1 + O(ε^{K+1}). By Remark 2 of §1 the exponent of E is ε times a polynomial in ε and σ(u), so E(u, ε) = Σ_{m=0}^{K} εᵐE_m(u) + O(ε^{K+1}), where each E_m is a polynomial in σ(u), E₀ = 1. Hence, with G_m = g·E_m and I[G] = ∫_ℝ e^{f/(2ε)}G du:

  2π·ρ̂₀ = Σ_{m=0}^{K} εᵐ·I[G_m] + O(ε^{K+1})·I[g].

The G_m are smooth and bounded on ℝ (g ≤ ½).

*Step 2: the Laplace expansion with remainder.* Let G be smooth and bounded on ℝ. Claim: for every J ≥ 0,

  I[G] = e^{f(u₀)/(2ε)}·(4πε)^{1/2}·(Σ_{j=0}^{J} H^{(2j)}(0)·εʲ/j! + O(ε^{J+1})),

where H is defined below. Since f″ = −1 − σ ≤ −1 and f′(u₀) = 0: f(u) ≤ f(u₀) − (u − u₀)²/2 for all u. So the part of I[G] over |u − u₀| ≥ 1 is at most sup|G|·e^{f(u₀)/(2ε)}·2∫₁^∞ e^{−t²/(4ε)} dt = O(e^{f(u₀)/(2ε)}·e^{−1/(4ε)}). On [u₀ − 1, u₀ + 1] write f(u₀) − f(u) = (u − u₀)²·h(u) with h(u) = ∫₀¹ (1 − τ)·(−f″)(u₀ + τ(u − u₀)) dτ, smooth and ≥ ½, and v = (u − u₀)·(2h(u))^{1/2}. Then v²/2 = f(u₀) − f(u), v is smooth, and v·v′ = −f′(u) shows v′ > 0 for u ≠ u₀, while v′(u₀) = A^{1/2} > 0. So u ↦ v is a smooth diffeomorphism of [u₀ − 1, u₀ + 1] onto an interval [−v₋, v₊] with v_± ≥ 1 (because v² ≥ (u − u₀)²), and

  ∫_{u₀−1}^{u₀+1} e^{f/(2ε)}G du = e^{f(u₀)/(2ε)}·∫_{−v₋}^{v₊} e^{−v²/(4ε)}·H(v) dv,   H(v) = G(u(v))·u′(v).

H is smooth on a compact interval, so H(v) = Σ_{i=0}^{2J+1} H^{(i)}(0)vⁱ/i! + O(v^{2J+2}). The integral of e^{−v²/(4ε)}vⁱ over [−v₋, v₊] differs from that over ℝ by O(e^{−1/(4ε)}); over ℝ it is 0 for odd i and (4πε)^{1/2}·(2ε)ʲ·(2j − 1)!! for i = 2j, and (2ε)ʲ(2j − 1)!!/(2j)! = εʲ/j!. The remainder contributes O(ε^{J+3/2}). This proves the claim.

*Step 3: putting it together.* By Step 2 with J = K − m for G_m, and with J = 0 for g in the last term of Step 1:

  2π·ρ̂₀ = e^{f(u₀)/(2ε)}·(4πε)^{1/2}·(Σ_{k=0}^{K} ã_kεᵏ + O(ε^{K+1})),

with numbers ã_k that do not depend on K (an asymptotic expansion is unique), ã₀ = H(0) for G = g, that is g(u₀)·A^{−1/2} = ϕ^{3/2}/(√5ϕ)^{1/2} = ϕ·5^{−1/4}. So ρ̂₀ = (ε/π)^{1/2}·5^{−1/4}·ϕ·e^{−π²/(30ε)}·(1 + Σ_{k=1}^{K} a_kεᵏ + O(ε^{K+1})) with a_k = ã_k/ã₀. These are the coefficients of the formal Laplace expansion at u₀ of the integral in Theorem 69 (b): the formal expansion is obtained by the same substitution and the same expansion of E, and the terms with n > K + 2 in its exponent do not enter the coefficients up to εᴷ. By v74 §2 they lie in ℚ(√5).

*Step 4: W.* By the Corollary of Theorem 68, W(−e^{−ε}) = 𝒞(ε)·ρ̂₀·(1 + δ) + O(ε^{−1/2}e^{−19π²/(12ε)}), and 𝒞(ε)·(ε/π)^{1/2}·5^{−1/4}·ϕ·e^{−π²/(30ε)} = C₀·e^{π²/(20ε)}·e^{−5ε/24}. The factor 1 + δ and the additive term change the bracket by amounts that are exponentially small in 1/ε. Multiplying 1 + Σ a_kεᵏ + O(ε^{K+1}) by the Taylor polynomial of e^{−5ε/24} gives Σ_{k≤K} b_kεᵏ + O(ε^{K+1}). ∎

*Remarks.*

1. **What is proved and what is not.** The expansion is proved as an asymptotic expansion: for each K there are a constant and an ε_K such that the error after K terms is at most the constant times ε^{K+1} for ε ≤ ε_K. The constants are not made explicit. The observation of v74 that the error is smaller than the next term and has its sign (the series envelops) is not proved; nor is the growth b_k ≈ C·Γ(k + ½)(−30/(11π²))ᵏ.
2. **No contour is moved.** The integral is over ℝ, the phase is real and strictly concave, and u₀ is real.

---

## 3. Numerics

`psi_star/v130/expansion.py` (mpmath, 30 digits; log `run_log.txt`, half a minute):

| part | statement | result |
|---|---|---|
| 1 | Lemma P106 on −30 ≤ u ≤ 30 (step ½), N = 2, 4, 6, ε = 0.2, 0.1, 0.05: the largest \|r_N\| against the bound | N = 2: 7.4·10⁻⁶, 9.2·10⁻⁷, 1.2·10⁻⁷ (bound 0.033, 0.017, 0.0083); N = 4: 4.1·10⁻⁸, 1.3·10⁻⁹, 4.0·10⁻¹¹ (3.4·10⁻⁵, 4.3·10⁻⁶, 5.3·10⁻⁷); N = 6: 5.4·10⁻¹⁰, 4.1·10⁻¹², 3.2·10⁻¹⁴ (2.0·10⁻⁷, 6.2·10⁻⁹, 1.9·10⁻¹⁰) |
| 2 | ρ̂₀ by quadrature over (ε/π)^{1/2}5^{−1/4}ϕe^{−π²/(30ε)}, minus the partial sum S_K of 1 + a₁ε + a₂ε² + a₃ε³, divided by ε^{K+1}, at ε = 0.2, 0.1, 0.05, 0.025 | K = 0: −0.1289, −0.1350, −0.1384, −0.1402 (a₁ = −0.1420); K = 1: 0.0656, 0.0698, 0.0722, 0.0735 (a₂ = 0.0749); K = 2: −0.0463, −0.0503, −0.0526, −0.0539 (a₃ = −0.0552); K = 3: 0.0447, 0.0495, 0.0524, 0.0540 (bounded) |
| 3 | f(u) ≤ f(u₀) − (u − u₀)²/2 on −30 ≤ u ≤ 30; f(u₀) = −π²/15 | holds; 10⁻³⁰ |

The comparison of W itself with the partial sums of Σ b_kεᵏ, to 4·10⁻²⁸ with 40 terms at ε = 0.05, is in v74 §3 line d.

---

## 4. Open

1. Explicit constants in the remainders, and a proof that the series envelops (Remark 1 of §2).
2. Unchanged from v74: the Stokes data of the series b_k; the statement on 𝔱 on the same radius (§0 item 5 there, a derivation).

---

## 5. Scripts

`psi_star/v130/expansion.py`, log `run_log.txt`.
