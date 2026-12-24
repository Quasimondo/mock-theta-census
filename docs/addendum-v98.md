# Mock theta search: addendum v98 (the two halves of the Maass forms of the member y = q agree to all orders at every root of unity; the negative half is the q-series at 1/q as a formal power series there; rational values of the L-series)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v97.md`: do the two halves agree at the rational points only in the limit, or to all orders? To all orders. The period function has a complete asymptotic expansion at 0 (the further residues of the integral of Lemma P75), the relations under S and T carry it to every rational point, and on the positive side the expansion is the formal power series of the q-hypergeometric series at the root of unity. Two by-products: the lattice values of v85 at 1/q have, at every root of unity, the full expansion of the member; and the Dirichlet series of the two forms have rational values at the non-positive integers, with a generating function, which by the functional equation gives their values at the positive integers of the right parity as rational multiples of powers of π. Scripts and output are in `psi_star/v98/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v103/check_v98_103.py`, one script for v98–v103, own code from the text; nothing from the scripts of v98–v103). Theorem 106 at ζ = 1 and −1: P₁(ζe^{−s}) from the cone sums at s in [0.0125, 0.025] resp. [0.0032, 0.0063], against the formal series of −𝒢(−1; ζ⁻¹e^s) truncated at s^K: the difference falls with K as an asymptotic series should (ζ = 1: 2.8·10⁻², 3·10⁻⁴, 10⁻⁵, 7·10⁻⁷, 8·10⁻⁸ for K = 0, 2, 4, 6, 8; ζ = −1 likewise). Corollary 5: the rationals D₁⁺(−k), D₂⁺(−k) for k ≤ 4 as printed; (b) for k = 2, 3 from the series coefficients of both halves summed directly to q³⁰⁰⁰⁰ (4·10⁻¹³ and 2·10⁻¹⁷ against values of size 10⁵, 10⁶). Lemma P77's proof not read in detail.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v98/check_further_v98.py`, own code from the text; no integrals):* Lemma P78: Φ_k(q)^{⌊n/k⌋} divides (q;q)ₙ exactly for k ≤ 6, n ≤ 30; the tail Σ_{n≥Mk} |t_n(rξ)| at ξ = 1, −1, e(1/3), j = 0, 1, M = 1, 2, 3 falls by 2^{M} (log₂ ratio M − 0.09 to M) when 1 − r goes from 0.002 to 0.001. Theorem 107 at ζ = 1 for k = 1, 2, −2 and at ζ = −1 for k = 1: u_k from u₀ = −P₁, u₋₁ = −Q·P₃ (cone sums to Q³⁰⁰⁰⁰) by the recursion, against the formal series of 𝒢(−q^{−k}; q) truncated at s^K; the difference falls with K as an asymptotic expansion should (ζ = 1, k = 1: 2.7·10⁻², 2·10⁻⁴, 6·10⁻⁶, 4·10⁻⁷, 5·10⁻⁸ for K = 0, 2, 4, 6, 8; the others alike).

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics to the stated accuracy), **literature (read)**, **from memory**.

Notation of v97: F = G⁺ above the axis and −f below; Ψ = F − x⁻¹N·F(−1/x) on ℂ′; non-tangential limits and expansions; κ = (11/60, 59/60). For the two forms u_j of v95 with coefficients A_{j,n} (n ∈ κ_j + ℤ): D_j^±(ρ) = Σ_{±n>0} A_{j,n}|n|^{−ρ}, L₀ = D⁺ + D⁻, L₁ = D⁺ − D⁻ (vectors; these are the L_ε of v94). So D₁⁺(ρ) = Σ_{m≥0} c_m·(m + 11/60)^{−ρ} with 𝒢(−1; q) = Σ c_m q^m, and D₂⁺ likewise with 𝒢(−q; q) and 59/60.

---

## 0. Summary

1. **Lemma P77 (proved, given Lemma P71 of v94; derived from the integral representation of Lewis–Zagier after their (1.17), read; the constants are computed here).** *(Label corrected (Corollary 5 below inherits it) 24 Dec 2026 by Claude Opus 5.5 after literature request L13: Lewis–Zagier print the integral after their (1.17) (p. 205) and say that moving the path gives the expansions (1.8), but "omit the details"; (2.33) holds only up to a constant. The coefficients C_k here are derived from that integral, not quoted. The research session checked them by contour integration and gamma identities, and their k-dependence agrees with (2.33); our Ψ is Lewis–Zagier's c(½)ψ = (i/π)ψ. See `docs/literature-requests.md`, L13.)* For a vector of Maass forms as in Lemma P71 with s = ½: Ψ(z) = Σ_{k<K} C_k z^k + O(|z|^K) for z → 0, |arg z| ≤ π − δ, every K, with

     C_k = ((2πi)^k/k!)·D⁺(−k) = −((−2πi)^k/k!)·D⁻(−k),

   and D⁺(−k) = (−1)^{k+1}·(2·k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1) (index of L modulo 2).
2. **Theorem 106 (proved, given Theorem 98 of v95 and Lemma P71 of v94).** At every rational point x₀ the function F has a complete asymptotic expansion in powers of x − x₀, non-tangentially from above and from below, with the same coefficients. They are the coefficients of the formal power series of the q-series at the root of unity. Hence, for every root of unity ζ, to all orders in s:

     P₁(ζe^{−s}) ∼ −𝒢(−1; ζ⁻¹e^{s}),  P₃(ζe^{−s}) ∼ −ζ⁻¹e^{s}·𝒢(−ζ⁻¹e^{s}; ζ⁻¹e^{s}).

   That is: P₁(Q) ∼ −𝒢(−1; 1/Q) and P₃(Q) ∼ −Q⁻¹𝒢(−1/Q; 1/Q), where the right sides, which converge nowhere in |Q| < 1, are read as formal power series at each root of unity. In the first case the right side is −Σ_n Q^{−n(n+1)}(Q;Q)ₙ.
3. **Theorem 107 (proved, given Theorems 103 of v96 and 106).** For every k ∈ ℤ: Ĝ(−Qᵏ) ∼ 𝒢(−q^{−k}; q) at q = 1/Q, to all orders at every root of unity.
4. **Corollary 5 (proved, given Lemma P77 and Theorem 98).** As formal power series in t,

     Σ_{k≥0} D₁⁺(−k)·(−t)^k/k! = e^{−11t/60}·𝒢(−1; e^{−t}),  Σ_{k≥0} D₂⁺(−k)·(−t)^k/k! = e^{−59t/60}·𝒢(−e^{−t}; e^{−t}).

   The values are rational: D₁⁺(−k) = 1, 71/60, 26641/3600, 21806711/216000, … and D₂⁺(−k) = 1, 119/60, 42961/3600, 35294759/216000, …; D⁻(−k) = (−1)^{k+1}D⁺(−k). For k ≥ 1 the absolutely convergent series satisfy

     N·L_{k+1}(k + 1) = (−1)^{k+1}·((2π)^{2k+2}/(2·k!²))·D⁺(−k);  for example N·L₀(2) = 8π⁴·(71/60, 119/60).

   Verified for k = 1, …, 5 by summing the series over the lattice: relative error 10⁻¹⁴ or less.
5. **A correction to the numerics of v97.** The lattice of `psi_star/v97/limits.py` was cut too early in one direction, which limited the limits from above to 10⁻⁵. Corrected, they agree with the finite sums to 10⁻⁹ like those from below. The statements of v97 are not affected; its table and one sentence are corrected there.

---

## 1. Lemma P77: the expansion of the period function at 0

**Lemma P77 (proved, given Lemma P71 of v94).** In the setting of Lemma P71 with s = ½, for every K ≥ 0 and δ > 0,

  Ψ(z) = Σ_{k=0}^{K−1} C_k·z^k + O(|z|^K)  (z → 0, |arg z| ≤ π − δ),

- (i) C_{2m} = (2·(−1)^m·Γ(m+½)/(√π·m!))·L*₁(−2m), C_{2m+1} = (2i·(−1)^m·Γ(m+3/2)/(π^{3/2}·m!))·L*₀(−2m−1);
- (ii) L_ε(−k) = 0 for k ≡ ε modulo 2, and C_k = ½·((2πi)^k/k!)·L_{k+1}(−k) = ((2πi)^k/k!)·D⁺(−k);
- (iii) D⁺(−k) = (−1)^{k+1}·(2·k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1) for k ≥ 0 (for k = 0 the series on the right converges only conditionally, if at all; for k ≥ 1 absolutely when the coefficients are O(|n|^{1/2})).

*Proof.* (i) In the integral of Lemma P75 the bracket Γ((ρ+1)/2)Γ(1 − ρ/2)L*₀(ρ) − iπΓ(ρ/2)Γ((1−ρ)/2)L*₁(ρ) has in Re ρ < 1 only the simple poles of Γ(ρ/2) at ρ = −2m and of Γ((ρ+1)/2) at ρ = −2m − 1, each with residue 2(−1)^m/m!; the other factors are finite there and L*_ε is entire. On every vertical line the bracket has π-exponential decay (L_ε grows at most polynomially on vertical lines, proof of Lemma P71). Moving the line to Re ρ = −K + ½ gives the sum of the residues and a remainder O(|z|^{K−½}), uniformly for |arg z| ≤ π − δ; the same with K + 1 gives O(|z|^K). The residues are (2πi/(2π^{5/2})) times −iπ·(2(−1)^m/m!)·Γ(m+½)·L*₁(−2m)·z^{2m} and (2(−1)^m/m!)·Γ(m+3/2)·L*₀(−2m−1)·z^{2m+1}.

(ii) L*_ε(ρ) = γ(ρ + ε)·L_ε(ρ) with γ(ρ) = Γ(ρ/2)²/(4π^ρ) is entire and γ has double poles at ρ = 0, −2, −4, …; so L_ε vanishes at ρ = −ε − 2j. For the values: L*₁(−2m) = Γ(½−m)²π^{2m−1}L₁(−2m)/4 and L*₀(−2m−1) = Γ(−m−½)²π^{2m+1}L₀(−2m−1)/4; with Γ(m+½)Γ(½−m) = (−1)^mπ, Γ(m+3/2)Γ(−m−½) = (−1)^{m+1}π and the duplication formula, C_{2m} = ½(2πi)^{2m}L₁(−2m)/(2m)! and C_{2m+1} = ½(2πi)^{2m+1}L₀(−2m−1)/(2m+1)!. Since L_k(−k) = 0, ½L_{k+1}(−k) = D⁺(−k) = (−1)^{k+1}D⁻(−k).

(iii) The functional equation L*_ε(1 − ρ) = (−1)^ε·W·L*_ε(ρ) at ρ = k + 1, ε ≡ k + 1: γ(ε − k)·L_ε(−k) = (−1)^{k+1}·W·γ(k + 1 + ε)·L_ε(k + 1). The quotient of the two values of γ is 4·k!²/(2π)^{2k+2} in both parities (same gamma identities). ∎

*Remarks.* (1) The step is stated by Lewis and Zagier after their (1.17) ("moving the path of integration even further" gives their expansions (1.8)); the formulas for C_k in this normalisation are worked out here. (2) The formal reading: F⁺ = Σ_{n>0} A_n e^{2πinz} "=" Σ_k ((2πiz)^k/k!)·Σ_{n>0} A_n n^k, with the divergent inner sum replaced by D⁺(−k). The lemma says that this is the asymptotic expansion, and that the same series comes from the negative half with its minus sign.

---

## 2. Theorem 106

**Lemma P78 (proved).** Let ξ be a primitive k-th root of unity, j ∈ {0, 1}, and t_n(q) = (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ. Then t_n vanishes at q = ξ to the order ⌊n/k⌋ at least, and for every M the tail Σ_{n≥Mk} |t_n(rξ)| is O((1 − r)^M) for r → 1. Consequently the function 𝒢(−qʲ; q) has, for q → ξ along the radius, the asymptotic expansion given by the formal power series Σ_n t_n(ξe^{2πiw}) in w.

*Proof.* (q;q)ₙ contains the factors 1 − q^{lk}, l ≤ ⌊n/k⌋. For the tail, the proof of Lemma P76 gives |t_n(rξ)| ≤ C_k·m!·(k²ε)^m·e^{−εm²k²/2} with ε = 1 − r, m = ⌊n/k⌋. For m ≥ M the maximum over ε of ε^{m−M}e^{−εm²k²/2} is (2(m−M)/(e·m²k²))^{m−M} ≤ (2/(e·m·k²))^{m−M}, so |t_n| ≤ ε^M·C_k·k^{2M}·(em/2)^M·m!·(2/(em))^m ≤ ε^M·C_{k,M}·m^{M+½}·(2/e²)^m, which is summable over n. The partial sum over n < Mk is a polynomial in q, and the terms with n ≥ Mk contribute to the formal series only from the order w^M on. ∎

**Theorem 106 (proved, given Theorem 98 of v95 and Lemma P71 of v94).**

- (a) For every rational x₀ there are vectors C_m(x₀) such that, for every K, F(x₀ + w) = Σ_{m<K} C_m(x₀)·w^m + O(|w|^K) as w → 0 non-tangentially from above, and the same from below.
- (b) Σ_m C_m(x₀)·w^m is the formal power series in w of (e(11(x₀+w)/60)·𝒢(−1; q), e(59(x₀+w)/60)·𝒢(−q; q)) at q = ξe^{2πiw}, ξ = e^{2πix₀}. At x₀ = 0, C_k(0) = ((2πi)^k/k!)·D⁺(−k).
- (c) For every root of unity ζ, as s → 0 non-tangentially in Re s > 0, to all orders: P₁(ζe^{−s}) ∼ −𝒢(−1; ζ⁻¹e^{s}) and P₃(ζe^{−s}) ∼ −q·𝒢(−q; q) with q = ζ⁻¹e^{s}, the right sides as formal power series in s.

*Proof.* (a) Let R∞(x₀) be the statement (a) at x₀. The proof is that of Theorem 104 (a) with expansions in place of limits. *R∞(0):* F(x) = Ψ(x) + x⁻¹N·F(−1/x), the second term is O(e^{−c/|x|}) in non-tangential sectors, and Lemma P77 applies on both sides. *T:* F(x + 1) = D·F(x). *S, x₀ ≠ 0:* −1/(x₀ + w) = −1/x₀ + φ(w) with φ analytic, φ(0) = 0, φ′(0) = x₀⁻² > 0; an asymptotic expansion in powers of φ, composed with φ, is one in powers of w, and non-tangential sectors go to non-tangential sectors. For x₀ > 0, F(x) = Ψ(x) + x⁻¹N·F(−1/x) with Ψ and x⁻¹ analytic at x₀; for x₀ < 0, F(x) = −x⁻¹N·[F(−1/x) − Ψ(−1/x)] with Ψ analytic at −1/x₀. In both cases the expansions at x₀ from the two sides are obtained from those at −1/x₀ by the same operations. Induction on the denominator as in Theorem 104.

(b) An asymptotic expansion is unique, and along the vertical line from above it is given by Lemma P78, times the entire factor e(κ_j(x₀ + w)). At x₀ = 0 compare with Lemma P77.

(c) Below the axis, with x = x₀ + w, s = 2πiw, Q = e^{−2πix} = ζe^{−s} and q = ζ⁻¹e^{s} = e(x): −f = (−e(11x/60)·P₁(Q), −e(−x/60)·P₃(Q)) has by (a), (b) the expansion of (e(11x/60)·𝒢(−1; q), e(59x/60)·𝒢(−q; q)). Divide by the entire factors. ∎

*Remarks.*

1. **The Habiro ring.** 𝒢(−1; q) = Σ (−1)ⁿq^{n(n+1)/2}(q;q)ₙ is an element of Habiro's ring (the completion of ℤ[q, q⁻¹] with respect to the ideals generated by the (q;q)ₙ; from memory), and so is its image under q ↦ 1/q: since (1/q; 1/q)ₙ = (−1)ⁿq^{−n(n+1)/2}(q;q)ₙ,

     𝒢(−1; 1/Q) = Σ_{n≥0} Q^{−n(n+1)}·(Q;Q)ₙ.

   Theorem 106 (c) says that the holomorphic function −P₁ on the unit disc has this element as its expansion at every root of unity. The partial sums of this series are the Φ_L of v92 §2, and Theorem 95 (ii) there is −2P₁ = Σ_{m≥1} w_mΦ_{m−1} with the Durfee weights w_m, which sum to 1 − (Q;Q)∞. So v92 had this divergent series already; note the factor: the Durfee-weighted mean of its partial sums is asymptotic to twice the formal sum (at Q → 1: the mean tends to 2, the formal sum is 1), so the mean is not a regular summation method.
2. **σ and σ\*.** For Cohen's form the corresponding statement is σ(q) = −σ\*(1/q) as elements of the same kind (from memory; Cohen, and Zagier's survey on quantum modular forms). Here it is proved for the pair of this member without a second q-hypergeometric series: the negative half is known only as a cone sum (or as the double sum of v92), and its expansions at the roots of unity are those of the positive half at the inverse root.
3. **Strong quantum modularity.** (a) says that F, as a function on ℚ with values "formal power series at each point", is the same from above and below, and Ψ measures its failure to be invariant: this is Zagier's notion of a strong quantum modular form (from memory), for the vector and the full modular group, with the cocycle Ψ holomorphic on ℂ′.

---

## 3. Theorem 107: the lattice

**Theorem 107 (proved, given Theorems 103 of v96 and 106).** For every k ∈ ℤ and every root of unity ζ, the lattice value Ĝ(−Qᵏ) has at Q → ζ (non-tangentially inside the disc) the complete asymptotic expansion given by the formal power series of 𝒢(−q^{−k}; q) at q = 1/Q.

*Proof.* k = 0, −1: Ĝ(−1) = −P₁, Ĝ(−1/Q) = −Q·P₃ and Theorem 106 (c). The other k: u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}, and the formal series satisfy the same relation, because the truncated sums satisfy 𝒢_M(z) = 1 + zq·𝒢_{M−1}(zq) − zq²·𝒢_{M−1}(zq²) identically and the n-th term is of order ⌊n/k⌋ at the root of unity. ∎

So on the lattice the continuation of v85 to |q| > 1 is, at every root of unity and to all orders, the member itself. Inside the disc |Q| < 1 the function Ĝ(−Qᵏ) is determined by this together with holomorphy only up to functions that vanish to infinite order at all roots of unity; what singles it out is the period relation (Lemma P70 of v93).

---

## 4. Corollary 5: values of the L-series

**Corollary 5 (proved, given Lemma P77, Theorem 98 of v95 and Theorem 106 (b)).** For the two forms of v95:

- (a) D_j^±(ρ) are entire, and as formal power series in t: Σ_k D₁⁺(−k)(−t)^k/k! = e^{−11t/60}·𝒢(−1; e^{−t}), Σ_k D₂⁺(−k)(−t)^k/k! = e^{−59t/60}·𝒢(−e^{−t}; e^{−t}). In particular the D_j⁺(−k) are rational numbers, computed from the terms n ≤ k of the series; and D_j⁻(−k) = (−1)^{k+1}·D_j⁺(−k).
- (b) For k ≥ 1: N·L_{k+1}(k + 1) = (−1)^{k+1}·((2π)^{2k+2}/(2·k!²))·D⁺(−k), where L₀(s) = D⁺(s) + D⁻(s), L₁(s) = D⁺(s) − D⁻(s) are the absolutely convergent sums over the two cones, Σ w(r)(−1)^{n+ν}|Q(r)|^{−s} with the sign (−1)^ε on the negative cone.

*Proof.* (a) D^± = ½(L₀ ± L₁) are entire (proof of Lemma P71). By Theorem 106 (b) and Lemma P77, with 2πix = −t: Σ_k ((2πix)^k/k!)·D_j⁺(−k) is the formal series of e^{−κ_jt}·𝒢 at q = e^{−t}. The last statement is Lemma P77 (ii). (b) Lemma P77 (iii) with W = N. ∎

| k | D₁⁺(−k) | D₂⁺(−k) |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 71/60 | 119/60 |
| 2 | 26641/3600 | 42961/3600 |
| 3 | 21806711/216000 | 35294759/216000 |
| 4 | 31824197281/12960000 | 51491202721/12960000 |
| 5 | 72548879885351/777600000 | 117386849808599/777600000 |

(k = 6, 7, 8 in `run_log.txt`.) The denominators are 60^k: the numbers 60^k·D_j⁺(−k) are integers in this range, as they must be if they are "Σ c_m(60m + 11)^k" in a regularised sense.

*Remarks.* (1) For σ the analogous generating function is in Andrews, Jiménez-Urroz and Ono, *q-series identities and values of certain L-functions* (from memory; not read). (2) If the two forms come from Hecke characters of ℚ(√15), as Bringmann, Lovejoy and Rolen suspect for their family (their Remark after Theorem 1.1 and Section 4, item 5; read), then (b) is an instance of the rationality of the values of such L-functions; no such identification is used or made here. (3) k = 0: D⁺(0) = (1, 1), D⁻(0) = (−1, −1), which is Remark 3 of v97 §3.

---

## 5. Numerics

`psi_star/v98/expansions.py`, about one minute.

| | statement | result |
|---|---|---|
| A | D_j⁺(−k), k ≤ 8, exactly, from the formal series at t = 0 | the table above |
| B | Corollary 5 (b) for k = 1, …, 5: the lattice sums over |Q(r)| ≤ 8·10⁵ against A | relative difference 2·10⁻¹⁴ (k = 1), ≤ 5·10⁻¹⁶ (k ≥ 2) |
| C | Theorem 106 at x₀ = 0, 1/2, 1/3, 2/5: \|F(x₀ + w) − Σ_{m<K} C_m w^m\|/\|w\|^K for w = ±iε, four heights ε from 0.004/k² down, K = 2, 4, 6, 8, with C_m from the formal series at the root of unity | from above and from below the quotients approach the same number, the larger \|C_K\| of the two forms: e.g. at x₀ = 0, K = 4: 2.18, 2.36, 2.46, 2.52·10⁵ from above and 3.23, 2.86, 2.71, 2.64·10⁵ from below, \|C₄\| = 2.58·10⁵; at x₀ = 2/5, K = 4: 5.00 … 5.79·10¹¹ and 7.42 … 6.07·10¹¹, \|C₄\| = 5.92·10¹¹ |

The coefficients grow factorially (at x₀ = 0: |C_m| = 1, 7.4, 146, 4.2·10³, 1.6·10⁵, 7.6·10⁶, …), so the series are asymptotic only.

---

## 6. Open

1. The Borel sums of these expansions. The exponentially small terms are explicit here (x⁻¹N·F(−1/x), with the frequencies of the two forms), so the Borel plane should have its singularities at multiples of 4π²·(11/60 + ℤ) and 4π²·(59/60 + ℤ) and their negatives; not looked at.
2. Whether Corollary 5 (b) is new, and the Hecke characters behind it.
3. Unchanged: off the lattice; general k, ℓ and σ, σ\*; Zwegers' paper in the source. For general k, v99 takes the first step: for every k the forms of F₁(k, ℓ), F₃(k, ℓ) lie in a vector of k(k+1) Maass forms with an explicit matrix (Theorem 108 there), and Theorem 106 (a) holds for every component (Theorem 109).

---

## 7. Scripts

`psi_star/v98/expansions.py` (parts A, B, C), `run_log.txt`, `README.md`.
