# Mock theta search: addendum v118 (the first step of the proof of the growth law: the state integral of Theorem 120 at the imaginary arguments, by Laplace's method; the combination of the two blocks with the dual series has the asymptotics κ·e^{−iπc/3}·exp(i·Cl₂(π/3)/t), proved; an exact Wronskian identity for the kernel series; a proved lower bound exp(Cl₂·cos ε/|t|) for the growing blocks; four values of the kernel series are not all of modular growth at p = −1; a correction to v116)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann asked for step (R1) of v116 §4: the asymptotics of ω at imaginary argument through the integral of Theorem 120. The step is done for the integral that the theorem gives directly (Theorem 122). That integral is not one block but a combination of the two blocks with dual series, and for the block that grows the integral with the right dual weight has its saddle point behind a row of poles; this case is not done. An exact identity (Lemma P99) turns Theorem 122 into a lower bound for the growing blocks all the same, with the volume of the tetrahedron as the rate (Corollary 12). So the tetrahedron is now in a theorem. The law for G′(±1) and S_± itself (Corollary 11 of v115) is still a derivation.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v120/check_v115_120.py`, one script for v115–v120, own code from the text; nothing from the scripts there). Lemma P99 (i), the Wronskian identity, at Y = ±p^m, m = −4 … 4, exactly to p¹⁶⁰. Not checked: (ii), (iii), Theorem 122 and Corollary 12 (Laplace's method read only in outline; the consequence is tested in the note to v120).

**Later remark** (4 Dec 2026, `docs/addendum-v120.md`). §0 item 5 and §6 item 1 are answered: the growing block has the asymptotics B_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|)) on every ray 0 < arg x ≤ arctan ½ (Theorem 123 and Corollary 13 of v120; proved, given the same results as Theorem 122 and Lemma B of v19). The proof does not use a contour between the rows of poles: the shift w → w + 2πi turns the integral with odd k into the integrand of §2 here times a kernel 1/(1 + ξ²), and the part where the kernel is 1 passes through the saddle point w = −2πi/3. Corollary 12 is sharpened: each of ω₀(±p^{n+1}), ω₀(±p^{n+2}) lacks modular growth at p = −1, and the lower bound is an asymptotic formula. Still open: step (R2) of v116 and §6 items 3, 4.

**Correction** (4 Dec 2026, `docs/addendum-v123.md`; after an audit by another model). In Step 5 of the proof of Theorem 122 the value g(1) = 0.674991 had been rounded upwards where a lower bound is needed. The text now has g(1) > 0.6749 and the three constants that follow from it, 0.3374, 0.2124, 0.0874 (each one unit lower in the last decimal than in the first version), with the derivation written out. In Step 3 the reason why the arcs stay away from the poles is spelled out. The statement of Theorem 122 and the rest of the proof are unchanged; Lemma L needs only some positive constant. The script `theorem.py` tests the descent on a grid with the constant of the text (changed with it and rerun on 4 Dec 2026). The earlier wording is in the git history of this file.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics, 120 digits unless said otherwise).

Notation. Im x > 0, ε = arg x, τ = tan ε; t = −2πix, so 1/t = i·e^{−iε}/|t|; b = √x, b² = it/(2π), b⁻² = −2πi/t; Q = e(x) = e^{−t}, Q̃ = e(−1/x) = e^{−4π²/t}. This t is the t of v16, v19 and the T of v116 (there p = −e^{−t} with another t; here p = −p₀, p₀ = e^{−t/2}). ω(Y; q) = Σ_{s≥0} q^{s²/4}Y^s/(q; q)_s with even and odd parts E, O; ω₀(Y) = Σ_s p^{s(s+1)/2}Y^s/(p²; p²)_s; W(Y) = ω(YQ^{1/4}; Q), which is ω₀ at the nome p₀. For real c: A_c = W(i·Q^c), B_c = W(−i·Q^c); Ỹ_c = −i·e^{2πic}·Q̃^{1/4}; Ẽ, Õ are E, O at the nome Q̃; M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c). For integers n: A_n, B_n, m_n are A_c, B_c, M_c at c = (n + 1)/2, so A_n = W(i·p₀^{n+1}), B_n = W(−i·p₀^{n+1}). κ = 2^{1/2}·3^{−1/4}; Cl₂ = Cl₂(π/3). Φ_b, the integrand F(y) = Φ_b(y)e^{−πiy²/2+2πiuy} and the contours as in v110; w = 2πby; Λ = log Φ_b as in v16.

---

## 0. Summary

1. **The integral (Theorem 122; proved, given Theorem 120 of v110, Lemmas Φ, S, F of v16 and Lemma L of v19; §2).** For fixed real c and x → 0 with 0 < arg x ≤ arctan ½ (26.5°), uniformly in arg x:

   M_c = W(i·Q^c)·Ẽ(Ỹ_c) + W(−i·Q^c)·Õ(Ỹ_c) = κ·e^{−iπc/3}·exp(i·Cl₂(π/3)/t)·(1 + O(|t|)).

   Its modulus is κ·exp(−Cl₂·cos ε/|t|). The proof is Laplace's method for the integral of Theorem 120 on the line Im w = 2π/3, with the saddle point w\* = 2πi/3 and the action π²/12 + i·Cl₂.
2. **Exact identities (Lemma P99; proved; §1).** (i) ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2 for all Y. (ii) The integral of Theorem 120 at u = ct/(2πb) is e^{π²/(12t)+iπc−t(1/48+c/2)}·M_c. (iii) m_n·B_{n+1} + m_{n+1}·B_n = 2·Ẽ(i·Q̃^{1/4}) for every integer n.
3. **A lower bound (Corollary 12; proved, given Theorem 122 and the Lemma of v28; §3).** For every integer n and x → 0 with 0 < arg x ≤ arctan ½: max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)). Hence the four functions ω₀(p^{n+1}), ω₀(−p^{n+1}), ω₀(p^{n+2}), ω₀(−p^{n+2}) of p do not all have modular growth at p = −1: they are not all modular forms, mock modular forms, false theta functions or finite sums of products of such. For n = −1 these are ω₀(±1) and ω₀(±p), among them the two blocks Ω₀, Ω₁ of Lemma P98.
4. **A correction to v116 (§4).** Observation M23 (a) was stated for both blocks. For the decaying block it holds only where tan ε > Cl₂/π², that is ε > 5.87°. Closer to the real axis the decaying block is −B_c·Õ(Ỹ_c) to leading order, larger than the formula by a factor that grows without bound; what has the asymptotics of M23 (a) is the combination M_c. The tests of v116 were at ε ≥ 9.8° and are correct as recorded; (b) and (c) are not affected.
5. **What is still missing for Corollary 11 of v115:** an upper bound or the asymptotics for the growing block B_c (the integral of Theorem 120 with the other parity of the parameter k of §2; its saddle point lies at Im w = 4π/3, behind the first row of poles), and step (R2) of v116, which Lemma P98 turned into a statement about the series U(±1), V(±1).

---

## 1. Lemma P99

**Lemma P99 (proved; (ii) given Theorem 120 of v110).**

- (i) For |p| < 1 and every Y: ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2. In particular A_n·B_{n+1} + A_{n+1}·B_n = 2 for every integer n.
- (ii) For Im x > 0, real c and u = ct/(2πb), with the contours of Theorem 120: ∫ F(y) dy = e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c.
- (iii) With Ẽ₀ = Ẽ(i·Q̃^{1/4}) and Õ₀ = Õ(i·Q̃^{1/4}): m_n = A_n·Ẽ₀ + (−1)ⁿ·B_n·Õ₀, and m_n·B_{n+1} + m_{n+1}·B_n = 2·Ẽ₀.

Proof. (i) Let C(Y) be the left side. By ω₀(Y) = ω₀(p²Y) + pY·ω₀(pY) and the same at −Y: C(Y) = [ω₀(p²Y) + pY·ω₀(pY)]·ω₀(−pY) + [ω₀(−p²Y) − pY·ω₀(−pY)]·ω₀(pY) = ω₀(p²Y)·ω₀(−pY) + ω₀(−p²Y)·ω₀(pY) = C(pY). So C(Y) = C(pⁿY) → C(0) = 2. At the nome p₀ and Y = i·p₀^{n+1} this is the second statement.

(ii) Theorem 120: the integral is −ib·e^{−πic_b²/2+2πiuc_b}·((Q)∞/(Q̃)∞)·[E·Ẽ + E·Õ + O·Ẽ − O·Õ], with E, O at Y = i·Q^{1/4}e^{−2πub} and Ẽ, Õ at Ỹ = −i·Q̃^{1/4}e^{−2πu/b}. Here 2πub = ct, so Y = i·Q^{c+1/4}, and 2πu/b = ct·b⁻² = −2πic, so Ỹ = Ỹ_c. The bracket is E·(Ẽ + Õ) + O·(Ẽ − Õ) = ω(Y)·Ẽ + ω(−Y)·Õ = M_c, since E ± O = ω(±Y). The prefactor: c_b = i(b + 1/b)/2 gives −πic_b²/2 = πi(b² + 2 + b⁻²)/8 = −t/16 + iπ/4 + π²/(4t), and 2πiuc_b = −(ct/2)(1 + b⁻²) = −ct/2 + iπc. By the transformation of Dedekind's eta function (classical), (Q)∞/(Q̃)∞ = (2π/t)^{1/2}·e^{−π²/(6t)+t/24}, and (2π/t)^{1/2} = e^{iπ/4}/b. So −ib·e^{iπ/4}·e^{iπ/4}/b = 1 and the exponents add up to π²/(12t) + iπc − t(1/48 + c/2).

(iii) At c = (n + 1)/2, Ỹ_c = (−1)ⁿ·i·Q̃^{1/4}; Ẽ is even and Õ is odd. Then m_n·B_{n+1} + m_{n+1}·B_n = Ẽ₀·(A_n·B_{n+1} + A_{n+1}·B_n) + Õ₀·((−1)ⁿ + (−1)^{n+1})·B_n·B_{n+1} = 2·Ẽ₀ by (i). ∎

Remark. (i) is the Wronskian of the two solutions ω₀(Ypⁿ) and (−1)ⁿω₀(−Ypⁿ) of the recurrence of v111, Lemma P92 (i), for every Y; Lemma P92 (ii) is the case of the lattice points.

---

## 2. Theorem 122

**Theorem 122 (proved, given Theorem 120 of v110, Lemmas Φ, S, F of v16 and Lemma L of v19).** Let c be real. For x → 0 with 0 < arg x ≤ arctan ½, uniformly in arg x,

  M_c = W(i·Q^c)·Ẽ(Ỹ_c) + W(−i·Q^c)·Õ(Ỹ_c) = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)).

By complex conjugation the same holds for π − arctan ½ ≤ arg x < π with i replaced by −i throughout.

Proof. By Lemma P99 (ii) it suffices to show ∫ F dy = κ·e^{2πic/3}·exp((π²/12 + i·Cl₂)/t)·(1 + O(|t|)).

*Step 1: the variable w.* With w = 2πby: e^{−πiy²/2} = e^{−w²/(4t)} and e^{2πiuy} = e^{cw}, so F dy = (2πb)⁻¹·E(w) dw with E(w) = Φ_b·e^{−w²/(4t)}·e^{cw}. Φ_b = N/D of v110 is the function of Lemma Φ of v16: it satisfies the same two functional equations, has no zero or pole in the strip of that Lemma, and tends to 1 for Re w → −∞ there. Its poles are at w = iπ(2n + 1) − t(m + ½), m, n ≥ 0; since −t = |t|·e^{i(π/2+ε)}, they all lie in {Re w < 0, Im w > π}. Put V(w) = −w²/4 − Li₂(−e^{w}), principal in the strip |Im w| < π. For Re w > 0 it continues as V(w) = w²/4 + π²/6 + Li₂(−e^{−w}), by the inversion formula of the dilogarithm, and this is analytic in the whole half-plane. V′ = −w/2 + log(1 + e^{w}), V″ = −½ + e^{w}/(1 + e^{w}). As in v19, |e^{V/t}| = exp(cos ε·H_τ(w)/|t|) with H_τ = −Im V + τ·Re V.

*Step 2: the saddle point.* At w\* = 2πi/3: 1 + e^{w\*} = e^{iπ/3} = e^{w\*/2}, so V′(w\*) = 0. V(w\*) = π²/9 − Li₂(e^{−iπ/3}) = π²/12 + i·Cl₂, and V″(w\*) = i√3/2.

*Step 3: the contour.* Let R₁ = 1/τ ≥ 2, Γ_h the line w = r + 2πi/3 for −∞ < r ≤ R₁, and Γ_v the half-line w = R₁ + iη, η ≥ 2π/3, upwards; Γ = Γ_h ∪ Γ_v. Take for the contour of Theorem 120 the left half of Γ_h followed by a ray from w\* at an angle θ ∈ (β, π/2), β = ε/2: in the plane of y this is C(y₀; π − β, θ − β), which is admissible because β < π/4, and all poles lie above it. Between that ray and the rest of Γ lies a region in Re w ≥ 0, which contains no pole, and on the arcs at infinity between the directions θ and π/2 the integrand tends to 0 by Lemma P90 (ii) of v110 (the arcs end on Γ_v, so they lie in Re w ≥ R₁ ≥ 2, while the poles have Re w < 0: in the plane of y they stay at distance at least 1/(π|b|) ≥ 1 from the poles). So ∫ F dy = (2πb)⁻¹·∫_Γ E dw.

*Step 4: the bounds for Φ_b.* (a) On Γ_h, by Lemma S of v16 with ε₁ = π/3 and K = 2: Φ_b = exp(−Li₂(−e^{w})/t)·(1 + O(|t|)) uniformly, for every Re w (the term of order t has the factor e^{w}/(1 + e^{w}), which is bounded on the line). So E = e^{cw}·e^{V/t}·(1 + O(|t|)) on all of Γ_h. (b) For Re w ≥ 2, Im w ≥ 0 and |x| ≤ ¼: |Φ_b(w)| ≤ C·e^{Im w}·|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|. Indeed, let N ≥ 0 be the integer with Im(−w) + 2πN ∈ [−π, π) and w₀ = −w + 2πiN. The functional equation in the direction i/b (Lemma Φ), Φ_b(w + 2πi) = Φ_b(w)/(1 + ϖ⁻¹e^{w/x}) with ϖ = e^{−πi/x} = Q̃^{1/2}, applied N times gives Φ_b(−w) = Φ_b(w₀)·Π_{j=0}^{N−1} (1 + ϖ^{2N−2j−1}·e^{w₀/x}). Here |ϖ| ≤ 1 and |e^{w₀/x}| = exp((Re w₀·cos ε + Im w₀·sin ε)/|x|) ≤ exp(−cos ε·(2 − πτ)/|x|) ≤ e^{−1.5}, so the product has modulus at least (0.77)^N ≥ e^{−1−Im w}. By Lemma F at w₀ (Re w₀ ≤ 0, |Im w₀| ≤ π): |Φ_b(w₀)| ≥ e^{−C₁}·|exp(−Li₂(−e^{w₀})/t)|, and e^{w₀} = e^{−w}. The inversion relation Λ(w) + Λ(−w) = −t/24 + π²/(6t) + w²/(2t) gives (b). Hence |E| ≤ C·e^{C|w|}·|e^{V/t}| on Γ_v, with the continued V.

*Step 5: descent.* On Γ_h, d/dr of V(r + 2πi/3) is V′, and Im V′ = −π/3 + arg(1 + e^{r}e^{2πi/3}) = arctan(√3·tanh(r/2)) =: g(r), Re V′ = −r/2 + ½·ln(1 − e^{r} + e^{2r}) = ½·ln(2cosh r − 1) ≥ 0. So H_τ(r + 2πi/3) − H_τ(w\*) = −∫₀^r g + τ·∫₀^r ½ln(2cosh s − 1) ds. g is odd, increasing and concave on [0, ∞), with g(1) = 0.67499… > 0.6749; hence ∫₀^{|r|} g ≥ 0.3374·min(r², |r|) (for |r| ≤ 1 because g(s) ≥ g(1)·s there, for |r| ≥ 1 because ∫₀^{|r|} g ≥ g(1)/2 + g(1)(|r| − 1)). For r ≤ 0 the second integral is ≤ 0. For r ≥ 0 it is at most τr²/4, since 2cosh s − 1 ≤ e^{s}. For 0 ≤ r ≤ 1 and τ ≤ ½ this gives H_τ − H_τ(w\*) ≤ −0.2124·r². For 1 ≤ r ≤ R₁, where τr ≤ 1: ∫₀^r g ≥ 0.6749r − 0.3375, so H_τ − H_τ(w\*) ≤ −0.6749r + 0.3375 + r/4 ≤ −0.0874·r. On Γ_v: d/dη of H_τ(R₁ + iη) is −Re V′ − τ·Im V′, with Re V′ = R₁/2 + ln|1 + e^{−w}| ≥ 1 + ln(1 − e^{−2}) > 0.85 and Im V′ = η/2 + arg(1 + e^{−w}) ≥ π/3 − arcsin(e^{−2}) > 0. So H_τ decreases along Γ_v at a rate of at least 0.85, from a value ≤ H_τ(w\*) − 0.0874·R₁. Together, for 0 < τ ≤ ½: H_τ(w) − H_τ(w\*) ≤ −0.0874·min(ℓ², ℓ) on Γ, ℓ the length of Γ between w\* and w. This is (L1) of Lemma L, with constants that do not depend on τ.

*Step 6: Laplace's method.* Lemma L of v19 on Γ, with the straight piece Γ_h through w\*, direction d = 1; its hypothesis (L2) is Step 4. The integrand has the amplitude e^{cw}, which does not depend on t: in the proof of Lemma L, e^{c(w−w\*)} = 1 + c(w − w\*) + O(|w − w\*|²), the linear term is odd and its product with the cubic term of V is of the order of s⁴/|t|, so the result is multiplied by e^{cw\*}, with the same error. The estimate of the tail in that proof uses only (L1) and (L2) in the form above, so it is uniform in τ although Γ depends on τ. Hence ∫_Γ E dw = e^{cw\*}·(2πt/(−V″(w\*)))^{1/2}·e^{V(w\*)/t}·(1 + O(|t|)), the root with positive real part. 2πt/(−V″(w\*)) = (4π/√3)·it = (8π²/√3)·x, whose root is 2πκ·b. So ∫ F dy = κ·e^{2πic/3}·exp((π²/12 + i·Cl₂)/t)·(1 + O(|t|)). ∎

Remarks.

- **The other saddle point.** w = −2πi/3 is also stationary, with V = π²/12 − i·Cl₂ and the greater height +Cl₂ + τπ²/12. The contour of Theorem 120 does not pass through it for 0 < arg x < π/2: the integral with this parameter is the decaying one. As in v19 §4, the decaying integral is the one for which a horizontal line works.
- **The growing block.** B_c is the leading block of the integral with u = (ct − iπk)/(2πb) for odd k; then E has the factor e^{−iπkw/t}, the stationary points of V − iπkw are at w ≡ ±4πi/3 modulo 4πi, outside the strip, and for small ε the point 4πi/3 lies next to the first row of poles, which runs upwards from iπ. With the continuation of V to the right of the poles there is no stationary point at all. This is the resonant case and is not done here.
- **Uniformity in c** was not examined; c is fixed.

---

## 3. Corollary 12

**Corollary 12 (proved, given Theorem 122 and the Lemma of v28).** Let n be an integer.

- (i) For x → 0 with 0 < arg x ≤ arctan ½: max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)).
- (ii) At p = −p₀: |B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2. So the sum of the moduli of ω₀(±p^{n+1}), ω₀(±p^{n+2}) at p = −e^{−t/2} is at least (2√2/κ)·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)).
- (iii) The four functions p ↦ ω₀(p^{n+1}), ω₀(−p^{n+1}), ω₀(p^{n+2}), ω₀(−p^{n+2}) on the unit disc do not all have modular growth at the cusp p = −1 (in the sense of v28 §1, in the variable X with p = e(X), at X = ½). So they are not all weakly holomorphic modular forms, mock modular forms in the sense of the Lemma of v28, false or partial theta functions, or finite sums of products of these.

Proof. (i) By Lemma P99 (iii), 2|Ẽ₀| ≤ |m_n|·|B_{n+1}| + |m_{n+1}|·|B_n| ≤ 2·max(|m_n|, |m_{n+1}|)·max(|B_n|, |B_{n+1}|). By Theorem 122, |m_n| = κ·exp(−Cl₂·cos ε/|t|)·(1 + O(|t|)), since Re(i/t) = −cos ε/|t|; and Ẽ₀ = 1 + O(|Q̃|^{3/2}).

(ii) At p = −p₀, as in Lemma P97: ω₀(Y) = ½·[(1 + i)·W(iY) + (1 − i)·W(−iY)] for every Y. With s = (−1)^{n+1} and Y = ±p^{n+1} = ±s·p₀^{n+1} this gives two equations for A_n, B_n, and B_n = [(1 + si)·ω₀(−p^{n+1}) − (1 − si)·ω₀(p^{n+1})]/(2si). The coefficients have modulus 1/√2.

(iii) The point is p = −e^{−t/2} = e(½ + x/2), so X − ½ = x/2. Modular growth at X = ½ means |f| ≤ C·|x|^{−B}·exp(2D·sin ε/|x|) = C·|x|^{−B}·exp(4πD·sin ε/|t|) in every cone, with one D. The proof of the Lemma of v28 applies at every rational cusp: for modular and mock modular forms with an element of SL₂(ℤ) that maps ∞ to the cusp in place of x → −1/x, and the bound for partial theta functions depends on Im X only. So the members of the classes named have modular growth at X = ½, and so have finite sums of products. If all four functions had it, then by (ii) so would B_n and B_{n+1}, with one D for all rays; on the ray arg x = ε with tan ε < Cl₂/(4πD) this contradicts (i). ∎

Remarks.

- **What this does not give.** Corollary 11 of v115 concerns G′(±1) and S_±. By Lemma P98, G′(ε) = −ε(1 − p)·[Ω₁·U(ε) + Ω₀·V(ε)] with Ω₀ = ω₀(1), Ω₁ = ω₀(p). Corollary 12 with n = −1 says that Ω₀, Ω₁, ω₀(−1), ω₀(−p) are not all of modular growth; it says nothing about the combination with U, V.
- **The constant.** Numerically max(|B_n|, |B_{n+1}|)·κ·exp(−Cl₂·cos ε/|t|) is 1.15, that is κ², in agreement with |B_n| ≈ κ·exp(Cl₂·cos ε/|t|) (Observation M23 of v116); the bound proves the lower half of this up to the factor κ².

---

## 4. A correction to v116

Observation M23 (a) of v116 says W(σi·Q^c) = κ·e^{−σiπc/3}·exp(σi·Cl₂/T)·(1 + O(t)) for both signs. In the notation here (T = t, and 0 < ε < π/2, which is α > 0 there): the sign σ = +1 is the decaying block A_c. By Theorem 122, A_c·Ẽ = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) − B_c·Õ(Ỹ_c), and |Õ(Ỹ_c)| is |Q̃|^{1/2} = exp(−2π²·sin ε/|t|) to leading order. With |B_c| of the size exp(Cl₂·cos ε/|t|), the second term is smaller than the first exactly when tan ε > Cl₂/π² = 0.1028, ε > 5.87° (α < 1.468 in v116). For smaller ε the decaying block is −B_c·Õ to leading order. Verified: at ε = 3° and |t| = 0.02 the quotient of A_c by the formula of M23 (a) is of the order of 10²¹, while M_c agrees with it to 0.14 per cent (c = 0) and 0.22 per cent (c = ½); at ε = 10°, 20°, 26° the two agree and |B_c·Õ|/|A_c·Ẽ| is below 2·10⁻⁸. For the growing block (σ = −1) the corresponding correction is A_c·Õ of the integral with odd k, which is exponentially small at every angle. The numbers recorded in v116 (ε ≥ 9.8°) stand.

---

## 5. Numerics

`psi_star/v118/theorem.py`, complete log. Lemma P99 (i) as an exact power series to p¹⁵⁰ at four Y. The prefactor of Lemma P99 (ii) against its definition at three points, to 120 digits. The integral of Φ_b·e^{−πiy²/2+2πiuy} over the contour Γ of the proof, by quadrature with the product formula of Φ_b, against prefactor·M_c: agreement to 26 and 30 digits at two points. The inequality (L1) on a grid of Γ for τ = 0.01, 0.1, 0.3, 0.5. Theorem 122: |M_c/(κe^{−iπc/3}e^{i·Cl₂/t}) − 1| for ε = 3°, 5°, 10°, 20°, 26°, |t| = 0.08, 0.04, 0.02, c = 0, ½: 0.0014 (c = 0) and 0.0022 (c = ½) at |t| = 0.02, the same at all five angles, halving with |t|. Lemma P99 (iii) to 79 digits or more, and the lower bound.

---

## 6. Open

1. **The growing block:** the integral of Theorem 120 with odd k, whose saddle point lies behind the first row of poles. A contour between the rows of poles gives B_c·Õ exactly (the residues of one row are one term of the dual series), which may be the way in.
2. **(R2) of v116**, in the form of Lemma P98: the growth of U(±1), V(±1) at p = −1.
3. **Uniformity in c** in Theorem 122, up to c of the order of 1/|t|. With it, Lemma P99 (iii) is a first-order recurrence for B_n with known coefficients.
4. **The range of arg x.** The proof uses τ ≤ ½; the lemmas of v16 hold up to 60°.

---

## 7. Scripts

`psi_star/v118/theorem.py`, log `run_log.txt`.
