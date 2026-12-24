# addendum v265 (the kernel term at an angle: i·P·e^{−πia}·(J − I)(a/b) = 1/(1 − 2z) + O(|x|) for 0 ≤ arg x ≤ 60°; hence F(z; q) = growing integral + kernel saddle + 1/(1 − 2z) inside the disc; an inequality for the saddle values)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Okay, continue please"). This is statement (K) of v264 §3 with its two missing estimates. Follows v262, v263, v264.

**Searched first:** as in v264 (same evening, same topic); nothing on the kernel integral at complex x.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v265/check_v265.py`, `run_log_check_v265.txt`, 4 checks, all pass, 75 seconds). Own code, nothing from `kernel_angle.py`. Faddeev's function at complex b is from its product formula, written here; its two functional equations are tested (2·10⁻¹⁴).

Read:
- **Lemma P359**: on the left half, |p^{−(2j+1)}·w′| ≤ e^{−ρ·cos ψ·cos ε/|x|} with cos ψ·cos ε ≥ 0.43; on the right half the inversion relation.
- **Lemma P360**: dΦ/dr and dΦ/dρ with θ_s and φ; sin φ ≥ min(sin 2θ, 0.707) on [2θ, 130°]; r_θ·sin φ ≥ 0.785 > log 2; outside the strip r·sin φ ≥ 3.14 and ½ρ·sin φ ≥ 1.57.
- **Theorem 298**: the poles stay out of the swept sectors (arguments ±90° + ε and [−90°, −(90° − ε))). The arcs are carried by sin(2ψ − ε) ≤ −min(sin 20°, sin φ). Case (a) uses c = a on the right and 1 + a on the left; case (b) uses a − 1 and a. μ lies in U_{θ_s}, and c_K = 4.22 at θ_s = 85°. In the localization, w/t = is/(2π).
- **Corollaries 132, 133**: δ₃ = p·T·(1 + δ₂); r_k/cos ε is linear in tan ε; the choice of ε′.

**No gap found.**

Tested:
1. The product formula for Φ_b at complex b, both functional equations.
2. **Theorem 298 at four new points**: case (a) at (a, ε, θ_s) = (0.03, 40°, 70°/78°) and (0.3, 60°, 80°/84°); case (b) at (0.5, 30°, 50°/42°) and (0.9, 55°, 70°/65°). |x| = 1/40, 1/80, 1/160, and 1/320 at a = 0.03. In every case the two lines agree (≤ 5·10⁻¹¹). D := (left side) − 1/(1 − 2z) equals c₁·t as a complex number, with a relative distance that falls with |x|: 0.045, 0.022, 0.011 at a = 0.5; 0.62, 0.44, 0.28, 0.16 at a = 0.03, where the next order is large.
3. **Corollary 133** on a finer grid (a step 0.002, ε step 0.25°; 111071 points with tan ε < a/γ): r_k ≤ −0.003 on this grid, with r_k computed from its definition as 2π|x|·Re((V_a(w₁) + π²/12)/t). *(Stress test 23b, 24 Dec 2026: the bound −0.003 depends on the grid. The supremum of r_k is −Vol(z), approached as ε → 0, and tends to 0⁻ as a → 0 or 1: −1.5·10⁻⁴ at a = 10⁻⁴, −0.003 at a = 0.999. Corollary 133 claims r_k ≤ 0, which holds.)*
4. r_k > 0 occurs (3477 grid points), always with a < γ·tan ε, so the condition is sharp in kind. At a = 0.5, ε = 45°, where both cases apply, K is the difference of the two kernel integrals: |K|/|x| ≤ 5·10⁻⁷.

Script and output: `psi_star/v265/kernel_angle.py` (6 checks, all pass, 63 seconds; Faddeev's function from its product formula, which converges for Im x > 0; no code of other addenda), `run_log.txt`.

## 0. Summary

x = |x|·e^{iε}, 0 ≤ ε ≤ 60°, |x| ≤ ¼, t = −2πix, b = x^{1/2}, q = e^{2πix}, p = e^{−πi/x}, z = e^{2πia}, γ = log 2/(2π). f(w) = (2πb)^{−1}·e^{−w²/(2t) + a·w/x − Λ(w)}, Λ = log Φ_b in the variable w = 2πby; I(a/b) = ∫ f dw, J(a/b) = ∫ f(w)/(1 + e^{w/x}) dw over the line of v12 (in w it is e^{i(ε/2 − 10°)}ℝ). ℓ_θ = e^{−iθ}ℝ with 0 < θ ≤ 45°, and **θ_s := θ + ε ≤ 85°**, φ := θ + θ_s. G₀ as in Lemma P346 of v256 (principal form for Re w ≤ 0, inversion form for Re w ≥ 0), G₀(0) = −π²/12.

1. **Lemma P359 (proved, given v16 Lemma F and v19 Lemma B (i)).** On the closed double sector between the line of v12 and ℓ_θ: |f(w)| ≤ C·(2πb)^{−1}·|e^{a·w/x}|·|e^{G₀(w)/t}|.
2. **Lemma P360 (proved).** The rates on ℓ_θ at complex x. With Φ(w) := Re(i·e^{−iε}·(G₀(w) − G₀(0))), so that |e^{(G₀(w) − G₀(0))/t}| = e^{Φ(w)/(2π|x|)}: on the right half Φ(w) ≤ −log 2·sin θ_s·min(r, r_θ) − ½r²·sin φ in the strip, on the left half Φ(w) ≤ log 2·sin θ_s·ρ − ½ρ²·sin φ, with quadratic bounds outside the strip. These are the bounds of Lemma P357 with θ_s in place of θ in the linear terms.
3. **Theorem 298 (proved, given Lemmas P359, P360 and v19 Lemma B (ii)).** For η₀ > 0 there are C, x₀ such that for |x| ≤ x₀ and 0 < a ≤ 1:
   - (a) if γ·sin θ_s − a·cos θ_s ≥ η₀ and (1 + a)·cos θ_s − γ·sin θ_s ≥ η₀: | i·P·e^{−πia}·(J(a/b) − I(a/b)) − 1/(1 − 2z) | ≤ C·|x|;
   - (b) if a·cos θ_s − γ·sin θ_s ≥ η₀ and γ·sin θ_s ≥ η₀: | i·P·e^{−πia}·J(a/b) − 1/(1 − 2z) | ≤ C·|x|.

   At ε = 0 these are Theorems 294 and 296. At the angle ε, (a) is available when arctan(a/γ) < min(ε + 45°, 85°) and (b) when arctan(a/γ) > ε; together they cover every 0 < a ≤ 1.
4. **Corollary 132 (proved, given Theorem 298, Lemma P358 of v264, v26 Theorem 7′): F at an angle.** Let ε₀ ≤ ε ≤ 60°, G := −i·P·e^{−πia}·I((a−1)/b), K := i·P·e^{−πia}·I(a/b). For a in the range of (a):

   **F(z; q) = G·(1 + δ₁) + K·(1 + δ₃) + 1/(1 − 2z) + O(|x|)**, |δ₁| ≤ 2e^{−π·sin ε/|x|}, |δ₃| ≤ 2e^{−2π(1−a)·sin ε/|x|},

   and K = T_ker·(1 + O(t)), the saddle value of v264. For a in the range of (b): F = G·(1 + δ₁) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|). So Observation M109 of v264 is proved for ε ≤ 60° up to one point: the growing integral G is not yet replaced by its saddle value T_grow.
5. **Corollary 133 (proved): an inequality.** Where both (a) and (b) apply, K = O(|x|). Hence for all 0 < a < 1 and 0 < ε ≤ 60° with tan ε < a/γ:

   sin ε·Re(V_a(w₁) + π²/12) ≤ cos ε·Vol(z),

   that is r_k(a, ε) ≤ 0. The kernel saddle can grow only for a < γ·tan ε.

Open: the saddle formula of the growing integral at an angle (statement (G) of v264), and the last 30° before the radius.

## 1. The size of f

**Lemma P359 (proved, given v16 Lemma Φ (ii), Lemma F and v19 Lemma B (i)).** Let 0 ≤ ε ≤ 60°, |x| ≤ ¼ and 0 < δ ≤ 5°. Let S_δ be the set of all w ≠ 0 with −(90° − ε − δ) ≤ arg w ≤ ε/2, together with the points −w for such w. There is C_δ such that for all w ∈ S_δ and all real a:

  |f(w)| ≤ C_δ·|2πb|^{−1}·|e^{a·w/x}|·|e^{G₀(w)/t}|.

Proof. In the strip |Im w| ≤ π this is v19 Lemma B (i), since −w²/2 + Li₂(−e^w) (principal) is G₀ there in both forms. Outside the strip let N be the integer with |Im w − 2πN| ≤ π; then N ≠ 0, |w| ≥ π, and |N| ≤ |w|. With w′ = e^{w/x}, v16 Lemma Φ (ii) gives, by iteration (v16 Lemma D, v19 Lemma B (iii)): 1/Φ_b(w) = Π_{j<N}(1 + p^{2j+1}·w′)/Φ_b(w − 2πiN) for N > 0, and 1/Φ_b(w) = 1/(Φ_b(w + 2πiM)·Π_{j<M}(1 + p^{−(2j+1)}·w′)) for N = −M < 0. Also |p| = e^{−π·sin ε/|x|} ≤ 1 and 2|N| − 1 ≤ |Im w|/π.

*Left half* (Re w < 0), w = −ρ·e^{iψ} with −(90° − ε − δ) ≤ ψ ≤ ε/2. If ψ ≤ 0 then Im w ≥ 0, N > 0, and |p^{2j+1}·w′| ≤ |w′| = e^{−ρ·cos(ψ − ε)/|x|} ≤ e^{−ρ·sin δ/|x|}. If ψ > 0 then N < 0 and |p^{−(2j+1)}·w′| ≤ exp((ρ·sin ψ·sin ε − ρ·cos(ψ − ε))/|x|) = e^{−ρ·cos ψ·cos ε/|x|} ≤ e^{−0.43ρ/|x|}. In both cases the at most ρ factors are 1 + u_j with |u_j| ≤ e^{−c_δ·ρ/|x|} < 1, ρ ≥ π, so the logarithm of their product is bounded by a constant C_δ′. The shifted point has the same e^w, Re ≤ 0 and lies in the strip, where Λ = −Li₂(−e^w)/t + O(1) (v16 Lemma F). So −Λ(w) = Li₂(−e^w)/t + O(1), and −w²/(2t) − Λ(w) = G₀(w)/t + O(1) with the principal form.

*Right half* (Re w > 0), w = r·e^{iψ}, the same range of ψ. By the inversion relation, −Λ(w) = Λ(−w) + t/24 − π²/(6t) − w²/(2t). The point −w is on the left half with Im(−w) of the sign opposite to ψ. If ψ ≤ 0: N > 0 for −w, and the factors are 1 + p^{2j+1}·e^{−w/x} with |e^{−w/x}| = e^{−r·cos(ψ − ε)/|x|} ≤ e^{−r·sin δ/|x|}. If ψ > 0: N < 0 for −w, and |p^{−(2j+1)}·e^{−w/x}| ≤ e^{−r·cos ψ·cos ε/|x|}. As before Λ(−w) = −Li₂(−e^{−w})/t + O(1), so −w²/(2t) − Λ(w) = (−w² − π²/6 − Li₂(−e^{−w}))/t + O(1) = G₀(w)/t + O(1) with the inversion form. ∎

## 2. The rates on ℓ_θ

For s on a line e^{−iθ_s}ℝ with θ_s ≤ 85°: |e^s/(1 + e^s)| ≤ c_K·e^{min(Re s, 0)} and |1/(1 + e^s)| ≤ c_K·e^{−max(Re s, 0)} with c_K = 4.3. (As Lemma P357 (3): the minimum of e^{−y·cot θ_s}·cos y is −sin θ_s·e^{−(π/2 + θ_s)·cot θ_s} ≥ −0.763, increasing in absolute value with θ_s.)

**Lemma P360 (proved).** Let 0 ≤ ε ≤ 60°, 0 < θ ≤ 45°, θ_s = θ + ε ≤ 85°, φ = θ + θ_s, r_θ = (π/2 − θ)/sin θ, B := log 2·sin θ_s, and Φ(w) := Re(i·e^{−iε}·(G₀(w) − G₀(0))). For a real number c put A_c := 2πc·cos θ_s.

1. (*Right half*, w = r·e^{−iθ}.) In the strip (r ≤ π/sin θ): Φ(w) ≤ −B·min(r, r_θ) − ½r²·sin φ. Outside: Φ(w) ≤ −r²·sin φ + π²/4. Consequently 2πc·Re(e^{−iε}w) + Φ(w) ≤ −(B − A_c)·r/4 if 0 ≤ A_c < B, and ≤ −B·r/4 if c ≤ 0.
2. (*Left half*, w = −ρ·e^{−iθ}.) In the strip: Φ(w) ≤ B·ρ − ½ρ²·sin φ. Outside: Φ(w) ≤ −½ρ²·sin φ + π²/4. Consequently 2πc·Re(e^{−iε}w) + Φ(w) ≤ −min(A_c − B, 1)·ρ if A_c > B.

Proof. Φ(0) = 0. sin φ ≥ min(sin 2θ, sin 130°) ≥ min(sin 2θ, 0.707), because 2θ ≤ φ ≤ 130°.

(1) In the strip, d/dr G₀ = (−w − λ)·e^{−iθ}, λ = log(1 + e^w), so dΦ/dr = Re(i·e^{−iθ_s}·(−w − λ)). Re(−i·r·e^{−iφ}) = −r·sin φ, and Re(−i·e^{−iθ_s}·λ) = −sin θ_s·Re λ + cos θ_s·Im λ. By the proof of Lemma P357 (1), which concerns e^w on the ray of angle −θ ≤ 0 only: Im λ ≤ 0, Re λ ≥ 0, and Re λ ≥ log 2 for r ≤ r_θ. With cos θ_s ≥ 0: dΦ/dr ≤ −B·1_{r ≤ r_θ} − r·sin φ. Integrate. Outside the strip: G₀ − G₀(0) = −w² − π²/12 − Li₂(−e^{−w}), Re(−i·e^{−iε}·w²) = −r²·sin φ, |Li₂(−e^{−w})| ≤ π²/6.

For the consequence, Re(e^{−iε}·w) = r·cos θ_s. Case c ≤ 0: in the strip the sum is ≤ −B·min(r, r_θ) ≤ −B·r/4, because r ≤ π/sin θ and r_θ·sin θ/π = (π/2 − θ)/π ≥ ¼. Case 0 ≤ A_c < B: for r ≤ r_θ the sum is ≤ −(B − A_c)·r. For r_θ ≤ r ≤ π/sin θ it is ≤ A_c·r − B·r_θ − ½r²·sin φ ≤ −(B − A_c)·r_θ + (r − r_θ)·(A_c − ½(r + r_θ)·sin φ) ≤ −(B − A_c)·r_θ, because r_θ·sin φ ≥ min(2(π/2 − θ)·cos θ, 0.707·r_θ) ≥ 0.785 > log 2 ≥ A_c; and r_θ ≥ r/4. Outside the strip, in both cases: r·sin φ ≥ (π/sin θ)·min(sin 2θ, 0.707) ≥ 3.14, A_c ≤ log 2 and π²/4 ≤ 0.56·r (r ≥ π/sin θ ≥ 4.44), so the sum is ≤ (0.70 − 3.14 + 0.56)·r ≤ −1.8·r.

(2) In the strip, d/dρ G₀ = (w + λ)·e^{−iθ}, so dΦ/dρ = Re(i·e^{−iθ_s}·(w + λ)) = −ρ·sin φ + sin θ_s·Re λ − cos θ_s·Im λ ≤ −ρ·sin φ + B, because Im λ ≥ 0 and Re λ ≤ log 2 on the left half (proof of Lemma P357 (2)). Outside: G₀ − G₀(0) = −w²/2 + π²/12 + Li₂(−e^w), Re(−i·e^{−iε}·w²/2) = −½ρ²·sin φ. For the consequence, Re(e^{−iε}·w) = −ρ·cos θ_s: in the strip the sum is ≤ −(A_c − B)·ρ; outside, ½ρ·sin φ ≥ 1.57 and π²/4 ≤ 0.56·ρ, so it is ≤ −ρ. ∎

(Check 1: on a grid of 108 admissible triples (θ, ε, a) and |w| ≤ 30, the quotient of each rate by its bound is ≤ −1.0000.)

## 3. The kernel term

**Theorem 298 (proved, given Lemmas P359, P360, v19 Lemma B (ii)).** Let η₀ > 0. There are C and x₀ > 0 such that for all 0 ≤ ε ≤ 60°, 0 < θ ≤ 45° with θ_s = θ + ε ≤ 85°, all 0 < |x| ≤ x₀ with arg x = ε, and all 0 < a ≤ 1:

- (a) if γ·sin θ_s − a·cos θ_s ≥ η₀ and (1 + a)·cos θ_s − γ·sin θ_s ≥ η₀, then | i·P·e^{−πia}·(J(a/b) − I(a/b)) − 1/(1 − 2z) | ≤ C·|x|;
- (b) if a·cos θ_s − γ·sin θ_s ≥ η₀ and γ·sin θ_s ≥ η₀, then | i·P·e^{−πia}·J(a/b) − 1/(1 − 2z) | ≤ C·|x|.

Proof. *The integrals.* J − I = −∫ f(w)·σ(w/x) dw and J = ∫ f(w)/(1 + e^{w/x}) dw over the line Λ₀ = e^{i(ε/2 − 10°)}ℝ of v12 (Lemma P345 of v256 is an identity of integrands).

*Turning to ℓ_θ.* The kernel has its poles at w = iπ(2k + 1)·x, on the line through 0 of direction i·e^{iε}; 1/Φ_b has its poles at w = −iπ(2n + 1) − 2πi·x·(m + ½), n, m ≥ 0, whose arguments lie in [−90°, −(90° − ε)). The sectors swept between Λ₀ and ℓ_θ are {−θ ≤ arg w ≤ ε/2 − 10°} and its negative; θ < 90° − ε, so they contain none of these poles, and they lie in S_δ of Lemma P359 with δ = 5°. On an arc |w| = R in these sectors, Lemma P359 and the quadratic parts of the bounds in the proof of Lemma P360 (with the angle ψ of the ray in place of −θ: Re(−i·e^{−iε}·w²) = R²·sin(2ψ − ε) ≤ −c₀·R² for ψ between −θ and ε/2 − 10°, where c₀ := min(sin 20°, sin φ) > 0, and half of it on the left) give |f| ≤ C·e^{(−½c₀R² + C′R)/(2π|x|)}·|e^{G₀(0)/t}|; the kernel factors are bounded there by c_K. So the arcs vanish and both integrals may be taken over ℓ_θ.

*The bound on ℓ_θ.* |P| = 2^{−1/2}·|b|^{−1}·|e^{π²/(12t)}|·|e^{t/6}| and e^{π²/(12t)}·e^{G₀(0)/t} = 1. By Lemma P359, |P·f(w)| ≤ C·|x|^{−1}·exp((2πa·Re(e^{−iε}w) + Φ(w))/(2π|x|)). With s = w/x on e^{−iθ_s}ℝ: in case (a) the kernel σ(s) contributes c_K on the right and c_K·e^{Re s} = c_K·e^{2π·Re(e^{−iε}w)/(2π|x|)} on the left; so the exponent is that of Lemma P360 with c = a on the right (A_a < B, B − A_a ≥ 2πη₀) and c = 1 + a on the left (A_{1+a} − B ≥ 2πη₀). In case (b) the kernel 1/(1 + e^s) contributes c_K·e^{−Re s} on the right and c_K on the left: c = a − 1 ≤ 0 on the right (B ≥ 2πη₀), c = a on the left (A_a − B ≥ 2πη₀). In both cases

  |P·f(w)·(kernel)| ≤ C·|x|^{−1}·e^{−η|w|/|x|} on ℓ_θ, η := min(η₀/4, 1/(2π)).

*Localization and expansion.* The part |w| ≥ |x|·(log(1/|x|))² contributes O(e^{−η(log(1/|x|))²}) = O(|x|²). For w = x·s with |s| ≤ (log(1/|x|))², w is in the strip near 0; v19 Lemma B (ii) gives e^{−w²/(2t) − Λ(w)} = e^{G₀(w)/t}·(1 + O(|x|)), and G₀(w)/t = G₀(0)/t + G₀′(0)·w/t + O(|w|²/|t|) = G₀(0)/t − iγ·s + O(|x|·|s|²), because w/t = i·s/(2π). Also a·w/x = a·s and dw = x·ds. So

  P·f(w)·dw = P·(2πb)^{−1}·x·e^{G₀(0)/t}·e^{(a − iγ)s}·(1 + O(|x|·(1 + |s|²))) ds = (e^{t/6}/(2√2·π))·e^{(a − iγ)s}·(1 + O(|x|(1 + |s|²))) ds.

The kernel times e^{(a − iγ)s} is bounded by c_K·e^{−η₀|s|} on the line (the two conditions of each case are the two half-line conditions), so the error integrates to O(|x|), and the truncation of the s-integral costs O(|x|²).

*The endpoint integrals.* On the line e^{−iθ_s}ℝ, θ_s < 90°, ∫ e^{μs}/(1 + e^s) ds = π/sin πμ for every μ in the convex set U_{θ_s} = {Re(μ·e^{−iθ_s}) > 0, Re((μ − 1)·e^{−iθ_s}) < 0} (Theorem 296, proof). Case (b): μ = a − iγ ∈ U_{θ_s} by the two conditions, so ∫ e^{(a − iγ)s}/(1 + e^s) ds = π/sin(π(a − iγ)). Case (a): μ = 1 + a − iγ ∈ U_{θ_s}, so −∫ e^{(a − iγ)s}·σ(s) ds = −π/sin(π(1 + a − iγ)) = π/sin(π(a − iγ)). In both cases the quantity is

  i·e^{−πia}·(e^{t/6}/(2√2·π))·(π/sin(π(a − iγ)) + O(|x|)) = 1/(1 − 2z) + O(|x|)

by Lemma P356 of v262 and |sin(π(a − iγ))| ≥ 1/(2√2). ∎

(Checks 2, 3, 4: the integrals on two admissible lines agree to 7·10⁻¹³. With D the left side minus 1/(1 − 2z): |D|/|x| at |x| = 1/40, 1/80 is bounded and near 2π|c₁|, and D agrees with c₁·t as a complex number, c₁ = −3z/(1 − 2z)³, with a relative distance that shrinks with |x| in all 16 cases, for example 0.045 → 0.022 at a = ½.)

## 4. F at an angle

**Corollary 132 (proved, given Theorem 298, Lemma P358 of v264 and v26 Theorem 7′).** Let 0 < ε₀ ≤ ε ≤ 60°, and let a range over a compact subset of (0, 1). Put G := −i·P·e^{−πia}·I((a−1)/b), K := i·P·e^{−πia}·I(a/b).

1. On every compact set of pairs (a, ε) with arctan(a/γ) < min(ε + 45°, 85°): F(z; q) = G·(1 + δ₁) + K·(1 + δ₃) + 1/(1 − 2z) + O(|x|), with |δ₁| ≤ 2e^{−π·sin ε/|x|} and |δ₃| ≤ 2e^{−2π(1−a)·sin ε/|x|}.
2. On every compact set of pairs with arctan(a/γ) > ε: F(z; q) = G·(1 + δ₁) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|), |δ₂| ≤ 2e^{−π·sin ε/|x|}, |p·T| = e^{−2π(1−a)·sin ε/|x|}.

In both, K = T_ker·(1 + O(t)) with T_ker = i·P·e^{−πia}·(2πb)^{−1}·(2πt·(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V_a(w₁)/t}.

Proof. Lemma P358: F = G·(1 + δ₁) + i·P·e^{−πia}·J + p·T·K·(1 + δ₂). (1) Choose θ_s with max(ε, arctan(a/γ)) < θ_s < min(ε + 45°, 85°, arctan((1 + a)/γ)) (the last is above 83.6°) and θ = θ_s − ε; Theorem 298 (a) gives i·P·e^{−πia}·J = 1/(1 − 2z) + K + O(|x|), and δ₃ = p·T·(1 + δ₂). (2) Choose ε < θ_s < arctan(a/γ), θ_s ≤ ε + 45°; Theorem 298 (b). The formula for K is v26 Theorem 7′ (0 ≤ arg x ≤ 60°). ∎

**Corollary 133 (proved, given Theorem 298 and v26 Theorem 7′).** If ε < arctan(a/γ) < min(ε + 45°, 85°), with 0 ≤ ε ≤ 60°, then K = i·P·e^{−πia}·I(a/b) = O(|x|). Consequently, for all 0 < a < 1 and 0 < ε ≤ 60° with tan ε < a/γ:

  r_k(a, ε) := −cos ε·Vol(z) + sin ε·Re(V_a(w₁) + π²/12) ≤ 0.

Proof. Both parts of Theorem 298 apply (with two values of θ), and K is their difference. |T_ker| = c(a)·|t|^{−1/2}·e^{r_k/(2π|x|)} with c(a) > 0, and K = T_ker·(1 + O(t)) is bounded, so r_k ≤ 0. If arctan(a/γ) ≥ min(ε + 45°, 85°), the first part does not apply at the angle ε itself; but r_k(a, ε)/cos ε = −Vol(z) + tan ε·Re(V_a(w₁) + π²/12) is monotone in ε, it is −Vol(z) < 0 at ε = 0, and it is ≤ 0 at every angle ε′ ≤ 60° with ε′ < arctan(a/γ) < min(ε′ + 45°, 85°); such an ε′ ≥ ε exists: ε′ := max(ε, min(60°, arctan(a/γ) − 5°)) satisfies ε′ < arctan(a/γ) ≤ arctan(1/γ) = 83.7° < min(ε′ + 45°, 85°). A function of the form −Vol + ρ·tan ε that is ≤ 0 at ε′ is ≤ 0 on [0, ε′]. So r_k(a, ε) ≤ 0. ∎

(Check 5: the maximum of r_k over a ∈ [0.01, 0.99] and tan ε < a/γ, ε ≤ 60°, on a grid of 5940 points, is −0.015. K computed as the difference of the two integrals of Theorem 298 on two lines falls from 0.30 … 10⁻⁶ at |x| = 1/20 to 0.044 … 10⁻¹² at |x| = 1/40 and equals T_ker within 0.10·|t|. Check 6: F from its series, G by quadrature on the −45° line through its saddle, i·P·e^{−πia}(J − I) on ℓ_θ and K = T_ker: |F − G − K − i·P·e^{−πia}(J − I)| ≤ 0.014·|t|·(|K| + 1) in ten cases with a from 0.05 to 0.8, ε = 30°, 45°, 60°, |x| = 1/40, 1/80.)

## 5. Open

1. **(G) The growing integral at an angle**: G = T_grow·(1 + O(t)) for 0 ≤ arg x ≤ 60° and every a (v22 Theorem 13 (b) has a small sector ε(a) only). With it, Corollary 132 becomes Observation M109 of v264 for ε ≤ 60°, and the growth law log|F| ~ max(r_g, r_k, 0)/(2π|x|) follows.
2. The angles between 60° and 90°: the estimates of Faddeev's function used here (v16 Lemma F, v19 Lemma B) stop at 60°.
3. In part (2) of Corollary 132 the term p·T·K is left as it is; that it is negligible needs Re(V_a(w₁) + π²/12) < 4π²(1 − a) + cot ε·Vol(z), which holds numerically with a wide margin (v264, the column r_d) and is not proved.
