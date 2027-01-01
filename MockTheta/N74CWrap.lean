module

public import MockTheta.S195d
public import MockTheta.Z9C120
public import MockTheta.N60GT110
public import MockTheta.BlrRadialThm275
import Mathlib.Tactic

/-!
# v101 Observation M12, v109 Observation M17 and v102 Corollary 7

Three statements that are special cases of formalised theorems.

* Observation M12 of v101 (`n74_c_observationM12`): `σ*(q) = −2(q; q)∞Σ_{c,d≥1}
  q^{c(2d−1)}/(q; q)_{c+d−1}`, from Theorem 205 (b) of v195 (`MockTheta.RK.theorem205_b`).
* Observation M17 of v109 (`n74_c_observationM17`): Theorem 120 of v110 for the contour
  `C(0; π − φ, φ)`, `0 < φ < π/2 − arg b`; the poles of `Φ_b` lie above it for every such `φ`
  (`n74_c_poles_above`).
* Corollary 7 of v102 (`n74_c_corollary7`): the cone sums `P₁`, `P₃` of `k = 1` as contour
  integrals, from Theorem 110 (a) of v102 at `j = 0, −1` (`MockTheta.N60.n60_theorem110`) and the
  analytic values of `P₁`, `P₃` of the BLR `k = 1` paper (`MockTheta.BlrRadial.bld_hasSum_cone`,
  `theorem275_1`), which contain Theorem 103 of v96.
-/

@[expose] public section

open Complex Filter Topology Metric PowerSeries
open scoped Real QTheory PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.N74

/-! ### Observation M12 of v101 -/

/-- **Observation M12** (v101): `σ*(q) = −2·(q; q)∞·Σ_{c,d≥1} q^{c(2d−1)}/(q; q)_{c+d−1}`, with
`σ*(q) = −2Σ_{n≥0} q^{n+1}(q²; q²)ₙ`.

Scope: in `K[[q]]` (`q = X`), `K` a field with `2 ≠ 0`; `σ* = MockTheta.ZS.sigmaStar`; the
factor `(q; q)∞` is taken inside the double sum (`MockTheta.RK.rk_cd`, over `(c − 1, d − 1)`),
which converges in the `X`-adic topology. The proof is Theorem 205 (b) of v195; the remark of
v101 on the recipe of v100 at `σ` (a numerical observation) is not formalised.
[formalises: v101 Observation M12] -/
theorem n74_c_observationM12 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Summable (MockTheta.RK.rk_cd (K := K)) ∧
      MockTheta.ZS.sigmaStar (X : K⟦X⟧) = -2 * ∑' p, MockTheta.RK.rk_cd (K := K) p := by
  obtain ⟨h1, h2⟩ := MockTheta.RK.theorem205_b h2
  exact ⟨h1.summable, by rw [h2, h1.tsum_eq]⟩

/-! ### Observation M17 of v109 -/

section M17

open MockTheta.Z9 MockTheta.Z7

variable {x : ℂ}

/-- For `0 < φ < π/2 − arg b` every point `i(Mb + N/b)`, `M, N > 0`, lies in the open sector
`{se^{i(π−φ)} + te^{iφ} : s, t > 0}`; in particular the poles of `Φ_b` lie above
`C(0; π − φ, φ)`. -/
theorem n74_c_poles_above (hx : 0 < x.im) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2 - arg (z9_b x))
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      z9_pt x M N = 0 + s * cexp ((π - φ : ℝ) * I) + t * cexp (φ * I) := by
  obtain ⟨hp, hq⟩ := z9_b_re_im_pos hx
  obtain ⟨hβ0, hβ1⟩ := z9_arg_b hx
  set b := z9_b x with hb
  set p := b.re with hpd
  set q := b.im with hqd
  set ρ := p ^ 2 + q ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  -- `p cos φ − q sin φ = |b| cos(β + φ) > 0`
  have hpq : q * Real.sin φ < p * Real.cos φ := by
    have hcos : 0 < Real.cos (arg b + φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.cos_add] at hcos
    have e1 := norm_mul_cos_arg b
    have e2 := norm_mul_sin_arg b
    have hn : 0 < ‖b‖ := norm_pos_iff.2 (z9_b_ne_zero hx)
    have := mul_pos hn hcos
    nlinarith
  set A := M
  set B := N / ρ
  have hB : 0 < B := div_pos hN hρ0
  have hAB : |A - B| < A + B := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have hS : |(A - B) * q / Real.cos φ| < (A + B) * p / Real.sin φ := by
    rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hc]
    calc |A - B| * q / Real.cos φ < (A + B) * q / Real.cos φ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hAB hq) hc
      _ < (A + B) * p / Real.sin φ := by
          rw [div_lt_div_iff₀ hc hd]
          have : 0 < A + B := by linarith
          nlinarith [mul_lt_mul_of_pos_left hpq this]
  obtain ⟨hS1, hS2⟩ := abs_lt.1 hS
  refine ⟨((A + B) * p / Real.sin φ + (A - B) * q / Real.cos φ) / 2,
    ((A + B) * p / Real.sin φ - (A - B) * q / Real.cos φ) / 2, by linarith, by linarith, ?_⟩
  · have hb0 : b ≠ 0 := z9_b_ne_zero hx
    have hns : normSq b = ρ := by rw [normSq_apply]; ring
    apply Complex.ext
    · simp only [z9_pt, ← hb, zero_add, mul_re, I_re, I_im, add_re, add_im, ofReal_re,
        ofReal_im, div_re, div_im, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hns,
        Real.cos_pi_sub, Real.sin_pi_sub]
      field_simp
      rw [← hpd, ← hqd]
      simp only [B]
      field_simp
      ring
    · simp only [z9_pt, ← hb, zero_add, mul_re, I_re, I_im, add_re, add_im, ofReal_re,
        ofReal_im, div_re, div_im, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hns,
        Real.cos_pi_sub, Real.sin_pi_sub]
      field_simp
      rw [← hpd, ← hqd]
      simp only [B]
      field_simp
      ring

/-- **Observation M17** (v109): for `0 < φ < π/2 − arg b` and the contour `C` from
`∞·e^{i(π−φ)}` through `0` to `∞·e^{iφ}`,
`∫_C Φ_b(y)e^{−πiy²/2 + 2πiuy} dy = −ib·e^{−πic_b²/2 + 2πiuc_b}·((q)∞/(q̃)∞)·[EẼ + EÕ + OẼ − OÕ]`,
`E, O` at `iq^{1/4}e^{−2πub}` and the nome `q`, `Ẽ, Õ` at `−iq̃^{1/4}e^{−2πu/b}` and the nome `q̃`.

Scope: `Im x > 0`, `u ∈ ℂ`, `b = x^{1/2}` principal; `∫_C` as in Theorem 120 of v110
(`MockTheta.Z9.z9_IC x u 0 (π − φ) φ`, two absolutely convergent ray integrals), the right side
`MockTheta.Z7.z7_R120`. "Below the poles of `Φ_b`" is not a hypothesis: it holds for every such
`φ` (`n74_c_poles_above`). The proof is Theorem 120 of v110 (`z9_theorem120_C`); the numerical
tests of v109 are not formalised.
[formalises: v109 Observation M17] -/
theorem n74_c_observationM17 (hx : 0 < x.im) (u : ℂ) {φ : ℝ} (h0 : 0 < φ)
    (h1 : φ < π / 2 - arg (z9_b x)) :
    z9_IC x u 0 (π - φ) φ = z7_R120 x u := by
  obtain ⟨hβ0, hβ1⟩ := z9_arg_b hx
  refine z9_theorem120_C hx u (by linarith) (by linarith) h0 h1 fun m n ↦ ?_
  exact n74_c_poles_above hx h0 h1 (by positivity) (by positivity)

end M17

/-! ### Corollary 7 of v102 -/

section Cor7

open MockTheta.N60 MockTheta.BlrRadial QSeries.Analytic

variable {q : ℂ}

lemma n74_c_poch_eq_pinf (hq : ‖q‖ < 1) : qPochhammerInf q q = bld_pinf q 1 := by
  rw [qPochhammerInf_eq_tprod _ hq, bld_pinf]
  exact tprod_congr fun i ↦ by ring

/-- `u₀ = ½G₁(1; Q)`. -/
lemma n74_c_u0 (hq : ‖q‖ < 1) : n60g_u q 0 = 1 / 2 * bld_G1 1 q := by
  have hG := ((theorem275_1 hq (x := 1) (by simp)).2.1).2
  have h2 : (fun p : ℕ × ℕ ↦ q ^ (p.1 * p.2) * n60g_ip q (-(p.1 : ℤ) - p.2 - 0 - 1)) =
      fun _ ↦ 0 := by
    funext p
    simp only [n60g_ip]
    rw [if_neg (by omega), mul_zero]
  rw [n60g_u, h2, tsum_zero, sub_zero, hG, n74_c_poch_eq_pinf hq]
  have h1 : ∀ p : ℕ × ℕ, q ^ ((p.1 + 1) * (p.2 + 1)) * n60g_ip q ((p.1 : ℤ) + p.2 + 1 - 0) =
      1 ^ p.1 * q ^ ((p.1 + 1) * (p.2 + 1)) / (q; q)_(p.1 + p.2 + 1) := fun p ↦ by
    have e : ((p.1 : ℤ) + p.2 + 1 - 0) = ((p.1 + p.2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, n60g_ip, if_pos (by positivity), Int.toNat_natCast, one_pow, one_mul, div_eq_mul_inv]
  rw [tsum_congr h1]
  simp only [one_pow, one_mul, neg_zero, zpow_zero, mul_one]
  ring

/-- `u₋₁ = −½Q·(1 − G₃(1; Q))`. -/
lemma n74_c_um1 (hq : ‖q‖ < 1) : n60g_u q (-1) = -(1 / 2) * q * (1 - bld_G3 1 q) := by
  have hG := ((theorem275_1 hq (x := 1) (by simp)).2.2.1).2
  have h2 : (fun p : ℕ × ℕ ↦ q ^ (p.1 * p.2) * n60g_ip q (-(p.1 : ℤ) - p.2 - -1 - 1)) =
      fun p ↦ if p = (0, 0) then 1 else 0 := by
    funext p
    simp only [n60g_ip]
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [if_neg hp, if_neg, mul_zero]
      intro h
      apply hp
      have : p.1 = 0 ∧ p.2 = 0 := by omega
      exact Prod.ext this.1 this.2
  have h1 : ∀ p : ℕ × ℕ, q ^ ((p.1 + 1) * (p.2 + 1)) * n60g_ip q ((p.1 : ℤ) + p.2 + 1 - -1) =
      1 ^ (p.1 + 1) * q ^ ((p.1 + 1) * (p.2 + 1)) / (q; q)_(p.1 + p.2 + 2) := fun p ↦ by
    have e : ((p.1 : ℤ) + p.2 + 1 - -1) = ((p.1 + p.2 + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e, n60g_ip, if_pos (by positivity), Int.toNat_natCast, one_pow, one_mul, div_eq_mul_inv]
  rw [n60g_u, h2, tsum_ite_eq, tsum_congr h1, hG, n74_c_poch_eq_pinf hq]
  simp only [neg_neg, zpow_one]
  ring

/-- **Corollary 7** (v102): the series of negative coefficients of the Maass form of Bringmann,
Lovejoy and Rolen with `k = ℓ = 1` are
`P₁(Q) = ½(Q)∞³·(1/2πi)∮_{|t|=r} θ(t²)/(θ(t)²(t; Q)∞) dt` and
`P₃(Q) = ½(Q)∞³·(1/2πi)∮_{|t|=r} θ(t²)/(tθ(t)²(t; Q)∞) dt`.

Scope: over `ℂ`, `Q = s²` with `0 < |Q| < r < 1`, `θ(x) = (x; Q)∞(Q/x; Q)∞` (`n60g_th`);
`P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` are the formal cone sums of Theorem 103 of v96
(`MockTheta.ZS.Nminus`, series in `s`), and the statement is that their series in `s` converge
at `s` to the integrals (`HasSum`). The proof: Theorem 110 (a) of v102 at `j = 0, −1` and
`u₀ = −P₁`, `u₋₁ = −QP₃` (Theorem 103 of v96, here through the analytic values of the cone sums
`bld_hasSum_cone` and the double sums of `theorem275_1`).
[formalises: v102 Corollary 7] -/
theorem n74_c_corollary7 {s : ℂ} (hs0 : s ≠ 0) {r : ℝ} (hqr : ‖s ^ 2‖ < r) (hr : r < 1) :
    HasSum (fun m : ℕ ↦ coeff m (MockTheta.ZS.Nminus 3 1 : ℂ⟦X⟧) * s ^ m)
      (1 / 2 * qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 * ((2 * π * I)⁻¹ * ∮ t in C(0, r),
        n60g_th (s ^ 2) (t ^ 2) / (n60g_th (s ^ 2) t ^ 2 * qPochhammerInf t (s ^ 2)))) ∧
    HasSum (fun m : ℕ ↦ coeff m (MockTheta.ZS.Nminus 1 1 : ℂ⟦X⟧) * s ^ m)
      (1 / 2 * qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 * ((2 * π * I)⁻¹ * ∮ t in C(0, r),
        n60g_th (s ^ 2) (t ^ 2) / (t * n60g_th (s ^ 2) t ^ 2 * qPochhammerInf t (s ^ 2)))) := by
  set q := s ^ 2 with hqdef
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hq0 : q ≠ 0 := pow_ne_zero 2 hs0
  obtain ⟨c1, c3⟩ := bld_hasSum_cone (s := s) hq
  have T := (n60_theorem110 hq0 hq).1 r hqr hr
  refine ⟨?_, ?_⟩
  · convert c1 using 1
    rw [bld_P1an_eq hq]
    have h0 := T 0
    have e : (fun t ↦ n60g_Phi q 0 t) = fun t ↦ -(1 / 2) * qPochhammerInf q q ^ 3 *
        (n60g_th q (t ^ 2) / (n60g_th q t ^ 2 * qPochhammerInf t q)) := by
      funext t; simp only [n60g_Phi, neg_zero, zpow_zero]; ring
    rw [e, circleIntegral.integral_const_mul, n74_c_u0 hq] at h0
    linear_combination h0
  · convert c3 using 1
    rw [bld_P3an_eq hq]
    have h0 := T (-1)
    have e : (fun t ↦ n60g_Phi q (-1) t) = fun t ↦ -(1 / 2) * q * qPochhammerInf q q ^ 3 *
        (n60g_th q (t ^ 2) / (t * n60g_th q t ^ 2 * qPochhammerInf t q)) := by
      funext t; simp only [n60g_Phi, neg_neg, zpow_one, zpow_neg]; ring
    rw [e, circleIntegral.integral_const_mul, n74_c_um1 hq] at h0
    apply mul_left_cancel₀ hq0
    linear_combination h0

end Cor7

end MockTheta.N74
