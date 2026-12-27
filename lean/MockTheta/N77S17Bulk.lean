module

public import MockTheta.N77S9P390
public import MockTheta.N77K9GT124
import Mathlib.Tactic

/-!
# v281 Theorem 321, the bulk `r > a₁(ε)/|t|` on a sector

For `x = ρe^{iε}`, `0 < ε < 90°`, we have `t = h·z` with `h = 2πρ = |t|` and
`z = sin ε − i cos ε` (`n77_s9_z ε`), and `e^{πix} = E(z, πρ)` (`n77_s17_exp`). As in
`N74MBulk.n74_m_TD_Lam` (the ray `arctan ½`), Lemma P102 (i) of v121 (`n74_k_P102_i`, valid for
every `|z| = 1`, `Re z > 0`) gives

  `|ε^r c_r w_n p^{−rn}| ≤ h^{−2C}·exp(Λ(rh, nh; ε)/h)`              (`n77_s17_TD_Lam`)

with `Λ` of v121/v281 (`n77_s9_Lam`) and `C = C(sin ε)` decreasing in `sin ε` (`n77_s17_C_anti`).
Lemma P390 (`n77_s9_P390`: `Λ ≤ Cl₂cos ε − 0.02` for `a ≥ a₁(ε) = π/(2cos ε)`), combined with
the crude bound `Λ ≤ −(s/2)(a² − ab + b²/2) + π²/(3s)`, gives the decay
`Λ ≤ Cl₂cos ε − 0.01 − (s₀²/5000)(a² + b²)` (`n77_s17_Lam_decay`, `sin ε ≥ s₀`), hence the row
bound `|ε^r c_r a_{−r−1}| ≤ h^{−2C}·e^{(Cl₂cos ε − 0.01)/h}·q^r/(1 − q)`, `q = e^{−(s₀²/5000)h}`
(`n77_s17_row_le`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- The constant of Lemma P102 (i) as a function of `s = Re z`. -/
def n77_s17_C (s : ℝ) : ℝ :=
  4 * (10 + 1 / (1 - Real.exp (-(s * (1 / 2))))) + 4 / ((1 - Real.exp (-s)) * s) + 4

lemma n77_s17_C_eq (z : ℂ) : n74_k_C z = n77_s17_C z.re := rfl

lemma n77_s17_C_anti {s₀ s : ℝ} (hs₀ : 0 < s₀) (h : s₀ ≤ s) : n77_s17_C s ≤ n77_s17_C s₀ := by
  unfold n77_s17_C
  have e1 : Real.exp (-(s * (1 / 2))) ≤ Real.exp (-(s₀ * (1 / 2))) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(s₀ * (1 / 2))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e3 : Real.exp (-s) ≤ Real.exp (-s₀) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (-s₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have i1 : 1 / (1 - Real.exp (-(s * (1 / 2)))) ≤ 1 / (1 - Real.exp (-(s₀ * (1 / 2)))) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have i2 : 4 / ((1 - Real.exp (-s)) * s) ≤ 4 / ((1 - Real.exp (-s₀)) * s₀) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
    exact mul_le_mul (by linarith) h hs₀.le (by linarith)
  linarith

lemma n77_s17_z_re (ε : ℝ) : (n77_s9_z ε).re = Real.sin ε := rfl

lemma n77_s17_z_norm (ε : ℝ) : ‖n77_s9_z ε‖ = 1 := by
  have hsq : ‖n77_s9_z ε‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [n77_s9_z]
    nlinarith [Real.sin_sq_add_cos_sq ε]
  have := norm_nonneg (n77_s9_z ε)
  nlinarith

/-- `e^{πix} = E(z, π|x|)` with `z = sin(arg x) − i cos(arg x)`. -/
lemma n77_s17_exp (x : ℂ) : cexp (π * I * x) = n74_k_E (n77_s9_z (arg x)) (π * ‖x‖) := by
  rw [n74_k_E, n77_s9_z_eq]
  congr 1
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x]
  push_cast
  ring_nf

lemma n77_s17_qp3 (x : ℂ) (r : ℕ) :
    qPochhammer (n74_d_p x ^ 3) (n74_d_p x ^ 2) r =
      ∏ j ∈ range r, (1 + n74_k_E (n77_s9_z (arg x)) ((j + 3 / 2) * (2 * π * ‖x‖))) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n74_d_p, n77_s17_exp]
  set w := n74_k_E (n77_s9_z (arg x)) (π * ‖x‖)
  have e : (-w) ^ 3 * ((-w) ^ 2) ^ j = -(w ^ (2 * j + 3)) := by
    rw [neg_sq, ← pow_mul, show (-w) ^ 3 = -(w ^ 3) by ring, neg_mul, ← pow_add]
    congr 2; ring
  rw [e, n74_k_E_pow, sub_neg_eq_add]
  congr 2; push_cast; ring

lemma n77_s17_qp2 (x : ℂ) (n : ℕ) :
    qPochhammer (n74_d_p x ^ 2) (n74_d_p x ^ 2) n =
      ∏ j ∈ range n, (1 - n74_k_E (n77_s9_z (arg x)) ((j + 1) * (2 * π * ‖x‖))) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n74_d_p, n77_s17_exp]
  set w := n74_k_E (n77_s9_z (arg x)) (π * ‖x‖)
  have e : (-w) ^ 2 * ((-w) ^ 2) ^ j = w ^ (2 * j + 2) := by
    rw [neg_sq, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e, n74_k_E_pow]
  congr 2; push_cast; ring

lemma n77_s17_p_norm (x : ℂ) :
    ‖n74_d_p x‖ = Real.exp (-(π * ‖x‖ * Real.sin (arg x))) := by
  rw [n74_d_p, norm_neg, n77_s17_exp, n74_k_E_norm, n77_s17_z_re]

/-- `|TD(r, n)| ≤ exp(2C·log(1/h))·exp(Λ(rh, nh; ε)/h)`, `h = 2π|x| ≤ e^{−1}`, `ε = arg x`. -/
theorem n77_s17_TD_Lam {x : ℂ} (hs : 0 < Real.sin (arg x))
    (hh1 : 2 * π * ‖x‖ ≤ Real.exp (-1)) (hx0 : x ≠ 0) {ε : ℂ} (hε : ‖ε‖ = 1) (r n : ℕ) :
    ‖n74_d_TD ε (n74_d_p x) (r, n)‖ ≤
      Real.exp (2 * n77_s17_C (Real.sin (arg x)) * Real.log (1 / (2 * π * ‖x‖))) *
        Real.exp (n77_s9_Lam (r * (2 * π * ‖x‖)) (n * (2 * π * ‖x‖)) (arg x) /
          (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  set h := 2 * π * ‖x‖ with hh
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hh0 : 0 < h := by positivity
  set z := n77_s9_z (arg x) with hz
  set s := Real.sin (arg x) with hsdef
  have hz1 : ‖z‖ = 1 := n77_s17_z_norm _
  have hzre : z.re = s := rfl
  have hP := (n74_k_P102_i hz1 (by rw [hzre]; exact hs)).1 h hh0 hh1
  have h3 := ((hP (3 / 2) (by simp)).1 r).2
  have h2 := ((hP 1 (by simp)).1 n).1
  rw [n77_s17_C_eq, hzre] at h3 h2
  set C := n77_s17_C s
  set L := Real.log (1 / h)
  set Q3 := ∏ j ∈ range r, (1 + n74_k_E z ((j + 3 / 2) * h))
  set Q2 := ∏ j ∈ range n, (1 - n74_k_E z ((j + 1) * h))
  have hp1 : ‖n74_d_p x‖ < 1 := by
    rw [n77_s17_p_norm, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hQ3 : Q3 ≠ 0 := by
    have := n74_d_qp_ne hp1 (k := 3) (by norm_num) r
    rwa [n77_s17_qp3] at this
  have hQ2 : Q2 ≠ 0 := by
    have := n74_d_qp_ne hp1 (k := 2) (by norm_num) n
    rwa [n77_s17_qp2] at this
  have hQ3n : 0 < ‖Q3‖ := norm_pos_iff.2 hQ3
  have hQ2n : 0 < ‖Q2‖ := norm_pos_iff.2 hQ2
  have l3 : Real.exp (-(n74_k_g2 z (r * h) / h) - C * L) ≤ ‖Q3‖ := by
    rw [← Real.exp_log hQ3n, Real.exp_le_exp]
    have := (abs_le.1 h3).1; linarith
  have l2 : Real.exp (-(n74_k_g1 z (n * h) / h) - C * L) ≤ ‖Q2‖ := by
    rw [← Real.exp_log hQ2n, Real.exp_le_exp]
    have := (abs_le.1 h2).1; linarith
  rw [n74_d_TD, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hε, one_pow, one_mul,
    n77_s17_qp3, n77_s17_qp2, n77_s17_p_norm, ← Real.exp_nat_mul]
  rw [div_le_iff₀ (mul_pos hQ3n hQ2n)]
  have hnum : (n74_d_e r n : ℝ) * -(π * ‖x‖ * s) ≤
      -(s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h := by
    have he := n74_m_e_ge r n
    have e1 : -(s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h =
        -(π * ‖x‖ * s) * ((r : ℝ) ^ 2 - r * n + n ^ 2 / 2) := by
      rw [hh]; field_simp
    rw [e1, mul_comm]
    exact mul_le_mul_of_nonpos_left he (by have := mul_pos (mul_pos hpi hxn) hs; linarith)
  calc Real.exp ((n74_d_e r n : ℝ) * -(π * ‖x‖ * s))
      ≤ Real.exp (2 * C * L) * Real.exp (n77_s9_Lam (r * h) (n * h) (arg x) / h) *
          (Real.exp (-(n74_k_g2 z (r * h) / h) - C * L) *
            Real.exp (-(n74_k_g1 z (n * h) / h) - C * L)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        unfold n77_s9_Lam n77_s9_Lz
        rw [← hz, hzre]
        have e2 : (-(s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) +
            n74_k_g2 z (r * h) + n74_k_g1 z (n * h)) / h =
            -(s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h +
              n74_k_g2 z (r * h) / h + n74_k_g1 z (n * h) / h := by
          rw [add_div, add_div]
        rw [e2]; linarith
    _ ≤ _ := by gcongr

/-- **The decay of `Λ` beyond `a₁(ε)`**: for `6° ≤ ε < 90°`, `0 < s₀ ≤ sin ε`,
`a ≥ a₁(ε) = π/(2cos ε)` and `b ≥ 0`: `Λ(a, b; ε) ≤ Cl₂cos ε − 0.01 − (s₀²/5000)(a² + b²)`. -/
theorem n77_s17_Lam_decay {ε : ℝ} (he1 : π / 30 ≤ ε) (he2 : ε < π / 2) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hs₀s : s₀ ≤ Real.sin ε) {a b : ℝ} (ha : π / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ Cl2 (π / 3) * Real.cos ε - 0.01 - s₀ ^ 2 / 5000 * (a ^ 2 + b ^ 2) := by
  have hpi := Real.pi_pos
  have hP := n77_s9_P390 he1 he2 ha hb
  set s := Real.sin ε with hsdef
  have hs : 0 < s := hs₀.trans_le hs₀s
  have hs1 : s ≤ 1 := Real.sin_le_one ε
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, he2.le⟩
  have hCl : 0 ≤ Cl2 (π / 3) := by have := n74_d_Cl2_gt; linarith
  have hK0 : 0 ≤ Cl2 (π / 3) * Real.cos ε := mul_nonneg hCl hc
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, he2⟩
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hz : 0 < (n77_s9_z ε).re := hs
  have g1 : n74_k_g1 (n77_s9_z ε) b ≤ π ^ 2 / (6 * s) := by
    have := n74_k_g_le (η := 1) (by simp) hz hb
    rwa [← n74_k_g1_eq_gη] at this
  have g2 : n74_k_g2 (n77_s9_z ε) a ≤ π ^ 2 / (6 * s) := by
    have := n74_k_g_le (η := -1) (by simp) hz ha0
    rwa [← n74_k_g2_eq_gη] at this
  have hq : 0.19 * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
    nlinarith [sq_nonneg (0.9 * a - 5 / 9 * b), sq_nonneg b]
  set X := a ^ 2 + b ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hQ : n77_s9_Lam a b ε ≤ -(s / 2) * (0.19 * X) + π ^ 2 / (3 * s) := by
    unfold n77_s9_Lam n77_s9_Lz
    rw [n77_s17_z_re]
    have : -(s / 2) * (a ^ 2 - a * b + b ^ 2 / 2) ≤ -(s / 2) * (0.19 * X) :=
      mul_le_mul_of_nonpos_left hq (by linarith)
    have e : π ^ 2 / (3 * s) = π ^ 2 / (6 * s) + π ^ 2 / (6 * s) := by field_simp; ring
    linarith
  -- convex combination with `θ = s₀/400`
  set θ := s₀ / 400 with hθ
  have hs₀1 : s₀ ≤ 1 := hs₀s.trans hs1
  have hθ0 : 0 ≤ θ := by positivity
  have hpi2 : π ^ 2 < 9.87 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hT : θ * (π ^ 2 / (3 * s)) ≤ 0.0083 := by
    rw [hθ, show s₀ / 400 * (π ^ 2 / (3 * s)) = (s₀ / s) * π ^ 2 / 1200 by field_simp; norm_num]
    have : s₀ / s ≤ 1 := (div_le_one hs).2 hs₀s
    have : (s₀ / s) * π ^ 2 ≤ 9.87 := by nlinarith [div_nonneg hs₀.le hs.le]
    linarith
  have hD : s₀ ^ 2 / 5000 * X ≤ θ * (s / 2) * (0.19 * X) := by
    rw [hθ]
    have : s₀ * s₀ ≤ s₀ * s := mul_le_mul_of_nonneg_left hs₀s hs₀.le
    nlinarith
  have e : n77_s9_Lam a b ε = (1 - θ) * n77_s9_Lam a b ε + θ * n77_s9_Lam a b ε := by ring
  have i1 := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ 1 - θ)
  have i2 := mul_le_mul_of_nonneg_left hQ hθ0
  have i3 : 0 ≤ θ * (Cl2 (π / 3) * Real.cos ε) := mul_nonneg hθ0 hK0
  nlinarith

/-- **The row bound in the bulk**: for `6° ≤ ε = arg x < 90°`, `0 < s₀ ≤ sin ε`,
`h = 2π|x| ≤ e^{−1}` and `rh ≥ a₁(ε)`:
`|ε^r c_r a_{−r−1}| ≤ h^{−2C(s₀)}·e^{(Cl₂cos ε − 0.01)/h}·q^r/(1 − q)`, `q = e^{−(s₀²/5000)h}`. -/
theorem n77_s17_row_le {x : ℂ} (hx0 : x ≠ 0) (he1 : π / 30 ≤ arg x) (he2 : arg x < π / 2)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀s : s₀ ≤ Real.sin (arg x))
    (hh1 : 2 * π * ‖x‖ ≤ Real.exp (-1)) {ε : ℂ} (hε : ‖ε‖ = 1) {r : ℕ}
    (hr : π / (2 * Real.cos (arg x)) ≤ r * (2 * π * ‖x‖)) :
    ‖ε ^ r * n74_d_c (n74_d_p x) r * n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤
      Real.exp (2 * n77_s17_C s₀ * Real.log (1 / (2 * π * ‖x‖))) *
        Real.exp ((Cl2 (π / 3) * Real.cos (arg x) - 0.01) / (2 * π * ‖x‖)) *
        Real.exp (-(s₀ ^ 2 / 5000 * (2 * π * ‖x‖))) ^ r *
          (1 - Real.exp (-(s₀ ^ 2 / 5000 * (2 * π * ‖x‖))))⁻¹ := by
  have hpi := Real.pi_pos
  set h := 2 * π * ‖x‖ with hh
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hh0 : 0 < h := by positivity
  have hs : 0 < Real.sin (arg x) := hs₀.trans_le hs₀s
  set p := n74_d_p x
  have hp : ‖p‖ < 1 := by
    rw [n77_s17_p_norm, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hp0 : p ≠ 0 := by
    rw [← norm_pos_iff, n77_s17_p_norm]; exact Real.exp_pos _
  set γ := s₀ ^ 2 / 5000 with hγ
  have hγ0 : 0 < γ := by positivity
  set q := Real.exp (-(γ * h))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set K₀ := Cl2 (π / 3) * Real.cos (arg x)
  set E := Real.exp (2 * n77_s17_C s₀ * Real.log (1 / h)) * Real.exp ((K₀ - 0.01) / h)
  have hE : 0 ≤ E := by positivity
  have hL : 0 ≤ Real.log (1 / h) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hh0, one_mul]
    exact hh1.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hrow : HasSum (fun n : ℕ ↦ n74_d_TD ε p (r, n))
      (ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)) := by
    rw [n74_d_a]
    have := (hasSum_cω hp (p ^ ((-(r : ℤ) - 1) + 1))).mul_left (ε ^ r * n74_d_c p r)
    refine this.congr_fun fun n ↦ ?_
    exact (n74_d_TD_eq hp0 hp r n).symm
  have hg : HasSum (fun n : ℕ ↦ E * q ^ r * q ^ n) (E * q ^ r * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  refine hrow.norm_le_of_bounded hg fun n ↦ ?_
  refine (n77_s17_TD_Lam hs hh1 hx0 hε r n).trans ?_
  have hC : Real.exp (2 * n77_s17_C (Real.sin (arg x)) * Real.log (1 / h)) ≤
      Real.exp (2 * n77_s17_C s₀ * Real.log (1 / h)) := by
    rw [Real.exp_le_exp]
    have := n77_s17_C_anti hs₀ hs₀s
    nlinarith
  have hb : (0 : ℝ) ≤ n * h := by positivity
  have hLd := n77_s17_Lam_decay he1 he2 hs₀ hs₀s hr hb
  have hr2 : (r : ℝ) ≤ r ^ 2 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h0
      nlinarith
  have hn2 : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have hexp : Real.exp (n77_s9_Lam (r * h) (n * h) (arg x) / h) ≤
      Real.exp ((K₀ - 0.01) / h) * q ^ r * q ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp, div_le_iff₀ hh0]
    have e : ((K₀ - 0.01) / h + r * -(γ * h) + n * -(γ * h)) * h =
        K₀ - 0.01 - γ * (r * h ^ 2 + n * h ^ 2) := by field_simp; ring
    rw [e]
    have : r * h ^ 2 + n * h ^ 2 ≤ (r * h) ^ 2 + (n * h) ^ 2 := by
      have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
    nlinarith
  calc _ ≤ Real.exp (2 * n77_s17_C s₀ * Real.log (1 / h)) *
        (Real.exp ((K₀ - 0.01) / h) * q ^ r * q ^ n) := by gcongr
    _ = E * q ^ r * q ^ n := by ring

end MockTheta.N77
