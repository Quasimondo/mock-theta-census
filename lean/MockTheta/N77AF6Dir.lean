module

public import MockTheta.N77AF6Ball
import Mathlib.Tactic

/-!
# v290 Lemma P414: one direction from its certificates, and the reduction to two directions

* `n77_af6_tailOK`: for `|λ| ≥ λ_T` the quadratic part of `h` (exact: `h = Re(c₂)λ² + Re(c₁)λ +
  Re(c₀) ∓ Re(e^{−iφ}Li₂(e^{±iw}))/2`, `n77_af6_split_up`, `n77_af6_split_dn`) beats `κ|λ|`, the
  dilogarithm bounded by `π²/6` (`|Re(e^{−iφ}Li₂)|/2 ≤ π²/12 < 329/400`).
* `n77_af6_dir`: near-zero chain (`h″ ≥ 2κ`), two chord chains and two tails give
  `κ·min(λ², |λ|) ≤ h(λ)` for all `λ`.
* `n77_af6_reduce`: `h_φ = a·h_{φ₁} + b·h_{φ₂}` with `a, b ≥ 0`, `a + b ≥ 1` for
  `φ ∈ [φ₁, φ₂]`, `0 < φ₂ − φ₁ < π` (v228 Lemma P293), so the two endpoints suffice.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N69 MockTheta.N76 MockTheta.N52 QSeries.Ball QSeries.Ball.CBall

/-! ### The quadratic part of `h` -/

/-- The coefficient balls above the axis (`λ ≥ 0`). -/
def n77_af6_c2RB (P : n77_af6_Par) : CBall := mulH P.em (divInt (mulH P.e P.e) 2)

def n77_af6_c1RB (P : n77_af6_Par) : CBall :=
  mulH P.em (mulH P.e (add (add P.x0 (neg (divInt piB 2))) (neg P.mB)))

def n77_af6_c0RB (P : n77_af6_Par) : CBall :=
  mulH P.em (add (add P.F0 (divInt (mulH (add P.x0 (neg (divInt piB 2)))
    (add P.x0 (neg (divInt piB 2)))) 2)) (neg (mulH P.mB (add P.x0 (neg piB)))))

/-- The coefficient balls below the axis (`λ ≤ 0`). -/
def n77_af6_c2LB (P : n77_af6_Par) : CBall := mulH P.em (divInt (mulH P.e P.e) 4)

def n77_af6_c1LB (P : n77_af6_Par) : CBall :=
  mulH P.em (mulH P.e (add (add (add P.x0 (neg (divInt piB 2))) (neg P.mB))
    (neg (divInt (add P.x0 (neg piB)) 2))))

def n77_af6_c0LB (P : n77_af6_Par) : CBall :=
  mulH P.em (add (add (add P.F0 (divInt (mulH (add P.x0 (neg (divInt piB 2)))
    (add P.x0 (neg (divInt piB 2)))) 2)) (neg (mulH P.mB (add P.x0 (neg piB)))))
    (add (divInt (mul piB piB) 12) (neg (divInt (mulH (add P.x0 (neg piB))
      (add P.x0 (neg piB))) 4))))

/-- The tail check: `A ≥ 0`, `λ_T = T/D ≥ 1`, `2Aλ_T + B ≥ κ`, `Aλ_T² + Bλ_T + C ≥ κλ_T + 329/400`
with `A, B, C` the lower ends of the real parts of the balls. -/
def n77_af6_tailOK (c2 c1 c0 : CBall) (T D kn kd : ℤ) : Bool :=
  decide (0 ≤ c2.re - c2.rad) && decide (D ≤ T) &&
    decide (S * kn * D ≤ kd * (2 * (c2.re - c2.rad) * T + (c1.re - c1.rad) * D)) &&
    decide (329 * kd * S * D * D + 400 * S * kn * T * D ≤
      400 * kd * ((c2.re - c2.rad) * T * T + (c1.re - c1.rad) * T * D + (c0.re - c0.rad) * D * D))

section tail

variable {m x₀ θ φ : ℝ} {P : n77_af6_Par}

lemma n77_af6_tail_real {A B C κ t μ c : ℝ} (hA : 0 ≤ A) (h1 : κ ≤ 2 * A * t + B)
    (h2 : κ * t + c ≤ A * t ^ 2 + B * t + C) (hμ : t ≤ μ) :
    κ * μ + c ≤ A * μ ^ 2 + B * μ + C := by
  nlinarith [mul_nonneg (sub_nonneg.2 hμ) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg hA (sub_nonneg.2 hμ)) (sub_nonneg.2 hμ)]

lemma n77_af6_pi2 : π ^ 2 / 12 ≤ 329 / 400 := by
  have h1 := Real.pi_lt_d4
  have h0 := Real.pi_pos
  nlinarith

/-- `|Re(e^{−iφ}ℓ)|/2 ≤ π²/12` for `‖ℓ‖ ≤ π²/6`. -/
lemma n77_af6_rem {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ π ^ 2 / 6) :
    |(cexp (-(φ * I)) * ℓ).re| / 2 ≤ 329 / 400 := by
  have h := Complex.abs_re_le_norm (cexp (-(φ * I)) * ℓ)
  have hn : ‖cexp (-(φ * I)) * ℓ‖ = ‖ℓ‖ := by
    rw [norm_mul, show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  linarith [n77_af6_pi2]

/-- The tail check gives the real inequality. -/
lemma n77_af6_tailOK_real {c2 c1 c0 : CBall} {T D kn kd : ℤ} (hD : 0 < D) (hkd : 0 < kd)
    (h : n77_af6_tailOK c2 c1 c0 T D kn kd = true) {a2 a1 a0 μ : ℝ}
    (h2 : ((c2.re - c2.rad : ℤ) : ℝ) / S ≤ a2) (h1 : ((c1.re - c1.rad : ℤ) : ℝ) / S ≤ a1)
    (h0 : ((c0.re - c0.rad : ℤ) : ℝ) / S ≤ a0) (hμ : (T : ℝ) / D ≤ μ) :
    1 ≤ μ ∧ (kn : ℝ) / kd * μ + 329 / 400 ≤ a2 * μ ^ 2 + a1 * μ + a0 := by
  simp only [n77_af6_tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hA, hT⟩, hi⟩, hii⟩ := h
  have hS := S_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hkd' : (0 : ℝ) < kd := by exact_mod_cast hkd
  set A : ℤ := c2.re - c2.rad
  set B : ℤ := c1.re - c1.rad
  set C : ℤ := c0.re - c0.rad
  have hT' : (1 : ℝ) ≤ T / D := by rw [le_div_iff₀ hD', one_mul]; exact_mod_cast hT
  have hA' : (0 : ℝ) ≤ (A : ℝ) / S := div_nonneg (by exact_mod_cast hA) hS.le
  have hi' : ((S * kn * D : ℤ) : ℝ) ≤ ((kd * (2 * A * T + B * D) : ℤ) : ℝ) := by exact_mod_cast hi
  have hii' : ((329 * kd * S * D * D + 400 * S * kn * T * D : ℤ) : ℝ) ≤
      ((400 * kd * (A * T * T + B * T * D + C * D * D) : ℤ) : ℝ) := by exact_mod_cast hii
  push_cast at hi' hii'
  have r1 : (kn : ℝ) / kd ≤ 2 * ((A : ℝ) / S) * (T / D) + (B : ℝ) / S := by
    rw [div_le_iff₀ hkd']
    have e : (2 * ((A : ℝ) / S) * (T / D) + (B : ℝ) / S) * kd =
        kd * (2 * A * T + B * D) / (S * D) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have r2 : (kn : ℝ) / kd * (T / D) + 329 / 400 ≤
      (A : ℝ) / S * (T / D) ^ 2 + (B : ℝ) / S * (T / D) + (C : ℝ) / S := by
    have e1 : (kn : ℝ) / kd * (T / D) + 329 / 400 =
        (329 * kd * S * D * D + 400 * S * kn * T * D) / (400 * kd * S * D * D) := by
      field_simp; try ring
    have e2 : (A : ℝ) / S * (T / D) ^ 2 + (B : ℝ) / S * (T / D) + (C : ℝ) / S =
        400 * kd * (A * T * T + B * T * D + C * D * D) / (400 * kd * S * D * D) := by
      field_simp; try ring
    rw [e1, e2]
    gcongr
  have hμ0 : 0 ≤ μ := by linarith
  have key := n77_af6_tail_real hA' r1 r2 hμ
  refine ⟨hT'.trans hμ, key.trans ?_⟩
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg μ)
  have := mul_le_mul_of_nonneg_right h1 hμ0
  linarith

/-- Above the axis: `e^{−iφ}(F(x₀) − F(w)) = c₂λ² + c₁λ + c₀ − e^{−iφ}L(w)/2`. -/
lemma n77_af6_split_up (l : ℝ) : cexp (-(φ * I)) * (n77_af6_F m x₀ - n77_af6_F m
    (n77_af6_w x₀ θ l)) = cexp (-(φ * I)) * cexp (θ * I) ^ 2 / 2 * (l : ℂ) ^ 2 +
    cexp (-(φ * I)) * (cexp (θ * I) * (x₀ - π / 2 - m)) * l + cexp (-(φ * I)) *
    (n77_af6_F m x₀ + (x₀ - π / 2) ^ 2 / 2 - m * (x₀ - π)) -
    cexp (-(φ * I)) * n69_f_L (n77_af6_w x₀ θ l) / 2 := by
  simp only [n77_af6_F, n77_af6_w]
  ring

/-- Below the axis, with `L = −ℓ − π²/6 + (w − π)²/2`. -/
lemma n77_af6_split_dn (l : ℝ) {ℓ : ℂ}
    (hL : n69_f_L (n77_af6_w x₀ θ l) = -ℓ - π ^ 2 / 6 + (n77_af6_w x₀ θ l - π) ^ 2 / 2) :
    cexp (-(φ * I)) * (n77_af6_F m x₀ - n77_af6_F m (n77_af6_w x₀ θ l)) =
    cexp (-(φ * I)) * cexp (θ * I) ^ 2 / 4 * (l : ℂ) ^ 2 +
    cexp (-(φ * I)) * (cexp (θ * I) * (x₀ - π / 2 - m - (x₀ - π) / 2)) * l +
    cexp (-(φ * I)) * (n77_af6_F m x₀ + (x₀ - π / 2) ^ 2 / 2 - m * (x₀ - π) + π ^ 2 / 12 -
      (x₀ - π) ^ 2 / 4) + cexp (-(φ * I)) * ℓ / 2 := by
  have e : n77_af6_F m (n77_af6_w x₀ θ l) =
      -(n77_af6_w x₀ θ l - π / 2) ^ 2 / 2 + n69_f_L (n77_af6_w x₀ θ l) / 2 +
        m * (n77_af6_w x₀ θ l - π) := rfl
  rw [e, hL]
  simp only [n77_af6_F, n77_af6_w]
  ring

lemma n77_af6_re_lin (c : ℂ) (l : ℝ) : (c * (l : ℂ)).re = c.re * l := by simp
lemma n77_af6_re_sq (c : ℂ) (l : ℝ) : (c * (l : ℂ) ^ 2).re = c.re * l ^ 2 := by
  rw [← ofReal_pow, re_mul_ofReal]

/-- The right tail. -/
lemma n77_af6_tailR_sound (hs : 0 < Real.sin θ) (hP : n77_af6_ParOK m x₀ θ φ P) {T D kn kd : ℤ}
    (hD : 0 < D) (hkd : 0 < kd)
    (h : n77_af6_tailOK (n77_af6_c2RB P) (n77_af6_c1RB P) (n77_af6_c0RB P) T D kn kd = true)
    {l : ℝ} (hl : (T : ℝ) / D ≤ l) : (kn : ℝ) / kd * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ l := by
  obtain ⟨hm, hx, hF, he, hem⟩ := hP
  have hu := mem_add hx (mem_neg (n77_af6_mem_pidiv 2 (by norm_num)))
  have m2 : Mem (cexp (-(φ * I)) * cexp (θ * I) ^ 2 / 2) (n77_af6_c2RB P) := by
    unfold n77_af6_c2RB
    have := mem_mulH hem (mem_divInt (mem_mulH he he) (d := 2) (by norm_num))
    convert this using 1; push_cast; ring
  have m1 : Mem (cexp (-(φ * I)) * (cexp (θ * I) * (x₀ - π / 2 - m))) (n77_af6_c1RB P) := by
    unfold n77_af6_c1RB
    have := mem_mulH hem (mem_mulH he (mem_add hu (mem_neg hm)))
    convert this using 1; push_cast; ring
  have m0 : Mem (cexp (-(φ * I)) * (n77_af6_F m x₀ + (x₀ - π / 2) ^ 2 / 2 - m * (x₀ - π)))
      (n77_af6_c0RB P) := by
    unfold n77_af6_c0RB
    have := mem_mulH hem (mem_add (mem_add hF (mem_divInt (mem_mulH hu hu) (d := 2)
      (by norm_num))) (mem_neg (mem_mulH hm (mem_add hx (mem_neg mem_pi)))))
    convert this using 1; push_cast; ring
  obtain ⟨h1, key⟩ := n77_af6_tailOK_real hD hkd h (n76_gp_re_ge m2) (n76_gp_re_ge m1)
    (n76_gp_re_ge m0) hl
  have hl0 : 0 ≤ l := by linarith
  have hmin : min (l ^ 2) |l| = l := by
    rw [abs_of_nonneg hl0]; exact min_eq_right (by nlinarith)
  rw [hmin]
  have him : 0 ≤ (n77_af6_w x₀ θ l).im := by rw [n77_af6_w_im]; positivity
  have hL : n69_f_L (n77_af6_w x₀ θ l) = V210.Li2 (cexp (I * n77_af6_w x₀ θ l)) := by
    simp only [n69_f_L, him, ↓reduceIte]
  have hn : ‖cexp (I * n77_af6_w x₀ θ l)‖ ≤ 1 := by
    rw [n69_f_norm_eI]; exact Real.exp_le_one_iff.2 (by linarith)
  have hr := n77_af6_rem (φ := φ) (N46.n46_norm_Li2_le hn)
  unfold n77_af6_h
  rw [n77_af6_split_up, hL]
  have hd : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z ↦ by simp
  simp only [sub_re, add_re, n77_af6_re_lin, n77_af6_re_sq, hd] at key ⊢
  have := le_abs_self (cexp (-(φ * I)) * V210.Li2 (cexp (I * n77_af6_w x₀ θ l))).re
  linarith

/-- The left tail. -/
lemma n77_af6_tailL_sound (hs : 0 < Real.sin θ) (hP : n77_af6_ParOK m x₀ θ φ P) {T D kn kd : ℤ}
    (hD : 0 < D) (hkd : 0 < kd)
    (h : n77_af6_tailOK (n77_af6_c2LB P) (neg (n77_af6_c1LB P)) (n77_af6_c0LB P) T D kn kd = true)
    {l : ℝ} (hl : l ≤ -((T : ℝ) / D)) :
    (kn : ℝ) / kd * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ l := by
  obtain ⟨hm, hx, hF, he, hem⟩ := hP
  have hu := mem_add hx (mem_neg (n77_af6_mem_pidiv 2 (by norm_num)))
  have hv := mem_add hx (mem_neg mem_pi)
  have m2 : Mem (cexp (-(φ * I)) * cexp (θ * I) ^ 2 / 4) (n77_af6_c2LB P) := by
    unfold n77_af6_c2LB
    have := mem_mulH hem (mem_divInt (mem_mulH he he) (d := 4) (by norm_num))
    convert this using 1; push_cast; ring
  have m1 : Mem (-(cexp (-(φ * I)) * (cexp (θ * I) * (x₀ - π / 2 - m - (x₀ - π) / 2))))
      (neg (n77_af6_c1LB P)) := by
    unfold n77_af6_c1LB
    have := mem_neg (mem_mulH hem (mem_mulH he (mem_add (mem_add hu (mem_neg hm))
      (mem_neg (mem_divInt hv (d := 2) (by norm_num))))))
    convert this using 1; push_cast; ring
  have m0 : Mem (cexp (-(φ * I)) * (n77_af6_F m x₀ + (x₀ - π / 2) ^ 2 / 2 - m * (x₀ - π) +
      π ^ 2 / 12 - (x₀ - π) ^ 2 / 4)) (n77_af6_c0LB P) := by
    unfold n77_af6_c0LB
    have := mem_mulH hem (mem_add (mem_add (mem_add hF (mem_divInt (mem_mulH hu hu) (d := 2)
      (by norm_num))) (mem_neg (mem_mulH hm hv))) (mem_add (mem_divInt (mem_mul mem_pi mem_pi)
      (d := 12) (by norm_num)) (mem_neg (mem_divInt (mem_mulH hv hv) (d := 4) (by norm_num)))))
    convert this using 1; push_cast; ring
  have hμ : (T : ℝ) / D ≤ -l := by linarith
  obtain ⟨h1, key⟩ := n77_af6_tailOK_real hD hkd h (n76_gp_re_ge m2) (n76_gp_re_ge m1)
    (n76_gp_re_ge m0) hμ
  have hl0 : l < 0 := by linarith
  have hmin : min (l ^ 2) |l| = -l := by
    rw [abs_of_neg hl0]; exact min_eq_right (by nlinarith)
  rw [hmin]
  have him : (n77_af6_w x₀ θ l).im < 0 := n77_af6_neg_im hs hl0
  have hL : n69_f_L (n77_af6_w x₀ θ l) = -V210.Li2 (cexp (-(I * n77_af6_w x₀ θ l))) -
      π ^ 2 / 6 + (n77_af6_w x₀ θ l - π) ^ 2 / 2 := by
    simp only [n69_f_L, not_le.2 him, ↓reduceIte]
  have hn : ‖cexp (-(I * n77_af6_w x₀ θ l))‖ ≤ 1 := by
    rw [n69_f_norm_emI]; exact Real.exp_le_one_iff.2 him.le
  have hr := n77_af6_rem (φ := φ) (N46.n46_norm_Li2_le hn)
  unfold n77_af6_h
  rw [n77_af6_split_dn l hL]
  have hd : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z ↦ by simp
  simp only [add_re, n77_af6_re_lin, n77_af6_re_sq, neg_re, hd] at key ⊢
  have := neg_abs_le (cexp (-(φ * I)) * V210.Li2 (cexp (-(I * n77_af6_w x₀ θ l)))).re
  nlinarith

end tail

/-! ### One direction -/

/-- **One direction**: the certificates give `κ·min(λ², |λ|) ≤ h(λ)` for all real `λ`. -/
theorem n77_af6_dir {m x₀ θ φ : ℝ} {P : n77_af6_Par} (hx : |x₀ - π| < π)
    (hs : 0 < Real.sin θ) (hP : n77_af6_ParOK m x₀ θ φ P) (hdF : n77_af6_dF m x₀ = 0)
    {D kn kd : ℤ} (hD : 0 < D) (hkd : 0 < kd) (hkn : 0 ≤ kn)
    {z0 T T' ρ0 ρ1 : ℤ} {N0 N1 : ℕ} {Z : List ℤ} {R Lt : List (ℤ × ℤ × ℕ)}
    (hz0 : 0 < z0) (hz : n77_af6_chain2 P D kn kd (-z0) Z = true) (hzl : n77_af6_last2 (-z0) Z = z0)
    (hr : n77_af6_startC P D kn kd z0 ρ0 N0 R = true) (hrl : n77_af6_lastC z0 R = T)
    (hl : n77_af6_startC P D kn kd (-T') ρ1 N1 Lt = true) (hll : n77_af6_lastC (-T') Lt = -z0)
    (htr : n77_af6_tailOK (n77_af6_c2RB P) (n77_af6_c1RB P) (n77_af6_c0RB P) T D kn kd = true)
    (htl : n77_af6_tailOK (n77_af6_c2LB P) (neg (n77_af6_c1LB P)) (n77_af6_c0LB P) T' D kn kd =
      true) (l : ℝ) : (kn : ℝ) / kd * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ l := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hκ : (0 : ℝ) ≤ (kn : ℝ) / kd := div_nonneg (by exact_mod_cast hkn) (by exact_mod_cast hkd.le)
  rcases le_or_gt |l| ((z0 : ℝ) / D) with hl0 | hl0
  · -- near zero
    have hnear : ∀ x : ℝ, |x| ≤ (z0 : ℝ) / D → 2 * ((kn : ℝ) / kd) ≤ n77_af6_H2 x₀ θ φ x := by
      intro x hx'
      cases Z with
      | nil => simp only [n77_af6_last2] at hzl; omega
      | cons b t =>
        refine n77_af6_chain2_sound hP hD hkd t (-z0) b hz x ?_ ?_
        · rw [abs_le] at hx'; push_cast; rw [neg_div]; linarith [hx'.1]
        · rw [hzl]; rw [abs_le] at hx'; linarith [hx'.2]
    have hq := n76_gp_quad (n77_af6_hasDerivAt_h (m := m) (φ := φ) hx hs)
      (n77_af6_hasDerivAt_dh (m := m) (φ := φ) hx hs) n77_af6_h_zero (n77_af6_dh_zero hdF)
      hnear hl0
    have : min (l ^ 2) |l| ≤ l ^ 2 := min_le_left _ _
    nlinarith
  rcases le_or_gt 0 l with hpos | hneg
  · rw [abs_of_nonneg hpos] at hl0
    rcases le_or_gt l ((T : ℝ) / D) with hlT | hlT
    · unfold n77_af6_startC at hr
      split at hr
      · next ya hya =>
        cases R with
        | nil => simp only [n77_af6_lastC] at hrl; subst hrl; linarith
        | cons p t =>
          obtain ⟨b, ρ, N⟩ := p
          exact n77_af6_chainC_sound hx hs hP hD hkd hkn t z0 ya ρ0 N0 b ρ N hya hr l hl0.le
            (by rw [hrl]; exact hlT)
      · cases hr
    · exact n77_af6_tailR_sound hs hP hD hkd htr hlT.le
  · rw [abs_of_neg hneg] at hl0
    rcases le_or_gt (-((T' : ℝ) / D)) l with hlT | hlT
    · unfold n77_af6_startC at hl
      split at hl
      · next ya hya =>
        cases Lt with
        | nil => simp only [n77_af6_lastC] at hll
                 have : T' = z0 := by omega
                 subst this; push_cast at hlT; linarith
        | cons p t =>
          obtain ⟨b, ρ, N⟩ := p
          exact n77_af6_chainC_sound hx hs hP hD hkd hkn t (-T') ya ρ1 N1 b ρ N hya hl l
            (by push_cast; rw [neg_div]; exact hlT) (by rw [hll]; push_cast; rw [neg_div]; linarith)
      · cases hl
    · exact n77_af6_tailL_sound hs hP hD hkd htl hlT.le

/-! ### The reduction to the two ends -/

lemma n77_af6_h_cs (m x₀ θ φ l : ℝ) : n77_af6_h m x₀ θ φ l =
    Real.cos φ * (n77_af6_F m x₀ - n77_af6_F m (n77_af6_w x₀ θ l)).re +
    Real.sin φ * (n77_af6_F m x₀ - n77_af6_F m (n77_af6_w x₀ θ l)).im := by
  rw [n77_af6_h, show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- **The reduction**: bounds at `φ₁` and `φ₂` give the bound on `[φ₁, φ₂]`, `φ₂ − φ₁ < π`. -/
theorem n77_af6_reduce {m x₀ θ φ₁ φ₂ κ : ℝ} (h12 : φ₁ < φ₂) (h12' : φ₂ - φ₁ < π) (hκ : 0 ≤ κ)
    (h1 : ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ₁ l)
    (h2 : ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ₂ l) {φ : ℝ} (hφ : φ ∈ Icc φ₁ φ₂)
    (l : ℝ) : κ * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ l := by
  obtain ⟨hp1, hp2⟩ := hφ
  have hs : 0 < Real.sin (φ₂ - φ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h12'
  set a := Real.sin (φ₂ - φ) / Real.sin (φ₂ - φ₁)
  set b := Real.sin (φ - φ₁) / Real.sin (φ₂ - φ₁)
  have ha : 0 ≤ a := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    hs.le
  have hb : 0 ≤ b := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    hs.le
  have hab : 1 ≤ a + b := by
    rw [← add_div, le_div_iff₀ hs, one_mul]
    have e : Real.sin (φ₂ - φ₁) =
        Real.sin (φ₂ - φ) * Real.cos (φ - φ₁) + Real.cos (φ₂ - φ) * Real.sin (φ - φ₁) := by
      rw [← Real.sin_add]; congr 1; ring
    have s1 : 0 ≤ Real.sin (φ₂ - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have s2 : 0 ≤ Real.sin (φ - φ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [e]
    nlinarith [Real.cos_le_one (φ - φ₁), Real.cos_le_one (φ₂ - φ)]
  have hc : Real.cos φ = a * Real.cos φ₁ + b * Real.cos φ₂ := by
    simp only [a, b]
    field_simp
    simp only [Real.sin_sub]
    ring
  have hsn : Real.sin φ = a * Real.sin φ₁ + b * Real.sin φ₂ := by
    simp only [a, b]
    field_simp
    simp only [Real.sin_sub]
    ring
  have hdec : n77_af6_h m x₀ θ φ l = a * n77_af6_h m x₀ θ φ₁ l + b * n77_af6_h m x₀ θ φ₂ l := by
    rw [n77_af6_h_cs, n77_af6_h_cs, n77_af6_h_cs, hc, hsn]
    ring
  rw [hdec]
  have t1 := mul_le_mul_of_nonneg_left (h1 l) ha
  have t2 := mul_le_mul_of_nonneg_left (h2 l) hb
  have t3 : 0 ≤ (a + b - 1) * (κ * min (l ^ 2) |l|) :=
    mul_nonneg (by linarith) (mul_nonneg hκ (le_min (sq_nonneg _) (abs_nonneg _)))
  nlinarith

end MockTheta.N77
