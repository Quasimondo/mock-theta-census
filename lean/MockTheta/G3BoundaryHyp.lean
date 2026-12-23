module

public import MockTheta.G3BoundaryLocal
public import MockTheta.G3BoundaryMain
import Mathlib.Tactic

/-!
# The hypotheses of the main range from the local expansions (v242 §3, Step 2)

The uniform expansions `P_r e^{(r+1/2)T} = 1 + T/2 + r²T² + κT + O(r³T³ + rT² + T²)`,
`F_s = F₀ + F₁ sT + O(s²T² + T)` and `G_s = −F₀ + G₁ sT + O(s²T² + T)` for `rT, sT, T ≤ δ`, from
`P(η, 0) = ρ(mη)` (`g3_PP_t0`), `|ρ(w) − e^{−w+w²}| ≤ 16w³` and the second-order Taylor bound
`g3_taylor2` at `0`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.G3

/-- One factor `P` close to `ρ(w)(1 + κT)` gives the expansion of `P e^{w + T/2}`. -/
lemma g3_P_expand {w T E : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 4) (hT0 : 0 < T) (hT1 : T ≤ 1)
    {P κ : ℂ} (hP : ‖P - ((g3_rhoB w : ℝ) : ℂ) * (1 + κ * (T : ℂ))‖ ≤ E) :
    ‖P * ((Real.exp (w + T / 2) : ℝ) : ℂ) - 1 - (((T / 2 + w ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤
      (50 + 50 * ‖κ‖) * (w ^ 3 + w * T + T ^ 2) + 3 * E := by
  set d := g3_rhoB w - Real.exp (-w + w ^ 2)
  have hd : |d| ≤ 16 * w ^ 3 := g3_rhoB_expand hw0 (by linarith)
  set y := w ^ 2 + T / 2
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by simp only [y]; nlinarith
  have hey : Real.exp y ≤ 3 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.2 hy1
    linarith
  have hab : Real.exp y - 1 - y ≤ y ^ 2 * 3 :=
    (g3_exp_sub_one_sub_le hy0).trans (mul_le_mul_of_nonneg_left hey (sq_nonneg _))
  have hab0 : 0 ≤ Real.exp y - 1 - y := by linarith [Real.add_one_le_exp y]
  have hab1 : Real.exp y - 1 ≤ 3 * y := by
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y]
  have hwT : Real.exp (w + T / 2) ≤ 3 := by
    have h1 : w + T / 2 ≤ 1 := by linarith
    have h2 := Real.exp_one_lt_d9
    linarith [Real.exp_le_exp.2 h1]
  have hsplit : P * ((Real.exp (w + T / 2) : ℝ) : ℂ) - 1 - (((T / 2 + w ^ 2 : ℝ) : ℂ) + κ * T) =
      (((Real.exp y - 1 - y : ℝ) : ℂ) + κ * T * ((Real.exp y - 1 : ℝ) : ℂ)) +
        ((d * Real.exp (w + T / 2) : ℝ) : ℂ) * (1 + κ * T) +
        (P - ((g3_rhoB w : ℝ) : ℂ) * (1 + κ * T)) * ((Real.exp (w + T / 2) : ℝ) : ℂ) := by
    have e1 : g3_rhoB w * Real.exp (w + T / 2) = Real.exp y + d * Real.exp (w + T / 2) := by
      simp only [d, y]; rw [sub_mul, ← Real.exp_add]; ring_nf
    have e1c : ((g3_rhoB w : ℝ) : ℂ) * ((Real.exp (w + T / 2) : ℝ) : ℂ) =
        ((Real.exp y : ℝ) : ℂ) + ((d * Real.exp (w + T / 2) : ℝ) : ℂ) := by
      rw [← ofReal_mul, e1, ofReal_add]
    simp only [y] at e1c ⊢
    push_cast at e1c ⊢
    linear_combination (1 + κ * T) * e1c
  rw [hsplit]
  have hk := norm_nonneg κ
  have n1 : ‖((Real.exp y - 1 - y : ℝ) : ℂ) + κ * T * ((Real.exp y - 1 : ℝ) : ℂ)‖ ≤
      3 * y ^ 2 + ‖κ‖ * T * (3 * y) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg hab0, norm_mul, norm_mul, norm_real, norm_real,
      Real.norm_of_nonneg hT0.le, Real.norm_of_nonneg (by linarith)]
    have : ‖κ‖ * T * (Real.exp y - 1) ≤ ‖κ‖ * T * (3 * y) :=
      mul_le_mul_of_nonneg_left hab1 (by positivity)
    linarith
  have n2 : ‖((d * Real.exp (w + T / 2) : ℝ) : ℂ) * (1 + κ * T)‖ ≤ 48 * (1 + ‖κ‖) * w ^ 3 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖1 + κ * (T : ℂ)‖ ≤ 1 + ‖κ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hT0.le]
      nlinarith
    have h2 : |d| * Real.exp (w + T / 2) ≤ 16 * w ^ 3 * 3 :=
      mul_le_mul hd hwT (Real.exp_pos _).le (by positivity)
    calc _ ≤ 16 * w ^ 3 * 3 * (1 + ‖κ‖) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have n3 : ‖(P - ((g3_rhoB w : ℝ) : ℂ) * (1 + κ * T)) * ((Real.exp (w + T / 2) : ℝ) : ℂ)‖ ≤
      3 * E := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hE : 0 ≤ E := (norm_nonneg _).trans hP
    nlinarith [norm_nonneg (P - ((g3_rhoB w : ℝ) : ℂ) * (1 + κ * T))]
  have hw3 : 3 * y ^ 2 ≤ w ^ 3 + w * T + T ^ 2 := by
    simp only [y]; nlinarith [mul_nonneg hw0 hT0.le, mul_nonneg (mul_nonneg hw0 hw0) hT0.le,
      pow_nonneg hw0 3, pow_nonneg hw0 4]
  have hw4 : ‖κ‖ * T * (3 * y) ≤ ‖κ‖ * (w ^ 3 + w * T + T ^ 2) * 2 := by
    have : T * (3 * y) ≤ (w ^ 3 + w * T + T ^ 2) * 2 := by
      simp only [y]; nlinarith [mul_nonneg hw0 hT0.le, mul_nonneg (mul_nonneg hw0 hw0) hT0.le,
        pow_nonneg hw0 3]
    nlinarith
  have hw5 : w ^ 3 ≤ w ^ 3 + w * T + T ^ 2 := by nlinarith [mul_nonneg hw0 hT0.le]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hw5 (by positivity : (0 : ℝ) ≤ 48 * (1 + ‖κ‖))]

lemma g3_prod_norm_lt {η t δ : ℝ} (h1 : |η| < δ) (h2 : |t| < δ) : ‖((η, t) : ℝ × ℝ)‖ < δ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt h1 h2

lemma g3_lin2 (L : ℝ × ℝ →L[ℝ] ℂ) (η t : ℝ) :
    L (η, t) = (η : ℂ) * L (1, 0) + (t : ℂ) * L (0, 1) := by
  have : ((η, t) : ℝ × ℝ) = η • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- Second order at the origin. -/
lemma g3_taylor_origin {f : ℝ × ℝ → ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ K δ : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ η t : ℝ, |η| < δ → |t| < δ →
      ‖f (η, t) - f 0 - ((η : ℂ) * fderiv ℝ f 0 (1, 0) + (t : ℂ) * fderiv ℝ f 0 (0, 1))‖ ≤
        K * (η ^ 2 + t ^ 2) := by
  obtain ⟨K, δ, hδ, h⟩ := g3_taylor2 hf
  refine ⟨max K 0, δ, hδ, le_max_right _ _, fun η t hη ht ↦ ?_⟩
  have hx : ((η, t) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
    rw [mem_ball_zero_iff]; exact g3_prod_norm_lt hη ht
  have h0 : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ := Metric.mem_ball_self hδ
  have := (h _ hx _ h0).1
  rw [sub_zero, g3_lin2] at this
  refine this.trans ?_
  have hn : ‖((η, t) : ℝ × ℝ)‖ ^ 2 ≤ η ^ 2 + t ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |η| |t| with h' | h'
    · rw [max_eq_right h', sq_abs]; nlinarith [sq_nonneg η]
    · rw [max_eq_left h', sq_abs]; nlinarith [sq_nonneg t]
  calc K * ‖((η, t) : ℝ × ℝ)‖ ^ 2 ≤ max K 0 * ‖((η, t) : ℝ × ℝ)‖ ^ 2 := by
        gcongr; exact le_max_left _ _
    _ ≤ _ := by gcongr

lemma g3_rhoB_sub_one {w : ℝ} (hw : 0 ≤ w) : |g3_rhoB w - 1| ≤ w := by
  have hy : Real.exp (-(2 * w)) = Real.exp (-w) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [g3_rhoB, hy]
  have h1 := Real.add_one_le_exp (-w)
  have h2 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (-w)
  rw [abs_le]; constructor <;> nlinarith

/-- `P(η, t) = ρ(mη)(1 + κ′t) + O(ηt + t²)`. -/
lemma g3_PP_close {m B : ℕ} {Q₀ X₀ : ℂ} {A : ℤ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    ∃ K δ : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ η t : ℝ, 0 ≤ η → 0 ≤ t → η < δ → t < δ →
      ‖g3_PP m Q₀ X₀ A B (η, t) - ((g3_rhoB (m * η) : ℝ) : ℂ) *
        (1 + fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) * (t : ℂ))‖ ≤ K * (η * t + t ^ 2) := by
  obtain ⟨K, δ, hδ, h⟩ := g3_taylor2 (g3_PP_contDiff (m := m) (Q₀ := Q₀) (X₀ := X₀) (A := A)
    (B := B) (n := 2)).contDiffAt (x₀ := 0)
  set κ' := fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1)
  refine ⟨2 * max K 0 + m * ‖κ'‖, δ, hδ, by positivity, fun η t hη ht hηδ htδ ↦ ?_⟩
  have hx : ((η, t) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
    rw [mem_ball_zero_iff]
    exact g3_prod_norm_lt (by rwa [abs_of_nonneg hη]) (by rwa [abs_of_nonneg ht])
  have hy : ((η, 0) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
    rw [mem_ball_zero_iff]
    exact g3_prod_norm_lt (by rwa [abs_of_nonneg hη]) (by simpa using hδ)
  obtain ⟨h1, -⟩ := h _ hx _ hy
  obtain ⟨-, h2⟩ := h _ hy _ (Metric.mem_ball_self hδ)
  have e1 : ((η, t) : ℝ × ℝ) - (η, 0) = (0, t) := by ext <;> simp
  have hn1 : ‖((0, t) : ℝ × ℝ)‖ = t := by
    rw [Prod.norm_def]; simp [abs_of_nonneg ht, ht]
  have hn2 : ‖((η, 0) : ℝ × ℝ) - 0‖ = η := by
    rw [sub_zero, Prod.norm_def]; simp [abs_of_nonneg hη, hη]
  rw [e1, hn1] at h1
  rw [hn2] at h2
  have hD : ‖fderiv ℝ (g3_PP m Q₀ X₀ A B) (η, 0) (0, t) - (t : ℂ) * κ'‖ ≤ K * η * t := by
    have e : (t : ℂ) * κ' = fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, t) := by
      rw [g3_lin2]; simp [κ']
    rw [e, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hn1]; exact mul_le_mul_of_nonneg_right h2 ht
  have hP0 : g3_PP m Q₀ X₀ A B (η, 0) = ((g3_rhoB (m * η) : ℝ) : ℂ) := g3_PP_t0 hm hq hω η
  rw [hP0] at h1
  have hρ := g3_rhoB_sub_one (w := m * η) (by positivity)
  have hρc : ‖(((g3_rhoB (m * η) - 1 : ℝ)) : ℂ) * (κ' * t)‖ ≤ m * η * (‖κ'‖ * t) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_mul, norm_real, Real.norm_of_nonneg ht]
    exact mul_le_mul hρ le_rfl (by positivity) (by positivity)
  have e : g3_PP m Q₀ X₀ A B (η, t) - ((g3_rhoB (m * η) : ℝ) : ℂ) * (1 + κ' * t) =
      (g3_PP m Q₀ X₀ A B (η, t) - ((g3_rhoB (m * η) : ℝ) : ℂ) -
        fderiv ℝ (g3_PP m Q₀ X₀ A B) (η, 0) (0, t)) +
      (fderiv ℝ (g3_PP m Q₀ X₀ A B) (η, 0) (0, t) - (t : ℂ) * κ') -
      (((g3_rhoB (m * η) - 1 : ℝ)) : ℂ) * (κ' * t) := by push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 hD)) hρc).trans ?_)
  have hK : K ≤ max K 0 := le_max_left _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have a1 : K * t ^ 2 ≤ max K 0 * (η * t + t ^ 2) :=
    (mul_le_mul_of_nonneg_right hK (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hη ht]) hK0)
  have a2 : K * η * t ≤ max K 0 * (η * t + t ^ 2) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hK (mul_nonneg hη ht)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hK0)
  have a3 : (m : ℝ) * η * (‖κ'‖ * t) ≤ (m * ‖κ'‖) * (η * t + t ^ 2) := by
    have : (0 : ℝ) ≤ m * ‖κ'‖ * t ^ 2 := by positivity
    nlinarith
  nlinarith

lemma g3_S_sum_one {m : ℕ} {Q₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) : g3_Sfwd m Q₀ X₀ 1 + g3_Stail m Q₀ X₀ 1 = 0 := by
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; norm_num at hω
  have hΔ1 : g3_Δ2 m X₀ X₀⁻¹ = 1 := by
    rw [g3_Δ2, inv_pow, g3_ω_inv hω]; linear_combination -hω
  have h11 := lemmaP326_b_11 hm hq hX0 (one_ne_zero : (1 : ℂ) ≠ 0)
  simp only [mul_one, inv_one] at h11
  rw [h11.1 (by rw [hΔ1]; exact one_ne_zero), h11.2, hΔ1]; ring

/-- Taylor data for the `F` and `G` blocks in the form of `g3_main_range`. -/
lemma g3_FG_hyp {f : ℝ × ℝ → ℂ} (hf : ContDiffAt ℝ 2 f 0) {m B : ℕ} (hm : 0 < m)
    (hB : 0 < B) :
    ∃ K δ : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ (s : ℕ) (t T : ℝ), 0 < t → T = m ^ 2 * B * t → T ≤ 1 →
      s * T < δ → T < δ →
      ‖f (s * m * B * t, t) - f 0 - fderiv ℝ f 0 (1, 0) / m * ((s * T : ℝ) : ℂ)‖ ≤
        K * ((s * T) ^ 2 + T) := by
  obtain ⟨K, δ, hδ, hK, h⟩ := g3_taylor_origin hf
  set c := fderiv ℝ f 0 (0, 1)
  refine ⟨K + ‖c‖, δ, hδ, by positivity, fun s t T ht hT hT1 hsT hTδ ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hT0 : 0 < T := by rw [hT]; positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hη : (s * m * B * t : ℝ) = s * T / m := by
    rw [hT]; field_simp
  have hmB : (1 : ℝ) ≤ m ^ 2 * B := by nlinarith [mul_le_mul hm1 hm1 zero_le_one (by positivity)]
  have ht_le : t ≤ T := by rw [hT]; nlinarith
  have hη_le : s * T / m ≤ s * T := div_le_self (by positivity) hm1
  have h0 : 0 ≤ s * T / m := by positivity
  have hb := h (s * m * B * t) t (by rw [hη, abs_of_nonneg h0]; linarith)
    (by rw [abs_of_pos ht]; linarith)
  have e : f (s * m * B * t, t) - f 0 - fderiv ℝ f 0 (1, 0) / m * ((s * T : ℝ) : ℂ) =
      (f (s * m * B * t, t) - f 0 - (((s * m * B * t : ℝ) : ℂ) * fderiv ℝ f 0 (1, 0) +
        (t : ℂ) * c)) + (t : ℂ) * c := by
    rw [hη]; push_cast
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
  have h1 : (s * m * B * t) ^ 2 + t ^ 2 ≤ (s * T) ^ 2 + T := by
    rw [hη]
    have : (s * T / m) ^ 2 ≤ (s * T) ^ 2 := pow_le_pow_left₀ h0 hη_le 2
    nlinarith
  have h2 : t * ‖c‖ ≤ ‖c‖ * ((s * T) ^ 2 + T) := by nlinarith [norm_nonneg c, sq_nonneg (s * T)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hK]

/-- The local expansions in the form of the hypotheses of `g3_main_range`. -/
theorem g3_block_hyps {m B : ℕ} {Q₀ X₀ : ℂ} {A : ℤ} (hm : 0 < m) (hB : 0 < B)
    (hq : IsPrimitiveRoot Q₀ m) (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    ∃ K δ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧ 0 ≤ K ∧ K * δ ≤ 1 / 8 ∧
      ‖fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) / (m ^ 2 * B)‖ ≤ K ∧
      ‖g3_Sfwd m Q₀ X₀ 1‖ ≤ K ∧ ‖fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m‖ ≤ K ∧
      ‖fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m‖ ≤ K ∧
      ∀ (t T : ℝ), 0 < t → T = m ^ 2 * B * t → T ≤ δ →
        (∀ r : ℕ, r * T ≤ δ → ‖g3_PP m Q₀ X₀ A B (r * m * B * t, t) *
          ((Real.exp ((r + 1 / 2) * T) : ℝ) : ℂ) - 1 - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) +
            fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) / (m ^ 2 * B) * (T : ℂ))‖ ≤
          K * ((r * T) ^ 3 + r * T * T + T ^ 2)) ∧
        (∀ s : ℕ, s * T ≤ δ → ‖g3_FF m Q₀ X₀ A B (s * m * B * t, t) - g3_Sfwd m Q₀ X₀ 1 -
          fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m * ((s * T : ℝ) : ℂ)‖ ≤
            K * ((s * T) ^ 2 + T)) ∧
        (∀ s : ℕ, s * T ≤ δ → ‖g3_GG m Q₀ X₀ A B (s * m * B * t, t) + g3_Sfwd m Q₀ X₀ 1 -
          fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m * ((s * T : ℝ) : ℂ)‖ ≤
            K * ((s * T) ^ 2 + T)) := by
  set κ' := fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1)
  set κ := κ' / (m ^ 2 * B)
  set F₀ := g3_Sfwd m Q₀ X₀ 1
  set F₁ := fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m
  set G₁ := fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m
  obtain ⟨KP, δP, hδP, hKP, hP⟩ := g3_PP_close (A := A) (B := B) hm hq hω
  obtain ⟨KF, δF, hδF, hKF, hF⟩ := g3_FG_hyp (g3_FF_contDiffAt (A := A) (B := B) hq hω) hm hB
  obtain ⟨KG, δG, hδG, hKG, hG⟩ := g3_FG_hyp (g3_GG_contDiff (m := m) (Q₀ := Q₀) (X₀ := X₀)
    (A := A) (B := B)).contDiffAt hm hB
  have hF0 : g3_FF m Q₀ X₀ A B 0 = F₀ := by
    rw [← Prod.mk_zero_zero, g3_FF_t0]; simp [F₀]
  have hG0 : g3_GG m Q₀ X₀ A B 0 = -F₀ := by
    rw [← Prod.mk_zero_zero, g3_GG_t0]
    simp only [neg_zero, Real.exp_zero, ofReal_one]
    linear_combination g3_S_sum_one hm hq hω
  set K := (50 + 50 * ‖κ‖ + 3 * KP) + KF + KG + ‖F₀‖ + ‖F₁‖ + ‖G₁‖ + ‖κ‖
  have hK0 : 0 ≤ K := by positivity
  set δ := min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) / 2
  have hδ0 : 0 < δ := by positivity
  have hδP : δ < δP := by
    have : min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) ≤ δP :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    simp only [δ]; linarith
  have hδF : δ < δF := by
    have : min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) ≤ δF :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    simp only [δ]; linarith
  have hδG : δ < δG := by
    have : min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) ≤ δG :=
      (min_le_left _ _).trans (min_le_right _ _)
    simp only [δ]; linarith
  have hδ64 : δ ≤ 1 / 64 := by
    have : min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) ≤ 1 / 64 :=
      (min_le_right _ _).trans (min_le_left _ _)
    simp only [δ]; linarith
  have hδK : δ ≤ 1 / (8 * (K + 1)) := by
    have : min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) ≤ 1 / (8 * (K + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have : 0 < min (min (min δP δF) δG) (min (1 / 64) (1 / (8 * (K + 1)))) := by positivity
    simp only [δ]; linarith
  have hKδ : K * δ ≤ 1 / 8 := by
    have h1 : (K + 1) * δ ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hδK (by positivity : (0 : ℝ) ≤ K + 1)
      rwa [show (K + 1) * (1 / (8 * (K + 1))) = 1 / 8 by field_simp] at this
    nlinarith
  have nκ := norm_nonneg κ
  have nF₀ := norm_nonneg F₀
  have nF₁ := norm_nonneg F₁
  have nG₁ := norm_nonneg G₁
  have kκ : ‖κ‖ ≤ K := by simp only [K]; linarith
  have kF₀ : ‖F₀‖ ≤ K := by simp only [K]; linarith
  have kF₁ : ‖F₁‖ ≤ K := by simp only [K]; linarith
  have kG₁ : ‖G₁‖ ≤ K := by simp only [K]; linarith
  have kP : 50 + 50 * ‖κ‖ + 3 * KP ≤ K := by simp only [K]; linarith
  have kF : KF ≤ K := by simp only [K]; linarith
  have kG : KG ≤ K := by simp only [K]; linarith
  clear_value K
  refine ⟨K, δ, hδ0, hδ64, hK0, hKδ, kκ, kF₀, kF₁, kG₁,
    fun t T ht hT hTδ ↦ ⟨fun r hr ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · -- the factors `P_r`
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hT0 : 0 < T := by rw [hT]; positivity
    have hT1 : T ≤ 1 := by linarith
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have hmB : (1 : ℝ) ≤ m ^ 2 * B := by nlinarith [mul_le_mul hm1 hm1 zero_le_one (by positivity)]
    have ht_le : t ≤ T := by rw [hT]; nlinarith
    have hη : (r * m * B * t : ℝ) = r * T / m := by rw [hT]; field_simp
    have hw : (m : ℝ) * (r * m * B * t) = r * T := by rw [hT]; ring
    have hη_le : r * T / m ≤ r * T := div_le_self (by positivity) hm1
    have hb := hP (r * m * B * t) t (by rw [hη]; positivity) ht.le
      (by rw [hη]; linarith) (by linarith)
    rw [hw] at hb
    have hκt : κ' * (t : ℂ) = κ * (T : ℂ) := by
      simp only [κ]; rw [hT]; push_cast
      have : (m : ℂ) ^ 2 * B ≠ 0 := by
        have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
        have : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
        positivity
      rw [div_mul_eq_mul_div, eq_div_iff this]; ring
    rw [hκt] at hb
    have he := g3_P_expand (w := r * T) (by positivity) (by linarith) hT0 hT1 hb
    rw [show r * T + T / 2 = (r + 1 / 2) * T by ring] at he
    refine he.trans ?_
    have hηt : r * m * B * t * t + t ^ 2 ≤ r * T * T + T ^ 2 := by
      rw [hη]
      have : r * T / m * t ≤ r * T * T := mul_le_mul hη_le ht_le ht.le (by positivity)
      nlinarith [pow_le_pow_left₀ ht.le ht_le 2]
    have hX : 0 ≤ (r * T) ^ 3 + r * T * T + T ^ 2 := by positivity
    calc (50 + 50 * ‖κ‖) * ((r * T) ^ 3 + r * T * T + T ^ 2) +
          3 * (KP * (r * m * B * t * t + t ^ 2))
        ≤ (50 + 50 * ‖κ‖) * ((r * T) ^ 3 + r * T * T + T ^ 2) +
          3 * (KP * ((r * T) ^ 3 + r * T * T + T ^ 2)) := by
          have hle : r * m * B * t * t + t ^ 2 ≤ (r * T) ^ 3 + r * T * T + T ^ 2 := by
            have := pow_nonneg (mul_nonneg hr0 hT0.le) 3
            linarith
          have := mul_le_mul_of_nonneg_left hle hKP
          linarith
      _ = (50 + 50 * ‖κ‖ + 3 * KP) * ((r * T) ^ 3 + r * T * T + T ^ 2) := by ring
      _ ≤ K * ((r * T) ^ 3 + r * T * T + T ^ 2) := mul_le_mul_of_nonneg_right kP hX
  · have hb := hF s t T ht hT (by linarith) (by linarith) (by linarith)
    rw [hF0] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right kF
      (add_nonneg (sq_nonneg _) (by rw [hT]; positivity)))
  · have hb := hG s t T ht hT (by linarith) (by linarith) (by linarith)
    rw [hG0, sub_neg_eq_add] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right kG
      (add_nonneg (sq_nonneg _) (by rw [hT]; positivity)))

end MockTheta.G3
