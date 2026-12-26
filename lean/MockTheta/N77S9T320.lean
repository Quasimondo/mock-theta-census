module

public import MockTheta.N77R9K2
public import MockTheta.N74NP95
public import MockTheta.N74NH
import Mathlib.Tactic

/-!
# v281 Theorem 320 (2): the radial law of `G′(±1)` at `k = 2`, given part (1)

On the radius `p = −e^{−T/2}`, `T > 0` real, `G′(ε) = G(ε) − α_εℋ(ε) − β_εℋ(ε/p)` (v114 Lemma P95
(iv), `n74_n_P95_iv`), `ℋ(−1) = 0`, and v281 Theorem 318 (2a), (2b) at `k = 2`
(`n77_r9_minus_k2`, `n77_r9_plus_k2`) give the two main terms. Part (1), `|G(±1)| ≤ C T^{−1/2}`, is
taken as a hypothesis (it rests on v281 Lemma P389 (3c)); against the main terms
`4e^{π²/(12T)}` and `4√(2π/(7T)) sin(3π/7) e^{5π²/(84T)}` it is `O(T)` relatively.
-/

@[expose] public section

open Complex Filter Topology QSeries QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

/-- `g(T) = 1 + O(T)` as `T → 0⁺` (real `T`). -/
def n77_s9_OneO (g : ℝ → ℂ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T < δ → ‖g T - 1‖ ≤ C * T

lemma n77_s9_OneO_of {g : ℂ → ℂ} (hg : OnePlusO g) : n77_s9_OneO fun T ↦ g T := by
  obtain ⟨C, δ, hδ, h⟩ := hg (1 / 2) (by norm_num)
  refine ⟨C, δ, hδ, fun T hT hTδ ↦ ?_⟩
  have hn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have := h T (by exact_mod_cast hT.ne') (by rw [hn]; simp; linarith) (by rw [hn]; exact hTδ)
  rwa [hn] at this

/-- `e^{−a/T} ≤ 2T²/a²`. -/
lemma n77_s9_exp_neg_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    (Real.exp (a / T))⁻¹ ≤ 2 * T ^ 2 / a ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := a / T) (by positivity)
  rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have : (2 * T ^ 2 / a ^ 2)⁻¹ = (a / T) ^ 2 / 2 := by field_simp
  rw [this]
  have : 0 ≤ a / T := by positivity
  linarith

/-- The relative error: `‖X‖ ≤ C/√T` against `K·T^{−e}·e^{a/T}` (`e ∈ {0, 1/2}`) is `O(T)`. -/
lemma n77_s9_small {C a K T : ℝ} (ha : 0 < a) (hK : 0 < K) (hT : 0 < T) (hT1 : T ≤ 1)
    {X M : ℂ} (hX : ‖X‖ ≤ C / √T) (hM : K * Real.exp (a / T) / √T ≤ ‖M‖ ∨
      K * Real.exp (a / T) ≤ ‖M‖) :
    ‖X / M‖ ≤ max C 0 * (2 / (K * a ^ 2)) * T := by
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have hsT1 : √T ≤ 1 := by rw [Real.sqrt_le_one]; exact hT1
  have hE := n77_s9_exp_neg_le ha hT
  have hX' : ‖X‖ ≤ max C 0 / √T := hX.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsT.le)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hexp := Real.exp_pos (a / T)
  have hsq : √T ^ 2 = T := Real.sq_sqrt hT.le
  rw [norm_div]
  rcases hM with hM | hM
  · have hMp : 0 < K * Real.exp (a / T) / √T := by positivity
    calc ‖X‖ / ‖M‖ ≤ (max C 0 / √T) / (K * Real.exp (a / T) / √T) :=
          div_le_div₀ (by positivity) hX' hMp hM
      _ = max C 0 / K * (Real.exp (a / T))⁻¹ := by field_simp
      _ ≤ max C 0 / K * (2 * T ^ 2 / a ^ 2) := by gcongr
      _ ≤ max C 0 * (2 / (K * a ^ 2)) * T := by
          have : T ^ 2 ≤ T := by nlinarith
          rw [show max C 0 / K * (2 * T ^ 2 / a ^ 2) = max C 0 * (2 / (K * a ^ 2)) * T ^ 2 by
            field_simp]
          gcongr
  · have hMp : 0 < K * Real.exp (a / T) := by positivity
    calc ‖X‖ / ‖M‖ ≤ (max C 0 / √T) / (K * Real.exp (a / T)) :=
          div_le_div₀ (by positivity) hX' hMp hM
      _ = max C 0 / K * (Real.exp (a / T))⁻¹ / √T := by field_simp
      _ ≤ max C 0 / K * (2 * T ^ 2 / a ^ 2) / √T := by gcongr
      _ = max C 0 * (2 / (K * a ^ 2)) * (T * √T) := by
          field_simp
          rw [hsq]
      _ ≤ max C 0 * (2 / (K * a ^ 2)) * T := by
          gcongr; nlinarith

lemma n77_s9_norm_cexp_real (a T : ℝ) : ‖cexp ((a : ℂ) / (T : ℂ))‖ = Real.exp (a / T) := by
  rw [← Complex.ofReal_div, Complex.norm_exp_ofReal]

/-- **Theorem 320 (2), given part (1).** On the radius `p = −e^{−T/2}` (`n77_r9_pk`), if
`|G(+1)| + |G(−1)| ≤ C T^{−1/2}` for small `T > 0`, then
`G′(−1) = 4 e^{π²/(12T)}(1 + O(T))` and
`G′(+1) = −4 √(2π/(7T)) sin(3π/7) e^{5π²/(84T)}(1 + O(T))` (principal square root).
[formalises: v281 Theorem 320 (2, given part 1)] -/
theorem n77_s9_T320_2
    (h1 : ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T < δ →
      ‖n74_d_G 1 (n77_r9_pk T)‖ + ‖n74_d_G (-1) (n77_r9_pk T)‖ ≤ C / √T) :
    (∃ g : ℝ → ℂ, n77_s9_OneO g ∧ ∀ T : ℝ, 0 < T →
      n74_d_Gp (-1) (n77_r9_pk T) = 4 * cexp (π ^ 2 / (12 * T)) * g T) ∧
    (∃ g : ℝ → ℂ, n77_s9_OneO g ∧ ∀ T : ℝ, 0 < T →
      n74_d_Gp 1 (n77_r9_pk T) = -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * T)) ^ (1 / 2 : ℂ) *
        cexp (5 * π ^ 2 / (84 * T)) * g T) := by
  obtain ⟨C, δ, hδ, hG⟩ := h1
  have hpi := Real.pi_pos
  constructor
  · obtain ⟨g0, hg0, he⟩ := n77_r9_minus_k2
    obtain ⟨C0, δ0, hδ0, h0⟩ := n77_s9_OneO_of hg0
    set M : ℝ → ℂ := fun T ↦ 4 * cexp (π ^ 2 / (12 * T))
    have hM0 : ∀ T : ℝ, M T ≠ 0 := fun T ↦ mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    refine ⟨fun T ↦ g0 T + n74_d_G (-1) (n77_r9_pk T) / M T, ?_, fun T hT ↦ ?_⟩
    · refine ⟨C0 + max C 0 * (2 / (4 * (π ^ 2 / 12) ^ 2)), min (min δ δ0) 1, by positivity,
        fun T hT hTδ ↦ ?_⟩
      have hTδ1 : T < δ := hTδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hTδ2 : T < δ0 := hTδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hT1 : T ≤ 1 := hTδ.le.trans (min_le_right _ _)
      have hX : ‖n74_d_G (-1) (n77_r9_pk T)‖ ≤ C / √T :=
        le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hG T hT hTδ1)
      have hMn : 4 * Real.exp (π ^ 2 / 12 / T) ≤ ‖M T‖ := by
        simp only [M, norm_mul]
        have : (π : ℂ) ^ 2 / (12 * (T : ℂ)) = ((π ^ 2 / 12 : ℝ) : ℂ) / (T : ℂ) := by
          push_cast; ring
        rw [this, n77_s9_norm_cexp_real]; norm_num
      have hs := n77_s9_small (by positivity) (by norm_num) hT hT1 hX (Or.inr hMn)
      have e : g0 T + n74_d_G (-1) (n77_r9_pk T) / M T - 1 =
          (g0 T - 1) + n74_d_G (-1) (n77_r9_pk T) / M T := by ring
      rw [e]
      calc _ ≤ ‖g0 T - 1‖ + ‖n74_d_G (-1) (n77_r9_pk T) / M T‖ := norm_add_le _ _
        _ ≤ C0 * T + max C 0 * (2 / (4 * (π ^ 2 / 12) ^ 2)) * T := add_le_add (h0 T hT hTδ2) hs
        _ = _ := by ring
    · have hTre : 0 < (T : ℂ).re := by simpa using hT
      have hP := n74_n_P95_iv (ε := -1) (Or.inr rfl) n77_r9_pk_ne (n77_r9_pk_norm hTre)
      rw [n74_n_H_neg_one n77_r9_pk_ne (n77_r9_pk_norm hTre), mul_zero, zero_add] at hP
      have hE := he T hTre
      have : n74_d_Gp (-1) (n77_r9_pk T) =
          n74_d_G (-1) (n77_r9_pk T) + 4 * cexp (π ^ 2 / (12 * T)) * g0 T := by
        rw [← hE]; linear_combination -hP
      rw [this, mul_add, mul_div_cancel₀ _ (hM0 T)]
      ring
  · obtain ⟨g0, hg0, he⟩ := n77_r9_plus_k2
    obtain ⟨C0, δ0, hδ0, h0⟩ := n77_s9_OneO_of hg0
    set M : ℝ → ℂ := fun T ↦ -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * T)) ^ (1 / 2 : ℂ) *
      cexp (5 * π ^ 2 / (84 * T))
    have hsin : 0 < Real.sin (3 * π / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    set K : ℝ := 4 * Real.sin (3 * π / 7) * √(2 * π / 7) with hKdef
    have hK : 0 < K := by positivity
    have hMn : ∀ T : ℝ, 0 < T → K * Real.exp (5 * π ^ 2 / 84 / T) / √T ≤ ‖M T‖ := by
      intro T hT
      have hc : (2 * π / (7 * T) : ℂ) = ((2 * π / (7 * T) : ℝ) : ℂ) := by push_cast; ring
      have hr : ‖(2 * π / (7 * T) : ℂ) ^ (1 / 2 : ℂ)‖ = √(2 * π / 7) / √T := by
        rw [hc, ← Complex.ofReal_one, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div,
          ← Complex.ofReal_cpow (by positivity), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
        rw [show 2 * π / (7 * T) = 2 * π / 7 / T by ring, Real.sqrt_div' _ hT.le]
      have he5 : (5 * (π : ℂ) ^ 2 / (84 * (T : ℂ))) = ((5 * π ^ 2 / 84 : ℝ) : ℂ) / (T : ℂ) := by
        push_cast; ring
      simp only [M, norm_mul, norm_neg, hr, he5, n77_s9_norm_cexp_real, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hsin]
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num, hKdef]
      apply le_of_eq
      field_simp
    have hM0 : ∀ T : ℝ, 0 < T → M T ≠ 0 := by
      intro T hT h
      have := hMn T hT
      rw [h, norm_zero] at this
      have : 0 < K * Real.exp (5 * π ^ 2 / 84 / T) / √T := by
        have := Real.sqrt_pos.2 hT; positivity
      linarith
    refine ⟨fun T ↦ g0 T + n74_d_G 1 (n77_r9_pk T) / M T, ?_, fun T hT ↦ ?_⟩
    · refine ⟨C0 + max C 0 * (2 / (K * (5 * π ^ 2 / 84) ^ 2)), min (min δ δ0) 1, by positivity,
        fun T hT hTδ ↦ ?_⟩
      have hTδ1 : T < δ := hTδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hTδ2 : T < δ0 := hTδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hT1 : T ≤ 1 := hTδ.le.trans (min_le_right _ _)
      have hX : ‖n74_d_G 1 (n77_r9_pk T)‖ ≤ C / √T :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hG T hT hTδ1)
      have hs := n77_s9_small (by positivity) hK hT hT1 hX (Or.inl (hMn T hT))
      have e : g0 T + n74_d_G 1 (n77_r9_pk T) / M T - 1 =
          (g0 T - 1) + n74_d_G 1 (n77_r9_pk T) / M T := by ring
      rw [e]
      calc _ ≤ ‖g0 T - 1‖ + ‖n74_d_G 1 (n77_r9_pk T) / M T‖ := norm_add_le _ _
        _ ≤ C0 * T + max C 0 * (2 / (K * (5 * π ^ 2 / 84) ^ 2)) * T :=
            add_le_add (h0 T hT hTδ2) hs
        _ = _ := by ring
    · have hTre : 0 < (T : ℂ).re := by simpa using hT
      have hP := n74_n_P95_iv (ε := 1) (Or.inl rfl) n77_r9_pk_ne (n77_r9_pk_norm hTre)
      have hE := he T hTre
      have : n74_d_Gp 1 (n77_r9_pk T) = n74_d_G 1 (n77_r9_pk T) + M T * g0 T := by
        simp only [M]; rw [← hE]; linear_combination -hP
      rw [this, mul_add, mul_div_cancel₀ _ (hM0 T hT)]
      simp only [M]; ring

end MockTheta.N77
