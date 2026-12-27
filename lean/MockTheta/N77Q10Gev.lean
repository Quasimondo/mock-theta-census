module

public import MockTheta.N77Q10Blk
public import MockTheta.N77M9T307W
public import MockTheta.N77Q9As
import Mathlib.Tactic

/-!
# v276 Theorem 307 (3) on the straight blocks of v280 Lemma P387 (`|α| ≤ 88°`)

* `n77_q10_gevrey_block`: `MockTheta.N77M9T307W.n77_m9_gevrey_blockW` with pole distance
  `d = 1/20` in place of `1/4`, for contours with `π cos α ≥ 9/100` (all `|α| ≤ 88°`);
* `n77_q10_T307_of`: the Gevrey-1 bound on every block of a list of good blocks from the
  descent inequalities `n77_q10_Desc`;
* `n77_q10_desc_of`: the descent inequalities of a block from Q9's half-block statements
  `n77_q9_LRay`, `n77_q9_RRay`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N69

/-- The constants of `n77_q10_gevrey_block`. -/
def n77_q10_gAW (C κ : ℝ) : ℝ := (2 * (4 * |C| / κ)) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)

/-- **The Gevrey-1 bound on one block**, for `H_a`. -/
theorem n77_q10_gevrey_block {C κ : ℝ} (hκ : 0 < κ) (a : ℝ) {x : ℂ} {δ : ℝ}
    (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg x / 2|)
    (hα : 9 / 100 ≤ π * Real.cos (arg x / 2 - δ)) (ht : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ / 4)
    (hH : ∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) (K : ℕ) :
    ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
      n77_q10_gAW C κ * K ! * (10 / n77_m9_c1 (1 / 20) κ * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hc25, -, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set c₁ := n77_m9_c1 (1 / 20) κ
  have hxne : x ≠ 0 := slitPlane_ne_zero hx
  have hπ := Real.pi_gt_three
  have hcα : 0 < Real.cos (arg x / 2 - δ) := by
    by_contra h; push_neg at h; nlinarith
  have hα' : 1 / 20 ≤ π * |Real.cos (arg x / 2 - δ)| - c₁ := by
    rw [abs_of_pos hcα]; linarith
  have hH' : ∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ |C| * Real.exp (-(κ * |r|)) :=
    fun r ↦ (hH r).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  set N := ⌊c₁ / ‖n62_s_t x‖⌋₊
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; have := norm_pos_iff.2 hxne; positivity
  have hN : (N : ℝ) * ‖n62_s_t x‖ ≤ 1 := by
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rw [le_div_iff₀ htp] at this; linarith
  have hcond : n69_a_cond x δ N := by
    unfold n69_a_cond
    have hcg : Real.cos (arg x / 2 + δ) ≤ 1 := Real.cos_le_one _
    have hN' : (N : ℝ) * ‖n62_s_t x‖ ≤ c₁ := by
      have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
      rwa [le_div_iff₀ htp] at this
    rcases le_or_gt ((N : ℝ) - 1 / 2) 0 with h0 | h0
    · have : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤ 0 := by
        have hcg0 : 0 ≤ Real.cos (arg x / 2 + δ) := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [neg_abs_le (arg x / 2)], by linarith [le_abs_self (arg x / 2)]⟩
        have := mul_nonpos_of_nonpos_of_nonneg h0 htp.le
        exact mul_nonpos_of_nonpos_of_nonneg this hcg0
      nlinarith
    · have h1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤
          ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ :=
        mul_le_of_le_one_right (mul_nonneg h0.le htp.le) hcg
      nlinarith
  have hS := n77_m9_shiftW hx hx4 hδ hδ' hcond a
  have hz : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hζ : ‖(cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8)‖ ≤ 2 := by
    rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    have h1 : ‖n62_s_t x / 8‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]; linarith
    calc Real.exp ‖n62_s_t x / 8‖ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h1
      _ ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
  have h := n77_m9_unified hxne hz (by norm_num) (by norm_num) hκ (by norm_num) hH' ht hα' hζ
    (hS.trans (by ring)) K
  refine h.trans_eq ?_
  unfold n77_q10_gAW; ring

/-- `π cos 88° ≥ 9/100`. -/
lemma n77_q10_cos88 : 9 / 100 ≤ π * Real.cos n77_q10_A := by
  have e : Real.cos n77_q10_A = Real.sin (π / 90) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; simp only [n77_q10_A, n77_q10_hd]; push_cast; ring
  rw [e]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have h := Real.sin_gt_sub_cube (x := π / 90) (by positivity)
  have hx : π / 90 ≤ 4 / 100 := by linarith
  have := pow_le_pow_left₀ (by positivity) hx 3
  nlinarith

/-- The contour of a good block: `x` in the cut plane, `δ` admissible, `π cos α ≥ 9/100`. -/
lemma n77_q10_blk_contour {g lo hi : ℤ} (hb : n77_q10_blkOK (g, lo, hi)) {x : ℂ} (hx0 : x ≠ 0)
    (h1 : n77_q10_hd lo ≤ arg x - n77_q10_hd g) (h2 : arg x - n77_q10_hd g ≤ n77_q10_hd hi) :
    x ∈ slitPlane ∧ 0 < n77_q10_hd g - arg x / 2 ∧
      n77_q10_hd g - arg x / 2 < π / 2 - |arg x / 2| ∧
      9 / 100 ≤ π * Real.cos (arg x / 2 - (n77_q10_hd g - arg x / 2)) := by
  obtain ⟨⟨hδ, hδ'⟩, hε, hα, -, -⟩ := n77_q10_blk_geom hb h1 h2
  have h170 := n77_q10_E_lt
  have hpi := Real.pi_pos
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun h ↦ ?_, hx0⟩, hδ, by linarith, ?_⟩
  · rw [h, abs_of_pos Real.pi_pos] at hε; linarith
  · refine n77_q10_cos88.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hpi.le
    rw [← Real.cos_abs (arg x / 2 - _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [n77_q10_A_lt]) hα

/-- The conclusion of Theorem 307 (3) on the blocks `P` (half degrees) for `a ∈ S` and the
integrand `G a`: `|e^{t/8}∫_{Γ_γ} G_a − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for `0 < |t| ≤ t₀`. -/
def n77_q10_T307 (G : ℝ → ℂ → ℂ → ℂ) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) : Prop :=
  ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a ∈ S, ∀ g lo hi : ℤ, (g, lo, hi) ∈ P →
    ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t₀ → n77_q10_hd lo ≤ arg x - n77_q10_hd g →
      arg x - n77_q10_hd g ≤ n77_q10_hd hi → ∀ K : ℕ,
        ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, G a x (r * n62_s_eg x (n77_q10_hd g - arg x / 2)) *
            n62_s_eg x (n77_q10_hd g - arg x / 2)) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K

/-- The descent inequalities on the blocks `P` for `a ∈ S`, kernel constants `c₋ = c(a)`,
`c₊ = 1 − c(a)`. -/
def n77_q10_Desc (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ a ∈ S, ∀ g lo hi : ℤ, (g, lo, hi) ∈ P →
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_q10_hd g → n77_q10_hd lo ≤ β - δ →
      β - δ ≤ n77_q10_hd hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ (c a) ≤ -(κ * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_q10_hd g → n77_q10_hd lo ≤ β - δ →
      β - δ ≤ n77_q10_hd hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - c a) ≤ -(κ * ρ))

/-- **Theorem 307 (3) on the blocks** from the descent inequalities. -/
theorem n77_q10_T307_of {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {S : Set ℝ}
    {c : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hD : n77_q10_Desc P S c κ)
    (hc : ∀ a ∈ S, cexp (2 * π * I * (c a : ℂ)) = cexp (2 * π * I * a)) :
    n77_q10_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  set C := C0 * n77_m9_cK n77_q10_A
  have hpi := Real.pi_pos
  obtain ⟨hc0, -, -, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  refine ⟨n77_q10_gAW C κ, 10 / n77_m9_c1 (1 / 20) κ,
    min (n77_m9_c1 (1 / 20) κ / 4) (min (2 * π * x0) (π / 2)),
    by unfold n77_q10_gAW; positivity, by positivity, by positivity,
    fun a ha g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_q10_blk_contour (hok _ hb) hx h1 h2
  have ht0 := ht
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ / 4 := ht0.trans (min_le_left _ _)
  obtain ⟨hL, hR⟩ := hD a ha g lo hi hb
  have hH := n77_q10_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2
  have := n77_q10_gevrey_block hκ (c a) hsl hx4 hδ hδ' hα ht' hH K
  rw [hc a ha] at this
  exact this

/-- **The descent inequalities of a block** `(g, lo, hi)` from the half-block statements
`n77_q9_LRay (g/2) ((lo+g)/2) ((hi+g)/2) c₋ κ` and `n77_q9_RRay (…) c₊ κ`. -/
lemma n77_q10_desc_of {g lo hi : ℤ} {γ e0 e1 cL cR κ cm cp : ℝ} (hγ : (g : ℝ) = 2 * γ)
    (he0 : (lo : ℝ) + g = 2 * e0) (he1 : (hi : ℝ) + g = 2 * e1)
    (hL : n77_q9_LRay γ e0 e1 cL κ) (hR : n77_q9_RRay γ e0 e1 cR κ) (hm : cL ≤ cm)
    (hp : cR ≤ cp) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_q10_hd g → n77_q10_hd lo ≤ β - δ →
      β - δ ≤ n77_q10_hd hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ cm ≤ -(κ * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_q10_hd g → n77_q10_hd lo ≤ β - δ →
      β - δ ≤ n77_q10_hd hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ cp ≤ -(κ * ρ)) := by
  have hpi := Real.pi_pos
  have eg : n77_q10_hd g = γ * π / 180 := by unfold n77_q10_hd; rw [hγ]; ring
  have el : n77_q10_hd lo = e0 * π / 180 - γ * π / 180 := by
    unfold n77_q10_hd; rw [show (lo : ℝ) = 2 * e0 - g by linarith, hγ]; ring
  have eh : n77_q10_hd hi = e1 * π / 180 - γ * π / 180 := by
    unfold n77_q10_hd; rw [show (hi : ℝ) = 2 * e1 - g by linarith, hγ]; ring
  refine ⟨fun β δ _ hs h1 h2 ρ hρ ↦ ?_, fun β δ _ hs h1 h2 ρ hρ ↦ ?_⟩
  · have := hL cm (2 * β) ρ hm (by rw [el, ← eg] at h1; linarith)
      (by rw [eh, ← eg] at h2; linarith) hρ
    rwa [show 2 * β / 2 = β by ring, show γ * π / 180 - β = δ by
      rw [← eg]; linarith] at this
  · have := hR cp (2 * β) ρ hp (by rw [el, ← eg] at h1; linarith)
      (by rw [eh, ← eg] at h2; linarith) hρ
    rwa [show 2 * β / 2 = β by ring, show γ * π / 180 - β = δ by
      rw [← eg]; linarith] at this

end MockTheta.N77
