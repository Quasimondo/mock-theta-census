module

public import MockTheta.N77M9Holo
public import MockTheta.N77M9T307P
import Mathlib.Tactic

/-!
# The patch function `F(a; ·)` of v276 Lemma P377 (3)

For a list `P` of good blocks, `n77_m9_Fp P a x = e^{t/8}∫_{Γ_γ} H_a` over the contour of some
block of `P` whose closed `ε`-interval contains `arg x` (`0` if there is none).

* `n77_m9_Fp_eq`: on every block of `P`, `F` is the integral over that block's contour (all
  admissible contours agree, `n77_m9_rotate_any`): `F` is independent of the block;
* `n77_m9_Fp_holo`: `F` is holomorphic on the union `n77_m9_Usig x₀ P` of the open blocks;
* `n77_m9_Fp_gev`: Theorem 307 (3) on the blocks transfers to `F`;
* `n77_m9_Fp_real`: at small real `x > 0`, `F = iPe^{−πia}J(a/b)`, `J = n29_FJ (π/18) x`, if a
  block of `P` contains `ε = 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N62

/-- `x` lies in the closed block `b`. -/
def n77_m9_inBlk (b : ℤ × ℤ × ℤ) (x : ℂ) : Prop :=
  n77_m9_deg b.2.1 ≤ arg x - n77_m9_deg b.1 ∧ arg x - n77_m9_deg b.1 ≤ n77_m9_deg b.2.2

open Classical in
/-- The patch function `F(a; x) = e^{t/8}∫_{Γ_γ} H_a` for a block of `P` containing `x`. -/
def n77_m9_Fp (P : List (ℤ × ℤ × ℤ)) (a : ℝ) (x : ℂ) : ℂ :=
  if h : ∃ b ∈ P, n77_m9_inBlk b x then
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a ((r : ℂ) * cexp (-(n77_m9_deg h.choose.1 * I))) *
      cexp (-(n77_m9_deg h.choose.1 * I))
  else 0

/-- The union of the open blocks of `P`, `|x| < x₀`. -/
def n77_m9_Usig (x0 : ℝ) (P : List (ℤ × ℤ × ℤ)) : Set ℂ :=
  {x | ∃ b ∈ P, x ∈ n77_m9_blkU x0 b.1 b.2.1 b.2.2}

lemma n77_m9_heg (x : ℂ) (γ : ℝ) : n62_s_eg x (γ - arg x / 2) = cexp (-(γ * I)) := by
  rw [n77_m9_eg_eq]; congr 3; push_cast; ring

/-- **Independence of the block**: on every block of `P`, `F` is the integral over its
contour. -/
theorem n77_m9_Fp_eq {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_m9_blkOK b) {g lo hi : ℤ} (hb : (g, lo, hi) ∈ P)
    {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (h1 : n77_m9_deg lo ≤ arg x - n77_m9_deg g)
    (h2 : arg x - n77_m9_deg g ≤ n77_m9_deg hi) (a : ℝ) :
    n77_m9_Fp P a x = cexp (n62_s_t x / 8) *
      ∫ r : ℝ, n77_m9_H x a ((r : ℂ) * cexp (-(n77_m9_deg g * I))) *
        cexp (-(n77_m9_deg g * I)) := by
  have hex : ∃ b ∈ P, n77_m9_inBlk b x := ⟨(g, lo, hi), hb, h1, h2⟩
  rw [n77_m9_Fp, dite_cond_eq_true (eq_true hex)]
  obtain ⟨hb', h1', h2'⟩ := hex.choose_spec
  congr 1
  obtain ⟨⟨hδ, -⟩, hε, hα, hγ, -⟩ := n77_m9_blk_geom (hok _ hb) h1 h2
  obtain ⟨⟨hδ', -⟩, -, hα', hγ', -⟩ := n77_m9_blk_geom (hok _ hb') h1' h2'
  have := n77_m9_rotate_any hC0 hΦ hx0 hxs hε hδ' hδ hα' hα hγ' hγ a
  rw [n77_m9_heg, n77_m9_heg] at this
  exact this

/-- **Holomorphy of `F`** on the union of the open blocks. -/
theorem n77_m9_Fp_holo {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_m9_blkOK b) (a : ℝ) :
    DifferentiableOn ℂ (n77_m9_Fp P a) (n77_m9_Usig x0 P) := by
  rintro x ⟨⟨g, lo, hi⟩, hb, hx⟩
  have hU := n77_m9_blkU_open x0 g lo hi
  have hD := (n77_m9_blk_holo hC0 hΦ (hok _ hb) a).differentiableAt (hU.mem_nhds hx)
  have hE : DifferentiableAt ℂ (fun y : ℂ ↦ cexp (n62_s_t y / 8)) x := by
    unfold n62_s_t; fun_prop
  refine ((hE.mul hD).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hx] with y hy
  exact n77_m9_Fp_eq hC0 hΦ hok hb (slitPlane_ne_zero hy.1) hy.2.1.le hy.2.2.1.le hy.2.2.2.le a

/-- **Theorem 307 (3) for `F`**, from Theorem 307 (3) on the blocks. -/
theorem n77_m9_Fp_gev {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_m9_blkOK b) {S : Set ℝ} {c : ℝ → ℝ}
    (hT : n77_m9_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      (∃ b ∈ P, n77_m9_inBlk b x) → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
        ‖n77_m9_Fp P (c a) x -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := hT
  refine ⟨A, B, t₀, hA, hB, ht₀, fun a ha x hx0 hxs ⟨⟨g, lo, hi⟩, hb, h1, h2⟩ ht K ↦ ?_⟩
  have := h a ha g lo hi hb x hx0 ht h1 h2 K
  rw [n77_m9_heg] at this
  rw [n77_m9_Fp_eq hC0 hΦ hok hb hx0 hxs h1 h2]
  exact this

/-- **`F = iPe^{−πia}J(a/b)` at small real `x > 0`**, if a block of `P` contains `ε = 0`. -/
theorem n77_m9_Fp_real {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_m9_blkOK b) {g lo hi : ℤ} (hb : (g, lo, hi) ∈ P)
    (hlo : lo ≤ -g) (hhi : -g ≤ hi) (a : ℝ) {x : ℝ} (hx : 0 < x) (hxs : x ≤ x0)
    (hx4 : x ≤ 1 / 4) :
    n77_m9_Fp P a x = I * n33_P x * cexp (-(π * I * a)) * n29_FJ (π / 18) x ((a : ℂ) / z9_b x) := by
  have hpi := Real.pi_pos
  have harg : arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx.le
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have l1 := n77_m9_deg_le hlo; have l2 := n77_m9_deg_le hhi
  rw [n77_m9_deg_neg] at l1 l2
  rw [n77_m9_Fp_eq hC0 hΦ hok hb hx0 (by rw [hxn]; exact hxs) (by rw [harg]; linarith)
    (by rw [harg]; linarith) a]
  obtain ⟨⟨hδ, -⟩, hε, hα, hγ, -⟩ := n77_m9_blk_geom (hok _ hb) (x := x) (by rw [harg]; linarith)
    (by rw [harg]; linarith)
  have h10 : n77_m9_deg 10 = π / 18 := by unfold n77_m9_deg; push_cast; ring
  have e10 := n77_m9_deg_pos (show (0 : ℤ) < 10 by norm_num) (by norm_num)
  have h1084 := n77_m9_deg_le (show (10 : ℤ) ≤ 84 by norm_num)
  have h1083 := n77_m9_deg_le (show (10 : ℤ) ≤ 83 by norm_num)
  have hrot := n77_m9_rotate_any hC0 hΦ hx0 (by rw [hxn]; exact hxs) hε hδ
    (δ₂ := n77_m9_deg 10) e10.1 hα
    (by rw [harg, zero_div, zero_sub, abs_neg, abs_of_pos e10.1]; exact h1084) hγ
    (by rw [harg, zero_div, zero_add, abs_of_pos e10.1]; exact h1083) a
  rw [n77_m9_heg] at hrot
  rw [hrot, h10]
  have hadm : n62_s_adm x (π / 18) := by
    refine ⟨by simpa using hx, ?_, by rw [hxn]; exact hx4, by positivity, ?_, ?_⟩
    · rw [← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hx]; linarith
    · rw [harg]; simp; linarith
    · rw [harg, zero_div, zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
  exact n77_m9_H_FJ_r hadm a

end MockTheta.N77
