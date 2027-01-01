module

public import MockTheta.N77AA3Line
public import MockTheta.N77AA1P399a
import Mathlib.Tactic

/-!
# v284 Theorem 327: the three-integral decomposition and the side lines

* `n77_aa3_decomp`: `B(z; ζe^{−t}) = I₀ + I₊ + I₋` with `I₀` on `Im x = y₀/T` (any
  `|y₀| ≤ 2π/3`) and `I_±` on `Im x = ±2π/(3T)` (Lemma P400 (a) with Lemma P399);
* `n77_aa3_side_re`: `Re V_α(s ± 2πi/3) ≤ −π²/3 + (4π²/3)(½ ∓ α) − (3/8)s²`;
* `n77_aa3_sides`: `|I₊| ≤ Ke^{(−π²/3 − (4π²/3)(½ + α))/T}√(8π/T)`,
  `|I₋| ≤ Ke^{(−π²/3 − (4π²/3)(½ − α))/T}√(8π/T)`, and the bound
  `Ke^{(−π²/3 − (4π²/3)(3/2 − α))/T}√(8π/T)` for the kernel `e^{−4πix}/(1 − e^{−2πix})`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44
  MockTheta.N9

/-- **The decomposition** `B = I₀ + I₊ + I₋` (Lemma P400 (a) applied to `F = Σ_r f_r`). -/
theorem n77_aa3_decomp {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ,
      z ^ m = cexp (2 * π * I * α) → ∀ y₀ : ℝ, |y₀| ≤ 2 * π / 3 →
      Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
        (∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((y₀ / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)) +
        (∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) *
          (cexp (2 * π * I * ((x : ℂ) + ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)) /
            (1 - cexp (2 * π * I * ((x : ℂ) +
              ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I))))) +
        ∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I) *
          (cexp (-(2 * π * I * ((x : ℂ) + ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I))) /
            (1 - cexp (-(2 * π * I * ((x : ℂ) +
              ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I))))) := by
  obtain ⟨t₀, ht₀, hdec⟩ := n77_aa3_decay hodd hζ
  refine ⟨t₀, ht₀, fun t ht htt z hz α hzm y₀ hy₀ ↦ ?_⟩
  have hm := hodd.pos
  have hπ := Real.pi_pos
  obtain ⟨Cd, hCd⟩ := hdec t ht htt z hz α
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hS : ∀ x : ℂ, |x.im| ≤ 2 * π / 3 / T → x ∈ n76_strip m t := fun x hx ↦ by
    change |(m : ℝ) ^ 2 * t * x.im| < π
    rw [← hTd, abs_mul, abs_of_pos hT]
    rw [le_div_iff₀' hT] at hx
    linarith
  have hy := abs_le.1 hy₀
  have h := n77_aa1_P400a (n76_isOpen_strip m t) (n77_aa3_F_diff hodd hζ.pow_eq_one ht z α)
    hS hCd (η₀ := y₀ / T) (ηp := 2 * π / 3 / T) (ηm := 2 * π / 3 / T) (by positivity) le_rfl
    (by positivity) le_rfl (by rw [← neg_div]; gcongr; linarith) (by gcongr; linarith)
  have hB := (n77_aa1_P399a hodd hζ.pow_eq_one ht hz hzm).2.2
  exact hB.unique h

/-- `Re V_α(s + 2πi/3) ≤ −π²/3 + (4π²/3)(½ − α) − (3/8)s²` and
`Re V_α(s − 2πi/3) ≤ −π²/3 + (4π²/3)(½ + α) − (3/8)s²`. -/
theorem n77_aa3_side_re (α s : ℝ) :
    (z10_V α ((s : ℂ) + ((2 * π / 3 : ℝ) : ℂ) * I)).re ≤
      -(π ^ 2 / 3) + 4 * π ^ 2 / 3 * (1 / 2 - α) - 3 / 8 * s ^ 2 ∧
    (z10_V α ((s : ℂ) + ((-(2 * π / 3) : ℝ) : ℂ) * I)).re ≤
      -(π ^ 2 / 3) + 4 * π ^ 2 / 3 * (1 / 2 + α) - 3 / 8 * s ^ 2 := by
  have hπ := Real.pi_pos
  have hXi : n44_Xh.im = 2 * π / 3 := n44_Xh_im
  have hXr : n44_Xh.re = 0 := by simp [n44_Xh]
  have hy : |n44_Xh.im| ≤ 2 * π / 3 := by rw [hXi, abs_of_pos (by positivity)]
  have hy' : |(-n44_Xh).im| ≤ 2 * π / 3 := by rw [neg_im, abs_neg]; exact hy
  have hU1 : z8_U1 n44_Xh = -(2 * π * I * ((1 / 2 : ℝ) : ℂ)) := by
    rw [n44_Xh]; exact z10_U1_half
  have h1 := n77_aa3_line_le hU1 hy s
  have h2 := n77_aa3_line_le n77_aa1_U1_neg_half hy' s
  have hv1 : (z10_V (1 / 2) n44_Xh).re = -(π ^ 2 / 3) := by
    rw [n77_aa1_V_half]; simp; norm_cast
  have hv2 : (z10_V (-(1 / 2)) (-n44_Xh)).re = -(π ^ 2 / 3) := by
    rw [n77_aa1_V_neg_half]; simp; norm_cast
  rw [hv1, hXr, hXi] at h1
  rw [hv2, neg_re, hXr, neg_im, hXi] at h2
  rw [z10_V_re] at h1 h2 ⊢
  rw [z10_V_re]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
    sub_zero, neg_zero] at h1 h2 ⊢
  constructor
  · push_cast at h1 ⊢; nlinarith
  · push_cast at h2 ⊢; nlinarith

/-- `|w/(1 − w)| ≤ 2|w|` and `|w²/(1 − w)| ≤ 2|w|²` for `|w| ≤ ½`. -/
lemma n77_aa3_ker_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖w / (1 - w)‖ ≤ 2 * ‖w‖ ∧ ‖w ^ 2 / (1 - w)‖ ≤ 2 * ‖w‖ ^ 2 := by
  have h1 : 1 / 2 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this; linarith
  have h0 : 0 < ‖1 - w‖ := by linarith
  rw [norm_div, norm_div, norm_pow, div_le_iff₀ h0, div_le_iff₀ h0]
  constructor <;> nlinarith [norm_nonneg w, sq_nonneg ‖w‖]

/-- `e^{−u} ≤ ½` for `u ≥ 1`. -/
lemma n77_aa3_exp_le_half {u : ℝ} (hu : 1 ≤ u) : Real.exp (-u) ≤ 1 / 2 := by
  have h1 : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.exp_one_gt_d9; linarith
  linarith

/-- A line integral bounded through `Re V ≤ c₀ − (3/8)(Tx)²` and a kernel `≤ 2e^{−j/T}`. -/
lemma n77_aa3_line_int {T K₀ c₀ j : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hK₀ : 0 ≤ K₀) {g : ℝ → ℂ}
    {V : ℝ → ℝ} (hg : ∀ x, ‖g x‖ ≤ K₀ * Real.exp (V x / T + 2 * |T * x|) *
      (2 * Real.exp (-j / T)))
    (hV : ∀ x, V x ≤ c₀ - 3 / 8 * (T * x) ^ 2) :
    ‖∫ x, g x‖ ≤ 2 * K₀ * Real.exp 8 * Real.exp ((c₀ - j) / T) * √(8 * π / T) := by
  refine (n77_aa3_gauss (c := c₀ - j) (s₀ := 0) hT hT1 (show 0 ≤ 2 * K₀ by positivity)
    (fun x ↦ ?_)).trans_eq (by
      rw [abs_zero, mul_zero, add_zero, Real.exp_add]; ring)
  refine (hg x).trans ?_
  rw [show K₀ * Real.exp (V x / T + 2 * |T * x|) * (2 * Real.exp (-j / T)) =
    2 * K₀ * Real.exp ((V x - j) / T + 2 * |T * x|) by
      rw [show (V x - j) / T + 2 * |T * x| = (V x / T + 2 * |T * x|) + -j / T by ring,
        Real.exp_add (V x / T + 2 * |T * x|)]; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := hV x
  have h2 : (V x - j) / T ≤ (c₀ - j - (T * x - 0) ^ 2 / 4) / T := by
    apply div_le_div_of_nonneg_right _ hT.le
    nlinarith [sq_nonneg (T * x)]
  linarith

set_option maxHeartbeats 800000 in
-- three similar line integrals
/-- **The side integrals** on `Im x = ±2π/(3T)`. -/
theorem n77_aa3_sides {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₀ : ℝ, 0 ≤ K ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → (m : ℝ) ^ 2 * t ≤ 1 →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ,
      ‖∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) *
          (cexp (2 * π * I * ((x : ℂ) + ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)) /
            (1 - cexp (2 * π * I * ((x : ℂ) +
              ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I))))‖ ≤
        K * Real.exp ((-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (1 / 2 + α)) / ((m : ℝ) ^ 2 * t)) *
          √(8 * π / ((m : ℝ) ^ 2 * t)) ∧
      ‖∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I) *
          (cexp (-(2 * π * I * ((x : ℂ) + ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I))) /
            (1 - cexp (-(2 * π * I * ((x : ℂ) +
              ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I)))))‖ ≤
        K * Real.exp ((-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (1 / 2 - α)) / ((m : ℝ) ^ 2 * t)) *
          √(8 * π / ((m : ℝ) ^ 2 * t)) ∧
      ‖∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I) *
          (cexp (-(2 * π * I * ((x : ℂ) + ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I))) ^ 2 /
            (1 - cexp (-(2 * π * I * ((x : ℂ) +
              ((-(2 * π / 3 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * I)))))‖ ≤
        K * Real.exp ((-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (3 / 2 - α)) / ((m : ℝ) ^ 2 * t)) *
          √(8 * π / ((m : ℝ) ^ 2 * t)) := by
  obtain ⟨K₀, t₀, hK₀, ht₀, hb⟩ := n77_aa3_bound hodd hζ
  refine ⟨2 * K₀ * Real.exp 8, t₀, by positivity, ht₀, fun t ht htt hT1 z hz α ↦ ?_⟩
  have hm := hodd.pos
  have hπ := Real.pi_pos
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hTc : (m : ℂ) ^ 2 * t = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  set η := 2 * π / 3 / T with hηd
  have hTη : T * η = 2 * π / 3 := by rw [hηd]; field_simp
  have hwP : ∀ x : ℝ, ‖cexp (2 * π * I * ((x : ℂ) + (η : ℂ) * I))‖ =
      Real.exp (-(4 * π ^ 2 / 3) / T) := fun x ↦ by
    rw [n77_aa1_norm_exp]; congr 1; simp; rw [hηd]; field_simp; ring
  have hwM : ∀ x : ℝ, ‖cexp (-(2 * π * I * ((x : ℂ) + ((-η : ℝ) : ℂ) * I)))‖ =
      Real.exp (-(4 * π ^ 2 / 3) / T) := fun x ↦ by
    rw [Complex.norm_exp]; congr 1; simp; rw [hηd]; field_simp; ring
  have hsmall : Real.exp (-(4 * π ^ 2 / 3) / T) ≤ 1 / 2 := by
    rw [neg_div]; apply n77_aa3_exp_le_half
    rw [le_div_iff₀ hT]; nlinarith [Real.pi_gt_three]
  have hsq : Real.exp (-(4 * π ^ 2 / 3) / T) ^ 2 = Real.exp (-(8 * π ^ 2 / 3) / T) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  -- the bound on `F` on the two lines
  have hFb : ∀ x : ℝ, ∀ c : ℝ, |c| = 2 * π / 3 →
      ‖n77_aa3_F m ζ t z α (x + ((c / T : ℝ) : ℂ) * I)‖ ≤
        K₀ * Real.exp ((z10_V α (((T * x : ℝ) : ℂ) + (c : ℂ) * I)).re / T + 2 * |T * x|) := by
    intro x c hci
    have hX : (m : ℂ) ^ 2 * t * ((x : ℂ) + ((c / T : ℝ) : ℂ) * I) =
        ((T * x : ℝ) : ℂ) + (c : ℂ) * I := by
      rw [hTc]; apply Complex.ext <;> simp <;> field_simp
    have hxi : |(m : ℝ) ^ 2 * t * ((x : ℂ) + ((c / T : ℝ) : ℂ) * I).im| ≤ 2 * π / 3 := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
        add_zero]
      rw [← hTd, mul_div_cancel₀ _ hT.ne', hci]
    have h := hb t ht htt z hz α _ hxi
    rw [hX, ← hTd] at h
    have hre : (((T * x : ℝ) : ℂ) + (c : ℂ) * I).re = T * x := by simp
    rwa [hre] at h
  have hc1 : |2 * π / 3| = 2 * π / 3 := abs_of_pos (by positivity)
  have hc2 : |-(2 * π / 3)| = 2 * π / 3 := by rw [abs_neg, hc1]
  have hmη : -η = -(2 * π / 3) / T := by rw [hηd, neg_div]
  have hK : 2 * K₀ * Real.exp 8 = 2 * K₀ * Real.exp 8 := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (n77_aa3_line_int (j := 4 * π ^ 2 / 3) hT hT1 hK₀
      (V := fun x ↦ (z10_V α (((T * x : ℝ) : ℂ) + ((2 * π / 3 : ℝ) : ℂ) * I)).re)
      (fun x ↦ ?_) (fun x ↦ (n77_aa3_side_re α (T * x)).1)).trans_eq (by congr 3; ring)
    rw [norm_mul]
    have hk := (n77_aa3_ker_le ((hwP x).le.trans hsmall)).1
    rw [hwP x] at hk
    exact mul_le_mul (hFb x _ hc1) hk (norm_nonneg _) (by positivity)
  · refine (n77_aa3_line_int (j := 4 * π ^ 2 / 3) hT hT1 hK₀
      (V := fun x ↦ (z10_V α (((T * x : ℝ) : ℂ) + ((-(2 * π / 3) : ℝ) : ℂ) * I)).re)
      (fun x ↦ ?_) (fun x ↦ (n77_aa3_side_re α (T * x)).2)).trans_eq (by congr 3; ring)
    rw [norm_mul]
    have hk := (n77_aa3_ker_le ((hwM x).le.trans hsmall)).1
    rw [hwM x] at hk
    rw [hmη] at hk ⊢
    exact mul_le_mul (hFb x _ hc2) hk (norm_nonneg _) (by positivity)
  · refine (n77_aa3_line_int (j := 8 * π ^ 2 / 3) hT hT1 hK₀
      (V := fun x ↦ (z10_V α (((T * x : ℝ) : ℂ) + ((-(2 * π / 3) : ℝ) : ℂ) * I)).re)
      (fun x ↦ ?_) (fun x ↦ (n77_aa3_side_re α (T * x)).2)).trans_eq (by congr 3; ring)
    rw [norm_mul]
    have hk := (n77_aa3_ker_le ((hwM x).le.trans hsmall)).2
    rw [hwM x, hsq] at hk
    rw [hmη] at hk ⊢
    exact mul_le_mul (hFb x _ hc2) hk (norm_nonneg _) (by positivity)

end MockTheta.N77
