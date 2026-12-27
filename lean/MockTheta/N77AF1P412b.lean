module

public import MockTheta.N77AF1P412a
public import QSeries.Analytic.RaySectorExp
public import QSeries.Analytic.MaassBessel
import Mathlib.Tactic

/-!
# v290 Lemma P412 (2): `𝔅_{θ₁} = 𝔅_{θ₂}` on overlapping strips

For real `x ∈ (0, 2π)` the poles of `s ↦ ρ̂(e^{ix}, s)` are real; on the open set
`V = {s : (m/2)|s| < Im s} ∪ {|s| < πd/2}` (`m = min(sin θ₁, sin θ₂)`, `d = min(x, 2π − x)`) every
`s` is a good point of every term with `ℓ₀ = dm/2` (`n77_af1_good`), so `ρ̂(e^{ix}, ·)` is
holomorphic there and bounded by `c_{ℓ₀}` (`n77_af1_rho_diff`, `n77_af1_rho_le`). The closed
sector between the directions `θ₁` and `θ₂` lies in `V`, and `|e^{−s/τ}| ≤ e^{−a_min|s|}` there,
so the two ray integrals agree (`QSeries.Analytic.ray_rotate_of_sector_bound_exp`); exponentiating
(`n76_jb_B_eq_exp`) gives `𝔅_{θ₁}(x) = 𝔅_{θ₂}(x)`, and the identity theorem on the convex set
`S^{θ₁} ∩ S^{θ₂}` (`QSeries.Analytic.eqOn_of_seq`) gives Lemma P412 (2).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N76

/-- `Σ_n (1 + 1/m_ℓ)/(π²(n + 1)²) = c_ℓ`. -/
lemma n77_af1_hasSum_B {ℓ : ℝ} : HasSum (fun n : ℕ ↦ n52_rot_B ℓ n) (n48_fcl ℓ) := by
  have h' : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
      (by simpa using hasSum_zeta_two)
    simpa using this
  convert h'.mul_left ((1 + 1 / n48_fm ℓ) / π ^ 2) using 1
  · funext n; simp only [n52_rot_B]; field_simp
  · simp only [n48_fcl]; field_simp

/-- The bound `|ρ̂(e^{iu}, s)| ≤ c_ℓ` at a point that is good for every term. -/
lemma n77_af1_rho_le {ℓ : ℝ} (hℓ : 0 < ℓ) {u s : ℂ} (h : ∀ n, n52_rot_good ℓ u n s) :
    ‖rhoHat (cexp (I * u)) s‖ ≤ n48_fcl ℓ :=
  tsum_of_norm_bounded n77_af1_hasSum_B fun n ↦ n52_rot_term_le hℓ (h n)

/-- Holomorphy of `s ↦ ρ̂(e^{iu}, s)` on an open set of points good for every term. -/
lemma n77_af1_rho_diff {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℂ} {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ s ∈ V, ∀ n, n52_rot_good ℓ u n s) :
    DifferentiableOn ℂ (fun s ↦ rhoHat (cexp (I * u)) s) V := by
  refine differentiableOn_tsum_of_summable_norm (u := fun n ↦ n52_rot_B ℓ n)
    n52_rot_summable_B (fun n ↦ ?_) hV fun n s hs ↦ n52_rot_term_le hℓ (h s hs n)
  intro s hs
  have hg := h s hs n
  have e1 : (fun s ↦ rhoTerm (cexp (I * u)) s n) = fun s ↦
      1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) * (gy (u + n52_rot_a n * s) +
        gy (u + -n52_rot_a n * s)) := by
    funext s; rw [rhoTerm_eq]; rfl
  rw [e1]
  have d1 : DifferentiableAt ℂ (fun s ↦ gy (u + n52_rot_a n * s)) s :=
    (n52_rot_gy_contAt hℓ hg.1).comp (f := fun s ↦ u + n52_rot_a n * s) s (by fun_prop)
  have d2 : DifferentiableAt ℂ (fun s ↦ gy (u + -n52_rot_a n * s)) s :=
    (n52_rot_gy_contAt hℓ hg.2).comp (f := fun s ↦ u + -n52_rot_a n * s) s (by fun_prop)
  exact ((differentiableAt_const _).mul (d1.add d2)).differentiableWithinAt

/-- The open set `V = {(m/2)|s| < Im s} ∪ {|s| < πd/2}`. -/
def n77_af1_V (d m : ℝ) : Set ℂ := {s | m / 2 * ‖s‖ < s.im} ∪ ball 0 (π * d / 2)

lemma n77_af1_isOpen_V (d m : ℝ) : IsOpen (n77_af1_V d m) :=
  (isOpen_lt (continuous_const.mul continuous_norm) continuous_im).union isOpen_ball

/-- `|y|·Im s ≤ |y + ts|·|s|` for real `y`, `t`. -/
lemma n77_af1_cs (y t : ℝ) (s : ℂ) : |y| * |s.im| ≤ ‖(y : ℂ) + t * s‖ * ‖s‖ := by
  have hz : ‖(y : ℂ) + t * s‖ ^ 2 = (y + t * s.re) ^ 2 + (t * s.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : (|y| * |s.im|) ^ 2 ≤ (‖(y : ℂ) + t * s‖ * ‖s‖) ^ 2 := by
    rw [mul_pow, mul_pow, hz, hs, sq_abs, sq_abs]
    nlinarith [sq_nonneg ((y + t * s.re) * s.re + t * s.im * s.im)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key

/-- Every point of `V` is good for every term, with `ℓ₀ = dm/2`. -/
lemma n77_af1_good {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * π) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {s : ℂ} (hs : s ∈ n77_af1_V (min x (2 * π - x)) m) (n : ℕ) :
    n52_rot_good (min x (2 * π - x) * m / 2) (x : ℂ) n s := by
  have hpi := Real.pi_pos
  set d := min x (2 * π - x) with hd
  have hd0 : 0 < d := lt_min hx0 (by linarith)
  have hk : ∀ k : ℤ, d ≤ |x - 2 * π * k| := fun k ↦ n77_af1_min_le hx0 hx1 k
  have key : ∀ t : ℝ, |t| ≤ 1 / π → ∀ k : ℤ,
      d * m / 2 ≤ ‖(x : ℂ) + (t : ℂ) * s - 2 * π * k‖ := by
    intro t ht k
    have e : (x : ℂ) + (t : ℂ) * s - 2 * π * k = ((x - 2 * π * k : ℝ) : ℂ) + t * s := by
      push_cast; ring
    rw [e]
    rcases hs with hs | hs
    · have hsim : m / 2 * ‖s‖ < s.im := hs
      have him : 0 < s.im := lt_of_le_of_lt (by positivity) hsim
      have hn : 0 < ‖s‖ := lt_of_lt_of_le him ((le_abs_self _).trans (abs_im_le_norm s))
      have hcs := n77_af1_cs (x - 2 * π * k) t s
      rw [abs_of_pos him] at hcs
      have h1 : |x - 2 * π * k| * (m / 2 * ‖s‖) ≤ |x - 2 * π * k| * s.im :=
        mul_le_mul_of_nonneg_left hsim.le (abs_nonneg _)
      have h2 : d * m / 2 * ‖s‖ ≤ |x - 2 * π * k| * (m / 2 * ‖s‖) := by
        have := mul_le_mul_of_nonneg_right (hk k) (by positivity : 0 ≤ m / 2 * ‖s‖)
        linarith
      have h3 : d * m / 2 * ‖s‖ ≤ ‖((x - 2 * π * k : ℝ) : ℂ) + t * s‖ * ‖s‖ := by linarith
      exact le_of_mul_le_mul_right h3 hn
    · have hsn : ‖s‖ < π * d / 2 := by simpa using hs
      have h1 : ‖(t : ℂ) * s‖ ≤ d / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |t| * ‖s‖ ≤ 1 / π * (π * d / 2) :=
              mul_le_mul ht hsn.le (norm_nonneg _) (by positivity)
          _ = d / 2 := by field_simp
      have h2 : |x - 2 * π * k| ≤ ‖((x - 2 * π * k : ℝ) : ℂ) + t * s‖ + ‖(t : ℂ) * s‖ := by
        have := norm_sub_le (((x - 2 * π * k : ℝ) : ℂ) + t * s) ((t : ℂ) * s)
        rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      have h3 : d * m / 2 ≤ d / 2 := by nlinarith
      linarith [hk k]
  have har : |n52_rot_ar n| ≤ 1 / π := by
    rw [abs_of_pos (n52_rot_ar_pos n), n52_rot_ar]
    gcongr
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [n52_rot_a_eq]; exact key _ har k
  · rw [n52_rot_a_eq, show -((n52_rot_ar n : ℝ) : ℂ) = ((-n52_rot_ar n : ℝ) : ℂ) by push_cast; ring]
    exact key _ (by rwa [abs_neg]) k

/-- For real `x ∈ (0, 2π)` and `τ ∈ ℋ_{θ₁} ∩ ℋ_{θ₂}` the ray integrals of `e^{−s/τ}ρ̂(e^{ix}, s)`
in the directions `θ₁ < θ₂` (both in `(0, π)`) agree. -/
lemma n77_af1_Lray_rot {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < π) {τ : ℂ}
    (hτ1 : τ ∈ n77_af1_H θ₁) (hτ2 : τ ∈ n77_af1_H θ₂) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * π) :
    n52_rot_Lray τ θ₁ x = n52_rot_Lray τ θ₂ x := by
  have hpi := Real.pi_pos
  have hs1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hs2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
  set m := min (Real.sin θ₁) (Real.sin θ₂) with hm
  have hm0 : 0 < m := lt_min hs1 hs2
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (Real.sin_le_one _)
  set d := min x (2 * π - x)
  have hd0 : 0 < d := lt_min hx0 (by linarith)
  set ℓ₀ := d * m / 2
  have hℓ₀ : 0 < ℓ₀ := by positivity
  set V := n77_af1_V d m
  have hgood : ∀ s ∈ V, ∀ n, n52_rot_good ℓ₀ (x : ℂ) n s := fun s hs n ↦
    n77_af1_good hx0 hx1 hm0 hm1 hs n
  set v := cexp (θ₁ * I)
  set w := cexp (θ₂ * I)
  set f : ℂ → ℂ := fun s ↦ cexp (-s / τ) * rhoHat (cexp (I * x)) s
  have hmemV : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → (a : ℂ) * v + c * w ∈ V := by
    intro a c ha hc
    rcases (add_nonneg ha hc).eq_or_lt with h | h
    · have ha0 : a = 0 := by linarith
      have hc0 : c = 0 := by linarith
      right; simp [ha0, hc0]; positivity
    · left
      have him : ((a : ℂ) * v + c * w).im = a * Real.sin θ₁ + c * Real.sin θ₂ := by
        simp [v, w, Complex.exp_ofReal_mul_I_im]
      have hn : ‖(a : ℂ) * v + c * w‖ ≤ a + c := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, v, w,
          Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg ha, abs_of_nonneg hc, le_refl]
      show m / 2 * ‖(a : ℂ) * v + c * w‖ < ((a : ℂ) * v + c * w).im
      rw [him]
      have e1 : m * (a + c) ≤ a * Real.sin θ₁ + c * Real.sin θ₂ := by
        nlinarith [min_le_left (Real.sin θ₁) (Real.sin θ₂),
          min_le_right (Real.sin θ₁) (Real.sin θ₂)]
      nlinarith
  have hdiffV := n77_af1_rho_diff hℓ₀ (n77_af1_isOpen_V d m) hgood
  have hd : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ f (0 + a * v + c * w) := by
    intro a ha c hc
    rw [zero_add]
    have hmem := hmemV a c ha hc
    have hne : τ ≠ 0 := n77_af1_ne_zero_of_H hτ1
    exact ((differentiableAt_id.neg.div_const τ).cexp).mul
      (hdiffV.differentiableAt ((n77_af1_isOpen_V d m).mem_nhds hmem))
  set amin := min (v / τ).re (w / τ).re
  have hamin : 0 < amin := lt_min hτ1 hτ2
  have hb : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → 0 ≤ a + c →
      ‖f (0 + a * v + c * w)‖ ≤ n48_fcl ℓ₀ * Real.exp (-(amin * (a + c))) := by
    intro a c ha hc _
    rw [zero_add]
    simp only [f, norm_mul, norm_exp]
    have hre : (-((a : ℂ) * v + c * w) / τ).re = -(a * (v / τ).re + c * (w / τ).re) := by
      rw [show -((a : ℂ) * v + c * w) / τ = -((a : ℂ) * (v / τ) + (c : ℂ) * (w / τ)) by ring]
      simp [re_ofReal_mul]
    rw [hre, mul_comm]
    refine mul_le_mul (n77_af1_rho_le hℓ₀ (hgood _ (hmemV a c ha hc))) ?_ (Real.exp_pos _).le
      (n48_fP268_c hℓ₀).1
    refine Real.exp_le_exp.2 ?_
    have := min_le_left (v / τ).re (w / τ).re
    have := min_le_right (v / τ).re (w / τ).re
    nlinarith
  obtain ⟨-, -, heq⟩ := QSeries.Analytic.ray_rotate_of_sector_bound_exp hd hamin hb
  simp only [zero_add, f] at heq
  rw [n52_rot_Lray, n52_rot_Lray]
  convert heq using 3 <;> ring_nf

/-- **Lemma P412 (2)** of v290: for `0 < θ₁ < θ₂ < π`, `𝔅_{θ₁}(û; τ) = 𝔅_{θ₂}(û; τ)` on
`(S^{θ₁} ∩ S^{θ₂}) × (ℋ_{θ₁} ∩ ℋ_{θ₂})`.

Scope: notation of `n77_af1_P412_one`; the proof is the text's (rotation of the ray for real
`û ∈ (0, 2π)`, then the identity theorem in `û`).

[formalises: v290 Lemma P412 (2)] -/
theorem n77_af1_P412_two {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < π) {τ : ℂ}
    (hτ1 : τ ∈ n77_af1_H θ₁) (hτ2 : τ ∈ n77_af1_H θ₂) :
    EqOn (n48_fB τ θ₁) (n48_fB τ θ₂) (n76_Sphi θ₁ ∩ n76_Sphi θ₂) := by
  have hpi := Real.pi_pos
  have hs1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hs2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
  have hreal : ∀ θ : ℝ, ∀ x : ℝ, 0 < x → x < 2 * π → (x : ℂ) ∈ n76_Sphi θ := by
    intro θ x hx0 hx1
    exact ⟨by simpa [n52_rot_A] using hx0, by simpa [n52_rot_A] using hx1⟩
  have hO1 := (n76_S_open_convex (φ := θ₁))
  have hO2 := (n76_S_open_convex (φ := θ₂))
  have hU : IsOpen (n76_Sphi θ₁ ∩ n76_Sphi θ₂) := hO1.1.inter hO2.1
  have hc : IsPreconnected (n76_Sphi θ₁ ∩ n76_Sphi θ₂) :=
    (hO1.2.inter hO2.2).isPreconnected
  have hd1 := (n76_jb_B_diff hτ1 hs1).mono (inter_subset_left (t := n76_Sphi θ₂))
  have hd2 := (n76_jb_B_diff hτ2 hs2).mono (inter_subset_right (s := n76_Sphi θ₁))
  refine QSeries.Analytic.eqOn_of_seq hU hc hd1 hd2 (z₀ := (π : ℂ)) (v := 1)
    ⟨hreal _ π hpi (by linarith), hreal _ π hpi (by linarith)⟩ one_ne_zero fun n ↦ ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set x : ℝ := π + 1 / ((n : ℝ) + 1)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 2 * π := by have := Real.pi_gt_three; simp only [x]; linarith
  have ex : (π : ℂ) + 1 / ((n : ℂ) + 1) = (x : ℂ) := by simp [x]
  rw [ex, n77_af1_B_eq hs1 hτ1 (hreal _ x hx0 hx1), n77_af1_B_eq hs2 hτ2 (hreal _ x hx0 hx1),
    n77_af1_Lray_rot h1 h12 h2 hτ1 hτ2 hx0 hx1]

end MockTheta.N77
