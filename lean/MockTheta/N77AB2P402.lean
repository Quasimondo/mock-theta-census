module

public import MockTheta.N77AB2EM
public import MockTheta.N77AB2P401b
import Mathlib.Tactic

/-!
# v285 Lemma P402: shifted Euler–Maclaurin for `(∓e^{−τ/2+iu}; e^{−2τ})_∞` on `R` and `ℝ + iL`

`τ = t(1 + iσ)`, `t > 0`, `|σ| ≤ 1`, `R = [−π/2, π/2] × [−L, 0]`, `L = log φ`. Along
`ζ(s) = iu − s(1 + iσ)`, `s ≥ 0`: for `s ≤ L + 1/5`, `|Im ζ| ≤ π/2 + L + 1/5 < π − 1/5`; for
`s > L + 1/5`, `Re ζ < −1/5`. Hence `ζ` stays at distance `≥ 1/5` from `iπ(2ℤ + 1)`, `Re ζ ≤ L`,
`1 + e^ζ ∉ (−∞, 0]`, and `|1 + e^ζ| > 1/6`; the Euler–Maclaurin lemma `n77_ab2_em` (step
`t₁ = 2τ`, offset `a = 1/4`) gives (1). On `ℝ + iL`, `|e^{ζ}| ≤ 1/φ` and `−e^{iu} = e^{iu + iπ}`
give (2).
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N69

/-- The rectangle `R = [−π/2, π/2] × [−L, 0]`. -/
def n77_ab2_R : Set ℂ := {u | |u.re| ≤ π / 2 ∧ -n77_ab2_L ≤ u.im ∧ u.im ≤ 0}

/-- The path point `iu − s(1 + iσ)`: real part `−Im u − s`, imaginary part `Re u − sσ`. -/
lemma n77_ab2_path_reim (u : ℂ) (s σ : ℝ) :
    (I * u - (s : ℂ) * (1 + σ * I)).re = -u.im - s ∧
      (I * u - (s : ℂ) * (1 + σ * I)).im = u.re - s * σ := by
  constructor <;> simp [mul_re, mul_im]

lemma n77_ab2_L_lt : n77_ab2_L < 1 / 2 := MockTheta.Z8.z8_Xs_bounds.2

/-- The geometry of the path on `R`. -/
lemma n77_ab2_path_geom {u : ℂ} (hu : u ∈ n77_ab2_R) {σ s : ℝ} (hσ : |σ| ≤ 1) (hs : 0 ≤ s) :
    ((I * u - (s : ℂ) * (1 + σ * I)).re ≤ n77_ab2_L) ∧
    ((n77_ab2_L + 1 / 5 < s ∧ (I * u - (s : ℂ) * (1 + σ * I)).re < -(1 / 5)) ∨
      (s ≤ n77_ab2_L + 1 / 5 ∧ |(I * u - (s : ℂ) * (1 + σ * I)).im| ≤ 2.3)) := by
  obtain ⟨hre, him⟩ := n77_ab2_path_reim u s σ
  obtain ⟨h1, h2, h3⟩ := hu
  have hL := n77_ab2_L_lt
  rw [hre, him]
  refine ⟨by linarith, ?_⟩
  rcases lt_or_ge (n77_ab2_L + 1 / 5) s with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · refine Or.inr ⟨h, ?_⟩
    have hp := Real.pi_lt_d2
    have : |s * σ| ≤ s := by
      rw [abs_mul, abs_of_nonneg hs]; nlinarith [abs_nonneg σ]
    calc |u.re - s * σ| ≤ |u.re| + |s * σ| := abs_sub _ _
      _ ≤ 2.3 := by linarith

/-- Distance `≥ 1/5` from `iπ(2ℤ + 1)` when `Re ζ ≤ −1/5` or `|Im ζ| ≤ 2.3`. -/
lemma n77_ab2_dist {ζ : ℂ} (h : ζ.re < -(1 / 5) ∨ |ζ.im| ≤ 2.3) (m : ℤ) :
    1 / 5 ≤ ‖ζ - π * I * (2 * m + 1)‖ := by
  rcases h with h | h
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
      add_re, mul_one, one_re, sub_self]
    norm_num
    rw [abs_of_neg (by linarith)]; linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have e : (ζ - π * I * (2 * m + 1)).im = ζ.im - π * (2 * m + 1) := by
      simp [mul_im, mul_re]
    rw [e]
    have hp := Real.pi_gt_d2
    have hm : π ≤ |π * (2 * (m : ℝ) + 1)| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
        rcases le_or_gt 0 m with hm | hm
        · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
          rw [abs_of_pos (by linarith)]; linarith
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          rw [abs_of_neg (by linarith)]; linarith
      nlinarith [Real.pi_pos]
    have := abs_sub_abs_le_abs_sub (π * (2 * (m : ℝ) + 1)) ζ.im
    rw [abs_sub_comm] at this
    linarith

/-- `1 + e^ζ ∉ (−∞, 0]` when `Re ζ < 0` or `|Im ζ| < π`. -/
lemma n77_ab2_slit {ζ : ℂ} (h : ζ.re < 0 ∨ |ζ.im| < π) : 1 + cexp ζ ∈ slitPlane := by
  rcases h with h | h
  · rw [mem_slitPlane_iff]; left
    have h1 : ‖cexp ζ‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 h
    have := Complex.abs_re_le_norm (cexp ζ)
    simp only [add_re, one_re]
    linarith [(abs_le.1 (this.trans h1.le)).1, abs_lt.1 (lt_of_le_of_lt this h1)]
  · by_contra hs
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    obtain ⟨h1, h2⟩ := hs
    have hz : Real.sin ζ.im = 0 := by
      have : (cexp ζ).im = 0 := by simpa using h2
      rw [Complex.exp_im] at this
      exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
    obtain ⟨hl, hr⟩ := abs_lt.1 h
    have h0 : ζ.im = 0 := by
      rcases lt_trichotomy ζ.im 0 with hn | hn | hn
      · have := Real.sin_neg_of_neg_of_neg_pi_lt hn hl; linarith
      · exact hn
      · have := Real.sin_pos_of_pos_of_lt_pi hn hr; linarith
    have : (1 + cexp ζ).re = 1 + Real.exp ζ.re := by
      simp [Complex.exp_re, h0]
    rw [this] at h1
    linarith [Real.exp_pos ζ.re]

/-- The hypothesis of `n77_ab2_em` for `ζ₀ = iu`, `t₁ = 2τ` on `R`. -/
lemma n77_ab2_hyp_R {u : ℂ} (hu : u ∈ n77_ab2_R) {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ 1) :
    n77_ab2_hyp (1 / 5) n77_ab2_L (2 * ((t : ℂ) * (1 + σ * I))) (I * u) := by
  intro y hy
  have e : I * u - 2 * ((t : ℂ) * (1 + σ * I)) * (y : ℂ) =
      I * u - ((2 * t * y : ℝ) : ℂ) * (1 + σ * I) := by push_cast; ring
  rw [e]
  obtain ⟨hre, hc⟩ := n77_ab2_path_geom hu hσ (s := 2 * t * y) (by positivity)
  have hp := Real.pi_gt_d2
  refine ⟨fun m ↦ n77_ab2_dist ?_ m, hre, n77_ab2_slit ?_⟩
  · rcases hc with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rcases hc with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- `|1 + e^{iu − s(1 + iσ)}| > 1/6` on `R`, `|σ| ≤ 1`, `s ≥ 0`. -/
lemma n77_ab2_sixth {u : ℂ} (hu : u ∈ n77_ab2_R) {σ s : ℝ} (hσ : |σ| ≤ 1) (hs : 0 ≤ s) :
    1 / 6 < ‖1 + cexp (I * u - (s : ℂ) * (1 + σ * I))‖ := by
  set ζ := I * u - (s : ℂ) * (1 + σ * I)
  obtain ⟨-, hc⟩ := n77_ab2_path_geom hu hσ hs
  rcases hc with ⟨-, h⟩ | ⟨-, h⟩
  · have h1 : ‖cexp ζ‖ ≤ Real.exp (-(1 / 5)) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 h.le
    have h2 : Real.exp (-(1 / 5)) < 5 / 6 := by
      rw [Real.exp_neg]
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 5) (by norm_num)
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    have := norm_sub_norm_le (1 : ℂ) (-cexp ζ)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  · set θ := ζ.im
    set r := Real.exp ζ.re
    have hr : 0 < r := Real.exp_pos _
    have hre : (cexp ζ).re = r * Real.cos θ := Complex.exp_re ζ
    have him : (cexp ζ).im = r * Real.sin θ := Complex.exp_im ζ
    have hns : Complex.normSq (1 + cexp ζ) = (1 + r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
      rw [Complex.normSq_apply]; simp only [add_re, one_re, add_im, one_im, hre, him]; ring
    have hcs := Real.sin_sq_add_cos_sq θ
    have hsq : (1 / 6 : ℝ) ^ 2 < Complex.normSq (1 + cexp ζ) := by
      rw [hns]
      rcases le_total 0 (Real.cos θ) with hc0 | hc0
      · nlinarith [sq_nonneg (r * Real.sin θ), mul_nonneg hr.le hc0]
      · -- `|sin θ| > 1/2` for `π/2 ≤ |θ| ≤ 2.3`
        have hθ : 1 / 2 < |Real.sin θ| := by
          have hp1 := Real.pi_gt_d2
          have hp2 := Real.pi_lt_d2
          have hpos : π / 2 ≤ |θ| := by
            by_contra hlt
            push Not at hlt
            have := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [(abs_lt.1 hlt).1],
              (abs_lt.1 hlt).2⟩
            linarith
          have hx0 : 0 ≤ π - |θ| := by linarith
          have hx1 : π - |θ| ≤ π / 2 := by linarith
          have hs := Real.mul_le_sin hx0 hx1
          rw [Real.sin_pi_sub] at hs
          have hab : |Real.sin θ| = Real.sin |θ| := by
            rcases le_total 0 θ with h0 | h0
            · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
                (by linarith [abs_of_nonneg h0 ▸ h]))]
            · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
              exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h0
                (by linarith [abs_of_nonpos h0 ▸ h])
          rw [hab]
          have : 2 / π * (π - |θ|) > 1 / 2 := by
            rw [gt_iff_lt, ← sub_pos]
            have : 2 / π * (π - |θ|) - 1 / 2 = (2 * (π - |θ|) - π / 2) / π := by
              field_simp
            rw [this]; apply div_pos _ Real.pi_pos; linarith
          linarith
        have hs2 : 1 / 4 < Real.sin θ ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin θ)]
        nlinarith [sq_nonneg (r + Real.cos θ)]
    have h0 : 0 ≤ ‖1 + cexp ζ‖ := norm_nonneg _
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith

/-- `cos(arg 2τ) ≥ 1/2` and `‖2τ‖ = 2‖τ‖` for `|σ| ≤ 1`. -/
lemma n77_ab2_tau_facts {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ 1) :
    0 < (2 * ((t : ℂ) * (1 + σ * I))).re ∧
    1 / 2 ≤ Real.cos (arg (2 * ((t : ℂ) * (1 + σ * I)))) ∧
    ‖2 * ((t : ℂ) * (1 + σ * I))‖ = 2 * ‖(t : ℂ) * (1 + σ * I)‖ ∧
    ‖(t : ℂ) * (1 + σ * I)‖ ≤ 2 * t := by
  have hre : (2 * ((t : ℂ) * (1 + σ * I))).re = 2 * t := by simp
  have hn : ‖(t : ℂ) * (1 + σ * I)‖ ≤ 2 * t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have : ‖1 + (σ : ℂ) * I‖ ≤ 2 := by
      calc ‖1 + (σ : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(σ : ℂ) * I‖ := norm_add_le _ _
        _ = 1 + |σ| := by simp
        _ ≤ 2 := by linarith
    nlinarith
  have h2 : ‖2 * ((t : ℂ) * (1 + σ * I))‖ = 2 * ‖(t : ℂ) * (1 + σ * I)‖ := by
    rw [norm_mul]; simp
  have hne : 2 * ((t : ℂ) * (1 + σ * I)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  refine ⟨by rw [hre]; linarith, ?_, h2, hn⟩
  have hτ : 0 < ‖(t : ℂ) * (1 + σ * I)‖ :=
    norm_pos_iff.2 fun h ↦ hne (by rw [h, mul_zero])
  rw [Complex.cos_arg hne, hre, h2, le_div_iff₀ (by linarith)]
  linarith

/-- The common Euler–Maclaurin step: for `ζ₀`, `t₁ = 2τ` under the hypothesis, with `M` terms
and an `O(|τ|^M)` remainder. -/
lemma n77_ab2_em_tau {η B : ℝ} (hη : 0 < η) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, ∀ (ζ₀ : ℂ) (t σ : ℝ), 0 < t → |σ| ≤ 1 →
      n77_ab2_hyp η B (2 * ((t : ℂ) * (1 + σ * I))) ζ₀ →
      ∃ R : ℂ, ‖R‖ ≤ C * ‖(t : ℂ) * (1 + σ * I)‖ ^ M ∧
        (∏' k : ℕ, (1 + cexp (ζ₀ - 2 * ((t : ℂ) * (1 + σ * I)) * ((1 / 4 : ℝ) : ℂ)) *
          cexp (-(2 * ((t : ℂ) * (1 + σ * I)))) ^ k)) =
          cexp (-(Li2c (-cexp ζ₀) / (2 * ((t : ℂ) * (1 + σ * I)))) + ∑ r ∈ range M,
            (-1 : ℂ) ^ r * ((bernoulliFun (r + 1) (1 / 4) : ℝ) : ℂ) / ((r + 1).factorial : ℂ) *
              (2 * ((t : ℂ) * (1 + σ * I))) ^ r * n69_a_Li r (-cexp ζ₀) - R) := by
  obtain ⟨C, hC0, hC⟩ := n77_ab2_em (K := M + 1) (by omega) hη B
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨C', hC'⟩ := n77_ab2_Li_bound hη B M'
  set bM : ℝ := |bernoulliFun (M' + 1 + 1) (1 / 4)| / ((M' + 1 + 1).factorial : ℝ)
  refine ⟨C * 2 ^ (M' + 1) * 2 + bM * 2 ^ (M' + 1) * |C'|, fun ζ₀ t σ ht hσ hyp ↦ ?_⟩
  obtain ⟨hre, hcos, hn2, -⟩ := n77_ab2_tau_facts ht hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  obtain ⟨ρ, hρ, hT⟩ := hC (2 * τ) ζ₀ (1 / 4) hre ⟨by norm_num, by norm_num⟩ hyp
  have hP := n77_ab2_prod_eq hre (a := 1 / 4) (by norm_num) hyp hT
  set last : ℂ := ((bernoulliFun (M' + 1 + 1) (1 / 4) : ℝ) : ℂ) * (-(2 * τ)) ^ (M' + 1) *
    n69_a_Li (M' + 1) (-cexp ζ₀) / ((M' + 1 + 1).factorial : ℂ)
  refine ⟨-(last + ρ), ?_, ?_⟩
  · rw [norm_neg]
    have h0 := (hyp 0 le_rfl)
    simp only [ofReal_zero, mul_zero, sub_zero] at h0
    have hLi := hC' ζ₀ h0.1 h0.2.1 h0.2.2
    have hf : (0 : ℝ) < ((M' + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e1 : ‖last‖ = |bernoulliFun (M' + 1 + 1) (1 / 4)| / ((M' + 1 + 1).factorial : ℝ) *
        (2 ^ (M' + 1) * ‖τ‖ ^ (M' + 1)) * ‖n69_a_Li (M' + 1) (-cexp ζ₀)‖ := by
      simp only [last, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      rw [show ‖(2 : ℂ)‖ = 2 by simp]
      ring
    have hlast : ‖last‖ ≤ bM * 2 ^ (M' + 1) * |C'| * ‖τ‖ ^ (M' + 1) := by
      rw [e1]
      have := hLi.trans (le_abs_self C')
      calc |bernoulliFun (M' + 1 + 1) (1 / 4)| / ((M' + 1 + 1).factorial : ℝ) *
            (2 ^ (M' + 1) * ‖τ‖ ^ (M' + 1)) * ‖n69_a_Li (M' + 1) (-cexp ζ₀)‖
          ≤ |bernoulliFun (M' + 1 + 1) (1 / 4)| / ((M' + 1 + 1).factorial : ℝ) *
            (2 ^ (M' + 1) * ‖τ‖ ^ (M' + 1)) * |C'| := by gcongr
        _ = _ := by simp only [bM]; ring
    have hρ2 : ‖ρ‖ ≤ C * 2 ^ (M' + 1) * 2 * ‖τ‖ ^ (M' + 1) := by
      refine hρ.trans ?_
      rw [Nat.add_sub_cancel, hn2, div_le_iff₀ (by linarith), mul_pow]
      have : 0 ≤ C * (2 ^ (M' + 1) * ‖τ‖ ^ (M' + 1)) := by positivity
      nlinarith
    calc ‖last + ρ‖ ≤ ‖last‖ + ‖ρ‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [hP]
    congr 1
    rw [Finset.sum_range_succ]
    have hs : ∑ k ∈ range (M' + 1), ((bernoulliFun (k + 1) (1 / 4) : ℝ) : ℂ) *
        (-(2 * τ)) ^ k * n69_a_Li k (-cexp ζ₀) / ((k + 1).factorial : ℂ) =
        ∑ r ∈ range (M' + 1), (-1 : ℂ) ^ r * ((bernoulliFun (r + 1) (1 / 4) : ℝ) : ℂ) /
          ((r + 1).factorial : ℂ) * (2 * τ) ^ r * n69_a_Li r (-cexp ζ₀) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_pow]; ring
    rw [hs]
    simp only [last]
    ring

/-- **Lemma P402** of v285.

Scope: `τ = t(1 + iσ)`, `t > 0`, `|σ| ≤ 1`, `Q = e^{−2τ}`, the products are `tprod`s as in
`V189.lemmaP184`, `Li_{1−r} = n69_a_Li r` (`Li₁ = −log(1 − z)`, `Li_{s−1} = z·d/dz Li_s`),
`Li₂ = Li2c`, `B_{r+1}(1/4) = bernoulliFun (r + 1) (1/4)`; `M ≥ 1`. Part (1): `|1 + e^{iu −
s(1+iσ)}| > 1/6` on `R` for `s ≥ 0`, the product `(−e^{−τ/2+iu}; Q)_∞` is nonzero and its inverse is
`exp(Li₂(−e^{iu})/(2τ) − Σ_{r<M}(−1)^rB_{r+1}(1/4)/(r+1)!·(2τ)^r Li_{1−r}(−e^{iu}) + R)` with
`|R| ≤ C_M|τ|^M`, `C_M` independent of `u ∈ R`, `σ`, `t` (the text's `−log` is read through `exp`).
Part (2): the same on `u = v + iL`, `|v| ≤ π/2`, for `(e^{−τ/2+iu}; Q)_∞` with `Li_k(e^{iu})`, and
`|1 − e^{iu − s(1+iσ)}| ≥ 1 − 1/φ > 1/3`.
[formalises: v285 Lemma P402] -/
theorem n77_ab2_P402 {M : ℕ} (hM : 1 ≤ M) :
    (∀ u ∈ n77_ab2_R, ∀ σ s : ℝ, |σ| ≤ 1 → 0 ≤ s →
      1 / 6 < ‖1 + cexp (I * u - (s : ℂ) * (1 + σ * I))‖) ∧
    (∃ C : ℝ, ∀ u ∈ n77_ab2_R, ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 →
      ∃ R : ℂ, ‖R‖ ≤ C * ‖(t : ℂ) * (1 + σ * I)‖ ^ M ∧
        (∏' k : ℕ, (1 - (-1) * cexp (-((t : ℂ) * (1 + σ * I)) / 2 + I * u) *
          cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k)) ≠ 0 ∧
        (∏' k : ℕ, (1 - (-1) * cexp (-((t : ℂ) * (1 + σ * I)) / 2 + I * u) *
          cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k))⁻¹ =
          cexp (Li2c (-cexp (I * u)) / (2 * ((t : ℂ) * (1 + σ * I))) - ∑ r ∈ range M,
            (-1 : ℂ) ^ r * ((bernoulliFun (r + 1) (1 / 4) : ℝ) : ℂ) / ((r + 1).factorial : ℂ) *
              (2 * ((t : ℂ) * (1 + σ * I))) ^ r * n69_a_Li r (-cexp (I * u)) + R)) ∧
    (∀ v : ℝ, |v| ≤ π / 2 → ∀ σ s : ℝ, |σ| ≤ 1 → 0 ≤ s →
      1 / 3 < 1 - Real.goldenRatio⁻¹ ∧ 1 - Real.goldenRatio⁻¹ ≤
        ‖1 - cexp (I * ((v : ℂ) + n77_ab2_L * I) - (s : ℂ) * (1 + σ * I))‖) ∧
    (∃ C : ℝ, ∀ v : ℝ, |v| ≤ π / 2 → ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 →
      ∃ R : ℂ, ‖R‖ ≤ C * ‖(t : ℂ) * (1 + σ * I)‖ ^ M ∧
        (∏' k : ℕ, (1 - 1 * cexp (-((t : ℂ) * (1 + σ * I)) / 2 + I * ((v : ℂ) + n77_ab2_L * I)) *
          cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k)) ≠ 0 ∧
        (∏' k : ℕ, (1 - 1 * cexp (-((t : ℂ) * (1 + σ * I)) / 2 + I * ((v : ℂ) + n77_ab2_L * I)) *
          cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k))⁻¹ =
          cexp (Li2c (cexp (I * ((v : ℂ) + n77_ab2_L * I))) / (2 * ((t : ℂ) * (1 + σ * I))) -
            ∑ r ∈ range M, (-1 : ℂ) ^ r * ((bernoulliFun (r + 1) (1 / 4) : ℝ) : ℂ) /
              ((r + 1).factorial : ℂ) * (2 * ((t : ℂ) * (1 + σ * I))) ^ r *
                n69_a_Li r (cexp (I * ((v : ℂ) + n77_ab2_L * I))) + R)) := by
  have hφ := Real.one_lt_goldenRatio
  have hφ0 := Real.goldenRatio_pos
  refine ⟨fun u hu σ s hσ hs ↦ n77_ab2_sixth hu hσ hs, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := n77_ab2_em_tau (η := 1 / 5) (B := n77_ab2_L) (by norm_num) hM
    refine ⟨C, fun u hu t σ ht hσ ↦ ?_⟩
    obtain ⟨R, hR, hP⟩ := hC (I * u) t σ ht hσ (n77_ab2_hyp_R hu ht hσ)
    have e : (∏' k : ℕ, (1 - (-1) * cexp (-((t : ℂ) * (1 + σ * I)) / 2 + I * u) *
          cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k)) =
        ∏' k : ℕ, (1 + cexp (I * u - 2 * ((t : ℂ) * (1 + σ * I)) * ((1 / 4 : ℝ) : ℂ)) *
          cexp (-(2 * ((t : ℂ) * (1 + σ * I)))) ^ k) := by
      congr 1; funext k; push_cast; ring_nf
    rw [e, hP]
    refine ⟨R, hR, Complex.exp_ne_zero _, ?_⟩
    rw [← Complex.exp_neg]; congr 1; ring
  · intro v hv σ s hσ hs
    have hi : Real.goldenRatio⁻¹ < 2 / 3 := by
      rw [inv_lt_comm₀ hφ0 (by norm_num)]
      have : (3 : ℝ) / 2 < Real.goldenRatio := by
        rw [Real.goldenRatio]
        have : (2 : ℝ) < √5 := by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      linarith
    refine ⟨by linarith, ?_⟩
    have hw : ‖cexp (I * ((v : ℂ) + n77_ab2_L * I) - (s : ℂ) * (1 + σ * I))‖ ≤
        Real.goldenRatio⁻¹ := by
      rw [Complex.norm_exp]
      have : (I * ((v : ℂ) + n77_ab2_L * I) - (s : ℂ) * (1 + σ * I)).re = -n77_ab2_L - s := by
        simp [mul_re]
      rw [this, show Real.goldenRatio⁻¹ = Real.exp (-n77_ab2_L) by
        rw [Real.exp_neg, n77_ab2_L, Real.exp_log hφ0]]
      exact Real.exp_le_exp.2 (by linarith)
    have := norm_sub_norm_le (1 : ℂ) (cexp (I * ((v : ℂ) + n77_ab2_L * I) - (s : ℂ) *
      (1 + σ * I)))
    rw [norm_one] at this
    linarith
  · obtain ⟨C, hC⟩ := n77_ab2_em_tau (η := n77_ab2_L) (B := 0) n77_ab2_L_pos hM
    refine ⟨C, fun v hv t σ ht hσ ↦ ?_⟩
    set ζ₀ : ℂ := I * ((v : ℂ) + n77_ab2_L * I) + π * I
    have hyp : n77_ab2_hyp n77_ab2_L 0 (2 * ((t : ℂ) * (1 + σ * I))) ζ₀ := by
      intro y hy
      have hr : (ζ₀ - 2 * ((t : ℂ) * (1 + σ * I)) * (y : ℂ)).re = -n77_ab2_L - 2 * t * y := by
        simp [ζ₀, mul_re]
      have hL := n77_ab2_L_pos
      have hty : 0 ≤ 2 * t * y := by positivity
      refine ⟨fun m ↦ ?_, by rw [hr]; linarith, n77_ab2_slit (Or.inl (by rw [hr]; linarith))⟩
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      have : (ζ₀ - 2 * ((t : ℂ) * (1 + σ * I)) * (y : ℂ) - π * I * (2 * m + 1)).re =
          -n77_ab2_L - 2 * t * y := by
        rw [sub_re, hr]; simp [mul_re]
      rw [this, abs_of_neg (by linarith)]; linarith
    obtain ⟨R, hR, hP⟩ := hC ζ₀ t σ ht hσ hyp
    have hneg : -cexp ζ₀ = cexp (I * ((v : ℂ) + n77_ab2_L * I)) := by
      simp only [ζ₀]; rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have e : (∏' k : ℕ, (1 - 1 * cexp (-((t : ℂ) * (1 + σ * I)) / 2 +
          I * ((v : ℂ) + n77_ab2_L * I)) * cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k)) =
        ∏' k : ℕ, (1 + cexp (ζ₀ - 2 * ((t : ℂ) * (1 + σ * I)) * ((1 / 4 : ℝ) : ℂ)) *
          cexp (-(2 * ((t : ℂ) * (1 + σ * I)))) ^ k) := by
      congr 1; funext k
      have : cexp (ζ₀ - 2 * ((t : ℂ) * (1 + σ * I)) * ((1 / 4 : ℝ) : ℂ)) =
          -cexp (-((t : ℂ) * (1 + σ * I)) / 2 + I * ((v : ℂ) + n77_ab2_L * I)) := by
        rw [show ζ₀ - 2 * ((t : ℂ) * (1 + σ * I)) * ((1 / 4 : ℝ) : ℂ) =
          (I * ((v : ℂ) + n77_ab2_L * I) - 2 * ((t : ℂ) * (1 + σ * I)) * ((1 / 4 : ℝ) : ℂ)) +
            π * I by simp only [ζ₀]; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
          neg_inj]
        congr 1; push_cast; ring
      rw [this, show -2 * ((t : ℂ) * (1 + σ * I)) = -(2 * ((t : ℂ) * (1 + σ * I))) by ring]
      ring
    rw [e, hP, hneg]
    refine ⟨R, hR, Complex.exp_ne_zero _, ?_⟩
    rw [← Complex.exp_neg]; congr 1; ring

end MockTheta.N77
