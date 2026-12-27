module

public import MockTheta.N77AB3Seg
public import MockTheta.N77AB3Frame
public import MockTheta.N77AB1P403a
public import MockTheta.N71F2Side
public import MockTheta.N71FExpo
import Mathlib.Tactic

/-!
# The sector at `q = i` for `g(n)` (v285 Theorem 329)

With `t = t_n = (V/(16n))^{1/2}`, `τ = t(1 + iσ)`, `|σ| ≤ λ = √15`, Lemma P403 (1) with `J = 1`
gives `G(−1; ie^{−τ}) = −e^{iV/(8τ)}(d⁺₀ + ε) + 𝔈` for `σ ≥ 0` and
`= e^{−iV/(8τ)}(d⁻₀ + ε) + 𝔈` for `σ ≤ 0`, `|ε| ≤ C|τ|`, `|𝔈| ≤ Ct^{−C}e^{0.00875/t}`. Against
the model `−d⁺₀e^{iV/(8τ)+nτ} + d⁻₀e^{−iV/(8τ)+nτ}` on the whole segment, the term with `ε`
integrates to `O(t^{5/2}e^{V/(8t)})` (the Gaussian bound `n71_f2_expo`), the others to
`O(t^{−k}e^{0.1265/t})`; the model integrals are `𝔅₀(±iV/8, n)` up to the arcs of radius `4t`
(`n77_ab3_seg`, exponent `V/32 + V/16`). So (`n77_ab3_sector_i`)

  `(t/2π)∫_{−λ}^{λ} G(−1; ie^{−τ})e^{nτ}dσ = −d⁺₀𝔅₀(iV/8, n) + d⁻₀𝔅₀(−iV/8, n)
    + O(t^{5/2}e^{V/(8t)})`.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.V224 MockTheta.V215 MockTheta.Z7 MockTheta.N71

lemma n77_ab3_eventually_t {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 ≤ n ∧ n71_f_t n ≤ ε := by
  refine ⟨max 1 ⌈Vcl / (16 * ε ^ 2)⌉₊, fun n hn ↦ ⟨le_of_max_le_left hn, n71_f_t_le hε ?_⟩⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)

/-- `t^{−k}e^{0.1265/t} ≤ A·t^{5/2}e^{V/(8t)}` for `0 < t ≤ 1`. -/
lemma n77_ab3_absorb (k : ℕ) : ∃ A : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    (1 / t) ^ k * Real.exp (0.1265 / t) ≤ A * (√t * t ^ 2 * Real.exp (Vcl / (8 * t))) := by
  set δ := Vcl / 8 - 0.1265
  have hδ : 0 < δ := by have := n71_f_X_lt; simp only [δ]; linarith
  refine ⟨(k + 3).factorial / δ ^ (k + 3), fun t ht ht1 ↦ ?_⟩
  have hx := Real.pow_div_factorial_le_exp (x := δ * (1 / t)) (by positivity) (k + 3)
  rw [div_le_iff₀ (by positivity), mul_pow] at hx
  have hE : Real.exp (δ * (1 / t)) * Real.exp (0.1265 / t) = Real.exp (Vcl / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; simp only [δ]; field_simp; ring
  have hkey : (1 / t) ^ (k + 3) ≤ (k + 3).factorial / δ ^ (k + 3) * Real.exp (δ * (1 / t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have hp : (1 / t) ^ k = (1 / t) ^ (k + 3) * t ^ 3 := by
    rw [pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel ht.ne', one_pow, mul_one]
  have ht3 : t ^ 3 ≤ √t * t ^ 2 := by
    have : t ≤ √t := (Real.le_sqrt ht.le ht.le).2 (by nlinarith)
    nlinarith [sq_nonneg t]
  calc (1 / t) ^ k * Real.exp (0.1265 / t)
      = (1 / t) ^ (k + 3) * t ^ 3 * Real.exp (0.1265 / t) := by rw [hp]
    _ ≤ (k + 3).factorial / δ ^ (k + 3) * Real.exp (δ * (1 / t)) * (√t * t ^ 2) *
          Real.exp (0.1265 / t) := by gcongr
    _ = (k + 3).factorial / δ ^ (k + 3) *
          (√t * t ^ 2 * (Real.exp (δ * (1 / t)) * Real.exp (0.1265 / t))) := by ring
    _ = _ := by rw [hE]

/-- `Re(iα/τ) = ασ/(t(1 + σ²))`. -/
lemma n77_ab3_re_Ia {t : ℝ} (ht : 0 < t) (α σ : ℝ) :
    (I * (α : ℂ) / N44.n44_tau t σ).re = α * σ / (t * (1 + σ ^ 2)) := by
  rw [show N44.n44_tau t σ = (t : ℂ) + ((t * σ : ℝ) : ℂ) * I by
    rw [N44.n44_tau]; push_cast; ring, n71_f2_re_div]
  field_simp

/-- `G(−1; ie^{−τ}) = g_{−1}(τ − iπ/2)`. -/
lemma n77_ab3_Gi_eq {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    Gs (-1) (I * cexp (-N44.n44_tau t σ)) = gc (-1) (N44.n44_tau t σ - (π / 2 : ℝ) * I) := by
  have hre : 0 < (N44.n44_tau t σ - (π / 2 : ℝ) * I).re := by simpa [N44.n44_tau] using ht
  rw [← n77_ab1_Gs_eq_gc hre]
  congr 1
  rw [show -(N44.n44_tau t σ - (π / 2 : ℝ) * I) = -N44.n44_tau t σ + (π / 2 : ℝ) * I by ring,
    Complex.exp_add]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]; ring

lemma n77_ab3_continuous_Gi {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Continuous fun σ : ℝ ↦ Gs (-1) (I * cexp (-N44.n44_tau t σ)) * cexp (n * N44.n44_tau t σ) := by
  simp_rw [n77_ab3_Gi_eq ht]
  have h : Continuous fun σ : ℝ ↦ gc (-1) (N44.n44_tau t σ - (π / 2 : ℝ) * I) :=
    (continuousOn_gc' (by simp)).comp_continuous (by unfold N44.n44_tau; fun_prop) fun σ ↦ by
      change 0 < (N44.n44_tau t σ - (π / 2 : ℝ) * I).re; simpa [N44.n44_tau] using ht
  unfold N44.n44_tau at *; fun_prop

/-- One point of the sector against the model. -/
lemma n77_ab3_pt {t σ s : ℝ} (ht : 0 < t) (hs : s ^ 2 = 1) (hσ2 : σ ^ 2 ≤ 15)
    (hsσ : 0 ≤ s * σ) {n : ℕ} (hn : (n : ℝ) * t ^ 2 = Vcl / 16) {A A' d d' ε E G : ℂ}
    {c1 c2 : ℝ}
    (hA : (A / N44.n44_tau t σ).re = s * (Vcl * σ / (8 * t * (1 + σ ^ 2))))
    (hA' : (A' / N44.n44_tau t σ).re = -(s * (Vcl * σ / (8 * t * (1 + σ ^ 2)))))
    (hG : G = cexp (A / N44.n44_tau t σ) * (d + ε) + E) (hε : ‖ε‖ ≤ c1) (hE : ‖E‖ ≤ c2) :
    ‖G * cexp (n * N44.n44_tau t σ) - (d * bI A n 0 (N44.n44_tau t σ) +
        d' * bI A' n 0 (N44.n44_tau t σ))‖ ≤
      c1 * Real.exp (Vcl / (8 * t) + -(Vcl / (256 * t)) * (σ - s) ^ 2) +
        c2 * Real.exp (Vcl / (16 * t)) + ‖d'‖ * Real.exp (Vcl / (16 * t)) := by
  set τ := N44.n44_tau t σ
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := by field_simp; linarith
  have hre : ((n : ℂ) * τ).re = n * t := by simp [τ, N44.n44_tau]
  have he : G * cexp (n * τ) - (d * bI A n 0 τ + d' * bI A' n 0 τ) =
      cexp (A / τ + n * τ) * ε + E * cexp (n * τ) - d' * cexp (A' / τ + n * τ) := by
    rw [hG]; simp only [bI, pow_zero, mul_one, Complex.exp_add]; push_cast; ring
  rw [he]
  have h1 : ‖cexp (A / τ + n * τ)‖ ≤
      Real.exp (Vcl / (8 * t) + -(Vcl / (256 * t)) * (σ - s) ^ 2) := by
    rw [Complex.norm_exp, add_re, hA, hre]
    exact Real.exp_le_exp.2 (n71_f2_expo ht hs hσ2 hn)
  have h2 : ‖cexp (n * τ)‖ = Real.exp (Vcl / (16 * t)) := by rw [Complex.norm_exp, hre, hnt]
  have h3 : ‖cexp (A' / τ + n * τ)‖ ≤ Real.exp (Vcl / (16 * t)) := by
    rw [Complex.norm_exp, add_re, hA', hre, hnt]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) := by
      rw [show s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) = Vcl * (s * σ) / (8 * t * (1 + σ ^ 2)) by
        ring]
      have := n71_f_Vpos
      positivity
    linarith
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans hε
  calc ‖cexp (A / τ + n * τ) * ε + E * cexp (n * τ) - d' * cexp (A' / τ + n * τ)‖
      ≤ ‖cexp (A / τ + n * τ) * ε‖ + ‖E * cexp (n * τ)‖ +
          ‖d' * cexp (A' / τ + n * τ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖cexp (A / τ + n * τ)‖ * ‖ε‖ + ‖E‖ * Real.exp (Vcl / (16 * t)) +
          ‖d'‖ * ‖cexp (A' / τ + n * τ)‖ := by rw [norm_mul, norm_mul, norm_mul, h2]
    _ ≤ Real.exp (Vcl / (8 * t) + -(Vcl / (256 * t)) * (σ - s) ^ 2) * c1 +
          c2 * Real.exp (Vcl / (16 * t)) + ‖d'‖ * Real.exp (Vcl / (16 * t)) := by
        gcongr
    _ = _ := by ring

/-- `‖∫_a^b h‖ ≤ α√(π/c) + β(b − a)` when `‖h‖ ≤ αe^{−c(σ−s)²} + β` on `[a, b]`. -/
lemma n77_ab3_int_le {a b s c α β : ℝ} (hab : a ≤ b) (hc : 0 < c) (hα : 0 ≤ α) {h : ℝ → ℂ}
    (hb : ∀ σ ∈ Icc a b, ‖h σ‖ ≤ α * Real.exp (-c * (σ - s) ^ 2) + β) :
    ‖∫ σ in a..b, h σ‖ ≤ α * √(π / c) + β * (b - a) := by
  have hg : Continuous fun σ : ℝ ↦ α * Real.exp (-c * (σ - s) ^ 2) + β := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun σ hσ ↦
    hb σ ⟨hσ.1.le, hσ.2⟩) (hg.intervalIntegrable a b)).trans ?_
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun σ : ℝ ↦
      α * Real.exp (-c * (σ - s) ^ 2)).intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have := n71_f2_gauss (s := s) hc hab
  nlinarith

/-- `Re(A/z) ≤ |A|/R` on `|z| = R`. -/
lemma n77_ab3_re_div_le (A : ℂ) {z : ℂ} {R : ℝ} (_hR : 0 < R) (hz : ‖z‖ = R) :
    (A / z).re ≤ ‖A‖ / R := by
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_div, hz]

lemma n77_ab3_sqrt16 : √(1 + √15 ^ 2) = 4 := by
  rw [Real.sq_sqrt (by norm_num), show (1 : ℝ) + 15 = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The model segment at `q = ±i`: `(t/2π)∫_{−λ}^{λ}e^{A/τ+nτ}dσ = 𝔅₀(A, n) + O(4te^{V/(32t)+nt})`
for `|A| = V/8`. -/
lemma n77_ab3_seg_i {A : ℂ} (hA : ‖A‖ = Vcl / 8) {n : ℝ} (hn : 0 ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖((t / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√15)..√15, bI A n 0 (N44.n44_tau t σ)) -
        z7_bess A n 0‖ ≤ 4 * t * Real.exp (Vcl / (32 * t) + n * t) := by
  have h := n77_ab3_seg A hn 0 (μ := √15) (a := Vcl / (32 * t)) ht (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) fun z hz _ ↦ by
      rw [n77_ab3_sqrt16] at hz
      refine (n77_ab3_re_div_le A (by positivity) hz).trans (le_of_eq ?_)
      rw [hA]; field_simp; ring
  rw [n77_ab3_sqrt16, pow_one, mul_comm t 4] at h
  exact h

set_option maxHeartbeats 1000000 in
-- one long assembly of the pointwise, Gaussian and segment bounds
/-- **The sector at `q = i`** for `g(n)`:
`|(t/2π)∫_{−λ}^{λ} G(−1; ie^{−τ})e^{nτ}dσ − (−d⁺₀𝔅₀(iV/8, n) + d⁻₀𝔅₀(−iV/8, n))|
  ≤ K·t^{5/2}e^{V/(8t)}`, `t = t_n`, for large `n`. -/
theorem n77_ab3_sector_i : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√15)..√15,
        Gs (-1) (I * cexp (-N44.n44_tau (n71_f_t n) σ)) * cexp (n * N44.n44_tau (n71_f_t n) σ)) -
      (-N48.n48_dp227 0 * z7_bess (I * ((Vcl / 8 : ℝ) : ℂ)) n 0 +
        N48.n48_dm227 0 * z7_bess (-(I * ((Vcl / 8 : ℝ) : ℂ))) n 0)‖ ≤
      K * (√(n71_f_t n) * n71_f_t n ^ 2 * Real.exp (Vcl / (8 * n71_f_t n))) := by
  obtain ⟨t₀, C, ht₀, hP⟩ := n77_ab1_P403a.2.2 1 le_rfl
  have hV := n71_f_Vpos
  set k := ⌈|C|⌉₊
  obtain ⟨A₁, hA₁⟩ := n77_ab3_absorb (k + 1)
  obtain ⟨A₂, hA₂⟩ := n77_ab3_absorb 1
  obtain ⟨N₀, hN₀⟩ := n77_ab3_eventually_t (lt_min ht₀ (by norm_num : (0 : ℝ) < 1 / 64))
  set dp := N48.n48_dp227 0
  set dm := N48.n48_dm227 0
  set D := ‖dp‖ + ‖dm‖
  set G := 16 * √(π / Vcl)
  refine ⟨2 * (|C| * 4 * G) + 2 * √15 * (|C| + D) * |A₁| + 4 * D * |A₂|, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n hn
  have ht := n71_f_t_pos hn1
  have hnt2 := n71_f_t_sq hn1
  generalize n71_f_t n = t at ht htε hnt2 ⊢
  have htt₀ : t ≤ t₀ := htε.trans (min_le_left _ _)
  have ht64 : t ≤ 1 / 64 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := by field_simp; linarith
  have h15 : (0 : ℝ) ≤ √15 := Real.sqrt_nonneg _
  set Ap : ℂ := I * ((Vcl / 8 : ℝ) : ℂ)
  have hAp : ‖Ap‖ = Vcl / 8 := by
    simp only [Ap, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have hAm : ‖-Ap‖ = Vcl / 8 := by rw [norm_neg, hAp]
  set f : ℝ → ℂ := fun σ ↦ -dp * bI Ap n 0 (N44.n44_tau t σ) + dm * bI (-Ap) n 0 (N44.n44_tau t σ)
  set Gi : ℝ → ℂ := fun σ ↦
    Gs (-1) (I * cexp (-N44.n44_tau t σ)) * cexp (n * N44.n44_tau t σ)
  have hcb : ∀ A : ℂ, Continuous fun σ : ℝ ↦ bI A n 0 (N44.n44_tau t σ) := fun A ↦ by
    have := (n77_ab3_continuous_Gi ht n)
    simp only [bI, pow_zero, mul_one]
    refine Continuous.cexp (Continuous.add ?_ (by unfold N44.n44_tau; fun_prop))
    refine Continuous.div continuous_const (by unfold N44.n44_tau; fun_prop) fun σ h ↦ ?_
    have := congrArg Complex.re h
    simp [N44.n44_tau] at this; linarith
  have hfc : Continuous f := by
    simp only [f]; exact (continuous_const.mul (hcb Ap)).add (continuous_const.mul (hcb (-Ap)))
  have hGc : Continuous Gi := n77_ab3_continuous_Gi ht n
  have hii : ∀ a b, IntervalIntegrable (fun σ ↦ Gi σ - f σ) volume a b := fun a b ↦
    (hGc.sub hfc).intervalIntegrable a b
  -- the pointwise bounds
  have hre : ∀ σ : ℝ, (Ap / N44.n44_tau t σ).re = 1 * (Vcl * σ / (8 * t * (1 + σ ^ 2))) :=
    fun σ ↦ by rw [n77_ab3_re_Ia ht]; field_simp
  have hre' : ∀ σ : ℝ, (-Ap / N44.n44_tau t σ).re = -(1 * (Vcl * σ / (8 * t * (1 + σ ^ 2)))) :=
    fun σ ↦ by rw [neg_div, Complex.neg_re, hre]
  set c1 := |C| * (4 * t)
  set c2 := |C| * (t ^ k)⁻¹ * Real.exp (0.00875 / t)
  have hεb : ∀ σ : ℝ, |σ| ≤ √15 → ∀ ε : ℂ, ‖ε‖ ≤ C * ‖N44.n44_tau t σ‖ ^ 1 → ‖ε‖ ≤ c1 :=
    fun σ hσ ε h ↦ by
      rw [pow_one] at h
      exact h.trans (by
        calc C * ‖N44.n44_tau t σ‖ ≤ |C| * ‖N44.n44_tau t σ‖ := by
              gcongr; exact le_abs_self C
          _ ≤ c1 := mul_le_mul_of_nonneg_left (N44.n44_norm_tau_le ht hσ) (abs_nonneg C))
  have hEb : ∀ E : ℂ, ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t) → ‖E‖ ≤ c2 :=
    fun E h ↦ h.trans (mul_le_mul_of_nonneg_right (n71_f2_rpow_le ht ht1) (Real.exp_pos _).le)
  have hsq : ∀ σ : ℝ, |σ| ≤ √15 → σ ^ 2 ≤ 15 := fun σ hσ ↦ by
    have := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
    rwa [Real.sq_sqrt (by norm_num)] at this
  set c := Vcl / (256 * t) with hcdef
  have hc : 0 < c := by positivity
  have hsplit_exp : ∀ σ s : ℝ, c1 * Real.exp (Vcl / (8 * t) + -(Vcl / (256 * t)) * (σ - s) ^ 2) =
      c1 * Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - s) ^ 2) := fun σ s ↦ by
    rw [Real.exp_add, hcdef]; ring
  have hpos : ∀ σ ∈ Icc 0 √15, ‖Gi σ - f σ‖ ≤
      c1 * Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - 1) ^ 2) +
        (c2 + D) * Real.exp (Vcl / (16 * t)) := fun σ hσ ↦ by
    have hσa : |σ| ≤ √15 := abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩
    obtain ⟨ε, E, he, hε, hE⟩ := (hP t σ ht htt₀).1 hσ.1 hσ.2
    have h := n77_ab3_pt (s := 1) ht (by norm_num) (hsq σ hσa) (by linarith [hσ.1]) hnt2
      (G := Gs (-1) (I * cexp (-N44.n44_tau t σ))) (c1 := c1) (c2 := c2) (A := Ap) (A' := -Ap)
      (d := -dp) (d' := dm) (ε := -ε) (E := E) (hre σ) (hre' σ)
      (by rw [he]; simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
          rw [show I * (Vcl : ℂ) / (8 * N44.n44_tau t σ) = Ap / N44.n44_tau t σ by
            simp only [Ap]; push_cast; ring]
          ring)
      (by rw [norm_neg]; exact hεb σ hσa ε hε) (hEb E hE)
    refine (h.trans_eq (by rw [hsplit_exp])).trans ?_
    have : ‖dm‖ ≤ D := by simp only [D]; linarith [norm_nonneg dp]
    nlinarith [Real.exp_pos (Vcl / (16 * t))]
  have hneg : ∀ σ ∈ Icc (-√15) 0, ‖Gi σ - f σ‖ ≤
      c1 * Real.exp (Vcl / (8 * t)) * Real.exp (-c * (σ - -1) ^ 2) +
        (c2 + D) * Real.exp (Vcl / (16 * t)) := fun σ hσ ↦ by
    have hσa : |σ| ≤ √15 := abs_le.2 ⟨hσ.1, by linarith [hσ.2]⟩
    obtain ⟨ε, E, he, hε, hE⟩ := (hP t σ ht htt₀).2 hσ.1 hσ.2
    have h := n77_ab3_pt (s := -1) ht (by norm_num) (hsq σ hσa) (by linarith [hσ.2]) hnt2
      (G := Gs (-1) (I * cexp (-N44.n44_tau t σ))) (c1 := c1) (c2 := c2) (A := -Ap) (A' := Ap)
      (d := dm) (d' := -dp) (ε := ε) (E := E)
      (by rw [hre' σ]; ring) (by rw [hre σ]; ring)
      (by rw [he]; simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
          rw [show -(I * (Vcl : ℂ)) / (8 * N44.n44_tau t σ) = -Ap / N44.n44_tau t σ by
            simp only [Ap]; push_cast; ring])
      (hεb σ hσa ε hε) (hEb E hE)
    rw [norm_neg] at h
    replace h := h.trans_eq (by rw [hsplit_exp])
    have hf : Gi σ - f σ = Gs (-1) (I * cexp (-N44.n44_tau t σ)) * cexp (n * N44.n44_tau t σ) -
        (dm * bI (-Ap) n 0 (N44.n44_tau t σ) + -dp * bI Ap n 0 (N44.n44_tau t σ)) := by
      simp only [Gi, f]; ring
    rw [hf]
    refine h.trans ?_
    have : ‖dp‖ ≤ D := by simp only [D]; linarith [norm_nonneg dm]
    nlinarith [Real.exp_pos (Vcl / (16 * t))]
  have hc1 : 0 ≤ c1 * Real.exp (Vcl / (8 * t)) := by positivity
  have hI1 := n77_ab3_int_le (by linarith) hc hc1 hpos
  have hI2 := n77_ab3_int_le (by linarith) hc hc1 hneg
  -- the model
  have hS1 := n77_ab3_seg_i hAp (Nat.cast_nonneg n) ht
  have hS2 := n77_ab3_seg_i hAm (Nat.cast_nonneg n) ht
  -- assembling
  set T : ℂ := ((t / (2 * π) : ℝ) : ℂ)
  set Ip := ∫ σ in (-√15)..√15, bI Ap n 0 (N44.n44_tau t σ)
  set Im := ∫ σ in (-√15)..√15, bI (-Ap) n 0 (N44.n44_tau t σ)
  set R1 := ∫ σ in (-√15)..0, (Gi σ - f σ)
  set R2 := ∫ σ in (0 : ℝ)..√15, (Gi σ - f σ)
  have hint : (∫ σ in (-√15)..√15, Gi σ) = -dp * Ip + dm * Im + (R1 + R2) := by
    have h1 : (∫ σ in (-√15)..√15, Gi σ) = (∫ σ in (-√15)..√15, f σ) +
        ∫ σ in (-√15)..√15, (Gi σ - f σ) := by
      rw [← intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hii _ _)]
      congr 1; funext σ; ring
    have h2 : (∫ σ in (-√15)..√15, f σ) = -dp * Ip + dm * Im := by
      have hc1 : Continuous fun σ : ℝ ↦ -dp * bI Ap n 0 (N44.n44_tau t σ) :=
        continuous_const.mul (hcb Ap)
      have hc2 : Continuous fun σ : ℝ ↦ dm * bI (-Ap) n 0 (N44.n44_tau t σ) :=
        continuous_const.mul (hcb (-Ap))
      simp only [f]
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals (hii (-√15) 0) (hii 0 √15)]
  have hid : T * (∫ σ in (-√15)..√15, Gi σ) - (-dp * z7_bess Ap n 0 + dm * z7_bess (-Ap) n 0) =
      -dp * (T * Ip - z7_bess Ap n 0) + dm * (T * Im - z7_bess (-Ap) n 0) + T * (R1 + R2) := by
    rw [hint]; ring
  change ‖T * (∫ σ in (-√15)..√15, Gi σ) - (-dp * z7_bess Ap n 0 + dm * z7_bess (-Ap) n 0)‖ ≤ _
  rw [hid]
  have hT : ‖T‖ = t / (2 * π) := by
    simp only [T]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hT1 : t / (2 * π) ≤ t := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  -- the exponents
  have hX1 : Real.exp (Vcl / (32 * t) + n * t) ≤ (1 / t) ^ 1 * Real.exp (0.1265 / t) := by
    rw [hnt, pow_one]
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have : Real.exp (Vcl / (32 * t) + Vcl / (16 * t)) ≤ Real.exp (0.1265 / t) := by
      refine Real.exp_le_exp.2 ?_
      rw [show Vcl / (32 * t) + Vcl / (16 * t) = 3 * Vcl / 32 / t by field_simp; ring]
      gcongr; have := Vcl_le'; linarith
    nlinarith [Real.exp_pos (0.1265 / t)]
  have hX2 : (c2 + D) * Real.exp (Vcl / (16 * t)) ≤
      (|C| + D) * ((1 / t) ^ k * Real.exp (0.1265 / t)) := by
    have hk1 : (t ^ k)⁻¹ = (1 / t) ^ k := by rw [one_div_pow, one_div]
    have h1t : 1 ≤ (1 / t) ^ k := one_le_pow₀ (by rw [le_div_iff₀ ht]; linarith)
    have e1 : Real.exp (0.00875 / t) * Real.exp (Vcl / (16 * t)) ≤ Real.exp (0.1265 / t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      rw [show 0.00875 / t + Vcl / (16 * t) = (0.00875 + Vcl / 16) / t by rw [add_div]; ring]
      gcongr; have := Vcl_le'; linarith
    have e2 : Real.exp (Vcl / (16 * t)) ≤ Real.exp (0.1265 / t) := by
      refine Real.exp_le_exp.2 ?_
      rw [show Vcl / (16 * t) = Vcl / 16 / t by ring]
      gcongr; have := Vcl_le'; linarith
    simp only [c2, hk1]
    have hD : 0 ≤ D := by positivity
    calc (|C| * (1 / t) ^ k * Real.exp (0.00875 / t) + D) * Real.exp (Vcl / (16 * t))
        = |C| * (1 / t) ^ k * (Real.exp (0.00875 / t) * Real.exp (Vcl / (16 * t))) +
            D * Real.exp (Vcl / (16 * t)) := by ring
      _ ≤ |C| * (1 / t) ^ k * Real.exp (0.1265 / t) +
            D * ((1 / t) ^ k * Real.exp (0.1265 / t)) := by
          gcongr
          nlinarith [Real.exp_pos (0.1265 / t)]
      _ = _ := by ring
  have hk1 : (1 / t) ^ k ≤ (1 / t) ^ (k + 1) :=
    pow_le_pow_right₀ (by rw [le_div_iff₀ ht]; linarith) (Nat.le_succ k)
  set U := √t * t ^ 2 * Real.exp (Vcl / (8 * t))
  have hU0 : 0 ≤ U := by positivity
  have hG1 : t * (c1 * Real.exp (Vcl / (8 * t)) * √(π / c)) = |C| * 4 * G * U := by
    simp only [c1, c, G, U]
    rw [show π / (Vcl / (256 * t)) = 256 * (π / Vcl) * t by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show √256 = 16 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
    ring
  have hsq15 : √15 - 0 = √15 := sub_zero _
  rw [hsq15] at hI1
  rw [show (0 : ℝ) - -√15 = √15 by ring] at hI2
  have hR : t * ‖R1 + R2‖ ≤ 2 * (|C| * 4 * G) * U + 2 * √15 * (|C| + D) * |A₁| * U := by
    have h1 := hA₁ t ht ht1
    have hR12 : ‖R1 + R2‖ ≤ 2 * (c1 * Real.exp (Vcl / (8 * t)) * √(π / c)) +
        2 * ((c2 + D) * Real.exp (Vcl / (16 * t)) * √15) := by
      refine (norm_add_le _ _).trans ?_; linarith
    calc t * ‖R1 + R2‖ ≤ t * (2 * (c1 * Real.exp (Vcl / (8 * t)) * √(π / c)) +
          2 * ((c2 + D) * Real.exp (Vcl / (16 * t)) * √15)) := by gcongr
      _ = 2 * (|C| * 4 * G * U) + 2 * √15 * (t * ((c2 + D) * Real.exp (Vcl / (16 * t)))) := by
          rw [← hG1]; ring
      _ ≤ 2 * (|C| * 4 * G * U) + 2 * √15 * (1 * ((|C| + D) * ((1 / t) ^ (k + 1) *
            Real.exp (0.1265 / t)))) := by
          have hY : (c2 + D) * Real.exp (Vcl / (16 * t)) ≤
              (|C| + D) * ((1 / t) ^ (k + 1) * Real.exp (0.1265 / t)) :=
            hX2.trans (by gcongr)
          have hX0 : 0 ≤ (c2 + D) * Real.exp (Vcl / (16 * t)) := by positivity
          have h15' : 0 ≤ 2 * √15 := by positivity
          have := mul_le_mul_of_nonneg_left (mul_le_mul ht1 hY hX0 zero_le_one) h15'
          linarith
      _ ≤ 2 * (|C| * 4 * G) * U + 2 * √15 * (|C| + D) * (|A₁| * U) := by
          rw [one_mul]
          have : (1 / t) ^ (k + 1) * Real.exp (0.1265 / t) ≤ |A₁| * U :=
            h1.trans (by gcongr; exact le_abs_self _)
          have h0 : 0 ≤ 2 * √15 * (|C| + D) := by positivity
          have := mul_le_mul_of_nonneg_left this h0
          linarith
      _ = _ := by ring
  have hM : ‖dp‖ * ‖T * Ip - z7_bess Ap n 0‖ + ‖dm‖ * ‖T * Im - z7_bess (-Ap) n 0‖ ≤
      4 * D * |A₂| * U := by
    have h2 := hA₂ t ht ht1
    have hb : 4 * t * Real.exp (Vcl / (32 * t) + n * t) ≤ 4 * (|A₂| * U) := by
      have h3 : t * Real.exp (Vcl / (32 * t) + n * t) ≤ Real.exp (Vcl / (32 * t) + n * t) :=
        mul_le_of_le_one_left (Real.exp_pos _).le ht1
      have h4 : (1 / t) ^ 1 * Real.exp (0.1265 / t) ≤ |A₂| * U :=
        h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hU0)
      linarith [hX1.trans h4]
    calc ‖dp‖ * ‖T * Ip - z7_bess Ap n 0‖ + ‖dm‖ * ‖T * Im - z7_bess (-Ap) n 0‖
        ≤ ‖dp‖ * (4 * (|A₂| * U)) + ‖dm‖ * (4 * (|A₂| * U)) := by
          gcongr
          · exact hS1.trans hb
          · exact hS2.trans hb
      _ = _ := by simp only [D]; ring
  calc ‖-dp * (T * Ip - z7_bess Ap n 0) + dm * (T * Im - z7_bess (-Ap) n 0) + T * (R1 + R2)‖
      ≤ ‖dp‖ * ‖T * Ip - z7_bess Ap n 0‖ + ‖dm‖ * ‖T * Im - z7_bess (-Ap) n 0‖ +
          ‖T‖ * ‖R1 + R2‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_mul, norm_mul, norm_neg]
        · rw [norm_mul]
    _ ≤ 4 * D * |A₂| * U + t * ‖R1 + R2‖ := by
        rw [hT]; gcongr
    _ ≤ _ := by linarith

end MockTheta.N77
