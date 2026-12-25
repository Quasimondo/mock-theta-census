module

public import MockTheta.N75AThm203a
import Mathlib.Tactic

/-!
# v193 Theorem 203: the values of `Ψ` at the roots of unity

For `ζ = e(−h/N)` (`N, h ≥ 1`) and `y = N/h` the radial limit `Ψ(ζ) = lim_{t→0+} Ψ(ζe^{−t})`
exists and

    Ψ(ζ)·ζ^{1/24} = −2e^{iπ/4}·(y/3)^{1/2}·𝒢(N, h) + Λ(y),

    𝒢(N, h) = −(1/(6h))·Σ_{r=1}^{6h} r·sin(πr/3)·e(Nr²/(6h)),
    Λ(y) = 2e^{iπ/4}(y/3)^{1/2}·Σ_{k≥1} sin(πk/3)·e^{w_k²}erfc(w_k),  w_k = k(πy/3)^{1/2}e^{iπ/4}

(`n75_thm203`; the series of `Λ` as the limit of its partial sums, `e^{w²}erfc(w)` is
`QSeries.Analytic.erfcx`).
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- `θ = 2πh/N`. -/
def n75_theta (N h : ℕ) : ℝ := 2 * π * h / N

/-- `α₀ = 3τ₀/2`, `τ₀ = iθ`. -/
def n75_alpha0 (N h : ℕ) : ℂ := ((3 * n75_theta N h / 2 : ℝ) : ℂ) * I

/-- `α_t = 3(t + iθ)/2`. -/
def n75_alphat (N h : ℕ) (t : ℝ) : ℂ := 3 * ((t : ℂ) + n75_theta N h * I) / 2

/-- The phase `e(N(k+1)²/(6h))`. -/
def n75_phase (N h : ℕ) (k : ℤ) : ℂ := cexp (2 * π * I * N * (k : ℂ) ^ 2 / (6 * h))

/-- `𝒢(N, h) = −(1/(6h))·Σ_{r=1}^{6h} r·sin(πr/3)·e(Nr²/(6h))`. -/
def n75_calG (N h : ℕ) : ℂ :=
  -(1 / (6 * (h : ℂ))) * ∑ r ∈ range (6 * h), ((r : ℂ) + 1) * n75_sk r * n75_phase N h ((r : ℤ) + 1)

/-- `w_k = (k+1)(πy/3)^{1/2}e^{iπ/4}`. -/
def n75_wk (y : ℝ) (k : ℕ) : ℂ := ((k : ℂ) + 1) * ((√(π * y / 3) : ℝ) : ℂ) * cexp (π * I / 4)

/-- `Λ(y) = 2e^{iπ/4}(y/3)^{1/2}·Σ_{k≥1} sin(πk/3)·e^{w_k²}erfc(w_k)` (limit of partial sums). -/
def n75_Lam (y : ℝ) : ℂ :=
  2 * cexp (π * I / 4) * ((√(y / 3) : ℝ) : ℂ) *
    limUnder atTop (fun K ↦ ∑ k ∈ range K, n75_sk k * erfcx (n75_wk y k))

lemma n75_theta_pos {N h : ℕ} (hN : 0 < N) (hh : 0 < h) : 0 < n75_theta N h := by
  rw [n75_theta]; positivity

lemma n75_alpha0_ne {N h : ℕ} (hN : 0 < N) (hh : 0 < h) : n75_alpha0 N h ≠ 0 := by
  rw [n75_alpha0]
  exact mul_ne_zero (ofReal_ne_zero.2 (by have := n75_theta_pos hN hh; positivity)) I_ne_zero

lemma n75_alpha0_phase {N h : ℕ} (hN : 0 < N) (hh : 0 < h) (k : ℕ) :
    cexp (-((π : ℂ) ^ 2 / n75_alpha0 N h * ((k : ℂ) + 1) ^ 2)) = n75_phase N h ((k : ℤ) + 1) := by
  rw [n75_phase, n75_alpha0, n75_theta]
  congr 1
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n75_E_eq_aux {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    (π : ℂ) ^ 2 / (3 * ((t : ℂ) + θ * I) / 2) - (π : ℂ) ^ 2 / (((3 * θ / 2 : ℝ) : ℂ) * I) =
      ((2 * π ^ 2 / 3 * t / (θ * (θ ^ 2 + t ^ 2)) : ℝ) : ℂ) * ((θ : ℂ) + t * I) := by
  have ha : 3 * ((t : ℂ) + θ * I) / 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this; linarith
  have hb : ((3 * θ / 2 : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 (by positivity)) I_ne_zero
  have hθ' : (θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ.ne'
  have h3 : (θ : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add]; exact ofReal_ne_zero.2 (by positivity)
  rw [div_sub_div _ _ ha hb, div_eq_iff (mul_ne_zero ha hb)]
  push_cast
  field_simp
  linear_combination (-(θ * I * t ^ 2 + θ ^ 2 * t + t ^ 3) : ℂ) * I_sq

/-- `E_t = π²/α_t − π²/α₀`. -/
def n75_Et (N h : ℕ) (t : ℝ) : ℂ := (π : ℂ) ^ 2 / n75_alphat N h t - (π : ℂ) ^ 2 / n75_alpha0 N h

/-- `E_t = (2π²/3)·t/(θ(θ² + t²))·(θ + it)`. -/
lemma n75_E_eq {N h : ℕ} (hN : 0 < N) (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    n75_Et N h t = ((2 * π ^ 2 / 3 * t / (n75_theta N h * (n75_theta N h ^ 2 + t ^ 2)) : ℝ) : ℂ) *
        ((n75_theta N h : ℂ) + t * I) :=
  n75_E_eq_aux (n75_theta_pos hN hh) ht

lemma n75_E_sector {N h : ℕ} (hN : 0 < N) (hh : 0 < h) {t : ℝ} (ht : 0 < t)
    (htθ : t ≤ n75_theta N h) : 0 < (n75_Et N h t).re ∧ ‖n75_Et N h t‖ ≤ 2 * (n75_Et N h t).re := by
  set θ := n75_theta N h
  have hθ : 0 < θ := n75_theta_pos hN hh
  set c := 2 * π ^ 2 / 3 * t / (θ * (θ ^ 2 + t ^ 2))
  have hc : 0 < c := by positivity
  rw [n75_E_eq hN hh ht]
  have hre : ((c : ℂ) * ((θ : ℂ) + t * I)).re = c * θ := by simp
  rw [hre]
  refine ⟨by positivity, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have : ‖(θ : ℂ) + t * I‖ ≤ θ + t := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hθ, abs_of_pos ht]
  nlinarith

lemma n75_E_tendsto {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    Tendsto (n75_Et N h) (𝓝[>] 0) (𝓝 0) := by
  set θ := n75_theta N h
  have hθ : 0 < θ := n75_theta_pos hN hh
  have hc : Tendsto (fun t : ℝ ↦ 2 * π ^ 2 / 3 * t / (θ * (θ ^ 2 + t ^ 2))) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ ↦ 2 * π ^ 2 / 3 * t / (θ * (θ ^ 2 + t ^ 2))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    simpa using h.tendsto
  have h2 : Tendsto (fun t : ℝ ↦ ((2 * π ^ 2 / 3 * t / (θ * (θ ^ 2 + t ^ 2)) : ℝ) : ℂ) *
      ((θ : ℂ) + t * I)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * ((θ : ℂ) + ((0 : ℝ) : ℂ) * I))) :=
    ((continuous_ofReal.tendsto 0).comp hc).mul
      (tendsto_const_nhds.add (((continuous_ofReal.tendsto 0)).mul_const I))
  rw [ofReal_zero, zero_mul] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (n75_E_eq hN hh ht).symm

/-! ### The periodic sequence `σ` -/

/-- `f(k) = sin(πk/3)·e(Nk²/(6h))` on `ℤ`. -/
def n75_fZ (N h : ℕ) (k : ℤ) : ℂ := ((Real.sin (π * k / 3) : ℝ) : ℂ) * n75_phase N h k

lemma n75_fZ_neg (N h : ℕ) (k : ℤ) : n75_fZ N h (-k) = -n75_fZ N h k := by
  rw [n75_fZ, n75_fZ, n75_phase, n75_phase]
  simp only [Int.cast_neg]
  rw [show (π : ℝ) * -(k : ℝ) / 3 = -(π * k / 3) by ring, Real.sin_neg, neg_sq]
  push_cast; ring

lemma n75_fZ_per {N h : ℕ} (hh : 0 < h) (k : ℤ) : n75_fZ N h (k + 6 * h) = n75_fZ N h k := by
  rw [n75_fZ, n75_fZ, n75_phase, n75_phase]
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  congr 1
  · congr 1
    push_cast
    rw [show π * ((k : ℝ) + 6 * h) / 3 = π * k / 3 + (h : ℕ) * (2 * π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  · have e : 2 * π * I * N * (((k + 6 * h : ℤ) : ℂ)) ^ 2 / (6 * h) =
        2 * π * I * N * (k : ℂ) ^ 2 / (6 * h) + ((N * (2 * k + 6 * h) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; field_simp; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n75_fZ_zero (N h : ℕ) : n75_fZ N h 0 = 0 := by simp [n75_fZ]

/-- `σ_k = s_k·e(N(k+1)²/(6h))`. -/
def n75_sigma (N h : ℕ) (k : ℕ) : ℂ := n75_sk k * n75_phase N h ((k : ℤ) + 1)

lemma n75_sigma_eq (N h : ℕ) (k : ℕ) : n75_sigma N h k = n75_fZ N h ((k : ℤ) + 1) := by
  rw [n75_sigma, n75_fZ, n75_sk]; push_cast; rfl

lemma n75_sigma_per {N h : ℕ} (hh : 0 < h) (k : ℕ) :
    n75_sigma N h (k + 6 * h) = n75_sigma N h k := by
  rw [n75_sigma_eq, n75_sigma_eq,
    show (((k + 6 * h : ℕ) : ℤ) + 1) = ((k : ℤ) + 1) + 6 * h by push_cast; ring, n75_fZ_per hh]

lemma n75_sigma_mean {N h : ℕ} (hh : 0 < h) : ∑ r ∈ range (6 * h), n75_sigma N h r = 0 := by
  set P := 6 * h
  set g : ℕ → ℂ := fun i ↦ n75_fZ N h (i : ℤ) with hg
  have hS : ∑ r ∈ range P, n75_sigma N h r = ∑ r ∈ range P, g (r + 1) := by
    refine sum_congr rfl fun r _ ↦ ?_; rw [n75_sigma_eq]; simp [hg]
  have hshift : ∑ r ∈ range P, g (r + 1) = ∑ r ∈ range P, g r := by
    have h1 := sum_range_succ' g P
    have h2 := sum_range_succ g P
    have hg0 : g 0 = 0 := by simp [hg, n75_fZ_zero]
    have hgP : g P = 0 := by
      simp only [hg, P]
      have := n75_fZ_per (N := N) hh 0
      rw [zero_add, n75_fZ_zero] at this
      push_cast; exact this
    rw [hg0, add_zero] at h1
    rw [hgP, add_zero] at h2
    rw [← h1, h2]
  have hrefl : ∑ r ∈ range P, g (r + 1) = -∑ r ∈ range P, g r := by
    rw [← sum_range_reflect (fun r ↦ g (r + 1)) P, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjP := mem_range.1 hj
    simp only [hg]
    have e : (((P - 1 - j + 1 : ℕ)) : ℤ) = -(j : ℤ) + 6 * h := by
      simp only [P]; omega
    rw [e, n75_fZ_per hh, n75_fZ_neg]
  rw [hS]
  have h := hshift.symm.trans hrefl
  rw [hshift] at hrefl
  have : (2 : ℂ) * ∑ r ∈ range P, g r = 0 := by linear_combination hrefl
  rw [hshift]
  simpa using this

/-! ### The first sum tends to `𝒢` -/

lemma n75_calG_eq {N h : ℕ} (hh : 0 < h) :
    -(1 / ((6 * h : ℕ) : ℂ)) * ∑ r ∈ range (6 * h), (r : ℂ) * n75_sigma N h r = n75_calG N h := by
  rw [n75_calG]
  have hm := n75_sigma_mean (N := N) hh
  have e : ∑ r ∈ range (6 * h), ((r : ℂ) + 1) * n75_sk r * n75_phase N h ((r : ℤ) + 1) =
      ∑ r ∈ range (6 * h), (r : ℂ) * n75_sigma N h r + ∑ r ∈ range (6 * h), n75_sigma N h r := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [n75_sigma]; ring
  rw [e, hm, add_zero]
  push_cast
  ring

lemma n75_first_tendsto {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    Tendsto (fun t : ℝ ↦
      ∑' k, n75_sk k * cexp (-((π : ℂ) ^ 2 / n75_alphat N h t * ((k : ℂ) + 1) ^ 2)))
      (𝓝[>] 0) (𝓝 (n75_calG N h)) := by
  have hsec : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (n75_Et N h t).re ∧
      ‖n75_Et N h t‖ ≤ 2 * (n75_Et N h t).re := by
    filter_upwards [Ioo_mem_nhdsGT (n75_theta_pos hN hh)] with t ht
    exact n75_E_sector hN hh ht.1 ht.2.le
  have hlim := tendsto_periodic_gauss (σ := n75_sigma N h) (P := 6 * h) (by positivity)
    (n75_sigma_per (N := N) hh) (n75_sigma_mean (N := N) hh) (n75_E_tendsto hN hh) hsec
  rw [n75_calG_eq hh] at hlim
  refine hlim.congr fun t ↦ tsum_congr fun k ↦ ?_
  rw [n75_sigma, ← n75_alpha0_phase hN hh, mul_assoc, ← Complex.exp_add, n75_Et]
  congr 2
  ring

/-! ### The second sum is continuous at `α₀` -/

lemma n75_alphat_tendsto (N h : ℕ) :
    Tendsto (n75_alphat N h) (𝓝[>] 0) (𝓝 (n75_alpha0 N h)) := by
  have hc : Continuous (n75_alphat N h) := by unfold n75_alphat; fun_prop
  have e : n75_alphat N h 0 = n75_alpha0 N h := by
    rw [n75_alphat, n75_alpha0]; push_cast; ring
  rw [← e]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

lemma n75_alpha0_slit {N h : ℕ} (hN : 0 < N) (hh : 0 < h) : n75_alpha0 N h ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  rw [n75_alpha0, mul_I_im, ofReal_re]
  have := n75_theta_pos hN hh
  positivity

lemma n75_alpha0_sqrt_ne {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    n75_alpha0 N h ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]; exact fun h' ↦ n75_alpha0_ne hN hh h'.1

lemma n75_rho_continuousAt {N h : ℕ} (hN : 0 < N) (hh : 0 < h) (k : ℕ) :
    ContinuousAt (fun α ↦ n75_rho α k) (n75_alpha0 N h) := by
  have hc : ContinuousAt (fun α : ℂ ↦ α ^ (1 / 2 : ℂ)) (n75_alpha0 N h) :=
    continuousAt_cpow_const (n75_alpha0_slit hN hh)
  have hne := n75_alpha0_sqrt_ne hN hh
  have h1 : ContinuousAt (fun α ↦ n75_x α k) (n75_alpha0 N h) := continuousAt_const.div hc hne
  have h2 : ContinuousAt (fun α ↦ n75_Rk α k) (n75_alpha0 N h) :=
    continuousAt_const.mul (continuous_erfcx.continuousAt.comp (continuousAt_const.mul h1))
  exact h2.sub (hc.div_const _)

lemma n75_rho_tendsto {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    Tendsto (fun t : ℝ ↦ ∑' k, n75_sk k * n75_rho (n75_alphat N h t) k) (𝓝[>] 0)
      (𝓝 (∑' k, n75_sk k * n75_rho (n75_alpha0 N h) k)) := by
  obtain ⟨C, hC0, hC⟩ := n75_rho_bound
  set θ := n75_theta N h
  have hθ : 0 < θ := n75_theta_pos hN hh
  set M := 3 / 2 * (1 + θ)
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ C * M * (1 / ((k : ℝ) + 1) ^ 2))
    (n75_summable_inv_sq.mul_left _) (fun k ↦ ?_) ?_
  · exact ((n75_rho_continuousAt hN hh k).tendsto.comp (n75_alphat_tendsto N h)).const_mul _
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht k
    have him : 0 ≤ (n75_alphat N h t).im := by
      rw [n75_alphat]; simp; positivity
    have hne : n75_alphat N h t ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [n75_alphat] at this; simp at this; linarith [ht.1]
    have hnorm : ‖n75_alphat N h t‖ ≤ M := by
      rw [n75_alphat, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
      have : ‖(t : ℂ) + θ * I‖ ≤ 1 + θ := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hθ, abs_of_pos ht.1]
        linarith [ht.2]
      simp only [M]; linarith
    rw [norm_mul]
    calc ‖n75_sk k‖ * ‖n75_rho (n75_alphat N h t) k‖
        ≤ 1 * (C * ‖n75_alphat N h t‖ / ((k : ℝ) + 1) ^ 2) :=
          mul_le_mul (n75_norm_s_le k) (hC _ him hne k) (norm_nonneg _) zero_le_one
      _ ≤ C * M * (1 / ((k : ℝ) + 1) ^ 2) := by
          rw [one_mul, mul_one_div]
          gcongr

/-! ### The value at `α₀` -/

lemma n75_real_cpow_half {a : ℝ} (ha : 0 ≤ a) : ((a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√a : ℝ) : ℂ) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hhalf, ← ofReal_cpow ha, Real.sqrt_eq_rpow]

lemma n75_I_cpow_half : I ^ (1 / 2 : ℂ) = cexp (π * I / 4) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  congr 1; ring

lemma n75_alpha0_sqrt {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    n75_alpha0 N h ^ (1 / 2 : ℂ) =
      ((√(3 * n75_theta N h / 2) : ℝ) : ℂ) * cexp (π * I / 4) := by
  have hθ := n75_theta_pos hN hh
  rw [n75_alpha0, n75_cpow_ofReal_mul (by positivity), n75_real_cpow_half (by positivity),
    n75_I_cpow_half]

lemma n75_exp_pi_four_sq : cexp (π * I / 4) * cexp (π * I / 4) = I := by
  rw [← Complex.exp_add, show (π : ℂ) * I / 4 + π * I / 4 = π / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]

lemma n75_sqrt_prod {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    √(3 * n75_theta N h / 2) * √((N : ℝ) / h / 3) = √π := by
  rw [← Real.sqrt_mul (by have := n75_theta_pos hN hh; positivity)]
  congr 1
  rw [n75_theta]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  field_simp

lemma n75_Ix0 {N h : ℕ} (hN : 0 < N) (hh : 0 < h) (k : ℕ) :
    I * n75_x (n75_alpha0 N h) k = n75_wk ((N : ℝ) / h) k := by
  have hθ := n75_theta_pos hN hh
  rw [n75_x, n75_alpha0_sqrt hN hh, n75_wk]
  have ha : 0 < √(3 * n75_theta N h / 2) := Real.sqrt_pos.2 (by positivity)
  have hb : √(π * ((N : ℝ) / h) / 3) * √(3 * n75_theta N h / 2) = π := by
    rw [show π * ((N : ℝ) / h) / 3 = π * ((N : ℝ) / h / 3) by ring,
      Real.sqrt_mul Real.pi_pos.le, mul_assoc, mul_comm (√((N : ℝ) / h / 3)),
      n75_sqrt_prod hN hh, Real.mul_self_sqrt Real.pi_pos.le]
  have hb' : ((√(π * ((N : ℝ) / h) / 3) : ℝ) : ℂ) * ((√(3 * n75_theta N h / 2) : ℝ) : ℂ) = π := by
    rw [← ofReal_mul, hb]
  have he := n75_exp_pi_four_sq
  have he0 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  have ha' : ((√(3 * n75_theta N h / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [← mul_div_assoc, div_eq_iff (mul_ne_zero ha' he0)]
  linear_combination (-(((k : ℂ) + 1)) * ((√(π * ((N : ℝ) / h) / 3) : ℝ) : ℂ) *
    ((√(3 * n75_theta N h / 2) : ℝ) : ℂ)) * he - ((k : ℂ) + 1) * I * hb'

lemma n75_Lerf {N h : ℕ} (hN : 0 < N) (hh : 0 < h) {L : ℂ}
    (hL : Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * erfcx (n75_wk ((N : ℝ) / h) k)) atTop
      (𝓝 (2 / (I * ((√π : ℝ) : ℂ)) * (n75_alpha0 N h ^ (1 / 2 : ℂ) / (2 * π) * L +
        ∑' k, n75_sk k * n75_rho (n75_alpha0 N h) k))) := by
  have him : 0 ≤ (n75_alpha0 N h).im := by
    rw [n75_alpha0, mul_I_im, ofReal_re]; have := n75_theta_pos hN hh; positivity
  have h := (hL.const_mul (n75_alpha0 N h ^ (1 / 2 : ℂ) / (2 * π))).add
    (n75_rho_summable him (n75_alpha0_ne hN hh)).hasSum.tendsto_sum_nat
  have h2 := h.const_mul (2 / (I * ((√π : ℝ) : ℂ)))
  refine h2.congr fun K ↦ ?_
  rw [← n75_R_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [n75_Rk, n75_Ix0 hN hh]
  have hs := sqrt_pi_ofReal_ne
  field_simp

/-! ### Theorem 203 -/

/-- **Theorem 203** of v193: for `ζ = e(−h/N)` with `N, h ≥ 1` and `y = N/h`, the series
`Σ_{k≥1} sin(πk/3)e^{w_k²}erfc(w_k)`, `w_k = k(πy/3)^{1/2}e^{iπ/4}`, converges (partial sums), and
the radial limit `Ψ(ζ) = lim_{t→0+} Ψ(ζe^{−t})` exists with
`Ψ(ζ)·ζ^{1/24} = −2e^{iπ/4}(y/3)^{1/2}·𝒢(N, h) + Λ(y)`, `ζ^{1/24} = e(−h/(24N))`.

Scope: `Ψ = n75_Psi`, `𝒢 = n75_calG`, `Λ = n75_Lam`, `e^{w²}erfc(w) = QSeries.Analytic.erfcx w`
(its integral `(2/√π)∫₀^∞e^{−t²−2wt}dt`). Coprimality of `N, h` is not needed. The first sum uses
Abel summation twice in place of Euler–Maclaurin. Not formalised: the analyticity of `Λ` and its
asymptotic expansion, and the conjugate roots `e(h/N)`.
[formalises: v193 Theorem 203 (the limit formula)] -/
theorem n75_thm203 {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    (∃ L, Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * erfcx (n75_wk ((N : ℝ) / h) k)) atTop
      (𝓝 L)) ∧
    Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I * h / N)) * (Real.exp (-t) : ℂ))) (𝓝[>] 0)
      (𝓝 ((-2 * cexp (π * I / 4) * ((√((N : ℝ) / h / 3) : ℝ) : ℂ) * n75_calG N h +
        n75_Lam ((N : ℝ) / h)) / cexp (-(2 * π * I * h / (24 * N))))) := by
  obtain ⟨L, hL⟩ := n75_L1_exists
  have hLerf := n75_Lerf hN hh hL
  refine ⟨⟨_, hLerf⟩, ?_⟩
  set θ := n75_theta N h with hθ_def
  have hθ : 0 < θ := n75_theta_pos hN hh
  set α₀ := n75_alpha0 N h
  have hsα₀ := n75_alpha0_sqrt_ne hN hh
  set ρ₀ := ∑' k, n75_sk k * n75_rho α₀ k
  -- the function for `t > 0`
  set G : ℝ → ℂ := fun t ↦ 4 / n75_alphat N h t ^ (1 / 2 : ℂ) *
    (n75_alphat N h t ^ (1 / 2 : ℂ) / (2 * π) * L + ∑' k, n75_sk k * n75_rho (n75_alphat N h t) k -
      I * (((√π : ℝ) : ℂ) / 2) *
        ∑' k, n75_sk k * cexp (-((π : ℂ) ^ 2 / n75_alphat N h t * ((k : ℂ) + 1) ^ 2)))
  have hval : ∀ t : ℝ, 0 < t → n75_Psi (cexp (-(2 * π * I * h / N)) * (Real.exp (-t) : ℂ)) =
      cexp (((t : ℂ) + θ * I) / 24) * G t := by
    intro t ht
    have hτ : 0 < ((t : ℂ) + θ * I).re := by simp [ht]
    have hT := n75_theta_form hτ
    have hαre : 0 < (n75_alphat N h t).re := by rw [n75_alphat]; simp; positivity
    have hαim : 0 ≤ (n75_alphat N h t).im := by rw [n75_alphat]; simp; positivity
    have hsplit := n75_psi_split hL hαre hαim hT
    have hq : cexp (-((t : ℂ) + θ * I)) = cexp (-(2 * π * I * h / N)) * (Real.exp (-t) : ℂ) := by
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [hθ_def, n75_theta]; push_cast; ring
    rw [← hq]
    have : cexp (-((t : ℂ) + θ * I) / 24) * n75_Psi (cexp (-((t : ℂ) + θ * I))) = G t := hsplit
    rw [← this, ← mul_assoc, ← Complex.exp_add]
    rw [show ((t : ℂ) + θ * I) / 24 + -((t : ℂ) + θ * I) / 24 = 0 by ring, Complex.exp_zero,
      one_mul]
  -- the limit of `G`
  have hsq : Tendsto (fun t ↦ n75_alphat N h t ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (α₀ ^ (1 / 2 : ℂ))) :=
    (continuousAt_cpow_const (n75_alpha0_slit hN hh)).tendsto.comp (n75_alphat_tendsto N h)
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (4 / α₀ ^ (1 / 2 : ℂ) *
      (α₀ ^ (1 / 2 : ℂ) / (2 * π) * L + ρ₀ - I * (((√π : ℝ) : ℂ) / 2) * n75_calG N h))) :=
    (tendsto_const_nhds.div hsq hsα₀).mul ((((hsq.div_const _).mul_const L).add
      (n75_rho_tendsto hN hh)).sub ((n75_first_tendsto hN hh).const_mul _))
  have hE : Tendsto (fun t : ℝ ↦ cexp (((t : ℂ) + θ * I) / 24)) (𝓝[>] 0)
      (𝓝 (cexp ((((0 : ℝ) : ℂ) + θ * I) / 24))) := by
    have hc : Continuous (fun t : ℝ ↦ cexp (((t : ℂ) + θ * I) / 24)) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := hE.mul hG
  have hlim' : Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I * h / N)) * (Real.exp (-t) : ℂ)))
      (𝓝[>] 0) (𝓝 (cexp ((((0 : ℝ) : ℂ) + θ * I) / 24) * (4 / α₀ ^ (1 / 2 : ℂ) *
        (α₀ ^ (1 / 2 : ℂ) / (2 * π) * L + ρ₀ - I * (((√π : ℝ) : ℂ) / 2) * n75_calG N h)))) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hval t ht).symm
  convert hlim' using 2
  -- the value
  have hexp : cexp ((((0 : ℝ) : ℂ) + θ * I) / 24) * cexp (-(2 * π * I * h / (24 * N))) = 1 := by
    rw [← Complex.exp_add, hθ_def, n75_theta]
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [← Complex.exp_zero]
    congr 1
    push_cast
    field_simp
    ring
  symm
  rw [eq_div_iff (Complex.exp_ne_zero _), mul_right_comm (cexp ((((0 : ℝ) : ℂ) + θ * I) / 24)),
    hexp, one_mul, n75_Lam, hLerf.limUnder_eq]
  set X := α₀ ^ (1 / 2 : ℂ) / (2 * π) * L + ρ₀
  rw [n75_alpha0_sqrt hN hh]
  have hsp : ((√(3 * n75_theta N h / 2) : ℝ) : ℂ) * ((√((N : ℝ) / h / 3) : ℝ) : ℂ) =
      ((√π : ℝ) : ℂ) := by
    rw [← ofReal_mul, n75_sqrt_prod hN hh]
  have ha : ((√(3 * n75_theta N h / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hy : ((√((N : ℝ) / h / 3) : ℝ) : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne'
    have : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have : (0 : ℝ) < h := Nat.cast_pos.2 hh
    positivity
  have he := n75_exp_pi_four_sq
  have he0 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  rw [← hsp]
  generalize cexp (π * I / 4) = e at he he0 ⊢
  generalize ((√((N : ℝ) / h / 3) : ℝ) : ℂ) = Y at hy ⊢
  generalize ((√(3 * n75_theta N h / 2) : ℝ) : ℂ) = A at ha ⊢
  rw [← he]
  field_simp
  ring

end MockTheta.N75
