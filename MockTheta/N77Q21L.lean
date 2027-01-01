module

public import MockTheta.N77Q18L
public import MockTheta.N77Q19R3
public import MockTheta.N77Q9Geo
import Mathlib.Tactic

/-!
# v280 Lemma P386 (2)(b) under the text's condition on `N` alone

Notation of `MockTheta.N77Q18L`. The chain `n77_q18_shiftL` needed the extra condition
`(N − ½)|t||cos ε| < π` to keep the poles `iπ(2m + 1) − t(j + ½)` of `D_N` off the swept region
`W_L`, because it translated `H_a·D_N` itself. Here we follow the text: the meromorphic identity
`H_a(s − iN) = e^{−2πiaN}H_a(s)D_N(w)` (`n77_q21_ident`, valid wherever the factors
`1 + e^{ω_j}` do not vanish), and the integrand `F(s) = e^{2πiaN}H_a(s − iN)`, which is
holomorphic on `W_L` under `(N − ½)|t| cos γ₁ < π cos α₁` (`n77_q21_good`: the text's
exclusion of the zeros of `Φ_b` from `w + tσ`, `0 ≤ σ ≤ N`). `F = H_a·D_N` off a countable set
(`n77_q21_exc_count`), so the two have the same integrals over every line (`n77_q21_IBL_ae`).

* `n77_q21_transL`: `n77_q18_transL` with the growth bound needed only far out;
* `n77_q21_IBL_eq`: the bent integral of `G` equals its V-integral if `G` agrees off a countable
  set with an `F` satisfying the hypotheses of `n77_q21_transL`;
* `n77_q21_P386_twob` (tagged): Lemma P386 (2)(b), superseding `n77_q18_P386_twob`;
* `n77_q21_P386_two`, `n77_q21_P386_one`, `n77_q21_P386` (tagged): Lemma P386 (2), (1) and whole.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N39 MockTheta.N43 MockTheta.N49
  MockTheta.N62 MockTheta.N63 MockTheta.N66 MockTheta.N67 MockTheta.N69

/-! ### Countable exceptional sets on lines -/

/-- A countable set meets almost no point of a line `q + rv`, `v ≠ 0`. -/
lemma n77_q21_ae_line {S : Set ℂ} (hS : S.Countable) (q : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∀ᵐ r : ℝ, q + (r : ℂ) * v ∉ S := by
  have hinj : Function.Injective (fun r : ℝ ↦ q + (r : ℂ) * v) := by
    intro r r' h
    have h' : ((r : ℂ) - r') * v = 0 := by
      have := h; simp only at this; linear_combination this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact_mod_cast sub_eq_zero.1 h0
    · exact absurd h0 hv
  exact (hS.preimage hinj).ae_notMem volume

/-- **Integrals over the left paths do not see a countable set**: if `G = F` at every point
`Av_s + cp` (`A ≥ 0`, `c ∈ [0, 1]`) outside a countable set, the bent and V-integrals of `G`
agree as soon as those of `F` do (in the form of `n77_q18_transL`). -/
theorem n77_q21_IBL_ae {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (hrc : 0 < rc) {F G : ℂ → ℂ}
    {S : Set ℂ} (hS : S.Countable)
    (hFG : ∀ A c : ℝ, 0 ≤ A → 0 ≤ c → c ≤ 1 →
      (A : ℂ) * n77_q18_vs x α2 + (c : ℂ) * n77_q18_p x α1 rc ∉ S →
      G ((A : ℂ) * n77_q18_vs x α2 + (c : ℂ) * n77_q18_p x α1 rc) =
        F ((A : ℂ) * n77_q18_vs x α2 + (c : ℂ) * n77_q18_p x α1 rc))
    (hF : ∫ r in Ioi (0 : ℝ), F (r * n77_q18_vs x α2) * n77_q18_vs x α2 =
      segInt F 0 (n77_q18_p x α1 rc) +
        ∫ r in Ioi (0 : ℝ), F (n77_q18_p x α1 rc + r * n77_q18_vs x α2) * n77_q18_vs x α2)
    (δR : ℝ) :
    n77_q18_IBL G x α1 α2 rc δR = n77_q10_IV G x (arg x / 2 - α2) δR := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  set vs := n77_q18_vs x α2 with hvs
  set p := n77_q18_p x α1 rc with hp
  have hvs0 : vs ≠ 0 := by
    intro h; have := n77_q12_E_norm (α2 - arg x)
    rw [hvs, n77_q18_vs, neg_eq_zero] at h; rw [h, norm_zero] at this; exact zero_ne_one this
  have hp0 : p ≠ 0 := by
    intro h
    have hn : ‖p‖ = rc / ‖n62_s_t x‖ := by
      rw [hp, n77_q18_p, norm_mul, norm_neg, n77_q12_E_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_one]
    rw [h, norm_zero] at hn
    have : 0 < rc / ‖n62_s_t x‖ := by positivity
    linarith
  have h1 : (∫ r in Ioi (0 : ℝ), G (r * vs) * vs) = ∫ r in Ioi (0 : ℝ), F (r * vs) * vs := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
    filter_upwards [n77_q21_ae_line hS 0 hvs0] with r hr hr0
    have e : (r : ℂ) * vs = (r : ℂ) * vs + ((0 : ℝ) : ℂ) * p := by simp
    rw [zero_add] at hr
    rw [e] at hr ⊢
    rw [hFG r 0 (le_of_lt hr0) le_rfl zero_le_one hr]
  have h2 : (∫ r in Ioi (0 : ℝ), G (p + r * vs) * vs) =
      ∫ r in Ioi (0 : ℝ), F (p + r * vs) * vs := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
    filter_upwards [n77_q21_ae_line hS p hvs0] with r hr hr0
    have e : p + (r : ℂ) * vs = (r : ℂ) * vs + ((1 : ℝ) : ℂ) * p := by push_cast; ring
    rw [e] at hr ⊢
    rw [hFG r 1 (le_of_lt hr0) zero_le_one le_rfl hr]
  have h3 : segInt G 0 p = segInt F 0 p := by
    unfold segInt
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [n77_q21_ae_line hS 0 hp0] with τ hτ hτI
    rw [Set.uIoc_of_le zero_le_one] at hτI
    have e : (0 : ℂ) + (τ : ℂ) * (p - 0) = ((0 : ℝ) : ℂ) * vs + (τ : ℂ) * p := by simp
    have e' : (0 : ℂ) + (τ : ℂ) * p = ((0 : ℝ) : ℂ) * vs + (τ : ℂ) * p := by simp
    rw [e'] at hτ
    rw [e, hFG 0 τ le_rfl (le_of_lt hτI.1) hτI.2 hτ]
  have hG : ∫ r in Ioi (0 : ℝ), G (r * vs) * vs =
      segInt G 0 p + ∫ r in Ioi (0 : ℝ), G (p + r * vs) * vs := by
    rw [h1, h2, h3]; exact hF
  rw [n77_q18_IBL, n77_q10_IV, n77_q12_eg_psi, ← hG]

/-! ### The translation with the growth bound only far out -/

/-- **`n77_q18_transL` with the bound needed only for `u ≥ U`.** -/
theorem n77_q21_transL {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (hrc : 0 < rc) {f : ℂ → ℂ}
    {K U : ℝ} (hK : 0 ≤ K) {Q : ℝ → ℝ} (hQ : ∀ u : ℝ, U ≤ u → Q u ≤ -u)
    (hWd : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ f s)
    (hWb : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → U ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      ‖f s‖ ≤ K * Real.exp (Q u / ‖n62_s_t x‖)) :
    ∫ r in Ioi (0 : ℝ), f (r * n77_q18_vs x α2) * n77_q18_vs x α2 =
      segInt f 0 (n77_q18_p x α1 rc) +
        ∫ r in Ioi (0 : ℝ), f (n77_q18_p x α1 rc + r * n77_q18_vs x α2) * n77_q18_vs x α2 := by
  have hpi := Real.pi_pos
  have hspt := n77_q14_spt hx0 α1 α2 rc
  set T := ‖n62_s_t x‖ with hT
  have htn : 0 < T := norm_pos_iff.2 (n62_s_t_ne hx0)
  set vs := n77_q18_vs x α2 with hvs
  set p := n77_q18_p x α1 rc with hp
  have hvsn : ‖vs‖ = 1 := by rw [hvs, norm_neg, n77_q12_E_norm]
  have hpn : ‖p‖ = rc / T := by
    rw [hp, norm_mul, norm_neg, n77_q12_E_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_one]
  have e0 : ∀ A c : ℝ, (A : ℂ) * vs + (c : ℂ) * p =
      (A : ℂ) * -n77_q12_E (α2 - arg x) + ((c * (rc / T) : ℝ) : ℂ) * -n77_q12_E (α1 - arg x) := by
    intro A c
    simp only [hvs, hp, n77_q18_vs, n77_q18_p]; push_cast; ring
  have hWd' : ∀ A c : ℝ, 0 ≤ A → 0 ≤ c → c ≤ 1 →
      DifferentiableAt ℂ f ((A : ℂ) * vs + (c : ℂ) * p) := by
    intro A c hA hc0 hc1
    rw [e0]
    exact hWd c (T * A) hc0 hc1 (by positivity) _ (hspt A c)
  have hWb' : ∀ A c : ℝ, max (U / T) 0 ≤ A → 0 ≤ c → c ≤ 1 →
      ‖f ((A : ℂ) * vs + (c : ℂ) * p)‖ ≤ K * Real.exp (-A) := by
    intro A c hA hc0 hc1
    have hA0 : 0 ≤ A := (le_max_right _ _).trans hA
    have hU : U ≤ T * A := by
      have := (le_max_left _ _).trans hA; rwa [div_le_iff₀' htn] at this
    rw [e0]
    refine (hWb c (T * A) hc0 hc1 (by positivity) hU _ (hspt A c)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    rw [div_le_iff₀ htn]; have := hQ _ hU; nlinarith
  have hd : ∀ A : ℝ, 0 ≤ A → ∀ c ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (0 + A * vs + c * p) := by
    intro A hA c hc
    rw [zero_add]; exact hWd' A c hA hc.1 hc.2
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    have hb : ∀ R : ℝ, max (U / T) 0 ≤ R →
        ‖segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)‖ ≤ K * Real.exp (-R) * (rc / T) := by
      intro R hR
      refine (norm_segInt_le (B := K * Real.exp (-R)) fun τ hτ ↦ ?_).trans (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + (τ : ℂ) * p := by push_cast; ring
        rw [e]
        exact hWb' R τ hR hτ.1 hτ.2
      · rw [show (0 : ℂ) + R * vs + (1 : ℝ) * p - (0 + R * vs) = p by push_cast; ring, hpn]
    refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨max (U / T) 0, hb⟩) ?_
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
    have := this.mul_const (rc / T)
    simpa using this
  have hi0 : IntegrableOn (fun r : ℝ ↦ f (r * vs) * vs) (Ioi 0) := by
    refine n77_q18_ioi_int (A := K) (R0 := max (U / T) 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h := hWd' r 0 hr le_rfl zero_le_one
      simp only [ofReal_zero, zero_mul, add_zero] at h
      exact (h.continuousAt.comp (f := fun r : ℝ ↦ (r : ℂ) * vs) (by fun_prop)).mul
        continuousAt_const
    · have h := hWb' r 0 hr le_rfl zero_le_one
      simp only [ofReal_zero, zero_mul, add_zero] at h
      rw [norm_mul, hvsn, mul_one]
      exact h
  have e1 : ∀ r : ℝ, p + (r : ℂ) * vs = (r : ℂ) * vs + ((1 : ℝ) : ℂ) * p := fun r ↦ by
    push_cast; ring
  have hi1 : IntegrableOn (fun r : ℝ ↦ f (p + r * vs) * vs) (Ioi 0) := by
    refine n77_q18_ioi_int (A := K) (R0 := max (U / T) 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h := hWd' r 1 hr zero_le_one le_rfl
      rw [← e1] at h
      exact (h.continuousAt.comp (f := fun r : ℝ ↦ p + (r : ℂ) * vs) (by fun_prop)).mul
        continuousAt_const
    · have h := hWb' r 1 hr zero_le_one le_rfl
      rw [← e1] at h
      rw [norm_mul, hvsn, mul_one]
      exact h
  have htr := integral_ray_translate (f := f) (y₀ := 0) (v := vs) (w := p) (h := 1) zero_le_one
    hd hfar (by simpa using hi0) (by simpa using hi1)
  simp only [zero_add, ofReal_one, one_mul] at htr
  exact htr

/-- **The bent integral of `G` equals its V-integral** when `G` agrees off a countable set with
an `F` holomorphic on the swept region with `|F| ≤ Ke^{Q(u)/|t|}` for `u ≥ U`. -/
theorem n77_q21_IBL_eq {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (hrc : 0 < rc) {F G : ℂ → ℂ}
    {K U : ℝ} (hK : 0 ≤ K) {Q : ℝ → ℝ} (hQ : ∀ u : ℝ, U ≤ u → Q u ≤ -u)
    (hWd : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ F s)
    (hWb : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → U ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      ‖F s‖ ≤ K * Real.exp (Q u / ‖n62_s_t x‖))
    {S : Set ℂ} (hS : S.Countable)
    (hFG : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      s ∉ S → G s = F s) (δR : ℝ) :
    n77_q18_IBL G x α1 α2 rc δR = n77_q10_IV G x (arg x / 2 - α2) δR := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  refine n77_q21_IBL_ae hx0 hrc hS (fun A c hA hc0 hc1 hnot ↦ ?_)
    (n77_q21_transL hx0 hrc hK hQ hWd hWb) δR
  have e : (A : ℂ) * n77_q18_vs x α2 + (c : ℂ) * n77_q18_p x α1 rc =
      (A : ℂ) * -n77_q12_E (α2 - arg x) +
        ((c * (rc / ‖n62_s_t x‖) : ℝ) : ℂ) * -n77_q12_E (α1 - arg x) := by
    simp only [n77_q18_vs, n77_q18_p]; push_cast; ring
  rw [e] at hnot ⊢
  exact hFG c (‖n62_s_t x‖ * A) hc0 hc1 (by positivity) _ (n77_q14_spt hx0 α1 α2 rc A c) hnot

/-! ### The meromorphic identity `H_a(s − iN) = e^{−2πiaN}H_a(s)D_N(w)` -/

/-- `1 + e^ω = 0` only at `ω = iπ(2m + 1)`. -/
lemma n77_q21_neg_one {ω : ℂ} (h : 1 + cexp ω = 0) : ∃ m : ℤ, ω = I * π * (2 * m + 1) := by
  have h1 : cexp (ω - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, show cexp ω = -1 by linear_combination h]
    norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  exact ⟨n, by linear_combination hn⟩

/-- The exceptional set: the poles of `D_N(its)` in the `s`-plane. -/
def n77_q21_exc (x : ℂ) (N : ℕ) : Set ℂ :=
  {s | ∃ j < N, 1 + cexp (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) = 0}

lemma n77_q21_exc_count {x : ℂ} (hx0 : x ≠ 0) (N : ℕ) : (n77_q21_exc x N).Countable := by
  have ht := n62_s_t_ne hx0
  refine (Set.countable_range (fun jm : ℕ × ℤ ↦
    (I * π * (2 * jm.2 + 1) - n62_s_t x * ((jm.1 : ℂ) + 1 - 1 / 2)) / (I * n62_s_t x))).mono ?_
  rintro s ⟨j, -, hj⟩
  obtain ⟨m, hm⟩ := n77_q21_neg_one hj
  refine ⟨(j, m), ?_⟩
  simp only
  rw [div_eq_iff (mul_ne_zero I_ne_zero ht)]
  linear_combination -hm

/-- **No pole of `1/Φ_b` at `b(s − iσ)`** for `w = its ∈ W_L`, `0 ≤ σ ≤ N`, under
`(N − ½)|t| cos γ₁ < π cos α₁` (the text's argument with `Im(·e^{−iα₁})`). -/
theorem n77_q21_good {x : ℂ} (hx0 : x ≠ 0) {α1 α2 p q σ : ℝ} {N : ℕ} (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (h0 : 0 ≤ α2) (h12 : α2 ≤ α1) (h1 : α1 ≤ π / 2) (hσ : σ ≤ N)
    (hcg : 0 ≤ Real.cos (arg x - α1))
    (hc1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) < π * Real.cos α1) {s : ℂ}
    (hs : 2 * π * x * s = ((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2) :
    n29_good x (z9_b x * (s - I * σ)) := by
  intro m n hmn
  have hpi := Real.pi_pos
  have hw : 2 * π * x * (s - I * σ) = -(I * π * (2 * m + 1)) - 2 * π * I * x * (n + 1 / 2) := by
    rw [← n77_q12_b_sq hx0, show 2 * π * z9_b x ^ 2 * (s - I * σ) =
      2 * π * z9_b x * (z9_b x * (s - I * σ)) by ring, hmn]
    have hb := n77_q12_b_ne hx0
    field_simp; ring_nf
  set v := 2 * π * x * s with hv
  have hv2 : v = 2 * π * I * x * (σ - n - 1 / 2) - I * π * (2 * m + 1) := by
    linear_combination hw
  have hxre := Complex.norm_mul_cos_arg x
  have hxim := Complex.norm_mul_sin_arg x
  have hre1 : v.re = -(2 * π * x.im * (σ - n - 1 / 2)) := by rw [hv2]; simp
  have him1 : v.im = 2 * π * x.re * (σ - n - 1 / 2) - π * (2 * m + 1) := by rw [hv2]; simp
  have hre2 : v.re = -p * Real.cos α1 - q * Real.cos α2 := by
    rw [hs]; simp [n77_q12_E, Complex.exp_re, Complex.exp_im]; ring
  have him2 : v.im = -p * Real.sin α1 - q * Real.sin α2 := by
    rw [hs]; simp [n77_q12_E, Complex.exp_re, Complex.exp_im]; ring
  have hsub : Real.sin α1 * Real.cos α2 - Real.cos α1 * Real.sin α2 = Real.sin (α1 - α2) :=
    (Real.sin_sub α1 α2).symm
  have hsd : 0 ≤ Real.sin (α1 - α2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcg' : Real.cos (arg x - α1) = Real.cos (arg x) * Real.cos α1 +
      Real.sin (arg x) * Real.sin α1 := Real.cos_sub _ _
  have hc1' : 0 ≤ Real.cos α1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  -- `Im(v e^{−iα₁})` both ways
  have key1 : v.im * Real.cos α1 - v.re * Real.sin α1 = q * Real.sin (α1 - α2) := by
    rw [him2, hre2, ← hsub]; ring
  have key2 : v.im * Real.cos α1 - v.re * Real.sin α1 =
      2 * π * ‖x‖ * (σ - n - 1 / 2) * Real.cos (arg x - α1) - π * (2 * m + 1) * Real.cos α1 := by
    rw [him1, hre1, hcg', ← hxre, ← hxim]; ring
  have hT : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  rw [hT] at hc1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (σ - n - 1 / 2) ≤ (N : ℝ) - 1 / 2 := by linarith
  have hX : 0 ≤ 2 * π * ‖x‖ * Real.cos (arg x - α1) := by positivity
  have h3 : 2 * π * ‖x‖ * (σ - n - 1 / 2) * Real.cos (arg x - α1) ≤
      ((N : ℝ) - 1 / 2) * (2 * π * ‖x‖) * Real.cos (arg x - α1) := by nlinarith
  nlinarith [mul_nonneg hq hsd, mul_nonneg hm hc1', mul_nonneg hpi.le hc1']

/-- **The meromorphic identity**: `H_a(s − iN) = e^{−2πiaN}H_a(s)D_N(w)` for `Im x ≠ 0` whenever
the points `b(s − ij)` (`j ≤ N`) are not poles of `1/Φ_b` and no factor `1 + e^{ω_j}` vanishes. -/
theorem n77_q21_ident {x : ℂ} (hxi : x.im ≠ 0) (a : ℝ) {N : ℕ} {s : ℂ}
    (hg : ∀ j ≤ N, n29_good x (z9_b x * (s - I * j)))
    (hne : ∀ j < N, 1 + cexp (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) ≠ 0) :
    n77_m9_H x a (s - I * N) =
      cexp (-(2 * π * I * a * N)) * n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N := by
  have hx0 : x ≠ 0 := fun h0 ↦ hxi (by rw [h0, zero_im])
  have hb2 := n77_q12_b_sq hx0
  set y := z9_b x * s with hy
  set T := n62_s_t x with hTdef
  set w := I * T * s with hw
  have hit := n67_a_Psi_shift_iter hxi (y := y) N (fun j hj ↦ by
    rw [show y - I * j * z9_b x = z9_b x * (s - I * j) by rw [hy]; ring]; exact hg j hj)
  have hfac : ∀ j : ℕ, n29_w x y - π * I * x * (2 * j + 1) = w + T * ((j : ℂ) + 1 - 1 / 2) := by
    intro j
    rw [n29_w, hy, hw, hTdef, n62_s_t,
      show 2 * π * z9_b x * (z9_b x * s) = 2 * π * z9_b x ^ 2 * s by ring, hb2]
    ring_nf; rw [I_sq]; ring
  simp only [hfac] at hit
  set PP := ∏ j ∈ Finset.range N, (1 + cexp (w + T * ((j : ℂ) + 1 - 1 / 2)))
  have hPP : PP ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj ↦ hne j (Finset.mem_range.1 hj)
  have hD : n43_D T w N * PP = cexp (-(N * w + T * N ^ 2 / 2)) :=
    n62_s_D_mul T w N fun j hj ↦ hne j hj
  have hE : cexp (T * (s - I * N) ^ 2 / 2 + 2 * π * a * (s - I * N)) =
      cexp (T * s ^ 2 / 2 + 2 * π * a * s) * cexp (-(N * w + T * N ^ 2 / 2)) *
        cexp (-(2 * π * I * a * N)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hw]; ring_nf; rw [I_sq]; ring
  have hK : cexp (2 * π * (s - I * N)) = cexp (2 * π * s) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-N, ?_⟩
    push_cast; ring
  have hPsi : n34_e_iPhi x (y - I * N * z9_b x) = n34_e_iPhi x y / PP :=
    eq_div_of_mul_eq hPP hit
  have hbs : z9_b x * (s - I * N) = y - I * N * z9_b x := by rw [hy]; ring
  clear_value PP
  unfold n77_m9_H
  rw [← hTdef, hE, hK, hbs, hPsi, ← hy]
  have hD' : n43_D T w N = cexp (-(N * w + T * N ^ 2 / 2)) / PP := eq_div_of_mul_eq hPP hD
  rw [hD']
  field_simp

/-- `H_a` is holomorphic at `s` if `bs` is not a pole of `1/Φ_b` and `1 + e^{2πs} ≠ 0`. -/
lemma n77_q21_Hdiff {x : ℂ} (hx : x ∈ slitPlane) {s : ℂ} (hg : n29_good x (z9_b x * s))
    (hne : 1 + cexp (2 * π * s) ≠ 0) (a : ℝ) : DifferentiableAt ℂ (n77_m9_H x a) s := by
  have hP := (n39_iPhi_diff hx hg).comp s (f := fun s : ℂ ↦ (x, z9_b x * s)) (by fun_prop)
  unfold n77_m9_H
  exact ((((differentiableAt_const _).mul (by fun_prop)).mul hP).div (by fun_prop) hne)

/-! ### `D_N` far out on the swept region -/

/-- **`|D_N|` from a pointwise distance bound** of the `ω_j` to `iπ(2ℤ + 1)`. -/
theorem n77_q21_D_pt {t w : ℂ} (ht : t ≠ 0) {N : ℕ} {d R : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hwR : ‖w‖ ≤ R)
    (hpt : ∀ j < N, ∀ m : ℤ, d ≤ ‖w + t * ((j : ℂ) + 1 - 1 / 2) - I * π * (2 * m + 1)‖) :
    ‖n43_D t w N‖ ≤ (Real.exp (2 * (N * ‖t‖)) / n77_m9_c3 d) ^ N *
      Real.exp (2 * (N * ‖t‖) * R / ‖t‖) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hc3 := n77_m9_c3_pos hd0 hd1
  have hfac : ∀ j ∈ Finset.range N, ‖n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))‖ ≤
      Real.exp (2 * (N * ‖t‖)) / n77_m9_c3 d * Real.exp (2 * R) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine (n77_q18_g_crude hd0 hd1 (fun m ↦ by
      have := hpt j hj m; rwa [sub_eq_add_neg, ← sub_eq_add_neg] at this)).trans ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hc3.le
    have h1 : ‖t * ((j : ℂ) + 1 - 1 / 2)‖ ≤ N * ‖t‖ := by
      rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : (j : ℝ) + 1 / 2 ≤ N := by
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
        linarith
      nlinarith [norm_nonneg t]
    have := norm_add_le w (t * ((j : ℂ) + 1 - 1 / 2))
    linarith
  unfold n43_D
  rw [norm_prod]
  calc _ ≤ ∏ _j ∈ Finset.range N, Real.exp (2 * (N * ‖t‖)) / n77_m9_c3 d *
        Real.exp (2 * R) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
    _ = _ := by
      rw [Finset.prod_const, Finset.card_range, mul_pow, ← Real.exp_nat_mul]
      congr 2
      field_simp

/-- **Far out on the swept region the `ω_j` avoid the poles**: `Re ω_j ≤ −1` when
`u cos α₂ ≥ N|t| + 1`. -/
theorem n77_q21_far_dist {x : ℂ} {α1 α2 p q : ℝ} {N : ℕ} (hp : 0 ≤ p)
    (hc1 : 0 ≤ Real.cos α1) (hq : (N : ℝ) * ‖n62_s_t x‖ + 1 ≤ q * Real.cos α2) (j : ℕ)
    (hj : j < N) (m : ℤ) :
    1 ≤ ‖((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 +
      n62_s_t x * ((j : ℂ) + 1 - 1 / 2) - I * π * (2 * m + 1)‖ := by
  have hpi := Real.pi_pos
  set v := ((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 +
      n62_s_t x * ((j : ℂ) + 1 - 1 / 2) - I * π * (2 * m + 1) with hv
  have hre : v.re = -p * Real.cos α1 - q * Real.cos α2 + 2 * π * x.im * ((j : ℝ) + 1 / 2) := by
    rw [hv]; simp [n77_q12_E, Complex.exp_re, n62_s_t]; ring
  have hT : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have hjN : (j : ℝ) + 1 / 2 ≤ N := by
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    linarith
  have him : x.im ≤ ‖x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm x)
  have h1 : 2 * π * x.im * ((j : ℝ) + 1 / 2) ≤ N * ‖n62_s_t x‖ := by
    rw [hT]
    have h0 : (0 : ℝ) ≤ (j : ℝ) + 1 / 2 := by positivity
    have : 2 * π * x.im * ((j : ℝ) + 1 / 2) ≤ 2 * π * ‖x‖ * ((j : ℝ) + 1 / 2) := by
      have := mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ 2 * π)
      exact mul_le_mul_of_nonneg_right this h0
    have : 2 * π * ‖x‖ * ((j : ℝ) + 1 / 2) ≤ 2 * π * ‖x‖ * N :=
      mul_le_mul_of_nonneg_left hjN (by positivity)
    linarith
  have h2 : v.re ≤ -1 := by rw [hre]; nlinarith [mul_nonneg hp hc1]
  have := Complex.abs_re_le_norm v
  linarith [neg_abs_le v.re]

/-- **`H_a·G` at one point of the swept region** for `|G(s)| ≤ Be^{M(cr_c + u)/|t|}`:
`|H_aG| ≤ K_B B e^{Q(u)/|t|}` (`n77_q18_fW` with a pointwise hypothesis). -/
theorem n77_q21_fpt {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q18_GLs s0 μ x α1 α2 rc θm)
    (a : ℝ) {G : ℂ → ℂ} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (c u : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (hGb : ‖G s‖ ≤ B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖)) :
    ‖n77_m9_H x a s * G s‖ ≤ n77_q18_KB s0 μ θm * B *
        Real.exp (n77_q14_Q (arg x) α2 a rc (2 * M) u / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  have hH := n77_q18_H_W hg hc0 hu hs a
  have hre := n77_q18_GLs_re hg hc0 hu hs
  have hKB := (n77_q18_KB_pos (s0 := s0) (μ := μ) (n77_q18_GLs_cos hg)).le
  obtain ⟨hx, -, -, -, -, -, hrc, -⟩ := hg
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx.1)
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcr1 : c * rc ≤ rc := by have := mul_le_mul_of_nonneg_right hc1 hrc.le; linarith
  have hw0 : ‖((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1‖ ≤ rc := by
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hcr]; linarith
  have hsw : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 - (u : ℂ) * n77_q12_E α2 := by
    rw [hs]; push_cast; ring
  have hfar := n77_q14_farL (ε := arg x) (a := a) hu hw0 (by rw [← hsw]; exact hre)
  rw [← hsw] at hfar
  rw [norm_mul]
  calc _ ≤ (n77_q18_KB s0 μ θm * Real.exp ((Real.sin (2 * α2 - arg x) / 2 * u ^ 2 +
        (rc + 2 * π * |a|) * u + rc ^ 2 / 2 + 2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖)) *
        (B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖)) := by
        refine mul_le_mul (hH.trans ?_) hGb (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (div_le_div_of_nonneg_right hfar htn.le)) hKB
    _ ≤ _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hKB hB)
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ htn.le
        unfold n77_q14_Q
        nlinarith

/-- **Far out on the swept region**: no point of the exceptional set, and
`|D_N(w)| ≤ (e^{2N|t|}/c₃(1))ᴺe^{2N|t|(cr_c + u)/|t|}`. -/
theorem n77_q21_farpt {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (hrc : 0 ≤ rc)
    (hc1 : 0 ≤ Real.cos α1) {N : ℕ} {c u : ℝ} (hc0 : 0 ≤ c) (hu : 0 ≤ u)
    (hq : (N : ℝ) * ‖n62_s_t x‖ + 1 ≤ u * Real.cos α2) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    s ∉ n77_q21_exc x N ∧
      ‖n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
        (Real.exp (2 * (N * ‖n62_s_t x‖)) / n77_m9_c3 1) ^ N *
          Real.exp (2 * (N * ‖n62_s_t x‖) * (c * rc + u) / ‖n62_s_t x‖) := by
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc
  have hw : I * n62_s_t x * s =
      ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 := by
    rw [n62_s_its, hs]
  have hpt : ∀ j < N, ∀ m : ℤ, 1 ≤ ‖I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2) -
      I * π * (2 * m + 1)‖ := fun j hj m ↦ by
    rw [hw]; exact n77_q21_far_dist hcr hc1 hq j hj m
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, h0⟩
    obtain ⟨m, hm⟩ := n77_q21_neg_one h0
    have := hpt j hj m
    rw [hm, sub_self, norm_zero] at this
    exact absurd this (by norm_num)
  · have hwn : ‖I * n62_s_t x * s‖ ≤ c * rc + u := by
      rw [hw]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
        abs_of_nonneg hcr, abs_of_nonneg hu]
      simp
    exact n77_q21_D_pt (n62_s_t_ne hx0) one_pos le_rfl hwn hpt

/-- **The bent and V-integrals of `H_a·D_N` and `H_a e^{w} D_N` agree** under the text's
condition `(N − ½)|t| cos γ₁ < π cos α₁` alone. -/
theorem n77_q21_DN_L {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q18_GLs s0 μ x α1 α2 rc θm)
    (hγ1 : 0 ≤ arg x - α1) (a δR : ℝ) {N : ℕ}
    (hc1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) < π * Real.cos α1) :
    n77_q18_IBL (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        x α1 α2 rc δR =
      n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        x (arg x / 2 - α2) δR ∧
    n77_q18_IBL (fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) x α1 α2 rc δR =
      n77_q10_IV (fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) x (arg x / 2 - α2) δR := by
  have hpi := Real.pi_pos
  have hθc := n77_q18_GLs_cos hg
  have hg0 := hg
  obtain ⟨hx, -, -, h0, h12, h1, hrc, hθ1, hθ2, hθ, hsin, -⟩ := hg0
  have hx0 := hx.1
  have him := n77_q14_Xh_im hx
  have hslit : x ∈ slitPlane := Or.inr him.ne'
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hKB := (n77_q18_KB_pos (s0 := s0) (μ := μ) hθc).le
  have hcg1 : 0 ≤ Real.cos (arg x - α1) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith, by have := (abs_le.1 hθ1).1; linarith⟩
  have hca1 : 0 ≤ Real.cos α1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1.le⟩
  have hca2 : 0 < Real.cos α2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set T := ‖n62_s_t x‖ with hT
  set M := 2 * (N * T) with hM
  have hM0 : 0 ≤ M := by positivity
  set BD := (Real.exp (2 * (N * T)) / n77_m9_c3 1) ^ N with hBD
  have hBD0 : 0 ≤ BD := pow_nonneg (div_nonneg (Real.exp_pos _).le
    (n77_m9_c3_pos one_pos le_rfl).le) N
  set U := max (n77_q14_Uth a rc (2 * M) (Real.sin (2 * α2 - arg x) / 2))
    ((N * T + 1) / Real.cos α2) with hU
  have hQ : ∀ u : ℝ, U ≤ u → n77_q14_Q (arg x) α2 a rc (2 * M) u ≤ -u := fun u hu ↦
    n77_q18_UQ hsin hrc.le hM0 u ((le_max_left _ _).trans hu)
  have hfarU : ∀ u : ℝ, U ≤ u → (N : ℝ) * T + 1 ≤ u * Real.cos α2 := fun u hu ↦ by
    have := (le_max_right _ _).trans hu
    rwa [div_le_iff₀ hca2] at this
  -- the integrand `F(s) = e^{2πiaN}H_a(s − iN)`
  set F : ℂ → ℂ := fun s ↦ cexp (2 * π * I * a * N) * n77_m9_H x a (s - I * N) with hF
  have hgood : ∀ c u : ℝ, 0 ≤ c → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      ∀ j ≤ N, n29_good x (z9_b x * (s - I * j)) := by
    intro c u hc0 hu s hs j hj
    have h := n77_q21_good hx0 (mul_nonneg hc0 hrc.le) hu h0 h12 h1.le
      (σ := j) (by exact_mod_cast hj) hcg1 hc1 hs
    rwa [ofReal_natCast] at h
  have hFd : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ F s := by
    intro c u hc0 _ hu s hs
    have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
    have hcone := n77_q14_cone_s hx0 hcr hu hθ1 hθ2 hθ.le hs
    have hres : (2 * π * s).re ≠ 0 ∨ 2 * π * s = 0 := by
      rcases eq_or_ne s 0 with h | h
      · right; rw [h, mul_zero]
      · left
        rw [show (2 * π * s : ℂ) = ((2 * π : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]
        have := norm_pos_iff.2 h
        have : s.re < 0 := by nlinarith
        exact mul_ne_zero (by positivity) this.ne
    have hK : cexp (2 * π * (s - I * N)) = cexp (2 * π * s) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-N, ?_⟩
      push_cast; ring
    have hne : 1 + cexp (2 * π * (s - I * N)) ≠ 0 := by
      rw [hK]; exact n63_e_one_add_exp_ne hres
    have hd := n77_q21_Hdiff hslit (hgood c u hc0 hu s hs N le_rfl) hne a
    exact (differentiableAt_const _).mul
      (hd.comp s (differentiableAt_id.sub_const (I * N)))
  have hFG : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      s ∉ n77_q21_exc x N →
        n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N = F s := by
    intro c u hc0 _ hu s hs hnot
    have hne : ∀ j < N, 1 + cexp (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) ≠ 0 :=
      fun j hj h0 ↦ hnot ⟨j, hj, h0⟩
    rw [hF]; simp only
    rw [n77_q21_ident him.ne' a (hgood c u hc0 hu s hs) hne, ← mul_assoc, ← mul_assoc,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hfar : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → U ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      s ∉ n77_q21_exc x N ∧ ‖n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
        BD * Real.exp (M * (c * rc + u) / T) := fun c u hc0 _ hu hU s hs ↦
    n77_q21_farpt hx0 hrc.le hca1 hc0 hu (hfarU u hU) hs
  have hexc := n77_q21_exc_count hx0 N
  refine ⟨?_, ?_⟩
  · refine n77_q21_IBL_eq hx0 hrc (mul_nonneg hKB hBD0) hQ hFd (fun c u hc0 hc1' hu hU s hs ↦ ?_)
      hexc hFG δR
    obtain ⟨hn, hD⟩ := hfar c u hc0 hc1' hu hU s hs
    rw [← hFG c u hc0 hc1' hu s hs hn]
    exact n77_q21_fpt (G := fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N) hg a hBD0 hM0 c u
      hc0 hc1' hu s hs hD
  · refine n77_q21_IBL_eq (F := fun s ↦ F s * cexp (I * n62_s_t x * s)) hx0 hrc
      (mul_nonneg hKB hBD0) hQ (fun c u hc0 hc1' hu s hs ↦ (hFd c u hc0 hc1' hu s hs).mul
        (by fun_prop)) (fun c u hc0 hc1' hu hU s hs ↦ ?_) hexc
      (fun c u hc0 hc1' hu s hs hn ↦ ?_) δR
    · obtain ⟨hn, hD⟩ := hfar c u hc0 hc1' hu hU s hs
      rw [← hFG c u hc0 hc1' hu s hs hn]
      have e : n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N *
          cexp (I * n62_s_t x * s) = n77_m9_H x a s *
            (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N) := by ring
      rw [e]
      refine n77_q21_fpt (G := fun s ↦ cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) hg a hBD0 hM0 c u hc0 hc1' hu s hs ?_
      have hE := (n77_q18_E_W hg c u hc0 hc1' hu s hs).2
      rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hE
      rw [norm_mul]
      calc _ ≤ 1 * (BD * Real.exp (M * (c * rc + u) / T)) :=
            mul_le_mul hE hD (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [← hFG c u hc0 hc1' hu s hs hn]; ring

/-- **The shift identity on `Γ_L^{bent} ∪ Γ_{γ_R}`** for `H_a` and `H^{(0)}_{1/2} = H_{1/2}e^{w}`,
under `(N − ½)|t| cos γ₁ < π cos α₁` and the condition on the right ray only. -/
theorem n77_q21_shiftL {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ}
    (hg : n77_q18_GLs s0 μ x α1 α2 rc θm) (hxs : ‖x‖ ≤ x0) (hx4 : ‖x‖ ≤ 1 / 4)
    (hε : |arg x| ≤ εm) (hγ1 : 0 ≤ arg x - α1) (h21 : α2 < arg x / 2) (h22 : |α2| ≤ αm)
    (h23 : |arg x - α2| ≤ γm) {δR : ℝ} (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℝ) {N : ℕ}
    (hc1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) < π * Real.cos α1)
    (hcR : n69_a_cond x δR N) :
    (cexp (n62_s_t x / 8) * n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q18_IBL (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x α1 α2 rc δR) ∧
    (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
        n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
            n43_D (n62_s_t x) (I * n62_s_t x * s) N) x α1 α2 rc δR) := by
  have hpi := Real.pi_pos
  have hg0 := hg
  obtain ⟨hx, -, -, h0, h12, h1, hrc, hθ1, hθ2, hθ, hsin, -⟩ := hg0
  have hx0 := hx.1
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  -- the condition at `δ₂ = arg x/2 − α₂`
  have hL1 : 0 < arg x / 2 - α2 := by linarith
  have hL2 : |arg x / 2 - (arg x / 2 - α2)| ≤ αm := by
    rw [show arg x / 2 - (arg x / 2 - α2) = α2 by ring]; exact h22
  have hL3 : |arg x / 2 + (arg x / 2 - α2)| ≤ γm := by
    rw [show arg x / 2 + (arg x / 2 - α2) = arg x - α2 by ring]; exact h23
  have hcL : n69_a_cond x (arg x / 2 - α2) N := by
    unfold n69_a_cond
    rw [show arg x / 2 + (arg x / 2 - α2) = arg x - α2 by ring,
      show arg x / 2 - (arg x / 2 - α2) = α2 by ring]
    have hc21 : Real.cos (arg x - α2) ≤ Real.cos (arg x - α1) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hγ1 (by have := (abs_le.1 hθ2).1; linarith)
        (by linarith)
    have hc12 : Real.cos α1 ≤ Real.cos α2 :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h12
    have hcg2 : 0 ≤ Real.cos (arg x - α2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith, by have := (abs_le.1 hθ2).1; linarith⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have := Real.cos_pos_of_mem_Ioo (x := α2) ⟨by linarith, by linarith⟩
      push_cast; nlinarith
    · have : (1 / 2 : ℝ) ≤ N - 1 / 2 := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have h3 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α2) ≤
          ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) :=
        mul_le_mul_of_nonneg_left hc21 (by positivity)
      nlinarith
  obtain ⟨hHa, -⟩ := n77_q18_homL hg a δR
  obtain ⟨-, hHE2⟩ := n77_q18_homL hg (1 / 2) δR
  obtain ⟨hD1, -⟩ := n77_q21_DN_L hg hγ1 a δR hc1
  obtain ⟨-, hD2⟩ := n77_q21_DN_L hg hγ1 (1 / 2) δR hc1
  refine ⟨?_, ?_⟩
  · rw [hHa, hD1]
    exact n77_q17_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 a hcL hcR
  · rw [hHE2, hD2]
    exact n77_q18_shift0 hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 n77_q18_half hcL hcR

/-- **v280 Lemma P386 (2)(b)**: for `95° < ε₁ ≤ ε₂ < 175°`, `0 < α₂ < α₁ < 89°`, `r_c > 0` there is
`x₀ > 0` such that for `0 < |x| ≤ x₀`, `ε = arg x ∈ [ε₁, ε₂]` with `γ₁ = ε − α₁ ∈ (0°, 88°)`,
`α₂ < γ₂ = ε − α₂ < 88°`, every straight right ray `Γ_{γ_R}` with `|α_R|, |γ_R| ≤ 89°`,
`α_R < γ_R`, and every real `a`: `∫_{Γ_L^{bent} ∪ Γ_{γ_R}} = ∫_{Γ_{γ₂,γ_R}}` for `H_a` and
`H^{(0)}_{1/2} = H_{1/2}e^{w}`; for every `N` with `(N − ½)|t| cos γ₁ < π cos α₁` and
`(N − ½)|t| cos γ_R < π cos α_R` the shift identity of (1)(a) holds on `Γ_L^{bent} ∪ Γ_{γ_R}` for
`H_a` and `H^{(0)}_{1/2}`; and for `N|t| ≤ c₁` every segment `[0, ω_j]`, `w ∈ Γ_L^{bent}`, stays
at distance `≥ π cos α₁ − c₁` from `iπ(2ℤ + 1)`.
Scope: the bent integral is `n77_q18_IBL` (right half of `Γ_{δ_R}` minus the outward integral over
`L₁ ∪ L₂`), the V-integral `n77_q10_IV`; `|x| ≤ 1/4`; the segment is `σω_j`, `σ ∈ [0, 1]`, for `w`
in the whole swept region. Supersedes `n77_q18_P386_twob` (no condition `(N − ½)|t||cos ε| < π`).
[formalises: v280 Lemma P386 (2b)] -/
theorem n77_q21_P386_twob {e1 e2 α1 α2 rc : ℝ} (he1 : 95 * π / 180 < e1) (he12 : e1 ≤ e2)
    (he2 : e2 < 175 * π / 180) (ha2 : 0 < α2) (ha12 : α2 < α1) (ha1 : α1 < 89 * π / 180)
    (hrc : 0 < rc) :
    ∃ x0 : ℝ, 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → e1 ≤ arg x → arg x ≤ e2 →
      0 < arg x - α1 → arg x - α1 < 88 * π / 180 → α2 < arg x - α2 →
      arg x - α2 < 88 * π / 180 → ∀ δR : ℝ, 0 < δR → |arg x / 2 - δR| ≤ 89 * π / 180 →
      |arg x / 2 + δR| ≤ 89 * π / 180 → ∀ a : ℝ,
      n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR =
        n77_q10_IV (n77_m9_H x a) x (arg x / 2 - α2) δR ∧
      n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
        n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x
          (arg x / 2 - α2) δR ∧
      (∀ N : ℕ, ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) < π * Real.cos α1 →
        n69_a_cond x δR N →
        (cexp (n62_s_t x / 8) * n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR =
          ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
            (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
              n77_q18_IBL (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
                x α1 α2 rc δR) ∧
        (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
            n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
            (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
              n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
                n43_D (n62_s_t x) (I * n62_s_t x * s) N) x α1 α2 rc δR)) ∧
      (∀ (N : ℕ) (c₁ c u : ℝ), N * ‖n62_s_t x‖ ≤ c₁ → 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
        2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
        ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, π * Real.cos α1 - c₁ ≤
          ‖(σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
            I * π * (2 * m + 1)‖) := by
  have hpi := Real.pi_pos
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex n77_q18_par
  have hs0 := n77_q18_s0_pos he1 he12 he2
  refine ⟨min (min x0 (1 / 4)) (n77_q18_s0 e1 e2 / 200),
    lt_min (lt_min hx0 (by norm_num)) (by positivity),
    fun x hx hxs h1 h2 g1 g1' g2 g2' δR hR1 hR2 hR3 a ↦ ?_⟩
  have hx1 : ‖x‖ ≤ x0 := hxs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxs0 : ‖x‖ ≤ n77_q18_s0 e1 e2 / 200 := hxs.trans (min_le_right _ _)
  have hg := n77_q18_GLs_of he1 he2 ha2 ha12 ha1 hrc hx hxs0 h1 h2 g1 g1' g2 g2'
  have hε : |arg x| ≤ 175 * π / 180 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨hH, -⟩ := n77_q18_homL hg a δR
  obtain ⟨-, hHE2⟩ := n77_q18_homL hg (1 / 2) δR
  refine ⟨hH, hHE2, fun N hc1 hcR ↦ ?_, fun N c₁ c u hN hc0 _ hu s hs j hj σ hσ m ↦ ?_⟩
  · exact n77_q21_shiftL n77_q18_par hC0 hΦ hg hx1 hx4 hε g1.le (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
      hR1 hR2 hR3 a hc1 hcR
  · exact n77_q18_segL ha2.le ha12.le (by linarith) hrc.le hN hc0 hu hs j hj σ hσ m

/-- **v280 Lemma P386 (2)** (whole): for `95° < ε₁ ≤ ε₂ < 175°`, `0 < α₂ < α₁ < 89°`, `r_c > 0`:
(a) the geometry of `L₁ ∪ L₂` for every `ε` with `γ₁ ∈ (0°, 88°)`, `α₂ < γ₂ < 88°`;
(b) the homotopy, the shift identity under the text's conditions and the segment bound;
(c) the uniform bound `|H_a(s)| ≤ C_U exp((Re(ie^{−iε}G(w)) + 2πa Re(we^{−iε}))/|t|)`.
Scope: the conjunction of `n77_q9_geo_left`, `n77_q21_P386_twob`, `n77_q18_P386_twoc` with
shared parameters (see their Scope paragraphs).
[formalises: v280 Lemma P386 (2)] -/
theorem n77_q21_P386_two {e1 e2 α1 α2 rc : ℝ} (he1 : 95 * π / 180 < e1) (he12 : e1 ≤ e2)
    (he2 : e2 < 175 * π / 180) (ha2 : 0 < α2) (ha12 : α2 < α1) (ha1 : α1 < 89 * π / 180)
    (hrc : 0 < rc) :
    (∀ ε : ℝ, type_of% (n77_q9_geo_left (ε := ε) hrc ha2 ha12 ha1)) ∧
      type_of% (n77_q21_P386_twob he1 he12 he2 ha2 ha12 ha1 hrc) ∧
      type_of% (n77_q18_P386_twoc he1 he12 he2 ha2 ha12 ha1 hrc) :=
  ⟨fun _ ↦ n77_q9_geo_left hrc ha2 ha12 ha1, n77_q21_P386_twob he1 he12 he2 ha2 ha12 ha1 hrc,
    n77_q18_P386_twoc he1 he12 he2 ha2 ha12 ha1 hrc⟩

/-- **v280 Lemma P386 (1)** (whole): for `0 < α_max, γ_max < 90°`, `0 < ε_max < 180°`, on every
decoupled V-shaped contour `Γ_{γ_L, γ_R}` in the box: (a) the homotopy and the shift identity
for `H_a`, `H̃_a`, `H^{(0)}_{1/2}`, `H̃^{(0)}_{1/2}`; (b) the uniform `Φ_b` and kernel bounds and
the segment bound.
Scope: the conjunction of `n77_q18_P386_onea` and `n77_q10_P386_oneb` (see their Scope
paragraphs).
[formalises: v280 Lemma P386 (1)] -/
theorem n77_q21_P386_one {αm γm εm : ℝ} (hP : n77_q10_Par αm γm εm) :
    type_of% (n77_q18_P386_onea hP) ∧ type_of% (n77_q10_P386_oneb hP) :=
  ⟨n77_q18_P386_onea hP, n77_q10_P386_oneb hP⟩

/-- **v280 Lemma P386** (whole): parts (1) for every box `α_max, γ_max < 90°`, `ε_max < 180°`;
(2) for every `95° < ε₁ ≤ ε₂ < 175°`, `0 < α₂ < α₁ < 89°`, `r_c > 0`; (3) for every
`−60° ≤ ε₁ ≤ ε₂ ≤ 0°`, `0 < γ₀ < 88.5°`, `0 < r_c ≤ 2.15`, `−45° ≤ ψ_R < 0`, `c_s, δ_q > 0`.
Scope: the conjunction of `n77_q21_P386_one`, `n77_q21_P386_two` and `n77_q19_P386_three` (see
their Scope paragraphs).
[formalises: v280 Lemma P386] -/
theorem n77_q21_P386 :
    type_of% @n77_q21_P386_one ∧ type_of% @n77_q21_P386_two ∧ type_of% @n77_q19_P386_three :=
  ⟨@n77_q21_P386_one, @n77_q21_P386_two, @n77_q19_P386_three⟩

end MockTheta.N77
