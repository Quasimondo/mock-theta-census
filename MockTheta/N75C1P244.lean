module

public import MockTheta.MinusModel
public import QSeries.Analytic.ConvExp
import Mathlib.Tactic

/-!
# v211 Lemma P244: the product near the unit circle at `q = −1`

`ρ̂_i(u, s) = ρ̂(i·e^{iu}, s)` and `E_i(u, s) = E(u + π/2, s)` (`i·e^{iu} = e^{i(u+π/2)}`), with
`ρ̂`, `E` of Lemmas P238, P239 of v210, on `U = {|u − x₀| ≤ ½}`, `x₀ = −π/6`.

(a) `û = u + π/2` stays at distance `≥ π/3 − ½ > 1/π` from `2πℤ`, so `U × {|s| ≤ 1}` is a compact
subset of `Ω` (shifted), and a closed thickening of it still is; Lemmas P238 (b), P239 (a).

(b) On `Im u = t/2` the formula of Lemma P239 (b) holds with the whole Laplace integral. As in the
text, the kernel is cut at `s = 1`, here continuously: `ρ̂°(s) = ρ̂(z, clamp(s))`,
`clamp(s) = max(0, min(s, 1))`, which is bounded by the constant `c₁` of (a) for all real `s`;
`exp(∫₀^∞ e^{−s/τ}ρ̂°) = 1 + ∫₀^∞ e^{−s/τ}E°` (`QSeries.Analytic.laplace_convExp`), `E° = E_i` on
`[0, 1]`, the tail `∫₁^∞ e^{−s/τ}E°` is `O(e^{−ϰ})` because `|E°(s)| ≤ c₁e^{2(c₁s)^{1/2}}`, and
the difference of the two kernels contributes `∫₁^∞ e^{−s/τ}(ρ̂(z, s) − ρ̂(z, 1)) ds = O(e^{−ϰ})`
(`|ρ̂(z, s)| ≤ 1/(2t)` as in the text).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 QSeries.Analytic

/-! ### Notation -/

/-- `x₀ = −π/6`. -/
def n75_c1_x0 : ℂ := -((π / 6 : ℝ) : ℂ)

/-- `U = {u : |u − x₀| ≤ ½}`. -/
def n75_c1_U : Set ℂ := closedBall n75_c1_x0 (1 / 2)

/-- `(u, s) ↦ (u + π/2, s)`. -/
def n75_c1_sh (p : ℂ × ℂ) : ℂ × ℂ := (p.1 + π / 2, p.2)

/-- `ρ̂_i(u, s) = ρ̂(i·e^{iu}, s)` (`n75_c1_rhoI_eq`). -/
def n75_c1_rhoI (p : ℂ × ℂ) : ℂ := rhoP (n75_c1_sh p)

/-- `E_i(u, s) = E(u + π/2, s) = Σ_{k≥1} ρ̂_i^{∗k}(u, s)/k!`. -/
def n75_c1_EI (p : ℂ × ℂ) : ℂ := Econv (n75_c1_sh p)

/-- `U × {|s| ≤ 1}`. -/
def n75_c1_K : Set (ℂ × ℂ) := n75_c1_U ×ˢ closedBall 0 1

lemma n75_c1_rhoI_eq (u s : ℂ) : n75_c1_rhoI (u, s) = rhoHat (I * cexp (I * u)) s := by
  rw [n75_c1_rhoI, n75_c1_sh, rhoP, V211.I_mul_cexp]

lemma n75_c1_continuous_sh : Continuous n75_c1_sh := by
  unfold n75_c1_sh; fun_prop

lemma n75_c1_sh_mem {p : ℂ × ℂ} (hp : p ∈ n75_c1_K) : n75_c1_sh p ∈ Omega := by
  obtain ⟨h1, h2⟩ := hp
  rw [n75_c1_U, mem_closedBall, dist_eq_norm, n75_c1_x0] at h1
  rw [mem_closedBall, dist_zero_right] at h2
  have hp3 := Real.pi_gt_three
  have e : p.1 + π / 2 = (p.1 - -((π / 6 : ℝ) : ℂ)) + ((π / 3 : ℝ) : ℂ) := by push_cast; ring
  have n3 : ‖(((π / 3 : ℝ)) : ℂ)‖ = π / 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hup : ‖p.1 + π / 2‖ ≤ π := by
    rw [e]; refine (norm_add_le _ _).trans ?_; rw [n3]; linarith
  have hlo : π / 3 - 1 / 2 ≤ ‖p.1 + π / 2‖ := by
    rw [e]
    have h := norm_add_le (p.1 - -((π / 6 : ℝ) : ℂ) + ((π / 3 : ℝ) : ℂ))
      (-(p.1 - -((π / 6 : ℝ) : ℂ)))
    rw [norm_neg, show p.1 - -((π / 6 : ℝ) : ℂ) + ((π / 3 : ℝ) : ℂ) +
      -(p.1 - -((π / 6 : ℝ) : ℂ)) = ((π / 3 : ℝ) : ℂ) by ring, n3] at h
    linarith
  change ‖p.2‖ < π * infDist (p.1 + π / 2) S2pi
  rw [infDist_S2pi hup]
  nlinarith

/-! ### Part (a) -/

/-- **Lemma P244 (a)** of v211: `ρ̂_i` and `E_i` are analytic on a neighbourhood of
`U × {|s| ≤ 1}` and bounded there.

Scope: `ρ̂_i`, `E_i` are `n75_c1_rhoI`, `n75_c1_EI` (from `V210.rhoP`, `V210.Econv`); "analytic"
is complex-differentiable on an open set `N ⊂ ℂ²` (`DifferentiableOn ℂ`), as in Lemmas P238 (b),
P239 (a) of v210; the bound holds on all of `N`.
[formalises: v211 Lemma P244 (a)] -/
theorem n75_c1_P244_a : ∃ N : Set (ℂ × ℂ), IsOpen N ∧ n75_c1_K ⊆ N ∧
    DifferentiableOn ℂ n75_c1_rhoI N ∧ DifferentiableOn ℂ n75_c1_EI N ∧
    ∃ C : ℝ, ∀ p ∈ N, ‖n75_c1_rhoI p‖ ≤ C ∧ ‖n75_c1_EI p‖ ≤ C := by
  have hKc : IsCompact n75_c1_K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hΩ : IsOpen (n75_c1_sh ⁻¹' Omega) := isOpen_Omega.preimage n75_c1_continuous_sh
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hΩ fun p hp ↦ n75_c1_sh_mem hp
  have hsd : Differentiable ℂ n75_c1_sh := by
    unfold n75_c1_sh; fun_prop
  have hr : DifferentiableOn ℂ n75_c1_rhoI (n75_c1_sh ⁻¹' Omega) :=
    (lemmaP238_b.1.comp hsd.differentiableOn fun _ h ↦ h : _)
  have he : DifferentiableOn ℂ n75_c1_EI (n75_c1_sh ⁻¹' Omega) :=
    (lemmaP239_a.1.comp hsd.differentiableOn fun _ h ↦ h : _)
  have hcc : IsCompact (cthickening δ n75_c1_K) := hKc.cthickening
  obtain ⟨C1, hC1⟩ := hcc.exists_bound_of_continuousOn (hr.continuousOn.mono hsub)
  obtain ⟨C2, hC2⟩ := hcc.exists_bound_of_continuousOn (he.continuousOn.mono hsub)
  have hN : thickening δ n75_c1_K ⊆ n75_c1_sh ⁻¹' Omega :=
    (thickening_subset_cthickening _ _).trans hsub
  refine ⟨thickening δ n75_c1_K, isOpen_thickening, self_subset_thickening hδ _, hr.mono hN,
    he.mono hN, max C1 C2, fun p hp ↦ ?_⟩
  have hp' := thickening_subset_cthickening δ _ hp
  exact ⟨(hC1 p hp').trans (le_max_left _ _), (hC2 p hp').trans (le_max_right _ _)⟩

/-! ### The cut kernel -/

/-- `clamp(x) = max(0, min(x, 1))`. -/
def n75_c1_cl (x : ℝ) : ℝ := max 0 (min x 1)

lemma n75_c1_cl_mem (x : ℝ) : n75_c1_cl x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma n75_c1_cl_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : n75_c1_cl x = x := by
  rw [n75_c1_cl, min_eq_left hx.2, max_eq_right hx.1]

lemma n75_c1_continuous_cl : Continuous n75_c1_cl := by
  unfold n75_c1_cl; fun_prop

/-- The cut kernel `ρ̂°(û, s) = ρ̂(e^{iû}, clamp(Re s))`. -/
def n75_c1_Kc (p : ℂ × ℂ) : ℂ := rhoP (p.1, ((n75_c1_cl p.2.re : ℝ) : ℂ))

lemma n75_c1_Kc_real (w : ℂ) (x : ℝ) :
    n75_c1_Kc (w, (x : ℂ)) = rhoHat (cexp (I * w)) (n75_c1_cl x : ℂ) := by
  rw [n75_c1_Kc, rhoP, ofReal_re]

lemma n75_c1_convP_eq : ∀ n : ℕ, convP n = convPow rhoP n
  | 0 => rfl
  | n + 1 => by
    funext p
    change V210.segConv rhoP (convP n) p = QSeries.Analytic.segConv rhoP (convPow rhoP n) p
    rw [n75_c1_convP_eq n]
    rfl

lemma n75_c1_Econv_eq (p : ℂ × ℂ) : Econv p = convExp rhoP p := by
  rw [Econv, convExp]
  exact tsum_congr fun n ↦ by rw [n75_c1_convP_eq]

lemma n75_c1_convPow_Kc (w : ℂ) : ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
    convPow n75_c1_Kc n (w, (x : ℂ)) = convPow rhoP n (w, (x : ℂ))
  | 0, x, hx => by
    change n75_c1_Kc (w, (x : ℂ)) = rhoP (w, (x : ℂ))
    rw [n75_c1_Kc_real, n75_c1_cl_of_mem hx, rhoP]
  | n + 1, x, hx => by
    change QSeries.Analytic.segConv n75_c1_Kc (convPow n75_c1_Kc n) (w, (x : ℂ)) =
      QSeries.Analytic.segConv rhoP (convPow rhoP n) (w, (x : ℂ))
    simp only [QSeries.Analytic.segConv, segConvIntegrand]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : t * x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 hx.1, by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩
    have h2 : (1 - t) * x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (by linarith [ht.2]) hx.1, by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩
    rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; ring,
      show (1 - (t : ℂ)) * (x : ℂ) = (((1 - t) * x : ℝ) : ℂ) by push_cast; ring,
      n75_c1_convPow_Kc w n _ h2]
    congr 1
    rw [n75_c1_Kc_real, n75_c1_cl_of_mem h1, rhoP]

lemma n75_c1_convExp_Kc (w : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    convExp n75_c1_Kc (w, (x : ℂ)) = Econv (w, (x : ℂ)) := by
  rw [n75_c1_Econv_eq, convExp, convExp]
  exact tsum_congr fun n ↦ by rw [n75_c1_convPow_Kc w n x hx]

/-- `∫₁^∞ K·e^{−κx} dx = K·e^{−κ}/κ` bounds a tail. -/
lemma n75_c1_tail {f : ℝ → ℂ} {κ K : ℝ} (hκ : 0 < κ)
    (hf : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ K * Real.exp (-κ * x)) :
    ‖∫ x in Ioi (1 : ℝ), f x‖ ≤ K * Real.exp (-κ) / κ := by
  have hint := (exp_neg_integrableOn_Ioi 1 hκ).const_mul K
  refine (norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ hf x hx))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _]
  rw [mul_one, neg_div_neg_eq, mul_div_assoc]

lemma n75_c1_intOn {g : ℝ → ℂ} {τ : ℂ} {B : ℝ} (hτ : 0 < (1 / τ).re) (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ B) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * g x) (Ioi a) := by
  have hint := (exp_neg_integrableOn_Ioi a hτ).const_mul B
  refine hint.mono' (((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).mul
    hg).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, V210.norm_cexp_neg_div, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb x) (Real.exp_pos _).le

lemma n75_c1_exp_sub_one {D : ℂ} {M : ℝ} (hD : ‖D‖ ≤ M) :
    ‖cexp D - 1‖ ≤ (Real.exp M + 2) * ‖D‖ := by
  have hM := Real.exp_pos M
  by_cases h : ‖D‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    nlinarith [norm_nonneg D]
  · push Not at h
    have h1 : ‖cexp D‖ ≤ Real.exp M := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((Complex.re_le_norm D).trans hD)
    calc ‖cexp D - 1‖ ≤ ‖cexp D‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp M + 2 := by rw [norm_one]; linarith
      _ ≤ (Real.exp M + 2) * ‖D‖ := by nlinarith

/-! ### Part (b) -/

/-- **Lemma P244 (b)** of v211: for `0 < t ≤ ½`, `|σ| ≤ λ`, `u ∈ U` with `Im u = t/2`,
`τ = t(1 + iσ)`, `Q = e^{−2τ}`, `z = i·e^{iu}`, `ϰ = 1/(t(1 + σ²))`:
`1/(z; Q)_∞ = (1 − z)^{−1/2}e^{Li₂(z)/(2τ)}[1 + ∫₀¹ e^{−s/τ}E_i(u, s) ds + η]` with
`|η| ≤ C·e^{−ϰ}` and `|1 + ∫₀¹ e^{−s/τ}E_i ds| ≤ C`, `C` depending only on `λ`.

Scope: `t₀ = ½`; `(z; Q)_∞` is the infinite product (it converges), `Li₂` is `V210.Li2` and the
power is the principal one, as in Lemma P239 (b) of v210; `λ` is any real number.
[formalises: v211 Lemma P244 (b)] -/
theorem n75_c1_P244_b (Λ : ℝ) : ∃ C : ℝ, ∀ t σ : ℝ, ∀ u : ℂ, 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
    u ∈ n75_c1_U → u.im = t / 2 →
    Multipliable (fun k : ℕ ↦ 1 - I * cexp (I * u) * cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k) ∧
    ∃ η : ℂ, ‖η‖ ≤ C * Real.exp (-(1 / (t * (1 + σ ^ 2)))) ∧
      (∏' k : ℕ, (1 - I * cexp (I * u) * cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k))⁻¹ =
        (1 - I * cexp (I * u)) ^ (-1 / 2 : ℂ) *
          cexp (Li2 (I * cexp (I * u)) / (2 * ((t : ℂ) * (1 + σ * I)))) *
          (1 + (∫ s in (0 : ℝ)..1, cexp (-(s : ℂ) / ((t : ℂ) * (1 + σ * I))) *
            n75_c1_EI (u, (s : ℂ))) + η) ∧
      ‖1 + ∫ s in (0 : ℝ)..1, cexp (-(s : ℂ) / ((t : ℂ) * (1 + σ * I))) *
        n75_c1_EI (u, (s : ℂ))‖ ≤ C := by
  obtain ⟨N, -, hKN, -, -, Ca, hCa⟩ := n75_c1_P244_a
  have hx0K : ((n75_c1_x0, 0) : ℂ × ℂ) ∈ n75_c1_K :=
    ⟨mem_closedBall_self (by norm_num), mem_closedBall_self zero_le_one⟩
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa _ (hKN hx0K)).1
  set M : ℝ := 4 / 3 * (1 + Λ ^ 2) with hM
  set C₁ : ℝ := Ca * Real.exp (Ca * (1 + Λ ^ 2)) * Real.exp 1 * (1 + Λ ^ 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨max ((1 + Ca + C₁) * (Real.exp M + 2) * M + C₁) (1 + Ca),
    fun t σ u ht ht1 hσ hu hut ↦ ?_⟩
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by nlinarith [sq_abs σ, abs_nonneg σ]
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκre : (1 / τ).re = κ := V210.re_inv_tau ht
  have hûim : (u + π / 2 : ℂ).im = t / 2 := by simp [hut]
  have hû : 0 < (u + π / 2 : ℂ).im := by rw [hûim]; positivity
  have hz : ‖cexp (I * (u + π / 2))‖ < 1 := V210.norm_exp_Iu_lt hû
  have hzI : I * cexp (I * u) = cexp (I * (u + π / 2)) := V211.I_mul_cexp u
  have hcz : V210.cz (cexp (I * (u + π / 2))) ≤ 2 / (3 * t) := V211.cz_le_line ht ht1 hûim
  obtain ⟨hprod, hinv, -⟩ := V210.lemmaP239_b hû hτ
  -- the kernels
  have hKc_cont : Continuous fun x : ℝ ↦ n75_c1_Kc (u + π / 2, (x : ℂ)) := by
    have : (fun x : ℝ ↦ n75_c1_Kc (u + π / 2, (x : ℂ))) =
        fun x ↦ rhoHat (cexp (I * (u + π / 2))) ((n75_c1_cl x : ℝ) : ℂ) :=
      funext fun x ↦ n75_c1_Kc_real _ x
    rw [this]; exact (continuous_rhoHat_real hz).comp n75_c1_continuous_cl
  have hKb : ∀ y : ℝ, ‖n75_c1_Kc (u + π / 2, (y : ℂ))‖ ≤ Ca := by
    intro y
    rw [n75_c1_Kc_real]
    have hm : ((u, ((n75_c1_cl y : ℝ) : ℂ)) : ℂ × ℂ) ∈ n75_c1_K := ⟨hu, by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (n75_c1_cl_mem y).1]; exact (n75_c1_cl_mem y).2⟩
    exact (hCa _ (hKN hm)).1
  have hKb2 : ∀ y : ℝ, ‖n75_c1_Kc (u + π / 2, (y : ℂ))‖ ≤ 2 / (3 * t) := fun y ↦ by
    rw [n75_c1_Kc_real]; exact (norm_rhoHat_le hz _).trans hcz
  have hrho_cont : Continuous fun x : ℝ ↦ rhoP (u + π / 2, (x : ℂ)) := continuous_rhoHat_real hz
  have hrho_b : ∀ x : ℝ, ‖rhoP (u + π / 2, (x : ℂ))‖ ≤ 2 / (3 * t) := fun x ↦
    (norm_rhoHat_le hz x).trans hcz
  have hξ : 0 < (1 / τ).re := by rw [hκre]; exact hκ0
  have e_exp : ∀ x : ℝ, cexp (-(1 / τ) * x) = cexp (-(x : ℂ) / τ) := fun x ↦ by
    congr 1; ring
  have hL1 := laplace_convExp hrho_cont hrho_b hξ
  have hL2 := laplace_convExp hKc_cont hKb hξ
  simp only [e_exp] at hL1 hL2
  have hi1 := n75_c1_intOn hξ hrho_cont hrho_b 0
  have hi2 := n75_c1_intOn hξ hKc_cont hKb 0
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- the difference of the kernels
  have hD : ‖(∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * rhoP (u + π / 2, (x : ℂ))) -
      ∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * n75_c1_Kc (u + π / 2, (x : ℂ))‖ ≤
        M * Real.exp (-κ) := by
    rw [← integral_sub hi1 hi2]
    have hi3 : IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * rhoP (u + π / 2, (x : ℂ)) -
        cexp (-(x : ℂ) / τ) * n75_c1_Kc (u + π / 2, (x : ℂ))) (Ioi 0) := hi1.sub hi2
    rw [← Ioc_union_Ioi_eq_Ioi h01, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi3.mono_set Ioc_subset_Ioi_self) (hi3.mono_set (Ioi_subset_Ioi h01))]
    have h0 : ∫ x in Ioc (0 : ℝ) 1, (cexp (-(x : ℂ) / τ) * rhoP (u + π / 2, (x : ℂ)) -
        cexp (-(x : ℂ) / τ) * n75_c1_Kc (u + π / 2, (x : ℂ))) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [n75_c1_Kc_real, n75_c1_cl_of_mem ⟨hx.1.le, hx.2⟩]
      exact sub_self _
    rw [h0, zero_add]
    refine (n75_c1_tail hκ0 (K := 4 / (3 * t)) fun x _ ↦ ?_).trans ?_
    · rw [← mul_sub, norm_mul, V210.norm_cexp_neg_div, hκre, mul_comm (4 / (3 * t))]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.exp_pos _).le
      have := hrho_b x; have := hKb2 x
      have e : 4 / (3 * t) = 2 / (3 * t) + 2 / (3 * t) := by ring
      linarith
    · have e : 4 / (3 * t) * Real.exp (-κ) / κ = 4 / 3 * (1 + σ ^ 2) * Real.exp (-κ) := by
        rw [hκ]; field_simp
      rw [e, hM]
      gcongr
  -- the cut convolution exponential
  set E0 : ℝ → ℂ := fun x ↦ convExp n75_c1_Kc (u + π / 2, (x : ℂ)) with hE0
  have hE0m : Measurable E0 := by
    change Measurable fun x : ℝ ↦ ∑' n : ℕ,
      convPowR n75_c1_Kc (u + π / 2) n x / ((n + 1).factorial : ℂ)
    exact Measurable.tsum fun n ↦ ((continuous_convPowR hKc_cont n).div_const _).measurable
  have hE0b : ∀ x : ℝ, ‖E0 x‖ ≤ Ca * Real.exp (2 * √(Ca * |x|)) := fun x ↦ by
    have h := norm_convExp_le (K := n75_c1_Kc) (u := u + π / 2) (s := (x : ℂ)) (c := Ca)
      (fun t _ ↦ by
        rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; rfl]
        exact hKb _)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  have hi4 : IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * E0 x) (Ioi 0) := by
    have hb := (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < κ / 2)).const_mul
      (Ca * Real.exp (2 * Ca / κ))
    refine hb.mono' (((by fun_prop : Continuous fun s : ℝ ↦ cexp (-(s : ℂ) / τ)).measurable.mul
      hE0m).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [norm_mul, V210.norm_cexp_neg_div, hκre]
    have h1 := hE0b s
    rw [abs_of_nonneg hs0] at h1
    have h2 : 2 * √(Ca * s) ≤ κ / 2 * s + Ca / (κ / 2) :=
      V210.two_sqrt_le hCa0 hs0 (by positivity)
    calc Real.exp (-κ * s) * ‖E0 s‖
        ≤ Real.exp (-κ * s) * (Ca * Real.exp (κ / 2 * s + Ca / (κ / 2))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = Ca * Real.exp (2 * Ca / κ) * Real.exp (-(κ / 2) * s) := by
          rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; field_simp; ring
  set I₁ := ∫ s in (0 : ℝ)..1, cexp (-(s : ℂ) / τ) * n75_c1_EI (u, (s : ℂ)) with hI₁
  set η₁ := ∫ x in Ioi (1 : ℝ), cexp (-(x : ℂ) / τ) * E0 x with hη₁def
  have hsplit : ∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * E0 x = I₁ + η₁ := by
    rw [← Ioc_union_Ioi_eq_Ioi h01, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi4.mono_set Ioc_subset_Ioi_self) (hi4.mono_set (Ioi_subset_Ioi h01)),
      hI₁, intervalIntegral.integral_of_le h01]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp only [hE0]
    rw [n75_c1_convExp_Kc _ ⟨hx.1.le, hx.2⟩]
    rfl
  have hη₁ : ‖η₁‖ ≤ C₁ * Real.exp (-κ) := by
    set ε := t * κ with hεdef
    have hε : ε = 1 / (1 + σ ^ 2) := by rw [hεdef, hκ]; field_simp
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]; nlinarith [sq_nonneg σ]
    have hκε : κ - ε = (1 - t) / (t * (1 + σ ^ 2)) := by rw [hεdef, hκ]; field_simp
    have hκε0 : 0 < κ - ε := by rw [hκε]; apply div_pos (by linarith); positivity
    have hCaε : Ca / ε ≤ Ca * (1 + Λ ^ 2) := by
      rw [hε, div_div_eq_mul_div, div_one]; gcongr
    refine (n75_c1_tail hκε0 (K := Ca * Real.exp (Ca * (1 + Λ ^ 2))) fun x hx ↦ ?_).trans ?_
    · have hx0 : 0 ≤ x := by linarith
      rw [norm_mul, V210.norm_cexp_neg_div, hκre]
      have h1 := hE0b x
      rw [abs_of_nonneg hx0] at h1
      have h2 : 2 * √(Ca * x) ≤ ε * x + Ca / ε := V210.two_sqrt_le hCa0 hx0 hε0
      calc Real.exp (-κ * x) * ‖E0 x‖
          ≤ Real.exp (-κ * x) * (Ca * Real.exp (ε * x + Ca * (1 + Λ ^ 2))) := by
            gcongr; exact h1.trans (by gcongr; linarith)
        _ = Ca * Real.exp (Ca * (1 + Λ ^ 2)) * Real.exp (-(κ - ε) * x) := by
            rw [show -(κ - ε) * x = -κ * x + ε * x by ring, Real.exp_add, Real.exp_add]
            ring
    · have h1 : Real.exp (-(κ - ε)) = Real.exp ε * Real.exp (-κ) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.2 hε1
      have h3 : 1 / (κ - ε) ≤ 1 + Λ ^ 2 := by
        rw [hκε, one_div_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul (show t ≤ 1 - t by linarith) (show 1 + σ ^ 2 ≤ 1 + Λ ^ 2 by
          linarith) (by positivity) (by linarith)]
      have hK0 : 0 ≤ Ca * Real.exp (Ca * (1 + Λ ^ 2)) := by positivity
      calc Ca * Real.exp (Ca * (1 + Λ ^ 2)) * Real.exp (-(κ - ε)) / (κ - ε)
          = Ca * Real.exp (Ca * (1 + Λ ^ 2)) * Real.exp ε * Real.exp (-κ) * (1 / (κ - ε)) := by
            rw [h1]; ring
        _ ≤ Ca * Real.exp (Ca * (1 + Λ ^ 2)) * Real.exp 1 * Real.exp (-κ) * (1 + Λ ^ 2) := by
            gcongr
        _ = C₁ * Real.exp (-κ) := by rw [hC₁]; ring
  have hB : ‖1 + I₁‖ ≤ 1 + Ca := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    gcongr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := Ca)
      (f := fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * n75_c1_EI (u, (s : ℂ))) fun x hx ↦ by
        rw [uIoc_of_le h01] at hx
        rw [norm_mul, V210.norm_cexp_neg_div, hκre]
        have hm : ((u, (x : ℂ)) : ℂ × ℂ) ∈ n75_c1_K := ⟨hu, by
          rw [mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg hx.1.le]; exact hx.2⟩
        have he : Real.exp (-κ * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hx.1])
        have := (hCa _ (hKN hm)).2
        nlinarith [norm_nonneg (n75_c1_EI (u, (x : ℂ))), Real.exp_pos (-κ * x)]
    rw [sub_zero, abs_one, mul_one] at h
    exact h
  -- assembling
  set D := (∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * rhoP (u + π / 2, (x : ℂ))) -
    ∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * n75_c1_Kc (u + π / 2, (x : ℂ)) with hDdef
  have hexpκ : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hDM : ‖D‖ ≤ M := hD.trans (by nlinarith [Real.exp_pos (-κ)])
  have hη₁C : ‖η₁‖ ≤ C₁ := hη₁.trans (by nlinarith [Real.exp_pos (-κ)])
  refine ⟨by rw [hzI]; exact hprod.multipliable, (1 + I₁ + η₁) * (cexp D - 1) + η₁, ?_, ?_, ?_⟩
  · have hED := n75_c1_exp_sub_one hDM
    have hM0 : 0 ≤ M := by positivity
    calc ‖(1 + I₁ + η₁) * (cexp D - 1) + η₁‖
        ≤ ‖1 + I₁ + η₁‖ * ‖cexp D - 1‖ + ‖η₁‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (1 + Ca + C₁) * ((Real.exp M + 2) * (M * Real.exp (-κ))) + C₁ * Real.exp (-κ) := by
          gcongr
          · exact (norm_add_le _ _).trans (by linarith)
          · exact hED.trans (by gcongr)
      _ = ((1 + Ca + C₁) * (Real.exp M + 2) * M + C₁) * Real.exp (-κ) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [hzI, hprod.tprod_eq, hinv]
    congr 1
    simp only [n75_c1_Econv_eq]
    rw [hL1]
    have hL0 : cexp (∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * n75_c1_Kc (u + π / 2, (x : ℂ))) =
        1 + (I₁ + η₁) := by
      rw [← hsplit]; simp only [hE0] at hL2 ⊢; rw [hL2]; ring
    have hsum : (∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * rhoP (u + π / 2, (x : ℂ))) =
        (∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / τ) * n75_c1_Kc (u + π / 2, (x : ℂ))) + D := by
      rw [hDdef]; ring
    rw [hsum, Complex.exp_add, hL0]
    ring
  · exact hB.trans (le_max_right _ _)

/-- **Lemma P244** of v211, (a) and (b).

Scope: as in `n75_c1_P244_a` and `n75_c1_P244_b`.
[formalises: v211 Lemma P244] -/
theorem n75_c1_P244 :
    (∃ N : Set (ℂ × ℂ), IsOpen N ∧ n75_c1_K ⊆ N ∧
      DifferentiableOn ℂ n75_c1_rhoI N ∧ DifferentiableOn ℂ n75_c1_EI N ∧
      ∃ C : ℝ, ∀ p ∈ N, ‖n75_c1_rhoI p‖ ≤ C ∧ ‖n75_c1_EI p‖ ≤ C) ∧
    ∀ Λ : ℝ, ∃ C : ℝ, ∀ t σ : ℝ, ∀ u : ℂ, 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
      u ∈ n75_c1_U → u.im = t / 2 →
      Multipliable (fun k : ℕ ↦ 1 - I * cexp (I * u) * cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k) ∧
      ∃ η : ℂ, ‖η‖ ≤ C * Real.exp (-(1 / (t * (1 + σ ^ 2)))) ∧
        (∏' k : ℕ, (1 - I * cexp (I * u) * cexp (-2 * ((t : ℂ) * (1 + σ * I))) ^ k))⁻¹ =
          (1 - I * cexp (I * u)) ^ (-1 / 2 : ℂ) *
            cexp (Li2 (I * cexp (I * u)) / (2 * ((t : ℂ) * (1 + σ * I)))) *
            (1 + (∫ s in (0 : ℝ)..1, cexp (-(s : ℂ) / ((t : ℂ) * (1 + σ * I))) *
              n75_c1_EI (u, (s : ℂ))) + η) ∧
        ‖1 + ∫ s in (0 : ℝ)..1, cexp (-(s : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          n75_c1_EI (u, (s : ℂ))‖ ≤ C :=
  ⟨n75_c1_P244_a, n75_c1_P244_b⟩

end MockTheta.N75
