module

public import QSeries.Modular.ValenceIndex
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# A valence bound for projectively invariant functions on `Γ(N)`

Let `N ≥ 3` and let `f : ℍ → ℂ` be holomorphic and invariant under `Γ(N)` in weight `k` only up to
constants: for each `γ ∈ Γ(N)` there is a `C_γ ∈ ℂ` with `f(γτ) = C_γ (cτ + d)^k f(τ)`. No
boundedness at the cusps is assumed; instead `‖f(τ)‖ ≤ K (1 + (Im τ)^{-A})`. If moreover
`f(τ) = O(e^{-2πB Im τ})` as `Im τ → ∞` and `k [SL(2, ℤ) : Γ(N)] < 24NB`, then `f = 0`
(`eq_zero_of_projInvariant_index`); with `[SL(2, ℤ) : Γ(N)] ≤ N · #unimodRows N` the condition
`k · #unimodRows N < 24B` suffices (`eq_zero_of_projInvariant`).

Proof:
* `isBoundedAtImInfty_of_periodic`: each translate `φ = f ∣[k] g`, `g ∈ SL(2, ℤ)`, satisfies
  `φ(τ + N) = C φ(τ)`; polynomial growth forces `‖C‖ = 1` (`norm_eq_one_of_growth`), and then
  `φ(τ) e(-ατ)` (`C = e(Nα)`, `0 ≤ α < 1/N`) is `N`-periodic and `o(e^{2π Im τ/N})`, so its cusp
  function has a removable singularity at `0` (`bdd_of_periodic_of_growth`): `φ` is bounded at
  `i∞`.
* `projNorm`, `projNorm_slash`, `pow_twelve_slash`: the product `F` of the translates over the
  cosets of `Γ(N)` satisfies `F ∣ h = χ(h) F` with a character `χ` of `SL(2, ℤ)`, so `χ¹² = 1`
  (`S⁴ = 1`, `S² = (ST)³`) and `F¹²` is a level-one modular form (`levelOneOf`).
* The `2N` cosets of `±Tʲ` contribute `O(e^{-2πB Im τ})` each (`slash_pmT_isBigO`), so
  `ord_∞ F¹² ≥ 24NB > km`, contradicting `ModularForm.sturm_bound_levelOne` unless `F = 0`.
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup Filter Asymptotics
open Function Topology
open scoped MatrixGroups ModularForm Manifold Real

noncomputable section

namespace QSeries.Modular

/-- **Removable singularity at `i∞`**: an `h`-periodic function, holomorphic on `Im z > 0`, with
`‖p z‖ ≤ K e^{c Im z}` (`c < 2π/h`) on a period strip high up, is bounded high up. -/
lemma bdd_of_periodic_of_growth {p : ℂ → ℂ} {h c K Y : ℝ} (hh : 0 < h) (hc : c < 2 * π / h)
    (hp : Periodic p h) (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ p z)
    (hb : ∀ z : ℂ, Y ≤ z.im → 0 ≤ z.re → z.re ≤ h → ‖p z‖ ≤ K * Real.exp (c * z.im)) :
    ∃ M Y' : ℝ, ∀ z : ℂ, Y' ≤ z.im → ‖p z‖ ≤ M := by
  have hb' : ∀ z : ℂ, Y ≤ z.im → ‖p z‖ ≤ K * Real.exp (c * z.im) := by
    intro z hz
    set n : ℤ := ⌊z.re / h⌋
    have e := hp.sub_int_mul_eq (x := z) n
    have h1 : (n : ℝ) ≤ z.re / h := Int.floor_le _
    have h2 : z.re / h < n + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hh] at h1
    rw [div_lt_iff₀ hh] at h2
    rw [← e]
    have hre : (z - n * h).re = z.re - n * h := by simp
    have him : (z - n * h).im = z.im := by simp
    refine (hb _ (by rw [him]; exact hz) (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    rw [him]
  have ho : p =o[comap Complex.im atTop] fun z ↦ Real.exp (2 * π * z.im / h) := by
    have h1 : p =O[comap Complex.im atTop] fun z ↦ Real.exp (c * z.im) := by
      refine IsBigO.of_bound K ?_
      filter_upwards [preimage_mem_comap (Ici_mem_atTop Y)] with z hz
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb' z hz
    refine h1.trans_isLittleO ?_
    rw [Real.isLittleO_exp_comp_exp_comp]
    have : Tendsto (fun z : ℂ ↦ (2 * π / h - c) * z.im) (comap Complex.im atTop) atTop :=
      Tendsto.const_mul_atTop (sub_pos.2 hc) tendsto_comap
    refine this.congr fun z ↦ by ring
  set F := Function.Periodic.cuspFunction h p
  have hF : F =o[𝓝[≠] 0] fun q ↦ q⁻¹ := by
    have h1 := ho.comp_tendsto (Function.Periodic.invQParam_tendsto hh)
    rw [← isLittleO_norm_right]
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (Function.Periodic.cuspFunction_eq_of_ne_zero h p hq).symm
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
      simp only [comp_apply, Function.Periodic.im_invQParam, norm_inv]
      rw [show 2 * π * (-h / (2 * π) * Real.log ‖q‖) / h = -Real.log ‖q‖ by
        field_simp, Real.exp_neg, Real.exp_log hq']
  have hev := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero hh hp
    (h_hol := by
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop 0)] with z hz using hd z hz)
  rw [eventually_nhdsWithin_iff] at hev
  set S := {q : ℂ | q ∈ ({0} : Set ℂ)ᶜ → DifferentiableAt ℂ F q}
  have hS : S ∈ 𝓝 0 := hev
  have hdS : DifferentiableOn ℂ F (S \ {0}) := fun x hx ↦ (hx.1 hx.2).differentiableWithinAt
  have hconst : (fun _ : ℂ ↦ F 0) =o[𝓝[≠] 0] fun q : ℂ ↦ q⁻¹ :=
    isLittleO_const_left.2 (Or.inr tendsto_norm_inv_nhdsNE_zero_atTop)
  have := Complex.differentiableOn_update_limUnder_of_isLittleO hS hdS
    (by simpa only [sub_zero] using hF.sub hconst)
  rw [← Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne, update_eq_self] at this
  have hcont := (this.differentiableAt hS).continuousAt
  have hev2 : ∀ᶠ q in 𝓝 (0 : ℂ), ‖F q‖ ≤ ‖F 0‖ + 1 := by
    filter_upwards [hcont.norm.eventually (gt_mem_nhds (lt_add_one ‖F 0‖))] with q hq
    exact hq.le
  have hev3 := (Function.Periodic.qParam_tendsto hh).eventually
    (eventually_nhdsWithin_of_eventually_nhds hev2)
  obtain ⟨t, ht, hts⟩ := mem_comap.1 hev3
  obtain ⟨Y', hY'⟩ := mem_atTop_sets.1 ht
  refine ⟨‖F 0‖ + 1, Y', fun z hz ↦ ?_⟩
  have := hts (hY' _ hz)
  simpa [F, Function.Periodic.eq_cuspFunction hh.ne' hp] using this


/-- `ofComplex (z + N) = N +ᵥ ofComplex z` for `Im z > 0`. -/
lemma ofComplex_add_nat {z : ℂ} (hz : 0 < z.im) (N : ℕ) :
    ofComplex (z + N) = ((N : ℝ) +ᵥ ofComplex z) := by
  have hz' : 0 < (z + N).im := by simpa using hz
  ext
  rw [ofComplex_apply_of_im_pos hz', coe_vadd, ofComplex_apply_of_im_pos hz]
  push_cast; ring

/-- A holomorphic `φ` with `φ(τ + N) = C φ(τ)`, `‖C‖ = 1`, of polynomial growth in `Im τ` on the
strip `0 ≤ Re τ ≤ N`, `Im τ ≥ 1`, is bounded at `i∞` (twist by `e(-ατ)`, `C = e(Nα)`,
`0 ≤ α < 1/N`, and remove the singularity of the cusp function). -/
lemma isBoundedAtImInfty_of_periodic {φ : ℍ → ℂ} {N : ℕ} [NeZero N] {C : ℂ} (hφ : MDiff φ)
    (hC : ‖C‖ = 1) (hper : ∀ τ : ℍ, φ ((N : ℝ) +ᵥ τ) = C * φ τ) {K : ℝ} {A : ℕ}
    (hb : ∀ τ : ℍ, 1 ≤ τ.im → 0 ≤ τ.re → τ.re ≤ N → ‖φ τ‖ ≤ K * τ.im ^ A) :
    IsBoundedAtImInfty φ := by
  have hN : (0 : ℝ) < N := by have := NeZero.ne N; positivity
  set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg C)
  have hθm := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg C)
  rw [zero_add] at hθm
  have hθ : Complex.exp (θ * Complex.I) = C := by
    have e1 := Complex.norm_mul_exp_arg_mul_I C
    rw [hC, Complex.ofReal_one, one_mul] at e1
    rw [← e1, show θ = Complex.arg C - toIcoDiv Real.two_pi_pos 0 (Complex.arg C) • (2 * π) from
      rfl, zsmul_eq_mul]
    push_cast
    rw [sub_mul, Complex.exp_sub, show (toIcoDiv Real.two_pi_pos 0 C.arg : ℂ) * (2 * π) *
      Complex.I = (toIcoDiv Real.two_pi_pos 0 C.arg : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  set p : ℂ → ℂ := fun z ↦
    if 0 < z.im then φ (ofComplex z) * Complex.exp (-(θ / N) * Complex.I * z) else 0
  have hp : Periodic p N := by
    intro z
    by_cases hz : 0 < z.im
    · have hz' : 0 < (z + N).im := by simpa using hz
      simp only [p, hz, hz', ↓reduceIte, ofComplex_add_nat hz, hper]
      rw [← hθ, mul_add, Complex.exp_add]
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      have : -(θ / N : ℂ) * Complex.I * N = -(θ * Complex.I) := by
        field_simp
      rw [this, Complex.exp_neg]
      field_simp
    · have hz' : ¬ 0 < (z + N).im := by simpa using hz
      simp only [p, hz, hz', ↓reduceIte]
  have hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ p z := by
    intro z hz
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) z :=
      (UpperHalfPlane.mdifferentiable_iff.1 hφ).differentiableAt (hopen.mem_nhds hz)
    have h2 : DifferentiableAt ℂ (fun z ↦ (φ ∘ ofComplex) z *
        Complex.exp (-(θ / N) * Complex.I * z)) z :=
      h1.mul ((differentiableAt_id.const_mul _).cexp)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [p, show 0 < w.im from hw, ↓reduceIte, comp_apply]
  set δ := (2 * π - θ) / (2 * N)
  have hδ : 0 < δ := div_pos (by linarith [hθm.2]) (by positivity)
  obtain ⟨V, hV⟩ := eventually_atTop.1 ((isLittleO_pow_exp_pos_mul_atTop A hδ).bound one_pos)
  have hbp : ∀ z : ℂ, max 1 V ≤ z.im → 0 ≤ z.re → z.re ≤ N →
      ‖p z‖ ≤ max K 0 * Real.exp ((θ / N + δ) * z.im) := by
    intro z hz h0 h1
    have hz1 : 1 ≤ z.im := (le_max_left _ _).trans hz
    have hzpos : 0 < z.im := by linarith
    have hτ := hb (ofComplex z) (by rwa [ofComplex_apply_of_im_pos hzpos])
      (by rwa [ofComplex_apply_of_im_pos hzpos]) (by rwa [ofComplex_apply_of_im_pos hzpos])
    have hv := hV z.im ((le_max_right _ _).trans hz)
    simp only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (pow_nonneg hzpos.le A)] at hv
    simp only [p, hzpos, ↓reduceIte, norm_mul, Complex.norm_exp]
    have hre : (-(θ / N : ℂ) * Complex.I * z).re = θ / N * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, add_mul, Real.exp_add]
    have hK : ‖φ (ofComplex z)‖ ≤ max K 0 * Real.exp (δ * z.im) := by
      refine hτ.trans ?_
      calc K * (UpperHalfPlane.im (ofComplex z)) ^ A ≤ max K 0 * z.im ^ A := by
            rw [ofComplex_apply_of_im_pos hzpos]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hzpos.le A)
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (le_max_right _ _)
    calc ‖φ (ofComplex z)‖ * Real.exp (θ / N * z.im)
        ≤ max K 0 * Real.exp (δ * z.im) * Real.exp (θ / N * z.im) :=
          mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
      _ = _ := by ring
  have hc : θ / N + δ < 2 * π / N := by
    simp only [δ]
    rw [div_add_div _ _ hN.ne' (by positivity), div_lt_div_iff₀ (by positivity) hN]
    nlinarith [mul_lt_mul_of_pos_left hθm.2 (mul_pos hN hN)]
  obtain ⟨M, Y', hM⟩ := bdd_of_periodic_of_growth hN hc hp hd hbp
  rw [isBoundedAtImInfty_iff]
  refine ⟨M, max Y' 1, fun τ hτ ↦ ?_⟩
  have hτpos := τ.im_pos
  have h1 := hM τ ((le_max_left _ _).trans hτ)
  simp only [p, show 0 < (τ : ℂ).im from hτpos, ↓reduceIte, ofComplex_apply, norm_mul,
    Complex.norm_exp] at h1
  have hre : (-(θ / N : ℂ) * Complex.I * τ).re = θ / N * τ.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre] at h1
  have : 1 ≤ Real.exp (θ / N * τ.im) :=
    Real.one_le_exp (mul_nonneg (div_nonneg hθm.1 hN.le) hτpos.le)
  nlinarith [norm_nonneg (φ τ)]


/-- `‖cτ + d‖² = (c Re τ + d)² + (c Im τ)²`. -/
lemma norm_denom_sq (g : SL(2, ℤ)) (τ : ℍ) :
    ‖denom g τ‖ ^ 2 = ((g 1 0 : ℝ) * τ.re + g 1 1) ^ 2 + ((g 1 0 : ℝ) * τ.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [denom]; ring

/-- `Im(gτ) = Im τ / ‖cτ + d‖²`. -/
lemma im_smul_SL (g : SL(2, ℤ)) (τ : ℍ) : (g • τ).im = τ.im / ‖denom g τ‖ ^ 2 := by
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]

/-- `‖cτ + d‖⁻ᵏ ≤ 1 + (Im τ)⁻ᵏ` for the bottom row `(c, d)` of `g ∈ SL(2, ℤ)`. -/
lemma norm_denom_zpow_le (g : SL(2, ℤ)) (τ : ℍ) (k : ℕ) :
    ‖denom g τ‖ ^ (-(k : ℤ)) ≤ 1 + τ.im⁻¹ ^ k := by
  have hv := τ.im_pos
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  by_cases hc : g 1 0 = 0
  · have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.2; rwa [Matrix.det_fin_two] at this
    rw [hc, mul_zero, sub_zero] at hdet
    have hd : g 1 1 = 1 ∨ g 1 1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hdet |>.elim
      (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    have : ‖denom g τ‖ = 1 := by
      rcases hd with hd | hd <;> simp [denom, hc, hd]
    rw [this]; simp only [inv_one, one_pow]
    linarith [pow_nonneg (inv_nonneg.2 hv.le) k]
  · have h1 : τ.im ≤ ‖denom g τ‖ := by
      have hc' : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      calc τ.im ≤ |(g 1 0 : ℝ)| * τ.im := le_mul_of_one_le_left hv.le hc'
        _ = |(denom g τ).im| := by simp [denom, abs_mul, abs_of_pos hv]
        _ ≤ _ := Complex.abs_im_le_norm _
    have : ‖denom g τ‖⁻¹ ^ k ≤ τ.im⁻¹ ^ k :=
      pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ hv h1) k
    linarith

/-- Growth of the translates `f ∣[k] g` of a function of polynomial growth in `1/Im τ`. -/
lemma norm_slash_le {f : ℍ → ℂ} {K : ℝ} {A : ℕ} (hK : 0 ≤ K)
    (hf : ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A)) (k : ℕ) (g : SL(2, ℤ)) (τ : ℍ) :
    ‖(f ∣[(k : ℤ)] g) τ‖ ≤ K * (1 + (3 * ((g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2) *
      (1 + τ.re ^ 2 + τ.im ^ 2) / τ.im) ^ A) * (1 + τ.im⁻¹ ^ k) := by
  have hv := τ.im_pos
  rw [SL_slash_apply, norm_mul, norm_zpow]
  refine mul_le_mul ?_ (norm_denom_zpow_le g τ k) (by positivity) (by positivity)
  refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  gcongr
  have hD := norm_denom_sq g τ
  have hpos : 0 < ‖denom g τ‖ := norm_pos_iff.2 (denom_ne_zero _ _)
  rw [im_smul_SL, inv_div]
  gcongr
  rw [hD]
  set c : ℝ := ((g 1 0 : ℤ) : ℝ); set d : ℝ := ((g 1 1 : ℤ) : ℝ)
  nlinarith [sq_nonneg (c * τ.re - d), sq_nonneg (c * τ.re), sq_nonneg d, sq_nonneg c,
    sq_nonneg (c * τ.im), sq_nonneg (d * τ.re), sq_nonneg (d * τ.im)]


/-- Polynomial growth of `f ∣[k] g` in `Im τ` on the strip `0 ≤ Re τ ≤ N`, `Im τ ≥ 1`. -/
lemma norm_slash_le_strip {f : ℍ → ℂ} {K : ℝ} {A : ℕ} (hK : 0 ≤ K)
    (hf : ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A)) (k N : ℕ) (g : SL(2, ℤ)) :
    ∃ K₁ : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → 0 ≤ τ.re → τ.re ≤ N →
      ‖(f ∣[(k : ℤ)] g) τ‖ ≤ K₁ * τ.im ^ A := by
  set L : ℝ := 3 * ((g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2)
  have hL : 0 ≤ L := by positivity
  refine ⟨K * (1 + (L * (2 + N ^ 2)) ^ A) * 2, fun τ h1 h2 h3 ↦ ?_⟩
  have hv : 0 < τ.im := by linarith
  refine (norm_slash_le hK hf k g τ).trans ?_
  have e1 : L * (1 + τ.re ^ 2 + τ.im ^ 2) / τ.im ≤ L * (2 + N ^ 2) * τ.im := by
    rw [div_le_iff₀ hv]
    have hre2 : τ.re ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ h2 h3 2
    have him2 : 1 ≤ τ.im ^ 2 := one_le_pow₀ h1
    have : 1 + τ.re ^ 2 + τ.im ^ 2 ≤ (2 + N ^ 2) * τ.im ^ 2 := by nlinarith
    nlinarith
  have e2 : 1 + τ.im⁻¹ ^ k ≤ 2 := by
    have : τ.im⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.2 hv.le) (inv_le_one_of_one_le₀ h1)
    linarith
  have e3 : (1 : ℝ) ≤ τ.im ^ A := one_le_pow₀ h1
  have e4 : (L * (1 + τ.re ^ 2 + τ.im ^ 2) / τ.im) ^ A ≤ (L * (2 + N ^ 2)) ^ A * τ.im ^ A := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 A
  have e5 : 0 ≤ (L * (2 + N ^ 2)) ^ A := by positivity
  calc K * (1 + (L * (1 + τ.re ^ 2 + τ.im ^ 2) / τ.im) ^ A) * (1 + τ.im⁻¹ ^ k)
      ≤ K * ((1 + (L * (2 + N ^ 2)) ^ A) * τ.im ^ A) * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hK) e2 (by positivity)
          (by positivity)
    _ = _ := by ring

/-- Polynomial growth of `f ∣[k] g` along the translates `τ₁ + mN`, `m ∈ ℤ`. -/
lemma norm_slash_le_translate {f : ℍ → ℂ} {K : ℝ} {A : ℕ} (hK : 0 ≤ K)
    (hf : ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A)) (k N : ℕ) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ K₂ : ℝ, ∀ m : ℤ,
      ‖(f ∣[(k : ℤ)] g) (((m * N : ℤ) : ℝ) +ᵥ τ₁)‖ ≤ K₂ * (1 + (m : ℝ) ^ 2) ^ A := by
  set L : ℝ := 3 * ((g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2)
  have hL : 0 ≤ L := by positivity
  set u := τ₁.re; set v := τ₁.im
  have hv : 0 < v := τ₁.im_pos
  set L₂ : ℝ := 1 + 2 * u ^ 2 + v ^ 2 + 2 * N ^ 2
  refine ⟨K * (1 + (L * L₂ / v) ^ A) * (1 + v⁻¹ ^ k), fun m ↦ ?_⟩
  refine (norm_slash_le hK hf k g _).trans ?_
  have hre : (((m * N : ℤ) : ℝ) +ᵥ τ₁).re = m * N + u := by simp [u]
  have him : (((m * N : ℤ) : ℝ) +ᵥ τ₁).im = v := by simp [v]
  rw [hre, him]
  have e1 : L * (1 + (m * N + u) ^ 2 + v ^ 2) / v ≤ L * L₂ / v * (1 + (m : ℝ) ^ 2) := by
    have key : 1 + (m * N + u) ^ 2 + v ^ 2 ≤ L₂ * (1 + (m : ℝ) ^ 2) := by
      simp only [L₂]
      nlinarith [sq_nonneg ((m : ℝ) * N - u), sq_nonneg ((m : ℝ) * N), sq_nonneg (m * u),
        sq_nonneg (m * v), sq_nonneg ((m : ℝ) * N * m)]
    calc L * (1 + (m * N + u) ^ 2 + v ^ 2) / v ≤ L * (L₂ * (1 + (m : ℝ) ^ 2)) / v := by
          gcongr
      _ = _ := by ring
  have e3 : (1 : ℝ) ≤ (1 + (m : ℝ) ^ 2) ^ A := one_le_pow₀ (by nlinarith)
  have e4 : (L * (1 + (m * N + u) ^ 2 + v ^ 2) / v) ^ A ≤
      (L * L₂ / v) ^ A * (1 + (m : ℝ) ^ 2) ^ A := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 A
  have e5 : 0 ≤ (L * L₂ / v) ^ A := by positivity
  calc K * (1 + (L * (1 + (m * N + u) ^ 2 + v ^ 2) / v) ^ A) * (1 + v⁻¹ ^ k)
      ≤ K * ((1 + (L * L₂ / v) ^ A) * (1 + (m : ℝ) ^ 2) ^ A) * (1 + v⁻¹ ^ k) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hK)
          (by positivity)
    _ = _ := by ring

/-- If `rⁿ a ≤ K (1 + n²)^A` for all `n` and `a > 0`, then `r ≤ 1`. -/
lemma le_one_of_pow_mul_le {r a K : ℝ} {A : ℕ} (ha : 0 < a)
    (h : ∀ n : ℕ, r ^ n * a ≤ K * (1 + (n : ℝ) ^ 2) ^ A) : r ≤ 1 := by
  by_contra hr1
  push Not at hr1
  have hK : 0 < K := by have := h 0; simp at this; linarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * A) hr1
  set K' := K * 2 ^ A / a
  have hK' : 0 < K' := by positivity
  obtain ⟨n, hn, hn1⟩ := ((ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K' + 1) by
    positivity))).and (eventually_ge_atTop 1)).exists
  have hrn : 0 < r ^ n := by positivity
  have h1 := h n
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 : (1 + (n : ℝ) ^ 2) ^ A ≤ 2 ^ A * (n : ℝ) ^ (2 * A) := by
    rw [pow_mul, ← mul_pow]; gcongr; nlinarith
  have h3 : (n : ℝ) ^ (2 * A) * (K' + 1) < r ^ n := by
    rw [div_lt_div_iff₀ hrn (by positivity), one_mul] at hn; exact hn
  have h4 : r ^ n * a ≤ K' * a * (n : ℝ) ^ (2 * A) := by
    have : K' * a = K * 2 ^ A := by simp only [K']; field_simp
    rw [this]; nlinarith
  have h5 : 0 ≤ (n : ℝ) ^ (2 * A) := by positivity
  nlinarith [mul_pos ha hrn]

/-- A multiplier `C` with `φ(τ + N) = C φ(τ)`, for `φ ≢ 0` of polynomial growth along the
horizontal line through `τ₁`, has `‖C‖ = 1`. -/
lemma norm_eq_one_of_growth {φ : ℍ → ℂ} {C : ℂ} {N : ℕ}
    (hper : ∀ τ, φ ((N : ℝ) +ᵥ τ) = C * φ τ) {τ₁ : ℍ} (hτ₁ : φ τ₁ ≠ 0) {K : ℝ} {A : ℕ}
    (hb : ∀ m : ℤ, ‖φ (((m * N : ℤ) : ℝ) +ᵥ τ₁)‖ ≤ K * (1 + (m : ℝ) ^ 2) ^ A) : ‖C‖ = 1 := by
  have hpow : ∀ n : ℕ, ∀ τ, φ ((((n : ℤ) * N : ℤ) : ℝ) +ᵥ τ) = C ^ n * φ τ := by
    intro n
    induction n with
    | zero => intro τ; simp
    | succ n ih =>
      intro τ
      have : ((((n + 1 : ℕ) : ℤ) * N : ℤ) : ℝ) +ᵥ τ =
          (N : ℝ) +ᵥ ((((n : ℤ) * N : ℤ) : ℝ) +ᵥ τ) := by
        rw [vadd_vadd]; congr 1; push_cast; ring
      rw [this, hper, ih, pow_succ]; ring
  have ha : 0 < ‖φ τ₁‖ := norm_pos_iff.2 hτ₁
  have hfwd : ∀ n : ℕ, ‖C‖ ^ n * ‖φ τ₁‖ ≤ K * (1 + (n : ℝ) ^ 2) ^ A := by
    intro n
    have := hb n
    rwa [hpow, norm_mul, norm_pow] at this
  have hbwd : ∀ n : ℕ, ‖φ τ₁‖ ≤ ‖C‖ ^ n * (K * (1 + (n : ℝ) ^ 2) ^ A) := by
    intro n
    have e : τ₁ = ((((n : ℤ) * N : ℤ) : ℝ) +ᵥ (((((-n : ℤ)) * N : ℤ) : ℝ) +ᵥ τ₁)) := by
      rw [vadd_vadd]; ext; simp
    have := hb (-n)
    rw [e, hpow, norm_mul, norm_pow]
    push_cast at this ⊢
    simp only [neg_sq] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h1 : ‖C‖ ≤ 1 := le_one_of_pow_mul_le ha hfwd
  have hC0 : C ≠ 0 := by
    rintro rfl
    have := hbwd 1
    exact hτ₁ (by simpa using this)
  have hCpos : 0 < ‖C‖ := norm_pos_iff.2 hC0
  have h2 : ‖C‖⁻¹ ≤ 1 := by
    refine le_one_of_pow_mul_le (K := K) (A := A) ha fun n ↦ ?_
    have := hbwd n
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact this
  have := (inv_le_one₀ hCpos).1 h2
  linarith


/-- `f` is invariant under `Γ(N)` up to constants. -/
def ProjInv (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Gamma N, ∃ C : ℂ, f ∣[k] γ = C • f

/-- Translates of projectively invariant functions are projectively invariant (`Γ(N)` is
normal). -/
lemma ProjInv.slash {N : ℕ} {k : ℤ} {f : ℍ → ℂ} (hf : ProjInv N k f) (g : SL(2, ℤ)) :
    ProjInv N k (f ∣[k] g) := by
  intro γ hγ
  obtain ⟨C, hC⟩ := hf (g * γ * g⁻¹) ((Gamma_normal N).conj_mem _ hγ g)
  refine ⟨C, ?_⟩
  rw [← SlashAction.slash_mul, show g * γ = (g * γ * g⁻¹) * g by group, SlashAction.slash_mul, hC,
    SL_smul_slash]

/-- The elementary form of projective invariance gives `ProjInv`. -/
lemma projInv_of {N k : ℕ} {f : ℍ → ℂ}
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ) : ProjInv N k f := by
  intro γ hγ
  obtain ⟨C, hC⟩ := hinv γ hγ
  refine ⟨C, funext fun τ ↦ ?_⟩
  have hd : denom γ τ = (γ 1 0 : ℂ) * τ + γ 1 1 := by simp [denom]
  have hne : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := hd ▸ denom_ne_zero _ _
  rw [SL_slash_apply, hC, hd, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_natCast]
  field_simp

/-- `T^N ∈ Γ(N)`. -/
lemma T_pow_mem_Gamma (N : ℕ) : ModularGroup.T ^ (N : ℤ) ∈ Gamma N := by
  rw [Gamma_mem, ModularGroup.coe_T_zpow]; simp

/-- `(φ ∣[k] Tⁿ)(τ) = φ(τ + n)`. -/
lemma slash_T_pow_apply (φ : ℍ → ℂ) (k : ℤ) (n : ℤ) (τ : ℍ) :
    (φ ∣[k] (ModularGroup.T ^ n)) τ = φ ((n : ℝ) +ᵥ τ) := by
  rw [SL_slash_apply, modular_T_zpow_smul]
  have hd : ∀ g : SL(2, ℤ), denom g τ = (g 1 0 : ℂ) * τ + g 1 1 := fun g ↦ by simp [denom]
  rw [hd, ModularGroup.coe_T_zpow]
  simp

/-- A projectively invariant function satisfies `φ(τ + N) = C φ(τ)`. -/
lemma ProjInv.periodic {N : ℕ} {k : ℤ} {φ : ℍ → ℂ} (hφ : ProjInv N k φ) :
    ∃ C : ℂ, ∀ τ : ℍ, φ ((N : ℝ) +ᵥ τ) = C * φ τ := by
  obtain ⟨C, hC⟩ := hφ _ (T_pow_mem_Gamma N)
  refine ⟨C, fun τ ↦ ?_⟩
  have := congrFun hC τ
  rwa [slash_T_pow_apply, Int.cast_natCast] at this

section product

variable {N : ℕ} [Fintype (SL(2, ℤ) ⧸ Gamma N)]

/-- The product of the translates `f ∣[k] g` over representatives of `Γ(N) \ SL(2, ℤ)`. -/
def projNorm (N : ℕ) [Fintype (SL(2, ℤ) ⧸ Gamma N)] (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∏ q : SL(2, ℤ) ⧸ Gamma N, f ∣[k] q.out

/-- `projNorm` transforms under `SL(2, ℤ)` with constant multipliers. -/
lemma projNorm_slash {k : ℤ} {f : ℍ → ℂ} (hf : ProjInv N k f) (h : SL(2, ℤ)) :
    ∃ c : ℂ, projNorm N k f ∣[k * Fintype.card (SL(2, ℤ) ⧸ Gamma N)] h =
      c • projNorm N k f := by
  have := Gamma_normal N
  have key : ∀ q : SL(2, ℤ) ⧸ Gamma N, ∃ C : ℂ,
      f ∣[k] (q.out * h) = C • f ∣[k] (q * (h : SL(2, ℤ) ⧸ Gamma N)).out := by
    intro q
    set b := (q * (h : SL(2, ℤ) ⧸ Gamma N)).out
    have hb : (q.out * h)⁻¹ * b ∈ Gamma N := by
      refine QuotientGroup.eq.1 ?_
      simp only [b, QuotientGroup.out_eq', QuotientGroup.mk_mul]
    obtain ⟨C, hC⟩ := (hf.slash b) _ (inv_mem hb)
    refine ⟨C, ?_⟩
    rw [show q.out * h = b * ((q.out * h)⁻¹ * b)⁻¹ by group, SlashAction.slash_mul, hC]
  choose C hC using key
  refine ⟨∏ q, C q, ?_⟩
  rw [projNorm, SL_slash, ← Finset.card_univ, ModularForm.prod_slash]
  have hdet : |((h : GL (Fin 2) ℝ).det : ℝ)| = 1 := by simp
  rw [hdet, one_zpow, one_smul]
  have e : ∀ q : SL(2, ℤ) ⧸ Gamma N,
      (f ∣[k] q.out) ∣[k] (h : GL (Fin 2) ℝ) = f ∣[k] (q.out * h) := by
    intro q; rw [← SL_slash, SlashAction.slash_mul]
  simp only [e, hC]
  ext τ
  simp only [Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv (Equiv.mulRight (h : SL(2, ℤ) ⧸ Gamma N)) _ _ (fun q ↦ rfl)

/-- `projNorm f ≠ 0` for holomorphic `f ≠ 0`. -/
lemma projNorm_ne_zero {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) (hf0 : f ≠ 0) :
    projNorm N k f ≠ 0 := by
  intro h0
  obtain ⟨q, -, hq⟩ := (UpperHalfPlane.prod_eq_zero_iff (f := fun q : SL(2, ℤ) ⧸ Gamma N ↦
    f ∣[k] q.out) (s := Finset.univ) (fun q _ ↦ hf.slash k _)).1 h0
  apply hf0
  have := congrArg (· ∣[k] q.out⁻¹) hq
  simpa [← SlashAction.slash_mul] using this

end product

/-- `S⁴ = 1`. -/
lemma S_pow_four : ModularGroup.S ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, sq, ModularGroup.S_mul_S_eq]; simp

/-- `S² = (ST)³` (both are `-1`). -/
lemma S_sq_eq : ModularGroup.S ^ 2 = (ModularGroup.S * ModularGroup.T) ^ 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- If `F ≢ 0` transforms under `SL(2, ℤ)` with constant multipliers, then `F¹²` is invariant. -/
lemma pow_twelve_slash {F : ℍ → ℂ} {w : ℤ} (hF : F ≠ 0)
    (h : ∀ g : SL(2, ℤ), ∃ c : ℂ, F ∣[w] g = c • F) (g : SL(2, ℤ)) :
    (F ^ 12) ∣[12 * w] g = F ^ 12 := by
  choose c hc using h
  obtain ⟨τ, hτ⟩ := Function.ne_iff.1 hF
  have hmul : ∀ a b, c (a * b) = c a * c b := by
    intro a b
    have h1 := hc (a * b)
    rw [SlashAction.slash_mul, hc a, SL_smul_slash, hc b, smul_smul] at h1
    have := congrFun h1 τ
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hτ this).symm
  have h1 : c 1 = 1 := by
    have := congrFun (hc 1) τ
    rw [SlashAction.slash_one] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_right₀ hτ).1 this.symm
  let ψ : SL(2, ℤ) →* ℂ :=
    { toFun := fun g ↦ c g ^ 12
      map_one' := by simp [h1]
      map_mul' := fun a b ↦ by simp [hmul, mul_pow] }
  let χ : SL(2, ℤ) →* ℂ := { toFun := c, map_one' := h1, map_mul' := hmul }
  have hS4 : c ModularGroup.S ^ 4 = 1 := by
    rw [show c ModularGroup.S ^ 4 = χ (ModularGroup.S ^ 4) from (map_pow χ _ _).symm, S_pow_four,
      map_one]
  have hST : c ModularGroup.S ^ 2 = (c ModularGroup.S * c ModularGroup.T) ^ 3 := by
    have := congrArg χ S_sq_eq
    simpa [map_pow, map_mul, χ] using this
  have hS12 : c ModularGroup.S ^ 12 = 1 := by
    rw [show 12 = 4 * 3 from rfl, pow_mul, hS4, one_pow]
  have hT12 : c ModularGroup.T ^ 12 = 1 := by
    have e1 : c ModularGroup.S * c ModularGroup.T ^ 3 = 1 := by
      have : c ModularGroup.S ^ 4 = c ModularGroup.S ^ 4 * (c ModularGroup.S * c ModularGroup.T ^ 3)
        := by linear_combination (c ModularGroup.S ^ 2) * hST
      rw [hS4] at this; linear_combination -this
    have := congrArg (· ^ 4) e1
    simp only [mul_pow, one_pow, hS4, one_mul, ← pow_mul] at this
    exact this
  have hψ : ψ = 1 := by
    refine MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators ?_
    rintro x (rfl | rfl)
    · simp [ψ, hS12]
    · simp [ψ, hT12]
  have hg : c g ^ 12 = 1 := by simpa [ψ] using congrArg (· g) hψ
  have := pow_slash_SL2 12 w g F
  push_cast at this
  rw [this, hc g, smul_pow, hg, one_smul]

/-- A holomorphic `SL(2, ℤ)`-invariant function, bounded at `i∞`, as a level-one modular form. -/
def levelOneOf (G : ℍ → ℂ) (w : ℤ) (hinv : ∀ g : SL(2, ℤ), G ∣[w] g = G) (hhol : MDiff G)
    (hbdd : IsBoundedAtImInfty G) : ModularForm 𝒮ℒ w where
  toFun := G
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
  holo' := hhol
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
    (hinv γ).symm ▸ hbdd



/-- The translates of `f` by `±Tʲ` decay like `f`. -/
lemma slash_pmT_isBigO {N k : ℕ} {f : ℍ → ℂ} (hP : ProjInv N k f) {B K Y : ℝ}
    (hdec : ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (b : Bool) (j : ℤ) (g : SL(2, ℤ))
    (hg : ((if b then 1 else -1) * ModularGroup.T ^ j)⁻¹ * g ∈ Gamma N) :
    (f ∣[(k : ℤ)] g) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * B * τ.im)) := by
  set p : SL(2, ℤ) := (if b then 1 else -1) * ModularGroup.T ^ j
  obtain ⟨C, hC⟩ := (hP.slash p) _ hg
  rw [show g = p * (p⁻¹ * g) by group, SlashAction.slash_mul, hC]
  have hp : ∀ τ : ℍ, ‖(f ∣[(k : ℤ)] p) τ‖ = ‖f ((j : ℝ) +ᵥ τ)‖ := by
    intro τ
    rw [SL_slash_apply, norm_mul, norm_zpow]
    have hs : p • τ = (j : ℝ) +ᵥ τ := by
      cases b
      · simp only [p, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, ModularGroup.SL_neg_smul,
          modular_T_zpow_smul]
      · simp only [p, ↓reduceIte, one_mul, modular_T_zpow_smul]
    have hn : ‖denom p τ‖ = 1 := by
      have hd' : denom p τ = (p 1 0 : ℂ) * τ + p 1 1 := by simp [denom]
      rw [hd']
      cases b <;> simp [p, ModularGroup.coe_T_zpow]
    rw [hs, hn, one_zpow, mul_one]
  refine IsBigO.of_bound (‖C‖ * K) ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop Y)] with τ hτ
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, hp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := hdec ((j : ℝ) +ᵥ τ) (by simpa using hτ)
  simpa using this

/-- **Valence bound for projectively invariant functions on `Γ(N)`**: let `N ≥ 3` and
`f : ℍ → ℂ` holomorphic with `f(γτ) = C_γ (cτ + d)^k f(τ)` for all `γ ∈ Γ(N)` (constants `C_γ`),
`‖f(τ)‖ ≤ K (1 + (Im τ)^{-A})` on `ℍ`, and `‖f(τ)‖ ≤ K' e^{-2πB Im τ}` for `Im τ ≥ Y`. If
`k [SL(2, ℤ) : Γ(N)] < 24NB`, then `f = 0`. No boundedness at the cusps is assumed. -/
theorem eq_zero_of_projInvariant_index {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ} (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (hB : (k : ℝ) * (Gamma N).index < 24 * N * B) :
    ∀ τ, f τ = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨τ₀, hτ₀⟩ := hne
  have hf0 : f ≠ 0 := fun h ↦ hτ₀ (by simp [h])
  obtain ⟨K, A, hK⟩ := hgrowth
  have hK0 : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (hK τ₀)
    have h2 : 0 < 1 + τ₀.im⁻¹ ^ A := by have := τ₀.im_pos; positivity
    exact nonneg_of_mul_nonneg_left h1 h2
  have hP : ProjInv N k f := projInv_of hinv
  -- step 1: every translate is bounded at `i∞`
  have hbdd : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[(k : ℤ)] g) := by
    intro g
    obtain ⟨C, hC⟩ := (hP.slash g).periodic
    have hφ0 : (f ∣[(k : ℤ)] g) (g⁻¹ • τ₀) ≠ 0 := by
      rw [SL_slash_apply, smul_inv_smul]
      exact mul_ne_zero hτ₀ (zpow_ne_zero _ (denom_ne_zero _ _))
    obtain ⟨K₂, hK₂⟩ := norm_slash_le_translate hK0 hK k N g (g⁻¹ • τ₀)
    have hC1 := norm_eq_one_of_growth hC hφ0 hK₂
    obtain ⟨K₁, hK₁⟩ := norm_slash_le_strip hK0 hK k N g
    exact isBoundedAtImInfty_of_periodic (hf.slash _ _) hC1 hC hK₁
  -- step 2: the product over the cosets, and its twelfth power
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma N)
  set m := Fintype.card (SL(2, ℤ) ⧸ Gamma N)
  set F := projNorm N k f
  have hF0 : F ≠ 0 := projNorm_ne_zero hf hf0
  have hG := pow_twelve_slash hF0 (projNorm_slash hP)
  have hFhol : MDiff F := MDifferentiable.prod fun q _ ↦ hf.slash _ _
  have hFbdd : IsBoundedAtImInfty F := by
    have := IsBigO.finsetProd (s := Finset.univ) (g := fun _ ↦ (1 : ℍ → ℝ))
      (f := fun q : SL(2, ℤ) ⧸ Gamma N ↦ f ∣[(k : ℤ)] q.out) (l := atImInfty)
      (fun q _ ↦ hbdd q.out)
    refine this.congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · simp [F, projNorm, Finset.prod_apply]
    · simp
  let M := levelOneOf (F ^ 12) _ hG (hFhol.pow 12) (by
    refine (hFbdd.pow 12).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · simp
    · simp)
  -- step 3: the `2N` cosets of `±Tʲ` give the decay of `F¹²`
  obtain ⟨Kd, Y, hdec⟩ := hdecay
  have := Gamma_normal N
  let e : Fin N × Bool → SL(2, ℤ) ⧸ Gamma N := fun x ↦
    ((if x.2 then 1 else -1) * ModularGroup.T ^ (x.1 : ℤ) : SL(2, ℤ))
  have he : Function.Injective e := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have h' := QuotientGroup.eq.1 h
    obtain ⟨h1, h2⟩ := pmT_mem_Gamma hN j.2 j'.2 h'
    subst h1; simp [Fin.ext h2]
  set S := Finset.univ.image e
  have hS : S.card = 2 * N := by
    rw [Finset.card_image_of_injective _ he]; simp [mul_comm]
  set w : SL(2, ℤ) ⧸ Gamma N → ℍ → ℝ := fun q τ ↦
    if q ∈ S then Real.exp (-(2 * π * B * τ.im)) else 1
  have hw : ∀ q ∈ Finset.univ, (f ∣[(k : ℤ)] q.out) =O[atImInfty] w q := by
    intro q _
    by_cases hq : q ∈ S
    · simp only [w, hq, ↓reduceIte]
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
      refine slash_pmT_isBigO hP hdec x.2 x.1 _ ?_
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    · simp only [w, hq, ↓reduceIte]
      exact hbdd q.out
  have hprod := IsBigO.finsetProd hw
  have hdecG : (⇑M) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * (24 * N * B))) := by
    refine (hprod.pow 12).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · change _ = (F ^ 12) τ
      simp [F, projNorm, Finset.prod_apply]
    · simp only [w]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS, ← pow_mul,
        ← Real.exp_nat_mul]
      congr 1; push_cast; ring
  have hord := le_orderAtInfty_of_isBigO hdecG
  have hO := orderAtInfty_eq_qExpansion_order one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex M one_mem_strictPeriods_SL)
    (ModularFormClass.holo M) (ModularFormClass.bdd_at_infty M)
  rw [hO, EReal.coe_one, div_one] at hord
  have hm : (m : ℝ) = (Gamma N).index := by
    simp [m, Subgroup.index, Nat.card_eq_fintype_card]
  have hSt : (((12 * ((k : ℤ) * m)).toNat / 12 : ℕ) : ℕ∞) < (qExpansion 1 M).order := by
    have e1 : (12 * ((k : ℤ) * m)).toNat / 12 = k * m := by
      rw [show (12 * ((k : ℤ) * m)) = ((12 * (k * m) : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]; omega
    rw [e1]
    generalize (qExpansion 1 M).order = o at hord
    induction o using ENat.recTopCoe with
    | top => exact ENat.natCast_lt_top _
    | coe n =>
      have h1 : ((24 * N * B : ℝ)) ≤ n := by
        have hc : ((n : ℕ∞) : EReal) = ((n : ℝ) : EReal) := by simp
        rw [hc] at hord; exact_mod_cast hord
      have h2 : ((k * m : ℕ) : ℝ) < n := by push_cast; rw [hm]; linarith
      exact_mod_cast h2
  have hM0 := sturm_bound_levelOne hSt
  apply hF0
  funext τ
  have h12 := congrArg (fun G : ModularForm 𝒮ℒ _ ↦ (G : ℍ → ℂ) τ) hM0
  change (F ^ 12) τ = 0 at h12
  simpa using h12


/-- **Valence bound for projectively invariant functions, with the rows bound**: as
`eq_zero_of_projInvariant_index`, with `k · #unimodRows N < 24B` in place of
`k [SL(2, ℤ) : Γ(N)] < 24NB` (`[SL(2, ℤ) : Γ(N)] ≤ N · #unimodRows N`, `card_quot_Gamma_le_rows`;
`#unimodRows 80 = 4608`). -/
theorem eq_zero_of_projInvariant {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ} (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (hB : (k : ℝ) * (unimodRows N).card < 24 * B) :
    ∀ τ, f τ = 0 := by
  refine eq_zero_of_projInvariant_index hN f hf hinv hgrowth B hdecay ?_
  have h1 := card_quot_Gamma_le_rows N
  rw [card_quot_Gamma_eq_index] at h1
  have h2 : ((Gamma N).index : ℝ) ≤ (unimodRows N).card * N := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by have := NeZero.ne N; positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

end QSeries.Modular
