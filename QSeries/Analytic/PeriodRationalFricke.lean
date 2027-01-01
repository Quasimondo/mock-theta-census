module

public import QSeries.Analytic.PeriodRationalLimits
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Non-tangential limits at the rationals for the Fricke group of level 2

Variant of `PeriodRationalLimits` for vectors `G` with the period relation
`G(w) = Ψ(w) + w⁻¹NG(−1/w)` (`N² = 1`) and the period `√2`, `G(w + √2) = DG(w)`. In the variable
`z = w/√2` the generators are `z ↦ z + 1` and the Fricke involution `z ↦ −1/(2z)`, and every
rational point is reached from `0` (induction on the denominator: `r/q ↦ −q/(2r)` if `2r < q`,
`r/q − 1 ↦ q/(2(q − r))` if `2r > q`, `1/2 ↦ −1`).

* `tendsto_mul_ntCone`, `HasNTLimit.comp_mul`, `NTP.comp_mul`: scaling by `c > 0`;
* `abs_arg_le_of_mem_ntCone`, `hasNTLimit_zero_of_sector`: a function with
  `Ψ(z) = L + O(|z|)` on the sectors `|arg z| ≤ π − δ` has the limit `L` in every cone at `0`;
* `ntlim_rational_fricke`: the limits inside every double cone at every point `√2·x`, `x ∈ ℚ`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology
open scoped Real

/-! ### Scaling -/

lemma tendsto_mul_ntCone {c : ℝ} (hc : 0 < c) (K x : ℝ) :
    Tendsto (fun z : ℂ ↦ (c : ℂ) * z) (𝓝[ntCone K x] (x : ℂ))
      (𝓝[ntCone K (c * x)] ((c * x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_of_map (by fun_prop) (by push_cast; ring) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have e1 : ((c : ℂ) * z).re - c * x = c * (z.re - x) := by simp; ring
  have e2 : ((c : ℂ) * z).im = c * z.im := by simp
  refine ⟨by rw [e2]; exact mul_ne_zero hc.ne' hz.1, ?_⟩
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos hc]
  calc c * |z.re - x| ≤ c * (K * |z.im|) := by gcongr; exact hz.2
    _ = K * (c * |z.im|) := by ring

lemma HasNTLimit.comp_mul {f : ℂ → ℂ} {c x : ℝ} {ℓ : ℂ} (hc : 0 < c)
    (h : HasNTLimit f (c * x) ℓ) : HasNTLimit (fun z ↦ f (c * z)) x ℓ :=
  fun K ↦ (h K).comp (tendsto_mul_ntCone hc K x)

lemma NTP.comp_mul {ι : Type*} {F : ι → ℂ → ℂ} {c x : ℝ} (hc : 0 < c) (h : NTP F (c * x)) :
    NTP (fun k z ↦ F k (c * z)) x := by
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨ℓ, fun k ↦ (hℓ k).comp_mul hc⟩

/-! ### Limits at `0` from expansions on sectors -/

/-- The cone `|Re z| ≤ K|Im z|` lies in the sector `|arg z| ≤ arccos(−K/√(1 + K²)) < π`. -/
lemma abs_arg_le_of_mem_ntCone {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : z ∈ ntCone K 0) :
    |arg z| ≤ Real.arccos (-(K / √(1 + K ^ 2))) := by
  have hz0 := ne_zero_of_mem_ntCone hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have habs : |arg z| = Real.arccos (z.re / ‖z‖) := by
    rcases hz.1.lt_or_gt with h | h
    · rw [arg_of_im_neg h, abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]
    · rw [arg_of_im_pos h, abs_of_nonneg (Real.arccos_nonneg _)]
  rw [habs]
  refine Real.arccos_le_arccos ?_
  have hre : |z.re| ≤ K * |z.im| := by simpa using hz.2
  have hs : 0 < √(1 + K ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre2 : z.re ^ 2 ≤ K ^ 2 * z.im ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hre
    rw [abs_mul_abs_self] at this
    nlinarith [abs_mul_abs_self z.im]
  have key : |z.re| * √(1 + K ^ 2) ≤ K * ‖z‖ := by
    have h1 : (|z.re| * √(1 + K ^ 2)) ^ 2 ≤ (K * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsq, sq_abs]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  rw [neg_le, ← neg_div, div_le_div_iff₀ hn hs]
  nlinarith [neg_le_abs z.re]

lemma arccos_cone_lt_pi {K : ℝ} (hK : 0 ≤ K) : Real.arccos (-(K / √(1 + K ^ 2))) < π := by
  rw [Real.arccos_lt_pi, neg_lt_neg_iff, div_lt_one (Real.sqrt_pos.2 (by positivity))]
  exact (Real.lt_sqrt hK).2 (by linarith)

/-- **Limits at `0` from sector bounds**: if for every `δ > 0`, `‖Ψ(z) − L‖ ≤ M‖z‖` for
`0 < ‖z‖ ≤ 1`, `|arg z| ≤ π − δ`, then `Ψ → L` inside every double cone at `0`. -/
theorem hasNTLimit_zero_of_sector {Ψ : ℂ → ℂ} {L : ℂ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Ψ z - L‖ ≤ M * ‖z‖) : HasNTLimit Ψ 0 L := by
  rw [hasNTLimit_iff_nonneg]
  intro K hK
  have hθ := arccos_cone_lt_pi hK
  obtain ⟨M, hM⟩ := h (π - Real.arccos (-(K / √(1 + K ^ 2)))) (by linarith)
  rw [ofReal_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun z : ℂ ↦ M * ‖z‖) (𝓝[ntCone K 0] (0 : ℂ)) (𝓝 0) := by
    have : Tendsto (fun z : ℂ ↦ M * ‖z‖) (𝓝 0) (𝓝 (M * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hball : ∀ᶠ z in 𝓝[ntCone K 0] (0 : ℂ), ‖z‖ ≤ 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)
        fun z hz ↦ by simpa using hz)
  have hcone : ntCone K ((0 : ℝ)) = ntCone K 0 := rfl
  filter_upwards [hball, self_mem_nhdsWithin] with z hz1 hz
  rw [norm_norm]
  exact hM z (ne_zero_of_mem_ntCone hz)
    (by have := abs_arg_le_of_mem_ntCone hK hz; linarith) hz1

/-! ### The Fricke group of level 2 -/

section Fricke

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G Ψ : ι → ℂ → ℂ} {N : Matrix ι ι ℂ}

/-- **Limits at the rationals, level 2.** Under `G(w) = Ψ(w) + w⁻¹NG(−1/w)` (`N² = 1`, `Ψ`
continuous on the positive reals with a limit at `0` inside the cones), `G(w + √2) = DG(w)`
(`D` diagonal, invertible) and `G = O(e^{−c|Im w|})` for `|Im w| ≥ 1`, at every point `√2·x`,
`x ∈ ℚ`, all components of `G` have limits inside every double cone. -/
theorem ntlim_rational_fricke {d : ι → ℂ} (hd : ∀ k, d k ≠ 0)
    (hper : ∀ k w, w.im ≠ 0 → G k (w + √2) = d k * G k w) (hN : N * N = 1)
    (hrel : ∀ k w, w.im ≠ 0 → G k w = Ψ k w + w⁻¹ * ∑ j, N k j * G j (-1 / w))
    (hΨc : ∀ k (x : ℝ), 0 < x → ContinuousAt (Ψ k) x) {L : ι → ℂ}
    (hΨ0 : ∀ k, HasNTLimit (Ψ k) 0 (L k))
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k w, 1 ≤ |w.im| → ‖G k w‖ ≤ C * Real.exp (-(c * |w.im|)))
    (x : ℚ) : NTP G (√2 * x) := by
  set F : ι → ℂ → ℂ := fun k z ↦ G k ((√2 : ℝ) * z) with hF
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have toF : ∀ y : ℝ, NTP G (√2 * y) → NTP F y := fun y h ↦ h.comp_mul hs
  have toG : ∀ y : ℝ, NTP F y → NTP G (√2 * y) := fun y h ↦ by
    have e : 1 / √2 * (√2 * y) = y := by field_simp
    have h' : NTP F (1 / √2 * (√2 * y)) := by rwa [e]
    have h1 := h'.comp_mul (c := 1 / √2) (x := √2 * y) (by positivity)
    convert h1 using 1
    funext k z
    simp only [F]
    congr 1
    push_cast
    field_simp
  have hperF : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z := by
    intro k z hz
    simp only [F]
    rw [mul_add, mul_one]
    exact hper k _ (by simp [hs.ne', hz])
  have h0 : NTP G 0 := ⟨L, ntlim_zero hrel hΨ0 hdec⟩
  have h0F : NTP F 0 := toF 0 (by simpa using h0)
  have hint : ∀ a : ℤ, NTP F a := fun a ↦ by
    have := (ntP_add_int hd hperF (x := 0) a).1 h0F; simpa using this
  have hinv : ∀ y : ℝ, y ≠ 0 → NTP F (-1 / (2 * y)) → NTP F y := by
    intro y hy h
    apply toF
    refine ntP_inv hN hrel hΨc (mul_ne_zero hs.ne' hy) ?_
    have := toG _ h
    rwa [show √2 * (-1 / (2 * y)) = -1 / (√2 * y) by field_simp; linarith] at this
  suffices H : ∀ q : ℕ, ∀ p : ℤ, 0 < q → NTP F ((p : ℝ) / q) by
    apply toG
    have := H x.den x.num x.pos
    rwa [show ((x.num : ℝ) / x.den) = ((x : ℚ) : ℝ) by rw [Rat.cast_def]] at this
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hdec' : p % q + q * (p / q) = p := by
      have := Int.mul_ediv_add_emod p q; linarith
    set r := p % q
    set a := p / q
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hrq : r < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    have hx : (p : ℝ) / q = (r : ℝ) / q + a := by
      rw [← hdec']; push_cast; field_simp
    rw [hx, ← ntP_add_int hd hperF a]
    rcases hr0.lt_or_eq with hr | hr
    · have hrR : (0 : ℝ) < r := by exact_mod_cast hr
      have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      rcases lt_trichotomy (2 * r) q with h2 | h2 | h2
      · -- `2r < q`: invert to `−q/(2r)`
        refine hinv _ (by positivity) ?_
        have := ih (2 * r.toNat) (by omega) (-(q : ℤ)) (by omega)
        rwa [show ((-(q : ℤ) : ℤ) : ℝ) / ((2 * r.toNat : ℕ) : ℝ) = -1 / (2 * ((r : ℝ) / q)) by
          rw [show ((2 * r.toNat : ℕ) : ℝ) = 2 * (r : ℝ) by
            push_cast; exact_mod_cast congrArg (fun t : ℤ ↦ 2 * t) hrn]
          push_cast; field_simp] at this
      · -- `2r = q`: `r/q = 1/2`, inverted to `−1`
        refine hinv _ (by positivity) ?_
        have e : -1 / (2 * ((r : ℝ) / q)) = ((-1 : ℤ) : ℝ) := by
          have : (q : ℝ) = 2 * r := by exact_mod_cast h2.symm
          rw [this]; field_simp; push_cast; ring
        rw [e]; exact hint _
      · -- `2r > q`: `r/q = (r − q)/q + 1`, inverted to `q/(2(q − r))`
        have e1 : (r : ℝ) / q = ((r - q : ℤ) : ℝ) / q + ((1 : ℤ) : ℝ) := by
          push_cast; field_simp; ring
        rw [e1, ← ntP_add_int hd hperF 1]
        have hqr : ((r - q : ℤ) : ℝ) ≠ 0 := by
          have : (r : ℝ) < q := by exact_mod_cast hrq
          push_cast; linarith
        refine hinv _ (div_ne_zero hqr hq'.ne') ?_
        have hm : ((q : ℤ) - r).toNat = (q : ℤ) - r := Int.toNat_of_nonneg (by omega)
        have := ih (2 * ((q : ℤ) - r).toNat) (by omega) (q : ℤ) (by omega)
        rwa [show ((q : ℤ) : ℝ) / ((2 * ((q : ℤ) - r).toNat : ℕ) : ℝ) =
            -1 / (2 * (((r - q : ℤ) : ℝ) / q)) by
          rw [show ((2 * ((q : ℤ) - r).toNat : ℕ) : ℝ) = 2 * ((q : ℝ) - r) by
            push_cast; exact_mod_cast congrArg (fun t : ℤ ↦ 2 * t) hm]
          have : (r : ℝ) < q := by exact_mod_cast hrq
          have h3 : (q : ℝ) - r ≠ 0 := by linarith
          have h4 : (r : ℝ) - q ≠ 0 := by linarith
          push_cast; field_simp; ring] at this
    · rw [← hr]; simpa using h0F

end Fricke

end QSeries.Analytic
