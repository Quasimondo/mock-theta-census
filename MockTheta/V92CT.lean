module

public import MockTheta.V92CG
import Mathlib.Tactic

/-!
# v92 Theorems 95 (v) and 96 (c), (d) over `ℂ`

`F̃ = G` on the annulus `|q| < |x| < |q|⁻¹`: `D = F̃ − G` satisfies `D(xq) = −x·D(x)`, and with
`P(x) = (1/x;q)∞(xq;q)∞`, `P(xq) = −P(x)/(xq)`, the function `x·D(x)·P(x)` is invariant under
`x ↦ xq`, hence constant (`QSeries.Analytic.eqOn_const_of_mul_periodic_annulus`), hence `0`
(its value at `1`, where `P(1) = 0`). As `P(−1) ≠ 0`, `D = 0` near `−1`, and `D = 0` on the
annulus by the identity theorem. Then `F̃′(1) = (q)∞²·F(1) = (q)∞²·𝔐` and `G′(1) = Σ(2k+1)f_k`
give Theorem 96 (d) and Theorem 95 (v).
-/

@[expose] public section

namespace MockTheta.V92C

open QSeries.Analytic Finset Filter Topology Set

variable {q : ℂ}

/-- `P(x) = (1/x;q)∞(xq;q)∞`. -/
noncomputable def cP (q x : ℂ) : ℂ := qPochhammerInf x⁻¹ q * qPochhammerInf (x * q) q

lemma cP_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    x * q * cP q (x * q) = -cP q x := by
  rw [cP, cP, inf_succ hq (x * q)⁻¹, show (x * q)⁻¹ * q = x⁻¹ by field_simp,
    inf_succ hq (x * q)]
  field_simp
  ring

lemma differentiableOn_cP (hq : ‖q‖ < 1) : DifferentiableOn ℂ (cP q) {x | x ≠ 0} :=
  (differentiable_qinf_comp hq (differentiableOn_inv)).mul
    (differentiable_qinf_comp hq (differentiableOn_id.mul_const q))

lemma annulus_sub : annulusQ q ⊆ {x | x ≠ 0} := fun _ hx ↦ mem_annulus_ne hx

lemma mem_annulus_mul {x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx1 : 1 < ‖x‖)
    (hx2 : ‖x‖ < ‖q‖⁻¹) : x * q ∈ annulusQ q := by
  have hr := norm_pos_iff.mpr hq0
  refine ⟨?_, ?_⟩ <;> rw [norm_mul]
  · nlinarith
  · calc ‖x‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hr.ne'
      _ < ‖q‖⁻¹ := one_lt_inv₀ hr |>.mpr hq

/-- **`F̃ = G` on the annulus.** -/
theorem cFtl_eq_cG (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : EqOn (cFtl q) (cG q) (annulusQ q) := by
  set D : ℂ → ℂ := fun x ↦ cFtl q x - cG q x with hD
  have hDd : DifferentiableOn ℂ D (annulusQ q) :=
    (differentiableOn_cFtl hq0 hq).sub (differentiableOn_cG hq0 hq)
  have hDfe : ∀ x : ℂ, 1 < ‖x‖ → ‖x‖ < ‖q‖⁻¹ → D (x * q) = -x * D x := fun x hx1 hx2 ↦ by
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx1; linarith
    have h1 := cFtl_fe hq0 hq hx1 hx2
    have h2 := cG_fe hq0 hq hx0
    simp only [hD]
    linear_combination h1 - h2
  set Φ : ℂ → ℂ := fun x ↦ x * D x * cP q x with hΦ
  have hΦd : DifferentiableOn ℂ Φ (annulusQ q) :=
    (differentiableOn_id.mul hDd).mul ((differentiableOn_cP hq).mono annulus_sub)
  have hper : ∀ x : ℂ, 1 < ‖x‖ → ‖x‖ < ‖q‖⁻¹ → Φ (x * q) = Φ x := fun x hx1 hx2 ↦ by
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx1; linarith
    have hP := cP_mul hq0 hq hx0
    simp only [hΦ]
    rw [hDfe x hx1 hx2]
    linear_combination (-x * D x) * hP
  obtain ⟨c, hc⟩ := eqOn_const_of_mul_periodic_annulus hq0 hq hΦd hper
  have h1 := one_mem_annulus hq0 hq
  have hc0 : c = 0 := by
    have := hc h1
    simp only [hΦ, cP, inv_one, one_mul, qPochhammerInf_one hq, zero_mul, mul_zero,
      Function.const_apply] at this
    exact this.symm
  -- `P(−1) ≠ 0`
  have hm1 : (-1 : ℂ) ∈ annulusQ q := ⟨by simpa using hq, by
    rw [norm_neg, norm_one]; exact one_lt_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq⟩
  have hP1 : cP q (-1) ≠ 0 := by
    rw [cP]
    refine mul_ne_zero (qPochhammerInf_ne_zero _ hq fun i h ↦ ?_) (qinf_ne hq ?_)
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · norm_num at h
      · have := congrArg norm h
        rw [norm_mul, norm_pow, norm_inv, norm_neg, norm_one, inv_one, one_mul] at this
        exact absurd this (pow_lt_one₀ (norm_nonneg q) hq hi.ne').ne
    · rw [norm_mul, norm_neg, norm_one, one_mul]; exact hq
  have hPc : ContinuousAt (cP q) (-1) :=
    ((differentiableOn_cP hq).differentiableAt
      (isOpen_ne.mem_nhds (by norm_num))).continuousAt
  have hev : D =ᶠ[𝓝 (-1)] 0 := by
    filter_upwards [hPc.eventually_ne hP1, (isOpen_annulusQ q).mem_nhds hm1] with y hy hyA
    have := hc hyA
    rw [hc0] at this
    simp only [hΦ, Function.const_apply] at this
    have hy0 := mem_annulus_ne hyA
    simpa [hy0, hy] using this
  have hz := (hDd.analyticOnNhd (isOpen_annulusQ q)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_annulusQ hq0) hm1 hev
  intro x hx
  have := hz hx
  simp only [hD, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

/-! ### `G` is holomorphic on `ℂ ∖ {0}` -/

/-- `G` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_cG_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cG q) {x | x ≠ 0} := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  have ht := norm_pos_iff.mpr hx0
  set M := max ‖x‖ ‖x‖⁻¹
  have hM1 : 1 ≤ M := by
    rcases le_total 1 ‖x‖ with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ ht |>.mpr h).trans (le_max_right _ _)
  set R := 2 * M
  have hR : 0 < R := by positivity
  set U : Set ℂ := {y | R⁻¹ < ‖y‖ ∧ ‖y‖ < R}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxU : x ∈ U := by
    refine ⟨?_, by simp only [R]; linarith [le_max_left ‖x‖ ‖x‖⁻¹]⟩
    rw [inv_lt_comm₀ hR ht]; simp only [R]; linarith [le_max_right ‖x‖ ‖x‖⁻¹]
  have hU0 : (0 : ℂ) ∉ U := fun h ↦ by
    have := h.1; rw [norm_zero] at this; exact (inv_pos.mpr hR).not_gt this
  have hd : DifferentiableOn ℂ (cG q) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (((summable_shift hq0 hq R).mul_left (cB q * (1 - ‖q‖)⁻¹)).mul_left 2)
      (fun k ↦ (differentiableOn_const _).mul ((differentiableOn_zpow _ _ (Or.inl hU0)).sub
        (differentiableOn_zpow _ _ (Or.inl hU0)))) hUo fun k y hy ↦ ?_
    have hy0 : y ≠ 0 := fun h ↦ hU0 (h ▸ hy)
    have hyp := norm_pos_iff.mpr hy0
    refine norm_cGk_le hq0 hq hy0 (max_le hy.2.le ?_) k
    have := hy.1
    rw [inv_lt_comm₀ hR hyp] at this
    exact this.le
  exact (hd.differentiableAt (hUo.mem_nhds hxU)).differentiableWithinAt

/-! ### `F̃′(1) = (q)∞²·𝔐` -/

lemma hasDerivAt_cFtl_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasDerivAt (cFtl q) (cE q ^ 2 * cM q) 1 := by
  set R : ℂ → ℂ := fun x ↦ qPochhammerInf (x⁻¹ * q) q * qPochhammerInf (x * q) q * cF q x
  have he : cFtl q = fun x ↦ (1 - x⁻¹) * R x := funext fun x ↦ by
    simp only [cFtl, R]; rw [inf_succ hq x⁻¹]; ring
  have h1 : (1 : ℂ) ∈ annulusQ q := one_mem_annulus hq0 hq
  have hRd : DifferentiableAt ℂ R 1 := by
    have hF := (differentiableOn_cF hq0 hq).differentiableAt ((isOpen_annulusQ q).mem_nhds h1)
    have hA : DifferentiableAt ℂ (fun x : ℂ ↦ qPochhammerInf (x⁻¹ * q) q) 1 :=
      (differentiable_qPochhammerInf hq).differentiableAt.comp _
        ((differentiableAt_inv one_ne_zero).mul_const q)
    have hB : DifferentiableAt ℂ (fun x : ℂ ↦ qPochhammerInf (x * q) q) 1 :=
      (differentiable_qPochhammerInf hq).differentiableAt.comp _
        (differentiableAt_id.mul_const q)
    exact (hA.mul hB).mul hF
  have hI : HasDerivAt (fun x : ℂ ↦ 1 - x⁻¹) 1 1 := by
    have := (hasDerivAt_inv (one_ne_zero (α := ℂ))).const_sub 1
    simpa using this
  have h := hI.mul hRd.hasDerivAt
  rw [he]
  convert h using 1
  simp only [inv_one, sub_self, zero_mul, add_zero, one_mul, R, one_mul, cF_one hq, cE]
  ring

/-- `Σ_k (2k+1)f_k = (q)∞²·𝔐`. -/
theorem hasSum_cfk_cM (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) * cfk q k) (cE q ^ 2 * cM q) := by
  have h := hasSum_deriv_cG hq0 hq
  have he : cFtl q =ᶠ[𝓝 1] cG q := Filter.eventuallyEq_of_mem
    ((isOpen_annulusQ q).mem_nhds (one_mem_annulus hq0 hq)) (cFtl_eq_cG hq0 hq)
  rwa [← he.deriv_eq, (hasDerivAt_cFtl_one hq0 hq).deriv] at h

/-! ### The tagged statements -/

/-- **Theorem 96 (c)** (v92): `F̃(x) = (1/x;q)∞(xq;q)∞F(x)` extends to a holomorphic function on
`ℂ ∖ {0}`, namely `G(x) = Σ_{k≥0} f_k(x^k − x^{−k−1})` with
`f_k = (−1)ᵏq^{−k(k+1)/2}·Σ_{m>k} q^{m²}(q^{m+1};q)∞`, which converges at every `x ≠ 0` and
satisfies `G(xq) + x·G(x) = (q)∞·[(1/x;q)∞ − (xq;q)∞]` and `G(1/x) = −x·G(x)`.

Scope: `q ∈ ℂ`, `0 < |q| < 1` (the text's `Q`); the annulus is `|q| < |x| < |q|⁻¹`
(`QSeries.Analytic.annulusQ`); `F̃` is `cFtl`, its extension `G` is `cG`, `f_k` is `cfk`;
"extends" is: `G` is holomorphic on `{x ≠ 0}` and `F̃ = G` on the annulus.
[formalises: v92 Theorem 96 (c)] -/
theorem theorem96_c (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cG q) {x | x ≠ 0} ∧ EqOn (cFtl q) (cG q) (annulusQ q) ∧
    (∀ x : ℂ, x ≠ 0 → HasSum (cGk q x) (cG q x)) ∧
    (∀ x : ℂ, x ≠ 0 →
      cG q (x * q) + x * cG q x = cE q * (qPochhammerInf x⁻¹ q - qPochhammerInf (x * q) q)) ∧
    (∀ x : ℂ, x ≠ 0 → cG q x⁻¹ = -x * cG q x) :=
  ⟨differentiableOn_cG_ne hq0 hq, cFtl_eq_cG hq0 hq, fun _ hx ↦ hasSum_cG hq0 hq hx,
    fun _ hx ↦ cG_fe hq0 hq hx, fun _ hx ↦ cG_inv hq0 hq hx⟩

/-- **Theorem 96 (d)** (v92), without the meromorphy of `F`: for the extension `G` of `F̃`,
`G(qⁱ) = (−1)ⁱq^{i(i−1)/2}(q)∞²·H_{i−1}` for `i ≥ 1`, `F̃′(1) = (q)∞²·𝔐`, and
`Σ_{k≥0} (2k+1)f_k = (q)∞²·𝔐`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; `i` written `i + 1`; `H` is `cH`, `𝔐` is `cM`, `G` as in
`theorem96_c`. Not included: that `F` is meromorphic on `ℂ ∖ {0}` with at most simple poles at
`q^{±i}`.
[formalises: v92 Theorem 96 (d, except the meromorphy of F)] -/
theorem theorem96_d (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ i : ℕ, cG q (q ^ (i + 1)) = (-1) ^ (i + 1) * q ^ ((i + 1).choose 2) * cE q ^ 2 * cH q i) ∧
    HasDerivAt (cFtl q) (cE q ^ 2 * cM q) 1 ∧
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) * cfk q k) (cE q ^ 2 * cM q) :=
  ⟨cG_Qpow hq0 hq, hasDerivAt_cFtl_one hq0 hq, hasSum_cfk_cM hq0 hq⟩

/-- **Theorem 95 (v)** (v92): `𝔐 = (q)∞⁻¹·Σ_{m≥1} q^{m²}J_m/(q)_m` with
`J_m = Σ_{k=0}^{m−1} (−1)ᵏ(2k+1)q^{−k(k+1)/2}`.

Scope: `q ∈ ℂ`, `0 < |q| < 1` (the text's `Q`); `𝔐 = (q)∞·Σ_{a,b≥1} q^{ab}/(q)_{a+b−1}` is
`cM`; `m` written `m + 1`.
[formalises: v92 Theorem 95 (v)] -/
theorem theorem95_v (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    cM q = (cE q)⁻¹ * ∑' m : ℕ, q ^ ((m + 1) ^ 2) * cJ q (m + 1) / qPochhammer q q (m + 1) := by
  have hE : cE q ≠ 0 := qinf_ne hq hq
  have h := (hasSum_cfk_cM hq0 hq).unique (cexchange hq0 hq)
  field_simp
  exact mul_left_cancel₀ hE (by linear_combination h)

end MockTheta.V92C
