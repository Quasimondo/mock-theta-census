module

public import QSeries.Irrationality.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-!
# Irrationality exponents from Padé-type approximations

The method of Padé-type approximants with cancelled cyclotomic divisors, in abstract form. Let `b`
be an integer with `|b| ≥ 2`, `x = 1/b`, and let `𝒪 ⊆ ℂ` be a subring whose nonzero elements have
norm at least `1` (`ℤ`, the Eisenstein integers, …). Suppose that for every `M ≥ 1`

* `A_M, B_M ∈ 𝒪[X]` have degree at most `D(M)` and a monic common divisor `G_M ∈ ℤ[X]`,
* `|B_M(x)| ≤ K(M+1)` and `|x|^{E(M)}/K ≤ |B_M(x) ξ − A_M(x)| ≤ K |x|^{E(M)}` (`ξ ∈ ℂ`),
* `G_M(x) ≠ 0` and `|log |G_M(x)|| ≤ K M (1 + log M)`,

with `D/M² → d₀`, `E/M² → e₀`, `deg G_M/M² → c₀`, `c₀ < d₀` and `β = e₀ − d₀ + c₀ > 0`. Then
every real `ξ' = a₁/d + (a₂/d) ξ` (`a₁, a₂, d ∈ 𝒪`, `a₂, d ≠ 0`) is irrational, with
irrationality exponent

  `μ(ξ') ≤ 1 + (d₀ − c₀)/(e₀ − d₀ + c₀)`.

The point of the divisor: `b^{D−deg G} (B_M/G_M)(1/b)` and `b^{D−deg G} (A_M/G_M)(1/b)` are
elements of `𝒪`, so dividing by `G_M` (typically a product of cyclotomic polynomials, of degree
`c₀ M²`) lowers the size of the approximations from `|b|^{d₀M²}` to `|b|^{(d₀−c₀)M²}` while
`|G_M(1/b)|` costs only `e^{O(M log M)}`. The resulting pairs feed the criterion of
`QSeries.Irrationality.Basic` with the scale `a_M = M² log |b|`.

* `irrational_and_exponentLE_of_approx_quadratic`: the criterion with the scale `M² log B`
  and `ξ'` linear in `ξ` over `Frac 𝒪`.
* `irrational_and_exponentLE_of_pade`: the assembly over `𝒪`.
* `irrational_and_exponentLE_of_pade_int`: the case `𝒪 = ℤ`, real `ξ`, `u ξ' = v ξ + w`.

Source: the mock theta census formalisation (`MockTheta/IrrAbstract.lean`,
`MockTheta/IrrV243EisAbs.lean`, `MockTheta/IrrV243Crit.lean`), where this proves the
irrationality exponents of the third-order mock theta functions at `q = 1/b`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace QSeries.Irrationality

/-- For `c > 0` and a constant `C`, eventually `C ≤ e^{c a_M}` when `a_M → ∞`. -/
private lemma eventually_le_exp_mul {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {c : ℝ} (hc : 0 < c)
    (C : ℝ) :
    ∀ᶠ M in atTop, C ≤ Real.exp (c * a M) :=
  (Real.tendsto_exp_atTop.comp (ha.const_mul_atTop hc)).eventually_ge_atTop C

/-- **The criterion with quadratic scale** over a subring `𝒪 ⊆ ℂ` whose nonzero elements have
norm `≥ 1`: `p_M, q_M ∈ 𝒪` with `|q_M| ≤ B^{(α+ε)M²}` and
`B^{−(β+ε)M²} ≤ |q_M ξ − p_M| ≤ B^{−(β−ε)M²}` eventually, for every `ε > 0` (`B > 1`), give for
every real `ξ' = a₁/d + (a₂/d) ξ` (`a₁, a₂, d ∈ 𝒪`, `a₂, d ≠ 0`): `ξ' ∉ ℚ` and
`μ(ξ') ≤ 1 + α/β`. -/
theorem irrational_and_exponentLE_of_approx_quadratic (O : Subring ℂ)
    (hO : ∀ x ∈ O, x ≠ 0 → 1 ≤ ‖x‖)
    {ξ : ℂ} {B α β : ℝ} (hB : 1 < B) (hα : 0 < α) (hβ : 0 < β)
    {P Q : ℕ → ℂ} (hPO : ∀ M, P M ∈ O) (hQO : ∀ M, Q M ∈ O)
    (hQ : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M‖ ≤ B ^ ((α + ε) * (M : ℝ) ^ 2))
    (hLu : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M * ξ - P M‖ ≤ B ^ (-(β - ε) * (M : ℝ) ^ 2))
    (hLl : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, B ^ (-(β + ε) * (M : ℝ) ^ 2) ≤ ‖Q M * ξ - P M‖)
    {a₁ a₂ d₀ : ℂ} (ha₁ : a₁ ∈ O) (ha₂ : a₂ ∈ O) (hd₀ : d₀ ∈ O) (ha₂0 : a₂ ≠ 0) (hd₀0 : d₀ ≠ 0)
    {ξ' : ℝ} (hξ' : (ξ' : ℂ) = a₁ / d₀ + a₂ / d₀ * ξ) :
    Irrational ξ' ∧ ExponentLE ξ' (1 + α / β) := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  set a : ℕ → ℝ := fun M ↦ Real.log B * (M : ℝ) ^ 2 with hadef
  have hpow : ∀ (c : ℝ) (M : ℕ), B ^ (c * (M : ℝ) ^ 2) = Real.exp (c * a M) := by
    intro c M
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; simp only [a]; ring
  have ha : Tendsto a atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop hlB
  have hrat : ∀ ε > 0, ∀ᶠ M in atTop, a (M + 1) ≤ (1 + ε) * a M := by
    intro ε hε
    filter_upwards [eventually_ge_atTop ⌈3 / ε⌉₊, eventually_ge_atTop 1] with M hM hM1
    have h3 : 3 ≤ ε * M := by
      have := (Nat.le_ceil (3 / ε)).trans (show (⌈3 / ε⌉₊ : ℝ) ≤ M by exact_mod_cast hM)
      rwa [div_le_iff₀ hε, mul_comm] at this
    have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    simp only [a]; push_cast
    have : ((M : ℝ) + 1) ^ 2 ≤ (1 + ε) * (M : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hn₂ : 1 ≤ ‖a₂‖ := hO _ ha₂ ha₂0
  have hn₀ : 1 ≤ ‖d₀‖ := hO _ hd₀ hd₀0
  have hL : ∀ M, (d₀ * Q M) * (ξ' : ℂ) - (a₁ * Q M + a₂ * P M) = a₂ * (Q M * ξ - P M) := by
    intro M; rw [hξ']; field_simp; ring
  refine irrational_and_exponentLE_of_approx O hO (P := fun M ↦ a₁ * Q M + a₂ * P M)
    (Q := fun M ↦ d₀ * Q M)
    (fun M ↦ O.add_mem (O.mul_mem ha₁ (hQO M)) (O.mul_mem ha₂ (hPO M)))
    (fun M ↦ O.mul_mem hd₀ (hQO M)) ha hα.le hβ hrat ?_ ?_ ?_
  · intro ε hε
    filter_upwards [hQ (ε / 2) (by linarith),
      eventually_le_exp_mul ha (by linarith : 0 < ε / 2) ‖d₀‖]
      with M h1 h2
    rw [hpow] at h1
    rw [norm_mul, show (α + ε) * a M = ε / 2 * a M + (α + ε / 2) * a M by ring, Real.exp_add]
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
  · intro ε hε
    filter_upwards [hLu (ε / 2) (by linarith),
      eventually_le_exp_mul ha (by linarith : 0 < ε / 2) ‖a₂‖]
      with M h1 h2
    rw [hpow] at h1
    rw [hL, norm_mul, show -((β - ε) * a M) = ε / 2 * a M + -(β - ε / 2) * a M by ring,
      Real.exp_add]
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
  · intro ε hε
    filter_upwards [hLl ε hε] with M h1
    rw [hpow, show -(β + ε) * a M = -((β + ε) * a M) by ring] at h1
    rw [hL, norm_mul]
    exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) hn₂)

/-- `M (1 + log M)/M² → 0` and `log (M + 1)/M² → 0`. -/
private lemma tendsto_err {K : ℝ} (hK : 0 < K) (c : ℝ) :
    Tendsto (fun M : ℕ ↦ (2 * K * M * (1 + log M) + 2 * log (K * (M + 1)) + c) / (M : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlog : Tendsto (fun M : ℕ ↦ log M / M) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun M : ℕ ↦ log ((M : ℝ) + 1) / M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ log ((M : ℝ) + 1) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / M) atTop (𝓝 (1 + 0)) := by
      refine (tendsto_const_nhds.add hs).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
    have := h1.mul h2
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  have h := ((((hs.add hlog).const_mul (2 * K)).add (hlog1.mul hs |>.const_mul 2)).add
    ((hs.mul hs).const_mul (2 * log K))).add ((hs.pow 2).const_mul c)
  simp only [add_zero, mul_zero, zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hK : log (K * ((M : ℝ) + 1)) = log K + log ((M : ℝ) + 1) := by
    exact log_mul hK.ne' (by positivity)
  rw [hK]
  field_simp
  ring

/-- `|b|ⁿ = e^{n log |b|}`. -/
private lemma pow_abs_eq {b : ℤ} (hb : 2 ≤ |b|) (n : ℕ) :
    |(b : ℝ)| ^ n = exp (n * log |(b : ℝ)|) := by
  have h : (0 : ℝ) < |(b : ℝ)| := by
    have : (2 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hb
    linarith
  rw [← Real.exp_log h, ← Real.exp_nat_mul, Real.exp_log h]

/-- `|1/b|ⁿ = e^{−n log |b|}`. -/
private lemma pow_abs_inv_eq {b : ℤ} (hb : 2 ≤ |b|) (n : ℕ) :
    |(b : ℝ)⁻¹| ^ n = exp (-(n * log |(b : ℝ)|)) := by
  rw [abs_inv, inv_pow, pow_abs_eq hb, Real.exp_neg]

/-- The evaluation of a polynomial over `𝒪` at `x ∈ ℂ`. -/
noncomputable def evalC (O : Subring ℂ) (x : ℂ) (h : Polynomial O) : ℂ :=
  h.eval₂ O.subtype x

/-- `Σ_{i ≤ D'} h_i b^{D'−i} ∈ 𝒪`, the reversed polynomial at `b`; it is `bᴰ′ h(1/b)`
when `deg h ≤ D′` (`revSum_cast`). -/
noncomputable def revSum (O : Subring ℂ) (h : Polynomial O) (D' : ℕ) (b : ℤ) : O :=
  ∑ i ∈ range (D' + 1), h.coeff i * (b : O) ^ (D' - i)

lemma revSum_cast {O : Subring ℂ} {h : Polynomial O} {D' : ℕ} (hh : h.natDegree ≤ D') {b : ℤ}
    (hb : b ≠ 0) : ((revSum O h D' b : O) : ℂ) = (b : ℂ) ^ D' * evalC O (b : ℂ)⁻¹ h := by
  rw [revSum, evalC, eval₂_eq_sum_range' _ (show h.natDegree < D' + 1 by omega), mul_sum]
  push_cast
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [Subring.coe_subtype, inv_pow,
    show (b : ℂ) ^ D' = b ^ (D' - i) * b ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

/-- Evaluating the image of an integer polynomial at a real point. -/
lemma evalC_map (O : Subring ℂ) (x : ℝ) (G : ℤ[X]) :
    evalC O (x : ℂ) (G.map (Int.castRingHom O)) =
      ((G.eval₂ (Int.castRingHom ℝ) x : ℝ) : ℂ) := by
  rw [evalC, eval₂_map]
  have h := hom_eval₂ G (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
    O.subtype.comp (Int.castRingHom _) from RingHom.ext_int _ _] at h
  exact h.symm

/-- `evalC` is multiplicative. -/
lemma evalC_mul (O : Subring ℂ) (x : ℂ) (p q : Polynomial O) :
    evalC O x (p * q) = evalC O x p * evalC O x q := eval₂_mul _ _

/-- **The Padé assembly** over a subring `𝒪 ⊆ ℂ` (see the module docstring). -/
theorem irrational_and_exponentLE_of_pade (O : Subring ℂ) (hO : ∀ x ∈ O, x ≠ 0 → 1 ≤ ‖x‖)
    {b : ℤ} (hb : 2 ≤ |b|) {ξ : ℂ} (Ap Bp : ℕ → Polynomial O)
    (G : ℕ → ℤ[X]) (D E : ℕ → ℕ) {K d0 e0 c0 : ℝ} (hK : 1 ≤ K)
    (hGm : ∀ M, (G M).Monic)
    (hGA : ∀ M, (G M).map (Int.castRingHom O) ∣ Ap M)
    (hGB : ∀ M, (G M).map (Int.castRingHom O) ∣ Bp M)
    (hdA : ∀ M, (Ap M).natDegree ≤ D M) (hdB : ∀ M, (Bp M).natDegree ≤ D M)
    (hBv : ∀ M, 1 ≤ M → ‖evalC O (b : ℂ)⁻¹ (Bp M)‖ ≤ K * (M + 1))
    (hL1 : ∀ M, 1 ≤ M → ‖(b : ℂ)⁻¹‖ ^ E M / K ≤
      ‖evalC O (b : ℂ)⁻¹ (Bp M) * ξ - evalC O (b : ℂ)⁻¹ (Ap M)‖)
    (hL2 : ∀ M, 1 ≤ M → ‖evalC O (b : ℂ)⁻¹ (Bp M) * ξ - evalC O (b : ℂ)⁻¹ (Ap M)‖ ≤
      K * ‖(b : ℂ)⁻¹‖ ^ E M)
    (hGv : ∀ M, (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ ≠ 0 ∧
      |log (abs ((G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹))| ≤ K * M * (1 + log M))
    (hD : Tendsto (fun M : ℕ ↦ (D M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 d0))
    (hE : Tendsto (fun M : ℕ ↦ (E M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 e0))
    (hGd : Tendsto (fun M : ℕ ↦ ((G M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 c0))
    (hc0 : c0 < d0) (hβ : 0 < e0 - d0 + c0)
    {a₁ a₂ d₀ : ℂ} (ha₁ : a₁ ∈ O) (ha₂ : a₂ ∈ O) (hd₀ : d₀ ∈ O)
    (ha₂0 : a₂ ≠ 0) (hd₀0 : d₀ ≠ 0) {ξ' : ℝ} (hξ' : (ξ' : ℂ) = a₁ / d₀ + a₂ / d₀ * ξ) :
    Irrational ξ' ∧ ExponentLE ξ' (1 + (d0 - c0) / (e0 - d0 + c0)) := by
  set x : ℂ := (b : ℂ)⁻¹ with hxdef
  set B : ℝ := |(b : ℝ)| with hBdef
  have hb' : 2 ≤ |b| := hb
  have hB2 : 2 ≤ B := by rw [hBdef, ← Int.cast_abs]; exact_mod_cast hb'
  have hlogb : 0 < log B := log_pos (by linarith)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hK0 : 0 < K := by linarith
  have hxn : ‖x‖ = |(b : ℝ)⁻¹| := by rw [hxdef, norm_inv, Complex.norm_intCast, abs_inv]
  have hbn : ‖(b : ℂ)‖ = B := Complex.norm_intCast b
  have hxr : x = (((b : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hxdef]; push_cast; rfl
  -- the reduced degree `D' = D − deg G`
  set Dp : ℕ → ℕ := fun M ↦ D M - (G M).natDegree with hDp
  set cK : ℕ → ℝ := fun M ↦ K * M * (1 + log M) with hcK
  -- the per-`M` construction
  have perM : ∀ M, 1 ≤ M → ∃ q p : ℂ, q ∈ O ∧ p ∈ O ∧
      ‖q‖ ≤ K * (M + 1) * exp (Dp M * log B + cK M) ∧
      ‖q * ξ - p‖ ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) ∧
      exp (((Dp M : ℝ) - E M) * log B - cK M) / K ≤ ‖q * ξ - p‖ := by
    intro M hM
    obtain ⟨cA, hcA⟩ := hGA M
    obtain ⟨cB, hcB⟩ := hGB M
    have hdeg : ∀ c P : Polynomial O,
        P = (G M).map (Int.castRingHom O) * c → P.natDegree ≤ D M →
        c.natDegree ≤ Dp M := by
      intro c P hP hPD
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [hP, ((hGm M).map _).natDegree_mul' hc, (hGm M).natDegree_map] at hPD
        simp only [hDp]; omega
    obtain ⟨hgv0, hgvlog⟩ := hGv M
    set gr := (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ with hgr
    have hgx : evalC O x ((G M).map (Int.castRingHom O)) = (gr : ℂ) := by
      rw [hxr]; exact evalC_map O _ _
    set gv : ℂ := (gr : ℂ) with hgv
    set Bv := evalC O x (Bp M)
    set Av := evalC O x (Ap M)
    have hgv0' : gv ≠ 0 := by simp only [hgv]; exact_mod_cast hgv0
    have hB : evalC O x cB = Bv / gv := by
      have : Bv = gv * evalC O x cB := by
        simp only [Bv, hcB, evalC_mul O, hgx, hgv]
      rw [this]; field_simp
    have hA : evalC O x cA = Av / gv := by
      have : Av = gv * evalC O x cA := by
        simp only [Av, hcA, evalC_mul O, hgx, hgv]
      rw [this]; field_simp
    refine ⟨(revSum O cB (Dp M) b : ℂ), (revSum O cA (Dp M) b : ℂ), (revSum O cB _ b).2,
      (revSum O cA _ b).2, ?_⟩
    have hq : (revSum O cB (Dp M) b : ℂ) = (b : ℂ) ^ Dp M * (Bv / gv) := by
      rw [revSum_cast (hdeg cB _ hcB (hdB M)) hb0, ← hB]
    have hp : (revSum O cA (Dp M) b : ℂ) = (b : ℂ) ^ Dp M * (Av / gv) := by
      rw [revSum_cast (hdeg cA _ hcA (hdA M)) hb0, ← hA]
    set Lv := Bv * ξ - Av
    have hL : (revSum O cB (Dp M) b : ℂ) * ξ - revSum O cA (Dp M) b =
        (b : ℂ) ^ Dp M * Lv / gv := by
      rw [hq, hp]; ring
    have hgn : ‖gv‖ = |gr| := by simp only [hgv]; exact Complex.norm_real _
    have hgabs : 0 < ‖gv‖ := norm_pos_iff.2 hgv0'
    have hgl : exp (-cK M) ≤ ‖gv‖ := by
      rw [hgn, ← Real.exp_log (abs_pos.2 hgv0), Real.exp_le_exp]
      linarith [neg_abs_le (log |gr|)]
    have hgi : 1 / ‖gv‖ ≤ exp (cK M) := by
      have := one_div_le_one_div_of_le (Real.exp_pos _) hgl
      rwa [one_div (exp _), Real.exp_neg, inv_inv] at this
    have hbD := pow_abs_eq hb' (Dp M)
    have hxE := pow_abs_inv_eq hb' (E M)
    rw [← hxn] at hxE
    simp only [← hBdef] at hbD hxE
    have hL1' := hL1 M hM
    have hL2' := hL2 M hM
    have hLabs : ‖(revSum O cB (Dp M) b : ℂ) * ξ - revSum O cA (Dp M) b‖ =
        B ^ Dp M * ‖Lv‖ / ‖gv‖ := by
      rw [hL, norm_div, norm_mul, norm_pow, hbn]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq, norm_mul, norm_div, norm_pow, hbn]
      calc B ^ Dp M * (‖Bv‖ / ‖gv‖) = B ^ Dp M * ‖Bv‖ * (1 / ‖gv‖) := by ring
        _ ≤ B ^ Dp M * (K * (M + 1)) * exp (cK M) := by gcongr; exact hBv M hM
        _ = K * (M + 1) * exp (Dp M * log B + cK M) := by
            rw [hbD, Real.exp_add]; ring
    · rw [hLabs]
      calc B ^ Dp M * ‖Lv‖ / ‖gv‖ = B ^ Dp M * ‖Lv‖ * (1 / ‖gv‖) := by ring
        _ ≤ B ^ Dp M * (K * ‖x‖ ^ E M) * exp (cK M) := by gcongr
        _ = K * exp (((Dp M : ℝ) - E M) * log B + cK M) := by
            rw [hbD, hxE]
            have : ((Dp M : ℝ) - E M) * log B + cK M =
                Dp M * log B + -(E M * log B) + cK M := by ring
            rw [this, Real.exp_add, Real.exp_add]; ring
    · rw [hLabs, le_div_iff₀ hgabs]
      calc exp (((Dp M : ℝ) - E M) * log B - cK M) / K * ‖gv‖
          ≤ exp (((Dp M : ℝ) - E M) * log B - cK M) / K * exp (cK M) := by
            gcongr
            rw [hgn, ← Real.exp_log (abs_pos.2 hgv0), Real.exp_le_exp]
            exact (le_abs_self _).trans hgvlog
        _ = B ^ Dp M * (‖x‖ ^ E M / K) := by
            rw [hbD, hxE, mul_div_assoc', ← Real.exp_add]
            rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
        _ ≤ B ^ Dp M * ‖Lv‖ := by gcongr
  -- asymptotics of `D'`
  have hDpr : ∀ᶠ M : ℕ in atTop, (Dp M : ℝ) = D M - (G M).natDegree := by
    have hlim := hD.sub hGd
    filter_upwards [hlim.eventually (lt_mem_nhds (show 0 < d0 - c0 by linarith)),
      eventually_gt_atTop 0] with M h hM
    have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    have h1 : ((G M).natDegree : ℝ) ≤ D M := by
      rw [← sub_div, lt_div_iff₀ hM', zero_mul] at h; linarith
    have h1' : (G M).natDegree ≤ D M := by exact_mod_cast h1
    simp only [hDp]; rw [Nat.cast_sub h1']
  have hDpl : Tendsto (fun M : ℕ ↦ (Dp M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (d0 - c0)) := by
    refine (hD.sub hGd).congr' ?_
    filter_upwards [hDpr] with M hM
    rw [hM]; ring
  have hDpE : Tendsto (fun M : ℕ ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2) atTop
      (𝓝 (-(e0 - d0 + c0))) := by
    have h := (hD.sub hGd).sub hE
    rw [show d0 - c0 - e0 = -(e0 - d0 + c0) by ring] at h
    refine h.congr' ?_
    filter_upwards [hDpr] with M hM
    rw [hM]; ring
  have hlK : 0 ≤ log K := log_nonneg hK
  set c : ℝ := 2 * log K + log B
  classical
  set qS : ℕ → ℂ := fun M ↦ if h : 1 ≤ M then (perM M h).choose else 0
  set pS : ℕ → ℂ := fun M ↦ if h : 1 ≤ M then (perM M h).choose_spec.choose else 0
  have hspec : ∀ M (h : 1 ≤ M), qS M ∈ O ∧ pS M ∈ O ∧
      ‖qS M‖ ≤ K * (M + 1) * exp (Dp M * log B + cK M) ∧
      ‖qS M * ξ - pS M‖ ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) ∧
      exp (((Dp M : ℝ) - E M) * log B - cK M) / K ≤ ‖qS M * ξ - pS M‖ := by
    intro M h
    simp only [qS, pS, h, ↓reduceDIte]
    exact (perM M h).choose_spec.choose_spec
  have hQO : ∀ M, qS M ∈ O := fun M ↦ by
    by_cases h : 1 ≤ M
    · exact (hspec M h).1
    · simp only [qS, h, ↓reduceDIte]; exact O.zero_mem
  have hPO : ∀ M, pS M ∈ O := fun M ↦ by
    by_cases h : 1 ≤ M
    · exact (hspec M h).2.1
    · simp only [pS, h, ↓reduceDIte]; exact O.zero_mem
  set α : ℝ := d0 - c0
  set β : ℝ := e0 - d0 + c0
  have hα : 0 < α := by simp only [α]; linarith
  set a : ℕ → ℝ := fun M ↦ (M : ℝ) ^ 2 * log B
  have hpow : ∀ (e : ℝ) (M : ℕ), B ^ (e * (M : ℝ) ^ 2) = exp (e * a M) := by
    intro e M
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; simp only [a]; ring
  have hapos : ∀ M, 1 ≤ M → 0 < a M := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    simp only [a]; positivity
  have hmul : ∀ M, 1 ≤ M → ∀ w e : ℝ,
      a M * (w / (M : ℝ) ^ 2 + e / log B) = w * log B + e * (M : ℝ) ^ 2 := by
    intro M hM w e
    have : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [a]; field_simp
  set err : ℕ → ℝ := fun M ↦
    (2 * K * M * (1 + log M) + 2 * log (K * (M + 1)) + c) / (M : ℝ) ^ 2
  have herr : Tendsto err atTop (𝓝 0) := tendsto_err hK0 c
  have hM2 : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 ≠ 0 := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    positivity
  have hdom : ∀ M : ℕ, 1 ≤ M → cK M + log (K * ((M : ℝ) + 1)) + log K ≤ err M * (M : ℝ) ^ 2 := by
    intro M hM
    simp only [err]
    rw [div_mul_cancel₀ _ (hM2 M hM)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by nlinarith)
    have h2 : 0 ≤ cK M := by
      simp only [hcK]; have := log_nonneg hM1; positivity
    have h3 : 0 ≤ log B := hlogb.le
    simp only [hcK, c] at h2 ⊢
    nlinarith
  have hB1 : 1 < B := by linarith
  refine irrational_and_exponentLE_of_approx_quadratic O hO hB1 hα hβ hPO hQO ?_ ?_ ?_ ha₁ ha₂ hd₀
    ha₂0 hd₀0 hξ'
  · intro ε hε
    have hlim : Tendsto (fun M ↦ (Dp M : ℝ) / (M : ℝ) ^ 2 + err M / log B) atTop
        (𝓝 (α + 0 / log B)) := hDpl.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < α + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, hq, -, -⟩ := hspec M hM
    have hkey := hmul M hM (Dp M) (err M)
    have hle : (Dp M : ℝ) * log B + err M * (M : ℝ) ^ 2 ≤ (α + ε) * a M := by
      rw [← hkey, mul_comm]; exact mul_le_mul_of_nonneg_right h.le (hapos M hM).le
    have hd := hdom M hM
    rw [hpow]
    calc ‖qS M‖ ≤ K * (M + 1) * exp (Dp M * log B + cK M) := hq
      _ = exp (log (K * (M + 1)) + (Dp M * log B + cK M)) := by
          rw [Real.exp_add (log _), Real.exp_log (by positivity)]
      _ ≤ exp ((Dp M : ℝ) * log B + err M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp ((α + ε) * a M) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2 + err M / log B)
        atTop (𝓝 (-β + 0 / log B)) := hDpE.add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show -β < -(β - ε) by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, -, hLu, -⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - E M) (err M)
    have hle : ((Dp M : ℝ) - E M) * log B + err M * (M : ℝ) ^ 2 ≤ -((β - ε) * a M) := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β - ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith)
    rw [hpow, neg_mul]
    calc ‖qS M * ξ - pS M‖ ≤ K * exp (((Dp M : ℝ) - E M) * log B + cK M) := hLu
      _ = exp (log K + (((Dp M : ℝ) - E M) * log B + cK M)) := by
          rw [Real.exp_add (log K), Real.exp_log hK0]
      _ ≤ exp (((Dp M : ℝ) - E M) * log B + err M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp (-((β - ε) * a M)) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((Dp M : ℝ) - E M) / (M : ℝ) ^ 2 + -err M / log B)
        atTop (𝓝 (-β + -0 / log B)) := hDpE.add (herr.neg.div_const _)
    rw [neg_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (show -(β + ε) < -β by linarith)),
      eventually_ge_atTop 1] with M h hM
    obtain ⟨-, -, -, -, hLl⟩ := hspec M hM
    have hkey := hmul M hM ((Dp M : ℝ) - E M) (-err M)
    have hle : -((β + ε) * a M) ≤ ((Dp M : ℝ) - E M) * log B + -err M * (M : ℝ) ^ 2 := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β + ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (K * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith)
    rw [hpow, neg_mul]
    refine le_trans ?_ hLl
    calc exp (-((β + ε) * a M))
        ≤ exp (((Dp M : ℝ) - E M) * log B + -err M * (M : ℝ) ^ 2) :=
          Real.exp_le_exp.2 hle
      _ ≤ exp (-log K + (((Dp M : ℝ) - E M) * log B - cK M)) := by
          rw [Real.exp_le_exp]; linarith
      _ = exp (((Dp M : ℝ) - E M) * log B - cK M) / K := by
          rw [Real.exp_add (-log K), Real.exp_neg, Real.exp_log hK0]; ring


/-- **The Padé assembly over `ℤ`**: integer polynomials `A_M, B_M` with a monic common divisor
`G_M` and the bounds of the module docstring at `x = 1/b`, for a real `ξ`; every `ξ'` with
`u ξ' = v ξ + w` (`u, v, w ∈ ℤ`, `u, v ≠ 0`) is irrational with
`μ(ξ') ≤ 1 + (d₀ − c₀)/(e₀ − d₀ + c₀)`. -/
theorem irrational_and_exponentLE_of_pade_int {b : ℤ} (hb : 2 ≤ |b|) {ξ : ℝ}
    (Ap Bp G : ℕ → ℤ[X]) (D E : ℕ → ℕ) {K d0 e0 c0 : ℝ} (hK : 1 ≤ K)
    (hGm : ∀ M, (G M).Monic) (hGA : ∀ M, G M ∣ Ap M) (hGB : ∀ M, G M ∣ Bp M)
    (hdA : ∀ M, (Ap M).natDegree ≤ D M) (hdB : ∀ M, (Bp M).natDegree ≤ D M)
    (hBv : ∀ M, 1 ≤ M → |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹| ≤ K * (M + 1))
    (hL1 : ∀ M, 1 ≤ M → |(b : ℝ)⁻¹| ^ E M / K ≤
      |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ -
        (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹|)
    (hL2 : ∀ M, 1 ≤ M →
      (|(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ -
        (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹|) ≤ K * |(b : ℝ)⁻¹| ^ E M)
    (hGv : ∀ M, (G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ ≠ 0 ∧
      |log (abs ((G M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹))| ≤ K * M * (1 + log M))
    (hD : Tendsto (fun M : ℕ ↦ (D M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 d0))
    (hE : Tendsto (fun M : ℕ ↦ (E M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 e0))
    (hGd : Tendsto (fun M : ℕ ↦ ((G M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 c0))
    (hc0 : c0 < d0) (hβ : 0 < e0 - d0 + c0)
    {ξ' : ℝ} (u v w : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (huv : (u : ℝ) * ξ' = v * ξ + w) :
    Irrational ξ' ∧ ExponentLE ξ' (1 + (d0 - c0) / (e0 - d0 + c0)) := by
  set O : Subring ℂ := ⊥
  set φ := Int.castRingHom O
  have hxr : ((b : ℂ))⁻¹ = (((b : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hev : ∀ P : ℤ[X], evalC O (b : ℂ)⁻¹ (P.map φ) =
      ((P.eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ : ℝ) : ℂ) := fun P ↦ by
    rw [hxr]; exact evalC_map O _ P
  have hL : ∀ M, ‖evalC O (b : ℂ)⁻¹ ((Bp M).map φ) * (ξ : ℂ) - evalC O (b : ℂ)⁻¹ ((Ap M).map φ)‖ =
      |(Bp M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ * ξ -
        (Ap M).eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹| := fun M ↦ by
    rw [hev, hev, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hxn : ‖((b : ℂ))⁻¹‖ = |(b : ℝ)⁻¹| := by rw [hxr, Complex.norm_real, Real.norm_eq_abs]
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  refine irrational_and_exponentLE_of_pade O bot_norm_ge_one hb (ξ := (ξ : ℂ))
    (fun M ↦ (Ap M).map φ) (fun M ↦ (Bp M).map φ) G D E hK hGm
    (fun M ↦ Polynomial.map_dvd φ (hGA M)) (fun M ↦ Polynomial.map_dvd φ (hGB M))
    (fun M ↦ (natDegree_map_le).trans (hdA M)) (fun M ↦ (natDegree_map_le).trans (hdB M))
    (fun M hM ↦ ?_) (fun M hM ↦ ?_) (fun M hM ↦ ?_) hGv hD hE hGd hc0 hβ
    (a₁ := (w : ℂ)) (a₂ := (v : ℂ)) (d₀ := (u : ℂ))
    (Subring.mem_bot.2 ⟨w, rfl⟩) (Subring.mem_bot.2 ⟨v, rfl⟩) (Subring.mem_bot.2 ⟨u, rfl⟩)
    (by exact_mod_cast hv) hu' ?_
  · rw [hev, Complex.norm_real, Real.norm_eq_abs]; exact hBv M hM
  · rw [hL, hxn]; exact hL1 M hM
  · rw [hL, hxn]; exact hL2 M hM
  · have h := congrArg (fun r : ℝ ↦ (r : ℂ)) huv
    push_cast at h
    field_simp
    linear_combination h

end QSeries.Irrationality
