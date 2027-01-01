module

public import MockTheta.V92CT
public import QSeries.Analytic.QPochhammerZeros
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-!
# v92 Theorem 96 (d): `F` is meromorphic on `ℂ ∖ {0}`

`F = G/P` with `P(x) = (1/x;q)∞(xq;q)∞`. `P` vanishes exactly at `x = qⁱ` (`i ≥ 0`) and
`x = q^{−i−1}`, and these zeros are simple (`QSeries.Analytic.deriv_qPochhammerInf_ne_zero`).
So `G/P` is meromorphic on `ℂ ∖ {0}`, has at most simple poles, at `q^{±i}`, `i ≥ 1`, and a
removable singularity at `x = 1` (where `G(1) = 0`); it agrees with `F` on the annulus minus `1`.
-/

@[expose] public section

namespace MockTheta.V92C

open QSeries.Analytic Finset Filter Topology Set

variable {q : ℂ}

/-- The continuation `G/P` of `F` to `ℂ ∖ {0}`. -/
noncomputable def cFm (q : ℂ) : ℂ → ℂ := cG q / cP q

lemma cP_eq_zero_iff (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    cP q x = 0 ↔ (∃ i : ℕ, x = q ^ i) ∨ ∃ i : ℕ, x = (q ^ (i + 1))⁻¹ := by
  rw [cP, mul_eq_zero, qPochhammerInf_eq_zero_iff _ hq, qPochhammerInf_eq_zero_iff _ hq]
  refine or_congr (exists_congr fun i ↦ ?_) (exists_congr fun i ↦ ?_)
  · constructor
    · intro h; field_simp at h; exact h.symm
    · intro h; rw [h]; exact inv_mul_cancel₀ (h ▸ hx)
  · constructor
    · intro h
      exact eq_inv_of_mul_eq_one_left (by rw [pow_succ']; linear_combination h)
    · intro h
      have hq0 : q ≠ 0 := by rintro rfl; exact hx (by simpa using h)
      rw [h, mul_assoc, ← pow_succ', inv_mul_cancel₀ (pow_ne_zero _ hq0)]

lemma differentiableAt_qinf (hq : ‖q‖ < 1) (z : ℂ) :
    DifferentiableAt ℂ (fun a ↦ qPochhammerInf a q) z :=
  (differentiable_qPochhammerInf hq).differentiableAt

/-- The zeros of `P` are simple. -/
lemma deriv_cP_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {c : ℂ} (hc : c ≠ 0) (hP : cP q c = 0) :
    deriv (cP q) c ≠ 0 := by
  have hr := norm_pos_iff.mpr hq0
  have hA : HasDerivAt (fun x : ℂ ↦ qPochhammerInf x⁻¹ q)
      (deriv (fun a ↦ qPochhammerInf a q) c⁻¹ * (-(c ^ 2)⁻¹)) c :=
    (differentiableAt_qinf hq c⁻¹).hasDerivAt.comp c (hasDerivAt_inv hc)
  have hB : HasDerivAt (fun x : ℂ ↦ qPochhammerInf (x * q) q)
      (deriv (fun a ↦ qPochhammerInf a q) (c * q) * q) c :=
    (differentiableAt_qinf hq (c * q)).hasDerivAt.comp (h := fun x : ℂ ↦ x * q) c
      (hasDerivAt_mul_const (x := c) q)
  have hd : HasDerivAt (fun x ↦ qPochhammerInf x⁻¹ q * qPochhammerInf (x * q) q) _ c :=
    hA.mul hB
  have e : cP q = fun x ↦ qPochhammerInf x⁻¹ q * qPochhammerInf (x * q) q := rfl
  rw [e, hd.deriv]
  rcases (cP_eq_zero_iff hq hc).mp hP with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have h0 : qPochhammerInf (q ^ i)⁻¹ q = 0 := inf_Qneg hq0 hq i
    rw [h0, zero_mul, add_zero]
    refine mul_ne_zero (mul_ne_zero (deriv_qPochhammerInf_ne_zero hq0 hq i)
      (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hc)))) (qinf_ne hq ?_)
    rw [← pow_succ, norm_pow]; exact pow_lt_one₀ hr.le hq (Nat.succ_ne_zero i)
  · have e2 : (q ^ (i + 1))⁻¹ * q = (q ^ i)⁻¹ := by rw [pow_succ]; field_simp
    rw [e2, inf_Qneg hq0 hq i, mul_zero, zero_add, inv_inv]
    refine mul_ne_zero (qinf_ne hq ?_) (mul_ne_zero (deriv_qPochhammerInf_ne_zero hq0 hq i)
      hq0)
    rw [norm_pow]; exact pow_lt_one₀ hr.le hq (Nat.succ_ne_zero i)

lemma ne_mem_nhds {x : ℂ} (hx : x ≠ 0) : {y : ℂ | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx

lemma analyticAt_cG (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) : AnalyticAt ℂ (cG q) x :=
  (differentiableOn_cG_ne hq0 hq).analyticAt (ne_mem_nhds hx)

lemma analyticAt_cP (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) : AnalyticAt ℂ (cP q) x :=
  (differentiableOn_cP hq).analyticAt (ne_mem_nhds hx)

/-- At a zero `c` of `P`: `G/P = h/(x − c)` with `h` analytic at `c`. -/
lemma cFm_simple (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {c : ℂ} (hc : c ≠ 0) (hP : cP q c = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ y, cFm q y = h y / (y - c) := by
  set S := dslope (cP q) c
  have hS : AnalyticAt ℂ S c :=
    ((Complex.differentiableOn_dslope (ne_mem_nhds hc)).mpr
      (differentiableOn_cP hq)).analyticAt (ne_mem_nhds hc)
  have hSc : S c ≠ 0 := by
    change dslope (cP q) c c ≠ 0; rw [dslope_same]; exact deriv_cP_ne_zero hq0 hq hc hP
  have hPS : ∀ y, cP q y = (y - c) * S y := fun y ↦ by
    have := sub_smul_dslope (cP q) c y
    rw [hP, sub_zero, smul_eq_mul] at this
    exact this.symm
  refine ⟨cG q / S, (analyticAt_cG hq0 hq hc).div hS hSc, fun y ↦ ?_⟩
  simp only [cFm, Pi.div_apply, hPS]
  rw [mul_comm, div_mul_eq_div_div]

/-- At `x = 1`, where `G(1) = 0`, the singularity of `G/P` is removable. -/
lemma cFm_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧ ∀ y, y ≠ 1 → cFm q y = h y := by
  have hP : cP q 1 = 0 := by simp [cP, qPochhammerInf_one hq]
  obtain ⟨h, hh, he⟩ := cFm_simple hq0 hq one_ne_zero hP
  set G1 := dslope (cG q) 1
  have hG1 : AnalyticAt ℂ G1 1 :=
    ((Complex.differentiableOn_dslope (ne_mem_nhds one_ne_zero)).mpr
      (differentiableOn_cG_ne hq0 hq)).analyticAt (ne_mem_nhds one_ne_zero)
  have hG : ∀ y, cG q y = (y - 1) * G1 y := fun y ↦ by
    have := sub_smul_dslope (cG q) 1 y
    rw [cG_one, sub_zero, smul_eq_mul] at this
    exact this.symm
  -- `h = G/S` with `S = dslope P 1`; so `h = (x − 1)·G1/S`
  set S := dslope (cP q) 1
  have hS : AnalyticAt ℂ S 1 :=
    ((Complex.differentiableOn_dslope (ne_mem_nhds one_ne_zero)).mpr
      (differentiableOn_cP hq)).analyticAt (ne_mem_nhds one_ne_zero)
  have hSc : S 1 ≠ 0 := by
    change dslope (cP q) 1 1 ≠ 0; rw [dslope_same]
    exact deriv_cP_ne_zero hq0 hq one_ne_zero hP
  have hPS : ∀ y, cP q y = (y - 1) * S y := fun y ↦ by
    have := sub_smul_dslope (cP q) 1 y
    rw [hP, sub_zero, smul_eq_mul] at this
    exact this.symm
  refine ⟨G1 / S, hG1.div hS hSc, fun y hy ↦ ?_⟩
  have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  simp only [cFm, Pi.div_apply, hPS, hG]
  rw [mul_div_mul_left _ _ hy1]

/-- On the annulus, away from `x = 1`, `G/P = F`. -/
lemma cFm_eq_cF (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ∈ annulusQ q) (hx1 : x ≠ 1) :
    cFm q x = cF q x := by
  have hr := norm_pos_iff.mpr hq0
  have hx0 := mem_annulus_ne hx
  have hP : cP q x ≠ 0 := by
    intro h
    rcases (cP_eq_zero_iff hq hx0).mp h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hx1 (pow_zero q)
      · have := hx.1
        rw [norm_pow] at this
        exact this.not_ge (pow_le_of_le_one hr.le hq.le hi.ne')
    · have := hx.2
      rw [norm_inv, norm_pow] at this
      have h2 : ‖q‖ ^ (i + 1) ≤ ‖q‖ := pow_le_of_le_one hr.le hq.le (Nat.succ_ne_zero i)
      exact this.not_ge (inv_anti₀ (by positivity) h2)
  have hG : cG q x = cP q x * cF q x := (cFtl_eq_cG hq0 hq hx).symm
  simp only [cFm, Pi.div_apply, hG]
  field_simp

/-- `G/P` is meromorphic on `ℂ ∖ {0}`. -/
lemma meromorphicOn_cFm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : MeromorphicOn (cFm q) {x | x ≠ 0} :=
  fun _ hx ↦ (analyticAt_cG hq0 hq hx).meromorphicAt.div (analyticAt_cP hq hx).meromorphicAt

/-- Away from `q^{±i}`, `i ≥ 1`, `G/P` has no pole. -/
lemma cFm_removable (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hpole : ∀ i : ℕ, 1 ≤ i → x ≠ q ^ i ∧ x ≠ (q ^ i)⁻¹) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧ ∀ y, y ≠ x → cFm q y = h y := by
  by_cases hP : cP q x = 0
  · rcases (cP_eq_zero_iff hq hx).mp hP with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [pow_zero]; exact cFm_one hq0 hq
      · exact absurd rfl (hpole i hi).1
    · exact absurd rfl (hpole (i + 1) (by omega)).2
  · exact ⟨cFm q, (analyticAt_cG hq0 hq hx).div (analyticAt_cP hq hx) hP, fun _ _ ↦ rfl⟩

/-- At `q^{±i}`, `i ≥ 1`, `G/P` has at most a simple pole. -/
lemma cFm_pole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {i : ℕ} (hi : 1 ≤ i) {c : ℂ}
    (hc : c = q ^ i ∨ c = (q ^ i)⁻¹) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ y, cFm q y = h y / (y - c) := by
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> simp [hq0]
  refine cFm_simple hq0 hq hc0 ((cP_eq_zero_iff hq hc0).mpr ?_)
  rcases hc with rfl | rfl
  · exact Or.inl ⟨i, rfl⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact Or.inr ⟨j, rfl⟩

/-! ### Theorem 96 (a) over `ℂ`: the constant term -/

/-- `𝔇 = (q)∞·Σ_{a≥1} q^{a²}/(q)_{2a−1}`. -/
noncomputable def cD (q : ℂ) : ℂ := cE q * ∑' a : ℕ, cg q (a, a)

lemma cF_const (hq : ‖q‖ < 1) (x : ℂ) : ∑' a : ℕ, cFt q x (a, a) = cD q := by
  rw [cD, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  rw [cFt_eq hq, sub_self, zpow_zero, one_mul]

/-! ### The tagged statements -/

/-- **Theorem 96 (d)** (v92): `F` is meromorphic on `ℂ ∖ {0}` with at most simple poles at
`x = q^{±i}`, `i ≥ 1`; `F̃(qⁱ) = (−1)ⁱq^{i(i−1)/2}(q)∞²·H_{i−1}` for `i ≥ 1`; and
`𝔐 = F̃′(1)/(q)∞² = (q)∞⁻²·Σ_{k≥0}(2k+1)f_k`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; the continuation of `F` to `ℂ ∖ {0}` is `cFm = G/P` with
`P(x) = (1/x;q)∞(xq;q)∞`, equal to `F` on the annulus minus `x = 1` (at `x = 1` both `G` and
`P` vanish and the singularity is removable); "no pole at `x`" is: `cFm` agrees off `x` with a
function analytic at `x`; "at most a simple pole at `c`" is: `cFm(y) = h(y)/(y − c)` with `h`
analytic at `c`; `F̃(qⁱ)` is the value of the continuation `G` of `F̃` (`theorem96_c`); `i`
written `i + 1`; `F̃′(1) = (q)∞²𝔐` as `HasDerivAt`.
[formalises: v92 Theorem 96 (d)] -/
theorem theorem96_d_whole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    MeromorphicOn (cFm q) {x | x ≠ 0} ∧
    (∀ x ∈ annulusQ q, x ≠ 1 → cFm q x = cF q x) ∧
    (∀ x : ℂ, x ≠ 0 → (∀ i : ℕ, 1 ≤ i → x ≠ q ^ i ∧ x ≠ (q ^ i)⁻¹) →
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧ ∀ y, y ≠ x → cFm q y = h y) ∧
    (∀ i : ℕ, 1 ≤ i → ∀ c : ℂ, c = q ^ i ∨ c = (q ^ i)⁻¹ →
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ y, cFm q y = h y / (y - c)) ∧
    (∀ i : ℕ, cG q (q ^ (i + 1)) = (-1) ^ (i + 1) * q ^ ((i + 1).choose 2) * cE q ^ 2 * cH q i) ∧
    HasDerivAt (cFtl q) (cE q ^ 2 * cM q) 1 ∧
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) * cfk q k) (cE q ^ 2 * cM q) :=
  ⟨meromorphicOn_cFm hq0 hq, fun _ hx hx1 ↦ cFm_eq_cF hq0 hq hx hx1,
    fun _ hx hp ↦ cFm_removable hq0 hq hx hp, fun _ hi _ hc ↦ cFm_pole hq0 hq hi hc,
    (theorem96_d hq0 hq).1, (theorem96_d hq0 hq).2.1, (theorem96_d hq0 hq).2.2⟩

/-- **Theorem 96** (v92), over `ℂ`: (a) on the annulus `|q| < |x| < |q|⁻¹` the series `F(x)`
converges absolutely, `F(1/x) = F(x)`, `F(1) = 𝔐`, and the constant term of `F` is `𝔇`;
(b) for `1 < |x| < |q|⁻¹`, `F(xq) = q·x²·F(x) + q·x·(q)∞·[1/(1/x;q)∞ − 1/(xq;q)∞]`;
(c) as in `theorem96_c`; (d) as in `theorem96_d_whole`.

Scope: `q ∈ ℂ`, `0 < |q| < 1` (the text's `Q`); `F` is `cF`, `𝔐` is `cM`, `𝔇` is `cD`; the
constant term of `F` is the sum of its diagonal terms `a = b`, where `x^{a−b} = 1`; for (c) and
(d) see the Scope lines of `theorem96_c` and `theorem96_d_whole`.
[formalises: v92 Theorem 96] -/
theorem theorem96 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ((∀ x ∈ annulusQ q, Summable (fun p ↦ ‖cFt q x p‖) ∧ cF q x⁻¹ = cF q x ∧
        ∑' a : ℕ, cFt q x (a, a) = cD q) ∧ cF q 1 = cM q) ∧
    (∀ x : ℂ, 1 < ‖x‖ → ‖x‖ < ‖q‖⁻¹ → cF q (x * q) = q * x ^ 2 * cF q x +
      q * x * cE q * ((qPochhammerInf x⁻¹ q)⁻¹ - (qPochhammerInf (x * q) q)⁻¹)) ∧
    (DifferentiableOn ℂ (cG q) {x | x ≠ 0} ∧ EqOn (cFtl q) (cG q) (annulusQ q) ∧
      (∀ x : ℂ, x ≠ 0 → HasSum (cGk q x) (cG q x)) ∧
      (∀ x : ℂ, x ≠ 0 →
        cG q (x * q) + x * cG q x = cE q * (qPochhammerInf x⁻¹ q - qPochhammerInf (x * q) q)) ∧
      (∀ x : ℂ, x ≠ 0 → cG q x⁻¹ = -x * cG q x)) ∧
    (MeromorphicOn (cFm q) {x | x ≠ 0} ∧
      (∀ x ∈ annulusQ q, x ≠ 1 → cFm q x = cF q x) ∧
      (∀ x : ℂ, x ≠ 0 → (∀ i : ℕ, 1 ≤ i → x ≠ q ^ i ∧ x ≠ (q ^ i)⁻¹) →
        ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧ ∀ y, y ≠ x → cFm q y = h y) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ c : ℂ, c = q ^ i ∨ c = (q ^ i)⁻¹ →
        ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ y, cFm q y = h y / (y - c)) ∧
      (∀ i : ℕ,
        cG q (q ^ (i + 1)) = (-1) ^ (i + 1) * q ^ ((i + 1).choose 2) * cE q ^ 2 * cH q i) ∧
      HasDerivAt (cFtl q) (cE q ^ 2 * cM q) 1 ∧
      HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) * cfk q k) (cE q ^ 2 * cM q)) :=
  ⟨⟨fun _ hx ↦ ⟨(summable_cFt hq0 hq hx).norm, cF_inv _, cF_const hq _⟩, cF_one hq⟩,
    fun _ h1 h2 ↦ cF_fe hq0 hq h1 h2, theorem96_c hq0 hq, theorem96_d_whole hq0 hq⟩

end MockTheta.V92C
