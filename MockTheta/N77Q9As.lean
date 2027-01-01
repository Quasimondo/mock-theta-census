module

public import MockTheta.N77Q9BQ
import Mathlib.Tactic

/-!
# v280 Lemma P387: assembling blocks from pieces

* `n77_q9_LRay`, `n77_q9_RRay`: the descent of a straight left / right half-block of v276
  (`E_L`, `E_R` of `n77_m9_EL`, `n77_m9_ER`), angles in degrees;
* `n77_q9_BentL`: the descent of a one-bend left contour `L₁ ∪ L₂` (v280 Lemma P386 (2)(c));
* `n77_q9_BentR`: the descent of a one-bend right contour `R₁ ∪ R₂` (v280 Lemma P386 (3)(c)),
  with `ψ_L` (the `G` form) on `R₁` and on `R₂` up to `u_c`, and `ψ_R` (the `G₊` form) beyond;
* `n77_q9_chain`: consecutive `ε`-intervals covering a range.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 QSeries.Ball QSeries.Ball.CBall

/-! ### The block predicates -/

/-- A straight left half-block: `E_L(ε/2, γ − ε/2, ρ, c) ≤ −κρ` for `c ≥ c₀`,
`ε ∈ [ε₀°, ε₁°]`, `ρ ≥ 0` (`γ`, `ε₀`, `ε₁` in degrees). -/
def n77_q9_LRay (γ ε0 ε1 c0 κ : ℝ) : Prop :=
  ∀ c ε ρ : ℝ, c0 ≤ c → ε0 * π / 180 ≤ ε → ε ≤ ε1 * π / 180 → 0 ≤ ρ →
    n77_m9_EL (ε / 2) (γ * π / 180 - ε / 2) ρ c ≤ -(κ * ρ)

/-- A straight right half-block: `E_R(ε/2, γ − ε/2, ρ, c) ≤ −κρ` for `c ≥ c₀`. -/
def n77_q9_RRay (γ ε0 ε1 c0 κ : ℝ) : Prop :=
  ∀ c ε ρ : ℝ, c0 ≤ c → ε0 * π / 180 ≤ ε → ε ≤ ε1 * π / 180 → 0 ≤ ρ →
    n77_m9_ER (ε / 2) (γ * π / 180 - ε / 2) ρ c ≤ -(κ * ρ)

/-- `e^{iθ°}`. -/
def n77_q9_eD (θ : ℝ) : ℂ := cexp (((θ * π / 180 : ℝ) : ℂ) * I)

/-- A one-bend left contour `L₁: w = −ρe^{iα₁}` (`0 ≤ ρ ≤ r_c`),
`L₂: w = −r_c e^{iα₁} − ue^{iα₂}` (`u ≥ 0`): `ψ_L ≤ −κ|·|` for `a ≥ a₀`, `ε ∈ [ε₀°, ε₁°]`. -/
def n77_q9_BentL (α1 rc α2 ε0 ε1 a0 κ : ℝ) : Prop :=
  ∀ a ε : ℝ, a0 ≤ a → ε0 * π / 180 ≤ ε → ε ≤ ε1 * π / 180 →
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rc → n77_q9_psiL ε a (-(ρ : ℂ) * n77_q9_eD α1) ≤ -(κ * ρ)) ∧
    (∀ u : ℝ, 0 ≤ u →
      n77_q9_psiL ε a (-(rc : ℂ) * n77_q9_eD α1 - u * n77_q9_eD α2) ≤ -(κ * (u + rc)))

/-- A one-bend right contour `R₁: w = ρe^{i(ε−γ₀)}` (`0 ≤ ρ ≤ r_c`),
`R₂: w = r_c e^{i(ε−γ₀)} + ue^{iψ_R}` (`u ≥ 0`): `ψ_L ≤ −κ|·|` on `R₁` and on `R₂` for
`u ≤ u_c`, `ψ_R ≤ −κ|·|` on `R₂` for `u ≥ u_c`, for `a ≤ a₀`, `ε ∈ [ε₀°, ε₁°]`. -/
def n77_q9_BentR (γ0 rc ψR uc ε0 ε1 a0 κ : ℝ) : Prop :=
  ∀ a ε : ℝ, a ≤ a0 → ε0 * π / 180 ≤ ε → ε ≤ ε1 * π / 180 →
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rc →
      n77_q9_psiL ε a (ρ * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I)) ≤ -(κ * ρ)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ uc → n77_q9_psiL ε a (rc * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) +
      u * n77_q9_eD ψR) ≤ -(κ * (u + rc))) ∧
    (∀ u : ℝ, uc ≤ u → n77_q9_psiR ε a (rc * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) +
      u * n77_q9_eD ψR) ≤ -(κ * (u + rc)))

/-! ### Chains of intervals -/

/-- `l` is a chain of intervals `[N₀, x₁], [x₁, x₂], …, [x_k, N₁]`. -/
def n77_q9_chain : ℤ → List (ℤ × ℤ) → ℤ → Bool
  | _, [], _ => false
  | N0, [x], N1 => decide (x.1 = N0 ∧ x.1 ≤ x.2 ∧ x.2 = N1)
  | N0, x :: y :: t, N1 => decide (x.1 = N0 ∧ x.1 ≤ x.2) && n77_q9_chain x.2 (y :: t) N1

theorem n77_q9_chain_cover : ∀ (l : List (ℤ × ℤ)) (N0 N1 : ℤ), n77_q9_chain N0 l N1 = true →
    ∀ ε : ℝ, π * N0 / n77_q9_De ≤ ε → ε ≤ π * N1 / n77_q9_De →
      ∃ y ∈ l, π * y.1 / n77_q9_De ≤ ε ∧ ε ≤ π * y.2 / n77_q9_De
  | [], _, _, h, _, _, _ => by simp [n77_q9_chain] at h
  | [x], N0, N1, h, ε, h0, h1 => by
      simp only [n77_q9_chain, decide_eq_true_eq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨x, by simp, h0, h1⟩
  | x :: y :: t, N0, N1, h, ε, h0, h1 => by
      simp only [n77_q9_chain, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, -⟩, h⟩ := h
      rcases le_or_gt ε (π * x.2 / n77_q9_De) with hε | hε
      · exact ⟨x, by simp, h0, hε⟩
      · obtain ⟨z, hz, hz1⟩ := n77_q9_chain_cover (y :: t) x.2 N1 h ε hε.le h1
        exact ⟨z, List.mem_cons_of_mem _ hz, hz1⟩

/-! ### From straight half-block checks -/

theorem n77_q9_LRay_of {d : n77_q9_SD} (h : n77_q9_sOK d = true) (hl : d.left = true)
    {γ e0 e1 c0 κ : ℝ} (hγ : (d.g2 : ℝ) = 2 * γ) (he0 : (d.e0 : ℝ) = 2 * e0)
    (he1 : (d.e1 : ℝ) = 2 * e1) (hc : (d.cn : ℝ) / d.cd = c0) (hk : (d.kn : ℝ) / d.kd = κ) :
    n77_q9_LRay γ e0 e1 c0 κ := by
  intro c ε ρ hc0 h0 h1 hρ
  have := n77_q9_sOK_EL h hl (c := c) (ε := ε) (ρ := ρ) (by rw [hc]; exact hc0)
    (by rw [he0]; linarith) (by rw [he1]; linarith) hρ
  rw [hγ, hk] at this
  convert this using 3; ring

theorem n77_q9_RRay_of {d : n77_q9_SD} (h : n77_q9_sOK d = true) (hl : d.left = false)
    {γ e0 e1 c0 κ : ℝ} (hγ : (d.g2 : ℝ) = 2 * γ) (he0 : (d.e0 : ℝ) = 2 * e0)
    (he1 : (d.e1 : ℝ) = 2 * e1) (hc : (d.cn : ℝ) / d.cd = c0) (hk : (d.kn : ℝ) / d.kd = κ) :
    n77_q9_RRay γ e0 e1 c0 κ := by
  intro c ε ρ hc0 h0 h1 hρ
  have := n77_q9_sOK_ER h hl (c := c) (ε := ε) (ρ := ρ) (by rw [hc]; exact hc0)
    (by rw [he0]; linarith) (by rw [he1]; linarith) hρ
  rw [hγ, hk] at this
  convert this using 3; ring

/-! ### From bent pieces -/

lemma n77_q9_Ag_true {g : ℤ} {α : ℝ} (h : (g : ℝ) = -2 * α) :
    n77_q9_Ag true g = -n77_q9_eD α := by
  unfold n77_q9_Ag n77_q9_eD
  rw [h]; simp only [↓reduceIte]; push_cast; ring_nf

lemma n77_q9_Ag_false {g : ℤ} {γ : ℝ} (h : (g : ℝ) = 2 * γ) :
    n77_q9_Ag false g = cexp (-(((γ * π / 180 : ℝ) : ℂ) * I)) := by
  unfold n77_q9_Ag
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; congr 3; push_cast; ring

lemma n77_q9_psiL_a (ε a a0 : ℝ) (w : ℂ) :
    n77_q9_psiL ε a w = n77_q9_psiL ε a0 w + 2 * π * (a - a0) * (w * cexp (-((ε : ℂ) * I))).re := by
  unfold n77_q9_psiL; ring

lemma n77_q9_psiR_a (ε a a0 : ℝ) (w : ℂ) :
    n77_q9_psiR ε a w = n77_q9_psiR ε a0 w + 2 * π * (a - a0) * (w * cexp (-((ε : ℂ) * I))).re := by
  unfold n77_q9_psiR; ring

lemma n77_q9_re_eD_mul (θ ε : ℝ) :
    (n77_q9_eD θ * cexp (-((ε : ℂ) * I))).re = Real.cos (θ * π / 180 - ε) := by
  unfold n77_q9_eD
  rw [← Complex.exp_add, show ((θ * π / 180 : ℝ) : ℂ) * I + -((ε : ℂ) * I) =
    ((θ * π / 180 - ε : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

lemma n77_q9_cos_nonneg_deg {x y ε : ℝ} (h0 : x * π / 180 ≤ ε) (h1 : ε ≤ y * π / 180)
    {θ : ℝ} (hx : -90 ≤ x - θ) (hy : y - θ ≤ 90) : 0 ≤ Real.cos (θ * π / 180 - ε) := by
  have hpi := Real.pi_pos
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith

/-- **A one-bend left block from its pieces.** -/
theorem n77_q9_BentL_of (L1 : List n77_q9_RD) (L2 : List n77_q9_TD)
    {N0 N1 g1 gA an ad kn kd r : ℤ}
    (h1 : ∀ p ∈ L1, n77_q9_rOK p = true) (h2 : ∀ p ∈ L2, n77_q9_tOK p = true)
    (hc1 : n77_q9_chain N0 (L1.map fun p ↦ (p.n0, p.n1)) N1 = true)
    (hc2 : n77_q9_chain N0 (L2.map fun p ↦ (p.n0, p.n1)) N1 = true)
    (hp1 : ∀ p ∈ L1, p.neg = true ∧ p.g = g1 ∧ p.ka = false ∧ p.gl = true ∧ p.an = an ∧
      p.ad = ad ∧ p.kn = kn ∧ p.kd = kd ∧ p.r1 = r)
    (hp2 : ∀ p ∈ L2, p.negA = true ∧ p.gA = gA ∧ p.negB = true ∧ p.gB = g1 ∧ p.kb = false ∧
      p.gl = true ∧ p.tail = true ∧ p.p0 = 0 ∧ p.off = r ∧ p.an = an ∧ p.ad = ad ∧ p.kn = kn ∧
      p.kd = kd)
    {α1 rc α2 ε0 ε1 a0 κ : ℝ} (hα1 : (g1 : ℝ) = -2 * α1) (hα2 : (gA : ℝ) = -2 * α2)
    (hrc : (r : ℝ) / n77_q9_Dp = rc) (he0 : (N0 : ℝ) = 8192 * ε0) (he1 : (N1 : ℝ) = 8192 * ε1)
    (ha : (an : ℝ) / ad = a0) (hk : (kn : ℝ) / kd = κ) (hr0 : 0 ≤ r)
    (hm1 : -90 ≤ ε0 - α1) (hm2 : ε1 - α1 ≤ 90) (hm3 : -90 ≤ ε0 - α2) (hm4 : ε1 - α2 ≤ 90) :
    n77_q9_BentL α1 rc α2 ε0 ε1 a0 κ := by
  intro a ε ha0 hε0 hε1
  have hDe : (n77_q9_De : ℝ) = 180 * 8192 := by norm_num [n77_q9_De]
  have hN0 : π * N0 / n77_q9_De ≤ ε := by rw [he0, hDe]; convert hε0 using 1; ring
  have hN1 : ε ≤ π * N1 / n77_q9_De := by rw [he1, hDe]; convert hε1 using 1; ring
  have hc1' := n77_q9_cos_nonneg_deg hε0 hε1 hm1 hm2
  have hc2' := n77_q9_cos_nonneg_deg hε0 hε1 hm3 hm4
  have hpi := Real.pi_pos
  constructor
  · intro ρ hρ hρ1
    obtain ⟨y, hy, hy0, hy1⟩ := n77_q9_chain_cover _ _ _ hc1 ε hN0 hN1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hneg, hg, hka, hgl, han, had, hkn, hkd, hr1⟩ := hp1 p hp
    have := n77_q9_rOK_f (h1 p hp) hy0 hy1 hρ (by rw [hr1, hrc]; exact hρ1)
    rw [hneg, hg, hka, hgl, han, had, hkn, hkd] at this
    simp only [n77_q9_qE, n77_q9_σE, ↓reduceIte, Bool.false_eq_true] at this
    rw [n77_q9_f_GL, ha, hk, n77_q9_Ag_true hα1] at this
    have hW : n77_q9_Wf (-n77_q9_eD α1) 0 0 0 ε ρ = -(ρ : ℂ) * n77_q9_eD α1 := by
      simp [n77_q9_Wf]
    rw [hW] at this
    rw [n77_q9_psiL_a ε a a0]
    have hre : ((-(ρ : ℂ) * n77_q9_eD α1) * cexp (-((ε : ℂ) * I))).re =
        -(ρ * Real.cos (α1 * π / 180 - ε)) := by
      rw [neg_mul, neg_mul, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul, n77_q9_re_eD_mul]
    rw [hre]
    have : 0 ≤ 2 * π * (a - a0) * (ρ * Real.cos (α1 * π / 180 - ε)) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hpi.le)
        (sub_nonneg.2 ha0)) (mul_nonneg hρ hc1')
      linarith
    nlinarith
  · intro u hu
    obtain ⟨y, hy, hy0, hy1⟩ := n77_q9_chain_cover _ _ _ hc2 ε hN0 hN1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hnA, hgA, hnB, hgB, hkb, hgl, htl, hp0, hoff, han, had, hkn, hkd⟩ := hp2 p hp
    have := n77_q9_tOK_f (h2 p hp) hy0 hy1 (u := u) (by rw [hp0]; simpa using hu) (Or.inr htl)
    rw [hnA, hgA, hnB, hgB, hkb, hgl, han, had, hkn, hkd, hoff] at this
    simp only [n77_q9_qE, n77_q9_σE, ↓reduceIte, Bool.false_eq_true] at this
    rw [n77_q9_f_GL, ha, hk, n77_q9_Ag_true hα1, n77_q9_Ag_true hα2, hrc] at this
    have hW : n77_q9_Wf (-n77_q9_eD α2) ((rc : ℂ) * -n77_q9_eD α1) 0 0 ε u =
        -(rc : ℂ) * n77_q9_eD α1 - u * n77_q9_eD α2 := by
      simp [n77_q9_Wf]; ring
    rw [hW] at this
    rw [n77_q9_psiL_a ε a a0]
    have hre : ((-(rc : ℂ) * n77_q9_eD α1 - u * n77_q9_eD α2) * cexp (-((ε : ℂ) * I))).re =
        -(rc * Real.cos (α1 * π / 180 - ε)) - u * Real.cos (α2 * π / 180 - ε) := by
      rw [sub_mul, Complex.sub_re, neg_mul, neg_mul, Complex.neg_re, mul_assoc, mul_assoc,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, n77_q9_re_eD_mul, n77_q9_re_eD_mul]
    rw [hre]
    have hrc0 : 0 ≤ rc := by
      rw [← hrc]; have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
      exact div_nonneg this (by norm_num [n77_q9_Dp])
    have : 0 ≤ 2 * π * (a - a0) * (rc * Real.cos (α1 * π / 180 - ε) +
        u * Real.cos (α2 * π / 180 - ε)) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi.le) (sub_nonneg.2 ha0))
      exact add_nonneg (mul_nonneg hrc0 hc1') (mul_nonneg hu hc2')
    nlinarith

lemma n77_q9_Ag_false_eD {g : ℤ} {ψ : ℝ} (h : (g : ℝ) = -2 * ψ) :
    n77_q9_Ag false g = n77_q9_eD ψ := by
  unfold n77_q9_Ag n77_q9_eD
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; congr 1; push_cast; ring

lemma n77_q9_f_toL {gl : Bool} {a κ off : ℝ} {A B : ℂ} {ka kb ε p : ℝ}
    (h : n77_q9_f (n77_q9_qE gl) (n77_q9_σE gl) a κ off A B ka kb ε p ≤ 0)
    (hs : |(n77_q9_Wf A B ka kb ε p).im| < π) :
    n77_q9_psiL ε a (n77_q9_Wf A B ka kb ε p) ≤ -(κ * (p + off)) := by
  cases gl
  · simp only [n77_q9_qE, n77_q9_σE, Bool.false_eq_true, ↓reduceIte] at h
    rw [← n77_q9_f_GL_GR hs, n77_q9_f_GL] at h; linarith
  · simp only [n77_q9_qE, n77_q9_σE, ↓reduceIte] at h
    rw [n77_q9_f_GL] at h; linarith

lemma n77_q9_Wf_R1 {g0 : ℤ} {γ0 : ℝ} (hg : (g0 : ℝ) = 2 * γ0) (ε ρ : ℝ) :
    n77_q9_Wf (n77_q9_Ag false g0) 0 (if true then 1 else 0) 0 ε ρ =
      ρ * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) := by
  unfold n77_q9_Wf
  rw [n77_q9_Ag_false hg]
  simp only [↓reduceIte, zero_mul, add_zero, Complex.ofReal_one, one_mul, mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n77_q9_Wf_R2 {g0 gA r : ℤ} {γ0 ψR rc : ℝ} (hg : (g0 : ℝ) = 2 * γ0)
    (hA : (gA : ℝ) = -2 * ψR) (hrc : (r : ℝ) / n77_q9_Dp = rc) (ε u : ℝ) :
    n77_q9_Wf (n77_q9_Ag false gA) ((((r : ℝ) / n77_q9_Dp : ℝ) : ℂ) * n77_q9_Ag false g0) 0
      1 ε u =
      rc * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) + u * n77_q9_eD ψR := by
  unfold n77_q9_Wf
  rw [n77_q9_Ag_false hg, n77_q9_Ag_false_eD hA, hrc]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_one, one_mul, mul_assoc, ← Complex.exp_add]
  rw [add_comm]; congr 3; push_cast; ring

lemma n77_q9_re_R (γ0 ε : ℝ) :
    (cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) * cexp (-((ε : ℂ) * I))).re =
      Real.cos (γ0 * π / 180) := by
  rw [← Complex.exp_add, show ((ε - γ0 * π / 180 : ℝ) : ℂ) * I + -((ε : ℂ) * I) =
    ((-(γ0 * π / 180) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- **A one-bend right block from its pieces.** -/
theorem n77_q9_BentR_of (L1 : List n77_q9_RD) (L2 L3 : List n77_q9_TD)
    {N0 N1 g0 gA an ad kn kd r uc : ℤ}
    (h1 : ∀ p ∈ L1, n77_q9_rOK p = true) (h2 : ∀ p ∈ L2, n77_q9_tOK p = true)
    (h3 : ∀ p ∈ L3, n77_q9_tOK p = true)
    (hc1 : n77_q9_chain N0 (L1.map fun p ↦ (p.n0, p.n1)) N1 = true)
    (hc2 : n77_q9_chain N0 (L2.map fun p ↦ (p.n0, p.n1)) N1 = true)
    (hc3 : n77_q9_chain N0 (L3.map fun p ↦ (p.n0, p.n1)) N1 = true)
    (hp1 : ∀ p ∈ L1, p.neg = false ∧ p.g = g0 ∧ p.ka = true ∧ p.an = an ∧
      p.ad = ad ∧ p.kn = kn ∧ p.kd = kd ∧ p.r1 = r)
    (hp2 : ∀ p ∈ L2, p.negA = false ∧ p.gA = gA ∧ p.negB = false ∧ p.gB = g0 ∧ p.kb = true ∧
      p.gl = true ∧ p.p0 = 0 ∧ p.p1 = uc ∧ p.off = r ∧ p.an = an ∧ p.ad = ad ∧ p.kn = kn ∧
      p.kd = kd)
    (hp3 : ∀ p ∈ L3, p.negA = false ∧ p.gA = gA ∧ p.negB = false ∧ p.gB = g0 ∧ p.kb = true ∧
      p.gl = false ∧ p.tail = true ∧ p.p0 = uc ∧ p.off = r ∧ p.an = an ∧ p.ad = ad ∧
      p.kn = kn ∧ p.kd = kd)
    {γ0 rc ψR ucr ε0 ε1 a0 κ : ℝ} (hg0 : (g0 : ℝ) = 2 * γ0) (hgA : (gA : ℝ) = -2 * ψR)
    (hrc : (r : ℝ) / n77_q9_Dp = rc) (huc : (uc : ℝ) / n77_q9_Dp = ucr)
    (he0 : (N0 : ℝ) = 8192 * ε0) (he1 : (N1 : ℝ) = 8192 * ε1)
    (ha : (an : ℝ) / ad = a0) (hk : (kn : ℝ) / kd = κ) (hr0 : 0 ≤ r) (hr1 : rc < 3)
    (hγ1 : -90 ≤ γ0) (hγ2 : γ0 ≤ 90) (hm3 : -90 ≤ ε0 - ψR) (hm4 : ε1 - ψR ≤ 90) :
    n77_q9_BentR γ0 rc ψR ucr ε0 ε1 a0 κ := by
  intro a ε ha0 hε0 hε1
  have hDe : (n77_q9_De : ℝ) = 180 * 8192 := by norm_num [n77_q9_De]
  have hN0 : π * N0 / n77_q9_De ≤ ε := by rw [he0, hDe]; convert hε0 using 1; ring
  have hN1 : ε ≤ π * N1 / n77_q9_De := by rw [he1, hDe]; convert hε1 using 1; ring
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hcγ : 0 ≤ Real.cos (γ0 * π / 180) := by
    apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith
  have hc2' : 0 ≤ Real.cos (ψR * π / 180 - ε) := n77_q9_cos_nonneg_deg hε0 hε1 hm3 hm4
  have hrc0 : 0 ≤ rc := by
    rw [← hrc]; have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    exact div_nonneg this (by norm_num [n77_q9_Dp])
  have hW2re : ∀ u : ℝ, 0 ≤ u →
      0 ≤ ((rc * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) + u * n77_q9_eD ψR) *
        cexp (-((ε : ℂ) * I))).re := by
    intro u hu
    rw [add_mul, Complex.add_re, mul_assoc, mul_assoc, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, n77_q9_re_R, n77_q9_re_eD_mul]
    exact add_nonneg (mul_nonneg hrc0 hcγ) (mul_nonneg hu hc2')
  have hsh : ∀ x y : ℝ, 0 ≤ y → 0 ≤ 2 * π * (a0 - a) * y := fun x y hy ↦
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ha0)) hy
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ hρ1
    obtain ⟨y, hy, hy0, hy1⟩ := n77_q9_chain_cover _ _ _ hc1 ε hN0 hN1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hneg, hg, hka, han, had, hkn, hkd, hr1'⟩ := hp1 p hp
    have := n77_q9_rOK_f (h1 p hp) hy0 hy1 hρ (by rw [hr1', hrc]; exact hρ1)
    rw [hneg, hg, hka, han, had, hkn, hkd] at this
    have hs : |(n77_q9_Wf (n77_q9_Ag false g0) 0 (if true then 1 else 0) 0 ε ρ).im| < π := by
      rw [n77_q9_Wf_R1 hg0]
      refine (Complex.abs_im_le_norm _).trans_lt ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hρ]
      linarith
    have := n77_q9_f_toL this hs
    rw [n77_q9_Wf_R1 hg0, ha, hk] at this
    rw [n77_q9_psiL_a ε a a0]
    have hre : ((ρ : ℂ) * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) * cexp (-((ε : ℂ) * I))).re =
        ρ * Real.cos (γ0 * π / 180) := by
      rw [mul_assoc, Complex.re_ofReal_mul, n77_q9_re_R]
    rw [hre]
    have := hsh 0 _ (mul_nonneg hρ hcγ)
    nlinarith
  · intro u hu hu1
    obtain ⟨y, hy, hy0, hy1⟩ := n77_q9_chain_cover _ _ _ hc2 ε hN0 hN1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hnA, hgA', hnB, hgB, hkb, hgl, hp0, hp1', hoff, han, had, hkn, hkd⟩ := hp2 p hp
    have := n77_q9_tOK_f (h2 p hp) hy0 hy1 (u := u) (by rw [hp0]; simpa using hu)
      (Or.inl (by rw [hp1', huc]; exact hu1))
    rw [hnA, hgA', hnB, hgB, hkb, hgl, han, had, hkn, hkd, hoff] at this
    simp only [n77_q9_qE, n77_q9_σE, ↓reduceIte] at this
    rw [n77_q9_f_GL, n77_q9_Wf_R2 hg0 hgA hrc, ha, hk, hrc] at this
    rw [n77_q9_psiL_a ε a a0]
    have := hsh 0 _ (hW2re u hu)
    nlinarith
  · intro u hu
    have hu0 : 0 ≤ u := by
      have : (0 : ℝ) ≤ ucr := by
        obtain ⟨y, hy, -⟩ := n77_q9_chain_cover _ _ _ hc3 ε hN0 hN1
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        obtain ⟨-, -, -, -, -, -, -, hp0, -⟩ := hp3 p hp
        have h3p := h3 p hp
        unfold n77_q9_tOK at h3p
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3p
        obtain ⟨⟨⟨-, hI⟩, -⟩, -⟩ := h3p
        obtain ⟨-, -, hp00, -⟩ := hI
        rw [← huc, ← hp0]; have : (0 : ℝ) ≤ p.p0 := by exact_mod_cast hp00
        exact div_nonneg this (by norm_num [n77_q9_Dp])
      linarith
    obtain ⟨y, hy, hy0, hy1⟩ := n77_q9_chain_cover _ _ _ hc3 ε hN0 hN1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hnA, hgA', hnB, hgB, hkb, hgl, htl, hp0, hoff, han, had, hkn, hkd⟩ := hp3 p hp
    have := n77_q9_tOK_f (h3 p hp) hy0 hy1 (u := u) (by rw [hp0, huc]; exact hu) (Or.inr htl)
    rw [hnA, hgA', hnB, hgB, hkb, hgl, han, had, hkn, hkd, hoff] at this
    simp only [n77_q9_qE, n77_q9_σE, Bool.false_eq_true, ↓reduceIte] at this
    rw [n77_q9_f_GR, n77_q9_Wf_R2 hg0 hgA hrc, ha, hk, hrc] at this
    rw [n77_q9_psiR_a ε a a0]
    have := hsh 0 _ (hW2re u hu0)
    nlinarith

end MockTheta.N77
