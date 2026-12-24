module

public import MockTheta.N34LRes
public import QSeries.Analytic.LineHolo
import Mathlib.Tactic

/-!
# v35 Proposition M (i): meromorphic continuation of `𝒥` in `(a, κ)` for `Im x > 0`

For `Im x > 0`, `κ = c₀ + x/2` and `a ∈ ℂ`:

* `n34_mc_G x k δ h₀ a c₀ = ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n` along an admissible line `(δ, h₀)`
  (the sum is `−Σ_{k≤n<0} t_n` for `k < 0`, `n34_mc_tsum`);
* `n34_mc_cJ x a c₀`: this value for some admissible `(k, δ, h₀)` (one exists by Lemma L);
* `n34_mc_G_eq`: off `P = {(m + ½)x + n + ½ : m, n ≥ 0}` the value does not depend on the
  choice; `n34_mc_cJ_holo`: `𝒥` is holomorphic on `ℂ × (ℂ \ P)` (in `(a, c₀)`);
  `n34_mc_mero`: `(pw̃; p²)_∞·𝒥` extends to an entire function of `(a, c₀)`.

The values at points where `(pw̃; p²)_∞ = 0` come from Lemma L (iv) by continuity
(`n34_mc_D0_ev`: these points are isolated).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N33 QSeries.Analytic

variable {x : ℂ}

/-! ### The exceptional set -/

/-- `P = {(m + ½)x + n + ½ : m, n ≥ 0}` (in the variable `κ`). -/
def n34_mc_P (x : ℂ) : Set ℂ := {κ | ∃ m n : ℕ, κ = ((m : ℂ) + 1 / 2) * x + n + 1 / 2}

/-- `Φ_b(iκ/b)` (`ν`) is holomorphic in `c₀` where `N(−s₀) ≠ 0` or `D(s₀) ≠ 0`. -/
def n34_mc_good (x c₀ : ℂ) : Prop :=
  z9_N x (-n34_l_s x c₀ 0) ≠ 0 ∨ z9_D x (n34_l_s x c₀ 0) ≠ 0

lemma n34_mc_c0_coord (hx : 0 < x.im) (c₀ : ℂ) :
    c₀ = ((z9_cM x (n34_l_s x c₀ 0) : ℂ) - 1 / 2) * x + z9_cN x (n34_l_s x c₀ 0) := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have e := z9_pt_coord hx (n34_l_s x c₀ 0)
  set M := z9_cM x (n34_l_s x c₀ 0)
  set N := z9_cN x (n34_l_s x c₀ 0)
  have h2 : c₀ = n34_l_s x c₀ 0 * x / (I * z9_b x) - x / 2 := by
    unfold n34_l_s; field_simp; push_cast; ring
  rw [← e, z9_pt] at h2
  rw [h2]
  field_simp
  linear_combination (-2 * (N : ℂ)) * hb2

/-- Off `P`, `ν` is holomorphic. -/
lemma n34_mc_good_of (hx : 0 < x.im) {c₀ : ℂ} (h : c₀ + x / 2 ∉ n34_mc_P x) :
    n34_mc_good x c₀ := by
  by_contra hg
  simp only [n34_mc_good, not_or, not_not] at hg
  obtain ⟨hN, hD⟩ := hg
  have e := n34_mc_c0_coord hx c₀
  set M := z9_cM x (n34_l_s x c₀ 0)
  set N := z9_cN x (n34_l_s x c₀ 0)
  rw [← z9_pt_coord hx (n34_l_s x c₀ 0), z9_neg_pt] at hN
  rw [← z9_pt_coord hx (n34_l_s x c₀ 0)] at hD
  obtain ⟨i, -, hi, -⟩ := n21_a_N_eq_zero hx hN
  obtain ⟨j, -, hj, -⟩ := z9_D_eq_zero hx hD
  apply h
  refine ⟨i, j, ?_⟩
  have hM : M = i + 1 / 2 := by linarith
  have hj' : N = j + 1 / 2 := hj
  rw [e, hM, hj']; push_cast; ring

/-! ### Isolated zeros of `(pw̃; p²)_∞` -/

lemma n34_mc_D0_diff (hx : 0 < x.im) : Differentiable ℂ fun c₀ ↦ z9_D x (n34_l_s x c₀ 0) :=
  (z9_differentiable_D hx).comp (by unfold n34_l_s; fun_prop)

lemma n34_mc_D0_zero (hx : 0 < x.im) : z9_D x (n34_l_s x 0 0) ≠ 0 := by
  intro h
  have e : n34_l_s x 0 0 = z9_pt x (1 / 2) 0 := by
    unfold n34_l_s z9_pt; push_cast; ring
  rw [e] at h
  obtain ⟨n, k, hn, -⟩ := z9_D_eq_zero hx h
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- The zeros of `c₀ ↦ (pw̃; p²)_∞ = D(s₀)` are isolated. -/
lemma n34_mc_D0_ev (hx : 0 < x.im) (c₀ : ℂ) :
    ∀ᶠ c in 𝓝[≠] c₀, z9_D x (n34_l_s x c 0) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun c ↦ z9_D x (n34_l_s x c 0)) univ :=
    fun c _ ↦ (n34_mc_D0_diff hx).analyticAt c
  rcases (ha c₀ (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ c₀) h (mem_univ 0)) (n34_mc_D0_zero hx)
  · exact h

/-- Two functions continuous at `c` that agree on a punctured neighbourhood agree at `c`. -/
lemma n34_mc_eq_of_ev {φ ψ : ℂ → ℂ} {c : ℂ} (hφ : ContinuousAt φ c) (hψ : ContinuousAt ψ c)
    (h : ∀ᶠ z in 𝓝[≠] c, φ z = ψ z) : φ c = ψ c :=
  tendsto_nhds_unique ((hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hψ.tendsto.mono_left nhdsWithin_le_nhds)

/-! ### The poles of `t_n`, `n < 0`, are not in `𝒜_k` -/

lemma n34_mc_aN_neg (hx : 0 < x.im) (c₀ : ℂ) :
    z9_aN x (-n34_l_s x c₀ 0) * n34_l_yv x c₀ = z9_Q x := by
  have h := n34_l_aN_s hx c₀ 0
  rw [zpow_zero, mul_one] at h
  rw [← h, z9_aN, z9_aN, z9_Q]
  rw [show -cexp (π * I * x) * cexp (2 * π * z9_b x * -n34_l_s x c₀ 0) *
      (-cexp (π * I * x) * cexp (2 * π * z9_b x * n34_l_s x c₀ 0)) =
      cexp (π * I * x + 2 * π * z9_b x * -n34_l_s x c₀ 0 +
        (π * I * x + 2 * π * z9_b x * n34_l_s x c₀ 0)) by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring]
  congr 1; ring

/-- On an admissible line at a point where `ν` is holomorphic, `1 − yqᵐ ≠ 0` for `k ≤ m < 0`. -/
lemma n34_mc_factor_ne (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (ha : n34_l_adm x c₀ k δ h₀) (hg : n34_mc_good x c₀) {m : ℤ} (hkm : k ≤ m) (hm : m < 0) :
    1 - n34_l_yv x c₀ * z9_Q x ^ m ≠ 0 := by
  intro h0
  have h1 : n34_l_yv x c₀ * z9_Q x ^ m = 1 := by linear_combination -h0
  have hQ := z9_norm_Q_lt_one hx
  have hQ0 := z9_Q_ne_zero x
  -- `N(s_m) = 0`, hence `D(s₀) = 0`
  have hNm : z9_N x (n34_l_s x c₀ m) = 0 := by
    rw [n34_l_N_s hx, qPochhammerInf_eq_zero_iff _ hQ]
    exact ⟨0, by rw [pow_zero, mul_one, h1]⟩
  have hc : -(1 / 2) < z9_cM x (n34_l_s x c₀ m) ∨ -(1 / 2) < z9_cN x (n34_l_s x c₀ m) :=
    n34_l_coord_of_ht hx ha.1 ha.2.1 (ha.2.2.2.1.trans ((n34_l_g_ht_s_side hx ha m).2 hkm))
  have hD : z9_D x (n34_l_s x c₀ 0) = 0 := by
    by_contra hD
    exact n34_l_N_ne hx hc (by rwa [n34_l_D_s hx]) hNm
  -- `N(−s₀) = 0`
  have hN : z9_N x (-n34_l_s x c₀ 0) = 0 := by
    rw [z9_N, qPochhammerInf_eq_zero_iff _ hQ]
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -m - 1 := ⟨(-m - 1).toNat, by omega⟩
    refine ⟨j, ?_⟩
    have hy : n34_l_yv x c₀ ≠ 0 := fun h ↦ by rw [h, zero_mul] at h1; exact zero_ne_one h1
    have e := n34_mc_aN_neg hx c₀
    have e2 : z9_aN x (-n34_l_s x c₀ 0) = z9_Q x * z9_Q x ^ m := by
      linear_combination (-z9_aN x (-n34_l_s x c₀ 0)) * h1 + z9_Q x ^ m * e
    rw [e2, ← zpow_natCast, hj, ← zpow_one_add₀ hQ0, ← zpow_add₀ hQ0]
    ring_nf; exact zpow_zero _
  rcases hg with hg | hg
  · exact hg hN
  · exact hg hD

/-! ### The finite sums `Σ t_n` -/

/-- `Σ_{0≤n<k} t_n`, read as `−Σ_{k≤n<0} t_n` for `k < 0`. -/
def n34_mc_tsum (x a c₀ : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then ∑ n ∈ Finset.Ico 0 k, n34_l_t x a c₀ n
  else -∑ n ∈ Finset.Ico k 0, n34_l_t x a c₀ n

lemma n34_mc_sum_cons (f : ℤ → ℂ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Finset.Ico a b, f n + ∑ n ∈ Finset.Ico b c, f n = ∑ n ∈ Finset.Ico a c, f n := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma n34_mc_tsum_sub (x a c₀ : ℂ) {k k' : ℤ} (hk : k ≤ k') :
    n34_mc_tsum x a c₀ k' - n34_mc_tsum x a c₀ k = ∑ n ∈ Finset.Ico k k', n34_l_t x a c₀ n := by
  unfold n34_mc_tsum
  by_cases h0 : 0 ≤ k
  · simp only [h0.trans hk, h0, ↓reduceIte, ← n34_mc_sum_cons _ h0 hk]; ring
  · by_cases h1 : 0 ≤ k'
    · simp only [h1, h0, ↓reduceIte, ← n34_mc_sum_cons _ (not_le.1 h0).le h1]; ring
    · simp only [h1, h0, ↓reduceIte, ← n34_mc_sum_cons _ hk (not_le.1 h1).le]; ring

lemma n34_mc_tsum_zero (x a c₀ : ℂ) : n34_mc_tsum x a c₀ 0 = 0 := by
  simp [n34_mc_tsum]

lemma n34_mc_yv_diff : Differentiable ℂ fun c₀ ↦ n34_l_yv x c₀ := by
  unfold n34_l_yv; fun_prop

lemma n34_mc_t_diff (n : ℤ) (p : ℂ × ℂ)
    (h : ∀ m : ℤ, n ≤ m → m < 0 → 1 - n34_l_yv x p.2 * z9_Q x ^ m ≠ 0) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_l_t x q.1 q.2 n) p := by
  unfold n34_l_t n34_l_poch
  refine DifferentiableAt.mul (by fun_prop) ?_
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    have : Differentiable ℂ fun c ↦ qPochhammer (n34_l_yv x c) (z9_Q x) n.toNat := by
      unfold qPochhammer
      exact Differentiable.fun_finsetProd fun i _ ↦ (differentiable_const _).sub
        (n34_mc_yv_diff.mul (differentiable_const _))
    exact (this _).comp p differentiableAt_snd
  · simp only [hn, ↓reduceIte]
    have hd : Differentiable ℂ fun c ↦ qPochhammer (n34_l_yv x c * z9_Q x ^ n) (z9_Q x)
        (-n).toNat := by
      unfold qPochhammer
      exact Differentiable.fun_finsetProd fun i _ ↦ (differentiable_const _).sub
        ((n34_mc_yv_diff.mul (differentiable_const _)).mul (differentiable_const _))
    have hne : qPochhammer (n34_l_yv x p.2 * z9_Q x ^ n) (z9_Q x) (-n).toNat ≠ 0 := by
      unfold qPochhammer
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      have e : n34_l_yv x p.2 * z9_Q x ^ n * z9_Q x ^ i = n34_l_yv x p.2 * z9_Q x ^ (n + i) := by
        rw [zpow_add₀ (z9_Q_ne_zero x), zpow_natCast]; ring
      rw [e]
      exact h (n + i) (by omega) (by omega)
    exact ((hd _).comp p differentiableAt_snd).inv hne

lemma n34_mc_tsum_diff (k : ℤ) (p : ℂ × ℂ)
    (h : ∀ m : ℤ, k ≤ m → m < 0 → 1 - n34_l_yv x p.2 * z9_Q x ^ m ≠ 0) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_mc_tsum x q.1 q.2 k) p := by
  unfold n34_mc_tsum
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    exact DifferentiableAt.fun_sum fun n hn ↦ n34_mc_t_diff n p fun m hm hm0 ↦ by
      rw [Finset.mem_Ico] at hn; omega
  · simp only [hk, ↓reduceIte]
    exact (DifferentiableAt.fun_sum fun n hn ↦ n34_mc_t_diff n p fun m hm hm0 ↦
      h m (by rw [Finset.mem_Ico] at hn; omega) hm0).neg

/-! ### `ν` -/

lemma n34_mc_nu_diff (hx : 0 < x.im) (p : ℂ × ℂ) (hg : n34_mc_good x p.2) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_l_nu x q.1 q.2) p := by
  have hs : Differentiable ℂ fun q : ℂ × ℂ ↦ -n34_l_s x q.2 0 := by unfold n34_l_s; fun_prop
  have hΨ : DifferentiableAt ℂ (n34_l_Psi x) (-n34_l_s x p.2 0) :=
    n34_l_Psi_diff hx (by rw [neg_neg]; exact hg)
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_l_Psi x (-n34_l_s x q.2 0)) p := by
    have := DifferentiableAt.comp p hΨ (hs p); exact this
  unfold n34_l_nu n34_l_Phi
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ cexp (π * I * n34_l_s x q.2 0 ^ 2)) p := by
    unfold n34_l_s; fun_prop
  have H : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ I * (z9_K0 x * cexp (π * I * n34_l_s x q.2 0 ^ 2) *
      n34_l_Psi x (-n34_l_s x q.2 0)) * cexp (-(π * I * q.1)) *
      cexp (π * I * q.2 ^ 2 / x - 2 * π * I * q.1 * q.2 / x)) p :=
    ((((differentiableAt_const _).mul (((differentiableAt_const _).mul h2).mul h1)).mul
      (by fun_prop)).mul (by fun_prop))
  simpa only [div_eq_mul_inv] using H.mul_const (z9_b x * cexp (2 * π * I * x / 8))⁻¹

/-! ### The integrand as a function of `(a, c₀)` -/

/-- The integrand of `J_k(a₁/b)` at `y₀ + re^{−iδ}`, as a function of `p = (a, c₀)`. -/
def n34_mc_F (x : ℂ) (δ h₀ : ℝ) (p : ℂ × ℂ) (r : ℝ) : ℂ :=
  n34_l_f x p.2 ((p.1 - p.2) / z9_b x) (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) * cexp (-(δ * I))

lemma n34_mc_J_eq (hx : 0 < x.im) (δ h₀ : ℝ) (p : ℂ × ℂ) :
    n33_m_Jup x p.2 δ h₀ ((p.1 - p.2) / z9_b x) = ∫ r : ℝ, n34_mc_F x δ h₀ p r := by
  rw [n34_l_Jup_eq hx]; rfl

lemma n34_mc_line (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ} (ha : n34_l_adm x c₀ k δ h₀)
    (r : ℝ) :
    (-(1 / 2) < z9_cM x (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) ∨
      -(1 / 2) < z9_cN x (n33_m_y0 δ h₀ + r * cexp (-(δ * I)))) ∧
    1 + cexp (2 * π * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) / z9_b x) /
      cexp (2 * π * I * c₀ / x) ≠ 0 := by
  have hh : n28_ht δ (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) = h₀ := by
    rw [n33_m_ht_add, n33_m_ht_smul, n33_m_y0, n28_ht_line, n28_ht_dir]; ring
  refine ⟨n34_l_coord_of_ht hx ha.1 ha.2.1 (by rw [hh]; exact ha.2.2.2.1), fun h0 ↦ ?_⟩
  obtain ⟨n, hn⟩ := n34_l_ker_zero hx c₀ h0
  exact n34_l_g_ht_s_ne hx ha n (by rw [← hn, hh])

lemma n34_mc_F_cont (hx : 0 < x.im) {k : ℤ} {δ h₀ : ℝ} {p : ℂ × ℂ}
    (ha : n34_l_adm x p.2 k δ h₀) (r : ℝ) :
    ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦ n34_mc_F x δ h₀ q.1 q.2) (p, r) := by
  obtain ⟨hc, hden⟩ := n34_mc_line hx ha r
  have hΨ := (n34_l_Psi_diff_coord hx hc).continuousAt
  have h1 : ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦ n33_m_y0 δ h₀ + (q.2 : ℂ) * cexp (-(δ * I)))
      (p, r) := by fun_prop
  unfold n34_mc_F n34_l_f n33_m_ker
  have h2 : ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦ 1 + cexp (2 * π * (n33_m_y0 δ h₀ +
      (q.2 : ℂ) * cexp (-(δ * I))) / z9_b x) / cexp (2 * π * I * q.1.2 / x)) (p, r) :=
    continuousAt_const.add ((by fun_prop : ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦
      cexp (2 * π * (n33_m_y0 δ h₀ + (q.2 : ℂ) * cexp (-(δ * I))) / z9_b x)) (p, r)).div
      (by fun_prop) (Complex.exp_ne_zero _))
  exact (((ContinuousAt.cexp (by fun_prop)).mul (ContinuousAt.comp_of_eq hΨ h1 rfl)).mul
    (ContinuousAt.inv₀ h2 hden)).mul continuousAt_const

lemma n34_mc_F_diff (hx : 0 < x.im) {k : ℤ} {δ h₀ : ℝ} {p : ℂ × ℂ}
    (ha : n34_l_adm x p.2 k δ h₀) (r : ℝ) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_mc_F x δ h₀ q r) p := by
  obtain ⟨-, hden⟩ := n34_mc_line hx ha r
  set y := n33_m_y0 δ h₀ + (r : ℂ) * cexp (-(δ * I))
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ 1 + cexp (2 * π * y / z9_b x) /
      cexp (2 * π * I * q.2 / x)) p := by
    fun_prop (disch := exact Complex.exp_ne_zero _)
  have h3 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
      cexp (-(π * I * y ^ 2) + 2 * π * ((q.1 - q.2) / z9_b x) * y)) p := by fun_prop
  unfold n34_mc_F n34_l_f n33_m_ker
  exact ((h3.mul_const (n34_l_Psi x y)).mul (h2.inv hden)).mul_const _

/-- The Gaussian bound for the integrand, uniform for `(a, c₀)` in a ball. -/
lemma n34_mc_F_bound (hx : 0 < x.im) {δ h₀ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (p : ℂ × ℂ) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ q ∈ ball p 1, ∀ r : ℝ, R₀ ≤ |r| →
      ‖n34_mc_F x δ h₀ q r‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (z9_ne_zero hx)
  have hb0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 (z9_b_ne_zero hx)
  set T := 2 * π * (‖p.2‖ + 1) / ‖x‖
  set V := (‖p.1‖ + ‖p.2‖ + 2) / ‖z9_b x‖
  have hT : 0 ≤ T := by positivity
  obtain ⟨C, κ, L, R₀, hκ, hb⟩ := n34_l_strip_bound_unif hx hδ hδ' (n33_m_y0 δ h₀) 0
    (T := 0) (W₁ := Real.exp (-T)) (W₂ := Real.exp T) (V := V) le_rfl (Real.exp_pos _)
    (Real.exp_le_exp.2 (by linarith))
  refine ⟨C, κ, L, R₀, hκ, fun q hq r hr ↦ ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
  have hq1 : ‖q.1‖ ≤ ‖p.1‖ + 1 := by
    have := norm_le_norm_add_norm_sub' q.1 p.1; linarith
  have hq2 : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    have := norm_le_norm_add_norm_sub' q.2 p.2; linarith
  have hz : ‖2 * π * I * q.2 / x‖ ≤ T := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_I,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    have := Real.pi_pos
    simp only [T]
    gcongr
  have hre := abs_re_le_norm (2 * π * I * q.2 / x)
  have hW1 : Real.exp (-T) ≤ ‖cexp (2 * π * I * q.2 / x)‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [neg_abs_le (2 * π * I * q.2 / x).re])
  have hW2 : ‖cexp (2 * π * I * q.2 / x)‖ ≤ Real.exp T := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self (2 * π * I * q.2 / x).re])
  have hv : ‖(q.1 - q.2) / z9_b x‖ ≤ V := by
    rw [norm_div]
    simp only [V]
    gcongr
    linarith [norm_sub_le q.1 q.2]
  have h := hb q.2 hW1 hW2 _ hv r hr 0 ⟨le_rfl, le_rfl⟩
  simp only [ofReal_zero, zero_mul, add_zero] at h
  unfold n34_mc_F
  rw [norm_mul, n34_l_norm_e, mul_one]
  exact h

/-! ### The charts `ν·J_k + Σ t_n` -/

/-- `ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n` along the line `(δ, h₀)`, `a₁ = a − c₀`. -/
def n34_mc_G (x : ℂ) (k : ℤ) (δ h₀ : ℝ) (a c₀ : ℂ) : ℂ :=
  n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x) + n34_mc_tsum x a c₀ k

/-- The chart domain: the line is admissible for `k` and `ν` is holomorphic. -/
def n34_mc_U (x : ℂ) (k : ℤ) (δ h₀ : ℝ) : Set (ℂ × ℂ) :=
  {p | n34_l_adm x p.2 k δ h₀ ∧ n34_mc_good x p.2}

lemma n34_mc_adm_open (x : ℂ) (k : ℤ) (δ h₀ : ℝ) :
    IsOpen {p : ℂ × ℂ | n34_l_adm x p.2 k δ h₀} :=
  (n34_l_g_adm_isOpen x k δ h₀).preimage continuous_snd

lemma n34_mc_good_open (hx : 0 < x.im) : IsOpen {p : ℂ × ℂ | n34_mc_good x p.2} := by
  have h1 : Continuous fun p : ℂ × ℂ ↦ z9_N x (-n34_l_s x p.2 0) :=
    (z9_differentiable_N hx).continuous.comp (by unfold n34_l_s; fun_prop)
  have h2 : Continuous fun p : ℂ × ℂ ↦ z9_D x (n34_l_s x p.2 0) :=
    (z9_differentiable_D hx).continuous.comp (by unfold n34_l_s; fun_prop)
  exact (isOpen_ne_fun h1 continuous_const).union (isOpen_ne_fun h2 continuous_const)

lemma n34_mc_U_open (hx : 0 < x.im) (k : ℤ) (δ h₀ : ℝ) : IsOpen (n34_mc_U x k δ h₀) :=
  (n34_mc_adm_open x k δ h₀).inter (n34_mc_good_open hx)

lemma n34_mc_J_diff (hx : 0 < x.im) (k : ℤ) (δ h₀ : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∫ r : ℝ, n34_mc_F x δ h₀ p r)
      {p | n34_l_adm x p.2 k δ h₀} :=
  differentiableOn_integral_of_gauss_bound (n34_mc_adm_open x k δ h₀)
    (fun _ hp r ↦ n34_mc_F_cont hx hp r) (fun r _ hp ↦ n34_mc_F_diff hx hp r)
    fun p hp ↦ by
      obtain ⟨C, κ, L, R₀, hκ, h⟩ := n34_mc_F_bound hx (h₀ := h₀) hp.1 hp.2.1 p
      exact ⟨1, one_pos, C, κ, L, R₀, hκ, h⟩

lemma n34_mc_JA_diff (hx : 0 < x.im) {k : ℤ} {δ h₀ : ℝ} {p : ℂ × ℂ}
    (ha : n34_l_adm x p.2 k δ h₀) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n33_m_Jup x q.2 δ h₀ ((q.1 - q.2) / z9_b x)) p := by
  have e : (fun q : ℂ × ℂ ↦ n33_m_Jup x q.2 δ h₀ ((q.1 - q.2) / z9_b x)) =
      fun q ↦ ∫ r : ℝ, n34_mc_F x δ h₀ q r := funext fun q ↦ n34_mc_J_eq hx δ h₀ q
  rw [e]
  exact (n34_mc_J_diff hx k δ h₀ p ha).differentiableAt
    ((n34_mc_adm_open x k δ h₀).mem_nhds ha)

lemma n34_mc_G_diffAt (hx : 0 < x.im) {k : ℤ} {δ h₀ : ℝ} {p : ℂ × ℂ}
    (hp : p ∈ n34_mc_U x k δ h₀) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_mc_G x k δ h₀ q.1 q.2) p :=
  ((n34_mc_nu_diff hx p hp.2).mul (n34_mc_JA_diff hx hp.1)).add
    (n34_mc_tsum_diff k p fun _ hkm hm ↦ n34_mc_factor_ne hx hp.1 hp.2 hkm hm)

/-! ### Independence of the chart -/

lemma n34_mc_G_agree_le (hx : 0 < x.im) {a c₀ : ℂ} {k k' : ℤ} (hk : k ≤ k') {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h')
    (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0) :
    n34_mc_G x k δ h a c₀ = n34_mc_G x k' δ' h' a c₀ := by
  obtain ⟨h₁, ha⟩ := n34_l_g_adm_mono hx h1 k' hk
  have e3 := n34_l_lemmaL_iii hx c₀ ((a - c₀) / z9_b x) h2 ha
  have e4 := ((n34_l_lemmaL_iv hx c₀ ((a - c₀) / z9_b x) hk h1 ha).2.2 a rfl hD).2
  have e5 := n34_mc_tsum_sub x a c₀ hk
  unfold n34_mc_G
  rw [e3]
  linear_combination e4 - e5

lemma n34_mc_G_agree_D (hx : 0 < x.im) {a c₀ : ℂ} {k k' : ℤ} {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h')
    (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0) :
    n34_mc_G x k δ h a c₀ = n34_mc_G x k' δ' h' a c₀ := by
  rcases le_total k k' with hk | hk
  · exact n34_mc_G_agree_le hx hk h1 h2 hD
  · exact (n34_mc_G_agree_le hx hk h2 h1 hD).symm

lemma n34_mc_slice {f : ℂ × ℂ → ℂ} {a c₀ : ℂ} (hf : ContinuousAt f (a, c₀)) :
    ContinuousAt (fun c ↦ f (a, c)) c₀ :=
  hf.comp (f := fun c : ℂ ↦ (a, c)) (by fun_prop)

lemma n34_mc_ev_mem {S : Set (ℂ × ℂ)} (hS : IsOpen S) {a c₀ : ℂ} (h : (a, c₀) ∈ S) :
    ∀ᶠ c in 𝓝[≠] c₀, (a, c) ∈ S :=
  nhdsWithin_le_nhds (((by fun_prop : Continuous fun c : ℂ ↦ (a, c)).continuousAt).preimage_mem_nhds
    (hS.mem_nhds h))

/-- **Independence of the chart**: at a point where `ν` is holomorphic, any two admissible
choices `(k, δ, h₀)` give the same value of `ν·J_k + Σ t_n`. -/
theorem n34_mc_G_agree (hx : 0 < x.im) {a c₀ : ℂ} {k k' : ℤ} {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h') (hg : n34_mc_good x c₀) :
    n34_mc_G x k δ h a c₀ = n34_mc_G x k' δ' h' a c₀ := by
  by_cases hD : z9_D x (n34_l_s x c₀ 0) ≠ 0
  · exact n34_mc_G_agree_D hx h1 h2 hD
  have hU1 : (a, c₀) ∈ n34_mc_U x k δ h := ⟨h1, hg⟩
  have hU2 : (a, c₀) ∈ n34_mc_U x k' δ' h' := ⟨h2, hg⟩
  refine n34_mc_eq_of_ev (φ := fun c ↦ n34_mc_G x k δ h a c)
    (ψ := fun c ↦ n34_mc_G x k' δ' h' a c)
    (n34_mc_slice (n34_mc_G_diffAt hx hU1).continuousAt)
    (n34_mc_slice (n34_mc_G_diffAt hx hU2).continuousAt) ?_
  filter_upwards [n34_mc_ev_mem (n34_mc_U_open hx k δ h) hU1,
    n34_mc_ev_mem (n34_mc_U_open hx k' δ' h') hU2, n34_mc_D0_ev hx c₀] with c hc1 hc2 hc3
  exact n34_mc_G_agree_D hx hc1.1 hc2.1 hc3

/-! ### `𝒥` -/

/-- Every `κ` has admissible lines for all `k ≥ K` for some `K` (Lemma L (i), (ii)). -/
lemma n34_mc_exists (hx : 0 < x.im) (c₀ : ℂ) (K₀ : ℤ) :
    ∃ k : ℤ, K₀ ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ := by
  obtain ⟨K, hK⟩ := (n34_l_lemmaL_ii hx c₀).2.2 (c₀ + x / 2)
  exact ⟨max K K₀, le_max_right _ _, (n34_l_lemmaL_i hx c₀ _).2 (hK _ (le_max_left _ _))⟩

/-- `𝒥(a, κ) = ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n` for some admissible `(k, δ, h₀)`. -/
def n34_mc_cJ (x a c₀ : ℂ) : ℂ :=
  open Classical in
  if h : ∃ k : ℤ, ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ then
    n34_mc_G x h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose a c₀
  else 0

theorem n34_mc_cJ_eq (hx : 0 < x.im) {a c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (ha : n34_l_adm x c₀ k δ h₀) (hg : n34_mc_good x c₀) :
    n34_mc_cJ x a c₀ = n34_mc_G x k δ h₀ a c₀ := by
  have h : ∃ k : ℤ, ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ := ⟨k, δ, h₀, ha⟩
  simp only [n34_mc_cJ, h, ↓reduceDIte]
  exact n34_mc_G_agree hx h.choose_spec.choose_spec.choose_spec ha hg

/-- `𝒥` is holomorphic in `(a, c₀)` where `ν` is. -/
theorem n34_mc_cJ_diffAt (hx : 0 < x.im) {p : ℂ × ℂ} (hg : n34_mc_good x p.2) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_mc_cJ x q.1 q.2) p := by
  obtain ⟨k, -, δ, h₀, ha⟩ := n34_mc_exists hx p.2 0
  have hU : p ∈ n34_mc_U x k δ h₀ := ⟨ha, hg⟩
  refine (n34_mc_G_diffAt hx hU).congr_of_eventuallyEq ?_
  filter_upwards [(n34_mc_U_open hx k δ h₀).mem_nhds hU] with q hq
  exact n34_mc_cJ_eq hx hq.1 hq.2

/-! ### Meromorphy: `(pw̃; p²)_∞·𝒥` is entire -/

/-- `D(s₀)·ν(a)`, with `D(s₀)Φ_b(s₀)` replaced by `N(s₀)`. -/
def n34_mc_nuD (x a c₀ : ℂ) : ℂ :=
  I * z9_N x (n34_l_s x c₀ 0) * cexp (-(π * I * a)) *
    cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) / (z9_b x * cexp (2 * π * I * x / 8))

lemma n34_mc_nuD_eq (hx : 0 < x.im) {a c₀ : ℂ} (hg : n34_mc_good x c₀) :
    n34_mc_nuD x a c₀ = z9_D x (n34_l_s x c₀ 0) * n34_l_nu x a c₀ := by
  have key : z9_N x (n34_l_s x c₀ 0) = z9_D x (n34_l_s x c₀ 0) * n34_l_Phi x (n34_l_s x c₀ 0) := by
    by_cases hD : z9_D x (n34_l_s x c₀ 0) ≠ 0
    · rw [n34_l_Phi_eq hx hD, z9_Phi]; field_simp
    · rw [not_not] at hD
      have hN : z9_N x (-n34_l_s x c₀ 0) ≠ 0 := hg.resolve_right (not_not.2 hD)
      have hinv := z9_inversion hx (n34_l_s x c₀ 0)
      simp only [hD, zero_mul, mul_zero] at hinv
      rw [hD, zero_mul]
      exact (mul_eq_zero.1 hinv).resolve_right hN
  unfold n34_mc_nuD n34_l_nu
  rw [key]; ring

/-- The holomorphic extension of `D(s₀)·𝒥` on a chart with `k ≥ 0`. -/
def n34_mc_Hk (x : ℂ) (k : ℤ) (δ h₀ : ℝ) (a c₀ : ℂ) : ℂ :=
  n34_mc_nuD x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x) +
    z9_D x (n34_l_s x c₀ 0) * n34_mc_tsum x a c₀ k

lemma n34_mc_Hk_eq (hx : 0 < x.im) {a c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ} (hg : n34_mc_good x c₀) :
    n34_mc_Hk x k δ h₀ a c₀ = z9_D x (n34_l_s x c₀ 0) * n34_mc_G x k δ h₀ a c₀ := by
  rw [n34_mc_Hk, n34_mc_G, n34_mc_nuD_eq hx hg]; ring

lemma n34_mc_nuD_diff (hx : 0 < x.im) : Differentiable ℂ fun q : ℂ × ℂ ↦ n34_mc_nuD x q.1 q.2 := by
  have hN : Differentiable ℂ fun q : ℂ × ℂ ↦ z9_N x (n34_l_s x q.2 0) :=
    (z9_differentiable_N hx).comp (by unfold n34_l_s; fun_prop)
  intro p
  unfold n34_mc_nuD
  have H : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ I * z9_N x (n34_l_s x q.2 0) *
      cexp (-(π * I * q.1)) * cexp (π * I * q.2 ^ 2 / x - 2 * π * I * q.1 * q.2 / x)) p :=
    (((differentiableAt_const _).mul (hN p)).mul (by fun_prop)).mul (by fun_prop)
  simpa only [div_eq_mul_inv] using H.mul_const (z9_b x * cexp (2 * π * I * x / 8))⁻¹

lemma n34_mc_Hk_diffAt (hx : 0 < x.im) {k : ℤ} (hk : 0 ≤ k) {δ h₀ : ℝ} {p : ℂ × ℂ}
    (ha : n34_l_adm x p.2 k δ h₀) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_mc_Hk x k δ h₀ q.1 q.2) p :=
  ((n34_mc_nuD_diff hx p).mul (n34_mc_JA_diff hx ha)).add
    (((n34_mc_D0_diff hx) p.2).comp p differentiableAt_snd |>.mul
      (n34_mc_tsum_diff k p fun _ hkm hm ↦ absurd (hk.trans hkm) (not_le.2 hm)))

lemma n34_mc_Hk_agree (hx : 0 < x.im) {a c₀ : ℂ} {k k' : ℤ} (hk : 0 ≤ k) (hk' : 0 ≤ k')
    {δ h δ' h' : ℝ} (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h') :
    n34_mc_Hk x k δ h a c₀ = n34_mc_Hk x k' δ' h' a c₀ := by
  have hgood : ∀ c, z9_D x (n34_l_s x c 0) ≠ 0 → n34_mc_good x c := fun c hc ↦ Or.inr hc
  by_cases hg : n34_mc_good x c₀
  · rw [n34_mc_Hk_eq hx hg, n34_mc_Hk_eq hx hg, n34_mc_G_agree hx h1 h2 hg]
  have hA1 : (a, c₀) ∈ {p : ℂ × ℂ | n34_l_adm x p.2 k δ h} := h1
  have hA2 : (a, c₀) ∈ {p : ℂ × ℂ | n34_l_adm x p.2 k' δ' h'} := h2
  refine n34_mc_eq_of_ev (φ := fun c ↦ n34_mc_Hk x k δ h a c)
    (ψ := fun c ↦ n34_mc_Hk x k' δ' h' a c)
    (n34_mc_slice (n34_mc_Hk_diffAt hx hk (p := (a, c₀)) h1).continuousAt)
    (n34_mc_slice (n34_mc_Hk_diffAt hx hk' (p := (a, c₀)) h2).continuousAt) ?_
  filter_upwards [n34_mc_ev_mem (n34_mc_adm_open x k δ h) hA1,
    n34_mc_ev_mem (n34_mc_adm_open x k' δ' h') hA2, n34_mc_D0_ev hx c₀] with c hc1 hc2 hc3
  rw [n34_mc_Hk_eq hx (hgood c hc3), n34_mc_Hk_eq hx (hgood c hc3),
    n34_mc_G_agree_D hx hc1 hc2 hc3]

/-- The entire function `D(s₀)·𝒥`. -/
def n34_mc_H (x a c₀ : ℂ) : ℂ :=
  open Classical in
  if h : ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ then
    n34_mc_Hk x h.choose h.choose_spec.2.choose h.choose_spec.2.choose_spec.choose a c₀
  else 0

lemma n34_mc_H_eq (hx : 0 < x.im) {a c₀ : ℂ} {k : ℤ} (hk : 0 ≤ k) {δ h₀ : ℝ}
    (ha : n34_l_adm x c₀ k δ h₀) : n34_mc_H x a c₀ = n34_mc_Hk x k δ h₀ a c₀ := by
  have h : ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ := ⟨k, hk, δ, h₀, ha⟩
  simp only [n34_mc_H, h, ↓reduceDIte]
  exact n34_mc_Hk_agree hx h.choose_spec.1 hk h.choose_spec.2.choose_spec.choose_spec ha

theorem n34_mc_H_diff (hx : 0 < x.im) : Differentiable ℂ fun p : ℂ × ℂ ↦ n34_mc_H x p.1 p.2 := by
  intro p
  obtain ⟨k, hk, δ, h₀, ha⟩ := n34_mc_exists hx p.2 0
  refine (n34_mc_Hk_diffAt hx hk ha).congr_of_eventuallyEq ?_
  filter_upwards [(n34_mc_adm_open x k δ h₀).mem_nhds ha] with q hq
  exact n34_mc_H_eq hx hk hq

theorem n34_mc_H_eq_cJ (hx : 0 < x.im) {a c₀ : ℂ} (hg : n34_mc_good x c₀) :
    n34_mc_H x a c₀ = z9_D x (n34_l_s x c₀ 0) * n34_mc_cJ x a c₀ := by
  obtain ⟨k, hk, δ, h₀, ha⟩ := n34_mc_exists hx c₀ 0
  rw [n34_mc_H_eq hx hk ha, n34_mc_Hk_eq hx hg, n34_mc_cJ_eq hx ha hg]

/-! ### Proposition M (i) -/

/-- **Proposition M (i) of v35 for `𝒥`.** Let `Im x > 0`, `κ = c₀ + x/2`, `a₁ = a − c₀`,
`P = {(m + ½)x + n + ½ : m, n ≥ 0}`, and `𝒥(a, κ)` (`n34_mc_cJ`) the value of
`ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n` for some admissible line of some strip `k` (one exists for every
`κ`, Lemma L). Then
(a) off `P` this value does not depend on `k ∈ ℤ` (for `k < 0` the sum is `−Σ_{k≤n<0} t_n`) nor on
the admissible line;
(b) `𝒥 = ν·J₀` on `𝒜₀ \ P` (`J₀` on any line admissible in the sense of v34);
(c) `𝒥` is holomorphic in `(a, c₀)` on `ℂ × (ℂ \ P)`;
(d) `𝒥` is meromorphic on `ℂ²` with poles at most on `P`: `(pw̃; p²)_∞·𝒥` (`p = e^{−πi/x}`,
`w̃ = e^{2πic₀/x}`) extends to an entire function `H` of `(a, c₀)`, and `(pw̃; p²)_∞` is entire
in `c₀` with isolated zeros.

Scope: `Im x > 0`, `Φ_b` by its product formula, `κ` enters as `c₀ = κ − x/2`. The statement is for
`𝒥`, the first entry of the first row of `𝐒_y`; the rest of the row and the claim "the same holds
for `W`" are not formalised. "Poles at most those of `ν`" is (c) with (d): `𝒥` is holomorphic
off `P` and `D·𝒥` is entire for the entire `D = (pw̃; p²)_∞ ≢ 0`, whose zeros are isolated;
that the points of `P` are actual poles is not claimed. `ν` uses `Φ_b(iκ/b)` holomorphic off its
poles (`n34_l_Phi`); at the points with `D = 0` off `P` the values come by continuity.
[formalises: v35 Proposition M (i, 𝒥 without W)] -/
theorem n34_mc_propM_i (hx : 0 < x.im) :
    (∀ (a c₀ : ℂ) (k : ℤ) (δ h₀ : ℝ), n34_l_adm x c₀ k δ h₀ → c₀ + x / 2 ∉ n34_mc_P x →
      n34_mc_cJ x a c₀ = n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x) +
        n34_mc_tsum x a c₀ k) ∧
    (∀ (a c₀ : ℂ) (δ h₀ : ℝ), n28_adm x c₀ δ h₀ → c₀ + x / 2 ∉ n34_mc_P x →
      n34_mc_cJ x a c₀ = n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x)) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n34_mc_cJ x p.1 p.2) {p | p.2 + x / 2 ∉ n34_mc_P x} ∧
    (∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ a c₀ : ℂ, c₀ + x / 2 ∉ n34_mc_P x →
      H (a, c₀) = qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) *
        n34_mc_cJ x a c₀) ∧
    Differentiable ℂ (fun c₀ ↦
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x)) ∧
    (∀ c₀ : ℂ, ∀ᶠ c in 𝓝[≠] c₀,
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c / x)) (z9_Qt x) ≠ 0) := by
  have hD : ∀ c₀ : ℂ, z9_D x (n34_l_s x c₀ 0) =
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) :=
    n34_l_D_s0 hx
  refine ⟨fun a c₀ k δ h₀ ha hP ↦ n34_mc_cJ_eq hx ha (n34_mc_good_of hx hP),
    fun a c₀ δ h₀ ha hP ↦ ?_,
    fun p hp ↦ (n34_mc_cJ_diffAt hx (n34_mc_good_of hx hp)).differentiableWithinAt,
    ⟨fun p ↦ n34_mc_H x p.1 p.2, n34_mc_H_diff hx, fun a c₀ hP ↦ ?_⟩, ?_, ?_⟩
  · rw [n34_mc_cJ_eq hx ((n34_l_g_adm_zero_iff hx).2 ha) (n34_mc_good_of hx hP), n34_mc_G,
      n34_mc_tsum_zero, add_zero]
  · rw [← hD]; exact n34_mc_H_eq_cJ hx (n34_mc_good_of hx hP)
  · have := n34_mc_D0_diff hx
    simp only [hD] at this
    exact this
  · intro c₀
    have := n34_mc_D0_ev hx c₀
    simp only [hD] at this
    exact this

end MockTheta.N34
