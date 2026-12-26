module

public import MockTheta.N77VCone
public import MockTheta.N77VZwegers
public import QSeries.Analytic.LatticeExpBound
import Mathlib.Tactic

/-!
# Indefinite theta series of any depth and over cones with null boundary vectors

`N77VZwegers` shows that Zwegers' series of signature `(n − 1, 1)` with two negative vectors
`c₁`, `c₂` are theta series over positive cones (`n77_vv_coneThetaK`). Here:

* `n77_j8_linTheta n`: series `Σ_{ν∈ℤⁿ} w(ν)·e(X·P(ν))`, `|w| ≤ 1`, whose exponent is only
  `≥ ε·Σᵢ|νᵢ| − K` on the support (linear instead of quadratic growth); it contains
  `n77_vv_coneThetaK n` (`n77_j8_linTheta_of_coneK`) and grows at most like `(Im X)^{−n}`
  (`n77_j8_linTheta_poly`, from `QSeries.Analytic.lattice_exp_bound`);
* `n77_j8_cone_unif`: on a closed cone where `Q > 0` (away from `0`), `Q ≥ ε₀|y|²`;
* `n77_j8_abmp`: the theta series of depth `d` with the kernel
  `∏_{k<d} ½(sgn B(c_k, ν + a) − sgn B(c′_k, ν + a))` (Alexandrov–Banerjee–Manschot–Pioline;
  signature `(n − d, d)` in their setting), under the convergence condition that `Q > 0` on the
  closed cone `B(c_k, y)·B(c′_k, y) ≤ 0` (all `k`), `y ≠ 0`; it is a theta series over a
  positive cone (`n77_j8_abmp_coneK`). The signature plays no role;
* Zwegers' series of signature `(n − 1, 1)` where `c₁` or `c₂` (or both) is a null vector
  (`Q(c) = 0`), provided the shifted lattice `ℤⁿ + a` stays away from the null hyperplane
  `B(c, ·) = 0` (`|B(c, ν + a)| ≥ δ > 0`; for rational data this holds as soon as
  `B(c, ν + a) ≠ 0` for all `ν`, `n77_j8_delta_of_rat`): they lie in `n77_j8_linTheta`
  (`n77_j8_zwegers_null`). Along a null boundary ray the exponent grows only linearly
  (`n77_j8_null_core`, by the decomposition `y = αc₁ + βc₂ + w`, `w ⊥ c₁, c₂`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic

/-! ### Theta series whose exponent grows linearly on the support -/

/-- **Theta series with linear support bound**: `Θ(X) = Σ_{ν∈ℤⁿ} w(ν)·e(X·P(ν))` on the upper
half-plane, with `|w(ν)| ≤ 1` and `P(ν) ≥ ε·Σᵢ|νᵢ| − K` (`ε > 0`) wherever `w(ν) ≠ 0`. -/
def n77_j8_linTheta (n : ℕ) (Θ : ℂ → ℂ) : Prop :=
  ∃ (Q : Fin n → Fin n → ℝ) (L : Fin n → ℝ) (γ ε K : ℝ) (w : (Fin n → ℤ) → ℂ), 0 < ε ∧
    (∀ ν, ‖w ν‖ ≤ 1) ∧ (∀ ν, w ν ≠ 0 → ε * ∑ i, |(ν i : ℝ)| ≤ n77_vv_P Q L γ ν + K) ∧
    ∀ X : ℂ, 0 < X.im → Θ X = ∑' ν, w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)

/-- Theta series with linear support bound grow at most like `(Im X)^{−n}`. -/
theorem n77_j8_linTheta_poly {n : ℕ} {Θ : ℂ → ℂ} (h : n77_j8_linTheta n Θ) :
    n77_vv_polyIm Θ := by
  obtain ⟨Q, L, γ, ε, K, w, hε, hw, hpos, hΘ⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hb⟩ := lattice_exp_bound n (by positivity : (0 : ℝ) < 2 * π * ε)
  refine ⟨Real.exp (2 * π * |K|) * C * (2 * π * ε) ^ (-(n : ℝ)), n, by positivity,
    fun X hX hX1 ↦ ?_⟩
  set y := X.im
  set g : (Fin n → ℤ) → ℝ := fun ν ↦ Real.exp (-((2 * π * ε * y) * ∑ i, |(ν i : ℝ)|))
  obtain ⟨hs, hle⟩ := hb (2 * π * ε * y) (by positivity)
    (mul_le_of_le_one_right (by positivity) hX1)
  have hterm : ∀ ν, ‖w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)‖ ≤
      Real.exp (2 * π * |K|) * g ν := by
    intro ν
    by_cases h0 : w ν = 0
    · rw [h0, zero_mul, norm_zero]; positivity
    rw [norm_mul, n77_vv_norm_e]
    have hP := hpos ν h0
    have hK : y * K ≤ |K| := by
      have := le_abs_self K; nlinarith [abs_nonneg K]
    calc ‖w ν‖ * Real.exp (-(2 * π * y * n77_vv_P Q L γ ν))
        ≤ 1 * Real.exp (-(2 * π * y * n77_vv_P Q L γ ν)) := by gcongr; exact hw ν
      _ ≤ Real.exp (2 * π * |K| + -((2 * π * ε * y) * ∑ i, |(ν i : ℝ)|)) := by
          rw [one_mul]; apply Real.exp_le_exp.2
          have : 2 * π * y * (ε * ∑ i, |(ν i : ℝ)|) ≤
              2 * π * y * (n77_vv_P Q L γ ν + K) := by gcongr
          nlinarith
      _ = Real.exp (2 * π * |K|) * g ν := by rw [Real.exp_add]
  have hsum : Summable fun ν ↦ ‖w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs.mul_left _)
  rw [hΘ X hX]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hsum.tsum_le_tsum hterm (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hy2 : (2 * π * ε * y) ^ (-(n : ℝ)) = (2 * π * ε) ^ (-(n : ℝ)) * y ^ (-(n : ℝ)) :=
    Real.mul_rpow (by positivity) hX.le
  calc Real.exp (2 * π * |K|) * ∑' ν, g ν
      ≤ Real.exp (2 * π * |K|) * (C * (2 * π * ε * y) ^ (-(n : ℝ))) := by gcongr
    _ = _ := by rw [hy2]; ring

/-- `|x| ≤ x² + 1/4`. -/
lemma n77_j8_abs_le_sq (x : ℝ) : |x| ≤ x ^ 2 + 1 / 4 := by
  nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]

/-- `Σᵢ|yᵢ| ≤ Σᵢyᵢ² + n/4`. -/
lemma n77_j8_sum_abs_le {n : ℕ} (y : Fin n → ℝ) : ∑ i, |y i| ≤ ∑ i, y i ^ 2 + n / 4 := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ n77_j8_abs_le_sq (y i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith

/-- `n77_vv_coneThetaK n ⊆ n77_j8_linTheta n`. -/
lemma n77_j8_linTheta_of_coneK {n : ℕ} {Θ : ℂ → ℂ} (h : n77_vv_coneThetaK n Θ) :
    n77_j8_linTheta n Θ := by
  obtain ⟨Q, L, γ, ε, K, w, hε, hw, hpos, hΘ⟩ := h
  refine ⟨Q, L, γ, ε, K + ε * n / 4, w, hε, hw, fun ν hν ↦ ?_, hΘ⟩
  have h1 := hpos ν hν
  have h2 := n77_j8_sum_abs_le (fun i ↦ (ν i : ℝ))
  have h3 : ε * ∑ i, |(ν i : ℝ)| ≤ ε * (∑ i, (ν i : ℝ) ^ 2 + n / 4) :=
    mul_le_mul_of_nonneg_left h2 hε.le
  nlinarith

/-! ### Uniform positivity on closed cones -/

/-- On a closed cone `S` (closed under positive scaling) on which `Q > 0` away from `0`,
`Q(y) ≥ ε₀·Σᵢyᵢ²`. -/
theorem n77_j8_cone_unif {n : ℕ} (A : Fin n → Fin n → ℝ) {S : Set (Fin n → ℝ)}
    (hS : IsClosed S) (hsm : ∀ y ∈ S, ∀ t : ℝ, 0 < t → t • y ∈ S)
    (hpos : ∀ y ∈ S, y ≠ 0 → 0 < n77_vv_Q A y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ y ∈ S, ε₀ * ∑ i, y i ^ 2 ≤ n77_vv_Q A y := by
  set S1 : Set (Fin n → ℝ) := {y | ∑ i, y i ^ 2 = 1} ∩ S
  have hSc : IsCompact S1 := by
    have hbox : IsCompact (Set.pi univ fun _ : Fin n ↦ Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter hS) ?_
    intro y hy i _
    have h1 : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hy.1] at h1
    constructor <;> nlinarith [sq_nonneg (y i + 1), sq_nonneg (y i - 1)]
  have hhom : ∀ y ∈ S, y ≠ 0 → (√(∑ i, y i ^ 2))⁻¹ • y ∈ S1 ∧ 0 < ∑ i, y i ^ 2 := by
    intro y hyS hy
    have hpos : 0 < ∑ i, y i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      exact lt_of_lt_of_le (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _))
        (Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    have hs := Real.sqrt_pos.2 hpos
    refine ⟨⟨?_, hsm y hyS _ (inv_pos.2 hs)⟩, hpos⟩
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      inv_pow, Real.sq_sqrt hpos.le]
    field_simp
  rcases S1.eq_empty_or_nonempty with hS1 | hS1
  · refine ⟨1, one_pos, fun y hyS ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy; simp [n77_vv_Q, n77_vv_B]
    · exact absurd (hhom y hyS hy).1 (by rw [hS1]; exact Set.notMem_empty _)
  obtain ⟨y₀, hy₀, hmin⟩ := hSc.exists_isMinOn hS1 (n77_vv_Q_cont A).continuousOn
  have hy₀0 : y₀ ≠ 0 := by
    intro h; have := hy₀.1; simp [h] at this
  have hε := hpos y₀ hy₀.2 hy₀0
  refine ⟨n77_vv_Q A y₀, hε, fun y hyS ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; simp [n77_vv_Q, n77_vv_B]
  obtain ⟨hu, hp⟩ := hhom y hyS hy
  have hm : n77_vv_Q A y₀ ≤ n77_vv_Q A ((√(∑ i, y i ^ 2))⁻¹ • y) := hmin hu
  rw [n77_vv_Q_smul, inv_pow, Real.sq_sqrt hp.le, le_inv_mul_iff₀ hp] at hm
  linarith [mul_comm (∑ i, y i ^ 2) (n77_vv_Q A y₀)]

/-- `B(c, −y) = −B(c, y)`. -/
lemma n77_j8_B_neg {n : ℕ} (A : Fin n → Fin n → ℝ) (c y : Fin n → ℝ) :
    n77_vv_B A c (-y) = -n77_vv_B A c y := by
  rw [show -y = (-1 : ℝ) • y by simp, n77_vv_B_smul_right]; ring

/-- `Q(−y) = Q(y)`. -/
lemma n77_j8_Q_neg {n : ℕ} (A : Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    n77_vv_Q A (-y) = n77_vv_Q A y := by
  rw [show -y = (-1 : ℝ) • y by simp, n77_vv_Q_smul]; ring

/-- The shift: `ε·Σ|νᵢ| ≤ Q(ν + a) + K + ε·Σ|aᵢ|` from `ε·Σ|yᵢ| ≤ Q(y) + K` at `y = ν + a`. -/
lemma n77_j8_shift_abs {n : ℕ} (ν : Fin n → ℤ) (a : Fin n → ℝ) :
    ∑ i, |(ν i : ℝ)| ≤ ∑ i, |(ν i : ℝ) + a i| + ∑ i, |a i| := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := abs_sub ((ν i : ℝ) + a i) (a i)
  simpa using this

/-! ### Depth `d`: the kernels of Alexandrov–Banerjee–Manschot–Pioline -/

/-- The kernel `∏_{k<d} ½(sgn B(c_k, y) − sgn B(c′_k, y))`. -/
def n77_j8_ker {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∏ k, (Real.sign (n77_vv_B A (c k) y) - Real.sign (n77_vv_B A (c' k) y)) / 2

/-- **The indefinite theta series of depth `d`** with the kernel `n77_j8_ker`:
`Σ_{ν∈ℤⁿ} ∏_k ½(sgn B(c_k, ν + a) − sgn B(c′_k, ν + a))·e(B(ν + a, b))·e(X·Q(ν + a))`. -/
def n77_j8_abmp {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (a b : Fin n → ℝ) (X : ℂ) : ℂ :=
  ∑' ν : Fin n → ℤ, (n77_j8_ker A c c' (fun i ↦ ν i + a i) : ℂ) *
    cexp (2 * π * I * (n77_vv_B A (fun i ↦ ν i + a i) b : ℝ)) *
    cexp (2 * π * I * X * (n77_vv_Q A (fun i ↦ ν i + a i) : ℝ))

/-- The closed cone of the kernel: `B(c_k, y)·B(c′_k, y) ≤ 0` for every `k`. -/
def n77_j8_kcone {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {y | ∀ k, n77_vv_B A (c k) y * n77_vv_B A (c' k) y ≤ 0}

lemma n77_j8_ker_abs_le {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (y : Fin n → ℝ) : |n77_j8_ker A c c' y| ≤ 1 := by
  unfold n77_j8_ker
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
  rw [abs_div, abs_two]
  have := abs_sub (Real.sign (n77_vv_B A (c k) y)) (Real.sign (n77_vv_B A (c' k) y))
  linarith [n77_vv_sign_le (n77_vv_B A (c k) y), n77_vv_sign_le (n77_vv_B A (c' k) y)]

lemma n77_j8_ker_mem {n d : ℕ} {A : Fin n → Fin n → ℝ} {c c' : Fin d → Fin n → ℝ}
    {y : Fin n → ℝ} (h : n77_j8_ker A c c' y ≠ 0) : y ∈ n77_j8_kcone A c c' := by
  intro k
  have hk : (Real.sign (n77_vv_B A (c k) y) - Real.sign (n77_vv_B A (c' k) y)) / 2 ≠ 0 :=
    fun h0 ↦ h (Finset.prod_eq_zero (Finset.mem_univ k) h0)
  have hs : Real.sign (n77_vv_B A (c k) y) ≠ Real.sign (n77_vv_B A (c' k) y) := by
    intro he; apply hk; rw [he]; simp
  rcases n77_vv_sign_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  · exact mul_nonpos_of_nonpos_of_nonneg h1 h2

lemma n77_j8_kcone_closed {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ) :
    IsClosed (n77_j8_kcone A c c') := by
  have : n77_j8_kcone A c c' =
      ⋂ k, {y | n77_vv_B A (c k) y * n77_vv_B A (c' k) y ≤ 0} := by
    ext y; simp [n77_j8_kcone]
  rw [this]
  exact isClosed_iInter fun k ↦ isClosed_le
    ((n77_vv_B_cont A (c k)).mul (n77_vv_B_cont A (c' k))) continuous_const

lemma n77_j8_kcone_smul {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    {y : Fin n → ℝ} (hy : y ∈ n77_j8_kcone A c c') (t : ℝ) :
    t • y ∈ n77_j8_kcone A c c' := by
  intro k
  rw [n77_vv_B_smul_right, n77_vv_B_smul_right,
    show t * n77_vv_B A (c k) y * (t * n77_vv_B A (c' k) y) =
      t ^ 2 * (n77_vv_B A (c k) y * n77_vv_B A (c' k) y) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (hy k)

/-- **Theta series of depth `d`** (any signature) with the convergence condition `Q > 0` on the
closed kernel cone are theta series over positive cones. -/
theorem n77_j8_abmp_coneK {n d : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (hpos : ∀ y ∈ n77_j8_kcone A c c', y ≠ 0 → 0 < n77_vv_Q A y) (a b : Fin n → ℝ) :
    n77_vv_coneThetaK n (n77_j8_abmp A c c' a b) := by
  obtain ⟨ε₀, hε₀, hunif⟩ := n77_j8_cone_unif A (n77_j8_kcone_closed A c c')
    (fun y hy t _ ↦ n77_j8_kcone_smul A c c' hy t) hpos
  refine ⟨fun i j ↦ A i j / 2, fun i ↦ ∑ j, (A i j + A j i) * a j / 2, n77_vv_Q A a, ε₀ / 2,
    ε₀ * ∑ i, a i ^ 2,
    fun ν ↦ (n77_j8_ker A c c' (fun i ↦ ν i + a i) : ℂ) *
      cexp (2 * π * I * (n77_vv_B A (fun i ↦ ν i + a i) b : ℝ)),
    by positivity, fun ν ↦ ?_, fun ν hν ↦ ?_, fun X _ ↦ ?_⟩
  · rw [norm_mul, show 2 * π * I * ((n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) =
      ((2 * π * n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact n77_j8_ker_abs_le A c c' _
  · rw [← n77_vv_Q_shift]
    set y : Fin n → ℝ := fun i ↦ ν i + a i
    have hk : n77_j8_ker A c c' y ≠ 0 := by
      intro h; apply hν; simp only [y] at h ⊢; rw [h, ofReal_zero, zero_mul]
    have hcone := hunif y (n77_j8_ker_mem hk)
    have hsq : ∀ i, (ν i : ℝ) ^ 2 / 2 - a i ^ 2 ≤ y i ^ 2 := fun i ↦ by
      simp only [y]; nlinarith [sq_nonneg ((ν i : ℝ) + 2 * a i)]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq i
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
    nlinarith
  · simp only [n77_j8_abmp]
    refine tsum_congr fun ν ↦ ?_
    rw [n77_vv_Q_shift]

/-! ### Null boundary vectors -/

/-- `Q(x + z) = Q(x) + Q(z) + B(x, z)`. -/
lemma n77_j8_Q_add {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x z : Fin n → ℝ) : n77_vv_Q A (x + z) = n77_vv_Q A x + n77_vv_Q A z + n77_vv_B A x z := by
  have := n77_vv_Q_comb hA 1 1 x z
  simpa using this

/-- `B(c, c) = 2Q(c)`. -/
lemma n77_j8_B_self {n : ℕ} (A : Fin n → Fin n → ℝ) (c : Fin n → ℝ) :
    n77_vv_B A c c = 2 * n77_vv_Q A c := by
  simp only [n77_vv_Q]; ring

/-- The coefficient of the lower bound in `n77_j8_null_core`. -/
def n77_j8_k0 (α₀ q₁ δ : ℝ) : ℝ :=
  if q₁ < 0 then min (min (α₀ * (-q₁)) α₀) 1 else min (min (α₀ / 2) (δ / 2)) 1

lemma n77_j8_k0_pos {α₀ q₁ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ) : 0 < n77_j8_k0 α₀ q₁ δ := by
  unfold n77_j8_k0; split_ifs with h
  · exact lt_min (lt_min (mul_pos hα₀ (by linarith)) hα₀) one_pos
  · exact lt_min (lt_min (by positivity) (by positivity)) one_pos

/-- The arithmetic of the lower bound: `k₀(α + s + W) ≤ αs − α²q₁ + Q_w + N`. -/
lemma n77_j8_low {α s W Qw q₁ α₀ δ N : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ) (hq₁ : q₁ ≤ 0)
    (hα : α₀ ≤ α) (hs : 0 ≤ s) (hW : 0 ≤ W) (hQw : W - N ≤ Qw) (hnull : q₁ = 0 → δ ≤ s) :
    n77_j8_k0 α₀ q₁ δ * (α + s + W) ≤ α * s - α ^ 2 * q₁ + Qw + N := by
  have hk1 : n77_j8_k0 α₀ q₁ δ ≤ 1 := by
    unfold n77_j8_k0; split_ifs <;> exact min_le_right _ _
  have hk0 := n77_j8_k0_pos (q₁ := q₁) hα₀ hδ
  have hkW : n77_j8_k0 α₀ q₁ δ * W ≤ W := mul_le_of_le_one_left hW hk1
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα
  by_cases hq : q₁ < 0
  · have hk : n77_j8_k0 α₀ q₁ δ = min (min (α₀ * (-q₁)) α₀) 1 := by
      unfold n77_j8_k0; simp only [hq, ↓reduceIte]
    have hka : n77_j8_k0 α₀ q₁ δ ≤ α₀ * (-q₁) := by
      rw [hk]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hkb : n77_j8_k0 α₀ q₁ δ ≤ α₀ := by
      rw [hk]; exact (min_le_left _ _).trans (min_le_right _ _)
    have e1 : n77_j8_k0 α₀ q₁ δ * α ≤ α ^ 2 * (-q₁) := by
      calc n77_j8_k0 α₀ q₁ δ * α ≤ α₀ * (-q₁) * α := by gcongr
        _ ≤ α * (-q₁) * α := by gcongr; linarith
        _ = α ^ 2 * (-q₁) := by ring
    have e2 : n77_j8_k0 α₀ q₁ δ * s ≤ α * s := by
      calc n77_j8_k0 α₀ q₁ δ * s ≤ α₀ * s := by gcongr
        _ ≤ α * s := by gcongr
    nlinarith
  · have hq0 : q₁ = 0 := le_antisymm hq₁ (not_lt.1 hq)
    have hk : n77_j8_k0 α₀ q₁ δ = min (min (α₀ / 2) (δ / 2)) 1 := by
      unfold n77_j8_k0; simp only [hq, ↓reduceIte]
    have hka : n77_j8_k0 α₀ q₁ δ ≤ α₀ / 2 := by
      rw [hk]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hkb : n77_j8_k0 α₀ q₁ δ ≤ δ / 2 := by
      rw [hk]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hsδ : δ ≤ s := hnull hq0
    have e1 : n77_j8_k0 α₀ q₁ δ * α ≤ s / 2 * α := by
      calc n77_j8_k0 α₀ q₁ δ * α ≤ δ / 2 * α := by gcongr
        _ ≤ s / 2 * α := by gcongr
    have e2 : n77_j8_k0 α₀ q₁ δ * s ≤ α / 2 * s := by
      calc n77_j8_k0 α₀ q₁ δ * s ≤ α₀ / 2 * s := by gcongr
        _ ≤ α / 2 * s := by gcongr
    subst hq0
    nlinarith

/-- `Σᵢ|wᵢ| − n/(4μ) ≤ μ·Σᵢwᵢ²`. -/
lemma n77_j8_abs_le_mu {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (w : Fin n → ℝ) :
    ∑ i, |w i| - n / (4 * μ) ≤ μ * ∑ i, w i ^ 2 := by
  have h2 : ∀ i, |w i| - 1 / (4 * μ) ≤ μ * w i ^ 2 := fun i ↦ by
    have h0 : 0 ≤ μ * (|w i| - 1 / (2 * μ)) ^ 2 := by positivity
    have e : μ * (|w i| - 1 / (2 * μ)) ^ 2 = μ * w i ^ 2 - |w i| + 1 / (4 * μ) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h3
  have : (n : ℝ) * (1 / (4 * μ)) = n / (4 * μ) := by ring
  linarith

/-- **The exponent along a null boundary ray.** For a Lorentzian form, `Q(c₁) ≤ 0`, `c₂` null,
`B(c₁, c₂) < 0` and `δ > 0`: on `B(c₁, y) ≥ 0`, `B(c₂, y) ≤ −δ` (and `B(c₁, y) ≥ δ` if `c₁` is
null too), `Q(y) ≥ κ·Σᵢ|yᵢ| − K`. -/
theorem n77_j8_null_core {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : n77_vv_lorentz A)
    {c₁ c₂ : Fin n → ℝ} (hq₁ : n77_vv_Q A c₁ ≤ 0) (hq₂ : n77_vv_Q A c₂ = 0)
    (hb : n77_vv_B A c₁ c₂ < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ K : ℝ, 0 < κ ∧ ∀ y : Fin n → ℝ, 0 ≤ n77_vv_B A c₁ y → n77_vv_B A c₂ y ≤ -δ →
      (n77_vv_Q A c₁ = 0 → δ ≤ n77_vv_B A c₁ y) → κ * ∑ i, |y i| ≤ n77_vv_Q A y + K := by
  have hs := hA.1
  -- the positive definite complement `W = c₁^⊥ ∩ c₂^⊥`
  have hW : IsClosed {w : Fin n → ℝ | n77_vv_B A c₁ w = 0 ∧ n77_vv_B A c₂ w = 0} :=
    (isClosed_eq (n77_vv_B_cont A c₁) continuous_const).inter
      (isClosed_eq (n77_vv_B_cont A c₂) continuous_const)
  have hWs : ∀ w ∈ {w : Fin n → ℝ | n77_vv_B A c₁ w = 0 ∧ n77_vv_B A c₂ w = 0}, ∀ t : ℝ,
      0 < t → t • w ∈ {w : Fin n → ℝ | n77_vv_B A c₁ w = 0 ∧ n77_vv_B A c₂ w = 0} := by
    intro w hw t _
    simp only [Set.mem_ofPred_eq, n77_vv_B_smul_right, hw.1, hw.2, mul_zero, and_self]
  have hz : n77_vv_Q A (c₁ + c₂) < 0 := by rw [n77_j8_Q_add hs]; linarith
  have hWp : ∀ w ∈ {w : Fin n → ℝ | n77_vv_B A c₁ w = 0 ∧ n77_vv_B A c₂ w = 0}, w ≠ 0 →
      0 < n77_vv_Q A w := by
    intro w hw hw0
    refine hA.2 _ w hz ?_ hw0
    rw [n77_vv_B_add_left, hw.1, hw.2, add_zero]
  obtain ⟨μ, hμ, hμW⟩ := n77_j8_cone_unif A hW hWs hWp
  obtain ⟨bb, hbb⟩ : ∃ x, x = n77_vv_B A c₁ c₂ := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁d⟩ : ∃ x, x = n77_vv_Q A c₁ := ⟨_, rfl⟩
  rw [← hbb] at hb
  rw [← hq₁d] at hq₁ ⊢
  have hnb : 0 < -bb := by linarith
  have hbb0 : bb ≠ 0 := hb.ne
  obtain ⟨C₁, hC₁d⟩ : ∃ x, x = ∑ i, |c₁ i| := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂d⟩ : ∃ x, x = ∑ i, |c₂ i| := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := hC₁d ▸ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hC₂ : 0 ≤ C₂ := hC₂d ▸ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨D, hDd⟩ : ∃ x, x = (1 + 2 * (-q₁)) * C₂ / (-bb) := ⟨_, rfl⟩
  have hD : 0 ≤ D := by
    have : 0 ≤ -q₁ := by linarith
    rw [hDd]; positivity
  obtain ⟨α₀, hα₀d⟩ : ∃ x, x = δ / (-bb) := ⟨_, rfl⟩
  have hα₀ : 0 < α₀ := by rw [hα₀d]; positivity
  have hk₀ := n77_j8_k0_pos (q₁ := q₁) hα₀ hδ
  refine ⟨n77_j8_k0 α₀ q₁ δ / (C₁ + D + 1), n / (4 * μ), by positivity,
    fun y hy₁ hy₂ hnull ↦ ?_⟩
  obtain ⟨s, hsd⟩ : ∃ x, x = n77_vv_B A c₁ y := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ x, x = -n77_vv_B A c₂ y := ⟨_, rfl⟩
  rw [← hsd] at hy₁ hnull
  have ht : δ ≤ t := by rw [htd]; linarith
  set α := t / (-bb) with hαd
  set β := (s - 2 * α * q₁) / bb with hβd
  have hα : α₀ ≤ α := by rw [hαd, hα₀d]; gcongr
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα
  have hβb : β * bb = s - 2 * α * q₁ := by rw [hβd]; field_simp
  have hαb : α * bb = -t := by rw [hαd]; field_simp
  set w : Fin n → ℝ := y + (-α) • c₁ + (-β) • c₂ with hwd
  have hy : y = (α • c₁ + β • c₂) + w := by
    ext i; simp only [hwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hB₂₁ : n77_vv_B A c₂ c₁ = bb := by rw [n77_vv_B_symm hs c₂ c₁, hbb]
  have hw₁ : n77_vv_B A c₁ w = 0 := by
    rw [hwd, n77_vv_B_add_right hs, n77_vv_B_add_right hs, n77_vv_B_smul_right,
      n77_vv_B_smul_right, n77_j8_B_self, ← hsd, ← hbb, ← hq₁d]
    linear_combination -hβb
  have hw₂ : n77_vv_B A c₂ w = 0 := by
    rw [hwd, n77_vv_B_add_right hs, n77_vv_B_add_right hs, n77_vv_B_smul_right,
      n77_vv_B_smul_right, n77_j8_B_self A c₂, hq₂, hB₂₁]
    linear_combination htd - hαb
  -- `Q(y) = αs − α²q₁ + Q(w)`
  have hQ : n77_vv_Q A y = α * s - α ^ 2 * q₁ + n77_vv_Q A w := by
    have hBw : n77_vv_B A (α • c₁ + β • c₂) w = 0 := by
      rw [n77_vv_B_add_left, n77_vv_B_smul_left, n77_vv_B_smul_left, hw₁, hw₂]; ring
    rw [hy, n77_j8_Q_add hs, hBw, n77_vv_Q_comb hs, hq₂, ← hq₁d, ← hbb]
    linear_combination α * hβb
  -- `Q(w) ≥ Σ|wᵢ| − n/(4μ)`
  have hQw : ∑ i, |w i| - n / (4 * μ) ≤ n77_vv_Q A w :=
    (n77_j8_abs_le_mu hμ w).trans (hμW w ⟨hw₁, hw₂⟩)
  -- `Σ|yᵢ| ≤ (C₁ + D + 1)(α + s + Σ|wᵢ|)`
  have hsq : 0 ≤ s - 2 * α * q₁ := by nlinarith
  have hβabs : |β| = (s - 2 * α * q₁) / (-bb) := by
    rw [hβd, abs_div, abs_of_nonneg hsq, abs_of_neg hb]
  have hW0 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hyabs : ∑ i, |y i| ≤ (C₁ + D + 1) * (α + s + ∑ i, |w i|) := by
    have h1 : ∀ i, |y i| ≤ α * |c₁ i| + |β| * |c₂ i| + |w i| := fun i ↦ by
      have e : y i = α * c₁ i + β * c₂ i + w i := by
        conv_lhs => rw [hy]
        simp
      rw [e]
      calc |α * c₁ i + β * c₂ i + w i| ≤ |α * c₁ i + β * c₂ i| + |w i| := abs_add_le _ _
        _ ≤ |α * c₁ i| + |β * c₂ i| + |w i| := by gcongr; exact abs_add_le _ _
        _ = α * |c₁ i| + |β| * |c₂ i| + |w i| := by
          rw [abs_mul, abs_mul, abs_of_pos hα0]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hC₁d, ← hC₂d] at h2
    have hp : 0 ≤ -q₁ := by linarith
    have key : s - 2 * α * q₁ ≤ (1 + 2 * (-q₁)) * (α + s) := by nlinarith
    have h3 : |β| * C₂ ≤ D * (α + s + ∑ i, |w i|) := by
      calc |β| * C₂ = (s - 2 * α * q₁) * (C₂ / (-bb)) := by rw [hβabs]; ring
        _ ≤ (1 + 2 * (-q₁)) * (α + s) * (C₂ / (-bb)) :=
          mul_le_mul_of_nonneg_right key (div_nonneg hC₂ hnb.le)
        _ = D * (α + s) := by rw [hDd]; ring
        _ ≤ D * (α + s + ∑ i, |w i|) := mul_le_mul_of_nonneg_left (by linarith) hD
    have h4 : α * C₁ ≤ C₁ * (α + s + ∑ i, |w i|) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hC₁
    calc ∑ i, |y i| ≤ α * C₁ + |β| * C₂ + ∑ i, |w i| := h2
      _ ≤ C₁ * (α + s + ∑ i, |w i|) + D * (α + s + ∑ i, |w i|) +
          1 * (α + s + ∑ i, |w i|) := by linarith [h3, h4, hW0, hα0, hy₁]
      _ = (C₁ + D + 1) * (α + s + ∑ i, |w i|) := by ring
  -- the lower bound and the conclusion
  have hlow := n77_j8_low hα₀ hδ hq₁ hα hy₁ hW0 hQw hnull
  rw [← hQ] at hlow
  have hCD : 0 < C₁ + D + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hCD]
  calc n77_j8_k0 α₀ q₁ δ * ∑ i, |y i|
      ≤ n77_j8_k0 α₀ q₁ δ * ((C₁ + D + 1) * (α + s + ∑ i, |w i|)) := by gcongr
    _ = (C₁ + D + 1) * (n77_j8_k0 α₀ q₁ δ * (α + s + ∑ i, |w i|)) := by ring
    _ ≤ (C₁ + D + 1) * (n77_vv_Q A y + n / (4 * μ)) := by gcongr
    _ = (n77_vv_Q A y + n / (4 * μ)) * (C₁ + D + 1) := by ring

end MockTheta.N77

end
