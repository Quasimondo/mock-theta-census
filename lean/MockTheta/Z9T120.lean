module

public import MockTheta.Z9Phi
import Mathlib.Tactic

/-!
# v110 Theorem 120 for the contours `Γ(δ₁, δ₂)`, and v118 Lemma P99 (ii)

Notation of v110 and `MockTheta.Z9Phi`. `Γ(δ₁, δ₂)` is the boundary of the cone
`y₀ + i(bℝ₊ + b⁻¹ℝ₊)`, `y₀ = c_b − i(δ₁b + δ₂/b)`, `0 < δ₁, δ₂ ≤ ½`: it comes in along
`y₀ + ibℝ₊` and leaves along `y₀ + (i/b)ℝ₊` (`z9_IGamma`).

The proof is that of v110 with parallelograms in place of circular arcs: the boundary of the
parallelogram `y₀ + [0, K+1]·(i/b) + [0, K+1]·(ib)` avoids the poles `c_b + i(mb + n/b)` by
a fixed margin, the residue theorem on the parallelogram (`pgramInt_div_eq_sum_residues`) gives
the sum of the residues with `m, n ≤ K`, and on its two far sides `F` decays like a Gaussian by
Lemma P90 (ii) (`z9_norm_F_le`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic

noncomputable section

namespace MockTheta.Z9

open MockTheta.V118C MockTheta.Z7
open scoped Real

variable {x : ℂ}

/-- The apex `y₀ = c_b − i(δ₁b + δ₂/b)` of `Γ(δ₁, δ₂)`. -/
def z9_y0 (x : ℂ) (δ₁ δ₂ : ℝ) : ℂ := z7_cb x - I * (δ₁ * z9_b x + δ₂ / z9_b x)

/-- The direction `i/b` of the outgoing ray. -/
def z9_e1 (x : ℂ) : ℂ := I / z9_b x

/-- The direction `ib` of the incoming ray. -/
def z9_e2 (x : ℂ) : ℂ := I * z9_b x

/-- `∫_{Γ(δ₁,δ₂)} F(y) dy`: in along `y₀ + ibℝ₊`, out along `y₀ + (i/b)ℝ₊`. -/
def z9_IGamma (x u : ℂ) (δ₁ δ₂ : ℝ) : ℂ :=
  (∫ σ in Ioi (0 : ℝ), z9_F x u (z9_y0 x δ₁ δ₂ + σ * z9_e1 x) * z9_e1 x) -
    ∫ τ in Ioi (0 : ℝ), z9_F x u (z9_y0 x δ₁ δ₂ + τ * z9_e2 x) * z9_e2 x

lemma z9_y0_add (hx : 0 < x.im) (δ₁ δ₂ σ τ : ℝ) :
    z9_y0 x δ₁ δ₂ + σ * z9_e1 x + τ * z9_e2 x = z9_pt x (1 / 2 - δ₁ + τ) (1 / 2 - δ₂ + σ) := by
  have hb := z9_b_ne_zero hx
  simp only [z9_y0, z9_e1, z9_e2, z9_pt, z7_cb]
  rw [show Complex.sqrt x = z9_b x from rfl]
  push_cast; field_simp; ring

lemma z9_e_div (hx : 0 < x.im) : z9_e2 x / z9_e1 x = x := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [z9_e2, z9_e1]; generalize z9_b x = c at hb h2 ⊢; subst h2; field_simp

/-! ### Lower bounds on the lines of the parallelograms -/

/-- On the lines `τ ∈ ℕ` and `σ ∈ ℕ` through the cone, all factors `1 − w̃Q̃ⁿ` of `D` are at
least a fixed `δ ∈ (0, 1]`. -/
lemma z9_line_lower (hx : 0 < x.im) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1 / 2) (h2 : 0 < δ₂)
    (h2' : δ₂ ≤ 1 / 2) : ∃ δ > 0, δ ≤ 1 ∧
      (∀ (t₀ : ℕ) (σ : ℝ) (n : ℕ),
        δ ≤ ‖1 - z9_aD x (z9_pt x (1 / 2 - δ₁ + t₀) (1 / 2 - δ₂ + σ)) * z9_Qt x ^ n‖) ∧
      (∀ (s₀ : ℕ) (τ : ℝ) (n : ℕ),
        δ ≤ ‖1 - z9_aD x (z9_pt x (1 / 2 - δ₁ + τ) (1 / 2 - δ₂ + s₀)) * z9_Qt x ^ n‖) := by
  obtain ⟨c, hc, hcl⟩ := z9_exists_lower hx (α := 1 - δ₁) (by linarith) (by linarith)
  have hlam := z9_lam_pos hx
  have he : 0 < 1 - Real.exp (-(z9_lam x * δ₂)) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hlam h2)); linarith
  refine ⟨min (min 1 c) (1 - Real.exp (-(z9_lam x * δ₂))),
    lt_min (lt_min one_pos hc) he, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · intro t₀ σ n
    refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
    rw [z9_aD_mul_pow hx]
    convert hcl ((1 / 2 - δ₂ + σ) - n - 1 / 2) using 3
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨t₀, by push_cast; ring⟩
  · intro s₀ τ n
    rw [z9_aD_mul_pow hx]
    refine (min_le_right _ _).trans (z9_norm_one_sub_exp_ge ?_)
    rw [add_re,
      show (2 * π * I * (((1 / 2 - δ₂ + s₀ : ℝ) : ℂ) - n - 1 / 2) / x) =
        2 * π * I * (((s₀ : ℝ) - n - δ₂ : ℝ) : ℂ) / x by push_cast; ring, z9_re_div]
    have h0 : (2 * π * I * (((1 / 2 - δ₁ + τ : ℝ) : ℂ) + 1 / 2)).re = 0 := by
      rw [show (2 * π * I * (((1 / 2 - δ₁ + τ : ℝ) : ℂ) + 1 / 2)) =
        ((2 * π * (1 - δ₁ + τ) : ℝ) : ℂ) * I by push_cast; ring]
      simp
    rw [h0, zero_add, abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    rcases le_or_gt (n : ℝ) (s₀ - 1) with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · have : (s₀ : ℝ) ≤ n := by
        have : (s₀ : ℤ) < n + 1 := by exact_mod_cast (by linarith : (s₀ : ℝ) < n + 1)
        exact_mod_cast (by omega : (s₀ : ℤ) ≤ n)
      rw [abs_of_neg (by linarith)]; linarith

/-- `−at² + ct ≤ −(a/2)t² + c²/(2a)`. -/
lemma z9_quad_le {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    -(a * t ^ 2) + c * t ≤ -(a / 2 * t ^ 2) + c ^ 2 / (2 * a) := by
  have h : 0 ≤ (a * t - c) ^ 2 / (2 * a) := by positivity
  have e : (a * t - c) ^ 2 / (2 * a) = a / 2 * t ^ 2 - c * t + c ^ 2 / (2 * a) := by
    field_simp; ring
  linarith

/-- A Gaussian bound for `F` at the points `i(Mb + N/b)`, `M, N ≥ 0`, where all factors of
`D` are at least `δ`. -/
lemma z9_norm_F_le_gauss (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
      (∀ n : ℕ, δ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ n‖) →
      ‖z9_F x u (z9_pt x M N)‖ ≤
        C * Real.exp (-(π / 4 * x.im * M ^ 2) - z9_lam x / 8 * N ^ 2) := by
  have hlam := z9_lam_pos hx
  have hA : 0 < π / 2 * x.im := by have := Real.pi_pos; positivity
  have hB : 0 < z9_lam x / 4 := by positivity
  set c₁ := 2 * π * ‖u‖ * ‖z9_b x‖
  set c₂ := z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖
  have hK : 0 < z9_K x := by
    unfold z9_K
    have := qPochhammerInf_norm_pos (z9_norm_Qt_lt_one hx)
    have : 0 < Real.sqrt ‖z9_Qt x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Qt_ne_zero x))
    positivity
  have hC : 0 < z9_K x / δ ^ 2 * Real.exp (c₁ ^ 2 / (2 * (π / 2 * x.im)) +
      c₂ ^ 2 / (2 * (z9_lam x / 4))) := by positivity
  refine ⟨_, hC, fun M N hM hN hδ ↦ ?_⟩
  refine (z9_norm_F_le hx u hM hN hδ0 hδ1 hδ).trans ?_
  have q1 := z9_quad_le hA c₁ M
  have q2 := z9_quad_le hB c₂ N
  have hexp : Real.exp (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 + c₁ * M + c₂ * N) ≤
      Real.exp (c₁ ^ 2 / (2 * (π / 2 * x.im)) + c₂ ^ 2 / (2 * (z9_lam x / 4))) *
      Real.exp (-(π / 4 * x.im * M ^ 2) - z9_lam x / 8 * N ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : π / 2 * x.im / 2 = π / 4 * x.im := by ring
    have e2 : z9_lam x / 4 / 2 = z9_lam x / 8 := by ring
    rw [e1] at q1; rw [e2] at q2
    linarith
  calc z9_K x / δ ^ 2 * Real.exp (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 +
        2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N)
      ≤ z9_K x / δ ^ 2 * (Real.exp (c₁ ^ 2 / (2 * (π / 2 * x.im)) +
          c₂ ^ 2 / (2 * (z9_lam x / 4))) *
          Real.exp (-(π / 4 * x.im * M ^ 2) - z9_lam x / 8 * N ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (div_pos hK (pow_pos hδ0 2)).le
    _ = _ := by ring

/-! ### The residue theorem on the parallelograms -/

lemma z9_Qt_inf_ne_zero (hx : 0 < x.im) : qPochhammerInf (z9_Qt x) (z9_Qt x) ≠ 0 :=
  qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) fun i h ↦ by
    have h1 := congrArg norm h
    rw [norm_mul, norm_pow, norm_one, ← pow_succ'] at h1
    exact absurd h1 (pow_lt_one₀ (norm_nonneg _) (z9_norm_Qt_lt_one hx) (Nat.succ_ne_zero i)).ne

lemma z9_F_eq (x u : ℂ) : z9_F x u = fun y ↦ z9_N x y * z9_gauss u y / z9_D x y :=
  funext fun y ↦ by rw [z9_F, z9_Phi, div_mul_eq_mul_div]

/-- The residue theorem on the parallelogram `y₀ + [0, K+1](i/b) + [0, K+1](ib)`: its boundary
integral is the sum of the terms `m, n ≤ K` of the closed form. -/
theorem z9_pgramInt_eq_sum (hx : 0 < x.im) (u : ℂ) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1 / 2)
    (h2 : 0 < δ₂) (h2' : δ₂ ≤ 1 / 2) (K : ℕ) :
    pgramInt (z9_F x u) (z9_y0 x δ₁ δ₂) (z9_e1 x) (z9_e2 x) (K + 1) (K + 1) =
      ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1), z9_term x u m n := by
  set f : ℕ × ℕ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ) + δ₂, (p.2 : ℝ) + δ₁) with hf
  set Z := (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).image f with hZ
  have hpt : ∀ n m : ℕ, z9_y0 x δ₁ δ₂ + (((n : ℝ) + δ₂ : ℝ) : ℂ) * z9_e1 x +
      (((m : ℝ) + δ₁ : ℝ) : ℂ) * z9_e2 x = z9_pt x (m + 1 / 2) (n + 1 / 2) := fun n m ↦ by
    rw [z9_y0_add hx]; congr 1 <;> ring
  have hderiv : ∀ m n : ℕ, deriv (z9_D x) (z9_pt x (m + 1 / 2) (n + 1 / 2)) =
      -(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
        qPochhammerInf (z9_Qt x) (z9_Qt x)) := fun m n ↦ (z9_hasDerivAt_D_pole hx m n).deriv
  have hinj : Set.InjOn f ↑(Finset.range (K + 1) ×ˢ Finset.range (K + 1)) := by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simp only [hf, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at h
    rw [h.1, h.2]
  have hK1 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  rw [z9_F_eq, pgramInt_div_eq_sum_residues (G := fun y ↦ z9_N x y * z9_gauss u y)
    (by rw [z9_e_div hx]; exact hx) hK1 hK1
    (fun y ↦ ((z9_differentiable_N hx) y).mul ((z9_differentiable_gauss u) y))
    (z9_differentiable_D hx) Z]
  · rw [hZ, Finset.sum_image hinj, Finset.mul_sum, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hf]
    rw [hpt, hderiv, z9_residue hx u m n]
  · intro z hz
    obtain ⟨⟨n, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hn : (n : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hp.1
    have hm : (m : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hp.2
    simp only [hf]
    refine ⟨by positivity, by linarith, by positivity, by linarith⟩
  · intro z hz
    obtain ⟨⟨n, m⟩, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hf]
    rw [hpt, z9_D, qPochhammerInf_eq_zero_iff _ (z9_norm_Qt_lt_one hx)]
    exact ⟨n, by rw [z9_aD_pole hx]; exact inv_mul_cancel₀ (pow_ne_zero _ (z9_Qt_ne_zero x))⟩
  · intro z hz
    obtain ⟨⟨n, m⟩, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hf]
    rw [hpt, hderiv]
    have hb := z9_b_ne_zero hx
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hq := qPochhammer_inv_pow (z9_Qt_ne_zero x) n
    have hq' : qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (qPochhammer_self_ne_zero (z9_norm_Qt_lt_one hx) n) hq.symm
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (by simp [hpi]) hb))
      (mul_ne_zero hq' (z9_Qt_inf_ne_zero hx))
  · intro s hs t ht h0
    rw [z9_y0_add hx] at h0
    obtain ⟨n, k, hn, hk⟩ := z9_D_eq_zero hx h0
    have hk1 : (1 : ℤ) ≤ k := by
      have : (0 : ℝ) < k := by linarith [ht.1]
      have : (0 : ℤ) < k := by exact_mod_cast this
      omega
    refine Finset.mem_image.2 ⟨(n, (k - 1).toNat), ?_, ?_⟩
    · have hkc : (((k - 1).toNat : ℕ) : ℝ) = k - 1 := by
        have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      simp only [Finset.mem_product, Finset.mem_range]
      constructor
      · have : (n : ℝ) < K + 1 := by linarith [hs.2]
        exact_mod_cast this
      · have : (((k - 1).toNat : ℕ) : ℝ) < K + 1 := by rw [hkc]; linarith [ht.2]
        exact_mod_cast this
    · have hkc : (((k - 1).toNat : ℕ) : ℝ) = k - 1 := by
        have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      simp only [hf, hkc, Prod.mk.injEq]
      constructor <;> linarith

/-! ### The sum of the residues -/

/-- `(−1)^{mn} = (1 + (−1)ⁿ)/2 + (1 − (−1)ⁿ)/2·(−1)^m`. -/
lemma z9_neg_one_pow_mul (m n : ℕ) :
    ((-1 : ℂ)) ^ (m * n) = (1 + (-1) ^ n) / 2 + (1 - (-1) ^ n) / 2 * (-1) ^ m := by
  rw [mul_comm, pow_mul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]; simp
  · rw [h.neg_one_pow]; ring

/-- The square partial sums of `Σ_{m,n} (−1)^{mn}a_m c_n` tend to
`Ap(Cp + Cm)/2 + Am(Cp − Cm)/2`, `A_± = Σ(±1)^m a_m`, `C_± = Σ(±1)ⁿc_n`. -/
lemma z9_tendsto_double {a c : ℕ → ℂ} {Ap Am Cp Cm : ℂ} (ha : HasSum a Ap)
    (ha' : HasSum (fun m ↦ (-1) ^ m * a m) Am) (hc : HasSum c Cp)
    (hc' : HasSum (fun n ↦ (-1) ^ n * c n) Cm) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
      (-1) ^ (m * n) * a m * c n) atTop (𝓝 (Ap * ((Cp + Cm) / 2) + Am * ((Cp - Cm) / 2))) := by
  have hs : ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
      (-1) ^ (m * n) * a m * c n =
      (∑ m ∈ Finset.range (K + 1), a m) * ((∑ n ∈ Finset.range (K + 1), c n +
        ∑ n ∈ Finset.range (K + 1), (-1) ^ n * c n) / 2) +
      (∑ m ∈ Finset.range (K + 1), (-1) ^ m * a m) * ((∑ n ∈ Finset.range (K + 1), c n -
        ∑ n ∈ Finset.range (K + 1), (-1) ^ n * c n) / 2) := fun K ↦ by
    simp only [z9_neg_one_pow_mul, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp only [hs]
  have t : ∀ {f : ℕ → ℂ} {L : ℂ}, HasSum f L →
      Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range (K + 1), f i) atTop (𝓝 L) := fun h ↦
    h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact ((t ha).mul (((t hc).add (t hc')).div_const 2)).add
    ((t ha').mul (((t hc).sub (t hc')).div_const 2))

lemma z9_norm_r_lt_one (hx : 0 < x.im) : ‖z7_r x‖ < 1 := by
  rw [z7_r, norm_exp, Real.exp_lt_one_iff]
  have : (π * I * x / 2).re = -(π * x.im) / 2 := by simp [mul_re]
  rw [this]; nlinarith [Real.pi_pos]

/-- The square partial sums of the residue terms tend to the closed form `𝓡(u)` of
Theorem 120. -/
theorem z9_tendsto_sum_term (hx : 0 < x.im) (u : ℂ) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
      z9_term x u m n) atTop (𝓝 (z7_R120 x u)) := by
  have hr0 : z7_r x ≠ 0 := exp_ne_zero _
  have hr := z9_norm_r_lt_one hx
  have ht0 : crt x ≠ 0 := crt_ne_zero x
  have ht := norm_crt_lt_one hx
  set a : ℕ → ℂ := fun m ↦ z7_r x ^ (m ^ 2) * z7_Y x u ^ m / qPochhammer (z7_r x ^ 4)
    (z7_r x ^ 4) m
  set c : ℕ → ℂ := fun n ↦ crt x ^ (n ^ 2) * z7_Yt x u ^ n / qPochhammer (crt x ^ 4)
    (crt x ^ 4) n
  have ha := hasSum_cωq hr0 hr (z7_Y x u)
  have ha' : HasSum (fun m ↦ (-1) ^ m * a m) (cωq (z7_r x) (-z7_Y x u)) := by
    convert hasSum_cωq hr0 hr (-z7_Y x u) using 1
    ext m; simp only [a]; rw [neg_pow]; ring
  have hc := hasSum_cωq ht0 ht (z7_Yt x u)
  have hc' : HasSum (fun n ↦ (-1) ^ n * c n) (cωq (crt x) (-z7_Yt x u)) := by
    convert hasSum_cωq ht0 ht (-z7_Yt x u) using 1
    ext n; simp only [c]; rw [neg_pow]; ring
  have h := (z9_tendsto_double ha ha' hc hc').const_mul
    (-I * z9_b x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
      (z7_Pq x / z7_Pq (-1 / x)))
  convert h using 1
  · ext K
    simp only [z9_term, Finset.mul_sum]
  · rw [z7_R120, z9_b]
    simp only [cE, cO]
    ring_nf

/-! ### Theorem 120 for `Γ(δ₁, δ₂)` -/

lemma z9_continuousAt_F (hx : 0 < x.im) (u : ℂ) {y : ℂ}
    (hD : ∀ i : ℕ, z9_aD x y * z9_Qt x ^ i ≠ 1) : ContinuousAt (z9_F x u) y := by
  rw [z9_F_eq]
  exact (((z9_differentiable_N hx) y).continuousAt.mul
    ((z9_differentiable_gauss u) y).continuousAt).div ((z9_differentiable_D hx) y).continuousAt
    (qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) hD)

lemma z9_ne_one_of_le {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (h : δ ≤ ‖1 - w‖) : w ≠ 1 := fun e ↦ by
  rw [e, sub_self, norm_zero] at h; linarith

/-- `(K + 1)e^{−a(K+1)²} → 0`. -/
lemma z9_tendsto_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1) * Real.exp (-(a * ((K : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ ↦ 1 / (a * ((K : ℝ) + 1))) atTop (𝓝 0) := by
    have : Tendsto (fun K : ℕ ↦ a * ((K : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact this.inv_tendsto_atTop.congr fun K ↦ by simp only [Pi.inv_apply, one_div]
  refine squeeze_zero (fun K ↦ by positivity) (fun K ↦ ?_) h1
  have ht : (0 : ℝ) < K + 1 := by positivity
  have he := Real.add_one_le_exp (a * ((K : ℝ) + 1) ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith [mul_pos ha ht]

/-- **Theorem 120 of v110** for the contours `Γ(δ₁, δ₂)`, `0 < δ₁, δ₂ ≤ ½`:
`∫_{Γ(δ₁,δ₂)} F(y) dy = 𝓡(u)`, the closed form
`−ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[EẼ + EÕ + OẼ − OÕ]` (`z7_R120`).

[formalises: v110 Theorem 120 (the contours Γ(δ₁, δ₂))]

Scope: `Im x > 0`, every `u ∈ ℂ`, `b = x^{1/2}` principal (`Complex.sqrt`),
`Φ_b = N/D` by its product formula (`z9_Phi`), `F(y) = Φ_b(y)e^{−πiy²/2 + 2πiuy}` (`z9_F`);
`∫_Γ` is `∫₀^∞ F(y₀ + σi/b)(i/b) dσ − ∫₀^∞ F(y₀ + τib)(ib) dτ` (`z9_IGamma`; both integrals
converge absolutely, `Integrable` is proved on the way). The contours `C(y₀; θ₁, θ₂)` are not
covered. Proof as in the text, with parallelograms `y₀ + [0, K+1](i/b) + [0, K+1](ib)` instead
of circular arcs; no inversion relation is needed for `Γ`. -/
theorem z9_theorem120_Gamma (hx : 0 < x.im) (u : ℂ) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ ≤ 1 / 2) (h2 : 0 < δ₂) (h2' : δ₂ ≤ 1 / 2) :
    z9_IGamma x u δ₁ δ₂ = z7_R120 x u := by
  obtain ⟨δ, hδ0, hδ1, hL1, hL2⟩ := z9_line_lower hx h1 h1' h2 h2'
  obtain ⟨C, hC, hFb⟩ := z9_norm_F_le_gauss hx u hδ0 hδ1
  set A := π / 4 * x.im with hA_def
  set B := z9_lam x / 8 with hB_def
  have hA : 0 < A := by have := Real.pi_pos; positivity
  have hB : 0 < B := by have := z9_lam_pos hx; positivity
  set y₀ := z9_y0 x δ₁ δ₂
  set e₁ := z9_e1 x
  set e₂ := z9_e2 x
  -- `F` on the lines `τ = t₀ ∈ ℕ` and `σ = s₀ ∈ ℕ`
  have hb1 : ∀ (t₀ : ℕ) (σ : ℝ), 0 ≤ σ → ‖z9_F x u (y₀ + σ * e₁ + (t₀ : ℝ) * e₂)‖ ≤
      C * Real.exp (-(A * (1 / 2 - δ₁ + t₀) ^ 2) - B * (1 / 2 - δ₂ + σ) ^ 2) := by
    intro t₀ σ hσ
    rw [z9_y0_add hx]
    exact hFb _ _ (by positivity) (by linarith) (hL1 t₀ σ)
  have hb2 : ∀ (s₀ : ℕ) (τ : ℝ), 0 ≤ τ → ‖z9_F x u (y₀ + (s₀ : ℝ) * e₁ + τ * e₂)‖ ≤
      C * Real.exp (-(A * (1 / 2 - δ₁ + τ) ^ 2) - B * (1 / 2 - δ₂ + s₀) ^ 2) := by
    intro s₀ τ hτ
    rw [z9_y0_add hx]
    exact hFb _ _ (by linarith) (by positivity) (hL2 s₀ τ)
  have hc1 : ∀ (t₀ : ℕ) (σ : ℝ), ContinuousAt (z9_F x u) (y₀ + σ * e₁ + (t₀ : ℝ) * e₂) :=
    fun t₀ σ ↦ by
      rw [z9_y0_add hx]
      exact z9_continuousAt_F hx u fun i ↦ z9_ne_one_of_le hδ0 (hL1 t₀ σ i)
  have hc2 : ∀ (s₀ : ℕ) (τ : ℝ), ContinuousAt (z9_F x u) (y₀ + (s₀ : ℝ) * e₁ + τ * e₂) :=
    fun s₀ τ ↦ by
      rw [z9_y0_add hx]
      exact z9_continuousAt_F hx u fun i ↦ z9_ne_one_of_le hδ0 (hL2 s₀ τ i)
  -- the two rays
  set f₁ : ℝ → ℂ := fun σ ↦ z9_F x u (y₀ + σ * e₁) * e₁ with hf₁
  set f₂ : ℝ → ℂ := fun τ ↦ z9_F x u (y₀ + τ * e₂) * e₂ with hf₂
  have hr1 : ∀ σ : ℝ, y₀ + σ * e₁ = y₀ + σ * e₁ + ((0 : ℕ) : ℝ) * e₂ := fun σ ↦ by simp
  have hr2 : ∀ τ : ℝ, y₀ + τ * e₂ = y₀ + ((0 : ℕ) : ℝ) * e₁ + τ * e₂ := fun τ ↦ by simp
  have hint1 : IntegrableOn f₁ (Ioi 0) := by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq hB).const_mul (C * ‖e₁‖)).integrableOn)
      ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun σ _ ↦ ?_) measurableSet_Ioi
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have := hc1 0 σ
      rw [← hr1] at this
      exact this.comp (f := fun σ : ℝ ↦ y₀ + σ * e₁) (by fun_prop)
    · simp only [hf₁, norm_mul]
      have h := hb1 0 σ (le_of_lt hσ)
      rw [← hr1] at h
      have : Real.exp (-(A * (1 / 2 - δ₁ + ((0 : ℕ) : ℝ)) ^ 2) - B * (1 / 2 - δ₂ + σ) ^ 2) ≤
          Real.exp (-B * σ ^ 2) := Real.exp_le_exp.2 (by
            have : σ ^ 2 ≤ (1 / 2 - δ₂ + σ) ^ 2 := by nlinarith [mem_Ioi.1 hσ]
            nlinarith [sq_nonneg (1 / 2 - δ₁ + ((0 : ℕ) : ℝ))])
      calc ‖z9_F x u (y₀ + σ * e₁)‖ * ‖e₁‖ ≤ C * Real.exp (-B * σ ^ 2) * ‖e₁‖ := by
            gcongr; linarith [mul_le_mul_of_nonneg_left this hC.le]
        _ = C * ‖e₁‖ * Real.exp (-B * σ ^ 2) := by ring
  have hint2 : IntegrableOn f₂ (Ioi 0) := by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq hA).const_mul (C * ‖e₂‖)).integrableOn)
      ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun τ _ ↦ ?_) measurableSet_Ioi
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have := hc2 0 τ
      rw [← hr2] at this
      exact this.comp (f := fun τ : ℝ ↦ y₀ + τ * e₂) (by fun_prop)
    · simp only [hf₂, norm_mul]
      have h := hb2 0 τ (le_of_lt hτ)
      rw [← hr2] at h
      have : Real.exp (-(A * (1 / 2 - δ₁ + τ) ^ 2) - B * (1 / 2 - δ₂ + ((0 : ℕ) : ℝ)) ^ 2) ≤
          Real.exp (-A * τ ^ 2) := Real.exp_le_exp.2 (by
            have : τ ^ 2 ≤ (1 / 2 - δ₁ + τ) ^ 2 := by nlinarith [mem_Ioi.1 hτ]
            nlinarith [sq_nonneg (1 / 2 - δ₂ + ((0 : ℕ) : ℝ))])
      calc ‖z9_F x u (y₀ + τ * e₂)‖ * ‖e₂‖ ≤ C * Real.exp (-A * τ ^ 2) * ‖e₂‖ := by
            gcongr; linarith [mul_le_mul_of_nonneg_left this hC.le]
        _ = C * ‖e₂‖ * Real.exp (-A * τ ^ 2) := by ring
  -- the far sides
  have hK1 : ∀ K : ℕ, (0 : ℝ) ≤ (K : ℝ) + 1 := fun K ↦ by positivity
  have hfar1 : Tendsto (fun K : ℕ ↦ segInt (z9_F x u) (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)
      (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) atTop (𝓝 0) := by
    have hl := (z9_tendsto_mul_exp hB).const_mul (C * ‖e₂‖)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun K ↦ ?_) hl
    have hle := norm_segInt_le (h := z9_F x u) (a := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)
      (c := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (B := C * Real.exp (-(B * ((K : ℝ) + 1) ^ 2))) fun t ht ↦ by
        have e : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + t * (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ +
            (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ - (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)) =
            y₀ + (((K + 1 : ℕ) : ℝ) : ℂ) * e₁ + ((t * ((K : ℝ) + 1) : ℝ) : ℂ) * e₂ := by
          push_cast; ring
        rw [e]
        refine (hb2 (K + 1) _ (mul_nonneg ht.1 (hK1 K))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
        push_cast
        nlinarith [mul_nonneg hA.le (sq_nonneg (1 / 2 - δ₁ + t * ((K : ℝ) + 1))),
          mul_nonneg hB.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₂)
            (by linarith [hK1 K] : (0 : ℝ) ≤ 1 / 2 - δ₂ + 2 * ((K : ℝ) + 1)))]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK1 K)] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring
  have hfar2 : Tendsto (fun K : ℕ ↦ segInt (z9_F x u) (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) atTop (𝓝 0) := by
    have hl := (z9_tendsto_mul_exp hA).const_mul (C * ‖e₁‖)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun K ↦ ?_) hl
    have hle := norm_segInt_le (h := z9_F x u) (a := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (c := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (B := C * Real.exp (-(A * ((K : ℝ) + 1) ^ 2))) fun t ht ↦ by
        have e : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ + t * (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ +
            (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ - (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) =
            y₀ + ((t * ((K : ℝ) + 1) : ℝ) : ℂ) * e₁ + (((K + 1 : ℕ) : ℝ) : ℂ) * e₂ := by
          push_cast; ring
        rw [e]
        refine (hb1 (K + 1) _ (mul_nonneg ht.1 (hK1 K))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
        push_cast
        nlinarith [mul_nonneg hB.le (sq_nonneg (1 / 2 - δ₂ + t * ((K : ℝ) + 1))),
          mul_nonneg hA.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₁)
            (by linarith [hK1 K] : (0 : ℝ) ≤ 1 / 2 - δ₁ + 2 * ((K : ℝ) + 1)))]
    have hc : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ -
        (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂) = (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ := by ring
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK1 K)] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring
  -- the limit of the parallelogram integrals
  have hlim : Tendsto (fun K : ℕ ↦ pgramInt (z9_F x u) y₀ e₁ e₂ ((K : ℝ) + 1) ((K : ℝ) + 1))
      atTop (𝓝 (z9_IGamma x u δ₁ δ₂)) := by
    have hK : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have t1 := intervalIntegral_tendsto_integral_Ioi 0 hint1 hK
    have t2 := intervalIntegral_tendsto_integral_Ioi 0 hint2 hK
    have hI : z9_IGamma x u δ₁ δ₂ = (∫ σ in Ioi (0 : ℝ), f₁ σ) - ∫ τ in Ioi (0 : ℝ), f₂ τ := rfl
    have := (t1.add hfar1).sub (t2.add hfar2)
    rw [add_zero, add_zero, ← hI] at this
    refine this.congr fun K ↦ ?_
    rw [pgramInt, segInt_add_mul _ y₀ e₁, segInt_add_mul _ y₀ e₂]
  exact tendsto_nhds_unique hlim ((z9_tendsto_sum_term hx u).congr fun K ↦
    (z9_pgramInt_eq_sum hx u h1 h1' h2 h2' K).symm)

/-- **Lemma P99 (ii) of v118** for the contours `Γ(δ₁, δ₂)`: at `u = ct/(2πb)`,
`∫_{Γ(δ₁,δ₂)} F(y) dy = e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c`.

Scope: `Im x > 0`, `c` real, `t = −2πix`, `b = x^{1/2}` principal, `0 < δ₁, δ₂ ≤ ½`;
`M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c)` (`cM`). Theorem 120 for `Γ` (`z9_theorem120_Gamma`) and the
evaluation of its right side (`MockTheta.Z7.lemmaP99_ii`). -/
theorem z9_lemmaP99_ii_Gamma (hx : 0 < x.im) (c : ℝ) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ ≤ 1 / 2) (h2 : 0 < δ₂) (h2' : δ₂ ≤ 1 / 2) :
    z9_IGamma x (c * z7_t x / (2 * π * z9_b x)) δ₁ δ₂ =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c := by
  rw [z9_theorem120_Gamma hx _ h1 h1' h2 h2', z9_b, lemmaP99_ii hx c]

/-- **Lemma P90 (i) of v110**: for `0 < |q| < 1`, `v ∈ ℂ` and `0 < δ ≤ 1` with
`δ ≤ |1 − vqⁿ|` for all `n ≥ 0`,
`|(v; q)∞| ≥ δ²·|q|^{1/2}·(|q|; |q|)∞²·exp((log⁺|v|)²/(2·log(1/|q|)))`.

[formalises: v110 Lemma P90 (i)]

Scope: over `ℂ` (the generic statement over a complete normed field is
`QSeries.Analytic.norm_qPochhammerInf_ge`). The text takes `δ = min(1, inf_n |1 − vqⁿ|)`; for
`δ = 0` its statement is empty, and for `δ > 0` that `δ` satisfies the hypotheses here. -/
theorem z9_lemmaP90_i {q v : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ : ∀ n : ℕ, δ ≤ ‖1 - v * q ^ n‖) :
    δ ^ 2 * Real.sqrt ‖q‖ * qPochhammerInf ‖q‖ ‖q‖ ^ 2 *
      Real.exp (max (Real.log ‖v‖) 0 ^ 2 / (2 * Real.log ‖q‖⁻¹)) ≤ ‖qPochhammerInf v q‖ :=
  norm_qPochhammerInf_ge hq0 hq hδ0 hδ1 hδ

end MockTheta.Z9
