module

public import MockTheta.N21Defs
import Mathlib.Tactic

/-!
# v12 Theorem C, step (G): the Fourier transform of `Φ_b` on the contours `Γ(δ₁, δ₂)`

Notation of `MockTheta.Z9Phi`, `MockTheta.Z9T120`, `MockTheta.N21Defs`. With
`E_w(y) = e^{−πiy² − 2πiwy}` (`n21_c_E`) and `Γ = Γ(δ₁, δ₂)` the boundary of the cone
`y₀ + i(bℝ₊ + b⁻¹ℝ₊)` (in along `y₀ + ibℝ₊`, out along `y₀ + (i/b)ℝ₊`), for `w = i(μb + n/b)`
with `n < −½`:

  `∫_Γ Φ_b(y)·E_w(y) dy = C_g·e^{−2πiwc_b}·Φ_b(w + c_b)`,
  `C_g = −ib·((q; q)_∞/(q̃; q̃)_∞)·e^{−πic_b²}` (`n21_c_fourier`),

the closing lemma of v12 §4.1 at `A = 1`. The proof is that of Theorem 120 of v110
(`MockTheta.Z9.z9_theorem120_Gamma`): the residue theorem on the parallelograms
`y₀ + [0, K+1](i/b) + [0, K+1](ib)`; the residues are the terms of the product of two
q-binomial series, `Σ_m (−1)^m q^{m(m−1)/2}(q·e^{2πwb})^m/(q; q)_m = (q·e^{2πwb}; q)_∞` (Euler)
and `Σ_n e^{2πwn/b}/(q̃; q̃)_n = 1/(e^{2πw/b}; q̃)_∞`; on the far sides the integrand decays like
`e^{−aM²}` and like `e^{−BN}`, `B = −λ(n + ½) > 0`.

`n21_c_bound` is the bound of `e^{−2πi(u′+w)²}·Φ_b(y)·E_w(y)` that is uniform in `μ`; it is used
again for the exchange of integrals in `MockTheta.N21CFubini`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 MockTheta.Z7 MockTheta.V118C QSeries.Modular

variable {x : ℂ}

/-- `E_w(y) = e^{−πiy² − 2πiwy}`. -/
def n21_c_E (w y : ℂ) : ℂ := cexp (-(π * I * y ^ 2) - 2 * π * I * w * y)

/-- The integrand `Φ_b(y)·E_w(y)` of the Fourier transform. -/
def n21_c_FE (x w y : ℂ) : ℂ := z9_Phi x y * n21_c_E w y

/-- `C_g = −ib·((q; q)_∞/(q̃; q̃)_∞)·e^{−πi·c_b²}`. -/
def n21_c_Cg (x : ℂ) : ℂ :=
  -I * z9_b x * ((z9_Q x; z9_Q x)_∞ / (z9_Qt x; z9_Qt x)_∞) * cexp (-(π * I * z7_cb x ^ 2))

/-- `∫_{Γ(δ₁,δ₂)} Φ_b(y)·E_w(y) dy`. -/
def n21_c_IG (x w : ℂ) (δ₁ δ₂ : ℝ) : ℂ :=
  (∫ σ in Ioi (0 : ℝ), n21_c_FE x w (z9_y0 x δ₁ δ₂ + σ * z9_e1 x) * z9_e1 x) -
    ∫ τ in Ioi (0 : ℝ), n21_c_FE x w (z9_y0 x δ₁ δ₂ + τ * z9_e2 x) * z9_e2 x

lemma n21_c_differentiable_E (w : ℂ) : Differentiable ℂ (n21_c_E w) := by
  unfold n21_c_E; fun_prop

/-- `Re(−2πi·w·y) = −2π·Im x·μM + λ·nN` at `w = i(μb + n/b)`, `y = i(Mb + N/b)`. -/
lemma n21_c_re_mul (hx : 0 < x.im) (μ n M N : ℝ) :
    (-(2 * π * I * z9_pt x μ n * z9_pt x M N)).re =
      -(2 * π * x.im * (μ * M)) + z9_lam x * (n * N) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have e1 : -(2 * π * I * z9_pt x μ n * z9_pt x M N) =
      ((2 * π * (μ * M) : ℝ) : ℂ) * (I * x) + ((2 * π * (μ * N + n * M) : ℝ) : ℂ) * I +
        2 * π * I * ((n * N : ℝ) : ℂ) / x := by
    rw [z9_pt, z9_pt]; generalize z9_b x = c at hb h2 ⊢; subst h2; push_cast; field_simp
    ring_nf; rw [I_sq]; ring
  rw [e1, add_re, add_re, re_ofReal_mul, re_ofReal_mul, z9_re_div]
  simp; ring

/-- The bound of `Φ_b·E_w` in the cone: for `M, N ≥ 0` and `0 < δ ≤ 1` below every
`|1 − w̃Q̃ⁿ|`, `|Φ_b(y)E_w(y)| ≤ Kδ⁻²·exp(−π·Im x·(M² + 2μM) + λ(n + ½)N)` at `w = (μ, n)`,
`y = (M, N)`. -/
lemma n21_c_norm_FE_le (hx : 0 < x.im) (μ n : ℝ) {M N δ : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ i : ℕ, δ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ i‖) :
    ‖n21_c_FE x (z9_pt x μ n) (z9_pt x M N)‖ ≤ z9_K x / δ ^ 2 *
      Real.exp (-(π * x.im * (M ^ 2 + 2 * μ * M)) + z9_lam x * (n + 1 / 2) * N) := by
  have h := z9_norm_F_le hx 0 hM hN hδ0 hδ1 hδ
  simp only [norm_zero, mul_zero, zero_mul, zero_div, add_zero] at h
  have e : n21_c_FE x (z9_pt x μ n) (z9_pt x M N) = z9_F x 0 (z9_pt x M N) *
      (cexp (-(π * I * z9_pt x M N ^ 2 / 2)) *
        cexp (-(2 * π * I * z9_pt x μ n * z9_pt x M N))) := by
    rw [n21_c_FE, z9_F, z9_gauss, n21_c_E, mul_assoc (z9_Phi x _), ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2; ring
  have hK : 0 ≤ z9_K x / δ ^ 2 := by
    unfold z9_K
    have := qPochhammerInf_norm_pos (z9_norm_Qt_lt_one hx)
    positivity
  rw [e, norm_mul, norm_mul, norm_exp, norm_exp, z9_re_quad hx, n21_c_re_mul hx,
    ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The master bound: `|e^{−2πi(u′+w)²}·Φ_b(y)·E_w(y)| ≤ C·e^{−aμ²}·e^{−aM² − BN}`,
`a = (π/4)·Im x`, `B = −λ(n + ½)`, at `w = (μ, n)`, `y = (M, N)` in the cone, uniformly in
`μ`. -/
lemma n21_c_bound (hx : 0 < x.im) (u' : ℂ) (n : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, ∀ μ M N : ℝ, 0 ≤ M → 0 ≤ N →
      (∀ i : ℕ, δ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ i‖) →
      ‖cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
        n21_c_FE x (z9_pt x μ n) (z9_pt x M N)‖ ≤
        C * (Real.exp (-(π / 4 * x.im * μ ^ 2)) *
          Real.exp (-(π / 4 * x.im * M ^ 2) + z9_lam x * (n + 1 / 2) * N)) := by
  have hK : 0 < z9_K x / δ ^ 2 := by
    unfold z9_K
    have := qPochhammerInf_norm_pos (z9_norm_Qt_lt_one hx)
    have : 0 < Real.sqrt ‖z9_Qt x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Qt_ne_zero x))
    positivity
  set c := z9_c0 x (-(2 * u')) with hc
  have hc0 : 0 ≤ c := z9_c0_nonneg _ _
  set t := π * x.im with ht
  have ht0 : 0 < t := by have := Real.pi_pos; positivity
  set R₀ := (-(2 * π * I * u' ^ 2)).re + c * |n| + z9_lam x * n ^ 2 + c ^ 2 / t with hR₀
  refine ⟨z9_K x / δ ^ 2 * Real.exp R₀, by positivity, fun μ M N hM hN hδ ↦ ?_⟩
  have h1 := n21_c_norm_FE_le hx μ n hM hN hδ0 hδ1 hδ
  have e : -(2 * π * I * (u' + z9_pt x μ n) ^ 2) = -(2 * π * I * u' ^ 2) +
      2 * π * I * (-(2 * u')) * z9_pt x μ n + 4 * -(π * I * z9_pt x μ n ^ 2 / 2) := by ring
  have h2 : (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)).re ≤ (-(2 * π * I * u' ^ 2)).re +
      c * (|μ| + |n|) + (-(2 * t * μ ^ 2) + z9_lam x * n ^ 2) := by
    rw [e, add_re, add_re,
      show (4 * -(π * I * z9_pt x μ n ^ 2 / 2)) = ((4 : ℝ) : ℂ) * -(π * I * z9_pt x μ n ^ 2 / 2)
        by push_cast; ring, re_ofReal_mul, z9_re_quad hx]
    have := z9_re_lin hx (-(2 * u')) μ n
    simp only [ht]; linarith
  rw [norm_mul, norm_exp]
  have h3 : Real.exp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)).re *
      ‖n21_c_FE x (z9_pt x μ n) (z9_pt x M N)‖ ≤
      Real.exp ((-(2 * π * I * u' ^ 2)).re +
      c * (|μ| + |n|) + (-(2 * t * μ ^ 2) + z9_lam x * n ^ 2)) * (z9_K x / δ ^ 2 *
      Real.exp (-(π * x.im * (M ^ 2 + 2 * μ * M)) + z9_lam x * (n + 1 / 2) * N)) :=
    mul_le_mul (Real.exp_le_exp.2 h2) h1 (norm_nonneg _) (Real.exp_pos _).le
  refine h3.trans ?_
  rw [mul_left_comm, mul_assoc (z9_K x / δ ^ 2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
  have k1 : c * |μ| ≤ c ^ 2 / t + t / 4 * μ ^ 2 := by
    have h : 0 ≤ (t * |μ| / 2 - c) ^ 2 / t := by positivity
    have e' : (t * |μ| / 2 - c) ^ 2 / t = t / 4 * μ ^ 2 - c * |μ| + c ^ 2 / t := by
      rw [← sq_abs μ]; field_simp; ring
    linarith
  have k2 : 0 ≤ t * (3 / 4 * (M + 4 / 3 * μ) ^ 2 + 1 / 6 * μ ^ 2) := by positivity
  simp only [hR₀]
  rw [← ht]
  nlinarith

lemma n21_c_FE_eq (x w : ℂ) :
    n21_c_FE x w = fun y ↦ z9_N x y * n21_c_E w y / z9_D x y :=
  funext fun y ↦ by rw [n21_c_FE, z9_Phi, div_mul_eq_mul_div]

lemma n21_c_continuousAt_FE (hx : 0 < x.im) (w : ℂ) {y : ℂ}
    (hD : ∀ i : ℕ, z9_aD x y * z9_Qt x ^ i ≠ 1) : ContinuousAt (n21_c_FE x w) y := by
  rw [n21_c_FE_eq]
  exact (((z9_differentiable_N hx) y).continuousAt.mul
    ((n21_c_differentiable_E w) y).continuousAt).div ((z9_differentiable_D hx) y).continuousAt
    (qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) hD)

/-! ### The residue theorem on the parallelograms -/

/-- The residue theorem on the parallelogram `y₀ + [0, K+1](i/b) + [0, K+1](ib)` for `N·g/D`,
`g` entire (`z9_pgramInt_eq_sum` for a general factor `g`). -/
theorem n21_c_pgramInt_eq_sum (hx : 0 < x.im) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1 / 2) (h2 : 0 < δ₂) (h2' : δ₂ ≤ 1 / 2) (K : ℕ) :
    pgramInt (fun y ↦ z9_N x y * g y / z9_D x y) (z9_y0 x δ₁ δ₂) (z9_e1 x) (z9_e2 x)
        (K + 1) (K + 1) =
      ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
        2 * π * I * (z9_N x (z9_pt x (m + 1 / 2) (n + 1 / 2)) *
          g (z9_pt x (m + 1 / 2) (n + 1 / 2)) /
          (-(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
            qPochhammerInf (z9_Qt x) (z9_Qt x)))) := by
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
  rw [pgramInt_div_eq_sum_residues (G := fun y ↦ z9_N x y * g y)
    (by rw [z9_e_div hx]; exact hx) hK1 hK1
    (fun y ↦ ((z9_differentiable_N hx) y).mul (hg y))
    (z9_differentiable_D hx) Z]
  · rw [hZ, Finset.sum_image hinj, Finset.mul_sum, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hf]
    rw [hpt, hderiv]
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
    have hkc : (((k - 1).toNat : ℕ) : ℝ) = k - 1 := by
      have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    refine Finset.mem_image.2 ⟨(n, (k - 1).toNat), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      constructor
      · have : (n : ℝ) < K + 1 := by linarith [hs.2]
        exact_mod_cast this
      · have : (((k - 1).toNat : ℕ) : ℝ) < K + 1 := by rw [hkc]; linarith [ht.2]
        exact_mod_cast this
    · simp only [hf, hkc, Prod.mk.injEq]
      constructor <;> linarith

/-! ### The residues -/

/-- The factor `E_w` at the pole `c_b + i(mb + n/b)`:
`(−1)ⁿq̃^{n(n+1)/2}E_w(p) = e^{−πic_b²}e^{−2πiwc_b}·(−1)^m q^{m(m+1)/2}e^{2πwbm}·e^{2πwn/b}`. -/
lemma n21_c_E_pole (hx : 0 < x.im) (w : ℂ) (m n : ℕ) :
    (-1) ^ n * z9_Qt x ^ (n + 1).choose 2 * n21_c_E w (z9_pt x (m + 1 / 2) (n + 1 / 2)) =
      cexp (-(π * I * z7_cb x ^ 2)) * cexp (-(2 * π * I * w * z7_cb x)) *
        ((-1) ^ m * z9_Q x ^ (m + 1).choose 2 * cexp (2 * π * w * z9_b x) ^ m) *
        cexp (2 * π * w / z9_b x) ^ n := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  simp only [z9_pow_neg_one, z9_Qt, z9_Q, n21_c_E, ← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n * (m + 1), ?_⟩
  rw [z9_pt, z7_cb, Nat.cast_choose_two, Nat.cast_choose_two]
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  push_cast
  field_simp
  ring_nf
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  simp only [I_sq, h3]
  ring_nf

/-- **The residues of `Φ_b·E_w`**: at the pole `c_b + i(mb + n/b)`, `2πi·N·E_w/D'` is
`C_g·e^{−2πiwc_b}·[(−1)^m q^{m(m−1)/2}(q·e^{2πwb})^m/(q; q)_m]·[e^{2πwn/b}/(q̃; q̃)_n]`. -/
theorem n21_c_residue (hx : 0 < x.im) (w : ℂ) (m n : ℕ) :
    2 * π * I * (z9_N x (z9_pt x (m + 1 / 2) (n + 1 / 2)) *
      n21_c_E w (z9_pt x (m + 1 / 2) (n + 1 / 2)) /
      (-(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
        qPochhammerInf (z9_Qt x) (z9_Qt x)))) =
      n21_c_Cg x * cexp (-(2 * π * I * w * z7_cb x)) *
        ((eulerCoeff (z9_Q x) m * (z9_Q x * cexp (2 * π * w * z9_b x)) ^ m) *
          (cexp (2 * π * w / z9_b x) ^ n / qPochhammer (z9_Qt x) (z9_Qt x) n)) := by
  set p := z9_pt x (m + 1 / 2) (n + 1 / 2)
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hQm := qPochhammer_self_ne_zero (z9_norm_Q_lt_one hx) m
  have hQtn := qPochhammer_self_ne_zero (z9_norm_Qt_lt_one hx) n
  have hQti := z9_Qt_inf_ne_zero hx
  have hC : z9_Qt x ^ (n + 1).choose 2 ≠ 0 := pow_ne_zero _ (z9_Qt_ne_zero x)
  have hs : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hss : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have e1 : z9_N x p = qPochhammerInf (z9_Q x) (z9_Q x) / qPochhammer (z9_Q x) (z9_Q x) m :=
    eq_div_of_mul_eq hQm (z9_N_pole hx m n)
  have e2 : qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n =
      (-1) ^ n * qPochhammer (z9_Qt x) (z9_Qt x) n / z9_Qt x ^ (n + 1).choose 2 :=
    eq_div_of_mul_eq hC (qPochhammer_inv_pow (z9_Qt_ne_zero x) n)
  have e3 : n21_c_E w p = (cexp (-(π * I * z7_cb x ^ 2)) * cexp (-(2 * π * I * w * z7_cb x)) *
      ((-1) ^ m * z9_Q x ^ (m + 1).choose 2 * cexp (2 * π * w * z9_b x) ^ m) *
      cexp (2 * π * w / z9_b x) ^ n) / ((-1) ^ n * z9_Qt x ^ (n + 1).choose 2) :=
    eq_div_of_mul_eq (mul_ne_zero hs hC) (by rw [mul_comm]; exact n21_c_E_pole hx w m n)
  rw [e1, e2, e3, n21_c_Cg, eulerCoeff, choose_two_succ', pow_add, mul_pow]
  field_simp
  rw [show ((-1 : ℂ) ^ n) ^ 2 = 1 by rw [sq, hss], mul_one]

/-- The square partial sums of the residue terms tend to
`C_g·e^{−2πiwc_b}·(q·e^{2πwb}; q)_∞/(e^{2πw/b}; q̃)_∞`. -/
theorem n21_c_tendsto_sum (hx : 0 < x.im) {w : ℂ} (hw : ‖cexp (2 * π * w / z9_b x)‖ < 1) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
      n21_c_Cg x * cexp (-(2 * π * I * w * z7_cb x)) *
        ((eulerCoeff (z9_Q x) m * (z9_Q x * cexp (2 * π * w * z9_b x)) ^ m) *
          (cexp (2 * π * w / z9_b x) ^ n / qPochhammer (z9_Qt x) (z9_Qt x) n))) atTop
      (𝓝 (n21_c_Cg x * cexp (-(2 * π * I * w * z7_cb x)) *
        (qPochhammerInf (z9_Q x * cexp (2 * π * w * z9_b x)) (z9_Q x) *
          (qPochhammerInf (cexp (2 * π * w / z9_b x)) (z9_Qt x))⁻¹))) := by
  have ha := hasSum_qPochhammerInf_euler' (z9_norm_Q_lt_one hx)
    (z9_Q x * cexp (2 * π * w * z9_b x))
  have hc := hasSum_inv_qPochhammerInf (z9_norm_Qt_lt_one hx) hw
  have t : ∀ {f : ℕ → ℂ} {L : ℂ}, HasSum f L →
      Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range (K + 1), f i) atTop (𝓝 L) := fun h ↦
    h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine (((t ha).mul (t hc)).const_mul _).congr fun K ↦ ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]

/-- `Φ_b(w + c_b) = (q·e^{2πwb}; q)_∞/(e^{2πw/b}; q̃)_∞`. -/
lemma n21_c_Phi_shift (hx : 0 < x.im) (w : ℂ) :
    z9_Phi x (w + z7_cb x) = qPochhammerInf (z9_Q x * cexp (2 * π * w * z9_b x)) (z9_Q x) *
      (qPochhammerInf (cexp (2 * π * w / z9_b x)) (z9_Qt x))⁻¹ := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have e1 : z9_aN x (w + z7_cb x) = z9_Q x * cexp (2 * π * w * z9_b x) := by
    rw [z9_aN, z9_Q, show -cexp (π * I * x) = cexp (π * I) * cexp (π * I * x) by
      rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    rw [z7_cb]
    simp only [z9_b] at hb h2 ⊢
    generalize Complex.sqrt x = c at hb h2 ⊢
    subst h2; field_simp; ring
  have e2 : z9_aD x (w + z7_cb x) = cexp (2 * π * w / z9_b x) := by
    rw [z9_aD, show -cexp (-(π * I / x)) = cexp (π * I) * cexp (-(π * I / x)) by
      rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    rw [z7_cb]
    simp only [z9_b] at hb h2 ⊢
    generalize Complex.sqrt x = c at hb h2 ⊢
    subst h2; field_simp; ring
  rw [z9_Phi, z9_N, z9_D, e1, e2, div_eq_mul_inv]


/-! ### The Fourier transform -/

lemma n21_c_norm_exp_pt (hx : 0 < x.im) (M N : ℝ) :
    ‖cexp (2 * π * z9_pt x M N / z9_b x)‖ = Real.exp (z9_lam x * N) := by
  rw [z9_two_pi_pt_b hx, norm_exp, mul_add, add_re,
    show (2 * π * I * (N / x : ℂ)) = 2 * π * I * (N : ℂ) / x by ring, z9_re_div,
    show (2 * π * I * (M : ℂ)) = ((2 * π * M : ℝ) : ℂ) * I by push_cast; ring]
  simp

/-- `(K + 1)e^{−B(K+1)} → 0`. -/
lemma n21_c_tendsto_mul_exp {B : ℝ} (hB : 0 < B) :
    Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1) * Real.exp (-(B * ((K : ℝ) + 1)))) atTop (𝓝 0) := by
  have hK : Tendsto (fun K : ℕ ↦ B * ((K : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hB (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hK).const_mul (1 / B)
  rw [mul_zero] at h
  refine h.congr fun K ↦ ?_
  simp only [Function.comp, pow_one]
  field_simp

/-- A bound `C·e^{−aM² − BN}` of `Φ_b·E_w` in the cone, at the points where all factors of `D`
are at least `δ`; `w = (μ, n)`, `a = (π/4)·Im x`, `B = −λ(n + ½)`. -/
lemma n21_c_norm_FE_le_exp (hx : 0 < x.im) (μ n : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
      (∀ i : ℕ, δ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ i‖) →
      ‖n21_c_FE x (z9_pt x μ n) (z9_pt x M N)‖ ≤
        C * Real.exp (-(π / 4 * x.im * M ^ 2) + z9_lam x * (n + 1 / 2) * N) := by
  obtain ⟨C, hC, hb⟩ := n21_c_bound hx 0 n hδ0 hδ1
  set E := cexp (-(2 * π * I * (0 + z9_pt x μ n) ^ 2)) with hE
  have hE0 : 0 < ‖E‖ := norm_pos_iff.2 (exp_ne_zero _)
  refine ⟨C * Real.exp (-(π / 4 * x.im * μ ^ 2)) / ‖E‖, by positivity, fun M N hM hN hδ ↦ ?_⟩
  have h := hb μ M N hM hN hδ
  rw [norm_mul, ← hE] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hE0]
  calc _ = ‖E‖ * ‖n21_c_FE x (z9_pt x μ n) (z9_pt x M N)‖ := mul_comm _ _
    _ ≤ _ := h
    _ = _ := by ring

/-- **The Fourier transform of `Φ_b` on `Γ(δ₁, δ₂)`** (the closing lemma of v12 §4.1 at
`A = 1`): for `w = i(μb + n/b)` with `n < −½`,
`∫_Γ Φ_b(y)·e^{−πiy² − 2πiwy} dy = C_g·e^{−2πiwc_b}·Φ_b(w + c_b)`. -/
theorem n21_c_fourier (hx : 0 < x.im) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1 / 2)
    (h2 : 0 < δ₂) (h2' : δ₂ ≤ 1 / 2) (μ : ℝ) {n : ℝ} (hn : n < -1 / 2) :
    n21_c_IG x (z9_pt x μ n) δ₁ δ₂ =
      n21_c_Cg x * cexp (-(2 * π * I * z9_pt x μ n * z7_cb x)) *
        z9_Phi x (z9_pt x μ n + z7_cb x) := by
  obtain ⟨δ, hδ0, hδ1, hL1, hL2⟩ := z9_line_lower hx h1 h1' h2 h2'
  obtain ⟨C, hC, hFb⟩ := n21_c_norm_FE_le_exp hx μ n hδ0 hδ1
  have hlam := z9_lam_pos hx
  set w := z9_pt x μ n with hw_def
  set A := π / 4 * x.im with hA_def
  set B := -(z9_lam x * (n + 1 / 2)) with hB_def
  have hA : 0 < A := by have := Real.pi_pos; positivity
  have hB : 0 < B := by
    have : n + 1 / 2 < 0 := by linarith
    have := mul_neg_of_pos_of_neg hlam this
    simp only [hB_def]; linarith
  set y₀ := z9_y0 x δ₁ δ₂
  set e₁ := z9_e1 x
  set e₂ := z9_e2 x
  have hb1 : ∀ (t₀ : ℕ) (σ : ℝ), 0 ≤ σ → ‖n21_c_FE x w (y₀ + σ * e₁ + (t₀ : ℝ) * e₂)‖ ≤
      C * Real.exp (-(A * (1 / 2 - δ₁ + t₀) ^ 2) - B * (1 / 2 - δ₂ + σ)) := by
    intro t₀ σ hσ
    rw [z9_y0_add hx]
    refine (hFb _ _ (by positivity) (by linarith) (hL1 t₀ σ)).trans_eq ?_
    simp only [hB_def, hA_def]; congr 2; ring
  have hb2 : ∀ (s₀ : ℕ) (τ : ℝ), 0 ≤ τ → ‖n21_c_FE x w (y₀ + (s₀ : ℝ) * e₁ + τ * e₂)‖ ≤
      C * Real.exp (-(A * (1 / 2 - δ₁ + τ) ^ 2) - B * (1 / 2 - δ₂ + s₀)) := by
    intro s₀ τ hτ
    rw [z9_y0_add hx]
    refine (hFb _ _ (by linarith) (by positivity) (hL2 s₀ τ)).trans_eq ?_
    simp only [hB_def, hA_def]; congr 2; ring
  have hc1 : ∀ (t₀ : ℕ) (σ : ℝ), ContinuousAt (n21_c_FE x w) (y₀ + σ * e₁ + (t₀ : ℝ) * e₂) :=
    fun t₀ σ ↦ by
      rw [z9_y0_add hx]
      exact n21_c_continuousAt_FE hx w fun i ↦ z9_ne_one_of_le hδ0 (hL1 t₀ σ i)
  have hc2 : ∀ (s₀ : ℕ) (τ : ℝ), ContinuousAt (n21_c_FE x w) (y₀ + (s₀ : ℝ) * e₁ + τ * e₂) :=
    fun s₀ τ ↦ by
      rw [z9_y0_add hx]
      exact n21_c_continuousAt_FE hx w fun i ↦ z9_ne_one_of_le hδ0 (hL2 s₀ τ i)
  -- the two rays
  set f₁ : ℝ → ℂ := fun σ ↦ n21_c_FE x w (y₀ + σ * e₁) * e₁ with hf₁
  set f₂ : ℝ → ℂ := fun τ ↦ n21_c_FE x w (y₀ + τ * e₂) * e₂ with hf₂
  have hr1 : ∀ σ : ℝ, y₀ + σ * e₁ = y₀ + σ * e₁ + ((0 : ℕ) : ℝ) * e₂ := fun σ ↦ by simp
  have hr2 : ∀ τ : ℝ, y₀ + τ * e₂ = y₀ + ((0 : ℕ) : ℝ) * e₁ + τ * e₂ := fun τ ↦ by simp
  have hint1 : IntegrableOn f₁ (Ioi 0) := by
    refine Integrable.mono' (((exp_neg_integrableOn_Ioi 0 hB).const_mul (C * ‖e₁‖)))
      ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun σ _ ↦ ?_) measurableSet_Ioi
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have := hc1 0 σ
      rw [← hr1] at this
      exact this.comp (f := fun σ : ℝ ↦ y₀ + σ * e₁) (by fun_prop)
    · simp only [hf₁, norm_mul]
      have h := hb1 0 σ (le_of_lt hσ)
      rw [← hr1] at h
      have : Real.exp (-(A * (1 / 2 - δ₁ + ((0 : ℕ) : ℝ)) ^ 2) - B * (1 / 2 - δ₂ + σ)) ≤
          Real.exp (-B * σ) := Real.exp_le_exp.2 (by
            nlinarith [mul_nonneg hA.le (sq_nonneg (1 / 2 - δ₁ + ((0 : ℕ) : ℝ))),
              mul_nonneg hB.le (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₂)])
      calc ‖n21_c_FE x w (y₀ + σ * e₁)‖ * ‖e₁‖ ≤ C * Real.exp (-B * σ) * ‖e₁‖ := by
            gcongr; linarith [mul_le_mul_of_nonneg_left this hC.le]
        _ = C * ‖e₁‖ * Real.exp (-B * σ) := by ring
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
      have : Real.exp (-(A * (1 / 2 - δ₁ + τ) ^ 2) - B * (1 / 2 - δ₂ + ((0 : ℕ) : ℝ))) ≤
          Real.exp (-A * τ ^ 2) := Real.exp_le_exp.2 (by
            have : τ ^ 2 ≤ (1 / 2 - δ₁ + τ) ^ 2 := by nlinarith [mem_Ioi.1 hτ]
            nlinarith [mul_nonneg hB.le (by simp; linarith : (0 : ℝ) ≤ 1 / 2 - δ₂ + ((0 : ℕ) : ℝ))])
      calc ‖n21_c_FE x w (y₀ + τ * e₂)‖ * ‖e₂‖ ≤ C * Real.exp (-A * τ ^ 2) * ‖e₂‖ := by
            gcongr; linarith [mul_le_mul_of_nonneg_left this hC.le]
        _ = C * ‖e₂‖ * Real.exp (-A * τ ^ 2) := by ring
  -- the far sides
  have hK1 : ∀ K : ℕ, (0 : ℝ) ≤ (K : ℝ) + 1 := fun K ↦ by positivity
  have hfar1 : Tendsto (fun K : ℕ ↦ segInt (n21_c_FE x w) (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)
      (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) atTop (𝓝 0) := by
    have hl := (n21_c_tendsto_mul_exp hB).const_mul (C * ‖e₂‖)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun K ↦ ?_) hl
    have hle := norm_segInt_le (h := n21_c_FE x w) (a := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)
      (c := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (B := C * Real.exp (-(B * ((K : ℝ) + 1)))) fun t ht ↦ by
        have e : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + t * (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ +
            (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ - (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)) =
            y₀ + (((K + 1 : ℕ) : ℝ) : ℂ) * e₁ + ((t * ((K : ℝ) + 1) : ℝ) : ℂ) * e₂ := by
          push_cast; ring
        rw [e]
        refine (hb2 (K + 1) _ (mul_nonneg ht.1 (hK1 K))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
        push_cast
        nlinarith [mul_nonneg hA.le (sq_nonneg (1 / 2 - δ₁ + t * ((K : ℝ) + 1))),
          mul_nonneg hB.le (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₂)]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK1 K)] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring
  have hfar2 : Tendsto (fun K : ℕ ↦ segInt (n21_c_FE x w) (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) atTop (𝓝 0) := by
    have hl := (z9_tendsto_mul_exp hA).const_mul (C * ‖e₁‖)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun K ↦ ?_) hl
    have hle := norm_segInt_le (h := n21_c_FE x w) (a := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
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
        nlinarith [mul_nonneg hB.le (by nlinarith [mul_nonneg ht.1 (hK1 K)] :
            (0 : ℝ) ≤ 1 / 2 - δ₂ + t * ((K : ℝ) + 1)),
          mul_nonneg hA.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₁)
            (by linarith [hK1 K] : (0 : ℝ) ≤ 1 / 2 - δ₁ + 2 * ((K : ℝ) + 1)))]
    have hc : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ -
        (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂) = (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ := by ring
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK1 K)] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring
  -- the limit of the parallelogram integrals
  have hlim : Tendsto (fun K : ℕ ↦ pgramInt (n21_c_FE x w) y₀ e₁ e₂ ((K : ℝ) + 1)
      ((K : ℝ) + 1)) atTop (𝓝 (n21_c_IG x w δ₁ δ₂)) := by
    have hK : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have t1 := intervalIntegral_tendsto_integral_Ioi 0 hint1 hK
    have t2 := intervalIntegral_tendsto_integral_Ioi 0 hint2 hK
    have hI : n21_c_IG x w δ₁ δ₂ = (∫ σ in Ioi (0 : ℝ), f₁ σ) - ∫ τ in Ioi (0 : ℝ), f₂ τ := rfl
    have := (t1.add hfar1).sub (t2.add hfar2)
    rw [add_zero, add_zero, ← hI] at this
    refine this.congr fun K ↦ ?_
    rw [pgramInt, segInt_add_mul _ y₀ e₁, segInt_add_mul _ y₀ e₂]
  have hw : ‖cexp (2 * π * w / z9_b x)‖ < 1 := by
    rw [hw_def, n21_c_norm_exp_pt hx, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hlam (by linarith)
  rw [n21_c_Phi_shift hx]
  refine tendsto_nhds_unique hlim ((n21_c_tendsto_sum hx hw).congr fun K ↦ ?_)
  rw [n21_c_FE_eq, n21_c_pgramInt_eq_sum hx (n21_c_differentiable_E w) h1 h1' h2 h2' K]
  simp only [n21_c_residue hx w]

end MockTheta.N21
