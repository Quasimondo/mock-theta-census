module

public import MockTheta.OddEven
import Mathlib.Tactic

/-!
# v215: Lemma P256, `𝒪` at `q = i·e^{−τ}` as four functions `G_c`

`G^ξ_c(τ) = Σ_{m≥0} c^m e^{−τm(m+1)/2}/(ξQ; ξQ)_m`, `Q = e^{−2τ}` (`Gx ξ c τ`; `ξ = 1` is
`g_c` of v189, `ξ = −1` the `G_c` of v215). Here, for `|ξ| ≤ 1`: the integral of Lemma P184 in
the base `ξQ` (`Gx_eq_integral`, the proof of Lemma P184 with the base `ξQ`), the conjugation,
and the splitting of `𝒪(ζ·e^{−τ})` along any decomposition of `ζ^{m(m+1)/2}` into characters
`c^m` (`oeF_split`). With `z = e^{iπ/4}`: `i^{m(m+1)/2} = z^{3m}` (`m` even), `z^{m+1}`
(`m` odd), and `𝒪(i·e^{−τ}) = ½[zG_z + G_{z³} − zG_{−z} + G_{−z³}]`.
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.V215

open V189

/-- `G^ξ_c(τ) = Σ_{m≥0} c^m e^{−τm(m+1)/2}/(ξQ; ξQ)_m`, `Q = e^{−2τ}`. -/
def Gx (ξ c τ : ℂ) : ℂ :=
  ∑' m : ℕ, c ^ m * cexp (-τ * ((m : ℂ) * (m + 1) / 2)) / pochQ (ξ * cexp (-2 * τ)) m

/-- `𝒪(q) = Σ_{k≥0} q^{k(k+1)/2}/(q²; q²)_k` (the sum of `V189.hasSum_OE`). -/
def oeF (q : ℂ) : ℂ := ∑' k : ℕ, q ^ (k * (k + 1) / 2) * (pochQ (q ^ 2) k)⁻¹

lemma Gx_one (c τ : ℂ) : Gx 1 c τ = gc c τ := by simp [Gx, gc]

lemma norm_xiQ_lt {ξ τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hτ : 0 < τ.re) : ‖ξ * cexp (-2 * τ)‖ < 1 := by
  rw [norm_mul]
  calc ‖ξ‖ * ‖cexp (-2 * τ)‖ ≤ 1 * ‖cexp (-2 * τ)‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact norm_Q_lt hτ

lemma norm_Gx_term_le {ξ c τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hτ : 0 < τ.re) (m : ℕ) :
    ‖c ^ m * cexp (-τ * ((m : ℂ) * (m + 1) / 2)) / pochQ (ξ * cexp (-2 * τ)) m‖ ≤
      Real.exp (‖ξ * cexp (-2 * τ)‖ / (1 - ‖ξ * cexp (-2 * τ)‖) ^ 2) *
        Real.exp (-τ.re / 2) ^ m := by
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  have h0 : ‖c‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  have h1 : ‖cexp (-τ * ((m : ℂ) * (m + 1) / 2))‖ ≤ Real.exp (-τ.re / 2) ^ m := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (-τ * ((m : ℂ) * (m + 1) / 2)).re = -τ.re * ((m : ℝ) * (m + 1) / 2) := by
      simp [mul_re]
    rw [this]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg (mul_nonneg hτ.le hm) hm]
  have h2 := norm_inv_pochQ_le (norm_xiQ_lt hξ hτ) m
  calc ‖c‖ ^ m * ‖cexp (-τ * ((m : ℂ) * (m + 1) / 2))‖ * ‖(pochQ (ξ * cexp (-2 * τ)) m)⁻¹‖
      ≤ 1 * Real.exp (-τ.re / 2) ^ m *
          Real.exp (‖ξ * cexp (-2 * τ)‖ / (1 - ‖ξ * cexp (-2 * τ)‖) ^ 2) := by
        gcongr
    _ = _ := by ring

lemma summable_Gx {ξ c τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hτ : 0 < τ.re) :
    Summable fun m : ℕ ↦
      c ^ m * cexp (-τ * ((m : ℂ) * (m + 1) / 2)) / pochQ (ξ * cexp (-2 * τ)) m :=
  Summable.of_norm_bounded (summable_exp_half hτ _) (norm_Gx_term_le hξ hc hτ)

/-- The proof of Lemma P184 of v189 in any base `Q`, `|Q| < 1`:
`Σ_n cⁿe^{−τn(n+1)/2}/(Q; Q)_n = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du`. -/
theorem sumQ_eq_integral {Q c τ : ℂ} (hQ : ‖Q‖ < 1) (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    ∑' n : ℕ, c ^ n * cexp (-τ * ((n : ℂ) * (n + 1) / 2)) / pochQ Q n =
      (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * Q ^ k))⁻¹ := by
  set z := c * cexp (-τ / 2)
  have hz : ‖z‖ < 1 := norm_z_lt hc hτ
  set B := Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2)
  have hw : ∀ u : ℝ, c * cexp (-τ / 2 + I * u) = z * cexp (I * u) := fun u ↦ by
    rw [Complex.exp_add]; ring
  have hwn : ∀ u : ℝ, ‖z * cexp (I * u)‖ = ‖z‖ := fun u ↦ by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hin : ∀ u : ℝ, (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * Q ^ k))⁻¹ =
      ∑' n : ℕ, (z * cexp (I * u)) ^ n / pochQ Q n := fun u ↦ by
    have hz' : ‖z * cexp (I * u)‖ < 1 := by rw [hwn]; exact hz
    have hp := MockTheta.V210.hasProd_q hz' hQ
    simp_rw [hw u]
    rw [hp.tprod_eq]
    exact (hasSum_euler hQ hz' hp).tsum_eq.symm
  simp_rw [hin]
  set a : ℕ → ℂ := fun n ↦ z ^ n / pochQ Q n
  set F : ℕ → ℝ → ℂ := fun n u ↦ a n * cexp (-(1 / (2 * τ)) * u ^ 2 + (I * n) * u + 0)
  have hF : ∀ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      ∑' n : ℕ, (z * cexp (I * u)) ^ n / pochQ Q n = ∑' n, F n u := fun u ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [F, a]
    rw [mul_pow, ← Complex.exp_nat_mul, add_zero, Complex.exp_add]
    field_simp
  simp_rw [hF]
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    (integrable_cexp_quadratic' hb (I * n) 0).const_mul (a n)
  set G : ℝ → ℂ := fun u ↦ cexp (-(1 / (2 * τ)) * u ^ 2 + 0 * u + 0)
  have hnF : ∀ n u, ‖F n u‖ = ‖a n‖ * ‖G u‖ := fun n u ↦ by
    simp only [F, G, norm_mul, Complex.norm_exp]
    congr 2
    simp
  have ha : ∀ n, ‖a n‖ ≤ ‖z‖ ^ n * B := fun n ↦ by
    simp only [a]; rw [div_eq_mul_inv, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_inv_pochQ_le hQ n) (by positivity)
  have hsa : Summable fun n ↦ ‖a n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha
      ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right B)
  have hsum : Summable fun n ↦ ∫ u, ‖F n u‖ := by
    simp_rw [hnF, integral_const_mul]
    exact hsa.mul_right _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [F]
  rw [integral_const_mul, mul_left_comm, gauss_fourier hτ n]
  simp only [a, z]
  rw [mul_pow, ← Complex.exp_nat_mul]
  field_simp
  rw [mul_assoc (c ^ n), ← Complex.exp_add]
  congr 3; ring

/-- The shift `ũ = u + iτ/2` of the integrand, in any base `Q`. -/
lemma integrand_shiftQ (Q c : ℂ) {τ : ℂ} (hτ : τ ≠ 0) (u : ℝ) :
    cexp (-(u : ℂ) ^ 2 / (2 * τ)) * (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * Q ^ k))⁻¹ =
      cexp (τ / 8) * (cexp (I * (u + I * τ / 2) / 2) * cexp (-(u + I * τ / 2) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (u + I * τ / 2)) * Q ^ k))⁻¹) := by
  have e1 : -τ / 2 + I * u = I * (u + I * τ / 2) := by ring_nf; rw [I_sq]; ring
  rw [e1, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- `G^ξ_c` as a Gaussian integral of `1/(c·e^{−τ/2+iu}; ξQ)_∞`, `|ξ| ≤ 1`, `|c| = 1`. -/
theorem Gx_eq_integral {ξ c τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * (ξ * cexp (-2 * τ)) ^ k))⁻¹ :=
  sumQ_eq_integral (norm_xiQ_lt hξ hτ) hc hτ

/-- `G^{ξ̄}_{c̄}(τ̄) = conj G^ξ_c(τ)`. -/
lemma Gx_conj (ξ c τ : ℂ) :
    Gx (starRingEnd ℂ ξ) (starRingEnd ℂ c) (starRingEnd ℂ τ) = starRingEnd ℂ (Gx ξ c τ) := by
  rw [Gx, Gx, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  have hp : ∀ Q : ℂ, starRingEnd ℂ (pochQ Q k) = pochQ (starRingEnd ℂ Q) k := fun Q ↦ by
    simp [pochQ, map_prod]
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
  rw [map_div₀, map_mul, map_pow, hp, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  simp [h2]

/-- `𝒪(q̄) = conj 𝒪(q)`. -/
lemma oeF_conj (q : ℂ) : oeF (starRingEnd ℂ q) = starRingEnd ℂ (oeF q) := by
  rw [oeF, oeF, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  simp [pochQ, map_prod]

/-- `T_{2Mj+r} = T_r + M·j(2Mj + 2r + 1)`, `T_m = m(m+1)/2`. -/
lemma tri_red (M j r : ℕ) :
    (2 * M * j + r) * (2 * M * j + r + 1) / 2 =
      r * (r + 1) / 2 + M * (j * (2 * M * j + 2 * r + 1)) := by
  rw [show (2 * M * j + r) * (2 * M * j + r + 1) =
      r * (r + 1) + 2 * (M * (j * (2 * M * j + 2 * r + 1))) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]

lemma pow_tri_red {x : ℂ} {M : ℕ} (h : x ^ M = 1) (j r : ℕ) :
    x ^ ((2 * M * j + r) * (2 * M * j + r + 1) / 2) = x ^ (r * (r + 1) / 2) := by
  rw [tri_red, pow_add, pow_mul, h, one_pow, mul_one]

lemma pow_red {x : ℂ} {N : ℕ} (h : x ^ N = 1) (j r : ℕ) : x ^ (N * j + r) = x ^ r := by
  rw [pow_add, pow_mul, h, one_pow, one_mul]

/-- The splitting: if `ζ^{m(m+1)/2} = Σ_j a_j c_j^m` for all `m`, with `|ζ| = 1`, `|c_j| ≤ 1`,
then `𝒪(ζ·e^{−τ}) = Σ_j a_j·G^{ζ²}_{c_j}(τ)`. -/
theorem oeF_split {ι : Type*} [Fintype ι] {ζ τ : ℂ} (hζ : ‖ζ‖ = 1) (hτ : 0 < τ.re)
    (a c : ι → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    (hch : ∀ m : ℕ, ζ ^ (m * (m + 1) / 2) = ∑ j, a j * c j ^ m) :
    oeF (ζ * cexp (-τ)) = ∑ j, a j * Gx (ζ ^ 2) (c j) τ := by
  have hζ2 : ‖ζ ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  simp only [Gx, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ ↦ (summable_Gx hζ2 (hc j) hτ).mul_left (a j), oeF]
  refine tsum_congr fun k ↦ ?_
  have e2 : (ζ * cexp (-τ)) ^ 2 = ζ ^ 2 * cexp (-2 * τ) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  rw [e2, mul_pow, ← cexp_tri, hch, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### The characters at `q = i` -/

/-- `z = e^{iπ/4}`. -/
def zq : ℂ := cexp (π * I / 4)

lemma zq_sq : zq ^ 2 = I := by
  rw [zq, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]

lemma zq_pow_eight : zq ^ 8 = 1 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, zq_sq, I_pow_four]

lemma norm_zq : ‖zq‖ = 1 := by
  rw [zq, Complex.norm_exp]; simp

lemma pow_congr_mod {x : ℂ} {N : ℕ} (h : x ^ N = 1) {a b : ℕ} (hab : a % N = b % N) :
    x ^ a = x ^ b := by
  rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N, pow_add, pow_add, pow_mul, pow_mul, h,
    one_pow, one_pow, hab]

/-- **Lemma P256 (a)**: for `m ≥ 0`, `i^{m(m+1)/2} = z^{3m}` if `m` is even and `= z^{m+1}` if
`m` is odd, `z = e^{iπ/4}`.

[formalises: v215 Lemma P256 (a)] -/
theorem lemmaP256_a (m : ℕ) :
    I ^ (m * (m + 1) / 2) = if Even m then zq ^ (3 * m) else zq ^ (m + 1) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 8 ∧ m = 2 * 4 * j + r :=
    ⟨m / 8, m % 8, Nat.mod_lt _ (by norm_num), by have := Nat.div_add_mod m 8; omega⟩
  rw [pow_tri_red I_pow_four,
    show 3 * (2 * 4 * j + r) = 8 * (3 * j) + 3 * r by ring, pow_red zq_pow_eight,
    show 2 * 4 * j + r + 1 = 8 * j + (r + 1) by ring, pow_red zq_pow_eight]
  have he : Even (2 * 4 * j + r) ↔ Even r := by
    rw [show 2 * 4 * j + r = 2 * (4 * j) + r by ring, Nat.even_add]; simp
  simp only [he]
  rw [← zq_sq, ← pow_mul]
  interval_cases r <;> exact pow_congr_mod zq_pow_eight (by norm_num)

lemma zq_pow_four : zq ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, zq_sq, I_sq]

lemma conj_zq_mul : starRingEnd ℂ zq * zq = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zq]; norm_num

/-- `z̄³ = −z`. -/
lemma conj_zq_cube : starRingEnd ℂ zq ^ 3 = -zq := by
  linear_combination (starRingEnd ℂ zq) ^ 3 * zq_pow_four -
    zq * ((starRingEnd ℂ zq * zq) ^ 2 + starRingEnd ℂ zq * zq + 1) * conj_zq_mul

/-- `z³ = −z̄`. -/
lemma zq_cube : zq ^ 3 = -starRingEnd ℂ zq := by
  have h := congrArg (starRingEnd ℂ) conj_zq_cube
  simpa using h

/-- **Lemma P256 (b)**: for `Re τ > 0`,
`𝒪(i·e^{−τ}) = ½·[z·G_z(τ) + G_{z³}(τ) − z·G_{−z}(τ) + G_{−z³}(τ)]`, `G_c = G^{−1}_c`.

[formalises: v215 Lemma P256 (b)]

Scope: `𝒪(q) = Σ_k q^{k(k+1)/2}/(q²; q²)_k` (`oeF`, the sum of `V189.hasSum_OE`, so
`𝒪(q) = Σ OE(n)qⁿ` for `|q| < 1`), `G_c(τ) = Σ_m c^m e^{−τm(m+1)/2}/(−Q; −Q)_m` (`Gx (−1) c τ`),
`z = e^{iπ/4}` (`zq`). -/
theorem lemmaP256_b {τ : ℂ} (hτ : 0 < τ.re) :
    oeF (I * cexp (-τ)) = (zq * Gx (-1) zq τ + Gx (-1) (zq ^ 3) τ - zq * Gx (-1) (-zq) τ +
      Gx (-1) (-zq ^ 3) τ) / 2 := by
  have hc : ∀ j, ‖(![zq, zq ^ 3, -zq, -zq ^ 3] : Fin 4 → ℂ) j‖ ≤ 1 := by
    intro j; fin_cases j <;> simp [norm_pow, norm_zq]
  have h := oeF_split (ζ := I) (by simp) hτ ![zq / 2, 1 / 2, -zq / 2, 1 / 2] _ hc (fun m ↦ by
    rw [lemmaP256_a]
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    split_ifs with hm
    · rw [hm.neg_pow, hm.neg_pow, ← pow_mul, mul_comm 3 m]; ring
    · have ho : Odd m := Nat.not_even_iff_odd.1 hm
      rw [ho.neg_pow, ho.neg_pow, ← pow_mul, mul_comm 3 m, pow_succ]; ring)
  rw [h, I_sq]
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- **Lemma P256 (c)**: for `Re τ > 0` and `|c| = 1`,
`G_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; −Q)_∞ du`, and with `ũ = u + iτ/2` the
integrand is `e^{τ/8}·e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; −Q)_∞`.

[formalises: v215 Lemma P256 (c)]

Scope: as Lemma P184 of v189 (`V189.lemmaP184`): `(w; −Q)_∞` the `tprod` of `1 − w(−Q)^k`, the
principal power `(2πτ)^{−1/2}`; the second form pointwise, for the parametrisation
`ũ = u + iτ/2` of the line `ℝ + iτ/2`. -/
theorem lemmaP256_c {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    Gx (-1) c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * (-1 * cexp (-2 * τ)) ^ k))⁻¹ ∧
    ∀ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * (-1 * cexp (-2 * τ)) ^ k))⁻¹ =
      cexp (τ / 8) * (cexp (I * (u + I * τ / 2) / 2) * cexp (-(u + I * τ / 2) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (u + I * τ / 2)) * (-1 * cexp (-2 * τ)) ^ k))⁻¹) :=
  ⟨Gx_eq_integral (by simp) hc hτ, integrand_shiftQ _ c (fun h ↦ by simp [h] at hτ)⟩

/-- **Lemma P256 (d)**: `G_{c̄}(τ̄) = conj G_c(τ)`; `z̄³ = −z` and `−z̄³ = z`, so
`G_{z³}(τ) = conj G_{−z}(τ̄)` and `G_{−z³}(τ) = conj G_z(τ̄)`; and
`𝒪(−i·e^{−τ}) = conj 𝒪(i·e^{−τ̄})`.

[formalises: v215 Lemma P256 (d)] -/
theorem lemmaP256_d (c τ : ℂ) :
    Gx (-1) (starRingEnd ℂ c) (starRingEnd ℂ τ) = starRingEnd ℂ (Gx (-1) c τ) ∧
    starRingEnd ℂ zq ^ 3 = -zq ∧ -starRingEnd ℂ zq ^ 3 = zq ∧
    Gx (-1) (zq ^ 3) τ = starRingEnd ℂ (Gx (-1) (-zq) (starRingEnd ℂ τ)) ∧
    Gx (-1) (-zq ^ 3) τ = starRingEnd ℂ (Gx (-1) zq (starRingEnd ℂ τ)) ∧
    oeF (-I * cexp (-τ)) = starRingEnd ℂ (oeF (I * cexp (-starRingEnd ℂ τ))) := by
  have hm : starRingEnd ℂ (-1 : ℂ) = -1 := by simp
  have hG : ∀ c τ : ℂ, Gx (-1) (starRingEnd ℂ c) (starRingEnd ℂ τ) =
      starRingEnd ℂ (Gx (-1) c τ) := fun c τ ↦ by rw [← Gx_conj, hm]
  refine ⟨hG c τ, conj_zq_cube, by rw [conj_zq_cube, neg_neg], ?_, ?_, ?_⟩
  · rw [← hG, Complex.conj_conj, map_neg, zq_cube]
  · rw [← hG, Complex.conj_conj, zq_cube, neg_neg]
  · rw [← oeF_conj]
    congr 1
    rw [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_conj, Complex.conj_I]

end MockTheta.V215
