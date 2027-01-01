module

public import MockTheta.N18T47
public import QSeries.AppellLerch.ThetaLog
import Mathlib.Tactic

/-!
# Theorem 66 (v73): the free component `X` in closed form

Notation of v72/v73, with `q` for `Q` (`0 < |q| < 1`):

`τ_n = Σ_{m>n} q^{m(m+1)/2}/(q; q)_m`,  `𝔰 = −Σ_{k≥0} (−1)ᵏq^{−k(k+1)}τ_{2k}`,
`𝔐(q) = −2·[Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(1 − q^{2n+1})]/θ₄(q)`,  `X = 𝔰 + (−q; q)∞·𝔐`,
`β_n = Σ_{m=0}^{n} q^{−m(m+1)/2}`,  `𝒮 = Σ_{j≥1} (−1)ʲq^{j²+j}β_{j−1}/((q; q)_j(1 + qʲ))`

(`n18_tau`, `n18_frs`, `n18_frM`, `n18_X`, `n18_bt`, `n18_calS`), and
`a₋(ζ) = −ζ·𝒜₋(ζ)/j(ζ; q)`, `𝒜₋(ζ) = Σ_r (−1)ʳq^{r(r+1)/2}ζʳ/((1 − ζqʳ)(−ζqʳ; q)∞)`
(`calAQuot q (-1)`, `calA q (-1)` of `QSeries.AppellLerch.EulerSum`).

* `n18_frM_eq`: `𝔐(q) = m(1, q², q)`;
* `n18_step0`: `𝔰 = Σ_k (−1)ᵏq^{k²}m(q^{2k}, q², z)/(q; q)_{2k} − (−q; q)∞·m(1, q², z)`;
* `n18_stepA66`: `Σ_k (−1)ᵏq^{k²}m(q^{2k}, q², w²)/(q; q)_{2k} = ½(q; q²)∞·[a₋(w) + a₋(−w)]`;
* `n18_stepB66`: `𝒮 = (q; q)∞a₋(z) − ½(q; q)∞(q; q²)∞m(1, q, z) − m(−1, q, z)·(½ + Λ)`;
* `n18_X_eq`: `X = 𝒮/(q²; q²)∞ + ½(q; q²)∞²𝔪(q) + [(q; q²)∞²/(q; q)∞³]·[P(q; q²) − ½P(−1; q)]`;
* `n18_P_const`: `P(q; q²) − ½P(−1; q) = −⅛φ_ev(q)` at `q = r²`;
* `n18_theorem66`: Theorem 66, with `φ_ev(q) = ½[φ(q^{1/2})⁴ + φ(−q^{1/2})⁴]` (`n18_phiEv`).

`½ + Λ = Σ_{j≥0} (−1)ʲq^{j²+j}/((q; q)_j(1 + qʲ))` is `n18_Lam`; it drops out by Lemma P40.
-/

@[expose] public section

namespace MockTheta.N18

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {q : ℂ}

/-- `τ_n = Σ_{m>n} q^{m(m+1)/2}/(q; q)_m` (v72). -/
noncomputable def n18_tau (q : ℂ) (n : ℕ) : ℂ :=
  ∑' i : ℕ, q ^ (n + 1 + i + 1).choose 2 / qPochhammer q q (n + 1 + i)

/-- `𝔰 = −Σ_{k≥0} (−1)ᵏq^{−k(k+1)}τ_{2k}` (v72). -/
noncomputable def n18_frs (q : ℂ) : ℂ :=
  -∑' k : ℕ, (-1) ^ k * (q ^ (k * (k + 1)))⁻¹ * n18_tau q (2 * k)

/-- `𝔐(q) = −2·[Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(1 − q^{2n+1})]/θ₄(q)`, `θ₄(q) = φ(−q)` (v72). -/
noncomputable def n18_frM (q : ℂ) : ℂ :=
  -2 * (∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1))) / n14_phi (-q)

/-- `X = 𝔰 + (−q; q)∞·𝔐` (v72). -/
noncomputable def n18_X (q : ℂ) : ℂ := n18_frs q + qPochhammerInf (-q) q * n18_frM q

/-- `β_{j−1} = Σ_{m<j} q^{−m(m+1)/2}` (v73; `β₋₁ = 0`). -/
noncomputable def n18_bt (q : ℂ) (j : ℕ) : ℂ := ∑ m ∈ range j, (q ^ (m + 1).choose 2)⁻¹

/-- `𝒮 = Σ_{j≥1} (−1)ʲq^{j²+j}β_{j−1}/((q; q)_j(1 + qʲ))` (v73; the term `j = 0` is `0`). -/
noncomputable def n18_calS (q : ℂ) : ℂ :=
  ∑' j : ℕ, (-1) ^ j * q ^ (j ^ 2 + j) * n18_bt q j / (qPochhammer q q j * (1 + q ^ j))

/-- `c ∉ q^ℤ` for `|c| = 1`, `c ≠ 1`. -/
theorem n18_unit_ne_zpow (hq : ‖q‖ < 1) {c : ℂ} (hc : ‖c‖ = 1) (hc1 : c ≠ 1) (k : ℤ) :
    c ≠ q ^ k := fun h ↦ by
  have hk : k = 0 := by
    by_contra hk
    have h1 : ‖q‖ ^ k = 1 := by rw [← norm_zpow, ← h, hc]
    exact hk ((zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp h1)
  rw [hk, zpow_zero] at h
  exact hc1 h

/-! ### `𝔐` is an Appell–Lerch sum -/

/-- **`𝔐(q) = m(1, q², q)`** (v73 §4). -/
theorem n18_frM_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n18_frM q = n14_m 1 (q ^ 2) q := by
  have hQ0 := n18_sq_ne_zero hq0
  have hQ := n18_norm_sq_lt hq
  have hqz := n18_ne_sq_zpow hq0 hq
  have hj : jTheta (q ^ 2) q ≠ 0 := jTheta_ne_zero hQ0 hQ hq0 hqz
  have h := hasSum_alTri (x := (1 : ℂ)) hQ0 hQ one_ne_zero hq0 (by simpa using hqz)
  rw [alSum_eq hQ0 hQ hq0 hqz] at h
  have h2 := h.nat_add_neg_add_one
  have h3 : HasSum (fun n : ℕ ↦ 2 * ((-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1)) / q))
      (-q⁻¹ * (jTheta (q ^ 2) q * appellLerch 1 (q ^ 2) q)) := by
    refine h2.congr_fun fun n ↦ ?_
    have hd : 1 - q ^ (2 * n + 1) ≠ 0 := fun h0 ↦ by
      have := n18_norm_mul_pow_lt hq n
      rw [n18_mul_pow_eq] at this
      rw [← sub_eq_zero.mp h0, norm_one] at this
      exact lt_irrefl _ this
    have e1 : (q ^ 2) ^ zTri (n : ℤ) * q ^ (n : ℤ) * q = q ^ ((n + 1) ^ 2) := by
      rw [zTri_natCast, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_add, ← pow_succ]
      congr 1
      have := add_two_mul_choose_two (n + 1)
      omega
    have e2 : zTri (-((n : ℤ) + 1)) = zTri (n : ℤ) := by
      rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring, zTri_neg_sub_one]
    have e3 : (q ^ 2) ^ (-((n : ℤ) + 1)) = ((q ^ 2) ^ (n + 1))⁻¹ := by
      rw [zpow_neg]; norm_cast
    have e4 : q ^ (-((n : ℤ) + 1)) = (q ^ (n + 1))⁻¹ := by
      rw [zpow_neg]; norm_cast
    have e5 : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -(-1) ^ n := by
      rw [zpow_neg, ← inv_zpow]; norm_num
      rw [zpow_add_one₀ (by norm_num), zpow_natCast]; ring
    have e6 : (-1 : ℂ) ^ (n : ℤ) = (-1) ^ n := zpow_natCast _ _
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
    have e7 : q ^ (2 * n + 1) = q * (q ^ n) ^ 2 := by ring
    have e8 : (q ^ 2) ^ (n + 1) = q ^ 2 * (q ^ n) ^ 2 := by ring
    have e9 : q ^ (n + 1) = q * q ^ n := by ring
    have e10 : (q ^ 2) ^ (n : ℤ) = (q ^ n) ^ 2 := by rw [zpow_natCast]; ring
    have e11 : q ^ ((n + 1) ^ 2) = (q ^ 2) ^ zTri (n : ℤ) * q ^ n * q := by
      rw [← e1, zpow_natCast]
    rw [e7] at hd
    rw [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, zpow_natCast]
    generalize (q ^ 2) ^ zTri (n : ℤ) = T
    generalize q ^ n = Y at hqn hd ⊢
    have k2 : 1 - 1 * q * (q ^ 2 * Y ^ 2)⁻¹ = -(1 - q * Y ^ 2) / (q * Y ^ 2) := by
      field_simp; ring
    rw [k2, one_mul]
    generalize 1 - q * Y ^ 2 = D at hd ⊢
    field_simp
    ring
  have h4 := h3.tsum_eq
  rw [tsum_mul_left] at h4
  have h5 : (∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1))) =
      q * ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1)) / q := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by field_simp
  have hφ : n14_phi (-q) = jTheta (q ^ 2) q := by
    rw [n14_phi_eq (neg_ne_zero.mpr hq0) (by rwa [norm_neg])]
    change jTheta ((-q) ^ 2) (- -q) = _
    rw [neg_neg, neg_sq]
  have h6 : (∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1)) / q) =
      -q⁻¹ * (jTheta (q ^ 2) q * appellLerch 1 (q ^ 2) q) / 2 := by
    rw [← h4]; ring
  rw [n18_frM, hφ, h5, h6]
  change _ = appellLerch 1 (q ^ 2) q
  field_simp

/-! ### Step 0: summation by parts -/

/-- `d_l = q^{l(2l−1)}/(q; q)_{2l}`, the sum of the terms `2l − 1` and `2l` of the Euler series
`Σ_m q^{m(m+1)/2}/(q; q)_m`. -/
noncomputable def n18_d (q : ℂ) (l : ℕ) : ℂ := q ^ (2 * l).choose 2 / qPochhammer q q (2 * l)

/-- `Σ_l d_l = (−q; q)∞` (the even part of Euler's expansion at `y = ±1`). -/
theorem n18_hasSum_d (hq : ‖q‖ < 1) : HasSum (n18_d q) (qPochhammerInf (-q) q) := by
  have h := hasSum_eulerCoeff_even hq 1
  rw [qPochhammerInf_one hq, zero_add, qPochhammerInf_eq_one_sub_mul (-1) hq, neg_one_mul] at h
  have e : qPochhammerInf (-q) q = (1 - -1) * qPochhammerInf (-q) q / 2 := by ring
  rw [e]
  refine h.congr_fun fun l ↦ ?_
  rw [n18_d, eulerCoeff, one_pow, mul_one, (even_two_mul l).neg_one_pow, one_mul]

/-- `Σ_m q^{m(m+1)/2}/(q; q)_m = (−q; q)∞`. -/
theorem n18_hasSum_e (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ q ^ (m + 1).choose 2 / qPochhammer q q m) (qPochhammerInf (-q) q) := by
  refine (hasSum_qPochhammerInf_euler' hq (-q)).congr_fun fun m ↦ ?_
  have h1 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [eulerCoeff, choose_two_succ', pow_add, neg_pow]
  linear_combination (-(q ^ m.choose 2 * q ^ m / qPochhammer q q m)) * h1

/-- Two consecutive terms of the Euler series: for odd `N = 2l + 1`,
`q^{N(N+1)/2}/(q; q)_N + q^{(N+1)(N+2)/2}/(q; q)_{N+1} = d_{l+1}`. -/
theorem n18_pair (hq : ‖q‖ < 1) (l N N' : ℕ) (hN : N = 2 * l + 1) (hN' : N' = N + 1) :
    q ^ (N + 1).choose 2 / qPochhammer q q N + q ^ (N' + 1).choose 2 / qPochhammer q q N' =
      n18_d q (l + 1) := by
  subst hN' hN
  have hP1 := qPochhammer_self_ne_zero hq (2 * l + 1)
  have hP2 := qPochhammer_self_ne_zero hq (2 * l + 1 + 1)
  have hs : qPochhammer q q (2 * l + 1 + 1) =
      qPochhammer q q (2 * l + 1) * (1 - q * q ^ (2 * l + 1)) := by
    rw [qPochhammer, prod_range_succ, ← qPochhammer]
  have hd : 1 - q * q ^ (2 * l + 1) ≠ 0 := by
    rw [hs] at hP2; exact right_ne_zero_of_mul hP2
  have c1 : (2 * l + 1 + 1 + 1).choose 2 = (2 * l + 1 + 1).choose 2 + (2 * l + 1 + 1) :=
    choose_two_succ' (2 * l + 1 + 1)
  rw [n18_d, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, c1, hs, pow_add, pow_succ q (2 * l + 1)]
  generalize (2 * l + 1 + 1).choose 2 = C
  generalize qPochhammer q q (2 * l + 1) = P at hP1 ⊢
  rw [mul_comm q] at hd ⊢
  generalize q ^ (2 * l + 1) = X at hd ⊢
  generalize q ^ C = Y
  field_simp
  ring

/-- `τ_{2k} = Σ_{l>k} d_l`. -/
theorem n18_hasSum_tau (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun i : ℕ ↦ n18_d q (k + 1 + i)) (n18_tau q (2 * k)) := by
  set f : ℕ → ℂ := fun i ↦
    q ^ (2 * k + 1 + i + 1).choose 2 / qPochhammer q q (2 * k + 1 + i) with hf
  have hs : Summable f :=
    (n18_hasSum_e hq).summable.comp_injective (add_right_injective (2 * k + 1))
  have hi1 : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b h ↦ by simpa using h
  have hi2 : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b h ↦ by simpa using h
  have h1 : HasSum (fun i : ℕ ↦ f (2 * i)) (∑' i : ℕ, f (2 * i)) :=
    (hs.comp_injective hi1).hasSum
  have h2 : HasSum (fun i : ℕ ↦ f (2 * i + 1)) (∑' i : ℕ, f (2 * i + 1)) :=
    (hs.comp_injective hi2).hasSum
  have h3 := h1.add h2
  have h4 : n18_tau q (2 * k) = ∑' i : ℕ, f (2 * i) + ∑' i : ℕ, f (2 * i + 1) :=
    (HasSum.even_add_odd (f := f) h1 h2).tsum_eq
  rw [h4]
  refine h3.congr_fun fun i ↦ ?_
  rw [show k + 1 + i = k + i + 1 by omega]
  exact (n18_pair hq (k + i) (2 * k + 1 + 2 * i) (2 * k + 1 + (2 * i + 1)) (by omega)
    (by omega)).symm

/-- The exponent of the double series of Step 0. -/
theorem n18_choose_two_double (k i : ℕ) :
    (2 * (k + 1 + i)).choose 2 =
      k * (k + 1) + ((k + 1) ^ 2 + 2 * i ^ 2 + 3 * i + 4 * k * i) := by
  have h := add_two_mul_choose_two (2 * (k + 1 + i))
  apply Nat.eq_of_mul_eq_mul_left two_pos
  zify at h ⊢
  linear_combination h

/-- `C(2l, 2) = l² + 2·C(l, 2)`. -/
theorem n18_choose_two_two_mul (l : ℕ) : (2 * l).choose 2 = l ^ 2 + 2 * l.choose 2 := by
  have h1 := add_two_mul_choose_two (2 * l)
  have h2 := add_two_mul_choose_two l
  apply Nat.eq_of_mul_eq_mul_left two_pos
  zify at h1 h2 ⊢
  linear_combination h1 - 2 * h2

/-- `Q^{k(k+1)/2} = q^{k(k+1)}` for `Q = q²`. -/
theorem n18_sq_pow_choose (q : ℂ) (k : ℕ) : (q ^ 2) ^ (k + 1).choose 2 = q ^ (k * (k + 1)) := by
  rw [← pow_mul]
  congr 1
  have h := add_two_mul_choose_two (k + 1)
  zify at h ⊢
  linear_combination h

/-- **Step 0** of the proof of Theorem 66 (v73): for `z ∉ q^{2ℤ}` the series of `𝔰` converges and
`𝔰 = Σ_{k≥0} (−1)ᵏq^{k²}·m(q^{2k}, q², z)/(q; q)_{2k} − (−q; q)∞·m(1, q², z)`. -/
theorem n18_step0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ (q ^ 2) ^ k) :
    Summable (fun k : ℕ ↦ (-1) ^ k * (q ^ (k * (k + 1)))⁻¹ * n18_tau q (2 * k)) ∧
    HasSum (fun k : ℕ ↦ (-1) ^ k * q ^ (k ^ 2) * n14_m ((q ^ 2) ^ k) (q ^ 2) z /
        qPochhammer q q (2 * k))
      (n18_frs q + qPochhammerInf (-q) q * n14_m 1 (q ^ 2) z) := by
  have hQ0 := n18_sq_ne_zero hq0
  have hQ := n18_norm_sq_lt hq
  set c : ℕ → ℂ := fun k ↦ (-1) ^ k * (q ^ (k * (k + 1)))⁻¹ with hc
  set F : ℕ × ℕ → ℂ := fun x ↦ c x.1 * n18_d q (x.1 + 1 + x.2) with hF
  have hδ := qPochhammerInf_norm_pos hq
  -- the double series converges absolutely
  have hFs : Summable F := by
    have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
    have hs := hg.mul_of_nonneg (hg.div_const (qPochhammerInf ‖q‖ ‖q‖))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hs fun x ↦ ?_
    obtain ⟨k, i⟩ := x
    have hk : q ^ (k * (k + 1)) ≠ 0 := pow_ne_zero _ hq0
    have hP := qPochhammer_self_ne_zero hq (2 * (k + 1 + i))
    have e : F (k, i) = (-1) ^ k * q ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 3 * i + 4 * k * i) /
        qPochhammer q q (2 * (k + 1 + i)) := by
      simp only [hF, hc, n18_d]
      rw [n18_choose_two_double, pow_add]
      generalize q ^ (k * (k + 1)) = A at hk ⊢
      generalize q ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 3 * i + 4 * k * i) = B
      generalize qPochhammer q q (2 * (k + 1 + i)) = P at hP ⊢
      field_simp
    rw [e, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq (2 * (k + 1 + i))
    have h3 : ‖q‖ ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 3 * i + 4 * k * i) ≤ ‖q‖ ^ k * ‖q‖ ^ i := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖q‖ ^ ((k + 1) ^ 2 + 2 * i ^ 2 + 3 * i + 4 * k * i) /
          ‖qPochhammer q q (2 * (k + 1 + i))‖
        ≤ ‖q‖ ^ k * ‖q‖ ^ i / qPochhammerInf ‖q‖ ‖q‖ := by gcongr
      _ = ‖q‖ ^ k * (‖q‖ ^ i / qPochhammerInf ‖q‖ ‖q‖) := by ring
  -- rows
  have hR := hFs.hasSum.prod_fiberwise fun k ↦ (n18_hasSum_tau hq k).mul_left (c k)
  -- antidiagonals
  have hA : HasSum (fun n : ℕ ↦ n18_d q (n + 1) * ∑ k ∈ range (n + 1), c k) (∑' x, F x) := by
    have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      hFs.hasSum
    have h3 := h2.sigma fun n ↦ hasSum_fintype _
    refine h3.congr_fun fun n ↦ ?_
    change _ = ∑ x : antidiagonal n, F x.1
    rw [Finset.sum_coe_sort (antidiagonal n) F, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + 1 + (n - k) = n + 1 := by
      have := mem_range.mp hk
      omega
    simp only [hF]
    rw [hkn]; ring
  have hA0 := HasSum.zero_add (f := fun l : ℕ ↦ n18_d q l * ∑ k ∈ range l, c k) hA
  -- the partial sums are Appell–Lerch values
  have hd := (n18_hasSum_d hq).mul_right (n14_m 1 (q ^ 2) z)
  have ht := hd.sub hA0
  refine ⟨hR.summable, ?_⟩
  have hval : n18_frs q + qPochhammerInf (-q) q * n14_m 1 (q ^ 2) z =
      qPochhammerInf (-q) q * n14_m 1 (q ^ 2) z -
        (n18_d q 0 * ∑ k ∈ range 0, c k + ∑' x, F x) := by
    rw [n18_frs, hR.tsum_eq, range_zero, sum_empty]; ring
  rw [hval]
  refine ht.congr_fun fun l ↦ ?_
  have h := appellLerch_pow_mul hQ0 hQ one_ne_zero hz0 hz (by simpa using hz) l
  have hP := qPochhammer_self_ne_zero hq (2 * l)
  have hC : (q ^ 2) ^ l.choose 2 ≠ 0 := pow_ne_zero _ hQ0
  have hsum : ∑ k ∈ range l, c k =
      ∑ n ∈ range l, (-1 : ℂ) ^ n * ((q ^ 2) ^ (n + 1).choose 2)⁻¹ * ((1 : ℂ) ^ (n + 1))⁻¹ :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [hc, n18_sq_pow_choose, one_pow, inv_one, mul_one]
  have hs2 : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hpw : q ^ (2 * l).choose 2 = q ^ (l ^ 2) * (q ^ 2) ^ l.choose 2 := by
    rw [n18_choose_two_two_mul, pow_add, pow_mul]
  rw [mul_one, one_pow, mul_one, ← hsum] at h
  change (-1) ^ l * q ^ (l ^ 2) * appellLerch ((q ^ 2) ^ l) (q ^ 2) z / qPochhammer q q (2 * l) = _
  rw [h, n18_d, hpw]
  change _ = _ * appellLerch 1 (q ^ 2) z - _
  generalize appellLerch 1 (q ^ 2) z = M
  generalize ∑ k ∈ range l, c k = Sg
  generalize q ^ (l ^ 2) = A
  generalize (q ^ 2) ^ l.choose 2 = B
  generalize qPochhammer q q (2 * l) = P
  generalize (-1 : ℂ) ^ l = sg at hs2 ⊢
  linear_combination (A * B * (M - Sg) / P) * hs2

/-! ### Step A -/

/-- `b_k = (−1)ᵏq^{k²}/(q; q)_{2k}`. -/
noncomputable def n18_b66 (q : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * q ^ (k ^ 2) / qPochhammer q q (2 * k)

/-- `Σ_k |b_k| < ∞`. -/
theorem n18_summable_norm_b66 (hq : ‖q‖ < 1) : Summable fun k : ℕ ↦ ‖n18_b66 q k‖ := by
  have hδ := qPochhammerInf_norm_pos hq
  have h := (summable_geometric_of_lt_one (norm_nonneg q) hq).div_const
    (qPochhammerInf ‖q‖ ‖q‖)
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [n18_b66, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq (2 * k)
  have h3 : ‖q‖ ^ (k ^ 2) ≤ ‖q‖ ^ k :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero k)
  gcongr

/-- `(a²)ᵏ = (aᵏ)²` for `k ∈ ℤ`. -/
theorem n18_sq_zpow_eq (a : ℂ) (k : ℤ) : (a ^ 2) ^ k = (a ^ k) ^ 2 := by
  rw [← zpow_natCast a 2, ← zpow_mul, ← zpow_natCast (a ^ k) 2, ← zpow_mul, mul_comm]

/-- The exponent identity of the substitution `n = r + k` in Step A. -/
theorem n18_exp_col66 (n : ℤ) (k : ℕ) :
    (k : ℤ) ^ 2 + 2 * zTri (n - k) = 2 * zTri n + ((2 * k).choose 2 : ℕ) - 2 * n * k := by
  have h1 := zTri_mul_two (n - k)
  have h2 := zTri_mul_two n
  have h3 : (((2 * k).choose 2 : ℕ) : ℤ) = 2 * (k : ℤ) ^ 2 - k := by
    have := add_two_mul_choose_two (2 * k)
    zify at this
    linarith
  rw [h3]; linear_combination h1 - h2

/-- The summand over `n` in Step A after Euler's identity. -/
noncomputable def n18_F66 (q w : ℂ) (n : ℤ) : ℂ :=
  (-1) ^ n * (q ^ 2) ^ zTri n * (w ^ 2) ^ n / (1 - w ^ 2 * (q ^ 2) ^ n) *
    ((qPochhammerInf (q ^ (-n) / w) q + qPochhammerInf (-(q ^ (-n) / w)) q) / 2)

/-- `w² ∉ q^{2ℤ}` for `w ∉ ±q^ℤ`. -/
theorem n18_sq_ne_sq_zpow {w : ℂ} (hw : ∀ k : ℤ, w ≠ q ^ k) (hnw : ∀ k : ℤ, -w ≠ q ^ k)
    (k : ℤ) : w ^ 2 ≠ (q ^ 2) ^ k := fun h ↦ by
  rw [n18_sq_zpow_eq] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact hw k h1
  · exact hnw k (by rw [h1, neg_neg])

/-- **The double series of Step A** (v73 §4): for `w ∉ ±q^ℤ`, `z = w²`, the sums over `r` first
and over `k` first (with `n = r + k`, by the even part of Euler's identity) of
`(−1)ᵏq^{k²}(−1)ʳq^{r(r+1)}zʳ/((q; q)_{2k}(1 − zq^{2(r+k)}))`. -/
theorem n18_hasSum_double66 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ k : ℤ, w ≠ q ^ k) (hnw : ∀ k : ℤ, -w ≠ q ^ k) :
    ∃ S : ℂ, HasSum (fun k : ℕ ↦ n18_b66 q k *
        (-(w ^ 2)⁻¹ * (jTheta (q ^ 2) (w ^ 2) * appellLerch ((q ^ 2) ^ k) (q ^ 2) (w ^ 2)))) S ∧
      HasSum (n18_F66 q w) S := by
  have hQ0 := n18_sq_ne_zero hq0
  have hQ := n18_norm_sq_lt hq
  have hz0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  have hzQ := n18_sq_ne_sq_zpow hw hnw
  set τ : ℤ → ℂ := fun r ↦ (-1) ^ r * (q ^ 2) ^ zTri r * (w ^ 2) ^ r with hτ
  set g : ℕ × ℤ → ℂ := fun x ↦
    n18_b66 q x.1 * (τ x.2 / (1 - (q ^ 2) ^ x.1 * w ^ 2 * (q ^ 2) ^ x.2)) with hg
  obtain ⟨δ, hδ, hδle⟩ := exists_le_norm_one_sub_zpow_mul hQ0 hQ hz0 hzQ
  have hgs : Summable g := by
    have hs := (n18_summable_norm_b66 hq).mul_of_nonneg
      ((summable_norm_alTri hQ0 hQ hz0).div_const δ) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ div_nonneg (norm_nonneg _) hδ.le)
    refine Summable.of_norm_bounded hs fun x ↦ ?_
    have e : (q ^ 2) ^ x.1 * w ^ 2 * (q ^ 2) ^ x.2 = (q ^ 2) ^ ((x.1 : ℤ) + x.2) * w ^ 2 := by
      rw [zpow_add₀ hQ0, zpow_natCast]; ring
    rw [hg, norm_mul, norm_div, e]
    gcongr
    exact hδle _
  refine ⟨∑' x, g x, ?_, ?_⟩
  · refine hgs.hasSum.prod_fiberwise fun k ↦ ?_
    have hxz : ∀ m : ℤ, (q ^ 2) ^ k * w ^ 2 ≠ (q ^ 2) ^ m := fun m h ↦ hzQ (m - k) (by
      rw [zpow_sub₀ hQ0, ← h, zpow_natCast]; field_simp)
    have h := (hasSum_alTri hQ0 hQ (pow_ne_zero k hQ0) hz0 hxz).mul_left (n18_b66 q k)
    rwa [alSum_eq hQ0 hQ hz0 hzQ] at h
  · have hsh := ((Equiv.refl ℕ).prodShear fun k : ℕ ↦ Equiv.subRight (k : ℤ)).hasSum_iff.mpr
      hgs.hasSum
    refine ((Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hsh).prod_fiberwise fun n ↦ ?_
    have h := (hasSum_eulerCoeff_even hq (q ^ (-n) / w)).mul_left
      ((-1) ^ n * (q ^ 2) ^ zTri n * (w ^ 2) ^ n / (1 - w ^ 2 * (q ^ 2) ^ n))
    rw [n18_F66]
    refine h.congr_fun fun k ↦ ?_
    have hpp : q ^ (k ^ 2) * (q ^ 2) ^ zTri (n - k) =
        (q ^ 2) ^ zTri n * q ^ (2 * k).choose 2 * (q ^ (-n)) ^ (2 * k) := by
      rw [← zpow_natCast q (k ^ 2), ← zpow_natCast q ((2 * k).choose 2), n18_sq_zpow,
        n18_sq_zpow, ← zpow_natCast (q ^ (-n)) (2 * k), ← zpow_mul, ← zpow_add₀ hq0,
        ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      push_cast
      linear_combination n18_exp_col66 n k
    have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
      rw [← inv_pow]; norm_num
    have hs1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    have e1 : (q ^ 2) ^ k * w ^ 2 * (q ^ 2) ^ (n - k) = w ^ 2 * (q ^ 2) ^ n := by
      rw [zpow_sub₀ hQ0, zpow_natCast]; field_simp
    have hP := qPochhammer_self_ne_zero hq (2 * k)
    have hzk : (w ^ 2) ^ k ≠ 0 := pow_ne_zero k hz0
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodShear_apply,
      Equiv.refl_apply, Equiv.subRight_apply, hg, hτ]
    rw [e1, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, div_eq_mul_inv ((-1 : ℂ) ^ n),
      hinv, zpow_sub₀ hz0, zpow_natCast, n18_b66, eulerCoeff, div_pow, pow_mul w 2 k,
      (even_two_mul k).neg_one_pow, one_mul]
    linear_combination ((-1) ^ n * (w ^ 2) ^ n / (w ^ 2) ^ k /
      qPochhammer q q (2 * k) / (1 - w ^ 2 * (q ^ 2) ^ n)) * hpp +
        ((-1) ^ n * q ^ (k ^ 2) * (q ^ 2) ^ zTri (n - k) * (w ^ 2) ^ n / (w ^ 2) ^ k /
          qPochhammer q q (2 * k) / (1 - w ^ 2 * (q ^ 2) ^ n)) * hs1

/-- One half of the summand of Step A is a term of `𝒜₋(−w)`. -/
theorem n18_half66 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ k : ℤ, w ≠ q ^ k) (hnw : ∀ k : ℤ, -w ≠ q ^ k) (n : ℤ) :
    (-1) ^ n * (q ^ 2) ^ zTri n * (w ^ 2) ^ n / (1 - w ^ 2 * (q ^ 2) ^ n) *
        qPochhammerInf (q ^ (-n) / w) q =
      -(jTheta q w / (w * qPochhammerInf q q)) * calATerm q (-1) (-w) n := by
  have hJ := qPochhammerInf_self_ne_zero hq
  have hX : q ^ n ≠ 0 := zpow_ne_zero n hq0
  have hT : q ^ zTri n ≠ 0 := zpow_ne_zero _ hq0
  have hW : w ^ n ≠ 0 := zpow_ne_zero n hw0
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have d1 : 1 - w * q ^ n ≠ 0 := by
    rw [mul_comm]; exact one_sub_mul_zpow_ne_zero hw n
  have d2 : 1 + w * q ^ n ≠ 0 := by
    have := one_sub_mul_zpow_ne_zero hnw n
    rwa [mul_neg, sub_neg_eq_add, mul_comm] at this
  have hG : qPochhammerInf (w * q ^ n * q) q ≠ 0 :=
    qPochhammerInf_ne_zero _ hq fun i h ↦ hw (-(n + 1 + i)) (by
      rw [zpow_neg, zpow_add₀ hq0, zpow_add₀ hq0, zpow_one, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h))
  have harg : q ^ (-n) / w = q / (w * q ^ n * q) := by
    rw [zpow_neg]; field_simp
  have hθ : jTheta q (w * q ^ n * q) =
      -(-1) ^ n * (q ^ zTri n)⁻¹ * ((w ^ n)⁻¹ * w⁻¹) * jTheta q w := by
    have h := jTheta_zpow_mul hq0 hq hw0 (n + 1)
    rw [← zTri_eq_zChoose2, zpow_neg, zpow_neg, zpow_add_one₀ hq0, zpow_add_one₀ hw0,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_inv] at h
    rw [show w * q ^ n * q = q ^ n * q * w by ring, h]; ring
  have hA : calATerm q (-1) (-w) n = (-1) ^ n * q ^ zTri n * ((-1) ^ n * w ^ n) /
      ((1 + w * q ^ n) * ((1 - w * q ^ n) * qPochhammerInf (w * q ^ n * q) q)) := by
    rw [calATerm, neg_eq_neg_one_mul w, mul_zpow, ← neg_eq_neg_one_mul,
      show -w * -1 * q ^ n = w * q ^ n by ring, qPochhammerInf_eq_one_sub_mul (w * q ^ n) hq,
      show 1 - -w * q ^ n = 1 + w * q ^ n by ring]
  rw [n18_sq_zpow_eq q n, n18_sq_zpow_eq q (zTri n), n18_sq_zpow_eq w n, harg,
    n18_qPochhammerInf_div hq hG, hθ, hA,
    show 1 - w ^ 2 * (q ^ n) ^ 2 = (1 - w * q ^ n) * (1 + w * q ^ n) by ring]
  generalize qPochhammerInf (w * q ^ n * q) q = G at hG ⊢
  generalize jTheta q w = j
  generalize qPochhammerInf q q = J at hJ ⊢
  generalize q ^ n = X at hX d1 d2 ⊢
  generalize q ^ zTri n = T at hT ⊢
  generalize w ^ n = W at hW ⊢
  generalize (-1 : ℂ) ^ n = sg at hs ⊢
  field_simp

/-- `j(w²; q²) = j(w; q)·j(−w; q)·(q²; q²)∞/(q; q)∞²`. -/
theorem n18_jTheta_sq (hq : ‖q‖ < 1) (w : ℂ) :
    jTheta (q ^ 2) (w ^ 2) =
      jTheta q w * jTheta q (-w) * qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q q ^ 2 := by
  have hJ := qPochhammerInf_self_ne_zero hq
  rw [jTheta, jTheta, jTheta, ← qPochhammerInf_mul_neg hq w,
    show q ^ 2 / w ^ 2 = (q / w) ^ 2 by ring, ← qPochhammerInf_mul_neg hq (q / w),
    show q / -w = -(q / w) by ring]
  field_simp

/-- `−qʲ ≠ 1` for `j ≥ 0`. -/
theorem n18_neg_one_mul_pow_ne (hq : ‖q‖ < 1) (j : ℕ) : (-1 : ℂ) * q ^ j ≠ 1 := fun h ↦
  neg_one_ne_zpow two_ne_zero hq j (by rw [zpow_natCast]; linear_combination h)

/-- The series of `𝒜₋(ζ)` converges for `ζ ∉ ±q^ℤ`. -/
theorem n18_summable_calATerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) (hnζ : ∀ k : ℤ, -ζ ≠ q ^ k) : Summable (calATerm q (-1) ζ) :=
  (hasSum_calACoeff_mul_appellLerch hq0 hq (by norm_num) (n18_neg_one_mul_pow_ne hq) hζ0 hζ
    (by simpa using hnζ)).1

/-- **Step A** of the proof of Theorem 66 (v73): for `w ∉ ±q^ℤ`,
`Σ_k (−1)ᵏq^{k²}·m(q^{2k}, q², w²)/(q; q)_{2k} = ½(q; q²)∞·[a₋(w) + a₋(−w)]`. -/
theorem n18_stepA66 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ k : ℤ, w ≠ q ^ k) (hnw : ∀ k : ℤ, -w ≠ q ^ k) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * q ^ (k ^ 2) * n14_m ((q ^ 2) ^ k) (q ^ 2) (w ^ 2) /
        qPochhammer q q (2 * k))
      (qPochhammerInf q (q ^ 2) / 2 * (calAQuot q (-1) w + calAQuot q (-1) (-w))) := by
  have hQ0 := n18_sq_ne_zero hq0
  have hQ := n18_norm_sq_lt hq
  have hJ := qPochhammerInf_self_ne_zero hq
  have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hnw0 : -w ≠ 0 := neg_ne_zero.mpr hw0
  have hnnw : ∀ k : ℤ, - -w ≠ q ^ k := by simpa using hw
  have hj := jTheta_ne_zero hq0 hq hw0 hw
  have hjn := jTheta_ne_zero hq0 hq hnw0 hnw
  obtain ⟨S, hT, hF⟩ := n18_hasSum_double66 hq0 hq hw0 hw hnw
  -- the sum over `n` in terms of `𝒜₋(±w)`
  have h1 := (n18_summable_calATerm hq0 hq hnw0 hnw hnnw).hasSum.mul_left
    (-(jTheta q w / (w * qPochhammerInf q q)) / 2)
  have h2 := (n18_summable_calATerm hq0 hq hw0 hw hnw).hasSum.mul_left
    (-(jTheta q (-w) / (-w * qPochhammerInf q q)) / 2)
  have hS := hF.unique ((h1.add h2).congr_fun fun n ↦ by
    have e1 := n18_half66 hq0 hq hw0 hw hnw n
    have e2 := n18_half66 hq0 hq hnw0 hnw hnnw n
    rw [neg_sq, neg_neg, show q ^ (-n) / -w = -(q ^ (-n) / w) by ring] at e2
    rw [n18_F66]
    linear_combination e1 / 2 + e2 / 2)
  -- the series
  have hT2 := hT.mul_left (-(w ^ 2) / jTheta (q ^ 2) (w ^ 2))
  have hjz : jTheta (q ^ 2) (w ^ 2) ≠ 0 :=
    jTheta_ne_zero hQ0 hQ (pow_ne_zero 2 hw0) (n18_sq_ne_sq_zpow hw hnw)
  have hval : -(w ^ 2) / jTheta (q ^ 2) (w ^ 2) * S =
      qPochhammerInf q (q ^ 2) / 2 * (calAQuot q (-1) w + calAQuot q (-1) (-w)) := by
    rw [hS, calAQuot, calAQuot, calA, calA, n18_jTheta_sq hq, n18_e1_eq hq]
    have hPi : qPochhammerInf q (q ^ 2) ≠ 0 := by
      have := n18_e1_eq hq
      rw [this] at hJ
      exact left_ne_zero_of_mul hJ
    generalize jTheta q (-w) = j2 at hjn ⊢
    generalize jTheta q w = j1 at hj ⊢
    generalize ∑' r : ℤ, calATerm q (-1) (-w) r = A2
    generalize ∑' r : ℤ, calATerm q (-1) w r = A1
    field_simp
    ring
  rw [← hval]
  refine hT2.congr_fun fun k ↦ ?_
  have hP := qPochhammer_self_ne_zero hq (2 * k)
  change _ = -(w ^ 2) / jTheta (q ^ 2) (w ^ 2) * (n18_b66 q k *
    (-(w ^ 2)⁻¹ * (jTheta (q ^ 2) (w ^ 2) * appellLerch ((q ^ 2) ^ k) (q ^ 2) (w ^ 2))))
  rw [n18_b66]
  field_simp

/-! ### Step B -/

/-- `½ + Λ = Σ_{j≥0} (−1)ʲq^{j²+j}/((q; q)_j(1 + qʲ))` (v73; the term `j = 0` is `½`). -/
noncomputable def n18_Lam (q : ℂ) : ℂ :=
  ∑' j : ℕ, (-1) ^ j * q ^ (j ^ 2 + j) / (qPochhammer q q j * (1 + q ^ j))

/-- `m(−qʲ, q, z) = q^{j(j−1)/2}·[m(−1, q, z) + β_{j−1}]`. -/
theorem n18_m_neg_pow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hnz : ∀ k : ℤ, -z ≠ q ^ k) (j : ℕ) :
    appellLerch (q ^ j * -1) q z = q ^ j.choose 2 * (appellLerch (-1) q z + n18_bt q j) := by
  have h := appellLerch_pow_mul hq0 hq (by norm_num : (-1 : ℂ) ≠ 0) hz0 hz (by simpa using hnz) j
  have hs : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hsum : ∑ n ∈ range j, (-1 : ℂ) ^ n * (q ^ (n + 1).choose 2)⁻¹ * ((-1 : ℂ) ^ (n + 1))⁻¹ =
      -∑ m ∈ range j, (q ^ (m + 1).choose 2)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    have h1 : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ (n + 1))⁻¹ = -1 := by
      rw [pow_succ, mul_inv]
      have : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    linear_combination (q ^ (n + 1).choose 2)⁻¹ * h1
  rw [h, hsum, n18_bt]
  linear_combination (q ^ j.choose 2 *
    (appellLerch (-1) q z + ∑ m ∈ range j, (q ^ (m + 1).choose 2)⁻¹)) * hs

/-- **Step B** of the proof of Theorem 66 (v73): for `z ∉ ±q^ℤ` the series of `𝒮` converges and
`𝒮 = (q; q)∞·a₋(z) − (q; q)∞·m(1, q, z)/(−1; q)∞ − m(−1, q, z)·(½ + Λ)`
(`(q; q)∞/(−1; q)∞ = ½(q; q)∞(q; q²)∞`). -/
theorem n18_stepB66 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hnz : ∀ k : ℤ, -z ≠ q ^ k) :
    Summable (fun j : ℕ ↦ (-1) ^ j * q ^ (j ^ 2 + j) * n18_bt q j /
      (qPochhammer q q j * (1 + q ^ j))) ∧
    n18_calS q = qPochhammerInf q q * calAQuot q (-1) z -
      qPochhammerInf q q * n14_m 1 q z / qPochhammerInf (-1) q - n14_m (-1) q z * n18_Lam q := by
  have hu := n18_neg_one_mul_pow_ne hq
  have hB := (hasSum_calACoeff_mul_appellLerch hq0 hq (by norm_num) hu hz0 hz
    (by simpa using hnz)).2
  set L : ℕ → ℂ := fun j ↦
    (-1) ^ j * q ^ (j ^ 2 + j) / (qPochhammer q q j * (1 + q ^ j)) with hL
  have hLc : ∀ j : ℕ, L j = -(calACoeff q (-1) j * q ^ j.choose 2) := fun j ↦ by
    have hpw : q ^ (j ^ 2 + j) = q ^ j.choose 2 * q ^ j.choose 2 * q ^ j * q ^ j := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := add_two_mul_choose_two j
      omega
    have hd : 1 + q ^ j ≠ 0 := fun h ↦ hu j (by linear_combination -h)
    have hP := qPochhammer_self_ne_zero hq j
    simp only [hL]
    rw [calACoeff, eulerCoeff, hpw, show (1 : ℂ) - -1 * q ^ j = 1 + q ^ j by ring]
    generalize q ^ j.choose 2 = A
    generalize qPochhammer q q j = P at hP ⊢
    field_simp
  have hLs : Summable L := by
    refine Summable.of_norm_bounded (summable_norm_calACoeff hq0 hq hu) fun j ↦ ?_
    rw [hLc, norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  have h1 := (hLs.hasSum.mul_right (appellLerch (-1) q z)).neg
  have hS : HasSum (fun j : ℕ ↦ (-1) ^ j * q ^ (j ^ 2 + j) * n18_bt q j /
      (qPochhammer q q j * (1 + q ^ j)))
      (-((∑' j : ℕ, L j) * appellLerch (-1) q z) -
        qPochhammerInf q q * (appellLerch 1 q z / qPochhammerInf (-1) q - calAQuot q (-1) z)) := by
    refine (h1.sub hB).congr_fun fun j ↦ ?_
    rw [n18_m_neg_pow hq0 hq hz0 hz hnz, hLc]
    have e : (-1 : ℂ) ^ j * q ^ (j ^ 2 + j) * n18_bt q j / (qPochhammer q q j * (1 + q ^ j)) =
        L j * n18_bt q j := by simp only [hL]; ring
    rw [e, hLc]; ring
  refine ⟨hS.summable, ?_⟩
  rw [n18_calS, hS.tsum_eq, n18_Lam]
  change _ = qPochhammerInf q q * calAQuot q (-1) z -
      qPochhammerInf q q * appellLerch 1 q z / qPochhammerInf (-1) q -
        appellLerch (-1) q z * ∑' j : ℕ, L j
  ring

/-! ### The conclusion -/

/-- **`X` with the values of `P`** (v73, the last display but one of the proof of Theorem 66):
`X = 𝒮/(q²; q²)∞ + ½(q; q²)∞²·𝔪(q) + [(q; q²)∞²/(q; q)∞³]·[P(q; q²) − ½P(−1; q)]`. -/
theorem n18_X_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n18_X q = n18_calS q / qPochhammerInf (q ^ 2) (q ^ 2) +
      1 / 2 * qPochhammerInf q (q ^ 2) ^ 2 * n14_frakm q +
        qPochhammerInf q (q ^ 2) ^ 2 / qPochhammerInf q q ^ 3 *
          (weierP (q ^ 2) q - 1 / 2 * weierP q (-1)) := by
  have hQ0 := n18_sq_ne_zero hq0
  have hQ := n18_norm_sq_lt hq
  have hJ2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  -- the point `w = i`
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI : ∀ k : ℤ, Complex.I ≠ q ^ k :=
    n18_unit_ne_zpow hq Complex.norm_I fun h ↦ by
      have := congrArg Complex.im h
      simp at this
  have hnI : ∀ k : ℤ, -Complex.I ≠ q ^ k :=
    n18_unit_ne_zpow hq (by rw [norm_neg, Complex.norm_I]) fun h ↦ by
      have := congrArg Complex.im h
      simp at this
  have hnI0 : -Complex.I ≠ 0 := neg_ne_zero.mpr hI0
  have hnnI : ∀ k : ℤ, - -Complex.I ≠ q ^ k := by simpa using hI
  have hm1 : ∀ k : ℤ, (-1 : ℂ) ≠ q ^ k := neg_one_ne_zpow two_ne_zero hq
  have hone : (-1 : ℂ) ≠ 0 := by norm_num
  have hII0 : Complex.I ^ 2 ≠ 0 := pow_ne_zero 2 hI0
  have hIIQ := n18_sq_ne_sq_zpow hI hnI
  -- Step 0 at `z = i²`, Step A at `w = i`, Step B at `z = ±i`
  have hXA : n18_frs q + qPochhammerInf (-q) q * appellLerch 1 (q ^ 2) (Complex.I ^ 2) =
      qPochhammerInf q (q ^ 2) / 2 *
        (calAQuot q (-1) Complex.I + calAQuot q (-1) (-Complex.I)) :=
    (n18_step0 hq0 hq hII0 hIIQ).2.unique (n18_stepA66 hq0 hq hI0 hI hnI)
  have hB1 : n18_calS q = qPochhammerInf q q * calAQuot q (-1) Complex.I -
      qPochhammerInf q q * appellLerch 1 q Complex.I / qPochhammerInf (-1) q -
        appellLerch (-1) q Complex.I * n18_Lam q := (n18_stepB66 hq0 hq hI0 hI hnI).2
  have hB2 : n18_calS q = qPochhammerInf q q * calAQuot q (-1) (-Complex.I) -
      qPochhammerInf q q * appellLerch 1 q (-Complex.I) / qPochhammerInf (-1) q -
        appellLerch (-1) q (-Complex.I) * n18_Lam q := (n18_stepB66 hq0 hq hnI0 hnI hnnI).2
  have hP40 : appellLerch (-1) q (-Complex.I) = -appellLerch (-1) q Complex.I :=
    n14_lemmaP40 hq0 hq hI0 hI fun k h ↦ hnI k (by rw [h, neg_neg])
  -- the values of `m(1, ·, ·)`
  have e1 : appellLerch 1 q Complex.I = appellLerch 1 q (-1) +
      (weierP q Complex.I - weierP q (-1)) / qPochhammerInf q q ^ 3 := by
    rw [← appellLerch_one_sub_eq_weierP hq0 hq hone hI0 hm1 hI]; ring
  have e2 : appellLerch 1 q (-Complex.I) = appellLerch 1 q (-1) +
      (weierP q (-Complex.I) - weierP q (-1)) / qPochhammerInf q q ^ 3 := by
    rw [← appellLerch_one_sub_eq_weierP hq0 hq hone hnI0 hm1 hnI]; ring
  have e3 : appellLerch 1 (q ^ 2) q = appellLerch 1 (q ^ 2) (Complex.I ^ 2) +
      (weierP (q ^ 2) q - weierP (q ^ 2) (Complex.I ^ 2)) /
        qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by
    rw [← appellLerch_one_sub_eq_weierP hQ0 hQ hII0 hq0 hIIQ (n18_ne_sq_zpow hq0 hq)]; ring
  have e4 : weierP q (-Complex.I) = 4 * weierP (q ^ 2) (Complex.I ^ 2) - weierP q Complex.I := by
    rw [← weierP_add_neg hq0 hq hI0 hI hnI]; ring
  -- the products
  have p1 := n18_e1_eq hq
  have p2 : qPochhammerInf (-q) q = (qPochhammerInf q (q ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (qPochhammerInf_neg_mul_odd hq)
  have p3 : qPochhammerInf (-1) q = 2 * (qPochhammerInf q (q ^ 2))⁻¹ := by
    rw [qPochhammerInf_eq_one_sub_mul (-1) hq, neg_one_mul, p2]; ring
  have hPi : qPochhammerInf q (q ^ 2) ≠ 0 := fun h ↦ by
    have := qPochhammerInf_neg_mul_odd hq
    rw [h, mul_zero] at this
    exact zero_ne_one this
  -- solve for `𝔰` and `a₋(±i)`
  have hs : n18_frs q = qPochhammerInf q (q ^ 2) / 2 *
      (calAQuot q (-1) Complex.I + calAQuot q (-1) (-Complex.I)) -
        qPochhammerInf (-q) q * appellLerch 1 (q ^ 2) (Complex.I ^ 2) := by
    linear_combination hXA
  rw [n18_X, n18_frM_eq hq0 hq]
  change n18_frs q + qPochhammerInf (-q) q * appellLerch 1 (q ^ 2) q =
    n18_calS q / qPochhammerInf (q ^ 2) (q ^ 2) +
      1 / 2 * qPochhammerInf q (q ^ 2) ^ 2 * appellLerch 1 q (-1) +
        qPochhammerInf q (q ^ 2) ^ 2 / qPochhammerInf q q ^ 3 *
          (weierP (q ^ 2) q - 1 / 2 * weierP q (-1))
  have p3i : (qPochhammerInf (-1) q)⁻¹ = qPochhammerInf q (q ^ 2) / 2 := by
    rw [p3]; field_simp
  rw [hP40, e2, e4, div_eq_mul_inv _ (qPochhammerInf (-1) q), p3i, p1, neg_mul] at hB2
  rw [e1, div_eq_mul_inv _ (qPochhammerInf (-1) q), p3i, p1] at hB1
  rw [hs, e3, p2, p1]
  generalize calAQuot q (-1) Complex.I = a1 at hB1 hB2 ⊢
  generalize calAQuot q (-1) (-Complex.I) = a2 at hB1 hB2 ⊢
  generalize appellLerch (-1) q Complex.I * n18_Lam q = NL at hB1 hB2 ⊢
  generalize appellLerch 1 q (-1) = fm at hB1 hB2 ⊢
  generalize appellLerch 1 (q ^ 2) (Complex.I ^ 2) = M2 at hB1 hB2 ⊢
  generalize weierP q Complex.I = PI at hB1 hB2 ⊢
  generalize weierP q (-1) = Pm at hB1 hB2 ⊢
  generalize weierP (q ^ 2) q = Pq at hB1 hB2 ⊢
  generalize weierP (q ^ 2) (Complex.I ^ 2) = PII at hB1 hB2 ⊢
  generalize n18_calS q = cS at hB1 hB2 ⊢
  generalize qPochhammerInf q (q ^ 2) = Pi at hB1 hB2 hPi ⊢
  generalize qPochhammerInf (q ^ 2) (q ^ 2) = J2 at hB1 hB2 hJ2 ⊢
  have hsum : cS = Pi * J2 * (a1 + a2) / 2 -
      Pi * J2 * (fm + (2 * PII - Pm) / (Pi * J2) ^ 3) * (Pi / 2) := by
    linear_combination hB1 / 2 + hB2 / 2
  rw [hsum]
  field_simp
  ring

/-- `φ_ev(q) = ½[φ(q^{1/2})⁴ + φ(−q^{1/2})⁴]` (v73), with the principal square root. -/
noncomputable def n18_phiEv (q : ℂ) : ℂ :=
  (n14_phi (q ^ (2⁻¹ : ℂ)) ^ 4 + n14_phi (-q ^ (2⁻¹ : ℂ)) ^ 4) / 2

/-- `φ_ev(q)` does not depend on the choice of the square root. -/
theorem n18_phiEv_eq {r : ℂ} (h : r ^ 2 = q) :
    n18_phiEv q = (n14_phi r ^ 4 + n14_phi (-r) ^ 4) / 2 := by
  have h2 : r ^ 2 = (q ^ (2⁻¹ : ℂ)) ^ 2 := by rw [h, Complex.cpow_ofNat_inv_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · rw [n18_phiEv, h3]
  · rw [n18_phiEv, h3, neg_neg, add_comm]

/-- `P(q; q²) − ½P(−1; q) = −⅛φ_ev(q)` at `q = r²` (v73), from `n14_P_neg_one_sub` at `±r` and the
duplication `P(z; q) + P(−z; q) = 4P(z²; q²)`. -/
theorem n18_P_const {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    weierP ((r ^ 2) ^ 2) (r ^ 2) - 1 / 2 * weierP (r ^ 2) (-1) =
      -((n14_phi r ^ 4 + n14_phi (-r) ^ 4) / 2) / 8 := by
  have hq0 := n18_sq_ne_zero hr0
  have hq := n18_norm_sq_lt hr
  have hnr0 : -r ≠ 0 := neg_ne_zero.mpr hr0
  have hnr : ‖-r‖ < 1 := by rwa [norm_neg]
  have hz : ∀ k : ℤ, r ≠ (r ^ 2) ^ k := n18_ne_sq_zpow hr0 hr
  have hnz : ∀ k : ℤ, -r ≠ (r ^ 2) ^ k := fun k ↦ by
    have := n18_ne_sq_zpow hnr0 hnr k
    rwa [neg_sq] at this
  have hm1 : ∀ k : ℤ, (-1 : ℂ) ≠ (r ^ 2) ^ k := neg_one_ne_zpow two_ne_zero hq
  have h1 := n14_P_neg_one_sub hr0 hr
  have h2 := n14_P_neg_one_sub hnr0 hnr
  rw [neg_sq] at h2
  rw [n14_P_eq hq0 hq (by norm_num) hm1, n14_P_eq hq0 hq hr0 hz] at h1
  rw [n14_P_eq hq0 hq (by norm_num) hm1, n14_P_eq hq0 hq hnr0 hnz] at h2
  have h3 := weierP_add_neg hq0 hq hr0 hz hnz
  linear_combination -h1 / 4 - h2 / 4 - h3 / 4

/-- **Theorem 66** (v73): the free component `X = 𝔰 + (−q; q)∞·𝔐` of v72 is
`X = 𝒮/(q²; q²)∞ + ½(q; q²)∞²·[𝔪(q) − φ_ev(q)/(4(q; q)∞³)]`, and also
`X = Σ_{k≥0} (−1)ᵏq^{k²}·m(q^{2k}, q², q)/(q; q)_{2k}`.

Scope: `q ∈ ℂ`, `0 < |q| < 1` (the text's `Q`). `τ_n`, `𝔰`, `𝔐`, `X`, `𝒮` are `n18_tau`,
`n18_frs`, `n18_frM`, `n18_X`, `n18_calS` (the series of v72/v73 as `tsum`s; `θ₄(q) = φ(−q)`; the
term `j = 0` of `𝒮` is `0`), `𝔪(q) = m(1, q, −1)` is `n14_frakm`, and
`φ_ev(q) = ½[φ(q^{1/2})⁴ + φ(−q^{1/2})⁴]` is `n18_phiEv` (principal square root; any square root
gives the same value, `n18_phiEv_eq`). The second formula is a `HasSum`; the series of `𝔰` and
`𝒮` converge (third clause). The constant `P(q; q²) − ½P(−1; q) = −⅛φ_ev` is taken from
`n14_P_neg_one_sub` (v65) at `±q^{1/2}` and the duplication of `P`, not from the Lambert series
of `φ⁴`; Step B is proved with `½ + Λ` as a series (`n18_Lam`), so Lemma P39 is not used.
[formalises: v73 Theorem 66] -/
theorem n18_theorem66 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n18_X q = n18_calS q / qPochhammerInf (q ^ 2) (q ^ 2) +
      1 / 2 * qPochhammerInf q (q ^ 2) ^ 2 *
        (n14_frakm q - n18_phiEv q / (4 * qPochhammerInf q q ^ 3)) ∧
    HasSum (fun k : ℕ ↦ (-1) ^ k * q ^ (k ^ 2) * n14_m ((q ^ 2) ^ k) (q ^ 2) q /
      qPochhammer q q (2 * k)) (n18_X q) ∧
    Summable (fun k : ℕ ↦ (-1) ^ k * (q ^ (k * (k + 1)))⁻¹ * n18_tau q (2 * k)) ∧
    Summable (fun j : ℕ ↦ (-1) ^ j * q ^ (j ^ 2 + j) * n18_bt q j /
      (qPochhammer q q j * (1 + q ^ j))) := by
  have h0 := n18_step0 hq0 hq hq0 (n18_ne_sq_zpow hq0 hq)
  have hI : ∀ k : ℤ, Complex.I ≠ q ^ k :=
    n18_unit_ne_zpow hq Complex.norm_I fun h ↦ by
      have := congrArg Complex.im h
      simp at this
  have hnI : ∀ k : ℤ, -Complex.I ≠ q ^ k :=
    n18_unit_ne_zpow hq (by rw [norm_neg, Complex.norm_I]) fun h ↦ by
      have := congrArg Complex.im h
      simp at this
  refine ⟨?_, ?_, h0.1, (n18_stepB66 hq0 hq Complex.I_ne_zero hI hnI).1⟩
  · set r : ℂ := q ^ (2⁻¹ : ℂ) with hr
    have hrq : r ^ 2 = q := Complex.cpow_ofNat_inv_pow q 2
    have hr0 : r ≠ 0 := fun h ↦ hq0 (by rw [← hrq, h]; norm_num)
    have hr1 : ‖r‖ < 1 := by
      have h1 : ‖r‖ ^ 2 < 1 := by rwa [← norm_pow, hrq]
      exact (sq_lt_one_iff₀ (norm_nonneg r)).mp h1
    have hc := n18_P_const hr0 hr1
    rw [← n18_phiEv_eq hrq, hrq] at hc
    have hJ := qPochhammerInf_self_ne_zero hq
    rw [n18_X_eq hq0 hq]
    have hc2 : weierP (q ^ 2) q = 1 / 2 * weierP q (-1) - n18_phiEv q / 8 := by
      linear_combination hc
    rw [hc2]
    field_simp
    ring
  · have h := h0.2
    rwa [← n18_frM_eq hq0 hq] at h

end MockTheta.N18
