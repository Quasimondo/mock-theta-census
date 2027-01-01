module

public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.QPochhammerLower
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# Watson's relations for the fifth-order `χ₀`, `χ₁`: the master identity

For `‖q‖ < 1` in a complete normed field and every `s ∈ ℕ` (`hasSum_chiMaster`):
`Σ_m (−1)ᵐq^{m²+2sm}(q; q²)_m = 2Σ_n q^{2n²+2sn}/(q; q²)_{n+s}
  − Σ_n qⁿ/((q; q²)_{n+s}(−q; q)_n)`.
At `s = 0` this is `φ₀(−q) = 2F₀(q) − χ₀(q)`, at `s = 1` it is `−φ₁(−q)/q = 2F₁(q) − χ₁(q)`
(Watson 1937; Andrews–Garvan (2.12)_R, (2.17)_R), with `(q^{n+1}; q)_n = (q; q²)_n(−q; q)_n`
and `(q^{n+1}; q)_{n+1} = (q; q²)_{n+1}(−q; q)_n` (`qPochhammer_pow_succ_eq`,
`qPochhammer_pow_succ_succ_eq`).

The proof follows `chi_master_identity` in `LostNotebook/MockTheta/FifthOrder/Slips.lean` of the
Ramanujan Lost Notebook Lean 4 project (github.com/sneed-and-feed/ramanujan-lost-notebook-lean,
Apache License 2.0), there over formal power series; here it is redone analytically:

* `K_r = Σ_n q^{rn}/(−q; q)_n` satisfies `K_1 = 2 − (q; q²)_∞` and `K_{r+1} = 2 − (1 − q^r)K_r`
  (telescoping with `1/(−q; q)_n − 1/(−q; q)_{n+1} = q^{n+1}/(−q; q)_{n+1}`);
* the polynomials `S_m = Σ_{k≤m} (−1)ᵏq^{k²}(q²; q²)_m/(q²; q²)_{m−k}` satisfy
  `S_{m+1} = q^{2m+2} + (1 − q^{2m+1})(1 − q^{2m+2})S_m`, hence
  `2S_m − K_{2m+1} = (q; q)_{2m}(q; q²)_∞` (`two_mul_chiMasterS_sub_chiMasterK`);
* multiplying by `(q; q²)_∞` and expanding `(q^{2n+2s+1}; q²)_∞` by Euler, both sums on the right
  become `Σ_m (−1)ᵐq^{m²+2sm}/(q²; q²)_m · X_m` with `X_m = S_m` (summing along antidiagonals)
  resp. `X_m = K_{2m+1}` (interchanging the order); all double series converge absolutely.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Filter Topology

/-! ### The polynomials `S_m` -/

section ring

variable {R : Type*} [CommRing R]

/-- `c(m, k) = ∏_{i<k}(1 − q^{2(m−i)})`, i.e. `(q²; q²)_m/(q²; q²)_{m−k}` for `k ≤ m`. -/
def chiMasterC (q : R) (m k : ℕ) : R := ∏ i ∈ range k, (1 - q ^ (2 * (m - i)))

/-- The terms `(−1)ᵏq^{k²}c(m, k)` of `S_m`. -/
def chiMasterT (q : R) (m k : ℕ) : R := (-1) ^ k * q ^ (k * k) * chiMasterC q m k

/-- `S_m = Σ_{k≤m} (−1)ᵏq^{k²}(q²; q²)_m/(q²; q²)_{m−k}`. -/
def chiMasterS (q : R) (m : ℕ) : R := ∑ k ∈ range (m + 1), chiMasterT q m k

lemma chiMasterC_succ (q : R) (m k : ℕ) :
    chiMasterC q m (k + 1) = chiMasterC q m k * (1 - q ^ (2 * (m - k))) := by
  rw [chiMasterC, prod_range_succ, chiMasterC]

lemma chiMasterC_succ_succ (q : R) (m k : ℕ) :
    chiMasterC q (m + 1) (k + 1) = (1 - q ^ (2 * m + 2)) * chiMasterC q m k := by
  rw [chiMasterC, prod_range_succ', chiMasterC, mul_comm, Nat.sub_zero,
    show 2 * (m + 1) = 2 * m + 2 by ring]
  congr 1
  exact prod_congr rfl fun i _ ↦ by rw [Nat.add_sub_add_right]

lemma chiMasterC_self_succ (q : R) (m : ℕ) : chiMasterC q m (m + 1) = 0 := by
  rw [chiMasterC_succ, Nat.sub_self, Nat.mul_zero, pow_zero, sub_self, mul_zero]

/-- `(q²; q²)_m = (q²; q²)_{m−k}·c(m, k)` for `k ≤ m`. -/
lemma qPochhammer_sq_eq_mul_chiMasterC (q : R) {m k : ℕ} (hk : k ≤ m) :
    qPochhammer (q ^ 2) (q ^ 2) m = qPochhammer (q ^ 2) (q ^ 2) (m - k) * chiMasterC q m k := by
  induction k with
  | zero => simp [chiMasterC]
  | succ k ih =>
    obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
    rw [ih (by omega), hd, show m - (k + 1) = d by omega, chiMasterC_succ, hd, qPochhammer,
      qPochhammer, prod_range_succ]
    ring

lemma chiMasterT_succ (q : R) (m k : ℕ) :
    chiMasterT q m (k + 1) = -(q ^ (2 * k + 1) * (1 - q ^ (2 * (m - k))) * chiMasterT q m k) := by
  rw [chiMasterT, chiMasterT, chiMasterC_succ, show (k + 1) * (k + 1) = k * k + (2 * k + 1) by ring,
    pow_add, pow_succ]
  ring

/-- `S_{m+1} = q^{2m+2} + (1 − q^{2m+1})(1 − q^{2m+2})S_m`. -/
lemma chiMasterS_succ (q : R) (m : ℕ) :
    chiMasterS q (m + 1) =
      q ^ (2 * m + 2) + (1 - q ^ (2 * m + 1)) * (1 - q ^ (2 * m + 2)) * chiMasterS q m := by
  set U := ∑ k ∈ range (m + 1), (-1) ^ k * q ^ ((k + 1) * (k + 1)) * chiMasterC q m k with hU
  have hT : ∀ k, chiMasterT q (m + 1) (k + 1) =
      -((1 - q ^ (2 * m + 2)) * ((-1) ^ k * q ^ ((k + 1) * (k + 1)) * chiMasterC q m k)) := by
    intro k
    rw [chiMasterT, chiMasterC_succ_succ]
    ring
  have hT0 : chiMasterT q (m + 1) 0 = 1 := by simp [chiMasterT, chiMasterC]
  have h1 : chiMasterS q (m + 1) = 1 - (1 - q ^ (2 * m + 2)) * U := by
    rw [chiMasterS, sum_range_succ']
    simp only [hT, hT0, sum_neg_distrib, ← mul_sum, hU]
    ring
  have h2 : (1 - q ^ (2 * m + 1)) * chiMasterS q m + U = 1 := by
    have hT' : ∀ k ∈ range (m + 1), (1 - q ^ (2 * m + 1)) * chiMasterT q m k +
        (-1) ^ k * q ^ ((k + 1) * (k + 1)) * chiMasterC q m k =
        chiMasterT q m k - chiMasterT q m (k + 1) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have he : q ^ (2 * m + 1) = q ^ (2 * k + 1) * q ^ (2 * (m - k)) := by
        rw [← pow_add]; congr 1; omega
      rw [chiMasterT_succ, he, chiMasterT,
        show (k + 1) * (k + 1) = k * k + (2 * k + 1) by ring, pow_add]
      ring
    rw [chiMasterS, mul_sum, hU, ← sum_add_distrib, sum_congr rfl hT', sum_range_sub',
      chiMasterT, chiMasterT, chiMasterC_self_succ]
    simp [chiMasterC]
  linear_combination h1 - (1 - q ^ (2 * m + 2)) * h2

/-- `(q; q)_{2m} = (q; q²)_m(q²; q²)_m`. -/
lemma qPochhammer_self_two_mul_eq (q : R) (m : ℕ) :
    qPochhammer q q (2 * m) = qPochhammer q (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) m := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [qPochhammer, prod_range_succ] at ih ⊢
    rw [ih]
    ring

/-- `(q; q)_n(−q; q)_n = (q²; q²)_n`. -/
lemma qPochhammer_self_mul_neg (q : R) (n : ℕ) :
    qPochhammer q q n * qPochhammer (-q) q n = qPochhammer (q ^ 2) (q ^ 2) n := by
  simp only [qPochhammer, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

/-- `(q; q)_n(q^{n+1}; q)_k = (q; q)_{n+k}`. -/
lemma qPochhammer_self_mul_pow_succ (q : R) (n k : ℕ) :
    qPochhammer q q n * qPochhammer (q ^ (n + 1)) q k = qPochhammer q q (n + k) := by
  simp only [qPochhammer, prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ ↦ by ring

end ring

/-! ### Analytic part -/

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
lemma qPochhammer_ne_zero_of_norm_lt_one {a : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    qPochhammer a q n ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _ h
  rw [sub_eq_zero] at h
  have h1 : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖ ^ i ≤ ‖a‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq
      _ < 1 := by rw [mul_one]; exact ha
  rw [← h, norm_one] at h1
  exact lt_irrefl _ h1

omit [CompleteSpace 𝕜] in
/-- `‖(−q; q)_n‖ ≥ (‖q‖; ‖q‖)_∞`. -/
lemma qPochhammerInf_norm_le_norm_qPochhammer_neg (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammer (-q) q n‖ :=
  (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n).trans
    (norm_qPochhammer_ge_of_norm_le hq (by rw [norm_neg]) n)

omit [CompleteSpace 𝕜] in
lemma norm_pow_div_qPochhammer_neg_le (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ‖q ^ (r * n) / qPochhammer (-q) q n‖ ≤ ‖q‖ ^ n / qPochhammerInf ‖q‖ ‖q‖ := by
  rw [norm_div, norm_pow]
  have h1 := qPochhammerInf_norm_pos hq
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer_neg hq n
  have h3 : ‖q‖ ^ (r * n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  calc ‖q‖ ^ (r * n) / ‖qPochhammer (-q) q n‖ ≤ ‖q‖ ^ n / ‖qPochhammer (-q) q n‖ := by gcongr
    _ ≤ _ := by gcongr

lemma summable_pow_div_qPochhammer_neg (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) :
    Summable fun n ↦ q ^ (r * n) / qPochhammer (-q) q n :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const _)
    (norm_pow_div_qPochhammer_neg_le hq hr)

/-- `K_r = Σ_n q^{rn}/(−q; q)_n`. -/
noncomputable def chiMasterK (q : 𝕜) (r : ℕ) : 𝕜 := ∑' n, q ^ (r * n) / qPochhammer (-q) q n

omit [CompleteSpace 𝕜] in
lemma qPochhammer_neg_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : qPochhammer (-q) q n ≠ 0 := by
  intro h
  have := qPochhammerInf_norm_le_norm_qPochhammer_neg hq n
  rw [h, norm_zero] at this
  exact (qPochhammerInf_norm_pos hq).not_ge this

omit [CompleteSpace 𝕜] in
/-- `1/(−q; q)_n − 1/(−q; q)_{n+1} = q^{n+1}/(−q; q)_{n+1}`. -/
lemma inv_qPochhammer_neg_sub (hq : ‖q‖ < 1) (n : ℕ) :
    (qPochhammer (-q) q n)⁻¹ - (qPochhammer (-q) q (n + 1))⁻¹ =
      q ^ (n + 1) / qPochhammer (-q) q (n + 1) := by
  have h0 := qPochhammer_neg_ne_zero hq n
  have h1 := qPochhammer_neg_ne_zero hq (n + 1)
  have hs : qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
    rw [qPochhammer, prod_range_succ, ← qPochhammer, pow_succ']
    ring
  rw [hs] at h1 ⊢
  have h2 : 1 + q ^ (n + 1) ≠ 0 := right_ne_zero_of_mul h1
  field_simp
  ring

/-- `K_1 = 2 − (q; q²)_∞`. -/
theorem chiMasterK_one (hq : ‖q‖ < 1) : chiMasterK q 1 = 2 - qPochhammerInf q (q ^ 2) := by
  set g : ℕ → 𝕜 := fun n ↦ (qPochhammer (-q) q n)⁻¹ with hg
  have hsum := summable_pow_div_qPochhammer_neg hq (le_refl 1)
  have hsh : Summable fun n ↦ g n - g (n + 1) := by
    have := (summable_nat_add_iff 1).mpr hsum
    refine this.congr fun n ↦ ?_
    simp only [hg, inv_qPochhammer_neg_sub hq, one_mul]
  have hlim : Tendsto g atTop (𝓝 (qPochhammerInf (-q) q)⁻¹) :=
    (tendsto_qPochhammer_qPochhammerInf (-q) hq).inv₀
      (left_ne_zero_of_mul_eq_one (QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hq))
  have htel : HasSum (fun n ↦ g n - g (n + 1)) (g 0 - (qPochhammerInf (-q) q)⁻¹) := by
    rw [hsh.hasSum_iff_tendsto_nat]
    simp only [sum_range_sub']
    exact tendsto_const_nhds.sub (hlim.comp (tendsto_add_atTop_nat 0))
  have hE : (qPochhammerInf (-q) q)⁻¹ = qPochhammerInf q (q ^ 2) := by
    rw [inv_eq_of_mul_eq_one_right (QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hq)]
  have hg0 : g 0 = 1 := by simp [hg, qPochhammer]
  have h1 : HasSum (fun n ↦ q ^ (1 * (n + 1)) / qPochhammer (-q) q (n + 1))
      (g 0 - (qPochhammerInf (-q) q)⁻¹) :=
    htel.congr_fun fun n ↦ by simp only [hg, inv_qPochhammer_neg_sub hq, one_mul]
  have h2 := (hasSum_nat_add_iff (f := fun n ↦ q ^ (1 * n) / qPochhammer (-q) q n) 1).mp h1
  have h0 : q ^ (1 * 0) / qPochhammer (-q) q 0 = 1 := by simp [qPochhammer]
  rw [chiMasterK, h2.tsum_eq, hg0, hE, sum_range_one, h0]
  ring

/-- `K_{r+1} = 2 − (1 − q^r)K_r` for `r ≥ 1`. -/
theorem chiMasterK_succ (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) :
    chiMasterK q (r + 1) = 2 - (1 - q ^ r) * chiMasterK q r := by
  have h1 : HasSum (fun n ↦ q ^ (r * n) / qPochhammer (-q) q n) (chiMasterK q r) :=
    (summable_pow_div_qPochhammer_neg hq hr).hasSum
  have h0 : ∀ t : ℕ, q ^ (t * 0) / qPochhammer (-q) q 0 = 1 := fun t ↦ by simp [qPochhammer]
  have h1s : HasSum (fun n ↦ q ^ (r * (n + 1)) / qPochhammer (-q) q (n + 1))
      (chiMasterK q r - 1) := by
    have := (hasSum_nat_add_iff' (f := fun n ↦ q ^ (r * n) / qPochhammer (-q) q n) 1).mpr h1
    rwa [sum_range_one, h0] at this
  have h2 := (h1.mul_left (q ^ r)).sub h1s
  have h3 : HasSum (fun n ↦ q ^ ((r + 1) * (n + 1)) / qPochhammer (-q) q (n + 1))
      (q ^ r * chiMasterK q r - (chiMasterK q r - 1)) := by
    refine h2.congr_fun fun n ↦ ?_
    rw [show (r + 1) * (n + 1) = r * (n + 1) + (n + 1) by ring, pow_add, mul_div_assoc,
      ← inv_qPochhammer_neg_sub hq n, show r * (n + 1) = r + r * n by ring, pow_add]
    ring
  have h4 := (hasSum_nat_add_iff (f := fun n ↦ q ^ ((r + 1) * n) / qPochhammer (-q) q n) 1).mp h3
  rw [chiMasterK, h4.tsum_eq, sum_range_one, h0]
  ring

/-- `2S_m − K_{2m+1} = (q; q)_{2m}(q; q²)_∞`. -/
theorem two_mul_chiMasterS_sub_chiMasterK (hq : ‖q‖ < 1) (m : ℕ) :
    2 * chiMasterS q m - chiMasterK q (2 * m + 1) =
      qPochhammer q q (2 * m) * qPochhammerInf q (q ^ 2) := by
  induction m with
  | zero =>
    rw [chiMasterK_one hq]
    simp [chiMasterS, chiMasterT, chiMasterC, qPochhammer]
  | succ m ih =>
    have hK2 := chiMasterK_succ hq (r := 2 * m + 1) (by omega)
    have hK3 := chiMasterK_succ hq (r := 2 * m + 2) (by omega)
    have hp : qPochhammer q q (2 * (m + 1)) =
        (1 - q ^ (2 * m + 1)) * (1 - q ^ (2 * m + 2)) * qPochhammer q q (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      simp only [qPochhammer, prod_range_succ]
      ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, hK3, hK2, chiMasterS_succ, hp]
    linear_combination (1 - q ^ (2 * m + 1)) * (1 - q ^ (2 * m + 2)) * ih

/-! ### The master identity -/

lemma choose_two_mul_two_add (j : ℕ) : j.choose 2 * 2 + j = j * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [choose_two_succ']; nlinarith [ih]

/-- **Master identity** behind Watson's relations for `χ₀`, `χ₁` (`s = 0, 1`): for `‖q‖ < 1`,
`Σ_m (−1)ᵐq^{m²+2sm}(q; q²)_m = 2Σ_n q^{2n²+2sn}/(q; q²)_{n+s}
  − Σ_n qⁿ/((q; q²)_{n+s}(−q; q)_n)`. The proof follows `chi_master_identity` of the Ramanujan
Lost Notebook Lean 4 project (Apache 2.0). -/
theorem hasSum_chiMaster (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum (fun m ↦ (-1) ^ m * q ^ (m * m + 2 * s * m) * qPochhammer q (q ^ 2) m)
      (2 * ∑' n, q ^ (2 * n * n + 2 * s * n) / qPochhammer q (q ^ 2) (n + s) -
        ∑' n, q ^ n / (qPochhammer q (q ^ 2) (n + s) * qPochhammer (-q) q n)) := by
  have hq2 : ‖q ^ 2‖ < 1 := QSeries.AppellLerch.norm_sq_lt_one hq
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  set P := qPochhammerInf q (q ^ 2) with hPdef
  have hP : P ≠ 0 := right_ne_zero_of_mul_eq_one (QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hq)
  set c := qPochhammerInf ‖q‖ ‖q‖ with hc
  have hcpos : 0 < c := qPochhammerInf_norm_pos hq
  set c2 := qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ with hc2
  have hc2pos : 0 < c2 := qPochhammerInf_norm_pos hq2
  set z : ℕ → 𝕜 := fun n ↦ q * (q ^ 2) ^ (n + s) with hz
  have hzle : ∀ n, ‖z n‖ ≤ ‖q‖ := fun n ↦ by
    simp only [hz, norm_mul, norm_pow]
    calc ‖q‖ * (‖q‖ ^ 2) ^ (n + s) ≤ ‖q‖ * 1 := by
          gcongr; exact pow_le_one₀ (by positivity) (by rw [← norm_pow]; exact hq2.le)
      _ = ‖q‖ := mul_one _
  have hPn : ∀ k, P = qPochhammer q (q ^ 2) k * qPochhammerInf (q * (q ^ 2) ^ k) (q ^ 2) :=
    fun k ↦ qPochhammerInf_eq_qPochhammer_mul q hq2 k
  have hpne : ∀ k, qPochhammer q (q ^ 2) k ≠ 0 := fun k ↦
    qPochhammer_ne_zero_of_norm_lt_one hq hq2.le k
  have hp2ne : ∀ k, qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 := fun k ↦ qPochhammer_self_ne_zero hq2 k
  have heul : ∀ n, HasSum (fun j ↦ eulerCoeff (q ^ 2) j * z n ^ j)
      (qPochhammerInf (z n) (q ^ 2)) := fun n ↦ hasSum_qPochhammerInf_euler' hq2 (z n)
  have hEb : ∀ n j, ‖eulerCoeff (q ^ 2) j * z n ^ j‖ ≤ ‖q‖ ^ j / c2 := fun n j ↦ by
    refine (norm_eulerCoeff_mul_le hq2 (hzle n) j).trans ?_
    have : ‖q ^ 2‖ ^ j.choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
    gcongr
    calc ‖q ^ 2‖ ^ j.choose 2 * ‖q‖ ^ j ≤ 1 * ‖q‖ ^ j := by gcongr
      _ = ‖q‖ ^ j := one_mul _
  have hgeo := summable_geometric_of_lt_one hq0 hq
  set a : ℕ → 𝕜 := fun m ↦ (-1) ^ m * q ^ (m * m + 2 * s * m) / qPochhammer (q ^ 2) (q ^ 2) m
    with ha
  -- Part 1: the `F`-sum
  set f : ℕ × ℕ → 𝕜 := fun p ↦
    q ^ (2 * p.1 * p.1 + 2 * s * p.1) * (eulerCoeff (q ^ 2) p.2 * z p.1 ^ p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm_bounded (Summable.mul_of_nonneg hgeo (hgeo.div_const c2)
      (fun n ↦ by positivity) (fun j ↦ by positivity)) fun p ↦ ?_
    simp only [hf, norm_mul, norm_pow]
    have h1 : ‖q‖ ^ (2 * p.1 * p.1 + 2 * s * p.1) ≤ ‖q‖ ^ p.1 :=
      pow_le_pow_of_le_one hq0 hq.le (by nlinarith [Nat.le_mul_self p.1])
    have := hEb p.1 p.2
    rw [norm_mul, norm_pow] at this
    gcongr
  set T1 := ∑' p, f p
  have hrow1 : HasSum (fun n ↦ P * (q ^ (2 * n * n + 2 * s * n) / qPochhammer q (q ^ 2) (n + s)))
      T1 := by
    refine hfs.hasSum.prod_fiberwise fun n ↦ ?_
    convert (heul n).mul_left (q ^ (2 * n * n + 2 * s * n)) using 1
    rw [hPn (n + s)]
    simp only [hz]
    field_simp [hpne (n + s)]
  have hdiag1 : HasSum (fun m ↦ a m * chiMasterS q m) T1 := by
    have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
      hfs.hasSum
    refine h.sigma fun m ↦ ?_
    have hfib : HasSum (fun c : antidiagonal m ↦ f c.1) (a m * chiMasterS q m) := by
      convert hasSum_fintype (fun c : antidiagonal m ↦ f c.1) using 1
      rw [Finset.sum_coe_sort (antidiagonal m) f, chiMasterS, mul_sum,
        ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ a m * chiMasterT q m i) m]
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨k, j⟩ := p
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      subst hp
      have hPm := qPochhammer_sq_eq_mul_chiMasterC q (m := k + j) (k := k) (by omega)
      rw [Nat.add_sub_cancel_left] at hPm
      have hCne : chiMasterC q (k + j) k ≠ 0 := by
        have := hp2ne (k + j); rw [hPm] at this; exact right_ne_zero_of_mul this
      have hsign : ((-1 : 𝕜) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have key : q ^ (2 * k * k + 2 * s * k) * ((q ^ 2) ^ j.choose 2 * z k ^ j) =
          q ^ ((k + j) * (k + j) + 2 * s * (k + j)) * q ^ (k * k) := by
        simp only [hz, mul_pow, ← pow_mul, ← pow_add]
        congr 1
        nlinarith [choose_two_mul_two_add j]
      have hinv : chiMasterC q (k + j) k / qPochhammer (q ^ 2) (q ^ 2) (k + j) =
          (qPochhammer (q ^ 2) (q ^ 2) j)⁻¹ := by
        rw [hPm]; field_simp [hp2ne j, hCne]
      have hs2 : (-1 : 𝕜) ^ (k + j) * (-1) ^ k = (-1) ^ j := by
        rw [pow_add]; linear_combination (-1 : 𝕜) ^ j * hsign
      symm
      calc f (k, j) = (-1) ^ j * (q ^ (2 * k * k + 2 * s * k) * ((q ^ 2) ^ j.choose 2 *
            z k ^ j)) * (qPochhammer (q ^ 2) (q ^ 2) j)⁻¹ := by
            simp only [hf, eulerCoeff]; ring
        _ = ((-1) ^ (k + j) * (-1) ^ k) * (q ^ ((k + j) * (k + j) + 2 * s * (k + j)) *
            q ^ (k * k)) * (chiMasterC q (k + j) k / qPochhammer (q ^ 2) (q ^ 2) (k + j)) := by
            rw [hinv, hs2, key]
        _ = a (k + j) * chiMasterT q (k + j) k := by simp only [ha, chiMasterT]; ring
    exact hfib
  -- Part 2: the `χ`-sum
  set h : ℕ × ℕ → 𝕜 := fun p ↦
    q ^ p.1 / qPochhammer (-q) q p.1 * (eulerCoeff (q ^ 2) p.2 * z p.1 ^ p.2) with hh
  have hhs : Summable h := by
    refine Summable.of_norm_bounded (Summable.mul_of_nonneg (hgeo.div_const c) (hgeo.div_const c2)
      (fun n ↦ by positivity) (fun j ↦ by positivity)) fun p ↦ ?_
    have h1 := norm_pow_div_qPochhammer_neg_le hq (le_refl 1) p.1
    rw [one_mul] at h1
    simp only [hh]
    rw [norm_mul]
    exact mul_le_mul h1 (hEb p.1 p.2) (norm_nonneg _) (by positivity)
  set T2 := ∑' p, h p
  have hrow2 : HasSum (fun n ↦ P * (q ^ n / (qPochhammer q (q ^ 2) (n + s) *
      qPochhammer (-q) q n))) T2 := by
    refine hhs.hasSum.prod_fiberwise fun n ↦ ?_
    convert (heul n).mul_left (q ^ n / qPochhammer (-q) q n) using 1
    rw [hPn (n + s)]
    simp only [hz]
    field_simp [hpne (n + s), qPochhammer_neg_ne_zero hq n]
  have hcol2 : HasSum (fun m ↦ a m * chiMasterK q (2 * m + 1)) T2 := by
    have h' := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hhs.hasSum
    refine h'.prod_fiberwise fun m ↦ ?_
    have hK : HasSum (fun n ↦ a m * (q ^ ((2 * m + 1) * n) / qPochhammer (-q) q n))
        (a m * chiMasterK q (2 * m + 1)) :=
      (summable_pow_div_qPochhammer_neg hq (r := 2 * m + 1) (by omega)).hasSum.mul_left (a m)
    convert hK using 1
    funext n
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, hh, ha, eulerCoeff, hz]
    have key : q ^ n * ((q ^ 2) ^ m.choose 2 * (q * (q ^ 2) ^ (n + s)) ^ m) =
        q ^ (m * m + 2 * s * m) * q ^ ((2 * m + 1) * n) := by
      simp only [mul_pow, ← pow_mul, ← pow_add]
      congr 1
      nlinarith [choose_two_mul_two_add m]
    field_simp [hp2ne m, qPochhammer_neg_ne_zero hq n]
    linear_combination key
  -- Assembly
  have hC : HasSum (fun m ↦ P * ((-1) ^ m * q ^ (m * m + 2 * s * m) * qPochhammer q (q ^ 2) m))
      (2 * T1 - T2) := by
    convert (hdiag1.mul_left 2).sub hcol2 using 1
    funext m
    have h2 := two_mul_chiMasterS_sub_chiMasterK hq m
    rw [qPochhammer_self_two_mul_eq] at h2
    have : 2 * (a m * chiMasterS q m) - a m * chiMasterK q (2 * m + 1) =
        a m * (2 * chiMasterS q m - chiMasterK q (2 * m + 1)) := by ring
    rw [this, h2, ha]
    field_simp [hp2ne m]
    ring
  have hA : ∑' n, q ^ (2 * n * n + 2 * s * n) / qPochhammer q (q ^ 2) (n + s) = P⁻¹ * T1 := by
    refine HasSum.tsum_eq ?_
    convert hrow1.mul_left P⁻¹ using 1
    funext n; field_simp
  have hB : ∑' n, q ^ n / (qPochhammer q (q ^ 2) (n + s) * qPochhammer (-q) q n) =
      P⁻¹ * T2 := by
    refine HasSum.tsum_eq ?_
    convert hrow2.mul_left P⁻¹ using 1
    funext n; field_simp
  rw [hA, hB]
  convert hC.mul_left P⁻¹ using 1
  · funext m; field_simp
  · ring

omit [CompleteSpace 𝕜] in
/-- `(q^{n+1}; q)_n = (q; q²)_n(−q; q)_n` for `‖q‖ < 1`. -/
theorem qPochhammer_pow_succ_eq (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer (q ^ (n + 1)) q n = qPochhammer q (q ^ 2) n * qPochhammer (-q) q n := by
  have h1 := qPochhammer_self_mul_pow_succ q n n
  rw [← two_mul, qPochhammer_self_two_mul_eq, ← qPochhammer_self_mul_neg] at h1
  have h0 := qPochhammer_self_ne_zero hq n
  apply mul_left_cancel₀ h0
  linear_combination h1

omit [CompleteSpace 𝕜] in
/-- `(q^{n+1}; q)_{n+1} = (q; q²)_{n+1}(−q; q)_n` for `‖q‖ < 1`. -/
theorem qPochhammer_pow_succ_succ_eq (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer (q ^ (n + 1)) q (n + 1) =
      qPochhammer q (q ^ 2) (n + 1) * qPochhammer (-q) q n := by
  have h1 := qPochhammer_self_mul_pow_succ q n (n + 1)
  rw [show n + (n + 1) = 2 * n + 1 by ring] at h1
  have h2 : qPochhammer q q (2 * n + 1) = qPochhammer q q (2 * n) * (1 - q * q ^ (2 * n)) := by
    rw [qPochhammer, prod_range_succ, ← qPochhammer]
  rw [h2, qPochhammer_self_two_mul_eq, ← qPochhammer_self_mul_neg] at h1
  have h3 : qPochhammer q (q ^ 2) (n + 1) = qPochhammer q (q ^ 2) n * (1 - q * q ^ (2 * n)) := by
    rw [qPochhammer, prod_range_succ, ← qPochhammer, pow_mul]
  have h0 := qPochhammer_self_ne_zero hq n
  apply mul_left_cancel₀ h0
  rw [h3]
  linear_combination h1

end QSeries.Analytic
