module

public import MockTheta.LemmaP38
import Mathlib.Tactic

/-!
# Lemma P39 (v73): `𝔨 = −(−Q;Q)∞·Λ`

`𝔨 = Σ_k (−1)ᵏQ^{−(k+1)²}τ_{2k+1}` of v72 (`MockTheta.V72.kk`, in the variable `pp = Q^{1/4}`)
and `Λ = Σ_{j≥1} (−1)ʲQ^{j²+j}/((Q;Q)_j(1 + Qʲ))` of v73 (`Lam`). The proof is v73's:
summation by parts with `τ_{2l−1} − τ_{2l+1} = Q^{l(2l+1)}/(Q;Q)_{2l+1}` gives
`𝔨 = −Σ_l (−1)ˡQ^{l²+l}ω_l/(Q;Q)_{2l+1}` with `ω_l = Σ_{j<l} (−1)ʲQ^{j(2l−j)}`; then the double
sum of Lemma P37 with the weights `ω`, the finite identity `G_{n+1} = (−Q;Q)_n`, and Euler's
`(−Q;Q)∞(Q;Q²)∞ = 1`. The analytic statement for complex `|Q| < 1` is not formalised.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V73

open Theorem31 PropN V72

/-! ## Finite parts -/

section Finite

variable {R : Type*} [CommRing R] (q : R)

/-- `ω_k = Σ_{l<k} (−1)ˡq^{l(2k−l)}`. -/
def omg (k : ℕ) : R := ∑ l ∈ range k, (-1) ^ l * q ^ (l * (2 * k - l))

lemma omg_zero : omg q 0 = 0 := by simp [omg]

lemma omg_succ (k : ℕ) : omg q (k + 1) = 1 - q ^ (2 * k + 1) * omg q k := by
  have key : ∀ l ∈ range k, (-1 : R) ^ (l + 1) * q ^ ((l + 1) * (2 * (k + 1) - (l + 1))) =
      -(q ^ (2 * k + 1) * ((-1) ^ l * q ^ (l * (2 * k - l)))) := by
    intro l hl
    have hl := mem_range.mp hl
    obtain ⟨t, rfl⟩ : ∃ t, k = l + 1 + t := ⟨k - l - 1, by omega⟩
    rw [show (l + 1) * (2 * (l + 1 + t + 1) - (l + 1)) =
        (2 * (l + 1 + t) + 1) + l * (2 * (l + 1 + t) - l) by
      rw [show 2 * (l + 1 + t + 1) - (l + 1) = l + 2 * t + 3 by omega,
        show 2 * (l + 1 + t) - l = l + 2 * t + 2 by omega]
      ring, pow_add, pow_succ]
    ring
  rw [omg, sum_range_succ', sum_congr rfl key, sum_neg_distrib, omg, mul_sum]
  simp only [pow_zero, zero_mul, one_mul]
  ring

/-- `G_{n+1} = Σ_k [n+1; k]_{q²}q^{n+1−k}ω_k = (−q;q)_n`. -/
lemma G_succ (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), qChoose (q ^ 2) (n + 1) k * (q ^ (n + 1 - k) * omg q k) =
      (-q; q)_n := by
  rw [sum_qChoose_succ_mul, ← (sum_qChoose_sq_pow q n).2]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk := mem_range.mp hk
  rw [show n + 1 - (k + 1) = n - k by omega, show n + 1 - k = n - k + 1 by omega, omg_succ]
  ring

end Finite

/-! ## Euler's `(−Q;Q)∞(Q;Q²)∞ = 1` -/

variable {K : Type*} [Field K] {Q : K⸨X⸩} {d : ℤ}

lemma IsBase.isTopNil_sq (hB : IsBase Q d) : IsTopologicallyNilpotent (Q ^ 2) :=
  isTopNil_of_v ((v_pow_le hB.v_le 2).trans (exp_le_exp.mpr (by norm_num)))

lemma euler_odd_gen (hB : IsBase Q d) : (-Q; Q)_∞ * (Q; Q ^ 2)_∞ = 1 := by
  have hq := hB.isTopNil
  have hq2 := hB.isTopNil_sq
  have e1 : (-Q; Q)_∞ * (Q; Q)_∞ = (Q ^ 2; Q ^ 2)_∞ := by
    rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2,
      ← (multipliable_one_sub_mul_pow hq).tprod_mul (multipliable_one_sub_mul_pow hq)]
    exact tprod_congr fun i ↦ by ring
  have e2 : (Q; Q)_∞ = (Q; Q ^ 2)_∞ * (Q ^ 2; Q ^ 2)_∞ := by
    have he : Multipliable fun k : ℕ ↦ 1 - Q * Q ^ (2 * k) :=
      (multipliable_one_sub_mul_pow hq2 (a := Q)).congr fun k ↦ by rw [pow_mul]
    have ho : Multipliable fun k : ℕ ↦ 1 - Q * Q ^ (2 * k + 1) :=
      (multipliable_one_sub_mul_pow hq2 (a := Q ^ 2)).congr fun k ↦ by ring
    rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2, qPochhammerInf_eq_tprod hq2,
      ← tprod_even_mul_odd (f := fun i ↦ 1 - Q * Q ^ i) he ho]
    congr 1 <;> exact tprod_congr fun i ↦ by ring
  have hne : (Q ^ 2; Q ^ 2)_∞ ≠ 0 := (isUnit_qPochhammerInf hq2 hq2).ne_zero
  refine mul_right_cancel₀ hne ?_
  rw [one_mul, mul_assoc, ← e2, e1]

/-! ## The weighted double sum -/

/-- `(Q;Q²)∞·Σ_k (−1)ᵏQ^{k²+k}c_k/(Q;Q)_{2k+1}`
`= Σ_n (−1)ⁿQ^{n²+n}/(Q²;Q²)_n·Σ_k [n;k]_{Q²}Q^{n−k}c_k`
for bounded weights `c`. -/
theorem hasSum_weighted (hB : IsBase Q d) (c : ℕ → K⸨X⸩) (hc : ∀ k, Valued.v (c k) ≤ 1) :
    HasSum (fun n ↦ (-1) ^ n * Q ^ (n ^ 2 + n) / (Q ^ 2; Q ^ 2)_n *
        ∑ k ∈ range (n + 1), qChoose (Q ^ 2) n k * (Q ^ (n - k) * c k))
      ((Q; Q ^ 2)_∞ * ∑' k : ℕ, (-1) ^ k * Q ^ (k ^ 2 + k) * c k / (Q; Q)_(2 * k + 1)) := by
  have hq1 := hB.v_lt_one
  have hq2 := v_sq_lt_one hB.v_le
  have hn2 := hB.isTopNil_sq
  have hP : ∀ m, (Q ^ 2; Q ^ 2)_m ≠ 0 := qPoch_ne_zero' hq2 hq2.le
  have hO : ∀ m, (Q; Q ^ 2)_m ≠ 0 := qPoch_ne_zero' hq1 hq2.le
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-1) ^ (x.1 + x.2) *
      Q ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * x.2) * c x.1 /
        ((Q ^ 2; Q ^ 2)_x.1 * (Q ^ 2; Q ^ 2)_x.2) with hF
  have hrow : ∀ k : ℕ, HasSum (fun m ↦ F (k, m))
      ((Q; Q ^ 2)_∞ * ((-1) ^ k * Q ^ (k ^ 2 + k) * c k / (Q; Q)_(2 * k + 1))) := by
    intro k
    have hE := (hasSum_qPochhammerInf_neg (-(Q * (Q ^ 2) ^ (k + 1))) hn2).mul_left
      ((-1) ^ k * Q ^ (k ^ 2 + k) * c k / (Q ^ 2; Q ^ 2)_k)
    rw [neg_neg] at hE
    have hA : (Q; Q ^ 2)_∞ * ((-1) ^ k * Q ^ (k ^ 2 + k) * c k / (Q; Q)_(2 * k + 1)) =
        (-1) ^ k * Q ^ (k ^ 2 + k) * c k / (Q ^ 2; Q ^ 2)_k *
          (Q * (Q ^ 2) ^ (k + 1); Q ^ 2)_∞ := by
      rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (k + 1) hn2, qPoch_split Q 1 k le_rfl]
      have := hO (k + 1)
      have := hP k
      field_simp
    rw [hA]
    convert hE using 2 with m
    rw [qPochhammerInfInner, bInv_eq_inv (hP m), hF]
    dsimp only
    have hc2 := V61.two_mul_choose_two m
    have e1 : (-(Q * (Q ^ 2) ^ (k + 1))) ^ m * (Q ^ 2) ^ m.choose 2 =
        (-1) ^ m * Q ^ (m ^ 2 + 2 * k * m + 2 * m) := by
      rw [neg_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
      congr 2
      rw [← hc2]; ring
    rw [e1, pow_add (-1 : K⸨X⸩)]
    have := hP k
    have := hP m
    field_simp
    ring_nf
  have hD : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    rw [hF]
    dsimp only
    simp only [map_div₀, map_mul, v_qPoch hq2 hq2.le, V61.v_sign_pow, one_mul, mul_one, div_one]
    refine (mul_le_of_le_one_right' (hc _)).trans ((v_pow_le hB.v_le _).trans
      (exp_le_exp.mpr ?_))
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    push_cast
    nlinarith
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ F x
  have hanti : ∀ n : ℕ, ∑ x ∈ antidiagonal n, F x = (-1) ^ n * Q ^ (n ^ 2 + n) / (Q ^ 2; Q ^ 2)_n *
      ∑ k ∈ range (n + 1), qChoose (Q ^ 2) n k * (Q ^ (n - k) * c k) := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk := mem_range.mp hk
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [show k + m - k = m by omega, hF]
    dsimp only
    rw [qChoose_eq_div (fun j ↦ hP j) (by omega : k ≤ k + m), show k + m - k = m by omega]
    have := hP k
    have := hP m
    have := hP (k + m)
    have e : Q ^ (k ^ 2 + k + m ^ 2 + 2 * k * m + 2 * m) = Q ^ ((k + m) ^ 2 + (k + m)) * Q ^ m := by
      rw [← pow_add]; congr 1; ring
    rw [e]
    field_simp
  simp only [hanti] at h2
  rw [← h1.tsum_eq, tsum_mul_left] at h2
  · exact h2

/-- `(Q;Q²)∞·Σ_k (−1)ᵏQ^{k²+k}ω_k/(Q;Q)_{2k+1} = Λ`. -/
theorem weighted_omg (hB : IsBase Q d) :
    (Q; Q ^ 2)_∞ * ∑' k : ℕ, (-1) ^ k * Q ^ (k ^ 2 + k) * omg Q k / (Q; Q)_(2 * k + 1) = Lam Q := by
  have hc : ∀ k, Valued.v (omg Q k) ≤ 1 := fun k ↦ Valuation.map_sum_le _ fun l _ ↦ by
    rw [map_mul, V61.v_sign_pow, one_mul]; exact hB.v_pow_le_one _
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_weighted hB (omg Q) hc)
  simp only [range_one, sum_singleton, zero_add, omg_zero, mul_zero,
    sub_zero] at h
  simp only [G_succ] at h
  rw [← h.tsum_eq, Lam]
  refine tsum_congr fun m ↦ ?_
  have hne : (-Q; Q)_m ≠ 0 := by
    intro h0
    apply qPoch_ne_zero' (v_sq_lt_one hB.v_le) (v_sq_lt_one hB.v_le).le m
    rw [qPoch_sq_split, h0, mul_zero]
  have h1 := hB.poch_ne_zero (m + 1)
  have h2 := one_add_pow_ne_zero hB m
  rw [qPoch_sq_split, show (-Q; Q)_(m + 1) = (-Q; Q)_m * (1 + Q ^ (m + 1)) by
    rw [qPochhammer_succ']; ring]
  field_simp

/-! ## Summation by parts in `𝔨` (v72's variable `pp`, `Q = pp⁴`) -/

lemma isBase_pp4 : IsBase ((pp : K⸨X⸩) ^ 4) 4 := ⟨by norm_num, by rw [v_pp_pow]; norm_num⟩

/-- `D_l = τ_{2l−1} − τ_{2l+1} = tT(2l) + tT(2l+1)`. -/
noncomputable def DD (l : ℕ) : K⸨X⸩ := tT (2 * l) + tT (2 * l + 1)

lemma choose_odd' (l : ℕ) : (2 * l + 1).choose 2 = l * (2 * l + 1) := by
  have h := V61.two_mul_choose_two (2 * l + 1)
  have : 2 * ((2 * l + 1).choose 2) = 2 * (l * (2 * l + 1)) := by nlinarith
  omega

lemma DD_eq (l : ℕ) :
    DD (K := K) l = pp ^ (4 * (l * (2 * l + 1))) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * l + 1) := by
  have h0 := isBase_pp4 (K := K)
  rw [DD, tT, tT, show 2 * l + 1 + 1 = 2 * l + 2 by ring, choose_even, choose_odd',
    qPochhammer_succ']
  have := h0.poch_ne_zero (2 * l)
  have h1 : (1 : K⸨X⸩) - pp ^ 4 * (pp ^ 4) ^ (2 * l) ≠ 0 := by
    intro h
    have := v_one_sub_lt (y := (pp : K⸨X⸩) ^ 4 * (pp ^ 4) ^ (2 * l)) (by
      rw [← pow_succ', h0.v_pow, ← exp_zero, exp_lt_exp]; push_cast; nlinarith)
    rw [h, map_zero] at this
    exact zero_ne_one this
  field_simp
  ring

lemma tau_DD (l : ℕ) : tau (K := K) (2 * (l + 1) + 1) = tau (2 * l + 1) - DD (l + 1) := by
  rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, tau_succ, tau_succ, DD]
  rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring]
  ring

lemma v_DD (l : ℕ) : Valued.v (DD (K := K) l) ≤ exp (-((4 * (l * (2 * l + 1)) : ℕ) : ℤ)) := by
  rw [DD_eq, map_div₀, (isBase_pp4 (K := K)).v_poch, div_one, v_pp_pow]

/-- `τ_{2k+1} = Σ_{l>k} D_l`. -/
lemma hasSum_DD (k : ℕ) : HasSum (fun l ↦ DD (K := K) (l + k + 1)) (tau (2 * k + 1)) := by
  have hs : Summable fun l ↦ DD (K := K) (l + k + 1) :=
    LaurentSeries.summable_of_valuation_le 0 fun l ↦ (v_DD _).trans (exp_le_exp.mpr (by
      push_cast; nlinarith))
  have hpart : ∀ L, ∑ l ∈ range L, DD (K := K) (l + k + 1) =
      tau (2 * k + 1) - tau (2 * (k + L) + 1) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, ih, show k + (L + 1) = k + L + 1 by ring, tau_DD,
        show L + k + 1 = k + L + 1 by ring]
      ring
  have ht : Tendsto (fun L ↦ tau (K := K) (2 * (k + L) + 1)) atTop (nhds 0) := by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop D.toNat] with L hL
    refine (v_tau _).trans (exp_le_exp.mpr ?_)
    have h1 := Int.self_le_toNat D
    have h2 : ((D.toNat : ℕ) : ℤ) ≤ L := by exact_mod_cast hL
    have h3 := choose_le (2 * (k + L) + 1 + 1)
    push_cast at h3 ⊢
    have : (((2 * (k + L) + 1 + 1 + 1).choose 2 : ℕ) : ℤ) ≥ 0 := by positivity
    nlinarith
  have hl := (tendsto_const_nhds (x := tau (K := K) (2 * k + 1))).sub ht
  rw [sub_zero] at hl
  have := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (hl.congr fun L ↦ (hpart L).symm)
  rw [← this]
  exact hs.hasSum

/-- `Σ_{k<l} (−1)ᵏQ^{−(k+1)²} = −(−1)ˡQ^{−l²}ω_l`. -/
lemma sum_A (l : ℕ) :
    ∑ k ∈ range l, (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) =
      -(-1) ^ l * pp ^ (-((4 * l ^ 2 : ℕ) : ℤ)) * omg ((pp : K⸨X⸩) ^ 4) l := by
  induction l with
  | zero => simp [omg_zero]
  | succ l ih =>
    rw [sum_range_succ, ih, omg_succ]
    have ez : (pp : K⸨X⸩) ^ (-((4 * (l + 1) ^ 2 : ℕ) : ℤ)) * (pp ^ 4) ^ (2 * l + 1) =
        pp ^ (-((4 * l ^ 2 : ℕ) : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
      congr 1; push_cast; ring
    rw [pow_succ (-1 : K⸨X⸩) l]
    linear_combination ((-1) ^ l * omg ((pp : K⸨X⸩) ^ 4) l) * ez

/-- `𝔨 = −Σ_l (−1)ˡQ^{l²+l}ω_l/(Q;Q)_{2l+1}`. -/
theorem kk_eq_sum : kk (K := K) = -∑' l : ℕ, (-1) ^ l * ((pp : K⸨X⸩) ^ 4) ^ (l ^ 2 + l) *
    omg ((pp : K⸨X⸩) ^ 4) l / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * l + 1) := by
  have h0 := isBase_pp4 (K := K)
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-1) ^ x.1 * (pp : K⸨X⸩) ^ (-((4 * (x.1 + 1) ^ 2 : ℕ) : ℤ)) *
    DD (x.2 + x.1 + 1) with hF
  have hvF : ∀ x : ℕ × ℕ, Valued.v (F x) ≤ exp (-((x.1 : ℤ) + x.2)) := fun x ↦ by
    rw [hF]
    dsimp only
    rw [map_mul, map_mul, V61.v_sign_pow, one_mul, V61.v_pp_zpow, neg_neg]
    calc exp (((4 * (x.1 + 1) ^ 2 : ℕ) : ℤ)) * Valued.v (DD (K := K) (x.2 + x.1 + 1))
        ≤ exp (((4 * (x.1 + 1) ^ 2 : ℕ) : ℤ)) *
          exp (-((4 * ((x.2 + x.1 + 1) * (2 * (x.2 + x.1 + 1) + 1)) : ℕ) : ℤ)) :=
          mul_le_mul_right (v_DD _) _
      _ ≤ _ := by
          rw [← exp_add, exp_le_exp]; push_cast; nlinarith
  have hD : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    refine (hvF x).trans (exp_le_exp.mpr ?_)
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    linarith
  have hrow : ∀ k : ℕ, HasSum (fun l ↦ F (k, l))
      ((-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) * tau (2 * k + 1)) := fun k ↦ by
    exact ((hasSum_DD k).mul_left ((-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) :
      K⸨X⸩) :)
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ F x
  set g : ℕ → K⸨X⸩ := fun l ↦ (-1) ^ l * ((pp : K⸨X⸩) ^ 4) ^ (l ^ 2 + l) *
    omg ((pp : K⸨X⸩) ^ 4) l / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * l + 1) with hg
  have hanti : ∀ N : ℕ, ∑ x ∈ antidiagonal N, F x = -g (N + 1) := by
    intro N
    have e : ∀ x ∈ antidiagonal N, F x = (-1) ^ x.1 *
        (pp : K⸨X⸩) ^ (-((4 * (x.1 + 1) ^ 2 : ℕ) : ℤ)) * DD (N + 1) := by
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [hF]; dsimp only; rw [show x.2 + x.1 = N by omega]
    rw [sum_congr rfl e, ← sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only
    rw [sum_A, DD_eq, hg]
    dsimp only
    have := h0.poch_ne_zero (2 * (N + 1) + 1)
    have ez : (pp : K⸨X⸩) ^ (-((4 * (N + 1) ^ 2 : ℕ) : ℤ)) *
        pp ^ (4 * ((N + 1) * (2 * (N + 1) + 1))) = (pp ^ 4) ^ ((N + 1) ^ 2 + (N + 1)) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
      congr 1; push_cast; ring
    rw [← ez]
    field_simp
  simp only [hanti] at h2
  have hsg : Summable g := LaurentSeries.summable_of_valuation_le 0 fun l ↦ by
    rw [hg]
    dsimp only
    rw [map_div₀, map_mul, map_mul, V61.v_sign_pow, one_mul, h0.v_poch, div_one, h0.v_pow]
    have hw : Valued.v (omg ((pp : K⸨X⸩) ^ 4) l) ≤ 1 := Valuation.map_sum_le _ fun j _ ↦ by
      rw [map_mul, V61.v_sign_pow, one_mul]; exact h0.v_pow_le_one _
    refine (mul_le_of_le_one_right' hw).trans (exp_le_exp.mpr ?_)
    push_cast; nlinarith
  have hg1 := (hasSum_nat_add_iff' 1).mpr hsg.hasSum
  simp only [range_one, sum_singleton, hg, omg_zero, mul_zero, zero_div, sub_zero] at hg1
  rw [kk, h1.tsum_eq, ← h2.tsum_eq, tsum_neg, ← hg1.tsum_eq]

/-- **Lemma P39** (v73): `𝔨 = −(−Q;Q)∞·Λ`; hence `ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞ − 2𝔨`, and
`= 2Y` with `Y = −𝔨 + ½(−Q;Q)∞` (v72) when `2 ≠ 0`.

Scope: Laurent series in `Q^{1/4}` (`pp`, `Q = pp⁴`) over a field `K` (`X`-adic topology);
`𝔨`, `(−Q;Q)∞` of v72 (`kk`, `MQ`), `Λ`, `ν_i`, `Ψ_i` of v73 (`Lam`, `NN`, `PsiV`) at
`Q = pp⁴`; the last clause assumes `2 ≠ 0` in `K` (to write `½`); the analytic statement for
complex `|Q| < 1` follows by absolute convergence; not formalised.

[formalises: v73 Lemma P39] -/
theorem lemmaP39 :
    kk (K := K) = -MQ * Lam ((pp : K⸨X⸩) ^ 4) ∧
    NN ((pp : K⸨X⸩) ^ 4) 0 (fun _ ↦ 1) * PsiV ((pp : K⸨X⸩) ^ 4) 1 -
        NN ((pp : K⸨X⸩) ^ 4) 1 (fun _ ↦ 1) * PsiV ((pp : K⸨X⸩) ^ 4) 0 = MQ - 2 * kk ∧
    ((2 : K) ≠ 0 →
      NN ((pp : K⸨X⸩) ^ 4) 0 (fun _ ↦ 1) * PsiV ((pp : K⸨X⸩) ^ 4) 1 -
        NN ((pp : K⸨X⸩) ^ 4) 1 (fun _ ↦ 1) * PsiV ((pp : K⸨X⸩) ^ 4) 0 =
          2 * (-kk + (2 : K⸨X⸩)⁻¹ * MQ)) := by
  have h0 := isBase_pp4 (K := K)
  have w := weighted_omg h0
  have e := euler_odd_gen h0
  have hk := kk_eq_sum (K := K)
  have hkk : kk (K := K) = -MQ * Lam ((pp : K⸨X⸩) ^ 4) := by
    rw [hk, ← w, MQ]
    linear_combination (∑' l : ℕ, (-1) ^ l * ((pp : K⸨X⸩) ^ 4) ^ (l ^ 2 + l) *
      omg ((pp : K⸨X⸩) ^ 4) l / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * l + 1)) * e
  have hc := casoratian_nu_Psi h0
  have h2 : NN ((pp : K⸨X⸩) ^ 4) 0 (fun _ ↦ 1) * PsiV ((pp : K⸨X⸩) ^ 4) 1 -
      NN ((pp : K⸨X⸩) ^ 4) 1 (fun _ ↦ 1) * PsiV ((pp : K⸨X⸩) ^ 4) 0 = MQ - 2 * kk := by
    rw [hc, hkk, MQ]; ring
  refine ⟨hkk, h2, fun h2K ↦ ?_⟩
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (R := K) (Γ := ℤ)) 2]
    exact HahnSeries.C_ne_zero h2K
  rw [h2, mul_add, ← mul_assoc, mul_inv_cancel₀ h2', one_mul]
  ring

end MockTheta.V73
