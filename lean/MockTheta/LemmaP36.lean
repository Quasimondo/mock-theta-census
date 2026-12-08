module

public import MockTheta.Theorem44
import Mathlib.Tactic

/-!
# Lemma P36 (v72): the frame at `Q`

Notation of v72 §2, with `P = Q^{1/4}` the variable of the Laurent series (`pp`, so `Q = pp⁴`):

* `H_Q(ζ) = Σ_m ζ^m Q^{m²/4}/(Q;Q)_m` (`HQ`),
* `h′_e = Σ_k (−1)^k Q^{k²}/(Q;Q)_{2k}`, `h′_o = Σ_k (−1)^k Q^{(2k+1)²/4}/(Q;Q)_{2k+1}`,
  `h_e = Σ_k (−1)^k Q^{k²+k}/(Q;Q)_{2k}`, `h_o = Σ_k (−1)^k Q^{((2k+1)²+2(2k+1))/4}/(Q;Q)_{2k+1}`,
  the even and odd parts of `H_Q(i)` and `H_Q(iQ^{1/2})` (`HQ_split`),
* `τ_n = Σ_{m>n} Q^{m(m+1)/2}/(Q;Q)_m`, `𝔰 = −Σ_k (−1)^k Q^{−k(k+1)} τ_{2k}`,
  `𝔨 = Σ_k (−1)^k Q^{−(k+1)²} τ_{2k+1}`, `𝔰′ = Σ_k (−1)^k Q^{−(k+1)(k+2)} τ_{2k+1}`,
  `𝔨′ = −Σ_k (−1)^k Q^{−(k+1)²} τ_{2k}`.

Everything is in the field of Laurent series in `Q^{1/4}` over a field `K`; (i) uses an element
`I ∈ K` with `I² = −1` and `2 ≠ 0` (the identity itself has integer coefficients). The analytic
statement for complex `|Q| < 1` is not formalised.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V72

open Theorem31 PropN V61
open PowerSeries (hasSum_coeff_rescale_mul_pow_iff hasSum_coeff_mul_pow_add
  hasSum_coeff_mul_pow_mul hasSum_coeff_mul_pow_C)

variable {K : Type*} [Field K]

/-! ## Definitions -/

/-- `H_Q(w) = Σ_m w^m Q^{m²/4}/(Q;Q)_m`. -/
noncomputable def HQ (w : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℕ, w ^ m * pp ^ (m ^ 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_m

/-- `h′_e = Σ_k (−1)^k Q^{k²}/(Q;Q)_{2k}`. -/
noncomputable def hpe : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * pp ^ (4 * k ^ 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k)

/-- `h′_o = Σ_k (−1)^k Q^{(2k+1)²/4}/(Q;Q)_{2k+1}`. -/
noncomputable def hpo : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * pp ^ ((2 * k + 1) ^ 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1)

/-- `h_e = Σ_k (−1)^k Q^{k²+k}/(Q;Q)_{2k}`. -/
noncomputable def he : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * pp ^ (4 * k ^ 2 + 4 * k) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k)

/-- `h_o = Σ_k (−1)^k Q^{((2k+1)² + 2(2k+1))/4}/(Q;Q)_{2k+1}`. -/
noncomputable def ho : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * pp ^ ((2 * k + 1) ^ 2 + 2 * (2 * k + 1)) /
    ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1)

/-- The terms `Q^{m(m+1)/2}/(Q;Q)_m` of `(−Q;Q)∞`. -/
noncomputable def tT (m : ℕ) : K⸨X⸩ := pp ^ (4 * (m + 1).choose 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_m

/-- `τ_n = Σ_{m>n} Q^{m(m+1)/2}/(Q;Q)_m`. -/
noncomputable def tau (n : ℕ) : K⸨X⸩ := ∑' j : ℕ, tT (j + n + 1)

/-- `(−Q;Q)∞`. -/
noncomputable def MQ : K⸨X⸩ := ((-(pp : K⸨X⸩) ^ 4); pp ^ 4)_∞

/-- `𝔰 = −Σ_k (−1)^k Q^{−k(k+1)} τ_{2k}`. -/
noncomputable def ss : K⸨X⸩ :=
  -∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * k * (k + 1) : ℕ) : ℤ)) * tau (2 * k)

/-- `𝔰′ = Σ_k (−1)^k Q^{−(k+1)(k+2)} τ_{2k+1}`. -/
noncomputable def ss' : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) * (k + 2) : ℕ) : ℤ)) * tau (2 * k + 1)

/-- `𝔨 = Σ_k (−1)^k Q^{−(k+1)²} τ_{2k+1}`. -/
noncomputable def kk : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) * tau (2 * k + 1)

/-- `𝔨′ = −Σ_k (−1)^k Q^{−(k+1)²} τ_{2k}`. -/
noncomputable def kk' : K⸨X⸩ :=
  -∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) * tau (2 * k)

/-! ## Summability -/

lemma summable_of_eq {f : ℕ → K⸨X⸩} (e : ℕ → ℕ) (c : ℕ → K⸨X⸩) (hc : ∀ k, c k ∈ intLS K)
    (he : ∀ k, k ≤ e k) (hf : ∀ k, f k = (pp : K⸨X⸩) ^ e k * c k) : Summable f :=
  LaurentSeries.summable_of_valuation_le 0 fun k ↦
    (v_le_of_eq (e k) (hc k) (hf k)).trans (exp_le_exp.mpr (by have := he k; omega))

lemma sign_mem (k : ℕ) : ((-1 : K⸨X⸩) ^ k) ∈ intLS K := pow_mem (neg_mem (one_mem _)) k

/-! ## (i) -/

lemma hasSum_HQ {w : K⸨X⸩} (hw : w ∈ intLS K) :
    HasSum (fun m ↦ PowerSeries.coeff m (nahmH (pp : K⸨X⸩)) * w ^ m) (HQ w) := by
  have e : (fun m ↦ PowerSeries.coeff m (nahmH (pp : K⸨X⸩)) * w ^ m) =
      fun m ↦ w ^ m * pp ^ (m ^ 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_m := by
    funext m; simp only [nahmH, PowerSeries.coeff_mk]; ring
  rw [e]
  exact (summable_of_eq (fun m ↦ m ^ 2) (fun m ↦ w ^ m * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_m)⁻¹)
    (fun m ↦ mul_mem (pow_mem hw m) (qPoch_inv_mem m)) (fun m ↦ by nlinarith)
    fun m ↦ by simp only [div_eq_mul_inv]; ring).hasSum

/-- Theorem 32 (c) at the point `a` (with `v a ≤ 1`). -/
lemma HQ_theorem32c {a : K⸨X⸩} (ha : a ∈ intLS K) :
    HQ a * HQ (pp ^ 2 * (-1 * a)) + HQ (pp ^ 2 * a) * HQ (-1 * a) = 2 := by
  have key := theorem32_c (pp : K⸨X⸩) pp_ne_zero hq4
  have hm1 : (-1 : K⸨X⸩) ∈ intLS K := neg_mem (one_mem _)
  have e1 := hasSum_HQ ha
  have e2 := hasSum_coeff_rescale_mul_pow_iff.mpr <| hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_HQ (w := pp ^ 2 * (-1 * a)) (mul_mem (pow_mem pp_mem 2) (mul_mem hm1 ha)))
  have e3 := hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_HQ (w := pp ^ 2 * a) (mul_mem (pow_mem pp_mem 2) ha))
  have e4 := hasSum_coeff_rescale_mul_pow_iff.mpr (hasSum_HQ (w := -1 * a) (mul_mem hm1 ha))
  have lhs := hasSum_coeff_mul_pow_add (hasSum_coeff_mul_pow_mul e1 e2)
    (hasSum_coeff_mul_pow_mul e3 e4)
  rw [key] at lhs
  exact lhs.unique (hasSum_coeff_mul_pow_C 2 a)

/-- The even part of `H_Q(w·i)`. -/
noncomputable def Eev (w : K⸨X⸩) : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * w ^ (2 * k) * pp ^ (4 * k ^ 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k)

/-- The odd part of `H_Q(w·i)`, without the factor `i`. -/
noncomputable def Eod (w : K⸨X⸩) : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * w ^ (2 * k + 1) * pp ^ ((2 * k + 1) ^ 2) /
    ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1)

lemma HQ_split (I : K) (hI : I ^ 2 = -1) {w : K⸨X⸩} (hw : w ∈ intLS K) :
    HQ (w * HahnSeries.C I) = Eev w + HahnSeries.C I * Eod w := by
  have hCI : (HahnSeries.C I : K⸨X⸩) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have hsE : Summable fun k : ℕ ↦ (w * HahnSeries.C I) ^ (2 * k) * pp ^ ((2 * k) ^ 2) /
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k) :=
    summable_of_eq (fun k ↦ (2 * k) ^ 2)
      (fun k ↦ (w * HahnSeries.C I) ^ (2 * k) * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k))⁻¹)
      (fun k ↦ mul_mem (pow_mem (mul_mem hw (C_mem I)) _) (qPoch_inv_mem _))
      (fun k ↦ by nlinarith) fun k ↦ by simp only [div_eq_mul_inv]; ring
  have hsO : Summable fun k : ℕ ↦ (w * HahnSeries.C I) ^ (2 * k + 1) * pp ^ ((2 * k + 1) ^ 2) /
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1) :=
    summable_of_eq (fun k ↦ (2 * k + 1) ^ 2)
      (fun k ↦ (w * HahnSeries.C I) ^ (2 * k + 1) * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1))⁻¹)
      (fun k ↦ mul_mem (pow_mem (mul_mem hw (C_mem I)) _) (qPoch_inv_mem _))
      (fun k ↦ by nlinarith) fun k ↦ by simp only [div_eq_mul_inv]; ring
  have hE : ∑' k : ℕ, (w * HahnSeries.C I) ^ (2 * k) * pp ^ ((2 * k) ^ 2) /
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k) = Eev w := by
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, pow_mul (HahnSeries.C I) 2 k, hCI]
    ring
  have hO : ∑' k : ℕ, (w * HahnSeries.C I) ^ (2 * k + 1) * pp ^ ((2 * k + 1) ^ 2) /
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1) = HahnSeries.C I * Eod w := by
    rw [Eod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, pow_succ (HahnSeries.C I), pow_mul (HahnSeries.C I) 2 k, hCI]
    ring
  have := tsum_even_add_odd (f := fun m : ℕ ↦ (w * HahnSeries.C I) ^ m * (pp : K⸨X⸩) ^ (m ^ 2) /
    ((pp : K⸨X⸩) ^ 4; pp ^ 4)_m) hsE hsO
  rw [hE, hO] at this
  rw [HQ, ← this]

lemma Eev_neg (w : K⸨X⸩) : Eev (-w) = Eev w := by
  refine tsum_congr fun k ↦ ?_
  rw [pow_mul, neg_sq, ← pow_mul]

lemma Eod_neg (w : K⸨X⸩) : Eod (-w) = -Eod w := by
  rw [Eod, Eod, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [Odd.neg_pow ⟨k, rfl⟩]
  ring

lemma Eev_one : Eev (1 : K⸨X⸩) = hpe := tsum_congr fun k ↦ by simp
lemma Eod_one : Eod (1 : K⸨X⸩) = hpo := tsum_congr fun k ↦ by simp
lemma Eev_pp2 : Eev ((pp : K⸨X⸩) ^ 2) = he := tsum_congr fun k ↦ by ring
lemma Eod_pp2 : Eod ((pp : K⸨X⸩) ^ 2) = ho := tsum_congr fun k ↦ by ring

/-- `H_Q(i) = h′_e + i·h′_o` and `H_Q(iQ^{1/2}) = h_e + i·h_o`, with their conjugates. -/
lemma HQ_frame (I : K) (hI : I ^ 2 = -1) :
    HQ (HahnSeries.C I : K⸨X⸩) = hpe + HahnSeries.C I * hpo ∧
    HQ (-HahnSeries.C I : K⸨X⸩) = hpe - HahnSeries.C I * hpo ∧
    HQ ((pp : K⸨X⸩) ^ 2 * HahnSeries.C I) = he + HahnSeries.C I * ho ∧
    HQ (-((pp : K⸨X⸩) ^ 2 * HahnSeries.C I)) = he - HahnSeries.C I * ho := by
  have h1 := HQ_split I hI (one_mem (intLS K))
  have h2 := HQ_split I hI (neg_mem (one_mem (intLS K)))
  have h3 := HQ_split I hI (pow_mem (pp_mem (K := K)) 2)
  have h4 := HQ_split I hI (neg_mem (pow_mem (pp_mem (K := K)) 2))
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  rw [neg_mul] at h4
  rw [Eev_neg, Eod_neg] at h2 h4
  rw [Eev_one, Eod_one] at h1 h2
  rw [Eev_pp2, Eod_pp2] at h3 h4
  exact ⟨h1, by rw [h2]; ring, h3, by rw [h4]; ring⟩

/-- **Lemma P36 (i)** (v72): `h_e·h′_e + h_o·h′_o = 1`; so `det[U₊, U₋] = Q` for
`U₊ = (h_e, −Q^{3/4}h′_o)`, `U₋ = (Q^{1/4}h_o, Q·h′_e)`.

Scope: Laurent series in `Q^{1/4}` over a field `K` (`X`-adic topology) that contains an
`I` with `I² = −1` and has `2 ≠ 0` (used to evaluate `H_Q` at `i`; the identity has integer
coefficients); the analytic statement for complex `|Q| < 1` follows by absolute convergence;
not formalised.

[formalises: v72 Lemma P36 (i)] -/
theorem lemmaP36_i (I : K) (hI : I ^ 2 = -1) (h2 : (2 : K) ≠ 0) :
    he * hpe + ho * hpo = (1 : K⸨X⸩) ∧
      he * (pp ^ 4 * hpe) - (-(pp : K⸨X⸩) ^ 3 * hpo) * (pp * ho) = pp ^ 4 := by
  obtain ⟨f1, f2, f3, f4⟩ := HQ_frame I hI
  have key := HQ_theorem32c (C_mem (K := K) I)
  rw [show (pp : K⸨X⸩) ^ 2 * (-1 * HahnSeries.C I) = -((pp : K⸨X⸩) ^ 2 * HahnSeries.C I) by ring,
    neg_one_mul, f1, f2, f3, f4] at key
  have hCI : (HahnSeries.C I : K⸨X⸩) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (R := K) (Γ := ℤ)) 2]
    exact HahnSeries.C_ne_zero h2
  have h1 : he * hpe + ho * hpo = (1 : K⸨X⸩) := by
    refine mul_left_cancel₀ h2' ?_
    linear_combination key + 2 * ho * hpo * hCI
  exact ⟨h1, by linear_combination (pp : K⸨X⸩) ^ 4 * h1⟩

/-! ## (ii) -/

lemma isTopNil_pp4 : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 4) := by
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  rw [← pow_mul, v_pp_pow, exp_le_exp]
  push_cast
  omega

lemma choose_le (m : ℕ) : m ≤ (m + 1).choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega

lemma summable_tT : Summable (tT (K := K)) :=
  summable_of_eq (fun m ↦ 4 * (m + 1).choose 2) (fun m ↦ (((pp : K⸨X⸩) ^ 4; pp ^ 4)_m)⁻¹)
    (fun m ↦ qPoch_inv_mem m) (fun m ↦ by have := choose_le m; omega)
    fun m ↦ by rw [tT, div_eq_mul_inv]

lemma hasSum_tau (n : ℕ) : HasSum (fun j ↦ tT (K := K) (j + n + 1)) (tau n) :=
  (summable_of_eq (fun j ↦ 4 * (j + n + 1 + 1).choose 2)
    (fun j ↦ (((pp : K⸨X⸩) ^ 4; pp ^ 4)_(j + n + 1))⁻¹)
    (fun j ↦ qPoch_inv_mem _) (fun j ↦ by have := choose_le (j + n + 1); omega)
    fun j ↦ by rw [tT, div_eq_mul_inv]).hasSum

lemma tau_succ (n : ℕ) : tau (K := K) (n + 1) = tau n - tT (n + 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_tau (K := K) n)
  simp only [range_one, sum_singleton, zero_add] at h
  refine (hasSum_tau (n + 1)).unique ?_
  convert h using 2 with j
  congr 1; ring

lemma tau_zero : tau (K := K) 0 = MQ - 1 := by
  have hE := hasSum_qPochhammerInf_neg ((pp : K⸨X⸩) ^ 4) isTopNil_pp4
  have e : qPochhammerInfInner ((pp : K⸨X⸩) ^ 4) (pp ^ 4) = tT := by
    funext m
    rw [qPochhammerInfInner, bInv_eq_inv (hq4 m), tT, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    field_simp
    ring
  rw [e] at hE
  have h := (hasSum_nat_add_iff' 1).mpr hE
  simp only [range_one, sum_singleton] at h
  refine (hasSum_tau 0).unique ?_
  convert h using 1
  simp [tT, MQ, qPochhammer_zero]

lemma v_tau (n : ℕ) :
    Valued.v (tau (K := K) n) ≤ exp (-((4 * (n + 2).choose 2 : ℕ) : ℤ)) := by
  refine LaurentSeries.valuation_le_of_hasSum (hasSum_tau n) _ fun j ↦ ?_
  rw [tT, map_div₀, v_pp_pow, Theorem31.v_qPoch, div_one, exp_le_exp, neg_le_neg_iff]
  have : (n + 2).choose 2 ≤ (j + n + 1 + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  exact_mod_cast (by omega : 4 * (n + 2).choose 2 ≤ 4 * (j + n + 1 + 1).choose 2)

lemma v_tauTerm (k n : ℕ) (z : ℕ) (h : k + z ≤ 4 * (n + 2).choose 2) :
    Valued.v ((-1) ^ k * (pp : K⸨X⸩) ^ (-(z : ℤ)) * tau n) ≤ exp (-(k : ℤ) + 0) := by
  rw [map_mul, map_mul, v_sign_pow, one_mul, v_pp_zpow, neg_neg]
  calc exp (z : ℤ) * Valued.v (tau (K := K) n)
      ≤ exp (z : ℤ) * exp (-((4 * (n + 2).choose 2 : ℕ) : ℤ)) := mul_le_mul_right (v_tau n) _
    _ = exp ((z : ℤ) + -((4 * (n + 2).choose 2 : ℕ) : ℤ)) := (exp_add _ _).symm
    _ ≤ exp (-(k : ℤ) + 0) := by
        rw [exp_le_exp]
        have : ((k + z : ℕ) : ℤ) ≤ ((4 * (n + 2).choose 2 : ℕ) : ℤ) := by exact_mod_cast h
        push_cast at this ⊢
        linarith

lemma choose_even (k : ℕ) : (2 * k + 2).choose 2 = (k + 1) * (2 * k + 1) := by
  have h := two_mul_choose_two (2 * k + 2)
  have : 2 * ((2 * k + 2).choose 2) = 2 * ((k + 1) * (2 * k + 1)) := by nlinarith
  omega

lemma choose_odd (k : ℕ) : (2 * k + 1 + 2).choose 2 = (k + 1) * (2 * k + 3) := by
  have h := two_mul_choose_two (2 * k + 1 + 2)
  have : 2 * ((2 * k + 1 + 2).choose 2) = 2 * ((k + 1) * (2 * k + 3)) := by nlinarith
  omega

lemma zpow_mul_pow {z : ℕ} {n m : ℕ} (h : (n : ℤ) - z = m) :
    (pp : K⸨X⸩) ^ (-(z : ℤ)) * pp ^ n = pp ^ m := by
  rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero, ← zpow_natCast]
  congr 1; linarith

/-- **Lemma P36 (ii)**, second identity: `−𝔨 − 𝔨′ = Q^{−1/4} h′_o`. -/
theorem lemmaP36_ii_k :
    -kk - kk' = (pp : K⸨X⸩) ^ (-1 : ℤ) * hpo := by
  have hA : Summable fun k : ℕ ↦
      (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) * tau (2 * k) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ v_tauTerm k (2 * k) _ (by
      rw [choose_even]; nlinarith)
  have hB : Summable fun k : ℕ ↦
      (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) * tau (2 * k + 1) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ v_tauTerm k (2 * k + 1) _ (by
      rw [choose_odd]; nlinarith)
  rw [kk, kk', sub_neg_eq_add, neg_add_eq_sub, ← (hA.hasSum.sub hB.hasSum).tsum_eq, hpo,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show 2 * k + 1 = 2 * k + 1 by rfl, tau_succ (2 * k), tT,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring, choose_even]
  have e1 := zpow_mul_pow (K := K) (z := 4 * (k + 1) ^ 2) (n := 4 * ((k + 1) * (2 * k + 1)))
    (m := 4 * k ^ 2 + 4 * k) (by push_cast; ring)
  have e2 : (pp : K⸨X⸩) ^ (-1 : ℤ) * pp ^ ((2 * k + 1) ^ 2) = pp ^ (4 * k ^ 2 + 4 * k) := by
    have := zpow_mul_pow (K := K) (z := 1) (n := (2 * k + 1) ^ 2) (m := 4 * k ^ 2 + 4 * k)
      (by push_cast; ring)
    simpa using this
  linear_combination ((-1) ^ k / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1)) * e1 -
    ((-1) ^ k / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1)) * e2

/-- **Lemma P36 (ii)**, first identity: `𝔰 − 𝔰′ = h′_e − (−Q;Q)∞`. -/
theorem lemmaP36_ii_s : ss - ss' = hpe - (MQ : K⸨X⸩) := by
  set A : ℕ → K⸨X⸩ := fun k ↦ (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * k * (k + 1) : ℕ) : ℤ)) *
    tau (2 * k) with hAdef
  set B : ℕ → K⸨X⸩ := fun k ↦ (-1) ^ k * (pp : K⸨X⸩) ^ (-((4 * (k + 1) * (k + 2) : ℕ) : ℤ)) *
    tau (2 * k + 1) with hBdef
  set E : ℕ → K⸨X⸩ := fun j ↦ (-1) ^ j * pp ^ (4 * j ^ 2) / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * j)
    with hEdef
  have hA : Summable A := LaurentSeries.summable_of_valuation_le 0 fun k ↦
    v_tauTerm k (2 * k) _ (by rw [choose_even]; nlinarith)
  have hB : Summable B := LaurentSeries.summable_of_valuation_le 0 fun k ↦
    v_tauTerm k (2 * k + 1) _ (by rw [choose_odd]; nlinarith)
  have hE : Summable E := summable_of_eq (fun j ↦ 4 * j ^ 2)
    (fun j ↦ (-1) ^ j * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * j))⁻¹)
    (fun j ↦ mul_mem (sign_mem j) (qPoch_inv_mem _)) (fun j ↦ by nlinarith)
    fun j ↦ by simp only [hEdef, div_eq_mul_inv]; ring
  have hA1 := (hasSum_nat_add_iff' 1).mpr hA.hasSum
  have hE1 := (hasSum_nat_add_iff' 1).mpr hE.hasSum
  simp only [range_one, sum_singleton] at hA1 hE1
  have hA0 : A 0 = tau 0 := by simp [hAdef]
  have hE0 : E 0 = 1 := by simp [hEdef, qPochhammer_zero]
  rw [hA0] at hA1
  rw [hE0] at hE1
  have hC := hA1.add hB.hasSum
  have hterm : ∀ k, A (k + 1) + B k = -E (k + 1) := by
    intro k
    simp only [hAdef, hBdef, hEdef]
    rw [show 4 * (k + 1) * (k + 1 + 1) = 4 * (k + 1) * (k + 2) by ring,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, tau_succ (2 * k + 1), tT,
      show 2 * k + 1 + 1 + 1 = 2 * k + 1 + 2 by ring, choose_odd]
    have e1 := zpow_mul_pow (K := K) (z := 4 * (k + 1) * (k + 2))
      (n := 4 * ((k + 1) * (2 * k + 3))) (m := 4 * (k + 1) ^ 2) (by push_cast; ring)
    rw [pow_succ (-1 : K⸨X⸩) k]
    linear_combination ((-1) ^ k / ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1 + 1)) * e1
  have hC' : HasSum (fun k ↦ -E (k + 1)) (∑' k, A k - tau 0 + ∑' k, B k) := by
    convert hC using 2 with k
    exact (hterm k).symm
  have h1 := hC'.unique hE1.neg
  have htau := tau_zero (K := K)
  change -∑' k, A k - ∑' k, B k = ∑' j, E j - MQ
  linear_combination -h1 - htau

/-- **Lemma P36 (ii)** (v72): `𝔰 − 𝔰′ = h′_e − (−Q;Q)∞` and `−𝔨 − 𝔨′ = Q^{−1/4} h′_o`.

Scope: Laurent series in `Q^{1/4}` over a field `K` (`X`-adic topology), with
`τ_n = Σ_{m>n} Q^{m(m+1)/2}/(Q;Q)_m`; no hypotheses beyond the addendum's; the analytic
statement for complex `|Q| < 1` follows by absolute convergence; not formalised.

[formalises: v72 Lemma P36 (ii)] -/
theorem lemmaP36_ii :
    ss - ss' = hpe - (MQ : K⸨X⸩) ∧ -kk - kk' = (pp : K⸨X⸩) ^ (-1 : ℤ) * hpo :=
  ⟨lemmaP36_ii_s, lemmaP36_ii_k⟩

/-! ## (iii) -/

/-- `𝒯^{(b)}(s) = Σ_n (−s)ⁿ Q^{−n(n+b)/4}(−τ_n)`; v72's `𝒯₁(±i)` and `𝒯₀(±i)` have
`b = 2` and `b = 4` and `s = ±i` (their sums `Σ_n (∓i)ⁿ …`). -/
noncomputable def Tser (s : K⸨X⸩) (b : ℕ) : K⸨X⸩ :=
  ∑' n : ℕ, (-s) ^ n * (pp : K⸨X⸩) ^ (-((n * (n + b) : ℕ) : ℤ)) * -tau n

lemma v_cTerm {c : K⸨X⸩} (hc : c ∈ intLS K) (k n z : ℕ) (h : k + z ≤ 4 * (n + 2).choose 2) :
    Valued.v (c * (pp : K⸨X⸩) ^ (-(z : ℤ)) * tau n) ≤ exp (-(k : ℤ) + 0) := by
  rw [mul_assoc, map_mul]
  refine (mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).mp hc)).trans ?_
  have := v_tauTerm (K := K) k n z h
  rwa [map_mul, map_mul, v_sign_pow, one_mul, ← map_mul] at this

lemma pp_mul_zpow (a : ℕ) {z w : ℕ} (h : (w : ℤ) = z - a) :
    (pp : K⸨X⸩) ^ a * pp ^ (-(z : ℤ)) = pp ^ (-(w : ℤ)) := by
  rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]; congr 1; linarith

lemma Tser_split (s : K⸨X⸩) (hs : s ∈ intLS K) (hs2 : s ^ 2 = -1) (b : ℕ) (hb : b ≤ 4) :
    Tser s b =
      ∑' k : ℕ, -((-1) ^ k * (pp : K⸨X⸩) ^ (-((2 * k * (2 * k + b) : ℕ) : ℤ)) * tau (2 * k)) +
      s * ∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-(((2 * k + 1) * (2 * k + 1 + b) : ℕ) : ℤ)) *
        tau (2 * k + 1) := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs2]
  have hm : -s ∈ intLS K := neg_mem hs
  have hsE : Summable fun k : ℕ ↦ (-s) ^ (2 * k) *
      (pp : K⸨X⸩) ^ (-((2 * k * (2 * k + b) : ℕ) : ℤ)) * -tau (2 * k) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [show (-s) ^ (2 * k) * (pp : K⸨X⸩) ^ (-((2 * k * (2 * k + b) : ℕ) : ℤ)) * -tau (2 * k) =
        (-(-s) ^ (2 * k)) * (pp : K⸨X⸩) ^ (-((2 * k * (2 * k + b) : ℕ) : ℤ)) * tau (2 * k) by ring]
      exact v_cTerm (neg_mem (pow_mem hm _)) k (2 * k) _ (by
        rw [choose_even]; nlinarith [Nat.mul_le_mul_left k hb])
  have hsO : Summable fun k : ℕ ↦ (-s) ^ (2 * k + 1) *
      (pp : K⸨X⸩) ^ (-(((2 * k + 1) * (2 * k + 1 + b) : ℕ) : ℤ)) * -tau (2 * k + 1) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [show (-s) ^ (2 * k + 1) * (pp : K⸨X⸩) ^ (-(((2 * k + 1) * (2 * k + 1 + b) : ℕ) : ℤ)) *
          -tau (2 * k + 1) = (-(-s) ^ (2 * k + 1)) *
          (pp : K⸨X⸩) ^ (-(((2 * k + 1) * (2 * k + 1 + b) : ℕ) : ℤ)) * tau (2 * k + 1) by ring]
      exact v_cTerm (neg_mem (pow_mem hm _)) k (2 * k + 1) _ (by
        rw [choose_odd]; nlinarith [Nat.mul_le_mul_left k hb])
  have := tsum_even_add_odd (f := fun n : ℕ ↦ (-s) ^ n *
    (pp : K⸨X⸩) ^ (-((n * (n + b) : ℕ) : ℤ)) * -tau n) hsE hsO
  rw [Tser, ← this, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    rw [pow_mul, hs']
    ring
  · refine tsum_congr fun k ↦ ?_
    rw [pow_succ, pow_mul, hs']
    ring

lemma Tser_two (s : K⸨X⸩) (hs : s ∈ intLS K) (hs2 : s ^ 2 = -1) :
    Tser s 2 = ss + s * pp * kk := by
  have h1 : ∑' k : ℕ, -((-1) ^ k * (pp : K⸨X⸩) ^ (-((2 * k * (2 * k + 2) : ℕ) : ℤ)) *
      tau (2 * k)) = ss := by
    rw [ss, ← tsum_neg]
    exact tsum_congr fun k ↦ by rw [show 2 * k * (2 * k + 2) = 4 * k * (k + 1) by ring]
  have h2 : ∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-(((2 * k + 1) * (2 * k + 1 + 2) : ℕ) : ℤ)) *
      tau (2 * k + 1) = pp * kk := by
    rw [kk, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← pp_mul_zpow (K := K) 1 (z := 4 * (k + 1) ^ 2) (w := (2 * k + 1) * (2 * k + 1 + 2))
      (by push_cast; ring)]
    ring
  rw [Tser_split s hs hs2 2 (by norm_num), h1, h2]
  ring

lemma Tser_four (s : K⸨X⸩) (hs : s ∈ intLS K) (hs2 : s ^ 2 = -1) :
    Tser s 4 = pp ^ 4 * kk' + s * pp ^ 3 * ss' := by
  have h1 : ∑' k : ℕ, -((-1) ^ k * (pp : K⸨X⸩) ^ (-((2 * k * (2 * k + 4) : ℕ) : ℤ)) *
      tau (2 * k)) = pp ^ 4 * kk' := by
    rw [kk', mul_neg, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [← pp_mul_zpow (K := K) 4 (z := 4 * (k + 1) ^ 2) (w := 2 * k * (2 * k + 4))
      (by push_cast; ring)]
    ring
  have h2 : ∑' k : ℕ, (-1) ^ k * (pp : K⸨X⸩) ^ (-(((2 * k + 1) * (2 * k + 1 + 4) : ℕ) : ℤ)) *
      tau (2 * k + 1) = pp ^ 3 * ss' := by
    rw [ss', ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← pp_mul_zpow (K := K) 3 (z := 4 * (k + 1) * (k + 2)) (w := (2 * k + 1) * (2 * k + 1 + 4))
      (by push_cast; ring)]
    ring
  rw [Tser_split s hs hs2 4 le_rfl, h1, h2]
  ring

/-- **Lemma P36 (iii)** (v72). For any `X`, `Y` (first two statements, written without the
factor `½`, i.e. as `2·(X·U₊ + Y·U₋)_j`):
`H_Q(iQ^{1/2})·𝒯₁(i) + H_Q(−iQ^{1/2})·𝒯₁(−i) = 2(h_e X + Q^{1/4}h_o Y)` with
`𝒯₁(±i) = X ∓ iQ^{1/4}Y`, and
`H_Q(i)·𝒯₀(i) + H_Q(−i)·𝒯₀(−i) = 2(Q h′_e Y − Q^{3/4}h′_o X)` with
`𝒯₀(±i) = Q(Y − Q^{−1/4}h′_o) ± iQ^{3/4}(X − h′_e)`; and for `X = 𝔰 + (−Q;Q)∞𝔐`,
`Y = −𝔨 + ½(−Q;Q)∞` and both signs `s = ±i`:
`X − sQ^{1/4}Y = Σ_n (−s)ⁿQ^{−n(n+2)/4}(−τ_n) + (−Q;Q)∞(𝔐 − (s/2)Q^{1/4})` and
`Q(Y − Q^{−1/4}h′_o) + sQ^{3/4}(X − h′_e)`
`= Σ_n (−s)ⁿQ^{−n(n+4)/4}(−τ_n) + (−Q;Q)∞(½Q − sQ^{3/4}(1 − 𝔐))`.

Scope: Laurent series in `Q^{1/4}` over a field `K` (`X`-adic topology) with an element `I`,
`I² = −1` (for `i`); `X`, `Y`, `𝔐` arbitrary Laurent series; the first two identities are stated
doubled (no `½`); the analytic statement for complex `|Q| < 1` is not formalised.

[formalises: v72 Lemma P36 (iii)] -/
theorem lemmaP36_iii (I : K) (hI : I ^ 2 = -1) (X' Y' 𝔐 : K⸨X⸩) :
    HQ ((pp : K⸨X⸩) ^ 2 * HahnSeries.C I) * (X' - HahnSeries.C I * pp * Y') +
        HQ (-((pp : K⸨X⸩) ^ 2 * HahnSeries.C I)) * (X' + HahnSeries.C I * pp * Y') =
      2 * (he * X' + pp * ho * Y') ∧
    HQ (HahnSeries.C I : K⸨X⸩) * (pp ^ 4 * (Y' - pp ^ (-1 : ℤ) * hpo) +
          HahnSeries.C I * pp ^ 3 * (X' - hpe)) +
        HQ (-HahnSeries.C I : K⸨X⸩) * (pp ^ 4 * (Y' - pp ^ (-1 : ℤ) * hpo) -
          HahnSeries.C I * pp ^ 3 * (X' - hpe)) =
      2 * (pp ^ 4 * hpe * Y' - pp ^ 3 * hpo * X') ∧
    ∀ s ∈ ({HahnSeries.C I, -HahnSeries.C I} : Set K⸨X⸩),
      (ss + MQ * 𝔐) - s * pp * (-kk + (2 : K⸨X⸩)⁻¹ * MQ) =
          Tser s 2 + MQ * (𝔐 - (2 : K⸨X⸩)⁻¹ * s * pp) ∧
      pp ^ 4 * ((-kk + (2 : K⸨X⸩)⁻¹ * MQ) - pp ^ (-1 : ℤ) * hpo) +
          s * pp ^ 3 * ((ss + MQ * 𝔐) - hpe) =
        Tser s 4 + MQ * ((2 : K⸨X⸩)⁻¹ * pp ^ 4 - s * pp ^ 3 * (1 - 𝔐)) := by
  obtain ⟨f1, f2, f3, f4⟩ := HQ_frame I hI
  have hCI : (HahnSeries.C I : K⸨X⸩) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have hp0 := pp_ne_zero (K := K)
  have e1 : (pp : K⸨X⸩) ^ 4 * pp ^ (-1 : ℤ) = pp ^ 3 := by
    rw [← zpow_natCast, ← zpow_add₀ hp0, ← zpow_natCast]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [f3, f4]; linear_combination (-2 * ho * pp * Y') * hCI
  · rw [f1, f2]
    linear_combination (2 * hpo * pp ^ 3 * (X' - hpe)) * hCI - (2 * hpe * hpo) * e1
  · intro s hs
    have hsm : s ∈ intLS K := by
      rcases hs with rfl | rfl
      · exact C_mem I
      · exact neg_mem (C_mem I)
    have hs2 : s ^ 2 = -1 := by
      rcases hs with rfl | rfl
      · exact hCI
      · rw [neg_sq]; exact hCI
    obtain ⟨hii_s, hii_k⟩ := lemmaP36_ii (K := K)
    refine ⟨?_, ?_⟩
    · rw [Tser_two s hsm hs2]; ring
    · rw [Tser_four s hsm hs2]
      linear_combination (pp : K⸨X⸩) ^ 4 * hii_k + s * pp ^ 3 * hii_s

/-- **Lemma P36** (v72): (i), (ii), (iii).

Scope: Laurent series in `Q^{1/4}` over a field `K` (`X`-adic topology) with `I² = −1` and
`2 ≠ 0` in `K`; the identities of (iii) with `H_Q` are stated doubled (no `½`); the analytic
statement for complex `|Q| < 1` is not formalised.

[formalises: v72 Lemma P36] -/
theorem lemmaP36 (I : K) (hI : I ^ 2 = -1) (h2 : (2 : K) ≠ 0) (X' Y' 𝔐 : K⸨X⸩) :
    type_of% (lemmaP36_i I hI h2) ∧ type_of% (lemmaP36_ii (K := K)) ∧
      type_of% (lemmaP36_iii I hI X' Y' 𝔐) :=
  ⟨lemmaP36_i I hI h2, lemmaP36_ii, lemmaP36_iii I hI X' Y' 𝔐⟩

end MockTheta.V72
