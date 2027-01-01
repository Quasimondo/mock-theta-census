module

public import MockTheta.Characters
import Mathlib.Tactic

/-!
# Lemma P83 (v104): `z₀₀z₁₀ − Q·z₀₁z₁₁ = 1`

Rogers' series `z_{ab}` (`zR`, at `Q = X`). v104 proves the lemma with `ω(x) = Σ_s
Q^{s²/4}xˢ/(Q)_s`, its even and odd parts `E`, `O`, and `C(x) = E(x)E(rx) − O(x)O(rx)`,
`r = Q^{1/2}`: the functional equation of `ω` gives `C(x) = C(rx)`, so `C ≡ C(0) = 1`.

Here the same argument without fractional powers, in the variable `y = x²`: with
`e(y) = Σ_j Q^{j²}y^j/(Q)_{2j}` and `o(y) = Σ_j Q^{j²+j}y^j/(Q)_{2j+1}` (so `E(x) = e(x²)`,
`O(x) = Q^{1/4}x·o(x²)`), the functional equations are `e(y) = e(Q²y) + Qy·o(Qy)` and
`o(y) = Q·o(Q²y) + e(Qy)`, and `C(y) = e(y)e(Qy) − Qy·o(y)o(Qy)` satisfies `C(y) = C(Qy)`.
These are identities of formal power series in `y` over `K⸨X⸩` (`PowerSeries.rescale` for
`y ↦ Qy`); so the coefficients of `C` vanish in positive degree, and `C(1)` is computed by
Cauchy products: `z₀₀ = e(1)`, `z₁₀ = e(Q)`, `z₀₁ = o(1)`, `z₁₁ = o(Q)`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V104

open Theorem31 PropN V107

variable {K : Type*} [Field K]

/-- `Q^{j²}/(Q)_{2j}`. -/
noncomputable def fe (j : ℕ) : K⸨X⸩ := (pp : K⸨X⸩) ^ (j ^ 2) / (pp; pp)_(2 * j)

/-- `Q^{j²+j}/(Q)_{2j+1}`. -/
noncomputable def fo (j : ℕ) : K⸨X⸩ := (pp : K⸨X⸩) ^ (j ^ 2 + j) / (pp; pp)_(2 * j + 1)

/-- `e(y) = Σ_j Q^{j²}y^j/(Q)_{2j}`. -/
noncomputable def eS : PowerSeries (K⸨X⸩) := PowerSeries.mk fe

/-- `o(y) = Σ_j Q^{j²+j}y^j/(Q)_{2j+1}`. -/
noncomputable def oS : PowerSeries (K⸨X⸩) := PowerSeries.mk fo

local notation "𝐐" => (pp : K⸨X⸩)

lemma poch_succ_pp (n : ℕ) : ((pp : K⸨X⸩); pp)_(n + 1) = (pp; pp)_n * (1 - pp ^ (n + 1)) := by
  rw [qPochhammer_succ', pow_succ']

/-- `e(y) = e(Q²y) + Qy·o(Qy)`. -/
lemma eS_eq : eS (K := K) = PowerSeries.rescale (𝐐 ^ 2) eS +
    PowerSeries.C 𝐐 * PowerSeries.X * PowerSeries.rescale 𝐐 oS := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  rcases n with _ | n
  · simp [eS, fe]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, eS, oS, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, fe, fo, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, poch_succ_pp]
    have h1 := poch_ne (K := K) (2 * n + 1)
    have h2 : (1 : K⸨X⸩) - pp ^ (2 * n + 1 + 1) ≠ 0 := by
      have := poch_ne (K := K) (2 * n + 1 + 1)
      rw [poch_succ_pp] at this
      exact right_ne_zero_of_mul this
    field_simp
    ring

/-- `o(y) = Q·o(Q²y) + e(Qy)`. -/
lemma oS_eq : oS (K := K) = PowerSeries.C 𝐐 * PowerSeries.rescale (𝐐 ^ 2) oS +
    PowerSeries.rescale 𝐐 eS := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    eS, oS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, fe, fo, poch_succ_pp]
  have h1 := poch_ne (K := K) (2 * n)
  have h2 : (1 : K⸨X⸩) - pp ^ (2 * n + 1) ≠ 0 := by
    have := poch_ne (K := K) (2 * n + 1)
    rw [poch_succ_pp] at this
    exact right_ne_zero_of_mul this
  field_simp
  ring

/-- `C(y) = e(y)e(Qy) − Qy·o(y)o(Qy)`. -/
noncomputable def CS : PowerSeries (K⸨X⸩) :=
  eS * PowerSeries.rescale 𝐐 eS - PowerSeries.C 𝐐 * PowerSeries.X * (oS * PowerSeries.rescale 𝐐 oS)

lemma rescale_C' (a b : K⸨X⸩) : PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

/-- `C(Qy) = C(y)`. -/
lemma CS_rescale : PowerSeries.rescale 𝐐 (CS (K := K)) = CS := by
  have h1 := eS_eq (K := K)
  have h2 := oS_eq (K := K)
  rw [CS, map_sub, map_mul, map_mul, map_mul, map_mul, rescale_C', PowerSeries.rescale_X,
    PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, ← sq]
  linear_combination (-PowerSeries.rescale 𝐐 eS) * h1 +
    (PowerSeries.C 𝐐 * PowerSeries.X * PowerSeries.rescale 𝐐 oS) * h2

lemma pp_pow_ne_one (m : ℕ) (hm : m ≠ 0) : (pp : K⸨X⸩) ^ m ≠ 1 := fun h ↦ by
  have := congrArg Valued.v h
  rw [v_pp_pow, map_one, ← exp_zero, exp_inj] at this
  omega

lemma coeff_eE (m : ℕ) :
    PowerSeries.coeff m (eS * PowerSeries.rescale 𝐐 eS) =
      ∑ kl ∈ antidiagonal m, fe (K := K) kl.1 * ((pp : K⸨X⸩) ^ kl.2 * fe kl.2) := by
  rw [PowerSeries.coeff_mul]
  exact sum_congr rfl fun kl _ ↦ by rw [PowerSeries.coeff_rescale, eS, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]

lemma coeff_oO (m : ℕ) :
    PowerSeries.coeff m (oS * PowerSeries.rescale 𝐐 oS) =
      ∑ kl ∈ antidiagonal m, fo (K := K) kl.1 * ((pp : K⸨X⸩) ^ kl.2 * fo kl.2) := by
  rw [PowerSeries.coeff_mul]
  exact sum_congr rfl fun kl _ ↦ by rw [PowerSeries.coeff_rescale, oS, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]

/-- `C ≡ 1`. -/
lemma CS_eq_one : CS (K := K) = 1 := by
  refine PowerSeries.ext fun m ↦ ?_
  rcases m with _ | m
  · rw [CS, map_sub, coeff_eE, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    simp [fe]
  · have h := congrArg (PowerSeries.coeff (m + 1)) (CS_rescale (K := K))
    rw [PowerSeries.coeff_rescale] at h
    rw [PowerSeries.coeff_one, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have h' : (1 - (pp : K⸨X⸩) ^ (m + 1)) * PowerSeries.coeff (m + 1) (CS (K := K)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (pp_pow_ne_one (m + 1) (by omega)).symm)

/-! ## Evaluation at `y = 1` -/

lemma v_fe (j : ℕ) : Valued.v (fe (K := K) j) ≤ exp (-(j : ℤ)) := by
  rw [fe, map_div₀, v_pp_pow, v_poch_pp, div_one, exp_le_exp]
  have : (j : ℤ) ≤ ((j ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
  omega

lemma v_fo (j : ℕ) : Valued.v (fo (K := K) j) ≤ exp (-(j : ℤ)) := by
  rw [fo, map_div₀, v_pp_pow, v_poch_pp, div_one, exp_le_exp]
  push_cast
  nlinarith

lemma v_mul_pow {f : ℕ → K⸨X⸩} (hf : ∀ j, Valued.v (f j) ≤ exp (-(j : ℤ))) (j : ℕ) :
    Valued.v ((pp : K⸨X⸩) ^ j * f j) ≤ exp (-(j : ℤ)) := by
  rw [map_mul, v_pp_pow]
  calc exp (-(j : ℤ)) * Valued.v (f j) ≤ exp (-(j : ℤ)) * 1 :=
        mul_le_mul_right ((hf j).trans (exp_le_one_iff.mpr (by omega))) _
    _ = exp (-(j : ℤ)) := mul_one _

lemma summable_of_v {f : ℕ → K⸨X⸩} (hf : ∀ j, Valued.v (f j) ≤ exp (-(j : ℤ))) : Summable f :=
  (isBase_pp (K := K)).summable 0 fun n ↦ by simpa using hf n

lemma summable_prod_of_v {f g : ℕ → K⸨X⸩} (hf : ∀ j, Valued.v (f j) ≤ exp (-(j : ℤ)))
    (hg : ∀ j, Valued.v (g j) ≤ exp (-(j : ℤ))) :
    Summable fun x : ℕ × ℕ ↦ f x.1 * g x.2 := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℕ | ((x.1 + x.2 : ℕ) : ℤ) < D}.Finite :=
    ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Set.mem_prod, Set.mem_Iio]
      omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  rw [map_mul]
  calc Valued.v (f x.1) * Valued.v (g x.2) ≤ exp (-(x.1 : ℤ)) * exp (-(x.2 : ℤ)) :=
        mul_le_mul' (hf _) (hg _)
    _ = exp (-((x.1 + x.2 : ℕ) : ℤ)) := by rw [← exp_add]; push_cast; ring_nf
    _ ≤ exp (-D) := exp_le_exp.mpr (by omega)

lemma zR00 : zR (K := K) 0 0 = ∑' j, fe j := tsum_congr fun j ↦ by simp [fe]

lemma zR10 : zR (K := K) 1 0 = ∑' j, (pp : K⸨X⸩) ^ j * fe j :=
  tsum_congr fun j ↦ by simp only [fe, one_mul, zero_mul, add_zero]; rw [pow_add]; ring

lemma zR01 : zR (K := K) 0 1 = ∑' j, fo j := tsum_congr fun j ↦ by simp [fo]

lemma zR11 : zR (K := K) 1 1 = ∑' j, (pp : K⸨X⸩) ^ j * fo j :=
  tsum_congr fun j ↦ by simp only [fo, one_mul]; rw [pow_add]; ring

/-- `Σ_{a+b=m} Q^{a²+b²+b}/((Q)_{2a}(Q)_{2b})`, the coefficients of `e(y)e(Qy)`. -/
noncomputable def AS (m : ℕ) : K⸨X⸩ :=
  ∑ kl ∈ antidiagonal m, fe kl.1 * ((pp : K⸨X⸩) ^ kl.2 * fe kl.2)

/-- The coefficients of `o(y)o(Qy)`. -/
noncomputable def BS (m : ℕ) : K⸨X⸩ :=
  ∑ kl ∈ antidiagonal m, fo kl.1 * ((pp : K⸨X⸩) ^ kl.2 * fo kl.2)

lemma AS_succ (m : ℕ) : AS (K := K) (m + 1) = (pp : K⸨X⸩) * BS m := by
  have h := congrArg (PowerSeries.coeff (m + 1)) (CS_eq_one (K := K))
  rw [CS, map_sub, coeff_eE, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    coeff_oO, PowerSeries.coeff_one, ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h
  rw [AS, BS]
  linear_combination h

lemma AS_zero : AS (K := K) 0 = 1 := by simp [AS, fe]

lemma summable_fe2 : Summable fun x : ℕ × ℕ ↦ fe (K := K) x.1 * ((pp : K⸨X⸩) ^ x.2 * fe x.2) :=
  summable_prod_of_v (f := fe) (g := fun j ↦ (pp : K⸨X⸩) ^ j * fe j) (v_fe (K := K))
    (v_mul_pow (v_fe (K := K)))

lemma summable_fo2 : Summable fun x : ℕ × ℕ ↦ fo (K := K) x.1 * ((pp : K⸨X⸩) ^ x.2 * fo x.2) :=
  summable_prod_of_v (f := fo) (g := fun j ↦ (pp : K⸨X⸩) ^ j * fo j) (v_fo (K := K))
    (v_mul_pow (v_fo (K := K)))

lemma summable_AS : Summable (AS (K := K)) :=
  summable_sum_mul_antidiagonal_of_summable_mul (f := fe) (g := fun j ↦ (pp : K⸨X⸩) ^ j * fe j)
    summable_fe2

lemma zR_mul_A : zR (K := K) 0 0 * zR 1 0 = ∑' m, AS m := by
  rw [zR00, zR10]
  exact (summable_of_v (v_fe (K := K))).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (g := fun j ↦ (pp : K⸨X⸩) ^ j * fe j) (summable_of_v (v_mul_pow (v_fe (K := K))))
    summable_fe2

lemma zR_mul_B : zR (K := K) 0 1 * zR 1 1 = ∑' m, BS m := by
  rw [zR01, zR11]
  exact (summable_of_v (v_fo (K := K))).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (g := fun j ↦ (pp : K⸨X⸩) ^ j * fo j) (summable_of_v (v_mul_pow (v_fo (K := K))))
    summable_fo2

/-- **Lemma P83** (v104): `z₀₀z₁₀ − Q·z₀₁z₁₁ = 1` for Rogers' series
`z₀₀ = Σ_j Q^{j²}/(Q)_{2j}`, `z₀₁ = Σ_j Q^{j²+j}/(Q)_{2j+1}`, `z₁₀ = Σ_j Q^{j²+j}/(Q)_{2j}`,
`z₁₁ = Σ_j Q^{j²+2j}/(Q)_{2j+1}`.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`); the value at `x = 1`. The identity for
all `x` is `lemmaP83_whole`.

[formalises: v104 Lemma P83 (at x = 1)] -/
theorem lemmaP83 :
    zR (K := K) 0 0 * zR 1 0 - (pp : K⸨X⸩) * zR 0 1 * zR 1 1 = 1 := by
  have h0 := (summable_AS (K := K)).tsum_eq_zero_add
  have h1 : ∑' m, AS (K := K) (m + 1) = (pp : K⸨X⸩) * ∑' m, BS (K := K) m := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ AS_succ m
  rw [zR_mul_A, mul_assoc, zR_mul_B, h0, h1, AS_zero]
  ring

/-- **Lemma P83** (v104), whole: `E(x)·E(rx) − O(x)·O(rx) = 1` for all `x`, and at `x = 1`
`z₀₀z₁₀ − Q·z₀₁z₁₁ = 1`.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`). The identity for all `x` is stated in the
variable `y = x²`, as an identity of formal power series in `y` over `K⸨X⸩`: with
`e(y) = Σ_j Q^{j²}y^j/(Q)_{2j}` (`eS`) and `o(y) = Σ_j Q^{j²+j}y^j/(Q)_{2j+1}` (`oS`) one has
`E(x) = e(x²)`, `E(rx) = e(Qx²)`, `O(x)O(rx) = Q^{1/4}x·o(x²)·Q^{3/4}x·o(Qx²) = Qy·o(y)o(Qy)`,
so `E(x)E(rx) − O(x)O(rx) = 1` is `e(y)e(Qy) − Qy·o(y)o(Qy) = 1` (`CS = 1`; `rescale Q` is
`y ↦ Qy`). This avoids the quarter powers `Q^{1/4}`; the identity in the variable `x` itself
(over `K⸨X^{1/4}⸩`) is not stated.

[formalises: v104 Lemma P83] -/
theorem lemmaP83_whole :
    eS (K := K) * PowerSeries.rescale (pp : K⸨X⸩) eS -
        PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * (oS * PowerSeries.rescale (pp : K⸨X⸩) oS) = 1 ∧
      zR (K := K) 0 0 * zR 1 0 - (pp : K⸨X⸩) * zR 0 1 * zR 1 1 = 1 :=
  ⟨CS_eq_one, lemmaP83⟩

end MockTheta.V104
