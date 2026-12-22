module

public import MockTheta.Theorem31
public import QSeries.Identities.QGauss
public import MockTheta.ForMathlib.ValuedStrong
public import QSeries.Identities.Theta
import Mathlib.Tactic

/-!
# v115 Lemma P96 (i): the series `f(z) = Σ (p; p²)ₙ zⁿ`

Formal setting: `p = X` (`pp`) in `K⸨X⸩` and `z ∈ K⸨X⸩` with `v(z) < 1`, which is `|p| < 1`,
`|z| < 1` for `X`-adic sums.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V115

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

lemma ve_vp : Valued.v (pp : K⸨X⸩) < 1 := by rw [v_pp, ← exp_zero, exp_lt_exp]; norm_num

lemma ve_vp2 : Valued.v ((pp : K⸨X⸩) ^ 2) ≤ 1 := by
  rw [v_pp_pow, ← exp_zero, exp_le_exp]; norm_num

lemma ve_v_c (n : ℕ) : Valued.v (((pp : K⸨X⸩); pp ^ 2)_n) = 1 :=
  valuation_qPochhammer ve_vp ve_vp2 n

lemma ve_v_c2 (n : ℕ) : Valued.v (((pp : K⸨X⸩) ^ 2; pp ^ 2)_n) = 1 :=
  valuation_qPochhammer (by rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num) ve_vp2 n

lemma ve_c2_ne (n : ℕ) : (((pp : K⸨X⸩) ^ 2; pp ^ 2)_n) ≠ 0 := by
  intro h; have := ve_v_c2 (K := K) n; rw [h, map_zero] at this; exact zero_ne_one this

/-- `f(z) = Σ_{n≥0} (p; p²)ₙ zⁿ`. -/
noncomputable def ve_f (z : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, ((pp : K⸨X⸩); pp ^ 2)_n * z ^ n

lemma ve_hasSum_f {z : K⸨X⸩} (hz : Valued.v z ≤ exp (-1)) :
    HasSum (fun n : ℕ ↦ ((pp : K⸨X⸩); pp ^ 2)_n * z ^ n) (ve_f z) :=
  (LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
    rw [map_mul, ve_v_c, one_mul, map_pow]
    calc Valued.v z ^ n ≤ exp (-1) ^ n := pow_le_pow_left₀ zero_le hz n
      _ = exp (-(n : ℤ) + 0) := by rw [← exp_nsmul]; simp).hasSum

lemma ve_v_mul_pp {z : K⸨X⸩} (hz : Valued.v z ≤ exp (-1)) (k : ℕ) :
    Valued.v ((pp : K⸨X⸩) ^ k * z) ≤ exp (-1) := by
  rw [map_mul, v_pp_pow]
  calc _ ≤ 1 * exp (-1) := by
        gcongr; rw [← exp_zero, exp_le_exp]; omega
    _ = _ := one_mul _

/-- `Σ_k xᵏ = 1/(1 − x)` for `v(x) < 1`. -/
lemma ve_geom {x : K⸨X⸩} (hx : Valued.v x ≤ exp (-1)) : HasSum (fun k : ℕ ↦ x ^ k) (1 - x)⁻¹ := by
  have hs : Summable (fun k : ℕ ↦ x ^ k) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [map_pow]
      calc Valued.v x ^ k ≤ exp (-1) ^ k := pow_le_pow_left₀ zero_le hx k
        _ = exp (-(k : ℤ) + 0) := by rw [← exp_nsmul]; simp
  have h1 := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have h2 := hs.hasSum.mul_left x
  have e := h1.unique (by simpa only [pow_succ'] using h2)
  simp only [range_one, sum_singleton, pow_zero] at e
  convert hs.hasSum using 1
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination e

/-- **Lemma P96 (i)** (v115), first relation: `(1 − z)·f(z) = 1 − pz·f(p²z)`. -/
theorem lemmaP96_i_rel {z : K⸨X⸩} (hz : Valued.v z ≤ exp (-1)) :
    (1 - z) * ve_f z = 1 - pp * z * ve_f (pp ^ 2 * z) := by
  have hf := ve_hasSum_f hz
  have hf2 := ve_hasSum_f (ve_v_mul_pp hz 2)
  have h1 := (hasSum_nat_add_iff' 1).mpr hf
  have h2 := (hf.mul_left z).sub (hf2.mul_left (pp * z))
  have e := h1.unique (by
    convert h2 using 1
    funext n
    rw [qPochhammer_succ', mul_pow]
    ring)
  simp only [range_one, sum_singleton, qPochhammer_zero, pow_zero, mul_one] at e
  linear_combination e

lemma ve_summable_prod {f : ℕ × ℕ → K⸨X⸩}
    (h : ∀ p, Valued.v (f p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ))) : Summable f := by
  refine summable_of_valuation_le_exp (fun p ↦ p.1 + p.2) ?_ h
  rw [tendsto_atTop]
  intro D
  have hfin : (Set.Iic D ×ˢ Set.Iic D : Set (ℕ × ℕ)).Finite :=
    (Set.finite_Iic D).prod (Set.finite_Iic D)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hx
  omega

lemma ve_tn2 : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 2) :=
  isTopologicallyNilpotent_of_valuation_le (by rw [v_pp_pow, exp_le_exp]; norm_num)

lemma ve_tn1 : IsTopologicallyNilpotent (pp : K⸨X⸩) :=
  isTopologicallyNilpotent_of_valuation_le (by rw [v_pp])

/-- `1/(x; p²)∞ = Σ_j xʲ/(p²; p²)_j`. -/
lemma ve_inv_euler {x : K⸨X⸩} (hx : Valued.v x ≤ exp (-1)) :
    HasSum (fun j ↦ x ^ j / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) ((x; (pp : K⸨X⸩) ^ 2)_∞)⁻¹ := by
  have hxN := isTopologicallyNilpotent_of_valuation_le hx
  have h := hasSum_bInv_qPochhammerInf x ((pp : K⸨X⸩) ^ 2) hxN ve_tn2
  rw [(isUnit_qPochhammerInf hxN ve_tn2).bInv_eq_inv_unit] at h
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val] at h
  refine h.congr_fun fun n ↦ ?_
  rw [(isUnit_iff_ne_zero.mpr (ve_c2_ne (K := K) n)).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  ring

/-- **Lemma P96 (i)** (v115): `(1 − z)·f(z) = 1 − pz·f(p²z)` and
`f(z) = (p; p²)∞·Σ_{j≥0} pʲ/((p²; p²)_j(1 − zp^{2j}))`.

Scope: formal, `p = X` (`pp`) in `K⸨X⸩`, `z ∈ K⸨X⸩` with `v(z) < 1` (`v(z) ≤ e^{−1}`); the sums
are `X`-adic; `f` is `ve_f`.

[formalises: v115 Lemma P96 (i)] -/
theorem lemmaP96_i {z : K⸨X⸩} (hz : Valued.v z ≤ exp (-1)) :
    (1 - z) * ve_f z = 1 - pp * z * ve_f (pp ^ 2 * z) ∧
      HasSum (fun j : ℕ ↦ ((pp : K⸨X⸩); pp ^ 2)_∞ * ((pp : K⸨X⸩) ^ j /
        ((((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) * (1 - z * pp ^ (2 * j))))) (ve_f z) := by
  refine ⟨lemmaP96_i_rel hz, ?_⟩
  have hp := pp_ne_zero (K := K)
  set S : ℕ × ℕ → K⸨X⸩ := fun x ↦
    z ^ x.1 * (pp : K⸨X⸩) ^ ((2 * x.1 + 1) * x.2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 with hS
  have hs : Summable S := ve_summable_prod fun x ↦ by
    simp only [hS]
    rw [map_div₀, ve_v_c2, div_one, map_mul, map_pow, v_pp_pow]
    calc _ ≤ exp (-1) ^ x.1 * exp (-(((2 * x.1 + 1) * x.2 : ℕ) : ℤ)) := by
          gcongr
      _ ≤ _ := by
        rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]; push_cast; nlinarith
  have hvx : ∀ n : ℕ, Valued.v ((pp : K⸨X⸩) ^ (2 * n + 1)) ≤ exp (-1) := fun n ↦ by
    rw [v_pp_pow, exp_le_exp]; push_cast; omega
  -- summing over `j` first: `(p; p²)ₙ zⁿ = (p; p²)∞·zⁿ/(p^{2n+1}; p²)∞`
  have hA := hs.hasSum.prod_fiberwise fun n ↦
    ((ve_inv_euler (hvx n)).mul_left (z ^ n)).congr_fun fun j ↦ by
      simp only [hS]; rw [← pow_mul]; ring
  -- summing over `n` first: geometric series
  have hsw := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  have hB := hsw.prod_fiberwise fun j ↦
    ((ve_geom (ve_v_mul_pp (K := K) hz (2 * j)) |>.mul_left
      ((pp : K⸨X⸩) ^ j / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j)).congr_fun fun n ↦ by
        simp only [hS, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap,
          Prod.snd_swap]
        rw [mul_pow, ← pow_mul, show (2 * n + 1) * j = 2 * j * n + j by ring, pow_add]
        ring)
  rw [← hA.tsum_eq] at hB
  have hf : ve_f z = ((pp : K⸨X⸩); pp ^ 2)_∞ *
      ∑' n : ℕ, z ^ n * ((pp ^ (2 * n + 1); (pp : K⸨X⸩) ^ 2)_∞)⁻¹ := by
    rw [ve_f, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hu := isUnit_qPochhammerInf (a := (pp : K⸨X⸩) ^ (2 * n + 1))
      (isTopologicallyNilpotent_of_valuation_le (hvx n)) ve_tn2
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf n ve_tn2 (a := (pp : K⸨X⸩)),
      show (pp : K⸨X⸩) * (pp ^ 2) ^ n = pp ^ (2 * n + 1) by ring]
    field_simp [hu.ne_zero]
  rw [hf]
  convert hB.mul_left ((pp : K⸨X⸩); pp ^ 2)_∞ using 1
  funext j
  rw [mul_comm z, div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end MockTheta.V115
