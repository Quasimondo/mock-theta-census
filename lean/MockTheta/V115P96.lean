module

public import MockTheta.Theorem31
public import QSeries.Identities.QGauss
public import MockTheta.ForMathlib.ValuedStrong
public import QSeries.Identities.Theta
import Mathlib.Tactic

/-!
# v115 Lemma P96: the series `f(z) = Σ (p; p²)ₙ zⁿ`, `ℱ̃` and the double sums `G′(ε)`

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

/-! ### (ii): the Rothe sum -/

lemma ve_two_choose_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith

/-- `Σ_{k≤N} (−1)ᵏ p^{k²}·(q^{k+1}; q)_{N−k}/(q; q)_{N−k} = (p; q)_N`, `q = p²`. -/
lemma ve_rothe (N : ℕ) :
    ∑ k ∈ range (N + 1), (-1) ^ k * (pp : K⸨X⸩) ^ (k ^ 2) *
      (((pp : K⸨X⸩) ^ 2) ^ (k + 1); (pp : K⸨X⸩) ^ 2)_(N - k) /
        (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(N - k)) = ((pp : K⸨X⸩); pp ^ 2)_N := by
  rw [qPochhammer_eq_sum_qChoose (a := (pp : K⸨X⸩)) (q := (pp : K⸨X⸩) ^ 2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := by rw [mem_range] at hk; omega
  have h1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩) ^ 2) hkN
  rw [qPochhammer_qq_add_left _ hkN] at h1
  have hk0 := ve_c2_ne (K := K) k
  have hN0 := ve_c2_ne (K := K) (N - k)
  have hc : (((pp : K⸨X⸩) ^ 2) ^ (k + 1); (pp : K⸨X⸩) ^ 2)_(N - k) =
      qChoose ((pp : K⸨X⸩) ^ 2) N k * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(N - k) := by
    apply mul_left_cancel₀ hk0
    linear_combination -h1
  rw [hc, neg_pow, ← pow_mul, mul_div_assoc, mul_div_cancel_right₀ _ hN0]
  have e : (pp : K⸨X⸩) ^ (k ^ 2) = pp ^ k * pp ^ (2 * k.choose 2) := by
    rw [← pow_add, ← ve_two_choose_add k]; ring_nf
  rw [e]
  ring

lemma ve_v_pow_le {u : K⸨X⸩} (hu : Valued.v u ≤ exp (-1)) (m : ℕ) :
    Valued.v (u ^ m) ≤ exp (-(m : ℤ)) := by
  rw [map_pow]
  calc Valued.v u ^ m ≤ exp (-1) ^ m := pow_le_pow_left₀ zero_le hu m
    _ = _ := by rw [← exp_nsmul]; simp

/-- `1/(u; q)_k = Σ_m (q^k; q)_m/(q; q)_m·u^m`, `q = p²` (the q-binomial theorem). -/
lemma ve_qbin_k {u : K⸨X⸩} (hu : Valued.v u ≤ exp (-1)) (k : ℕ) :
    HasSum (fun m ↦ (((pp : K⸨X⸩) ^ 2) ^ k; (pp : K⸨X⸩) ^ 2)_m /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m * u ^ m) ((u; (pp : K⸨X⸩) ^ 2)_k)⁻¹ := by
  have huN := isTopologicallyNilpotent_of_valuation_le hu
  have hv1 : Valued.v (((pp : K⸨X⸩) ^ 2) ^ k) ≤ 1 := by
    rw [← pow_mul, v_pp_pow, ← exp_zero, exp_le_exp]; omega
  have hs : Summable (fun m ↦ (((pp : K⸨X⸩) ^ 2) ^ k; (pp : K⸨X⸩) ^ 2)_m /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m * u ^ m) :=
    LaurentSeries.summable_of_valuation_le 0 fun m ↦ by
      rw [map_mul, map_div₀, ve_v_c2, div_one, add_zero]
      exact (mul_le_of_le_one_left' (valuation_qPochhammer_le hv1 ve_vp2 m)).trans
        (ve_v_pow_le hu m)
  convert hs.hasSum using 1
  have h := qPochhammerInf_div_qPochhammerInf_eq_tsum (a := ((pp : K⸨X⸩) ^ 2) ^ k) huN ve_tn2
  have hu1 := isUnit_qPochhammerInf huN ve_tn2
  have hqk : IsTopologicallyNilpotent (((pp : K⸨X⸩) ^ 2) ^ k * u) :=
    isTopologicallyNilpotent_of_valuation_le (by
      rw [map_mul]; exact (mul_le_of_le_one_left' hv1).trans hu)
  have hu2 := isUnit_qPochhammerInf hqk ve_tn2
  rw [hu1.bInv_eq_inv_unit] at h
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val] at h
  have h' : ∑' m, (((pp : K⸨X⸩) ^ 2) ^ k; (pp : K⸨X⸩) ^ 2)_m /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m * u ^ m =
      ∑' m, (((pp : K⸨X⸩) ^ 2) ^ k; (pp : K⸨X⸩) ^ 2)_m *
        bInv ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m * u ^ m := tsum_congr fun m ↦ by
    rw [(isUnit_iff_ne_zero.mpr (ve_c2_ne (K := K) m)).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]; ring
  rw [h', ← h, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf k ve_tn2 (a := u),
    mul_comm u, mul_inv]
  field_simp [hu2.ne_zero]

/-- `ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k}p^{k(k−1)}/(−p/y; p²)_k` (v114). -/
noncomputable def ve_Ftil (y : K⸨X⸩) : K⸨X⸩ :=
  -(1 - pp) * ∑' k : ℕ, y⁻¹ ^ (k + 1) * (pp : K⸨X⸩) ^ ((k + 1) * k) /
    (-(pp : K⸨X⸩) / y; (pp : K⸨X⸩) ^ 2)_(k + 1)

lemma ve_one_le_of {y : K⸨X⸩} (hy : exp (-1) < Valued.v y) : Valued.v y⁻¹ ≤ 1 := by
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ (not_lt.mp fun h ↦ ?_)
  exact absurd hy (not_lt.mpr (le_exp_neg_one_of_lt_one h))

/-- The core of (ii): `Σ_{k≥1} y^{−k}p^{k(k−1)}/(u; p²)_k = Σ_N y^{−N−1}(−p)^N(p; p²)_N`,
`u = −p/y`. -/
lemma ve_core {y : K⸨X⸩} (hy : exp (-1) < Valued.v y) :
    HasSum (fun N : ℕ ↦ y⁻¹ ^ (N + 1) * (-(pp : K⸨X⸩)) ^ N * ((pp : K⸨X⸩); pp ^ 2)_N)
      (∑' k : ℕ, y⁻¹ ^ (k + 1) * (pp : K⸨X⸩) ^ ((k + 1) * k) /
        (-(pp : K⸨X⸩) / y; (pp : K⸨X⸩) ^ 2)_(k + 1)) := by
  have hw := ve_one_le_of hy
  set w := y⁻¹ with hwd
  have hu : Valued.v (-(pp : K⸨X⸩) / y) ≤ exp (-1) := by
    rw [div_eq_mul_inv, ← hwd, map_mul, Valuation.map_neg, v_pp]
    exact mul_le_of_le_one_right' hw
  set u := -(pp : K⸨X⸩) / y with hud
  have hu' : u = -pp * w := by rw [hud, hwd, div_eq_mul_inv]
  set q : K⸨X⸩ := (pp : K⸨X⸩) ^ 2 with hq
  set f : ℕ × ℕ → K⸨X⸩ := fun x ↦ w ^ (x.1 + 1) * (pp : K⸨X⸩) ^ ((x.1 + 1) * x.1) *
    ((q ^ (x.1 + 1); q)_x.2 / (q; q)_x.2 * u ^ x.2) with hf
  have hv1 : ∀ k, Valued.v (q ^ k) ≤ 1 := fun k ↦ by
    rw [hq, ← pow_mul, v_pp_pow, ← exp_zero, exp_le_exp]; omega
  have hs : Summable f := ve_summable_prod fun x ↦ by
    simp only [hf]
    rw [map_mul, map_mul, map_mul, map_div₀, ve_v_c2, div_one, map_pow, v_pp_pow]
    calc _ ≤ 1 ^ (x.1 + 1) * exp (-(((x.1 + 1) * x.1 : ℕ) : ℤ)) *
          (1 * exp (-(x.2 : ℤ))) := by
          gcongr
          · exact valuation_qPochhammer_le (hv1 _) ve_vp2 _
          · exact ve_v_pow_le hu _
      _ ≤ _ := by
        rw [one_pow, one_mul, one_mul, ← exp_add, exp_le_exp]; push_cast; nlinarith
  have h1 := hs.hasSum.prod_fiberwise fun k ↦ (ve_qbin_k hu (k + 1)).mul_left
    (w ^ (k + 1) * (pp : K⸨X⸩) ^ ((k + 1) * k))
  have h2 := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hs.hasSum).sigma fun N ↦ hasSum_fintype _
  rw [← h1.tsum_eq] at h2
  convert h2 using 1
  · funext N
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (antidiagonal N) f, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← ve_rothe N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    obtain ⟨j, rfl⟩ : ∃ j, N = k + j := ⟨N - k, by omega⟩
    simp only [hf, hu', hq, show k + j - k = j by omega]
    ring_nf
    rw [Even.neg_one_pow ⟨k, by ring⟩]
    ring
  · exact tsum_congr fun k ↦ by rw [div_eq_mul_inv]

/-- Lemma P96 (ii): `ℱ̃(y) = −(1 − p)·y⁻¹·f(−p/y) = (1 − p)·Σ_{n≥1} (−1)ⁿp^{n−1}(p; p²)_{n−1}y^{−n}`
for `|y| > |p|` (the sum written from `n = N + 1`).

Scope: formal, in `K⸨X⸩` with `p = X`; `|y| > |p|` is `v(y) > v(p)`.
[formalises: v115 Lemma P96 (ii)] -/
theorem lemmaP96_ii {y : K⸨X⸩} (hy : exp (-1) < Valued.v y) :
    ve_Ftil y = -(1 - pp) * y⁻¹ * ve_f (-pp / y) ∧
      HasSum (fun N : ℕ ↦ (1 - pp) * (-1) ^ (N + 1) * (pp : K⸨X⸩) ^ N *
        ((pp : K⸨X⸩); pp ^ 2)_N * y⁻¹ ^ (N + 1)) (ve_Ftil y) := by
  have hc := ve_core hy
  have hu : Valued.v (-(pp : K⸨X⸩) / y) ≤ exp (-1) := by
    rw [div_eq_mul_inv, map_mul, Valuation.map_neg, v_pp]
    exact mul_le_of_le_one_right' (ve_one_le_of hy)
  have h2 : HasSum (fun N : ℕ ↦ (1 - pp) * (-1) ^ (N + 1) * (pp : K⸨X⸩) ^ N *
      ((pp : K⸨X⸩); pp ^ 2)_N * y⁻¹ ^ (N + 1)) (ve_Ftil y) := by
    change HasSum _ (-(1 - pp) * _)
    convert hc.mul_left (-(1 - pp)) using 1
    funext N; ring
  refine ⟨h2.unique ?_, h2⟩
  convert (ve_hasSum_f hu).mul_left (-(1 - pp) * y⁻¹) using 1
  funext N; rw [div_eq_mul_inv]; ring

/-- `w_s = p^{s(s+1)/2}/(p²; p²)_s`. -/
noncomputable def ve_w (s : ℕ) : K⸨X⸩ := (pp : K⸨X⸩) ^ (s * (s + 1) / 2) / ((pp ^ 2; pp ^ 2)_s)

/-- `G′(ε) = Σ_s w_s·ℱ̃(εp^{−s})` (v114). -/
noncomputable def ve_G' (ε : K⸨X⸩) : K⸨X⸩ := ∑' s : ℕ, ve_w s * ve_Ftil (ε * ((pp : K⸨X⸩) ^ s)⁻¹)

/-- `ω₀(Y) = Σ_s p^{s(s+1)/2}Y^s/(p²; p²)_s`. -/
noncomputable def ve_ω (Y : K⸨X⸩) : K⸨X⸩ :=
  ∑' s : ℕ, (pp : K⸨X⸩) ^ (s * (s + 1) / 2) * Y ^ s / ((pp ^ 2; pp ^ 2)_s)

/-- `a_n = ω₀(p^{n+1})`. -/
noncomputable def ve_an (n : ℕ) : K⸨X⸩ := ve_ω ((pp : K⸨X⸩) ^ (n + 1))

lemma ve_eps {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 ∧ Valued.v ε = 1 := by
  rcases hε with rfl | rfl <;> simp

lemma ve_ys {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    exp (-1) < Valued.v (ε * ((pp : K⸨X⸩) ^ s)⁻¹) ∧
      (ε * ((pp : K⸨X⸩) ^ s)⁻¹)⁻¹ = ε * pp ^ s := by
  obtain ⟨h1, h2⟩ := ve_eps hε
  have hε0 : ε ≠ 0 := by rintro rfl; simp at h2
  refine ⟨?_, ?_⟩
  · rw [map_mul, h2, one_mul, map_inv₀, v_pp_pow, ← exp_neg, exp_lt_exp]; omega
  · rw [mul_inv, inv_inv, ← one_div ε, ← h1, mul_div_cancel_right₀ _ hε0]

lemma ve_tri3 (s : ℕ) : s * (s + 3) / 2 = s * (s + 1) / 2 + s := by
  rw [show s * (s + 3) = s * (s + 1) + s * 2 by ring, Nat.add_mul_div_right _ _ two_pos]

lemma ve_le_tri3 (s : ℕ) : s ≤ s * (s + 3) / 2 := by rw [ve_tri3]; omega

lemma ve_v_one_sub : Valued.v (1 - (pp : K⸨X⸩)) = 1 := by
  simpa using v_one_sub (K := K) (k := 1) one_pos

lemma ve_v_one_add {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) {k : ℕ} (hk : 0 < k) :
    Valued.v (1 + ε * (pp : K⸨X⸩) ^ k) = 1 := by
  rcases hε with rfl | rfl
  · rw [one_mul]
    refine (Valuation.map_add_eq_of_lt_left _ ?_).trans (map_one _)
    rw [v_pp_pow, map_one, ← exp_zero, exp_lt_exp]; omega
  · rw [neg_one_mul, ← sub_eq_add_neg]; exact v_one_sub hk

/-- Lemma P96 (iii): `G′(ε) = (1 − p)·Σ_{n,s≥0} (−ε)^{n+1}p^{n+sn+s(s+3)/2}(p; p²)_n/(p²; p²)_s`.

Scope: formal, in `K⸨X⸩` with `p = X`, `ε = ±1`. [formalises: v115 Lemma P96 (iii)] -/
theorem lemmaP96_iii {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    HasSum (fun x : ℕ × ℕ ↦ (1 - pp) * (-ε) ^ (x.1 + 1) *
      (pp : K⸨X⸩) ^ (x.1 + x.2 * x.1 + x.2 * (x.2 + 3) / 2) * ((pp : K⸨X⸩); pp ^ 2)_x.1 /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2) (ve_G' ε) := by
  obtain ⟨-, hεv⟩ := ve_eps hε
  set T : ℕ × ℕ → K⸨X⸩ := fun x ↦ (1 - pp) * (-ε) ^ (x.1 + 1) *
      (pp : K⸨X⸩) ^ (x.1 + x.2 * x.1 + x.2 * (x.2 + 3) / 2) * ((pp : K⸨X⸩); pp ^ 2)_x.1 /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 with hT
  have hs : Summable T := ve_summable_prod fun x ↦ by
    simp only [hT]
    rw [map_div₀, ve_v_c2, div_one, map_mul, map_mul, map_mul, ve_v_c, map_pow,
      Valuation.map_neg, hεv, one_pow, ve_v_one_sub]
    simp only [one_mul, mul_one]
    rw [v_pp_pow, exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    have := ve_le_tri3 x.2
    omega
  have hsw := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  have hB := hsw.prod_fiberwise fun s ↦
    ((lemmaP96_ii (ve_ys hε s).1).2.mul_left (ve_w s)).congr_fun fun n ↦ by
      simp only [hT, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [(ve_ys hε s).2, ve_w, ve_tri3, mul_pow, ← pow_mul]
      ring
  rw [ve_G', hB.tsum_eq]
  exact hs.hasSum

/-- Lemma P96 (v): `G′(ε) = −ε(1 − p)(p; p²)∞·Σ_{s,j≥0} p^{s(s+3)/2+j}/((p²; p²)_s(p²; p²)_j
(1 + εp^{s+2j+1}))`.

Scope: formal, in `K⸨X⸩` with `p = X`, `ε = ±1`. [formalises: v115 Lemma P96 (v)] -/
theorem lemmaP96_v {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    HasSum (fun x : ℕ × ℕ ↦ -ε * (1 - pp) * ((pp : K⸨X⸩); pp ^ 2)_∞ *
      ((pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + x.2) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.1 *
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 * (1 + ε * pp ^ (x.1 + 2 * x.2 + 1))))) (ve_G' ε) := by
  obtain ⟨-, hεv⟩ := ve_eps hε
  set g : ℕ × ℕ → K⸨X⸩ := fun x ↦ -ε * (1 - pp) *
      ((pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + x.2) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.1 *
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 * (1 + ε * pp ^ (x.1 + 2 * x.2 + 1)))) with hg
  have hgs : Summable g := ve_summable_prod fun x ↦ by
    simp only [hg]
    rw [map_mul, map_mul, map_div₀, map_mul, map_mul, ve_v_c2, ve_v_c2,
      ve_v_one_add hε (by omega), Valuation.map_neg, hεv, ve_v_one_sub, v_pp_pow]
    simp only [one_mul, mul_one, div_one]
    rw [exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    have := ve_le_tri3 x.1
    omega
  have hs := hgs.mul_left ((pp : K⸨X⸩); pp ^ 2)_∞
  have hz : ∀ s : ℕ, Valued.v (-ε * (pp : K⸨X⸩) ^ (s + 1)) ≤ exp (-1) := fun s ↦ by
    rw [map_mul, Valuation.map_neg, hεv, one_mul, v_pp_pow, exp_le_exp]; omega
  have hrow : ∀ s : ℕ, ve_w s * ve_Ftil (ε * ((pp : K⸨X⸩) ^ s)⁻¹) =
      ve_w s * (-(1 - pp) * (ε * pp ^ s)) * ve_f (-ε * pp ^ (s + 1)) := fun s ↦ by
    have h1 := (lemmaP96_ii (ve_ys hε s).1).1
    have hz' : -(pp : K⸨X⸩) / (ε * (pp ^ s)⁻¹) = -ε * pp ^ (s + 1) := by
      rw [div_eq_mul_inv, (ve_ys hε s).2]; ring
    rw [hz', (ve_ys hε s).2] at h1
    rw [h1]; ring
  have hB := hs.hasSum.prod_fiberwise fun s ↦ by
    refine (((lemmaP96_i (hz s)).2.mul_left (ve_w s * (-(1 - pp) * (ε * pp ^ s)))).congr_fun
      fun j ↦ ?_)
    simp only [hg]
    have e : (1 : K⸨X⸩) - -ε * pp ^ (s + 1) * pp ^ (2 * j) = 1 + ε * pp ^ (s + 2 * j + 1) := by
      ring
    rw [e, ve_w, ve_tri3, pow_add, pow_add]
    generalize (1 : K⸨X⸩) + ε * pp ^ (s + 2 * j + 1) = D
    ring
  rw [ve_G', tsum_congr hrow, hB.tsum_eq]
  exact hs.hasSum.congr_fun fun x ↦ by simp only [hg]; ring

/-! ### (iv): the values `a_n = ω₀(p^{n+1})` -/

/-- The terms of `ω₀(Y)`. -/
noncomputable def ve_ωt (Y : K⸨X⸩) (s : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (s * (s + 1) / 2) * Y ^ s / ((pp ^ 2; pp ^ 2)_s)

lemma ve_le_tri (s : ℕ) : s ≤ s * (s + 1) / 2 := by
  rcases s with _ | s
  · simp
  · exact (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)

lemma ve_tri_succ (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

lemma ve_hasSum_ω {Y : K⸨X⸩} (hY : Valued.v Y ≤ 1) : HasSum (ve_ωt Y) (ve_ω Y) :=
  (LaurentSeries.summable_of_valuation_le 0 fun s ↦ by
    rw [ve_ωt, map_div₀, ve_v_c2, div_one, map_mul, v_pp_pow, map_pow, add_zero]
    calc _ ≤ exp (-((s * (s + 1) / 2 : ℕ) : ℤ)) * 1 := by gcongr; exact pow_le_one₀ zero_le hY
      _ ≤ _ := by
        rw [mul_one, exp_le_exp, neg_le_neg_iff, Nat.cast_le]; exact ve_le_tri s).hasSum

/-- `ω₀(Y) = ω₀(Yp²) + pY·ω₀(Yp)`. -/
lemma ve_ω_rec {Y : K⸨X⸩} (hY : Valued.v Y ≤ 1) :
    ve_ω Y = ve_ω (Y * pp ^ 2) + pp * Y * ve_ω (Y * pp) := by
  have h1 : Valued.v (Y * (pp : K⸨X⸩) ^ 2) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hY ve_vp2
  have h2 : Valued.v (Y * (pp : K⸨X⸩)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hY ve_vp.le
  have hd := (ve_hasSum_ω hY).sub (ve_hasSum_ω h1)
  rw [← hasSum_nat_add_iff' 1] at hd
  have he := (ve_hasSum_ω h2).mul_left (pp * Y)
  have e : ∀ k : ℕ, ve_ωt Y (k + 1) - ve_ωt (Y * pp ^ 2) (k + 1) =
      pp * Y * ve_ωt (Y * pp) k := fun k ↦ by
    have hne : (1 : K⸨X⸩) - pp ^ 2 * (pp ^ 2) ^ k ≠ 0 := by
      intro h
      have := v_one_sub (K := K) (k := 2 * k + 2) (by omega)
      rw [show (pp : K⸨X⸩) ^ (2 * k + 2) = pp ^ 2 * (pp ^ 2) ^ k by ring, h, map_zero] at this
      exact zero_ne_one this
    have hc := ve_c2_ne (K := K) k
    rw [ve_ωt, ve_ωt, ve_ωt, ve_tri_succ, qPochhammer_succ', pow_add]
    field_simp
    ring
  have h0 : ve_ωt Y 0 - ve_ωt (Y * pp ^ 2) 0 = 0 := by simp [ve_ωt]
  simp only [Finset.sum_range_one, h0, sub_zero] at hd
  have := hd.unique (he.congr_fun fun k ↦ e k)
  linear_combination this

lemma ve_v_ppn (n : ℕ) : Valued.v ((pp : K⸨X⸩) ^ n) ≤ 1 := by
  rw [v_pp_pow, ← exp_zero, exp_le_exp]; omega

/-- Lemma P96 (iv): `G′(ε) = (1 − p)·Σ_n (−ε)^{n+1}pⁿ(p; p²)_n·a_n` with `a_n = ω₀(p^{n+1})`,
`a_n = a_{n+2} + p^{n+2}a_{n+1}` and `a_n → 1`.

Scope: formal, in `K⸨X⸩` with `p = X`, `ε = ±1`; `a_n → 1` in the `X`-adic topology.
[formalises: v115 Lemma P96 (iv)] -/
theorem lemmaP96_iv {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    HasSum (fun n : ℕ ↦ (1 - pp) * (-ε) ^ (n + 1) * (pp : K⸨X⸩) ^ n *
        ((pp : K⸨X⸩); pp ^ 2)_n * ve_an n) (ve_G' ε) ∧
      (∀ n : ℕ, ve_an (K := K) n = ve_an (n + 2) + pp ^ (n + 2) * ve_an (n + 1)) ∧
      Tendsto (ve_an (K := K)) atTop (nhds 1) := by
  refine ⟨?_, fun n ↦ ?_, ?_⟩
  · have h3 := lemmaP96_iii hε
    have hB := h3.summable.hasSum.prod_fiberwise fun n ↦
      ((ve_hasSum_ω (ve_v_ppn (K := K) (n + 1))).mul_left ((1 - pp) * (-ε) ^ (n + 1) *
        (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n)).congr_fun fun s ↦ by
          simp only
          rw [ve_ωt, ve_tri3, ← pow_mul]
          ring
    rwa [h3.tsum_eq] at hB
  · rw [ve_an, ve_ω_rec (ve_v_ppn _), ve_an, ve_an, ← pow_add, ← pow_succ, ← pow_succ', add_assoc]
  · rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop D.toNat] with n hn
    have h := ve_hasSum_ω (ve_v_ppn (K := K) (n + 1))
    rw [← hasSum_nat_add_iff' 1] at h
    simp only [Finset.sum_range_one, ve_ωt, pow_zero, Nat.zero_mul, Nat.zero_div, mul_one,
      qPochhammer_zero, div_one] at h
    refine (LaurentSeries.valuation_le_of_hasSum h (-(n + 1 : ℤ)) fun k ↦ ?_).trans
      (exp_le_exp.mpr (by omega))
    rw [map_div₀, ve_v_c2, div_one, map_mul, v_pp_pow, ← pow_mul, v_pp_pow, ← exp_add,
      exp_le_exp]
    have : n + 1 ≤ (k + 1) * (k + 1 + 1) / 2 + (n + 1) * (k + 1) :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
    rw [← neg_add, neg_le_neg_iff]; exact_mod_cast this

/-- Lemma P96, all of (i)–(v).

Scope: formal, in `K⸨X⸩` with `p = X`: `|z| < 1` is `v(z) ≤ v(p)`, `|y| > |p|` is
`v(y) > v(p)`, `ε = ±1`. [formalises: v115 Lemma P96] -/
theorem lemmaP96 :
    (∀ z : K⸨X⸩, Valued.v z ≤ exp (-1) →
      (1 - z) * ve_f z = 1 - pp * z * ve_f (pp ^ 2 * z) ∧
      HasSum (fun j : ℕ ↦ ((pp : K⸨X⸩); pp ^ 2)_∞ * ((pp : K⸨X⸩) ^ j /
        ((((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) * (1 - z * pp ^ (2 * j))))) (ve_f z)) ∧
    (∀ y : K⸨X⸩, exp (-1) < Valued.v y →
      ve_Ftil y = -(1 - pp) * y⁻¹ * ve_f (-pp / y) ∧
      HasSum (fun N : ℕ ↦ (1 - pp) * (-1) ^ (N + 1) * (pp : K⸨X⸩) ^ N *
        ((pp : K⸨X⸩); pp ^ 2)_N * y⁻¹ ^ (N + 1)) (ve_Ftil y)) ∧
    (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 →
      HasSum (fun x : ℕ × ℕ ↦ (1 - pp) * (-ε) ^ (x.1 + 1) *
        (pp : K⸨X⸩) ^ (x.1 + x.2 * x.1 + x.2 * (x.2 + 3) / 2) * ((pp : K⸨X⸩); pp ^ 2)_x.1 /
          ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2) (ve_G' ε) ∧
      (HasSum (fun n : ℕ ↦ (1 - pp) * (-ε) ^ (n + 1) * (pp : K⸨X⸩) ^ n *
          ((pp : K⸨X⸩); pp ^ 2)_n * ve_an n) (ve_G' ε) ∧
        (∀ n : ℕ, ve_an (K := K) n = ve_an (n + 2) + pp ^ (n + 2) * ve_an (n + 1)) ∧
        Tendsto (ve_an (K := K)) atTop (nhds 1)) ∧
      HasSum (fun x : ℕ × ℕ ↦ -ε * (1 - pp) * ((pp : K⸨X⸩); pp ^ 2)_∞ *
        ((pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + x.2) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.1 *
          ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 * (1 + ε * pp ^ (x.1 + 2 * x.2 + 1))))) (ve_G' ε)) :=
  ⟨fun _ hz ↦ lemmaP96_i hz, fun _ hy ↦ lemmaP96_ii hy,
    fun _ hε ↦ ⟨lemmaP96_iii hε, lemmaP96_iv hε, lemmaP96_v hε⟩⟩

end MockTheta.V115
