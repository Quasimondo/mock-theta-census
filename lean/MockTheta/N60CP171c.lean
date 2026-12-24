module

public import MockTheta.N60CP171
public import QSeries.Analytic.OddRootLogDeriv
public import QSeries.Analytic.RadialBlocks
import Mathlib.Tactic

/-!
# v177 Lemma P171 (c): `P_r(k) = (−ζ; ζ)_r·2^k·(1 + O(t))`

`ζ` primitive of odd order `N`, `q = ζe^{−t}`, `z = e^{−Ntk}`, `t' = N²t`. As in the text,
`P_r(k) = (−q; q)_r·Π_{i>r}(1 + q^i)/(1 + zq^i)` and the logarithm of the second product is
`L = −Σ_{i>r} Log(1 + (z − 1)a_i)`, `a_i = q^i/(1 + q^i)`, so that
`L = −(z − 1)·Σ_{i>r} a_i + O(t)`. The sum `Σ_{i≥1} a_i` is taken in blocks of `N`: replacing
`e^{−ti}` in a block by its first value costs `O(1)` in total (all `|1 + q^i| ≥ δ`, `n60c_gap`),
and a full block is `Σ_{c<N} xζ^c/(1 + xζ^c) = N·x^N/(1 + x^N)`
(`QSeries.Analytic.sum_mul_div_one_add_mul_pow`, instead of the integrals
`∫ ζ^c e^{−x}/(1 + ζ^c e^{−x})dx = Log(1 + ζ^c)` of the text), so that
`Σ_{i≥1} a_i = N·Σ_{m≥0} 1/(e^{t'm+tN} + 1) + O(1) = log 2/(Nt) + O(1)` (`n60c_tsum_a_bounds`).
-/

@[expose] public section

open Complex Set Filter Finset Topology
open scoped Real

noncomputable section

namespace MockTheta.N60

open QSeries.Analytic MockTheta.N57

lemma n60c_K_zero : n60c_K 0 = 0 := by simp [n60c_K]

lemma n60c_delta_le_one (N : ℕ) : n60c_delta N 0 ≤ 1 := by
  rw [n60c_delta, n60c_K_zero, neg_zero, Real.exp_zero]
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

/-- `|1 + yζ^j| ≥ δ₀` for `y ≥ 0`. -/
lemma n60c_gap0 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {y : ℝ} (hy : 0 ≤ y)
    (j : ℕ) : n60c_delta N 0 ≤ ‖1 + (y : ℂ) * ζ ^ j‖ := by
  have := n60c_gap hN hζ Real.pi_pos (ϑ := 0) (by simp) hy j
  simpa using this

/-- `a_{i+1} = 1 − 1/(1 + q^{i+1}) = q^{i+1}/(1 + q^{i+1})`. -/
def n60c_gq (ζ : ℂ) (t : ℝ) (i : ℕ) : ℂ := 1 - 1 / (1 + (ζ * (Real.exp (-t) : ℂ)) ^ (i + 1))

lemma n60c_one_add_q_succ (ζ : ℂ) (t : ℝ) (i : ℕ) :
    1 + (ζ * (Real.exp (-t) : ℂ)) ^ (i + 1) = n60c_fA 1 t 0 ζ 1 i := by
  rw [n60c_fA, n60c_q_pow]; simp only [one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one]; push_cast; ring_nf

lemma n60c_gapA {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (i : ℕ) :
    n60c_delta N 0 ≤ ‖n60c_fA 1 t 0 ζ 1 i‖ :=
  n60c_gap hN hζ Real.pi_pos (ϑ := 0) (by simp) (by positivity) _

lemma n60c_gapA0 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (m c : ℕ) :
    n60c_delta N 0 ≤ ‖n60c_fA0 N 1 t 0 ζ 1 m c‖ :=
  n60c_gap hN hζ Real.pi_pos (ϑ := 0) (by simp) (by positivity) _

lemma n60c_ne_of_gap {N : ℕ} {z : ℂ} (h : n60c_delta N 0 ≤ ‖z‖) : z ≠ 0 := fun h0 ↦ by
  rw [h0, norm_zero] at h; linarith [n60c_delta_pos N 0]

lemma n60c_norm_gq_le {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (i : ℕ) : ‖n60c_gq ζ t i‖ ≤ Real.exp (-(t * (i + 1))) / n60c_delta N 0 := by
  have hN0 := hN.pos
  have hd := n60c_delta_pos N 0
  have hg := n60c_gapA hN hζ t i
  rw [← n60c_one_add_q_succ] at hg
  have hne := n60c_ne_of_gap hg
  have e : n60c_gq ζ t i = (ζ * (Real.exp (-t) : ℂ)) ^ (i + 1) /
      (1 + (ζ * (Real.exp (-t) : ℂ)) ^ (i + 1)) := by
    rw [n60c_gq]; field_simp; ring
  rw [e, norm_div, div_le_div_iff₀ (lt_of_lt_of_le hd hg) hd]
  have hq : ‖(ζ * (Real.exp (-t) : ℂ)) ^ (i + 1)‖ = Real.exp (-(t * (i + 1))) := by
    rw [n60c_q_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_pow, hζ.norm'_eq_one hN0.ne', one_pow, mul_one]
    push_cast; ring_nf
  rw [hq]
  exact mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le

/-- One block: `|Σ_{c<N} a_{1+Nm+c} − N/(e^{t'm+tN} + 1)| ≤ N²tρ^m/δ₀²`. -/
lemma n60c_block_sum_one {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) (m : ℕ) :
    ‖∑ c ∈ range N, n60c_gq ζ t (N * m + c) - ((N * n60c_a (N ^ 2 * t * m + t * N) : ℝ) : ℂ)‖ ≤
      N ^ 2 * 1 * t * Real.exp (-(t * N)) ^ m / n60c_delta N 0 ^ 2 := by
  have hN0 := hN.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0.ne'
  set δ := n60c_delta N 0
  have hδ := n60c_delta_pos N 0
  -- the block identity
  set y := Real.exp (-(t * ((1 : ℕ) + N * m)))
  set x : ℂ := (y : ℂ) * cexp (((0 : ℝ) : ℂ) * I) * ζ ^ (1 + N * m)
  have hfx : ∀ c, n60c_fA0 N 1 t 0 ζ 1 m c = 1 + x * ζ ^ c := fun c ↦ by
    rw [n60c_fA0, ← add_assoc, pow_add (n := c)]; simp only [one_mul, x, y]; ring
  have hx : ∀ l : ℕ, 1 + x * ζ ^ l ≠ 0 := fun l ↦ by
    rw [← hfx]; exact n60c_ne_of_gap (n60c_gapA0 hN hζ t m l)
  have hid := sum_mul_div_one_add_mul_pow hζ hN hx
  have hxN : x ^ N = ((Real.exp (-(N ^ 2 * t * m + t * N)) : ℝ) : ℂ) := by
    simp only [x, y]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (1 + N * m) N, pow_mul, hζ.pow_eq_one, one_pow,
      mul_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, mul_one,
      ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hB : ∑ c ∈ range N, (1 - 1 / n60c_fA0 N 1 t 0 ζ 1 m c) =
      ((N * n60c_a (N ^ 2 * t * m + t * N) : ℝ) : ℂ) := by
    have e : ∀ c ∈ range N, 1 - 1 / n60c_fA0 N 1 t 0 ζ 1 m c = x * ζ ^ c / (1 + x * ζ ^ c) :=
      fun c _ ↦ by rw [hfx]; have := hx c; field_simp; ring
    rw [Finset.sum_congr rfl e, hid, hxN, n60c_a]
    have h1 := Real.exp_pos (N ^ 2 * t * m + t * N)
    rw [Real.exp_neg]
    push_cast
    have h2 : (Real.exp (N ^ 2 * t * m + t * N) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have h3 : (Real.exp (N ^ 2 * t * m + t * N) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by linarith : Real.exp (N ^ 2 * t * m + t * N) + 1 ≠ 0)
    field_simp
  rw [← hB, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c ∈ range N, ‖n60c_gq ζ t (N * m + c) - (1 - 1 / n60c_fA0 N 1 t 0 ζ 1 m c)‖ ≤
      t * N * Real.exp (-(t * N)) ^ m / δ ^ 2 := by
    intro c hc
    have gA := n60c_gapA hN hζ t (N * m + c)
    have gB := n60c_gapA0 hN hζ t m c
    have hA0 := n60c_ne_of_gap gA
    have hB0 := n60c_ne_of_gap gB
    have e : n60c_gq ζ t (N * m + c) - (1 - 1 / n60c_fA0 N 1 t 0 ζ 1 m c) =
        (n60c_fA 1 t 0 ζ 1 (N * m + c) - n60c_fA0 N 1 t 0 ζ 1 m c) /
          (n60c_fA 1 t 0 ζ 1 (N * m + c) * n60c_fA0 N 1 t 0 ζ 1 m c) := by
      rw [n60c_gq, n60c_one_add_q_succ]; field_simp; ring
    have hd := n60c_diff_le hζ1 zero_le_one ht 0 N 1 m c (mem_range.1 hc).le
    have e2 : n60c_fA 1 t 0 ζ 1 (N * m + c) - n60c_fA0 N 1 t 0 ζ 1 m c =
        ((((1 * Real.exp (-(t * ((1 : ℕ) + ((N * m + c : ℕ) : ℝ))))) : ℝ) : ℂ) *
          cexp (((0 : ℝ) : ℂ) * I) * ζ ^ (1 + (N * m + c))) -
        ((((1 * Real.exp (-(t * ((1 : ℕ) + N * m)))) : ℝ) : ℂ) * cexp (((0 : ℝ) : ℂ) * I) *
          ζ ^ (1 + (N * m + c))) := by
      rw [n60c_fA, n60c_fA0]; ring
    rw [e, norm_div, norm_mul, e2]
    have hp : δ ^ 2 ≤ ‖n60c_fA 1 t 0 ζ 1 (N * m + c)‖ * ‖n60c_fA0 N 1 t 0 ζ 1 m c‖ := by
      rw [sq]; exact mul_le_mul gA gB hδ.le (norm_nonneg _)
    calc _ ≤ (1 * t * N * Real.exp (-(t * N)) ^ m) / δ ^ 2 :=
          div_le_div₀ (by positivity) hd (by positivity) hp
      _ = _ := by ring
  calc _ ≤ ∑ c ∈ range N, t * N * Real.exp (-(t * N)) ^ m / δ ^ 2 := Finset.sum_le_sum hterm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma n60c_summable_gq {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) : Summable (n60c_gq ζ t) := by
  have hg : Summable fun i : ℕ ↦ Real.exp (-t) ^ (i + 1) / n60c_delta N 0 := by
    simp_rw [pow_succ, div_eq_mul_inv]
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
      ((Real.exp_lt_exp.2 (by linarith : -t < 0)).trans_eq Real.exp_zero)).mul_right _).mul_right _
  refine Summable.of_norm_bounded hg fun i ↦ ?_
  rw [← n60c_exp_pow]; exact n60c_norm_gq_le hN hζ i

lemma n60c_summable_a2 {N : ℕ} (hN0 : 0 < N) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦ n60c_a (N ^ 2 * t * m + t * N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hpos : -((N : ℝ) ^ 2 * t) < 0 := by
    have : 0 < (N : ℝ) ^ 2 * t := by positivity
    linarith
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-(N ^ 2 * t))).le
    ((Real.exp_lt_exp.2 hpos).trans_eq Real.exp_zero)
  refine Summable.of_nonneg_of_le (fun m ↦ n60c_a_nonneg _) (fun m ↦ ?_) hg
  refine (n60c_a_le_exp _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

/-- `log 2/t′ − ½ ≤ Σ_{m≥0} 1/(e^{t′m+tN} + 1) ≤ log 2/t′ + ½`, `t′ = N²t`. -/
lemma n60c_R_bounds {N : ℕ} (hN0 : 0 < N) {t : ℝ} (ht : 0 < t) :
    Real.log 2 / (N ^ 2 * t) - 1 / 2 ≤ ∑' m : ℕ, n60c_a (N ^ 2 * t * m + t * N) ∧
      ∑' m : ℕ, n60c_a (N ^ 2 * t * m + t * N) ≤ Real.log 2 / (N ^ 2 * t) + 1 / 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have ht' : 0 < (N : ℝ) ^ 2 * t := by positivity
  obtain ⟨b1, b2⟩ := n60c_tsum_a_bounds ht'
  have hs1 := n60c_summable_a ht'
  have hs2 := n60c_summable_a2 hN0 ht
  have hNt : t * N ≤ N ^ 2 * t := by nlinarith
  constructor
  · have h : ∑' i : ℕ, n60c_a (N ^ 2 * t * (i + 1)) ≤ ∑' m : ℕ, n60c_a (N ^ 2 * t * m + t * N) :=
      hs1.tsum_le_tsum (fun m ↦ n60c_a_antitone (by nlinarith)) hs2
    have : Real.log 2 / (N ^ 2 * t) - 1 / 2 ≤ ∑' i : ℕ, n60c_a (N ^ 2 * t * (i + 1)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ ht']; nlinarith
    linarith
  · rw [hs2.tsum_eq_zero_add]
    have h0 := n60c_a_le_half (show 0 ≤ (N : ℝ) ^ 2 * t * ((0 : ℕ) : ℝ) + t * N by
      simp only [CharP.cast_eq_zero, mul_zero, zero_add]; positivity)
    have h : ∑' m : ℕ, n60c_a (N ^ 2 * t * ((m + 1 : ℕ) : ℝ) + t * N) ≤
        ∑' i : ℕ, n60c_a (N ^ 2 * t * (i + 1)) :=
      ((summable_nat_add_iff 1).2 hs2).tsum_le_tsum (fun m ↦ n60c_a_antitone (by
        push_cast; nlinarith)) hs1
    have : ∑' i : ℕ, n60c_a (N ^ 2 * t * (i + 1)) ≤ Real.log 2 / (N ^ 2 * t) := by
      rw [le_div_iff₀ ht']; linarith
    linarith

lemma n60c_sum_blocks (f : ℕ → ℂ) (N M : ℕ) :
    ∑ i ∈ range (N * M), f i = ∑ m ∈ range M, ∑ c ∈ range N, f (N * m + c) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- `|Σ_{i≥1} a_i − N·Σ_m 1/(e^{t′m+tN} + 1)| ≤ N(1 + tN)/δ₀²`. -/
lemma n60c_Binf_bound {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) :
    ‖∑' i, n60c_gq ζ t i - ((N * ∑' m : ℕ, n60c_a (N ^ 2 * t * m + t * N) : ℝ) : ℂ)‖ ≤
      1 * N * (1 + t * N) / n60c_delta N 0 ^ 2 := by
  have hN0 := hN.pos
  have hfin : ∀ M : ℕ, ‖∑ i ∈ range (N * M), n60c_gq ζ t i -
      ((N * ∑ m ∈ range M, n60c_a (N ^ 2 * t * m + t * N) : ℝ) : ℂ)‖ ≤
      1 * N * (1 + t * N) / n60c_delta N 0 ^ 2 := by
    intro M
    rw [n60c_sum_blocks, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (n60c_geom_bound hN0 zero_le_one ht (pow_pos (n60c_delta_pos N 0) 2) M)
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have := n60c_block_sum_one hN hζ ht m
    push_cast at this
    exact this
  have hlim1 := ((n60c_summable_gq hN hζ ht).hasSum.tendsto_sum_nat).comp
    (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ N * M from Nat.le_mul_of_pos_left M hN0)
      tendsto_id)
  have hlim2 := ((n60c_summable_a2 hN0 ht).hasSum.tendsto_sum_nat.const_mul (N : ℝ))
  have hlim3 := (Complex.continuous_ofReal.tendsto _).comp hlim2
  exact le_of_tendsto' ((hlim1.sub hlim3).norm) fun M ↦ hfin M

/-- `‖Σ_{i>r} a_i − log 2/(Nt)‖ ≤ C_A` for `0 < t ≤ 1`. -/
lemma n60c_A_bound {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (r : ℕ) :
    ‖∑' i, n60c_gq ζ t (i + r) - ((Real.log 2 / (N * t) : ℝ) : ℂ)‖ ≤
      N * (1 + N) / n60c_delta N 0 ^ 2 + N / 2 + r / n60c_delta N 0 := by
  have hN0 := hN.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set δ := n60c_delta N 0
  have hδ := n60c_delta_pos N 0
  have hs := n60c_summable_gq hN hζ ht
  have hsplit := hs.sum_add_tsum_nat_add r
  have hB := n60c_Binf_bound hN hζ ht
  obtain ⟨R1, R2⟩ := n60c_R_bounds hN0 ht
  set R := ∑' m : ℕ, n60c_a (N ^ 2 * t * m + t * N)
  have hR : ‖((N * R : ℝ) : ℂ) - ((Real.log 2 / (N * t) : ℝ) : ℂ)‖ ≤ N / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have e : Real.log 2 / (N * t) = N * (Real.log 2 / (N ^ 2 * t)) := by field_simp
    rw [e]
    constructor <;> nlinarith
  have hfirst : ‖∑ i ∈ range r, n60c_gq ζ t i‖ ≤ r / δ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range r, ‖n60c_gq ζ t i‖ ≤ ∑ _i ∈ range r, 1 / δ := by
          refine Finset.sum_le_sum fun i _ ↦ (n60c_norm_gq_le hN hζ i).trans ?_
          gcongr
          exact Real.exp_le_one_iff.2 (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); nlinarith)
      _ = r / δ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hB' : 1 * N * (1 + t * N) / δ ^ 2 ≤ N * (1 + N) / δ ^ 2 := by
    have : t * N ≤ N := by nlinarith
    gcongr; linarith
  have e : ∑' i, n60c_gq ζ t (i + r) - ((Real.log 2 / (N * t) : ℝ) : ℂ) =
      (∑' i, n60c_gq ζ t i - ((N * R : ℝ) : ℂ)) +
        (((N * R : ℝ) : ℂ) - ((Real.log 2 / (N * t) : ℝ) : ℂ)) - ∑ i ∈ range r, n60c_gq ζ t i := by
    rw [← hsplit]; ring
  rw [e]
  have h1 := norm_sub_le ((∑' i, n60c_gq ζ t i - ((N * R : ℝ) : ℂ)) +
        (((N * R : ℝ) : ℂ) - ((Real.log 2 / (N * t) : ℝ) : ℂ))) (∑ i ∈ range r, n60c_gq ζ t i)
  have h2 := norm_add_le (∑' i, n60c_gq ζ t i - ((N * R : ℝ) : ℂ))
        (((N * R : ℝ) : ℂ) - ((Real.log 2 / (N * t) : ℝ) : ℂ))
  linarith

/-- The constant `C_A`. -/
def n60c_CA (N r : ℕ) : ℝ := N * (1 + N) / n60c_delta N 0 ^ 2 + N / 2 + r / n60c_delta N 0

/-- The constant `C_L`. -/
def n60c_CL (N r : ℕ) (S : ℝ) : ℝ :=
  2 * N * S * n60c_CA N r + N * S ^ 2 + 2 * N ^ 2 * S ^ 2 / n60c_delta N 0 ^ 2

/-- The logarithm: for `‖k‖ ≤ S` and `t ≤ min 1 (δ₀/(4NS))`, `P_r(k) = (−q; q)_r·e^L` with
`‖L − k·log 2‖ ≤ C_L·t`. -/
theorem n60c_Pr_log {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (r : ℕ) {S : ℝ}
    (hS : 0 < S) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htδ : 4 * N * t * S ≤ n60c_delta N 0)
    {k : ℂ} (hk : ‖k‖ ≤ S) :
    ∃ L : ℂ, n57_Pr N ζ t r k =
        qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) r * cexp L ∧
      ‖L - k * Real.log 2‖ ≤ n60c_CL N r S * t := by
  have hN0 := hN.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set δ := n60c_delta N 0 with hδ_def
  have hδ := n60c_delta_pos N 0
  have hδ1 := n60c_delta_le_one N
  set q : ℂ := ζ * (Real.exp (-t) : ℂ) with hq_def
  have hq := n57_norm_zq hN0 hζ ht
  set z := cexp (-(N * t * k)) with hz_def
  set d := z - 1 with hd_def
  have hNtk : ‖(-(N * t * k) : ℂ)‖ ≤ N * t * S := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have hNtS : N * t * S ≤ 1 / 4 := by nlinarith
  have hd : ‖d‖ ≤ 2 * (N * t * S) :=
    (norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hd2 : ‖d + N * t * k‖ ≤ (N * t * S) ^ 2 := by
    have h := norm_exp_sub_one_sub_id_le (x := -(N * t * k)) (by linarith)
    rw [show d + N * t * k = cexp (-(N * t * k)) - 1 - -(N * t * k) by rw [hd_def]; ring]
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hNtk 2)
  have hsg := n60c_summable_gq hN hζ ht
  have hsA : Summable fun i ↦ n60c_gq ζ t (i + r) := (summable_nat_add_iff r).2 hsg
  set A := ∑' i, n60c_gq ζ t (i + r) with hA_def
  have hA := n60c_A_bound hN hζ ht ht1 r
  rw [← hA_def] at hA
  set w : ℕ → ℂ := fun i ↦ n60c_gq ζ t (i + r) * d with hw_def
  have hgq : ∀ i, ‖n60c_gq ζ t (i + r)‖ ≤ Real.exp (-(t * (i + 1))) / δ := fun i ↦ by
    refine (n60c_norm_gq_le hN hζ (i + r)).trans ?_
    gcongr
    have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); nlinarith
  have hw : ∀ i, ‖w i‖ ≤ 2 * (N * t * S) / δ * Real.exp (-(t * (i + 1))) := fun i ↦ by
    rw [hw_def, norm_mul]
    calc ‖n60c_gq ζ t (i + r)‖ * ‖d‖ ≤ Real.exp (-(t * (i + 1))) / δ * (2 * (N * t * S)) :=
          mul_le_mul (hgq i) hd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hw1 : ∀ i, ‖w i‖ ≤ 1 / 2 := fun i ↦ by
    refine (hw i).trans ?_
    have h1 : Real.exp (-(t * (i + 1))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); nlinarith)
    have h2 : 2 * (N * t * S) / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; nlinarith
    calc 2 * (N * t * S) / δ * Real.exp (-(t * (i + 1))) ≤ 1 / 2 * 1 := by gcongr
      _ = 1 / 2 := by ring
  set ρ := Real.exp (-(2 * t)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := (Real.exp_lt_exp.2 (by linarith : -(2 * t) < 0)).trans_eq Real.exp_zero
  set c0 := (2 * (N * t * S) / δ) ^ 2 with hc0
  have hw2 : ∀ i, ‖w i‖ ^ 2 ≤ c0 * ρ ^ (i + 1) := fun i ↦ by
    have h2 : Real.exp (-(t * (i + 1))) ^ 2 = ρ ^ (i + 1) := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
    calc ‖w i‖ ^ 2 ≤ (2 * (N * t * S) / δ * Real.exp (-(t * (i + 1)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
      _ = _ := by rw [mul_pow, h2]
  set rr : ℕ → ℂ := fun i ↦ Complex.log (1 + w i) - w i with hrr_def
  have hr : ∀ i, ‖rr i‖ ≤ c0 * ρ ^ (i + 1) := fun i ↦ by
    have h := Complex.norm_log_one_add_sub_self_le (z := w i) (by linarith [hw1 i])
    have h1 : (1 - ‖w i‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hw1 i]) two_pos]; linarith [hw1 i]
    refine (h.trans ?_).trans (hw2 i)
    calc ‖w i‖ ^ 2 * (1 - ‖w i‖)⁻¹ / 2 ≤ ‖w i‖ ^ 2 * 2 / 2 := by gcongr
      _ = _ := by ring
  have hgeo : HasSum (fun i : ℕ ↦ c0 * ρ ^ (i + 1)) (c0 * (ρ * (1 - ρ)⁻¹)) := by
    have := ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left ρ).mul_left c0
    simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using this
  have hrs : Summable rr := Summable.of_norm_bounded hgeo.summable hr
  have hwsum : HasSum w (A * d) := hsA.hasSum.mul_right d
  set L : ℂ := -(A * d) - ∑' i, rr i with hL_def
  have hLsum : HasSum (fun i ↦ -Complex.log (1 + w i)) L := by
    have := (hwsum.add hrs.hasSum).neg
    rw [hL_def, show -(A * d) - ∑' i, rr i = -(A * d + ∑' i, rr i) by ring]
    refine this.congr_fun ?_
    intro i; simp [hrr_def]
  have hw0 : ∀ i, 1 + w i ≠ 0 := fun i h ↦ by
    have : ‖w i‖ = 1 := by rw [show w i = -1 by linear_combination h]; simp
    linarith [hw1 i]
  have hQ0 : ∀ i : ℕ, 1 + q ^ (i + r + 1) ≠ 0 := fun i ↦ by
    have := n60c_gapA hN hζ t (i + r)
    rw [← n60c_one_add_q_succ] at this
    exact n60c_ne_of_gap this
  have hfac : ∀ i : ℕ, 1 + z * q ^ (r + 1) * q ^ i = (1 + q ^ (i + r + 1)) * (1 + w i) := by
    intro i
    have key : ∀ Q z : ℂ, 1 + Q ≠ 0 → 1 + z * Q = (1 + Q) * (1 + (1 - 1 / (1 + Q)) * (z - 1)) := by
      intro Q z h; field_simp; ring
    rw [show z * q ^ (r + 1) * q ^ i = z * q ^ (i + r + 1) by ring]
    exact key _ _ (hQ0 i)
  -- the denominator does not vanish
  have hden : qPochhammerInf (-(z * q ^ (r + 1))) q ≠ 0 := by
    refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
    have h2 : 1 + z * q ^ (r + 1) * q ^ i = 0 := by linear_combination -h
    rw [hfac] at h2
    exact mul_ne_zero (hQ0 i) (hw0 i) h2
  have hfin : ∀ n : ℕ, cexp (∑ i ∈ range n, -Complex.log (1 + w i)) *
      qPochhammer (-(z * q ^ (r + 1))) q n = qPochhammer (-q * q ^ r) q n := by
    intro n
    rw [qPochhammer, qPochhammer, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [neg_mul, sub_neg_eq_add, hfac, Complex.exp_neg, Complex.exp_log (hw0 i)]
    have e : 1 - -q * q ^ r * q ^ i = 1 + q ^ (i + r + 1) := by ring
    rw [e]
    field_simp [hw0 i]
  have hlim1 : Tendsto (fun n : ℕ ↦ cexp (∑ i ∈ range n, -Complex.log (1 + w i)) *
      qPochhammer (-(z * q ^ (r + 1))) q n) atTop
      (𝓝 (cexp L * qPochhammerInf (-(z * q ^ (r + 1))) q)) :=
    ((Complex.continuous_exp.tendsto L).comp hLsum.tendsto_sum_nat).mul
      (tendsto_qPochhammer_qPochhammerInf _ hq)
  simp_rw [hfin] at hlim1
  have heq := tendsto_nhds_unique hlim1 (tendsto_qPochhammer_qPochhammerInf (-q * q ^ r) hq)
  refine ⟨L, ?_, ?_⟩
  · have hnum := qPochhammerInf_eq_qPochhammer_mul (-q) hq r
    rw [n57_Pr, ← hq_def, ← hz_def, hnum, ← heq]
    field_simp
    rfl
  · -- the bound
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have htc : (N * t : ℂ) ≠ 0 := by
      have : ((N * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (N : ℝ) * t ≠ 0)
      simpa using this
    have e1 : L - k * Real.log 2 = -((A - ((Real.log 2 / (N * t) : ℝ) : ℂ)) * d +
        (d + N * t * k) * ((Real.log 2 / (N * t) : ℝ) : ℂ)) - ∑' i, rr i := by
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      have htc' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hL_def]; push_cast; field_simp; ring
    have b1 : ‖(A - ((Real.log 2 / (N * t) : ℝ) : ℂ)) * d‖ ≤ n60c_CA N r * (2 * (N * t * S)) := by
      rw [norm_mul]; exact mul_le_mul hA hd (norm_nonneg _) (by unfold n60c_CA; positivity)
    have b2 : ‖(d + N * t * k) * ((Real.log 2 / (N * t) : ℝ) : ℂ)‖ ≤ N * S ^ 2 * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖d + N * t * k‖ * (Real.log 2 / (N * t)) ≤ (N * t * S) ^ 2 * (1 / (N * t)) := by
            gcongr
        _ = N * S ^ 2 * t := by field_simp
    have b3 : ‖∑' i, rr i‖ ≤ 2 * N ^ 2 * S ^ 2 / δ ^ 2 * t := by
      refine (norm_tsum_le_tsum_norm (hrs.norm)).trans ?_
      refine (hrs.norm.tsum_le_tsum hr hgeo.summable).trans ?_
      rw [hgeo.tsum_eq]
      have hq2 : ρ * (1 - ρ)⁻¹ ≤ 1 / (2 * t) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
        have : ρ * Real.exp (2 * t) = 1 := by rw [hρ, ← Real.exp_add]; simp
        nlinarith [Real.add_one_le_exp (2 * t)]
      calc c0 * (ρ * (1 - ρ)⁻¹) ≤ c0 * (1 / (2 * t)) := by gcongr
        _ = _ := by rw [hc0]; field_simp
    rw [e1]
    have hn := norm_add_le ((A - ((Real.log 2 / (N * t) : ℝ) : ℂ)) * d)
      ((d + N * t * k) * ((Real.log 2 / (N * t) : ℝ) : ℂ))
    have hn2 := norm_sub_le (-((A - ((Real.log 2 / (N * t) : ℝ) : ℂ)) * d +
        (d + N * t * k) * ((Real.log 2 / (N * t) : ℝ) : ℂ))) (∑' i, rr i)
    rw [norm_neg] at hn2
    unfold n60c_CL
    nlinarith

lemma n60c_CA_pos (N r : ℕ) (hN0 : 0 < N) : 0 < n60c_CA N r := by
  have := n60c_delta_pos N 0
  have : (0 : ℝ) < N := by exact_mod_cast hN0
  unfold n60c_CA; positivity

lemma n60c_CL_pos (N r : ℕ) (hN0 : 0 < N) {S : ℝ} (hS : 0 < S) : 0 < n60c_CL N r S := by
  have := n60c_delta_pos N 0
  have := n60c_CA_pos N r hN0
  have : (0 : ℝ) < N := by exact_mod_cast hN0
  unfold n60c_CL; positivity

/-- `‖(−q; q)_r − (−ζ; ζ)_r‖ ≤ 2^r r² t`. -/
lemma n60c_poch_diff {N : ℕ} (hN0 : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) (r : ℕ) :
    ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) r -
      qPochhammer (-ζ) ζ r‖ ≤ 2 ^ r * (r ^ 2 * t) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0.ne'
  have hq := n57_norm_zq hN0 hζ ht
  rw [qPochhammer, qPochhammer]
  refine (norm_prod_sub_prod_le_two_pow _ _ r (fun j _ ↦ ?_) (fun j _ ↦ ?_)).trans ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_neg, norm_pow]
    have : ‖ζ * (Real.exp (-t) : ℂ)‖ * ‖ζ * (Real.exp (-t) : ℂ)‖ ^ j ≤ 1 :=
      by nlinarith [pow_le_one₀ (norm_nonneg (ζ * (Real.exp (-t) : ℂ))) hq.le (n := j),
        norm_nonneg (ζ * (Real.exp (-t) : ℂ)), pow_nonneg (norm_nonneg (ζ * (Real.exp (-t) : ℂ))) j]
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_neg, norm_pow, hζ1]; simp; norm_num
  · gcongr
    calc ∑ j ∈ range r, ‖(1 - -(ζ * (Real.exp (-t) : ℂ)) * (ζ * (Real.exp (-t) : ℂ)) ^ j) -
          (1 - -ζ * ζ ^ j)‖ ≤ ∑ _j ∈ range r, r * t := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjr : (j : ℝ) + 1 ≤ r := by
            have := mem_range.1 hj; exact_mod_cast this
          have e : (1 - -(ζ * (Real.exp (-t) : ℂ)) * (ζ * (Real.exp (-t) : ℂ)) ^ j) -
              (1 - -ζ * ζ ^ j) = (((Real.exp (-(t * ((j + 1 : ℕ) : ℝ))) - 1 : ℝ)) : ℂ) *
                ζ ^ (j + 1) := by
            rw [neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add, ← pow_succ', ← pow_succ',
              n60c_q_pow]
            push_cast; ring
          rw [e, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity :
              0 ≤ t * ((j + 1 : ℕ) : ℝ)))] )]
          have := Real.add_one_le_exp (-(t * ((j + 1 : ℕ) : ℝ)))
          push_cast at this ⊢
          nlinarith
      _ = r ^ 2 * t := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- **(c)**: `‖P_r(k) − (−ζ; ζ)_r·2^k‖ ≤ C·t` for `‖k‖ ≤ S`, `0 < t ≤ t₀`. -/
theorem n60c_Pr_asymp {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (r : ℕ) {S : ℝ}
    (hS : 0 < S) : ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ k : ℂ, ‖k‖ ≤ S →
      ‖n57_Pr N ζ t r k - qPochhammer (-ζ) ζ r * cexp (k * Real.log 2)‖ ≤ C * t := by
  have hN0 := hN.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set δ := n60c_delta N 0
  have hδ := n60c_delta_pos N 0
  set CL := n60c_CL N r S
  have hCL := n60c_CL_pos N r hN0 hS
  set ES := Real.exp (S * Real.log 2)
  refine ⟨2 ^ r * r ^ 2 * ES * Real.exp 1 + 2 ^ r * ES * (2 * CL),
    min 1 (min (δ / (4 * N * S)) (1 / CL)), by positivity, by positivity, ?_⟩
  intro t ht ht0 k hk
  have ht1 : t ≤ 1 := ht0.trans (min_le_left _ _)
  have htδ : t ≤ δ / (4 * N * S) := ht0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htC : t ≤ 1 / CL := ht0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htδ' : 4 * N * t * S ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at htδ; linarith
  obtain ⟨L, hP, hL⟩ := n60c_Pr_log hN hζ r hS ht ht1 htδ' hk
  have hD1 : ‖L - k * Real.log 2‖ ≤ 1 := by
    rw [le_div_iff₀ hCL] at htC; nlinarith
  set Pq := qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) r
  set Pz := qPochhammer (-ζ) ζ r
  set E := cexp (k * Real.log 2)
  set D := L - k * Real.log 2
  have hLE : cexp L = E * cexp D := by rw [← Complex.exp_add]; congr 1; ring
  have hE : ‖E‖ ≤ ES := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (k * (Real.log 2 : ℂ)).re = k.re * Real.log 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [this]
    have := Complex.re_le_norm k
    have := Real.log_pos one_lt_two
    nlinarith
  have hexpD : ‖cexp D‖ ≤ Real.exp 1 :=
    (Complex.norm_exp_le_exp_norm D).trans (Real.exp_le_exp.2 hD1)
  have hD2 : ‖cexp D - 1‖ ≤ 2 * (CL * t) :=
    (norm_exp_sub_one_le hD1).trans (by linarith)
  have hPz : ‖Pz‖ ≤ 2 ^ r := by
    change ‖qPochhammer (-ζ) ζ r‖ ≤ _
    rw [qPochhammer, norm_prod]
    calc ∏ i ∈ range r, ‖1 - -ζ * ζ ^ i‖ ≤ ∏ _i ∈ range r, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_neg, norm_pow, hζ.norm'_eq_one hN0.ne']; norm_num
      _ = 2 ^ r := by rw [prod_const, card_range]
  have hdiff := n60c_poch_diff hN0 hζ ht r
  have e : n57_Pr N ζ t r k - Pz * E = (Pq - Pz) * E * cexp D + Pz * E * (cexp D - 1) := by
    rw [hP, hLE]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hES : 0 ≤ ES := (Real.exp_pos _).le
  calc ‖Pq - Pz‖ * ‖E‖ * ‖cexp D‖ + ‖Pz‖ * ‖E‖ * ‖cexp D - 1‖ ≤
      (2 ^ r * (r ^ 2 * t)) * ES * Real.exp 1 + 2 ^ r * ES * (2 * (CL * t)) := by
        gcongr
    _ = _ := by ring

lemma n60c_CPr_pos (N : ℕ) (Θ₁ : ℝ) : 0 < n60c_CPr N Θ₁ := by unfold n60c_CPr; positivity

/-! ### The tagged statements -/

/-- **Lemma P171 (b and c)** of v177: (b) for `k = κ + iτ` with `κ ≥ −½` and
`Θ = N²t|τ| ≤ Θ₁ < π`: `|P_r(k)| ≤ C·e^{(B(U⁺)+Θ²/4)/(N²t)}`, `U = N²tκ`; (c) for `|k| ≤ S`:
`P_r(k) = (−ζ; ζ)_r·2^k·(1 + O(t))`; `C` depends on `N`, `Θ₁` and `S`.

Scope: `ζ` a primitive root of unity of odd order `N` in `ℂ`, `q = ζe^{−t}`, `P_r = n57_Pr`
(as in `n57_lemmaP171_a`), `B = n60c_B`. (b) holds for `0 < t ≤ 1` and `0 ≤ r < N` with a
constant independent of `r` (`n60c_Pr_bound`, by blocks of `N` factors and Lemma P170 (b) at
`N²t` instead of the bounded-variation argument). (c) is stated as
`|P_r(k) − (−ζ; ζ)_r·e^{k·log 2}| ≤ C·t` for `0 < t ≤ t₀`, which is equivalent since
`(−ζ; ζ)_r·2^k` is bounded on `|k| ≤ S`; `Re k ≥ −½` is not needed (`n60c_Pr_asymp`).

[formalises: v177 Lemma P171 (b and c)] -/
theorem n60_lemmaP171_bc {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    (∀ Θ₁ : ℝ, Θ₁ < π → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < N →
      ∀ k : ℂ, -1 / 2 ≤ k.re → N ^ 2 * t * |k.im| ≤ Θ₁ →
        ‖n57_Pr N ζ t r k‖ ≤ C * Real.exp ((n60c_B (max (N ^ 2 * t * k.re) 0) +
          (N ^ 2 * t * k.im) ^ 2 / 4) / (N ^ 2 * t))) ∧
    (∀ r : ℕ, ∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ k : ℂ, ‖k‖ ≤ S →
        ‖n57_Pr N ζ t r k - qPochhammer (-ζ) ζ r * cexp (k * Real.log 2)‖ ≤ C * t) :=
  ⟨fun Θ₁ hΘ₁ ↦ ⟨n60c_CPr N Θ₁, n60c_CPr_pos N Θ₁, fun _ ht ht1 _ hr _ hκ hΘ ↦
    n60c_Pr_bound hN hζ hΘ₁ ht ht1 hr hκ hΘ⟩, fun r _ hS ↦ n60c_Pr_asymp hN hζ r hS⟩

/-- **Lemma P171** of v177: (a) `P_r` has no pole with `|Im k| < π/(N²t)`; (b) for `κ ≥ −½` and
`Θ = N²t|τ| ≤ Θ₁ < π`: `|P_r(k)| ≤ C·e^{(B(U⁺)+Θ²/4)/(N²t)}`, `U = N²tκ`; (c) for `|k| ≤ S`:
`P_r(k) = (−ζ; ζ)_r·2^k·(1 + O(t))`.

Scope: the conjunction of `n57_lemmaP171_a` ((a): the denominator does not vanish and `P_r` is
analytic on the strip) and `n60_lemmaP171_bc` ((b) for `0 < t ≤ 1`, `r < N`; (c) as
`|P_r(k) − (−ζ; ζ)_r e^{k log 2}| ≤ C·t` without `Re k ≥ −½`), for `ζ` primitive of odd order `N`.

[formalises: v177 Lemma P171] -/
theorem n60_lemmaP171 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    (∀ t : ℝ, 0 < t → ∀ r : ℕ,
      (∀ k : ℂ, |k.im| < π / (N ^ 2 * t) →
        qPochhammerInf (-(cexp (-(N * t * k)) * (ζ * Real.exp (-t)) ^ (r + 1)))
          (ζ * Real.exp (-t)) ≠ 0) ∧
      AnalyticOnNhd ℂ (n57_Pr N ζ t r) {k : ℂ | |k.im| < π / (N ^ 2 * t)}) ∧
    (∀ Θ₁ : ℝ, Θ₁ < π → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < N →
      ∀ k : ℂ, -1 / 2 ≤ k.re → N ^ 2 * t * |k.im| ≤ Θ₁ →
        ‖n57_Pr N ζ t r k‖ ≤ C * Real.exp ((n60c_B (max (N ^ 2 * t * k.re) 0) +
          (N ^ 2 * t * k.im) ^ 2 / 4) / (N ^ 2 * t))) ∧
    (∀ r : ℕ, ∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ k : ℂ, ‖k‖ ≤ S →
        ‖n57_Pr N ζ t r k - qPochhammer (-ζ) ζ r * cexp (k * Real.log 2)‖ ≤ C * t) :=
  ⟨fun _ ht r ↦ n57_lemmaP171_a hN.pos hN hζ ht r, (n60_lemmaP171_bc hN hζ).1,
    (n60_lemmaP171_bc hN hζ).2⟩

end MockTheta.N60
