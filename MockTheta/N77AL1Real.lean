module

public import MockTheta.N77AL1Lat
public import MockTheta.N75B1C86
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# (L1) of v192 for real `0 < q < 1`

`E(0) = 0` (`MockTheta/N77AL1Lat.lean`) says `X(0) = 1 + L(0)` with `p = √q`. Here the two sides
are evaluated:

* `ℓ(0, k) = ℓ(0, 0)·q^{k(k+1)/2}/(q²; q²)_k` and `ℓ(0, 0) = (q; q)_∞/(2(−q; q)_∞) = θ₄(q)/2`
  (Gauss), so `2L(0) = θ₄(q)𝒪(q)` (`n77_a_two_L_zero`);
* `τ(0, 2k) = i^k p^{k²}/(−q; q²)_k` and `τ(0, 2k + 1) = ½(1 + i)i^k q^{k(k+1)/2}/(−q²; q²)_k`,
  so with `W = Σ_m τ(0, m)`: `W + W̄ = 2(1 − P(q)) + v₁(−q)` (`n77_a_W_add_conj`), using
  `i^k + (−i)^k = 2(−1)^{k/2}` or `0` and `½(1 + i)i^k + ½(1 − i)(−i)^k = (−1)^{k(k+1)/2}`.

Together: `θ₄(q)𝒪(q) = v₁(−q) − 2P(q)` for real `0 < q < 1` (`n77_a_L1_real`).
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic

noncomputable section

namespace MockTheta.N77

open MockTheta.V221 MockTheta.V215 MockTheta.V189 MockTheta.N75

lemma n77_a_ofReal_qPochhammerInf {a q : ℝ} (hq : |q| < 1) :
    ((qPochhammerInf a q : ℝ) : ℂ) = qPochhammerInf (a : ℂ) (q : ℂ) := by
  have h1 := tendsto_qPochhammer_qPochhammerInf a (q := q) (by rwa [Real.norm_eq_abs])
  have h2 := tendsto_qPochhammer_qPochhammerInf (a : ℂ) (q := (q : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
  refine tendsto_nhds_unique (((Complex.continuous_ofReal.tendsto _).comp h1).congr fun N ↦ ?_)
    h2
  simp [qPochhammer]

/-- `θ₄(q) = (q; q)_∞/(−q; q)_∞` for real `0 < q < 1`, as a real number. -/
lemma n77_a_th4_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    th4 (q : ℂ) = ((qPochhammerInf q q / qPochhammerInf (-q) q : ℝ) : ℂ) := by
  have hq : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have h : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  rw [th4, ← theta4_nat_eq_tsum_int hq, theta4_eq_qPochhammerInf_div hq, Complex.ofReal_div,
    n77_a_ofReal_qPochhammerInf h, n77_a_ofReal_qPochhammerInf h, Complex.ofReal_neg]

lemma n77_a_tri_succ (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

/-- The terms of `𝒪(q)`: `w(k) = q^{k(k+1)/2}/(q²; q²)_k`. -/
def n77_a_w (q : ℝ) (k : ℕ) : ℝ :=
  q ^ (k * (k + 1) / 2) * (∏ i ∈ range k, (1 - (q ^ 2) ^ (i + 1)))⁻¹

section L

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)

include hq0 hq1

lemma n77_a_l_zero_eq (k : ℕ) : n77_a_l q 0 k = n77_a_l q 0 0 * n77_a_w q k := by
  induction k with
  | zero => simp [n77_a_w]
  | succ k ih =>
    have h := n77_a_l_succ_k hq0 hq1 0 k
    have hx : 0 < q ^ (k + 1) := pow_pos hq0 _
    have hx1 : q ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have e1 : q ^ ((0 : ℤ) - ((k + 1 : ℕ) : ℤ)) = (q ^ (k + 1))⁻¹ := by
      rw [zero_sub, zpow_neg, zpow_natCast]
    rw [e1, zpow_zero] at h
    have hu : n77_a_l q 0 (k + 1) =
        q ^ (k + 1) / (1 - (q ^ 2) ^ (k + 1)) * n77_a_l q 0 k := by
      have h2 : (q ^ 2) ^ (k + 1) = q ^ (k + 1) * q ^ (k + 1) := by ring
      have h3 : 0 < 1 - (q ^ 2) ^ (k + 1) := by rw [h2]; nlinarith
      have hk : n77_a_l q 0 k = ((q ^ (k + 1))⁻¹ - q ^ (k + 1)) * n77_a_l q 0 (k + 1) := by
        linarith
      rw [div_mul_eq_mul_div, eq_div_iff h3.ne', hk, h2]
      field_simp
    rw [hu, ih, n77_a_w, n77_a_w, prod_range_succ, n77_a_tri_succ, pow_add]
    have h3 : 1 - (q ^ 2) ^ (k + 1) ≠ 0 := by
      have : (q ^ 2) ^ (k + 1) < 1 := pow_lt_one₀ (by positivity) (by nlinarith) (by omega)
      linarith
    have h4 : ∏ i ∈ range k, (1 - (q ^ 2) ^ (i + 1)) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ by
      have : (q ^ 2) ^ (i + 1) < 1 := pow_lt_one₀ (by positivity) (by nlinarith) (by omega)
      linarith
    field_simp
    ring

lemma n77_a_l_zero_zero :
    n77_a_l q 0 0 = qPochhammerInf q q / (2 * qPochhammerInf (-q) q) := by
  rw [n77_a_l, n77_a_A, n77_a_B, Nat.cast_zero, sub_zero, zpow_zero, zero_add, pow_one,
    qPochhammerInf_eq_one_sub_mul (-1 : ℝ) (n77_a_norm_q hq0 hq1)]
  norm_num

/-- `2L(0) = θ₄(q)·𝒪(q)`. -/
theorem n77_a_two_L_zero : th4 (q : ℂ) * oeF (q : ℂ) = ((2 * n77_a_L q 0 : ℝ) : ℂ) := by
  rw [n77_a_th4_real hq0 hq1, oeF, n77_a_L, tsum_congr (n77_a_l_zero_eq hq0 hq1), tsum_mul_left,
    n77_a_l_zero_zero hq0 hq1]
  have e : ∑' k : ℕ, (q : ℂ) ^ (k * (k + 1) / 2) * (pochQ ((q : ℂ) ^ 2) k)⁻¹ =
      ((∑' k, n77_a_w q k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [n77_a_w, pochQ]
  rw [e]
  have hC : qPochhammerInf (-q) q ≠ 0 := by
    have := n77_a_B_pos hq0 hq1 1
    rw [n77_a_B, zpow_one] at this
    exact this.ne'
  push_cast
  field_simp

end L

/-! ### The values `τ(0, m)` -/

section tau

variable {p : ℝ} (hp0 : 0 < p)

include hp0

/-- `τ(0, m + 2) = i·x/(1 + x²)·τ(0, m)`, `x = p^{m+1}`. -/
lemma n77_a_tau_zero_two (m : ℕ) :
    n77_a_tau p 0 (m + 2) =
      I * ((p ^ (m + 1) / (1 + (p ^ (m + 1)) ^ 2) : ℝ) : ℂ) * n77_a_tau p 0 m := by
  have h := n77_a_tau_two p 0 m
  set x : ℝ := p ^ (m + 1) with hx
  have hx0 : 0 < x := pow_pos hp0 _
  have e1 : n77_a_G p (0 - 1 - m) = 1 - I * ((x⁻¹ : ℝ) : ℂ) := by
    rw [n77_a_G, show (0 : ℤ) - 1 - m = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  have e2 : n77_a_G p (0 + 1 + m) = 1 - I * ((x : ℝ) : ℂ) := by
    rw [n77_a_G, show (0 : ℤ) + 1 + m = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e1, e2] at h
  have key : I * ((x / (1 + x ^ 2) : ℝ) : ℂ) * ((1 - I * ((x⁻¹ : ℝ) : ℂ)) *
      (1 - I * ((x : ℝ) : ℂ))) = 1 := by
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h1 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    push_cast
    field_simp
    linear_combination (-(x : ℂ) ^ 2 - 1 + (x : ℂ) * I) * Complex.I_sq
  rw [h, ← mul_assoc, ← mul_assoc]
  rw [show I * ((x / (1 + x ^ 2) : ℝ) : ℂ) * (1 - I * ((x⁻¹ : ℝ) : ℂ)) * (1 - I * ((x : ℝ) : ℂ)) =
    I * ((x / (1 + x ^ 2) : ℝ) : ℂ) * ((1 - I * ((x⁻¹ : ℝ) : ℂ)) * (1 - I * ((x : ℝ) : ℂ))) by
    ring, key, one_mul]

/-- `ε(k) = p^{k²}/(−q; q²)_k`, `q = p²`. -/
def n77_a_eps (p : ℝ) (k : ℕ) : ℝ := p ^ (k ^ 2) * (∏ j ∈ range k, (1 + (p ^ 2) ^ (2 * j + 1)))⁻¹

/-- `r(k) = q^{k(k+1)/2}/(−q²; q²)_k`, `q = p²`. -/
def n77_a_r (p : ℝ) (k : ℕ) : ℝ :=
  (p ^ 2) ^ (k * (k + 1) / 2) * (∏ j ∈ Icc 1 k, (1 + (p ^ 2) ^ (2 * j)))⁻¹

/-- `τ(0, 2k) = i^k·p^{k²}/(−q; q²)_k`. -/
lemma n77_a_tau_even (k : ℕ) : n77_a_tau p 0 (2 * k) = I ^ k * (n77_a_eps p k : ℂ) := by
  induction k with
  | zero => simp [n77_a_tau_zero, n77_a_eps]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, n77_a_tau_zero_two hp0, ih, n77_a_eps, n77_a_eps,
      prod_range_succ]
    have h1 : (0 : ℝ) < 1 + (p ^ 2) ^ (2 * k + 1) := by positivity
    have h2 : ∏ j ∈ range k, (1 + (p ^ 2) ^ (2 * j + 1)) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ ↦ by positivity
    have e : (p ^ (2 * k + 1)) ^ 2 = (p ^ 2) ^ (2 * k + 1) := by ring
    have e2 : p ^ ((k + 1) ^ 2) = p ^ (k ^ 2) * p ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [e, e2]
    push_cast
    have h1' : (1 : ℂ) + ((p : ℂ) ^ 2) ^ (2 * k + 1) ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : ∏ j ∈ range k, ((1 : ℂ) + ((p : ℂ) ^ 2) ^ (2 * j + 1)) ≠ 0 := by
      exact_mod_cast h2
    field_simp
    ring

/-- `τ(0, 2k + 1) = ½(1 + i)·i^k·q^{k(k+1)/2}/(−q²; q²)_k`. -/
lemma n77_a_tau_odd (k : ℕ) :
    n77_a_tau p 0 (2 * k + 1) = (1 + I) / 2 * I ^ k * (n77_a_r p k : ℂ) := by
  induction k with
  | zero =>
    have hr : n77_a_r p 0 = 1 := by simp [n77_a_r]
    rw [n77_a_tau_one, n77_a_G, hr]
    simp only [zpow_zero, Complex.ofReal_one, mul_one, pow_zero]
    have : (1 : ℂ) - I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    field_simp
    linear_combination Complex.I_sq
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, n77_a_tau_zero_two hp0, ih, n77_a_r,
      n77_a_r,
      prod_Icc_succ_top (by omega), n77_a_tri_succ]
    have h1 : (0 : ℝ) < 1 + (p ^ 2) ^ (2 * (k + 1)) := by positivity
    have h2 : ∏ j ∈ Icc 1 k, (1 + (p ^ 2) ^ (2 * j)) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ ↦ by positivity
    have e : (p ^ (2 * k + 1 + 1)) ^ 2 = (p ^ 2) ^ (2 * (k + 1)) := by ring
    have e2 : p ^ (2 * k + 1 + 1) = (p ^ 2) ^ (k + 1) := by ring
    rw [e, e2, pow_add (p ^ 2)]
    push_cast
    have h1' : (1 : ℂ) + ((p : ℂ) ^ 2) ^ (2 * (k + 1)) ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : ∏ j ∈ Icc 1 k, ((1 : ℂ) + ((p : ℂ) ^ 2) ^ (2 * j)) ≠ 0 := by
      exact_mod_cast h2
    field_simp
    ring

end tau

/-! ### `W + W̄` -/

lemma n77_a_I_pow_add_even (r : ℕ) : I ^ (2 * r) + (-I) ^ (2 * r) = 2 * (-1) ^ r := by
  rw [pow_mul, pow_mul, Complex.I_sq, neg_sq, Complex.I_sq]; ring

lemma n77_a_I_pow_add_odd (r : ℕ) : I ^ (2 * r + 1) + (-I) ^ (2 * r + 1) = 0 := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, Complex.I_sq, neg_sq, Complex.I_sq]; ring

lemma n77_a_conj_I_pow (k : ℕ) : (starRingEnd ℂ) (I ^ k) = (-I) ^ k := by
  rw [map_pow, Complex.conj_I]

/-- `Σ_k (½(1 + i)i^k + ½(1 − i)(−i)^k)r(k) = v₁(−q)`, `q = p²`. -/
lemma n77_a_odd_part (p : ℝ) :
    ∑' k, ((1 + I) / 2 * I ^ k + (1 - I) / 2 * (-I) ^ k) * (n77_a_r p k : ℂ) =
      n75_b1_v1 (-((p ^ 2 : ℝ) : ℂ)) := by
  rw [n75_b1_v1]
  refine tsum_congr fun k ↦ ?_
  rw [← V189.neg_one_pow_tri, neg_pow, n77_a_r]
  have e : ∀ j ∈ Icc 1 k, (1 + (-((p ^ 2 : ℝ) : ℂ)) ^ (2 * j)) = 1 + ((p ^ 2 : ℝ) : ℂ) ^ (2 * j) :=
    fun j _ ↦ by rw [Even.neg_pow (even_two_mul j)]
  rw [prod_congr rfl e]
  push_cast
  ring


section W

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1

omit hp0 hp1 in
/-- `Σ_k (i^k + (−i)^k)ε(k) = 2(1 − P(q))`, `q = p²`. -/
lemma n77_a_even_part (hs : Summable fun k ↦ I ^ k * (n77_a_eps p k : ℂ)) :
    ∑' k, (I ^ k + (-I) ^ k) * (n77_a_eps p k : ℂ) = 2 * (1 - n75_b1_P ((p ^ 2 : ℝ) : ℂ)) := by
  have hs' : Summable fun k ↦ (I ^ k + (-I) ^ k) * (n77_a_eps p k : ℂ) := by
    have h2 : Summable fun k ↦ (-I) ^ k * (n77_a_eps p k : ℂ) := by
      have := Complex.summable_conj.2 hs
      refine this.congr fun k ↦ ?_
      rw [map_mul, n77_a_conj_I_pow, Complex.conj_ofReal]
    exact (hs.add h2).congr fun k ↦ by ring
  have he := hs'.comp_injective (fun a b h ↦ by simp only at h; omega :
    Function.Injective fun k : ℕ ↦ 2 * k)
  have ho := hs'.comp_injective (fun a b h ↦ by simp only at h; omega :
    Function.Injective fun k : ℕ ↦ 2 * k + 1)
  rw [← tsum_even_add_odd he ho]
  simp only [n77_a_I_pow_add_even, n77_a_I_pow_add_odd, zero_mul, tsum_zero,
    add_zero]
  have he' : Summable fun r : ℕ ↦ (-1 : ℂ) ^ r * (n77_a_eps p (2 * r) : ℂ) :=
    (he.mul_left (1 / 2)).congr fun r ↦ by
      simp only [Function.comp_def, n77_a_I_pow_add_even]; ring
  rw [show (fun r : ℕ ↦ 2 * (-1 : ℂ) ^ r * (n77_a_eps p (2 * r) : ℂ)) =
    fun r ↦ 2 * ((-1 : ℂ) ^ r * (n77_a_eps p (2 * r) : ℂ)) by ext; ring, tsum_mul_left,
    he'.tsum_eq_zero_add]
  have e0 : (-1 : ℂ) ^ 0 * (n77_a_eps p (2 * 0) : ℂ) = 1 := by simp [n77_a_eps]
  have e1 : ∀ m : ℕ, (-1 : ℂ) ^ (m + 1) * (n77_a_eps p (2 * (m + 1)) : ℂ) =
      -((-1) ^ m * ((p ^ 2 : ℝ) : ℂ) ^ (2 * (m + 1) ^ 2) *
        (∏ k ∈ range (2 * (m + 1)), (1 + ((p ^ 2 : ℝ) : ℂ) ^ (2 * k + 1)))⁻¹) := fun m ↦ by
    simp only [n77_a_eps]
    push_cast
    rw [pow_succ (-1 : ℂ) m, show (2 * (m + 1)) ^ 2 = 2 * (2 * (m + 1) ^ 2) by ring, pow_mul]
    ring
  rw [e0, tsum_congr e1, tsum_neg, n75_b1_P]
  ring

/-- `W + W̄ = 2(1 − P(q)) + v₁(−q)` for `W = Σ_m τ(0, m)`, `q = p²`. -/
theorem n77_a_W_add_conj :
    ∑' m, n77_a_tau p 0 m + (starRingEnd ℂ) (∑' m, n77_a_tau p 0 m) =
      2 * (1 - n75_b1_P ((p ^ 2 : ℝ) : ℂ)) + n75_b1_v1 (-((p ^ 2 : ℝ) : ℂ)) := by
  have hs := n77_a_tau_summable hp0 hp1 0
  have hc : Summable fun m ↦ (starRingEnd ℂ) (n77_a_tau p 0 m) := Complex.summable_conj.2 hs
  have hg := hs.add hc
  have i2 : Function.Injective fun k : ℕ ↦ 2 * k := fun a b h ↦ by simp only at h; omega
  have i21 : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun a b h ↦ by simp only at h; omega
  have he : Summable fun k ↦ n77_a_tau p 0 (2 * k) + (starRingEnd ℂ) (n77_a_tau p 0 (2 * k)) :=
    hg.comp_injective i2
  have ho : Summable fun k ↦
      n77_a_tau p 0 (2 * k + 1) + (starRingEnd ℂ) (n77_a_tau p 0 (2 * k + 1)) :=
    hg.comp_injective i21
  have hsplit := (tsum_even_add_odd
    (f := fun m ↦ n77_a_tau p 0 m + (starRingEnd ℂ) (n77_a_tau p 0 m))
    he ho).symm
  rw [Complex.conj_tsum, ← hs.tsum_add hc, hsplit]
  have ee : ∀ k, n77_a_tau p 0 (2 * k) + (starRingEnd ℂ) (n77_a_tau p 0 (2 * k)) =
      (I ^ k + (-I) ^ k) * (n77_a_eps p k : ℂ) := fun k ↦ by
    rw [n77_a_tau_even hp0, map_mul, n77_a_conj_I_pow, Complex.conj_ofReal]; ring
  have eo : ∀ k, n77_a_tau p 0 (2 * k + 1) + (starRingEnd ℂ) (n77_a_tau p 0 (2 * k + 1)) =
      ((1 + I) / 2 * I ^ k + (1 - I) / 2 * (-I) ^ k) * (n77_a_r p k : ℂ) := fun k ↦ by
    rw [n77_a_tau_odd hp0, map_mul, map_mul, n77_a_conj_I_pow, Complex.conj_ofReal, map_div₀,
      map_add, map_one, Complex.conj_I, map_ofNat]; ring
  rw [tsum_congr ee, tsum_congr eo, n77_a_odd_part p,
    n77_a_even_part ((hs.comp_injective i2).congr fun k ↦ n77_a_tau_even hp0 k)]

end W

/-- **Ramanujan's identity (L1) of v192 for real `q`**: `θ₄(q)𝒪(q) = v₁(−q) − 2P(q)` for
`0 < q < 1`. -/
theorem n77_a_L1_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    th4 (q : ℂ) * oeF (q : ℂ) = n75_b1_v1 (-(q : ℂ)) - 2 * n75_b1_P (q : ℂ) := by
  set p := √q with hp
  have hp0 : 0 < p := Real.sqrt_pos.2 hq0
  have hpq : p ^ 2 = q := Real.sq_sqrt hq0.le
  have hp1 : p < 1 := by nlinarith
  have hE := n77_a_E_eq_zero hp0 hp1 0
  rw [n77_a_E, hpq] at hE
  have hW := n77_a_W_add_conj hp0 hp1
  rw [hpq] at hW
  have hX : ((n77_a_X p 0 : ℝ) : ℂ) = (∑' m, n77_a_tau p 0 m +
      (starRingEnd ℂ) (∑' m, n77_a_tau p 0 m)) / 2 := by
    rw [n77_a_X, Complex.re_eq_add_conj]
  rw [n77_a_two_L_zero hq0 hq1, show n77_a_L q 0 = n77_a_X p 0 - 1 by linarith]
  push_cast
  rw [hX, hW]
  ring

end MockTheta.N77
