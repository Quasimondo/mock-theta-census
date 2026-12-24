module

public import MockTheta.N55CP42
public import MockTheta.N55CP168
public import MockTheta.Z8U
public import QSeries.Analytic.RealBounds
import Mathlib.Tactic

/-!
# v169 Theorem 163: `ψ_d(e^{−t})` is of order `e^{π²/(60t)}` (up to `1/t`)

`ψ_d(q) = Σ_{m≥0} q^{m(m+d)/2}(−q)_m` at `q = e^{−t}`: for `d > 0` there are `c, C > 0` with
`c·e^{π²/(60t)} ≤ ψ_d ≤ (C/t)·e^{π²/(60t)}` for `0 < t ≤ 1`.

With `g(s) = log(1 + e^{−s})` (decreasing) and its primitive `G(u) = Re Li₂(−e^{−u})`
(`N55.n55c_F 1`), `log(−q)_m = Σ_{j=1}^m g(jt)` lies between `(G(mt) − G(0))/t − log 2` and
`(G(mt) − G(0))/t`. `k(u) = −u²/2 + G(u) − G(0)` has `k′(u) = g(u) − u`, which vanishes at
`u₁ = log φ`, and `k(u₁) = π²/60` from the classical `Li₂(−1/φ) = −π²/15 + ½log²φ`
(`n55c_Li2R_neg_inv_gold`, from `Li₂(1/φ) = π²/10 − log²φ`, Euler's reflection and the
duplication formula). `π²/60 − (u − u₁)² ≤ k(u) ≤ π²/60 − (u − u₁)²/2`. The upper bound for
`ψ_d` uses `e^{−dmt/2}` (geometric), the lower bound the single term `m = ⌈u₁/t⌉`.
-/

@[expose] public section

open Real Set Filter
open MockTheta.V189 QSeries.Analytic

noncomputable section

namespace MockTheta.N55

/-- **Classical**: `Li₂(−1/φ) = −π²/15 + ½·log²φ`. -/
theorem n55c_Li2R_neg_inv_gold :
    Li2R (-goldenRatio⁻¹) = -(π ^ 2 / 15) + log goldenRatio ^ 2 / 2 := by
  set φ := goldenRatio
  have hφ0 : 0 < φ := goldenRatio_pos
  have hi0 : 0 < φ⁻¹ := inv_pos.2 hφ0
  have hi1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have e1 := Li2R_reflection hi0 hi1
  rw [n55c_one_sub_inv, Real.log_pow, Real.log_inv] at e1
  have e3 := Li2R_dup (x := φ⁻¹) (by rw [abs_of_pos hi0]; exact hi1.le)
  have e4 := Li2R_inv_gold
  push_cast at e1 e3
  nlinarith [e1, e3, e4]

lemma n55c_Li2R_neg_one : Li2R (-1) = -(π ^ 2 / 12) := by
  have := Li2R_dup (x := 1) (by simp)
  rw [one_pow, Li2R_one] at this
  linarith

/-! ### The primitive `G` -/

/-- `G(u) = Re Li₂(−e^{−u})`, a primitive of `g(u) = log(1 + e^{−u})` on `ℝ`. -/
abbrev n55c_G (u : ℝ) : ℝ := n55c_F 1 u

lemma n55c_hasDerivAt_G (u : ℝ) : HasDerivAt n55c_G (n55c_g 1 u) u :=
  n55c_hasDerivAt_F zero_le_one u

lemma n55c_g_one (u : ℝ) : n55c_g 1 u = log (1 + rexp (-u)) := by simp [n55c_g]

lemma n55c_g_anti {s u : ℝ} (h : s ≤ u) : n55c_g 1 u ≤ n55c_g 1 s := by
  rw [n55c_g_one, n55c_g_one]
  exact log_le_log (by positivity) (by linarith [exp_le_exp.2 (show -u ≤ -s by linarith)])

lemma n55c_g_nonneg (u : ℝ) : 0 ≤ n55c_g 1 u := by
  rw [n55c_g_one]; exact log_nonneg (by linarith [exp_pos (-u)])

lemma n55c_G_eq {u : ℝ} (hu : 0 ≤ u) : n55c_G u = Li2R (-rexp (-u)) := by
  simp only [n55c_G, n55c_F, one_mul]
  have hn : ‖(-((rexp (-u) : ℝ) : ℂ))‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (by linarith)
  have h1 : -((rexp (-u) : ℝ) : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at this
    linarith [exp_pos (-u)]
  rw [Li2c_eq_Li2 hn h1, ← Complex.ofReal_neg, MockTheta.Z8.z8_Li2_ofReal, Complex.ofReal_re]

/-- One step of the Riemann sum of the decreasing `g`. -/
lemma n55c_step (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    h * n55c_g 1 (x + h) ≤ n55c_G (x + h) - n55c_G x ∧
      n55c_G (x + h) - n55c_G x ≤ h * n55c_g 1 x := by
  constructor
  · have := le_of_hasDerivAt_nonneg (f := fun r ↦ n55c_G (x + r) - r * n55c_g 1 (x + h))
      (f' := fun r ↦ n55c_g 1 (x + r) - n55c_g 1 (x + h)) hh
      (fun r _ ↦ ((HasDerivAt.comp r (n55c_hasDerivAt_G (x + r))
        ((hasDerivAt_id r).const_add x)).sub ((hasDerivAt_id r).mul_const _)).congr_deriv
        (by simp))
      (fun r hr ↦ sub_nonneg.2 (n55c_g_anti (by linarith [hr.2])))
    simp only [add_zero, zero_mul, sub_zero] at this
    linarith
  · have := le_of_hasDerivAt_nonneg (f := fun r ↦ r * n55c_g 1 x - n55c_G (x + r))
      (f' := fun r ↦ n55c_g 1 x - n55c_g 1 (x + r)) hh
      (fun r _ ↦ (((hasDerivAt_id r).mul_const _).sub (HasDerivAt.comp r
        (n55c_hasDerivAt_G (x + r)) ((hasDerivAt_id r).const_add x))).congr_deriv (by simp))
      (fun r hr ↦ sub_nonneg.2 (n55c_g_anti (by linarith [hr.1])))
    simp only [add_zero, zero_mul, zero_sub] at this
    linarith

/-- `G(mt) − G(0) − t·log 2 ≤ t·Σ_{j<m} g((j+1)t) ≤ G(mt) − G(0)`. -/
lemma n55c_sum_g {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    n55c_G (m * t) - n55c_G 0 - t * log 2 ≤
        t * ∑ j ∈ Finset.range m, n55c_g 1 ((j + 1) * t) ∧
      t * ∑ j ∈ Finset.range m, n55c_g 1 ((j + 1) * t) ≤ n55c_G (m * t) - n55c_G 0 := by
  induction m with
  | zero => simp; nlinarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hs := n55c_step (m * t) ht
    have h1 : (m * t + t) = ((m : ℝ) + 1) * t := by ring
    rw [h1] at hs
    push_cast
    constructor
    · -- the lower bound shifts by one step: use `G((m+1)t) − G(mt) ≤ t·g(mt)` and
      -- `t·g(mt) ≤ t·g(mt)`; we need `G((m+1)t) − G(mt) ≤ t·g((m+1)t) + (G(mt) − ...)`
      -- handled via the stronger shifted bound below
      have key : ∀ n : ℕ, n55c_G ((n : ℝ) * t + t) - n55c_G t ≤
          t * ∑ j ∈ Finset.range n, n55c_g 1 ((j + 1) * t) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, mul_add]
          have hs2 := (n55c_step ((n : ℝ) * t + t) ht).2
          have e : (n : ℝ) * t + t = ((n : ℝ) + 1) * t := by ring
          rw [e] at hs2 ihn
          push_cast
          rw [show ((n : ℝ) + 1) * t + t = ((n : ℝ) + 1 + 1) * t by ring] at hs2 ⊢
          linarith
      have k1 := key (m + 1)
      have k2 := (n55c_step 0 ht).2
      have k3 := (n55c_step (((m : ℝ) + 1) * t) ht).1
      have k4 := mul_nonneg ht (n55c_g_nonneg ((((m : ℝ) + 1) * t) + t))
      rw [zero_add] at k2
      have g0 : n55c_g 1 0 = log 2 := by rw [n55c_g_one]; norm_num
      rw [g0] at k2
      rw [Finset.sum_range_succ, mul_add] at k1
      push_cast at k1
      linarith
    · linarith [hs.1]

/-! ### `k(u) = −u²/2 + G(u) − G(0)` -/

/-- `k(u) = −u²/2 + G(u) − G(0)`. -/
def n55c_k (u : ℝ) : ℝ := -u ^ 2 / 2 + n55c_G u - n55c_G 0

lemma n55c_k_u1 : n55c_k (log goldenRatio) = π ^ 2 / 60 := by
  rw [n55c_k, n55c_G_eq n55c_L_pos.le, n55c_G_eq le_rfl, n55c_exp_neg_L, neg_zero, exp_zero,
    n55c_Li2R_neg_inv_gold, n55c_Li2R_neg_one]
  ring

lemma n55c_g_u1 : n55c_g 1 (log goldenRatio) = log goldenRatio := by
  rw [n55c_g_one, n55c_exp_neg_L]
  congr 1
  set φ := goldenRatio
  have hsq : φ ^ 2 = φ + 1 := goldenRatio_sq
  have h0 : φ ≠ 0 := goldenRatio_pos.ne'
  have hi : φ⁻¹ = φ - 1 := by field_simp; nlinarith
  rw [hi]; ring

lemma n55c_hasDerivAt_k (u : ℝ) : HasDerivAt n55c_k (-u + n55c_g 1 u) u := by
  have := (((hasDerivAt_pow 2 u).neg.div_const 2).add (n55c_hasDerivAt_G u)).sub_const
    (n55c_G 0)
  refine (this.congr_deriv (by simp; ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x ↦ by simp [n55c_k, neg_div]

/-- `k(u) ≤ π²/60 − (u − u₁)²/2`. -/
lemma n55c_k_le (u : ℝ) : n55c_k u ≤ π ^ 2 / 60 - (u - log goldenRatio) ^ 2 / 2 := by
  set L := log goldenRatio
  set ψ : ℝ → ℝ := fun u ↦ n55c_k u + (u - L) ^ 2 / 2
  have hd : ∀ x, HasDerivAt ψ (n55c_g 1 x - L) x := fun x ↦
    ((n55c_hasDerivAt_k x).add ((((hasDerivAt_id x).sub_const L).pow 2).div_const 2)).congr_deriv
      (by simp; ring)
  have hk1 : n55c_k L = π ^ 2 / 60 := n55c_k_u1
  have hL : ψ L = π ^ 2 / 60 := by simp [ψ, hk1]
  suffices ψ u ≤ ψ L by simp only [ψ] at this; linarith
  rcases le_total u L with h | h
  · exact le_of_hasDerivAt_nonneg h (fun x _ ↦ hd x) fun x hx ↦ by
      have := n55c_g_anti hx.2; rw [n55c_g_u1] at this; linarith
  · have := le_of_hasDerivAt_nonneg (f := fun x ↦ -ψ x) h (fun x _ ↦ (hd x).neg) fun x hx ↦ by
      have := n55c_g_anti hx.1; rw [n55c_g_u1] at this; linarith
    linarith

/-- `k(u) ≥ π²/60 − (u − u₁)²`. -/
lemma n55c_k_ge (u : ℝ) : π ^ 2 / 60 - (u - log goldenRatio) ^ 2 ≤ n55c_k u := by
  set L := log goldenRatio
  set ψ : ℝ → ℝ := fun u ↦ n55c_k u + (u - L) ^ 2
  have hd : ∀ x, HasDerivAt ψ (n55c_g 1 x + x - 2 * L) x := fun x ↦
    ((n55c_hasDerivAt_k x).add (((hasDerivAt_id x).sub_const L).pow 2)).congr_deriv
      (by simp; ring)
  have hk1 : n55c_k L = π ^ 2 / 60 := n55c_k_u1
  have hL : ψ L = π ^ 2 / 60 := by simp [ψ, hk1]
  -- `g(x) + x = log(e^x + 1)` increases
  have hmono : ∀ x y, x ≤ y → n55c_g 1 x + x ≤ n55c_g 1 y + y := by
    intro x y hxy
    have e : ∀ z, n55c_g 1 z + z = log (rexp z + 1) := fun z ↦ by
      rw [n55c_g_one, ← log_exp z, ← log_mul (by positivity) (exp_pos _).ne', log_exp]
      congr 1; rw [add_mul, one_mul, ← exp_add]; simp [add_comm]
    rw [e, e]
    exact log_le_log (by positivity) (by linarith [exp_le_exp.2 hxy])
  have h0 : n55c_g 1 L + L - 2 * L = 0 := by rw [n55c_g_u1]; ring
  suffices ψ L ≤ ψ u by simp only [ψ] at this; linarith
  rcases le_total u L with h | h
  · have := le_of_hasDerivAt_nonneg (f := fun x ↦ -ψ x) h (fun x _ ↦ (hd x).neg)
      fun x hx ↦ by linarith [hmono x L hx.2]
    linarith
  · exact le_of_hasDerivAt_nonneg h (fun x _ ↦ hd x) fun x hx ↦ by linarith [hmono L x hx.1]

/-! ### The terms `b_m` and `ψ_d` -/

/-- `b_m = q^{m(m+d)/2}(−q)_m` at `q = e^{−t}`. -/
def n55c_b (d t : ℝ) (m : ℕ) : ℝ :=
  rexp (-(t * (m * (m + d)) / 2)) * ∏ j ∈ Finset.range m, (1 + rexp (-((j + 1) * t)))

/-- `ψ_d(e^{−t}) = Σ_{m≥0} q^{m(m+d)/2}(−q)_m`. -/
def n55c_psi (d t : ℝ) : ℝ := ∑' m : ℕ, n55c_b d t m

lemma n55c_b_eq (d t : ℝ) (m : ℕ) :
    n55c_b d t m = rexp (-(t * (m * (m + d)) / 2) +
      ∑ j ∈ Finset.range m, n55c_g 1 ((j + 1) * t)) := by
  rw [n55c_b, exp_add, exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [n55c_g_one, exp_log (by positivity)]

lemma n55c_b_nonneg (d t : ℝ) (m : ℕ) : 0 ≤ n55c_b d t m := by
  rw [n55c_b_eq]; positivity

/-- `½·e^{k(mt)/t − dmt/2} ≤ b_m ≤ e^{k(mt)/t − dmt/2}`. -/
lemma n55c_b_bounds (d : ℝ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    rexp (n55c_k (m * t) / t - d * m * t / 2) / 2 ≤ n55c_b d t m ∧
      n55c_b d t m ≤ rexp (n55c_k (m * t) / t - d * m * t / 2) := by
  obtain ⟨h1, h2⟩ := n55c_sum_g ht.le m
  set S := ∑ j ∈ Finset.range m, n55c_g 1 ((j + 1) * t)
  have hk : n55c_k (m * t) / t - d * m * t / 2 =
      -(t * (m * (m + d)) / 2) + (n55c_G (m * t) - n55c_G 0) / t := by
    simp only [n55c_k]; field_simp; ring
  rw [n55c_b_eq, hk]
  constructor
  · rw [div_le_iff₀ two_pos, ← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_add]
    refine exp_le_exp.2 ?_
    have : (n55c_G (m * t) - n55c_G 0) / t ≤ S + log 2 := by
      rw [div_le_iff₀ ht]; linarith
    linarith
  · refine exp_le_exp.2 ?_
    have : S ≤ (n55c_G (m * t) - n55c_G 0) / t := by rw [le_div_iff₀ ht]; linarith
    linarith

/-- [formalises: v169 Theorem 163 (the bounds for ψ_d)]

For `d > 0` there are `c, C > 0` with `c·e^{π²/(60t)} ≤ ψ_d(e^{−t}) ≤ (C/t)·e^{π²/(60t)}` for
`0 < t ≤ 1`, where `ψ_d(q) = Σ_{m≥0} q^{m(m+d)/2}(−q)_m`.

Scope: `d` is any real `d > 0` (the text: odd `d ≥ 1`), and the bounds hold for all `0 < t ≤ 1`
(the text: as `t → 0`); `ψ_d` is the real series `n55c_psi d t` (summable, by the proof).
Not formalised: the limit `𝔉_C(d, e)/ψ_d → 2φ/√5` and its consequence `t·log 𝔉_C → π²/60`. -/
theorem n55c_theorem163_bounds {d : ℝ} (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (n55c_b d t) ∧ c * rexp (π ^ 2 / (60 * t)) ≤ n55c_psi d t ∧
        n55c_psi d t ≤ C / t * rexp (π ^ 2 / (60 * t)) := by
  set L := log goldenRatio
  refine ⟨rexp (-1 - d * (L + 1) / 2) / 2, 1 + 2 / d, by positivity, by positivity,
    fun t ht ht1 ↦ ?_⟩
  set r := rexp (-(d * t / 2))
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.2 (by nlinarith)
  -- the upper bound of each term
  have hup : ∀ m : ℕ, n55c_b d t m ≤ rexp (π ^ 2 / (60 * t)) * r ^ m := by
    intro m
    refine (n55c_b_bounds d ht m).2.trans ?_
    rw [← exp_nat_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    have hk := n55c_k_le (m * t)
    have : n55c_k (m * t) / t ≤ π ^ 2 / (60 * t) := by
      rw [div_le_div_iff₀ ht (by positivity)]
      nlinarith [sq_nonneg ((m : ℝ) * t - L)]
    nlinarith
  have hgeo : Summable fun m : ℕ ↦ rexp (π ^ 2 / (60 * t)) * r ^ m :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsum : Summable (n55c_b d t) :=
    Summable.of_nonneg_of_le (n55c_b_nonneg d t) hup hgeo
  refine ⟨hsum, ?_, ?_⟩
  · -- the term `m₀ = ⌈u₁/t⌉`
    set m₀ := ⌈L / t⌉₊
    have hm1 : L ≤ m₀ * t := by
      rw [← div_le_iff₀ ht]; exact Nat.le_ceil _
    have hm2 : (m₀ : ℝ) * t < L + t := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L / t from div_nonneg n55c_L_pos.le ht.le)
      have := mul_lt_mul_of_pos_right this ht
      rwa [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at this
    refine le_trans ?_ (hsum.le_tsum m₀ fun j _ ↦ n55c_b_nonneg d t j)
    refine le_trans ?_ (n55c_b_bounds d ht m₀).1
    rw [mul_comm, mul_div_assoc', ← exp_add]
    refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) two_pos.le
    have hk := n55c_k_ge (m₀ * t)
    have hsq : ((m₀ : ℝ) * t - L) ^ 2 ≤ t ^ 2 := by
      exact sq_le_sq' (by linarith) (by linarith)
    have h1 : π ^ 2 / (60 * t) - t ≤ n55c_k (m₀ * t) / t := by
      rw [le_div_iff₀ ht, sub_mul, div_mul_eq_mul_div, mul_div_assoc,
        div_mul_cancel_right₀ ht.ne']
      nlinarith
    have h2 : d * m₀ * t ≤ d * (L + 1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hd.le
    linarith
  · refine (hsum.tsum_le_tsum hup hgeo).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have := one_div_one_sub_exp_neg_le (show 0 < d * t / 2 by positivity)
    rw [one_div] at this
    refine this.trans ?_
    rw [div_div_eq_mul_div, add_div, div_div]
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have h2 : 1 * 2 / (d * t) = 2 / d / t := by field_simp
    rw [h2]
    linarith

end MockTheta.N55
