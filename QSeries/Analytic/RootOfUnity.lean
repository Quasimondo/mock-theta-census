module

public import QSeries.Analytic.QPochhammerInf
public import QSeries.Analytic.RealBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# The size of `(Qⁿ; Q)_∞` as `Q` tends radially to a root of unity

Let `ζ ∈ ℂ` be a primitive `m`-th root of unity and `Q = ζ e^{−t}` with `t > 0`. Write
`c_m = 1` for `m ≤ 4`, `c_m = sin(2π/m)` for `m ≥ 5` (`rootGap`), and `C_m = 0` for `m = 1`,
`C_m = 1/c_m` for `m ≥ 2` (`rootGapConst`). Then:

* `rootGap_le_norm_one_sub_pow_mul`: `‖1 − ζ^D y‖ ≥ c_m` for every `y ≥ 0` and `m ∤ D`;
* `log_norm_qPochhammerInf_le`: for `n ≥ 1`,
  `log ‖(Qⁿ; Q)_∞‖ ≤ −e^{−mnt}/(m² t) + C_m log(1/(1 − e^{−nt}))`;
* `norm_qPochhammerInf_regimes`: with `S₀(t) = (1/(mt)) log(1/(3m² t log(1/t)))`
  (`radialCutoff`), for all small `t > 0`:
  (A) `‖(Qⁿ; Q)_∞‖ ≤ exp(−1/(2m²√t)) ≤ e t³` for `1 ≤ n ≤ (1/(2mt)) log(1/t)`,
  (B) `‖(Qⁿ; Q)_∞‖ ≤ e t³` for `(1/(2mt)) log(1/t) < n ≤ S₀(t)`,
  (C) `‖(Qⁿ; Q)_∞‖ ≤ e` for `n > S₀(t)`;
* `norm_qPochhammerInf_split`: with `K = ⌈C_m⌉`, for all `t > 0`, `n ≥ 1`,
  `‖(Qⁿ; Q)_∞‖ ≤ 2^K exp(−e^{−mnt}/(m² t)) + (1 + 1/t)^K exp(−2^{−m}/(m² t))`.

In particular `(Qⁿ; Q)_∞ → 0` for every fixed `n` (the first term of (1) tends to `−∞`), and
`(Qⁿ; Q)_∞` is uniformly bounded in `n` for small `t`. The proof of (1) expands
`log ‖(Qⁿ; Q)_∞‖ = −Re Σ_{d ≥ 1} Q^{nd}/(d (1 − Q^d))`: the terms with `m ∣ d` are `≥ 0`, the
term `d = m` is `≥ e^{−mnt}/(m² t)`, and for `m ∤ d` the factor `1/(1 − Q^d)` is at most `C_m`.

`(Qⁿ; Q)_∞` is RogersRamanujan's `qPochhammerInf (Q ^ n) Q`; for `‖Q‖ < 1` it is the convergent
product `∏_{k ≥ 0} (1 − Q^{n+k})` (`qPochhammerInf_pow_eq_tprod`).

Source: `MockTheta/BlrRadialBound.lean`, `BlrRadialP339.lean`, `BlrRadialEst.lean` (Lemma P339
of addendum v250 of the mock theta census, Lemma 8.1 of the BLR `k = 1` paper).
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Real

/-! ## Distance from `1` to the rays through roots of unity -/

/-- A lower bound for `‖1 − w y‖`, `y ≥ 0`, when `‖w‖ = 1`: `|Im w|` if `Re w > 0`, else `1`. -/
private noncomputable def unitGap (w : ℂ) : ℝ := if 0 < w.re then |w.im| else 1

private lemma unitGap_le {w : ℂ} (hw : ‖w‖ = 1) {y : ℝ} (hy : 0 ≤ y) :
    unitGap w ≤ ‖1 - w * y‖ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  have hz : ‖1 - w * y‖ ^ 2 = 1 - 2 * y * w.re + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    nlinarith
  unfold unitGap
  split_ifs with h
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hz]
    nlinarith [sq_nonneg (y - w.re)]
  · rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), hz]
    nlinarith

/-- `c_m = 1` for `m ≤ 4`, `c_m = sin(2π/m)` for `m ≥ 5`: for a primitive `m`-th root of unity
`ζ`, `‖1 − ζ^D y‖ ≥ c_m` whenever `m ∤ D` and `y ≥ 0` (`rootGap_le_norm_one_sub_pow_mul`). -/
noncomputable def rootGap (m : ℕ) : ℝ := if m ≤ 4 then 1 else Real.sin (2 * π / m)

/-- `C_m = 0` for `m = 1` and `C_m = 1/c_m` otherwise, the constant of
`log_norm_qPochhammerInf_le`. -/
noncomputable def rootGapConst (m : ℕ) : ℝ := if m = 1 then 0 else (rootGap m)⁻¹

theorem rootGap_pos {m : ℕ} (hm : 0 < m) : 0 < rootGap m := by
  unfold rootGap
  split_ifs with h
  · exact one_pos
  · have hm' : (4 : ℝ) < m := by exact_mod_cast (by omega : 4 < m)
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

theorem rootGap_le_one (m : ℕ) : rootGap m ≤ 1 := by
  unfold rootGap; split_ifs
  · exact le_rfl
  · exact Real.sin_le_one _

theorem rootGapConst_nonneg (m : ℕ) : 0 ≤ rootGapConst m := by
  unfold rootGapConst; split_ifs
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [rootGap]
    · exact (inv_pos.mpr (rootGap_pos h)).le

private lemma trig_half {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    0 ≤ Real.sin (2 * π * k / m) ∧
      (0 < Real.cos (2 * π * k / m) → 4 < m ∧ Real.sin (2 * π / m) ≤ Real.sin (2 * π * k / m)) := by
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : 2 * (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hθ0 : 0 ≤ 2 * π * k / m := by positivity
  have hθπ : 2 * π * k / m ≤ π := by
    rw [div_le_iff₀ hm']; nlinarith [Real.pi_pos]
  have h1 : 2 * π / m ≤ 2 * π * k / m := by
    apply div_le_div_of_nonneg_right _ hm'.le; nlinarith [Real.pi_pos]
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ, fun hcos ↦ ?_⟩
  have hlt : 2 * π * k / m < π / 2 := by
    by_contra h
    push Not at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    linarith
  refine ⟨?_, Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos,
    (by positivity : (0 : ℝ) ≤ 2 * π / m)]) hlt.le h1⟩
  have : 2 * π / m < π / 2 := h1.trans_lt hlt
  rw [div_lt_div_iff₀ hm' two_pos] at this
  have : (4 : ℝ) < m := by nlinarith [Real.pi_pos]
  exact_mod_cast this

private lemma trig {m j : ℕ} (hj : 0 < j) (hjm : j < m) (hcos : 0 < Real.cos (2 * π * j / m)) :
    4 < m ∧ Real.sin (2 * π / m) ≤ |Real.sin (2 * π * j / m)| := by
  rcases le_or_gt (2 * j) m with h | h
  · obtain ⟨h0, h1⟩ := trig_half (by omega) h
    obtain ⟨h2, h3⟩ := h1 hcos
    exact ⟨h2, h3.trans (le_abs_self _)⟩
  · have e : 2 * π * j / m = 2 * π - 2 * π * ((m - j : ℕ) : ℝ) / m := by
      have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [Nat.cast_sub hjm.le]; field_simp; ring
    rw [e, Real.cos_two_pi_sub] at hcos
    rw [e, Real.sin_two_pi_sub, abs_neg]
    obtain ⟨h0, h1⟩ := trig_half (m := m) (k := m - j) (by omega) (by omega)
    obtain ⟨h2, h3⟩ := h1 hcos
    exact ⟨h2, h3.trans (le_abs_self _)⟩

variable {m : ℕ} {ζ : ℂ}

/-- `‖1 − ζ^D y‖ ≥ c_m` for a primitive `m`-th root of unity `ζ`, `m ∤ D` and `y ≥ 0`. -/
theorem rootGap_le_norm_one_sub_pow_mul (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {D : ℕ}
    (hD : ¬ m ∣ D) {y : ℝ} (hy : 0 ≤ y) : rootGap m ≤ ‖1 - ζ ^ D * y‖ := by
  obtain ⟨i, him, hcop, hexp⟩ := (Complex.isPrimitiveRoot_iff ζ m hm.ne').mp hζ
  set j := i * D % m with hj
  have hjm : j < m := Nat.mod_lt _ hm
  have hj0 : 0 < j := by
    refine Nat.pos_of_ne_zero fun h ↦ hD ?_
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (Nat.dvd_of_mod_eq_zero h))
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : ζ ^ D = Complex.exp (((2 * π * j / m : ℝ) : ℂ) * Complex.I) := by
    rw [← hexp, ← Complex.exp_nat_mul]
    have e : (D : ℂ) * (2 * π * Complex.I * (i / m)) =
        ((i * D / m : ℕ) : ℂ) * (2 * π * Complex.I) + ((2 * π * j / m : ℝ) : ℂ) * Complex.I := by
      have := Nat.div_add_mod (i * D) m
      have h' : ((i * D : ℕ) : ℂ) = (m : ℂ) * ((i * D / m : ℕ) : ℂ) + (j : ℂ) := by
        rw [hj]; exact_mod_cast this.symm
      have e1 : (D : ℂ) * (2 * π * Complex.I * (i / m)) =
          2 * π * Complex.I * ((i * D : ℕ) : ℂ) / m := by push_cast; ring
      rw [e1, h']
      push_cast
      field_simp
    rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hnorm : ‖ζ ^ D‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hm.ne', one_pow]
  refine le_trans ?_ (unitGap_le hnorm hy)
  unfold unitGap
  rw [hw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  split_ifs with hc
  · obtain ⟨h4, hs⟩ := trig hj0 hjm hc
    unfold rootGap; simp only [show ¬ m ≤ 4 by omega, ↓reduceIte]; exact hs
  · exact rootGap_le_one m

/-! ## The logarithm of `‖(Qⁿ; Q)_∞‖` -/

/-- `‖(Qⁿ; Q)_∞‖ = exp(Σ_k log ‖1 − Q^{n+k}‖)` for `‖Q‖ < 1`, `n ≥ 1`. -/
theorem norm_qPochhammerInf_pow_eq_exp {Q : ℂ} (hQ : ‖Q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖qPochhammerInf (Q ^ n) Q‖ = Real.exp (∑' k : ℕ, Real.log ‖1 - Q ^ (n + k)‖) := by
  have hpos : ∀ k, 0 < ‖1 - Q ^ (n + k)‖ := fun k ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    have : ‖Q ^ (n + k)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    rw [← h, norm_one] at this; exact lt_irrefl _ this
  have hs : Summable fun k : ℕ ↦ Real.log ‖1 - Q ^ (n + k)‖ := by
    have := Summable.summable_log_norm_one_add (f := fun k : ℕ ↦ -Q ^ (n + k))
      (by simpa using summable_norm_pow_add hQ n)
    simpa [← sub_eq_add_neg] using this
  rw [qPochhammerInf_pow_eq_tprod hQ n, Multipliable.norm_tprod (multipliable_one_sub_pow_add hQ n),
    Real.rexp_tsum_eq_tprod hpos hs]

/-- The main estimate: if `‖1 − ζ^D y‖⁻¹ ≤ c` for all `m ∤ D`, `y ≥ 0`, then for `Q = ζ e^{−t}`
and `n ≥ 1`,
`Σ_k log ‖1 − Q^{n+k}‖ ≤ −e^{−tnm}/(m(1 − e^{−tm})) + c log(1/(1 − e^{−tn}))`. -/
theorem tsum_log_norm_one_sub_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {c : ℝ} (hc : 0 ≤ c)
    (hcD : ∀ D : ℕ, ¬ m ∣ D → ∀ y : ℝ, 0 ≤ y → ‖1 - ζ ^ D * y‖⁻¹ ≤ c) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, Real.log ‖1 - (ζ * (Real.exp (-t) : ℂ)) ^ (n + k)‖ ≤
      -(Real.exp (-t) ^ (n * m) / (m * (1 - Real.exp (-t) ^ m))) +
        c * -Real.log (1 - Real.exp (-t) ^ n) := by
  set r := Real.exp (-t) with hr
  set Q : ℂ := ζ * (r : ℂ) with hQdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hQn : ‖Q‖ = r := by
    rw [hQdef, norm_mul, hζn, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hQ : ‖Q‖ < 1 := hQn ▸ hr1
  -- the double series `F k d = Q^{(n+k)(d+1)}/(d+1)`
  set F : ℕ → ℕ → ℂ := fun k d ↦ Q ^ ((n + k) * (d + 1)) / (d + 1) with hF
  have hFle : ∀ k d, ‖F k d‖ ≤ r ^ k * r ^ d := fun k d ↦ by
    simp only [hF, norm_div, norm_pow, hQn]
    have h1 : (1 : ℝ) ≤ ‖((d : ℂ) + 1)‖ := by
      rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos d
    calc r ^ ((n + k) * (d + 1)) / ‖((d : ℂ) + 1)‖ ≤ r ^ ((n + k) * (d + 1)) :=
          div_le_self (by positivity) h1
      _ ≤ r ^ (k + d) := pow_le_pow_of_le_one hr0.le hr1.le (by nlinarith)
      _ = _ := pow_add _ _ _
  have hg := summable_geometric_of_lt_one hr0.le hr1
  have hFs : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun p ↦ hFle p.1 p.2
  have hlog : ∀ k, Real.log ‖1 - Q ^ (n + k)‖ = -(∑' d, F k d).re := fun k ↦ by
    have hz : ‖Q ^ (n + k)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    have := (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq
    simp only [hF, pow_mul]
    rw [this, Complex.neg_re, neg_neg, Complex.log_re]
  -- the inner sums over `k`
  set a : ℕ → ℂ := fun d ↦ Q ^ (n * (d + 1)) / (d + 1) * (1 - Q ^ (d + 1))⁻¹ with ha
  have hQd : ∀ d : ℕ, ‖Q ^ (d + 1)‖ < 1 := fun d ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  have hinner : ∀ d, ∑' k, F k d = a d := fun d ↦ by
    simp only [ha]
    rw [← tsum_geometric_of_norm_lt_one (hQd d), ← tsum_mul_left]
    congr 1; ext k
    simp only [hF]
    rw [add_mul, pow_add, ← pow_mul, mul_comm k]; ring
  have hsa : Summable a := by
    have := hFs.prod_symm.prod
    simpa [Function.uncurry, hinner] using this
  have hS : ∑' k : ℕ, Real.log ‖1 - Q ^ (n + k)‖ = -∑' d, (a d).re := by
    simp_rw [hlog]
    have hsk : Summable fun k ↦ ∑' d, F k d := hFs.prod
    rw [tsum_neg, ← Complex.re_tsum hsk, ← hFs.tsum_comm]
    simp_rw [hinner]
    rw [Complex.re_tsum hsa]
  rw [hS]
  -- termwise lower bound for `Re a_d`
  set A : ℝ := r ^ (n * m) / (m * (1 - r ^ m)) with hA
  set g : ℕ → ℝ := fun d ↦ (if d = m - 1 then A else 0) - c * ((r ^ n) ^ (d + 1) / (d + 1))
    with hgdef
  have hlogs := Real.hasSum_pow_div_log_of_abs_lt_one
    (x := r ^ n) (by rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ hr0.le hr1 (by omega))
  have hgs : HasSum g (A - c * -Real.log (1 - r ^ n)) :=
    (hasSum_ite_eq (m - 1) A).sub (hlogs.mul_left c)
  have hle : ∀ d, g d ≤ (a d).re := by
    intro d
    have hpos : 0 ≤ c * ((r ^ n) ^ (d + 1) / (d + 1)) := by positivity
    by_cases hmd : m ∣ d + 1
    · -- `Q^{d+1} = r^{d+1}` is real
      have hz : ζ ^ (d + 1) = 1 := by
        obtain ⟨j, hj⟩ := hmd; rw [hj, pow_mul, hζ.pow_eq_one, one_pow]
      have hreal : a d = ((r ^ (n * (d + 1)) / (d + 1) * (1 - r ^ (d + 1))⁻¹ : ℝ) : ℂ) := by
        rw [ha]
        simp only [hQdef, mul_pow, mul_comm n (d + 1), pow_mul, hz, one_mul]
        push_cast
        ring
      have h1r : 0 < 1 - r ^ (d + 1) := by
        have := pow_lt_one₀ hr0.le hr1 (by omega : d + 1 ≠ 0); linarith
      rw [hreal, Complex.ofReal_re]
      simp only [hgdef]
      split_ifs with hd
      · have : d + 1 = m := by omega
        rw [hA, ← this]
        push_cast
        simp only [div_eq_mul_inv] at hpos ⊢
        have e : r ^ (n * (d + 1)) * (((d : ℝ) + 1) * (1 - r ^ (d + 1)))⁻¹ =
            r ^ (n * (d + 1)) * ((d : ℝ) + 1)⁻¹ * (1 - r ^ (d + 1))⁻¹ := by rw [mul_inv]; ring
        linarith
      · have : 0 ≤ r ^ (n * (d + 1)) / (d + 1) * (1 - r ^ (d + 1))⁻¹ := by positivity
        linarith
    · have hd : d ≠ m - 1 := fun h ↦ hmd ⟨1, by omega⟩
      simp only [hgdef, hd, ↓reduceIte, zero_sub]
      have hD : ‖1 - Q ^ (d + 1)‖⁻¹ ≤ c := by
        rw [hQdef, mul_pow, ← Complex.ofReal_pow]; exact hcD _ hmd _ (by positivity)
      have hd1 : ‖((d : ℂ) + 1)‖ = d + 1 := by
        rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      have hnorm : ‖a d‖ ≤ c * ((r ^ n) ^ (d + 1) / (d + 1)) := by
        simp only [ha, norm_mul, norm_div, norm_inv, norm_pow, hQn, hd1, ← pow_mul]
        rw [mul_comm c]
        gcongr
      linarith [neg_abs_le (a d).re, Complex.abs_re_le_norm (a d)]
  have h2 := hasSum_le hle hgs (Complex.hasSum_re hsa.hasSum)
  rw [← Complex.re_tsum hsa]
  linarith

private lemma exp_div_le (hm : 0 < m) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-(m * n * t)) / (m ^ 2 * t) ≤
      Real.exp (-t) ^ (n * m) / (m * (1 - Real.exp (-t) ^ m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h1 : 0 < 1 - Real.exp (m * -t) := by
    have : Real.exp (m * -t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have h2 : 1 - Real.exp (m * -t) ≤ m * t := by
    have := Real.add_one_le_exp (m * -t); linarith
  have e : Real.exp (-(m * n * t)) = Real.exp (((n * m : ℕ) : ℝ) * -t) := by
    congr 1; push_cast; ring
  rw [e]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

private lemma norm_lt_one (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t) :
    ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
  rw [norm_mul, hζ.norm'_eq_one hm.ne', one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- `‖(Qⁿ; Q)_∞‖ ≤ exp(−e^{−mnt}/(m² t) + C_m log(1/(1 − e^{−nt})))`, `Q = ζ e^{−t}`, `n ≥ 1`. -/
theorem norm_qPochhammerInf_le_exp (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ}
    (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
      Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) +
        rootGapConst m * Real.log (1 / (1 - Real.exp (-(n * t))))) := by
  rw [norm_qPochhammerInf_pow_eq_exp (norm_lt_one hm hζ ht) hn]
  gcongr
  have hcD : ∀ D : ℕ, ¬ m ∣ D → ∀ y : ℝ, 0 ≤ y → ‖1 - ζ ^ D * y‖⁻¹ ≤ rootGapConst m := by
    intro D hD y hy
    unfold rootGapConst
    simp only [show m ≠ 1 by rintro rfl; exact hD (one_dvd D), ↓reduceIte]
    exact inv_anti₀ (rootGap_pos hm) (rootGap_le_norm_one_sub_pow_mul hm hζ hD hy)
  refine (tsum_log_norm_one_sub_le hm hζ (rootGapConst_nonneg m) hcD ht hn).trans ?_
  have e : Real.exp (-t) ^ n = Real.exp (-(n * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, one_div, Real.log_inv]
  linarith [exp_div_le hm ht n]

/-- **The bound on `log ‖(Qⁿ; Q)_∞‖`.** For a primitive `m`-th root of unity `ζ`,
`Q = ζ e^{−t}`, `t > 0` and `n ≥ 1`:
`log ‖(Qⁿ; Q)_∞‖ ≤ −e^{−mnt}/(m² t) + C_m log(1/(1 − e^{−nt}))`. -/
theorem log_norm_qPochhammerInf_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ}
    (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
      -Real.exp (-(m * n * t)) / (m ^ 2 * t) +
        rootGapConst m * Real.log (1 / (1 - Real.exp (-(n * t)))) := by
  have hpos : 0 < ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ := by
    rw [norm_qPochhammerInf_pow_eq_exp (norm_lt_one hm hζ ht) hn]; exact Real.exp_pos _
  rw [neg_div]
  exact (Real.log_le_iff_le_exp hpos).mpr (norm_qPochhammerInf_le_exp hm hζ ht hn)

/-! ## The three regimes -/

/-- `S₀(t) = (1/(mt)) log(1/(3 m² t log(1/t)))`, the cut-off of `norm_qPochhammerInf_regimes`. -/
noncomputable def radialCutoff (m : ℕ) (t : ℝ) : ℝ :=
  1 / (m * t) * Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t)))

private lemma sqrt_eq_exp (t : ℝ) (ht : 0 < t) : √t = Real.exp (Real.log t / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]; ring_nf

private lemma tendsto_sqrt_mul_sub_log (A : ℝ) :
    Tendsto (fun t : ℝ ↦ √t * (A - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have := tendsto_rpow_mul_sub_log (show (0 : ℝ) < 1 / 2 by norm_num) A
  refine this.congr fun t ↦ ?_
  rw [Real.sqrt_eq_rpow]

private lemma tendsto_rpow_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t : ℝ ↦ t ^ ρ) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto
  rw [Real.zero_rpow hρ.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The conditions on `t₀` in the proof of the regimes, for small `t`. -/
private lemma small_t (hm : 0 < m) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ 3 * m ^ 2 * t * (-Real.log t) < √t ∧
      C * (Real.log 2 - Real.log t) ≤ 1 / (2 * m ^ 2 * √t) ∧
      3 * (-Real.log t) ≤ 1 / (2 * m ^ 2 * √t) ∧ t ^ (1 / (2 * (m : ℝ))) ≤ 1 / 2 ∧
      C * Real.log (1 / (1 - t ^ (1 / (2 * (m : ℝ))))) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := tendsto_sqrt_mul_sub_log 0
  have hv := tendsto_sqrt_mul_sub_log (Real.log 2)
  have hu := tendsto_rpow_zero (show 0 < 1 / (2 * (m : ℝ)) by positivity)
  have e1 := hw.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (6 * m ^ 2) by positivity))
  have e2 := hv.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * m ^ 2 * (C + 1)) by positivity))
  have e3 := hu.eventually (Iio_mem_nhds (show (0 : ℝ) < min (1 / 2) (1 / (2 * (C + 1))) by
    positivity))
  filter_upwards [e1, e2, e3, Ioo_mem_nhdsGT one_pos] with t h1 h2 h3 ht
  obtain ⟨ht0, ht1⟩ := ht
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hL : 0 < -Real.log t := by have := Real.log_neg ht0 ht1; linarith
  have hu0 : 0 < t ^ (1 / (2 * (m : ℝ))) := Real.rpow_pos_of_pos ht0 _
  have hu2 : t ^ (1 / (2 * (m : ℝ))) ≤ 1 / 2 := h3.le.trans (min_le_left _ _)
  have huC : t ^ (1 / (2 * (m : ℝ))) ≤ 1 / (2 * (C + 1)) := h3.le.trans (min_le_right _ _)
  refine ⟨ht1, ?_, ?_, ?_, hu2, ?_⟩
  · have : 3 * (m : ℝ) ^ 2 * (√t * -Real.log t) < 1 := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 3 * m ^ 2)
      have e : 3 * (m : ℝ) ^ 2 * (1 / (6 * m ^ 2)) = 1 / 2 := by field_simp; ring
      linarith
    calc 3 * m ^ 2 * t * -Real.log t = √t * (3 * m ^ 2 * (√t * -Real.log t)) := by
          linear_combination (3 * (m : ℝ) ^ 2 * -Real.log t) * hss.symm
      _ < √t * 1 := mul_lt_mul_of_pos_left this hs
      _ = √t := mul_one _
  · rw [le_div_iff₀ (by positivity)]
    have hv' : 0 ≤ √t * (Real.log 2 - Real.log t) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); nlinarith
    calc C * (Real.log 2 - Real.log t) * (2 * m ^ 2 * √t)
        = 2 * m ^ 2 * C * (√t * (Real.log 2 - Real.log t)) := by ring
      _ ≤ 2 * m ^ 2 * (C + 1) * (1 / (2 * m ^ 2 * (C + 1))) := by
          gcongr; linarith
      _ = 1 := by field_simp
  · rw [le_div_iff₀ (by positivity)]
    calc 3 * -Real.log t * (2 * (m : ℝ) ^ 2 * √t) = 6 * (m : ℝ) ^ 2 * (√t * -Real.log t) := by
          ring
      _ ≤ 6 * (m : ℝ) ^ 2 * (1 / (6 * m ^ 2)) := by gcongr; linarith
      _ = 1 := by field_simp
  · set u := t ^ (1 / (2 * (m : ℝ)))
    have hlog : Real.log (1 / (1 - u)) ≤ 2 * u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - u) by
        apply div_pos one_pos; linarith)
      have e : 1 / (1 - u) - 1 = u / (1 - u) := by
        field_simp [show (1 - u) ≠ 0 by linarith]; ring
      have : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    calc C * Real.log (1 / (1 - u)) ≤ C * (2 * u) := by gcongr
      _ ≤ (C + 1) * (2 * (1 / (2 * (C + 1)))) := by gcongr; linarith
      _ = 1 := by field_simp

private lemma log_term_le {t : ℝ} (ht0 : 0 < t) (hm : 0 < m) {n : ℕ}
    (hn : 1 / (2 * m * t) * Real.log (1 / t) < n)
    (hu2 : t ^ (1 / (2 * (m : ℝ))) ≤ 1 / 2)
    (hC : rootGapConst m * Real.log (1 / (1 - t ^ (1 / (2 * (m : ℝ))))) ≤ 1) :
    rootGapConst m * Real.log (1 / (1 - Real.exp (-(n * t)))) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set u := t ^ (1 / (2 * (m : ℝ))) with hu
  have hu' : u = Real.exp (-(Real.log (1 / t) / (2 * m))) := by
    rw [hu, Real.rpow_def_of_pos ht0, show Real.log (1 / t) = -Real.log t by
      rw [one_div, Real.log_inv]]; congr 1; ring
  have hlt : Real.exp (-(n * t)) < u := by
    rw [hu']; apply Real.exp_lt_exp.mpr
    have : Real.log (1 / t) / (2 * m) < n * t := by
      rw [div_lt_iff₀ (by positivity)]
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at hn; linarith
    linarith
  have he0 : 0 < 1 - u := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (rootGapConst_nonneg m)) hC
  apply Real.log_le_log (by apply div_pos one_pos; linarith)
  apply one_div_le_one_div_of_le he0; linarith

private lemma radialCutoff_gt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hm : 0 < m)
    (hi : 3 * m ^ 2 * t * (-Real.log t) < √t) :
    1 / (2 * m * t) * Real.log (1 / t) < radialCutoff m t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < -Real.log t := by have := Real.log_neg ht0 ht1; linarith
  have hA : 0 < 3 * m ^ 2 * t * (-Real.log t) := by positivity
  have hl : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  unfold radialCutoff
  rw [hl, show 1 / (2 * m * t) * -Real.log t = 1 / (m * t) * (-Real.log t / 2) by
    field_simp]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h1 : -Real.log t / 2 = Real.log (1 / √t) := by
    rw [sqrt_eq_exp t ht0, one_div, Real.log_inv, Real.log_exp]; ring
  rw [h1]
  apply Real.log_lt_log (by positivity)
  exact one_div_lt_one_div_of_lt hA hi

/-- **The three regimes.** For a primitive `m`-th root of unity `ζ` and `Q = ζ e^{−t}` there is
`t₀ > 0` such that for `0 < t ≤ t₀`, with `S₀(t) = radialCutoff m t`:
(A) `‖(Qⁿ; Q)_∞‖ ≤ exp(−1/(2m²√t)) ≤ e t³` for `1 ≤ n ≤ (1/(2mt)) log(1/t)`;
(B) `‖(Qⁿ; Q)_∞‖ ≤ e t³` for `(1/(2mt)) log(1/t) < n ≤ S₀(t)`;
(C) `‖(Qⁿ; Q)_∞‖ ≤ e` for `n > S₀(t)`. -/
theorem norm_qPochhammerInf_regimes (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 1 / (2 * m * t) * Real.log (1 / t) →
        ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
          Real.exp (-(1 / (2 * m ^ 2 * √t))) ∧
        Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp 1 * t ^ 3) ∧
      (∀ n : ℕ, 1 / (2 * m * t) * Real.log (1 / t) < n → (n : ℝ) ≤ radialCutoff m t →
        ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
          Real.exp 1 * t ^ 3) ∧
      (∀ n : ℕ, radialCutoff m t < n →
        ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
          Real.exp 1) := by
  obtain ⟨ε, hε, hP⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (small_t hm (rootGapConst m) (rootGapConst_nonneg m))
  refine ⟨ε / 2, by positivity, fun t ht0 htε ↦ ?_⟩
  obtain ⟨ht1, hi, hii, hiii, hu2, hC⟩ := hP ⟨ht0, by linarith⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < -Real.log t := by have := Real.log_neg ht0 ht1; linarith
  have hl : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
  have ht3 : Real.exp (3 * Real.log t) = t ^ 3 := by
    rw [show 3 * Real.log t = ((3 : ℕ) : ℝ) * Real.log t by norm_num, Real.exp_nat_mul,
      Real.exp_log ht0]
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  -- the bound shared by regimes B and C
  have hBC : ∀ n : ℕ, 1 / (2 * m * t) * Real.log (1 / t) < n →
      ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
        Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := lt_of_le_of_lt (by rw [hl]; positivity) hn
      exact_mod_cast this
    refine (norm_qPochhammerInf_le_exp hm hζ ht0 hn1).trans (Real.exp_le_exp.mpr ?_)
    linarith [log_term_le ht0 hm hn hu2 hC]
  refine ⟨fun n hn1 hn ↦ ?_, fun n hn hnS ↦ ?_, fun n hn ↦ ?_⟩
  · -- Regime A
    have hA2 : Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp 1 * t ^ 3 := by
      calc Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp (3 * Real.log t) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = t ^ 3 := ht3
        _ ≤ Real.exp 1 * t ^ 3 := le_mul_of_one_le_left (by positivity) he1
    refine ⟨(norm_qPochhammerInf_le_exp hm hζ ht0 hn1).trans (Real.exp_le_exp.mpr ?_), hA2⟩
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hmnt : m * n * t ≤ -Real.log t / 2 := by
      rw [hl, one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hn; nlinarith
    have hexp : √t ≤ Real.exp (-(m * n * t)) := by
      rw [sqrt_eq_exp t ht0]; apply Real.exp_le_exp.mpr; linarith
    have hfirst : 1 / (m ^ 2 * √t) ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by
      calc 1 / (m ^ 2 * √t) = √t / (m ^ 2 * t) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (-(m : ℝ) ^ 2) * hss
        _ ≤ _ := div_le_div_of_nonneg_right hexp (by positivity)
    have hnt : 0 < (n : ℝ) * t := by positivity
    have hpos : 0 < 1 / (1 - Real.exp (-(n * t))) := by
      apply div_pos one_pos; linarith [Real.exp_lt_one_iff.mpr (by linarith : -(n * t) < 0)]
    have hle : 1 / (1 - Real.exp (-(n * t))) ≤ 2 / t := by
      refine (one_div_one_sub_exp_neg_le hnt).trans ?_
      have : 1 / ((n : ℝ) * t) ≤ 1 / t := one_div_le_one_div_of_le ht0 (by nlinarith)
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
      have e : 2 / t = 1 / t + 1 / t := by ring
      linarith
    have hlog : Real.log (1 / (1 - Real.exp (-(n * t)))) ≤ Real.log 2 - Real.log t := by
      rw [← Real.log_div two_ne_zero ht0.ne']; exact Real.log_le_log hpos hle
    have hCl := mul_le_mul_of_nonneg_left hlog (rootGapConst_nonneg m)
    have e : 1 / (m ^ 2 * √t) = 2 * (1 / (2 * m ^ 2 * √t)) := by field_simp
    have hneg : -(1 / (2 * m ^ 2 * √t)) = -(1 / (m ^ 2 * √t)) + 1 / (2 * m ^ 2 * √t) := by
      rw [e]; ring
    rw [hneg]
    linarith
  · -- Regime B
    have hA : 0 < 3 * m ^ 2 * t * Real.log (1 / t) := by rw [hl]; positivity
    have hmnt : m * n * t ≤ Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t))) := by
      unfold radialCutoff at hnS
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hnS; linarith
    have hexp : 3 * m ^ 2 * t * Real.log (1 / t) ≤ Real.exp (-(m * n * t)) := by
      calc 3 * m ^ 2 * t * Real.log (1 / t)
          = Real.exp (-Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t)))) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div, one_div_one_div]
        _ ≤ Real.exp (-(m * n * t)) := Real.exp_le_exp.mpr (by linarith)
    have hfirst : 3 * -Real.log t ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by
      rw [le_div_iff₀ (by positivity)]; rw [hl] at hexp; linarith
    refine (hBC n hn).trans ?_
    calc Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) + 1)
        ≤ Real.exp (3 * Real.log t + 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * t ^ 3 := by rw [Real.exp_add, ht3, mul_comm]
  · -- Regime C
    have hn' := (radialCutoff_gt ht0 ht1 hm hi).trans hn
    refine (hBC n hn').trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by positivity
    linarith

/-! ## A bound for all `t > 0` -/

/-- **The split bound**: with `K = ⌈C_m⌉`, for all `t > 0` and `n ≥ 1`,
`‖(Qⁿ; Q)_∞‖ ≤ 2^K exp(−e^{−mnt}/(m² t)) + (1 + 1/t)^K exp(−2^{−m}/(m² t))`
(split at `e^{−nt} = 1/2`). -/
theorem norm_qPochhammerInf_split (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
      2 ^ ⌈rootGapConst m⌉₊ * Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t))) +
        (1 + 1 / t) ^ ⌈rootGapConst m⌉₊ * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) := by
  set C := rootGapConst m
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u := Real.exp (-(n * t)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have het : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu1' : u < 1 := hu1.trans_lt het
  set X := Real.exp (-(m * n * t)) / (m ^ 2 * t) with hX
  set L := Real.log (1 / (1 - u)) with hL
  have hP' : ‖qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n) (ζ * (Real.exp (-t) : ℂ))‖ ≤
      Real.exp (-X) * (1 / (1 - u)) ^ ⌈C⌉₊ := by
    have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    calc _ ≤ Real.exp (-X + C * L) := norm_qPochhammerInf_le_exp hm hζ ht hn
      _ ≤ Real.exp (-X + (⌈C⌉₊ : ℝ) * L) := by
          gcongr; exact Nat.le_ceil C
      _ = _ := by
          rw [Real.exp_add, Real.exp_nat_mul, hL, Real.exp_log (by
            exact div_pos one_pos (by linarith))]
  have hs1 : 0 ≤ (1 + 1 / t) ^ ⌈C⌉₊ * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) := by positivity
  have hs2 : 0 ≤ 2 ^ ⌈C⌉₊ * Real.exp (-X) := by positivity
  by_cases hhalf : u ≤ 1 / 2
  · have h2 : 1 / (1 - u) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have : Real.exp (-X) * (1 / (1 - u)) ^ ⌈C⌉₊ ≤ Real.exp (-X) * 2 ^ ⌈C⌉₊ := by
      gcongr
    linarith [mul_comm (Real.exp (-X)) (2 ^ ⌈C⌉₊)]
  · push Not at hhalf
    have hum : Real.exp (-(m * n * t)) = u ^ m := by
      rw [hu, ← Real.exp_nat_mul]; congr 1; ring
    have hX' : (1 / 2) ^ m / (m ^ 2 * t) ≤ X := by
      rw [hX, hum]
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      gcongr
    have h1u : 1 / (1 - u) ≤ 1 + 1 / t := by
      refine le_trans ?_ (one_div_one_sub_exp_neg_le ht)
      gcongr
    have : Real.exp (-X) * (1 / (1 - u)) ^ ⌈C⌉₊ ≤
        Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) * (1 + 1 / t) ^ ⌈C⌉₊ := by
      gcongr
    linarith [mul_comm (Real.exp (-((1 / 2) ^ m / (m ^ 2 * t)))) ((1 + 1 / t) ^ ⌈C⌉₊)]

/-- `(Qⁿ; Q)_∞ → 0` as `Q = ζ e^{−t} → ζ` radially (`t → 0⁺`), for every fixed `n ≥ 1`. -/
theorem tendsto_qPochhammerInf_radial (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ qPochhammerInf ((ζ * (Real.exp (-t) : ℂ)) ^ n)
      (ζ * (Real.exp (-t) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set K := ⌈rootGapConst m⌉₊
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : (0 : ℝ) < Real.exp (-(m * n)) / m ^ 2 := by positivity
  have hb : (0 : ℝ) < (1 / 2) ^ m / m ^ 2 := by positivity
  -- both terms of the split bound tend to `0`
  have h1 : Tendsto (fun t : ℝ ↦ 2 ^ K * Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t))))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_one_div_pow_mul_exp_neg_div 0 ha).const_mul (2 ^ K : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun t ↦ by positivity) ?_ h
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hmn : (0 : ℝ) ≤ m * n := by positivity
    have key : Real.exp (-(m * n)) / m ^ 2 / t ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by
      rw [div_div]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    simp only [pow_zero, one_mul]
    gcongr
  have h2 : Tendsto (fun t : ℝ ↦ (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_one_div_pow_mul_exp_neg_div K hb).const_mul (2 ^ K : ℝ)
    rw [mul_zero] at h
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := Ioo_mem_nhdsGT one_pos
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [hpos] with t ht
      have := ht.1
      positivity
    filter_upwards [hpos] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have e : (1 / 2 : ℝ) ^ m / (m ^ 2 * t) = (1 / 2) ^ m / m ^ 2 / t := by ring
    rw [e, ← mul_assoc, ← mul_pow]
    gcongr
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    linarith
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ h12
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_qPochhammerInf_split hm hζ ht hn

end QSeries.Analytic
