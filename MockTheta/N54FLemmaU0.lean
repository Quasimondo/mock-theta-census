module

public import QSeries.Analytic.LaurentUnique
import Mathlib.Tactic

/-!
# Lemma U0 of v31: `y(z) − zq·y(zq) − zq²·y(zq²) = c` has no Laurent solution for `|q| > 1`

Laurent series are coefficient sequences `a : ℤ → ℂ` with `n54_f_L a z = Σ_n aₙzⁿ`.

* `n54_f_hasSum_shift`: `z^k·y(zw) = Σ_n a_{n−k}w^{n−k}zⁿ` (absolutely convergent);
* `n54_f_zero_of_growth`: a nonnegative sequence tending to `0` whose ratios eventually exceed
  `1` vanishes eventually;
* `n54_f_tendsto_pos`, `n54_f_tendsto_neg`: the terms of an absolutely convergent Laurent series
  tend to `0` at both ends;
* `n54_f_U0_coeff`: the recursion `aₙ = qⁿ(1 + qⁿ)a_{n−1} + c·[n = 0]` with `|q| > 1` and
  `Σ‖aₙ‖ρⁿ < ∞` forces `c = 0` and `a = 0`;
* `n54_f_lemmaU0`: **Lemma U0** of v31.
-/

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace MockTheta.N54

open QSeries.Analytic

/-- The Laurent series `Σ_{n∈ℤ} aₙzⁿ`. -/
def n54_f_L (a : ℤ → ℂ) (z : ℂ) : ℂ := ∑' n : ℤ, a n * z ^ n

lemma n54_f_hasSum_L {a : ℤ → ℂ} {z : ℂ} (hs : Summable fun n ↦ ‖a n‖ * ‖z‖ ^ n) :
    HasSum (fun n ↦ a n * z ^ n) (n54_f_L a z) :=
  (Summable.of_norm (hs.congr fun n ↦ by rw [norm_mul, norm_zpow])).hasSum

/-- `z^k·y(zw) = Σ_n a_{n−k}w^{n−k}zⁿ`. -/
lemma n54_f_hasSum_shift {a : ℤ → ℂ} {w z : ℂ} (hz : z ≠ 0) (k : ℤ)
    (hs : Summable fun n ↦ ‖a n‖ * (‖z‖ * ‖w‖) ^ n) :
    HasSum (fun n ↦ a (n - k) * w ^ (n - k) * z ^ n) (z ^ k * n54_f_L a (z * w)) := by
  have h := (n54_f_hasSum_L (z := z * w) (by simpa [norm_mul] using hs)).mul_left (z ^ k)
  have h2 := (Equiv.subRight k).hasSum_iff.2 h
  refine h2.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]
  rw [mul_zpow]
  have : z ^ n = z ^ k * z ^ (n - k) := by rw [← zpow_add₀ hz]; ring_nf
  rw [this]; ring

/-- Norm summability of the shifted coefficients. -/
lemma n54_f_summable_shift {a : ℤ → ℂ} {w : ℂ} {R : ℝ} (hR : 0 < R) (k : ℤ)
    (hs : Summable fun n ↦ ‖a n‖ * (R * ‖w‖) ^ n) :
    Summable fun n ↦ ‖a (n - k) * w ^ (n - k)‖ * R ^ n := by
  have h := (Equiv.subRight k).summable_iff.2 (hs.mul_right (R ^ k))
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, norm_mul, norm_zpow]
  rw [mul_zpow]
  have : R ^ n = R ^ k * R ^ (n - k) := by rw [← zpow_add₀ hR.ne']; ring_nf
  rw [this]; ring

/-! ### Growth -/

/-- A nonnegative sequence tending to `0` with eventually nondecreasing terms vanishes
eventually. -/
lemma n54_f_zero_of_mono {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, β k ≤ β (k + 1)) (h0 : ∀ k, 0 ≤ β k) : ∀ᶠ k in atTop, β k = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
  have hmono : ∀ j, β k ≤ β (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact ih.trans (by rw [← add_assoc]; exact hN _ (by omega))
  have hle : β k ≤ 0 := by
    refine ge_of_tendsto hβ (eventually_atTop.2 ⟨k, fun j hj ↦ ?_⟩)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hmono i
  exact le_antisymm hle (h0 k)

/-- **Growth**: `β_{k+1} = r_k·β_k` with `r_k → ∞` and `β → 0` force `β = 0` eventually. -/
lemma n54_f_zero_of_growth {β r : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0)) (h0 : ∀ k, 0 ≤ β k)
    (hrec : ∀ᶠ k in atTop, r k * β k ≤ β (k + 1)) (hr : Tendsto r atTop atTop) :
    ∀ᶠ k in atTop, β k = 0 := by
  refine n54_f_zero_of_mono hβ ?_ h0
  filter_upwards [hrec, hr.eventually_ge_atTop 1] with k h1 h2
  nlinarith [h0 k]

/-- The terms of an absolutely convergent Laurent series tend to `0` at `+∞`. -/
lemma n54_f_tendsto_pos {a : ℤ → ℂ} {ρ : ℝ} (hs : Summable fun n ↦ ‖a n‖ * ρ ^ n) :
    Tendsto (fun k : ℕ ↦ ‖a k‖ * ρ ^ (k : ℤ)) atTop (𝓝 0) := by
  have h := hs.tendsto_cofinite_zero.comp (Nat.cast_injective.tendsto_cofinite)
  rwa [Nat.cofinite_eq_atTop] at h

/-- The terms of an absolutely convergent Laurent series tend to `0` at `−∞`. -/
lemma n54_f_tendsto_neg {a : ℤ → ℂ} {ρ : ℝ} (hs : Summable fun n ↦ ‖a n‖ * ρ ^ n) :
    Tendsto (fun k : ℕ ↦ ‖a (-k)‖ * ρ ^ (-(k : ℤ))) atTop (𝓝 0) := by
  have hi : Function.Injective fun k : ℕ ↦ -(k : ℤ) := fun i j h ↦ by simpa using h
  have h := hs.tendsto_cofinite_zero.comp hi.tendsto_cofinite
  rwa [Nat.cofinite_eq_atTop] at h

lemma n54_f_tendsto_pow {t : ℝ} (ht : 1 < t) : Tendsto (fun k : ℕ ↦ t ^ k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt ht

/-! ### Lemma U0, coefficient form -/

/-- **Lemma U0, coefficient form.** Let `|q| > 1`, `aₙ = qⁿ(1 + qⁿ)a_{n−1} + c·[n = 0]` for all
`n ∈ ℤ`, and `Σ‖aₙ‖ρⁿ < ∞` for some `ρ > 0`. Then `c = 0` and `a = 0`. -/
theorem n54_f_U0_coeff {q c : ℂ} (hq : 1 < ‖q‖) {a : ℤ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hrec : ∀ n : ℤ, a n = q ^ n * (1 + q ^ n) * a (n - 1) + if n = 0 then c else 0)
    (hs : Summable fun n ↦ ‖a n‖ * ρ ^ n) : c = 0 ∧ ∀ n, a n = 0 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  have hq1 : (0 : ℝ) < ‖q‖ := by linarith
  have hrec' : ∀ n : ℤ, n ≠ 0 → a n = q ^ n * (1 + q ^ n) * a (n - 1) := fun n hn ↦ by
    simpa [hn] using hrec n
  -- the factors `qⁿ(1 + qⁿ)` do not vanish for `n ≥ 0`
  have hfac : ∀ n : ℕ, q ^ (n : ℤ) * (1 + q ^ (n : ℤ)) ≠ 0 := by
    intro n
    refine mul_ne_zero (zpow_ne_zero _ hq0) fun h ↦ ?_
    have h1 : q ^ (n : ℤ) = -1 := by linear_combination h
    have h2 := congrArg norm h1
    rw [norm_zpow, norm_neg, norm_one, zpow_natCast] at h2
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; norm_num at h1
    · have := one_lt_pow₀ hq hn.ne'; linarith
  -- the positive side
  have hpos : ∀ n : ℕ, a n = 0 := by
    have hβ := n54_f_tendsto_pos hs
    have hev : ∀ᶠ k : ℕ in atTop, ‖a k‖ * ρ ^ (k : ℤ) = 0 := by
      refine n54_f_zero_of_growth hβ (fun k ↦ by positivity)
        (r := fun k ↦ ‖q‖ ^ (k + 1) * ‖1 + q ^ ((k + 1 : ℕ) : ℤ)‖ * ρ) ?_ ?_
      · refine Eventually.of_forall fun k ↦ le_of_eq ?_
        have h := hrec' ((k + 1 : ℕ) : ℤ) (by omega)
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at h
        rw [h, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, zpow_add₀ hρ.ne',
          zpow_one, norm_mul, norm_mul, norm_zpow, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
        ring
      · have ht := n54_f_tendsto_pow hq
        have h3 := ht.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun k : ℕ ↦ ‖q‖ ^ (k + 1) * (‖q‖ ^ (k + 1) + -1) * ρ) atTop atTop :=
          (h3.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) h3)).atTop_mul_const hρ
        refine tendsto_atTop_mono (fun k ↦ ?_) h2
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hρ.le
        have := norm_sub_norm_le (q ^ ((k + 1 : ℕ) : ℤ)) (-1)
        rw [norm_neg, norm_one, sub_neg_eq_add, norm_zpow, zpow_natCast] at this
        rw [add_comm (1 : ℂ)]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hz : ∀ k ≥ N, a k = 0 := fun k hk ↦ by
      have := hN k hk
      rcases mul_eq_zero.1 this with h | h
      · exact norm_eq_zero.1 h
      · exact absurd h (zpow_ne_zero _ hρ.ne')
    -- downward: `a_{n−1} = aₙ/(qⁿ(1 + qⁿ))` for `n ≥ 1`
    have hdown : ∀ j k, k + j ≥ N → a k = 0 := by
      intro j
      induction j with
      | zero => intro k hk; exact hz k (by omega)
      | succ j ih =>
        intro k hk
        have h1 := ih (k + 1) (by omega)
        have h2 := hrec' ((k + 1 : ℕ) : ℤ) (by omega)
        rw [h1, show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_left (hfac _)
    exact fun n ↦ hdown N n (by omega)
  -- the negative side
  have hneg : ∀ m : ℕ, 1 ≤ m → a (-m) = 0 := by
    have hβ := n54_f_tendsto_neg hs
    have hev : ∀ᶠ k : ℕ in atTop, ‖a (-k)‖ * ρ ^ (-(k : ℤ)) = 0 := by
      refine n54_f_zero_of_growth hβ (fun k ↦ by positivity)
        (r := fun k ↦ ‖q‖ ^ k / (2 * ρ)) ?_ ?_
      · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
        have h := hrec' (-(k : ℤ)) (by omega)
        rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
        have hb : ‖1 + q ^ (-(k : ℤ))‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_zpow, zpow_neg, zpow_natCast]
          have : 1 ≤ ‖q‖ ^ k := one_le_pow₀ hq.le
          have : (‖q‖ ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
          linarith
        have hn : ‖a (-k)‖ ≤ ‖q‖ ^ (-(k : ℤ)) * 2 * ‖a (-((k + 1 : ℕ) : ℤ))‖ := by
          rw [h, norm_mul, norm_mul, norm_zpow]
          gcongr
        set A := ‖a (-((k + 1 : ℕ) : ℤ))‖
        have hqk : 0 < ‖q‖ ^ k := by positivity
        have e1 : ρ ^ (-((k + 1 : ℕ) : ℤ)) = ρ ^ (-(k : ℤ)) / ρ := by
          rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) by push_cast; ring, zpow_add₀ hρ.ne',
            zpow_neg_one, div_eq_mul_inv]
        rw [e1, zpow_neg, zpow_natCast] at *
        have hρk : 0 < (ρ ^ k)⁻¹ := by positivity
        calc ‖q‖ ^ k / (2 * ρ) * (‖a (-k)‖ * (ρ ^ k)⁻¹)
            ≤ ‖q‖ ^ k / (2 * ρ) * ((‖q‖ ^ k)⁻¹ * 2 * A * (ρ ^ k)⁻¹) := by gcongr
          _ = A * ((ρ ^ k)⁻¹ / ρ) := by field_simp
      · exact (n54_f_tendsto_pow hq).atTop_div_const (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hz : ∀ k ≥ N, a (-k) = 0 := fun k hk ↦ by
      have := hN k hk
      rcases mul_eq_zero.1 this with h | h
      · exact norm_eq_zero.1 h
      · exact absurd h (zpow_ne_zero _ hρ.ne')
    -- upward: `a_{−m} = q^{−m}(1 + q^{−m})a_{−m−1}`
    have hup : ∀ j m, m + j ≥ N → 1 ≤ m → a (-m) = 0 := by
      intro j
      induction j with
      | zero => intro m hm _; exact hz m (by omega)
      | succ j ih =>
        intro m hm h1
        have h2 := hrec' (-(m : ℤ)) (by omega)
        rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
          ih (m + 1) (by omega) (by omega), mul_zero] at h2
        exact h2
    exact fun m hm ↦ hup N m (by omega) hm
  have h0 := hrec 0
  have hp0 : a 0 = 0 := by simpa using hpos 0
  rw [hp0, show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, hneg 1 le_rfl] at h0
  simp only [mul_zero, ite_true, zero_add] at h0
  refine ⟨h0.symm, fun n ↦ ?_⟩
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hpos m
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simpa using hpos 0
    · exact hneg m hm

lemma n54_f_sq_zpow (q : ℂ) (n : ℤ) : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- **Lemma U0** of v31. Let `|q| > 1` and `c ∈ ℂ`. If `y = Σ_{n∈ℤ} aₙzⁿ` converges on some
annulus and `y(z) − zq·y(zq) − zq²·y(zq²) = c`, then `c = 0` and `y = 0`.

Scope: Mathlib has no Laurent expansions; `y` is given by its coefficients `a : ℤ → ℂ`
(`y = n54_f_L a`). "Converges on an annulus and satisfies the equation" is: for some `ρ > 0` the
series converges absolutely at the radii `ρ`, `ρ|q|`, `ρ|q|²` (so that `y(z)`, `y(zq)`, `y(zq²)`
are defined for `|z| = ρ`), and the equation holds on the circle `|z| = ρ`. The conclusion
`y = 0` is that all coefficients vanish. The coefficient form (the recursion
`aₙ = qⁿ(1 + qⁿ)a_{n−1} + c·[n = 0]` with any `Σ‖aₙ‖ρⁿ < ∞`) is `n54_f_U0_coeff`.
[formalises: v31 Lemma U0] -/
theorem n54_f_lemmaU0 {q c : ℂ} (hq : 1 < ‖q‖) {a : ℤ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : Summable fun n ↦ ‖a n‖ * ρ ^ n) (h2 : Summable fun n ↦ ‖a n‖ * (ρ * ‖q‖) ^ n)
    (h3 : Summable fun n ↦ ‖a n‖ * (ρ * ‖q‖ ^ 2) ^ n)
    (heq : ∀ z : ℂ, ‖z‖ = ρ →
      n54_f_L a z - z * q * n54_f_L a (z * q) - z * q ^ 2 * n54_f_L a (z * q ^ 2) = c) :
    c = 0 ∧ ∀ n, a n = 0 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  set b : ℤ → ℂ := fun n ↦ a n - q * (a (n - 1) * q ^ (n - 1)) -
    q ^ 2 * (a (n - 1) * (q ^ 2) ^ (n - 1)) - if n = 0 then c else 0 with hb
  have hite : ∀ z : ℂ, HasSum (fun n : ℤ ↦ (if n = 0 then c else 0) * z ^ n) c := fun z ↦ by
    convert hasSum_ite_eq (0 : ℤ) c using 1
    funext n; split_ifs with h <;> simp [h]
  have hsb : Summable fun n ↦ ‖b n‖ * ρ ^ n := by
    have s1 := n54_f_summable_shift (w := q) hρ 1 h2
    have s2 := n54_f_summable_shift (w := q ^ 2) hρ 1 (by simpa [norm_pow] using h3)
    have s3 : Summable fun n : ℤ ↦ ‖(if n = 0 then c else 0 : ℂ)‖ * ρ ^ n :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
    refine (((h1.add (s1.mul_left ‖q‖)).add (s2.mul_left (‖q‖ ^ 2))).add s3).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [hb]
    have e := norm_sub_le (a n - q * (a (n - 1) * q ^ (n - 1)) -
      q ^ 2 * (a (n - 1) * (q ^ 2) ^ (n - 1))) (if n = 0 then c else 0)
    have e2 := norm_sub_le (a n - q * (a (n - 1) * q ^ (n - 1)))
      (q ^ 2 * (a (n - 1) * (q ^ 2) ^ (n - 1)))
    have e3 := norm_sub_le (a n) (q * (a (n - 1) * q ^ (n - 1)))
    rw [norm_mul] at e3; rw [norm_mul, norm_pow] at e2
    have hρn : 0 < ρ ^ n := zpow_pos hρ n
    nlinarith
  have hzero : ∀ z : ℂ, ‖z‖ = ρ → HasSum (fun n ↦ b n * z ^ n) 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    have H0 := n54_f_hasSum_L (a := a) (z := z) (by rwa [hz])
    have H1 := (n54_f_hasSum_shift (w := q) hz0 1 (by rwa [hz])).mul_left q
    have H2 := (n54_f_hasSum_shift (w := q ^ 2) hz0 1 (by rw [hz, norm_pow]; exact h3)).mul_left
      (q ^ 2)
    have H := ((H0.sub H1).sub H2).sub (hite z)
    have hv : n54_f_L a z - q * (z ^ (1 : ℤ) * n54_f_L a (z * q)) -
        q ^ 2 * (z ^ (1 : ℤ) * n54_f_L a (z * q ^ 2)) - c = 0 := by
      rw [zpow_one, ← heq z hz]; ring
    rw [hv] at H
    refine H.congr_fun fun n ↦ ?_
    simp only [hb]; ring
  have hbz : ∀ n, b n = 0 := laurent_coeff_eq_zero hρ hsb hzero
  refine n54_f_U0_coeff hq hρ (fun n ↦ ?_) h1
  have h := hbz n
  simp only [hb] at h
  have e1 : q * q ^ (n - 1) = q ^ n := by rw [zpow_sub_one₀ hq0]; field_simp
  have e2 : q ^ 2 * (q ^ 2) ^ (n - 1) = (q ^ n) ^ 2 := by
    rw [zpow_sub_one₀ (pow_ne_zero 2 hq0), n54_f_sq_zpow]; field_simp
  linear_combination h + a (n - 1) * e1 + a (n - 1) * e2

end MockTheta.N54
