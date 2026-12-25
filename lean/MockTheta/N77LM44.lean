module

public import MockTheta.N77IM44
public import QSeries.Analytic.GaussSumBound
import Mathlib.Tactic

/-!
# v166 Observation M44 (a) at the roots of odd order, and the whole Observation

At a primitive root of unity `ζ` of odd order `N` the radial limit of `σ_r = G(q^r)`
(`G(z) = Σ_m z^m q^{m(m−1)/2}/(−q)_m`) is the terminating sum
`a_r = 1 + Σ_{i<N} (−1)^i ζ^{r+i}(ζ^r; ζ)_i`. Lemma P162 of v168 needs a root of even order (the
factor `1 + ζ^M = 0` of `(−ζ; ζ)_M`); here the argument is different:

* at odd order no factor `1 + ζ^k` vanishes, and a block of `N` consecutive factors of `(−q; q)_m`
  is `Π_{s<N} (1 + ζ^{s+1}x) = 1 + x^N ≥ 1` up to a relative error `O(t)` per factor
  (`q = ζe^{−t}`, `x = e^{−Nlt}`). So `|(−q; q)_m| ≥ c(1 − Nt/c)^m`, and the Gaussian factor
  `|q|^{m(m−1)/2}` gives `|σ_r| ≤ K(1 + √(2π/t))` uniformly in `r` (`n77_ll_G_le`);
* the functional equation `σ_r + (1 − q^r)σ_{r+1} = 2` then gives `σ_m → 2` at every `m` with
  `ζ^m = 1` (since `|1 − q^m| ≤ mt`), and the limits of `σ_r` for smaller `r` follow downwards;
  the terminating sums satisfy the same recurrence `a_r + (1 − ζ^r)a_{r+1} = 2` with `a_m = 2`.

The argument works at roots of odd order only; with `n77_ii_M44a` (even order) it gives (a) at
every root of unity, and so the whole Observation (`n77_ll_obsM44`).
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N55 MockTheta.N57 MockTheta.N74 MockTheta.RK

/-- `‖1 + ωx‖ ≥ ‖1 + ω‖/2` for `‖ω‖ = 1` and `x ≥ 0`. -/
lemma n77_ll_norm_one_add_ge {ω : ℂ} (hω : ‖ω‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) :
    ‖1 + ω‖ / 2 ≤ ‖1 + ω * x‖ := by
  have h1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have h := Complex.sq_norm ω
    rw [hω, Complex.normSq_apply] at h
    nlinarith
  have hre := abs_le.1 (hω ▸ Complex.abs_re_le_norm ω)
  have key : ‖1 + ω‖ ^ 2 ≤ (2 * ‖1 + ω * x‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im]
    have hb : ω.im ^ 2 * x ^ 2 = (1 - ω.re ^ 2) * x ^ 2 := by rw [← h1]; ring
    rcases le_total 0 ω.re with h | h
    · nlinarith [mul_nonneg h hx0, sq_nonneg x]
    · nlinarith [sq_nonneg (x + ω.re),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * ω.re) (by linarith : (0 : ℝ) ≤ 1 + ω.re)]
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  linarith

/-- A block of `N` factors: `Π_{s<N} (1 + ζ^{s+1}x) = 1 + x^N` for `ζ` primitive of odd order. -/
lemma n77_ll_prod_block {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (x : ℂ) :
    ∏ s ∈ range N, (1 + ζ ^ (s + 1) * x) = 1 + x ^ N := by
  have hpos := hN.pos
  have hinj : ∀ i ∈ range N, ∀ j ∈ range N, ζ ^ i = ζ ^ j → i = j :=
    fun i hi j hj h ↦ hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) h
  have himg : (range N).image (fun s ↦ ζ ^ s) = Polynomial.nthRootsFinset N (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset hpos, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro i hi j hj h
      exact hinj i (by simpa using hi) j (by simpa using hj) h
  have h := hζ.pow_add_pow_eq_prod_add_mul (1 : ℂ) (ζ * x) hN
  rw [one_pow, mul_pow, hζ.pow_eq_one, one_mul, ← himg, prod_image hinj] at h
  rw [h]
  refine prod_congr rfl fun s _ ↦ ?_
  ring

lemma n77_ll_one_add_pow_ne {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℕ) :
    1 + ζ ^ k ≠ 0 := by
  intro h
  have h1 : ζ ^ k = -1 := by linear_combination h
  have h2 : (ζ ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [h1, hN.neg_one_pow] at h2
  norm_num at h2

/-- The constant `c = Π_{s<N} min(1, ‖1 + ζ^{s+1}‖/2)`. -/
def n77_ll_c (N : ℕ) (ζ : ℂ) : ℝ := ∏ s ∈ range N, min 1 (‖1 + ζ ^ (s + 1)‖ / 2)

lemma n77_ll_min_nonneg (ζ : ℂ) (s : ℕ) : 0 ≤ min 1 (‖1 + ζ ^ (s + 1)‖ / 2) :=
  le_min zero_le_one (by positivity)

lemma n77_ll_c_pos {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    0 < n77_ll_c N ζ :=
  prod_pos fun s _ ↦ lt_min one_pos
    (by have := norm_pos_iff.2 (n77_ll_one_add_pow_ne hN hζ (s + 1)); positivity)

lemma n77_ll_c_le_prefix {N : ℕ} (ζ : ℂ) {n : ℕ} (hn : n ≤ N) :
    n77_ll_c N ζ ≤ ∏ s ∈ range n, min 1 (‖1 + ζ ^ (s + 1)‖ / 2) := by
  unfold n77_ll_c
  rw [show N = n + (N - n) by omega, prod_range_add]
  exact mul_le_of_le_one_right (prod_nonneg fun s _ ↦ n77_ll_min_nonneg ζ s)
    (Finset.prod_le_one₀ (fun s _ ↦ n77_ll_min_nonneg ζ _) fun s _ ↦ min_le_left _ _)

lemma n77_ll_c_le {N : ℕ} (ζ : ℂ) {s : ℕ} (hs : s < N) :
    n77_ll_c N ζ ≤ ‖1 + ζ ^ (s + 1)‖ / 2 := by
  unfold n77_ll_c
  rw [← mul_prod_erase _ _ (mem_range.2 hs)]
  calc _ ≤ min 1 (‖1 + ζ ^ (s + 1)‖ / 2) * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun i _ ↦ n77_ll_min_nonneg ζ i)
          fun i _ ↦ min_le_left _ _) (n77_ll_min_nonneg ζ s)
    _ ≤ _ := by rw [mul_one]; exact min_le_right _ _

/-- The factors of `(−q; q)_m` at `q = ζρ`. -/
lemma n77_ll_poch_eq (ζ : ℂ) (ρ : ℝ) (m : ℕ) :
    qPochhammer (-(ζ * ρ)) (ζ * ρ) m = ∏ k ∈ range m, (1 + ζ ^ (k + 1) * (ρ : ℂ) ^ (k + 1)) := by
  unfold qPochhammer
  refine prod_congr rfl fun k _ ↦ ?_
  ring

lemma n77_ll_pow_block {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (l s : ℕ) :
    ζ ^ (N * l + s + 1) = ζ ^ (s + 1) := by
  rw [show N * l + s + 1 = N * l + (s + 1) by ring, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
    one_mul]

/-- One block of `N` factors of `(−q; q)_m`, `q = ζe^{−t}`, has norm at least `(1 − Nt/c)^N`. -/
lemma n77_ll_block_ge {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) (htc : N * t ≤ n77_ll_c N ζ / 2) (l : ℕ) :
    (1 - N * t / n77_ll_c N ζ) ^ N ≤ ∏ s ∈ range N,
      ‖1 + ζ ^ (N * l + s + 1) * ((Real.exp (-t) : ℝ) : ℂ) ^ (N * l + s + 1)‖ := by
  set c := n77_ll_c N ζ with hcdef
  have hc := n77_ll_c_pos hN hζ
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.pos.ne'
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set x : ℝ := ρ ^ (N * l) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hε : 0 ≤ 1 - N * t / c := by
    rw [sub_nonneg, div_le_one hc]; linarith
  -- each factor
  have hfac : ∀ s ∈ range N, ‖1 + ζ ^ (s + 1) * (x : ℂ)‖ * (1 - N * t / c) ≤
      ‖1 + ζ ^ (N * l + s + 1) * (ρ : ℂ) ^ (N * l + s + 1)‖ := by
    intro s hs
    have hsN := mem_range.1 hs
    have hω : ‖ζ ^ (s + 1)‖ = 1 := by rw [norm_pow, hζ1, one_pow]
    have ha : c ≤ ‖1 + ζ ^ (s + 1) * (x : ℂ)‖ :=
      (n77_ll_c_le ζ hsN).trans (n77_ll_norm_one_add_ge hω hx0)
    have hdecomp : 1 + ζ ^ (N * l + s + 1) * (ρ : ℂ) ^ (N * l + s + 1) =
        (1 + ζ ^ (s + 1) * (x : ℂ)) + ζ ^ (s + 1) * (x : ℂ) * ((ρ : ℂ) ^ (s + 1) - 1) := by
      rw [n77_ll_pow_block hζ, hx]; push_cast; ring
    have hsmall : ‖ζ ^ (s + 1) * (x : ℂ) * ((ρ : ℂ) ^ (s + 1) - 1)‖ ≤ N * t := by
      rw [norm_mul, norm_mul, hω, one_mul, Complex.norm_real, Real.norm_of_nonneg hx0,
        show (ρ : ℂ) ^ (s + 1) - 1 = ((ρ ^ (s + 1) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
          linarith [pow_le_one₀ (n := s + 1) hρ0.le hρ1])]
      have h1 : ρ ^ (s + 1) = Real.exp (-((s + 1 : ℕ) * t)) := by
        rw [hρ, ← Real.exp_nat_mul]; ring_nf
      have h2 := Real.add_one_le_exp (-((s + 1 : ℕ) * t))
      have h3 : ((s + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hsN
      have h4 : 0 ≤ 1 - ρ ^ (s + 1) := by linarith [pow_le_one₀ (n := s + 1) hρ0.le hρ1]
      calc x * -(ρ ^ (s + 1) - 1) ≤ 1 * (1 - ρ ^ (s + 1)) := by
            rw [neg_sub]; exact mul_le_mul_of_nonneg_right hx1 h4
        _ ≤ N * t := by rw [h1, one_mul]; nlinarith
    rw [hdecomp]
    have := norm_sub_le (1 + ζ ^ (s + 1) * (x : ℂ) +
      ζ ^ (s + 1) * (x : ℂ) * ((ρ : ℂ) ^ (s + 1) - 1)) (ζ ^ (s + 1) * (x : ℂ) *
        ((ρ : ℂ) ^ (s + 1) - 1))
    rw [add_sub_cancel_right] at this
    have hNt : 0 ≤ N * t := by positivity
    have : N * t ≤ ‖1 + ζ ^ (s + 1) * (x : ℂ)‖ * (N * t / c) := by
      rw [mul_div_assoc', le_div_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_right ha hNt]
    nlinarith
  have hprod : 1 ≤ ∏ s ∈ range N, ‖1 + ζ ^ (s + 1) * (x : ℂ)‖ := by
    rw [← norm_prod, n77_ll_prod_block hN hζ, ← ofReal_pow,
      show (1 : ℂ) + ((x ^ N : ℝ) : ℂ) = ((1 + x ^ N : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [pow_nonneg hx0 N]
  calc (1 - N * t / c) ^ N ≤ (∏ s ∈ range N, ‖1 + ζ ^ (s + 1) * (x : ℂ)‖) *
        (1 - N * t / c) ^ N := le_mul_of_one_le_left (pow_nonneg hε N) hprod
    _ = ∏ s ∈ range N, (‖1 + ζ ^ (s + 1) * (x : ℂ)‖ * (1 - N * t / c)) := by
        rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun s _ ↦ mul_nonneg (norm_nonneg _) hε) hfac

/-- `|(−q; q)_m| ≥ c(1 − Nt/c)^m` at `q = ζe^{−t}`, `ζ` primitive of odd order `N`. -/
lemma n77_ll_poch_ge {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) (htc : N * t ≤ n77_ll_c N ζ / 2) (m : ℕ) :
    n77_ll_c N ζ * (1 - N * t / n77_ll_c N ζ) ^ m ≤
      ‖qPochhammer (-(ζ * ((Real.exp (-t) : ℝ) : ℂ))) (ζ * ((Real.exp (-t) : ℝ) : ℂ)) m‖ := by
  set c := n77_ll_c N ζ with hcdef
  have hc := n77_ll_c_pos hN hζ
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.pos.ne'
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hε0 : 0 ≤ 1 - N * t / c := by rw [sub_nonneg, div_le_one hc]; linarith
  have hε1 : 1 - N * t / c ≤ 1 := by
    have : 0 ≤ N * t / c := by positivity
    linarith
  rw [n77_ll_poch_eq]
  have hfull : ∀ j : ℕ, (1 - N * t / c) ^ (N * j) ≤
      ‖∏ k ∈ range (N * j), (1 + ζ ^ (k + 1) * (ρ : ℂ) ^ (k + 1))‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N * (j + 1) = N * j + N by ring, prod_range_add, norm_mul, pow_add,
        norm_prod (range N)]
      exact mul_le_mul ih (n77_ll_block_ge hN hζ ht htc j) (pow_nonneg hε0 _) (norm_nonneg _)
  have hpart : ∀ j n : ℕ, n ≤ N →
      c ≤ ‖∏ s ∈ range n, (1 + ζ ^ (N * j + s + 1) * (ρ : ℂ) ^ (N * j + s + 1))‖ := by
    intro j n hn
    rw [norm_prod]
    refine (n77_ll_c_le_prefix ζ hn).trans (prod_le_prod₀ (fun s _ ↦ n77_ll_min_nonneg ζ s) ?_)
    intro s _
    refine (min_le_right _ _).trans ?_
    have hω : ‖ζ ^ (s + 1)‖ = 1 := by rw [norm_pow, hζ1, one_pow]
    have := n77_ll_norm_one_add_ge hω (x := ρ ^ (N * j + s + 1)) (by positivity)
    rw [n77_ll_pow_block hζ]
    push_cast at this
    exact this
  have hm := Nat.div_add_mod m N
  have hmod : m % N ≤ N := (Nat.mod_lt _ hN.pos).le
  rw [← hm, prod_range_add, norm_mul]
  calc c * (1 - N * t / c) ^ (N * (m / N) + m % N) ≤ (1 - N * t / c) ^ (N * (m / N)) * c := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1 (by omega)) hc.le
    _ ≤ _ := mul_le_mul (hfull _) (hpart _ _ hmod) hc.le (norm_nonneg _)

/-- `|σ_r| = |G(q^r)| ≤ K(1 + √(2π/t))` uniformly in `r ≥ 0`, at `q = ζe^{−t}`, `0 < t ≤ t₁`. -/
lemma n77_ll_G_le {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ K t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ r : ℕ,
      ‖n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)‖ ≤ K * (1 + √(2 * π / t)) := by
  set c := n77_ll_c N ζ with hcdef
  have hc := n77_ll_c_pos hN hζ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.pos
  set B := 2 * N / c with hB
  refine ⟨c⁻¹ * Real.exp ((1 / 2 + B) ^ 2 / 2), min 1 (c / (2 * N)), by positivity, ?_⟩
  intro t ht ht₁ r
  have ht1 : t ≤ 1 := ht₁.trans (min_le_left _ _)
  have htc : N * t ≤ c / 2 := by
    have := ht₁.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set ρ := Real.exp (-t) with hρ
  have hce : cexp (-(t : ℂ)) = (ρ : ℂ) := by rw [hρ, Complex.ofReal_exp, ofReal_neg]
  rw [hce]
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.pos.ne'
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hqn : ‖ζ * (ρ : ℂ)‖ = ρ := by
    rw [norm_mul, hζ1, one_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hq : ‖ζ * (ρ : ℂ)‖ < 1 := by rw [hqn]; exact hρ1
  set ε := N * t / c with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by rw [hεdef, div_le_iff₀ hc]; linarith
  have hexp : Real.exp (-(2 * ε)) ≤ 1 - ε := by
    calc Real.exp (-(2 * ε)) = (Real.exp (2 * ε))⁻¹ := Real.exp_neg _
      _ ≤ (1 + 2 * ε)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * ε)])
      _ ≤ 1 - ε := by
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
          nlinarith
  have hterm : ∀ m : ℕ, ‖n55d_Gterm (ζ * (ρ : ℂ)) ((ζ * (ρ : ℂ)) ^ r) m‖ ≤
      c⁻¹ * Real.exp (-(t / 2) * m ^ 2 + (1 / 2 + B) * t * m) := by
    intro m
    have hP := n77_ll_poch_ge hN hζ ht htc m
    have h1e : 0 < 1 - ε := by linarith
    have hPpos : 0 < c * (1 - ε) ^ m := by positivity
    rw [n55d_Gterm, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, hqn]
    have h1 : (ρ ^ r) ^ m ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hρ0.le hρ1.le)
    have h2 : ρ ^ m.choose 2 = Real.exp (-(t / 2) * m ^ 2 + t / 2 * m) := by
      rw [hρ, ← Real.exp_nat_mul, Nat.cast_choose_two]
      ring_nf
    have h3 : ((1 - ε) ^ m)⁻¹ ≤ Real.exp (B * t * m) := by
      have h4 : Real.exp (-(2 * ε)) ^ m ≤ (1 - ε) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp m
      rw [← Real.exp_nat_mul] at h4
      have hB' : B * t * m = -(m * -(2 * ε)) := by
        rw [hB, hεdef]
        ring
      rw [hB', Real.exp_neg]
      exact inv_anti₀ (by positivity) h4
    calc _ ≤ 1 * ρ ^ m.choose 2 / (c * (1 - ε) ^ m) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) hPpos hP
      _ = c⁻¹ * (ρ ^ m.choose 2 * ((1 - ε) ^ m)⁻¹) := by
          rw [one_mul, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ c⁻¹ * (Real.exp (-(t / 2) * m ^ 2 + t / 2 * m) * Real.exp (B * t * m)) := by
          rw [h2]
          gcongr
      _ = _ := by
          rw [← Real.exp_add]
          ring_nf
  obtain ⟨hs, hsum⟩ := tsum_exp_quad_le (ε := t / 2) (by positivity) ((1 / 2 + B) * t)
  have hsumm : Summable fun m : ℕ ↦ ‖n55d_Gterm (ζ * (ρ : ℂ)) ((ζ * (ρ : ℂ)) ^ r) m‖ :=
    n55d_summable_norm_Gterm hq _
  have e1 : π / (t / 2) = 2 * π / t := by field_simp
  have e2 : ((1 / 2 + B) * t) ^ 2 / (4 * (t / 2)) ≤ (1 / 2 + B) ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : t ^ 2 ≤ t) (sq_nonneg (1 / 2 + B))]
  rw [n55d_G_eq_tsum]
  calc ‖∑' m, n55d_Gterm (ζ * (ρ : ℂ)) ((ζ * (ρ : ℂ)) ^ r) m‖
      ≤ ∑' m, ‖n55d_Gterm (ζ * (ρ : ℂ)) ((ζ * (ρ : ℂ)) ^ r) m‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' m : ℕ, c⁻¹ * Real.exp (-(t / 2) * m ^ 2 + (1 / 2 + B) * t * m) :=
        hsumm.tsum_le_tsum hterm (hs.mul_left _)
    _ = c⁻¹ * ∑' m : ℕ, Real.exp (-(t / 2) * m ^ 2 + (1 / 2 + B) * t * m) := tsum_mul_left
    _ ≤ c⁻¹ * ((1 + √(π / (t / 2))) * Real.exp (((1 / 2 + B) * t) ^ 2 / (4 * (t / 2)))) := by
        gcongr
    _ ≤ c⁻¹ * Real.exp ((1 / 2 + B) ^ 2 / 2) * (1 + √(2 * π / t)) := by
        rw [e1, mul_comm (1 + _) _, ← mul_assoc]
        gcongr

/-- The terminating sum `a_r = 1 + Σ_{i<N} (−1)^i ζ^{r+i}(ζ^r; ζ)_i`. -/
def n77_ll_a (ζ : ℂ) (N r : ℕ) : ℂ :=
  1 + ∑ i ∈ range N, (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i

lemma n77_ll_poch_root_zero {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζN : ζ ^ N = 1) (r : ℕ) :
    qPochhammer (ζ ^ r) ζ N = 0 := by
  unfold qPochhammer
  have hr : ζ ^ r = ζ ^ (r % N) := by
    conv_lhs => rw [← Nat.div_add_mod r N, pow_add, pow_mul, hζN, one_pow, one_mul]
  by_cases h0 : r % N = 0
  · refine prod_eq_zero (mem_range.2 hN) ?_
    rw [hr, h0]
    simp
  · have hlt := Nat.mod_lt r hN
    refine prod_eq_zero (i := N - r % N) (mem_range.2 (by omega)) ?_
    rw [hr, ← pow_add, show r % N + (N - r % N) = N by omega, hζN, sub_self]

/-- The recurrence `a_r + (1 − ζ^r)a_{r+1} = 2` of the terminating sums (`ζ^N = 1`). -/
lemma n77_ll_a_rec {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζN : ζ ^ N = 1) (r : ℕ) :
    n77_ll_a ζ N r + (1 - ζ ^ r) * n77_ll_a ζ N (r + 1) = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have e1 : ∑ i ∈ range (n + 1), (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i =
      ζ ^ r + ∑ i ∈ range n,
        (-1) ^ (i + 1) * ζ ^ (r + (i + 1)) * qPochhammer (ζ ^ r) ζ (i + 1) := by
    rw [sum_range_succ', qPochhammer_zero]
    ring
  have e2 : (1 - ζ ^ r) * ∑ i ∈ range (n + 1),
      (-1) ^ i * ζ ^ (r + 1 + i) * qPochhammer (ζ ^ (r + 1)) ζ i =
      ∑ i ∈ range n, (-1) ^ i * ζ ^ (r + 1 + i) * qPochhammer (ζ ^ r) ζ (i + 1) := by
    rw [mul_sum, sum_range_succ]
    have hz := n77_ll_poch_root_zero hN hζN r
    rw [qPochhammer_succ, ← pow_succ] at hz
    have hlast :
        (1 - ζ ^ r) * ((-1) ^ n * ζ ^ (r + 1 + n) * qPochhammer (ζ ^ (r + 1)) ζ n) = 0 := by
      rw [show (1 - ζ ^ r) * ((-1) ^ n * ζ ^ (r + 1 + n) * qPochhammer (ζ ^ (r + 1)) ζ n) =
        (-1) ^ n * ζ ^ (r + 1 + n) * ((1 - ζ ^ r) * qPochhammer (ζ ^ (r + 1)) ζ n) by ring, hz,
        mul_zero]
    rw [hlast, add_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [qPochhammer_succ, ← pow_succ]
    ring
  have e3 : ∑ i ∈ range n, (-1) ^ (i + 1) * ζ ^ (r + (i + 1)) * qPochhammer (ζ ^ r) ζ (i + 1) =
      -∑ i ∈ range n, (-1) ^ i * ζ ^ (r + 1 + i) * qPochhammer (ζ ^ r) ζ (i + 1) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, show r + (i + 1) = r + 1 + i by ring]
    ring
  unfold n77_ll_a
  rw [e1, mul_add, e2, e3]
  ring

lemma n77_ll_feq_t {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) (r : ℕ) :
    n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r) =
      2 - (1 - (ζ * cexp (-t)) ^ r) * n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ (r + 1)) := by
  have hq : ‖ζ * cexp (-t)‖ < 1 := by
    rw [norm_mul, hζ1, one_mul, Complex.norm_exp, neg_re, ofReal_re, Real.exp_lt_one_iff]
    linarith
  have := n55d_G_feq hq ((ζ * cexp (-t)) ^ r)
  rw [← pow_succ] at this
  linear_combination this

/-- **v166 Observation M44 (a) at the roots of odd order.** For a primitive root of unity `ζ` of
odd order `N` and `r ≥ 0`, the radial limit of `σ_r(q) = G(q^r)` at `ζ` (`q = ζe^{−t}`,
`t → 0+`) is the terminating sum `1 + Σ_{i<N} (−1)^i ζ^{r+i}(ζ^r; ζ)_i`. -/
theorem n77_ll_M44a_odd {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (r : ℕ) :
    Tendsto (fun t : ℝ ↦ n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)) (𝓝[>] 0)
      (𝓝 (1 + ∑ i ∈ range N, (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i)) := by
  have hNpos := hN.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hNpos.ne'
  obtain ⟨K, t₁, ht₁, hK⟩ := n77_ll_G_le hN hζ
  have hq : Tendsto (fun t : ℝ ↦ ζ * cexp (-t)) (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ ↦ ζ * cexp (-(t : ℂ)) := by fun_prop
    have h0 := this.tendsto 0
    simp only [ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hbase : ∀ m : ℕ, ζ ^ m = 1 → Tendsto (fun t : ℝ ↦
      n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ m)) (𝓝[>] 0) (𝓝 2) := by
    intro m hm
    have hg : Tendsto (fun t : ℝ ↦ m * K * (t + √(2 * π) * √t)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ ↦ m * K * (t + √(2 * π) * √t) := by fun_prop
      have h0 := this.tendsto 0
      simp only [Real.sqrt_zero, mul_zero, add_zero] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hg
    filter_upwards [Ioo_mem_nhdsGT ht₁] with t ht
    have ht0 : 0 < t := ht.1
    rw [n77_ll_feq_t hζ1 ht0 m]
    have hqm : (ζ * cexp (-(t : ℂ))) ^ m = ((Real.exp (-(m * t)) : ℝ) : ℂ) := by
      rw [mul_pow, hm, one_mul, ← Complex.exp_nat_mul, Complex.ofReal_exp]
      push_cast
      ring_nf
    have h1 : ‖1 - (ζ * cexp (-(t : ℂ))) ^ m‖ ≤ m * t := by
      rw [hqm, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
      linarith [Real.add_one_le_exp (-(m * t))]
    have h2 := hK t ht0 ht.2.le (m + 1)
    have hK0 : 0 ≤ K :=
      (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans h2)
    have e : t * √(2 * π / t) = √(2 * π) * √t := by
      rw [Real.sqrt_div (by positivity)]
      have hst : 0 < √t := Real.sqrt_pos.2 ht0
      have h := Real.mul_self_sqrt ht0.le
      field_simp
      linarith
    calc ‖2 - (1 - (ζ * cexp (-(t : ℂ))) ^ m) * n55d_G (ζ * cexp (-(t : ℂ)))
          ((ζ * cexp (-(t : ℂ))) ^ (m + 1)) - 2‖
        = ‖1 - (ζ * cexp (-(t : ℂ))) ^ m‖ *
            ‖n55d_G (ζ * cexp (-(t : ℂ))) ((ζ * cexp (-(t : ℂ))) ^ (m + 1))‖ := by
          rw [show ∀ a b : ℂ, 2 - a * b - 2 = -(a * b) by intros; ring, norm_neg, norm_mul]
      _ ≤ (m * t) * (K * (1 + √(2 * π / t))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = m * K * (t + √(2 * π) * √t) := by rw [← e]; ring
  have hstep : ∀ (r : ℕ) (L : ℂ), Tendsto (fun t : ℝ ↦
      n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ (r + 1))) (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun t : ℝ ↦ n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)) (𝓝[>] 0)
        (𝓝 (2 - (1 - ζ ^ r) * L)) := by
    intro r L hL
    have hc := tendsto_const_nhds (x := (2 : ℂ)).sub
      ((tendsto_const_nhds (x := (1 : ℂ)).sub (hq.pow r)).mul hL)
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (n77_ll_feq_t hζ1 ht r).symm
  set m := N * (r / N + 1) with hmdef
  have hm : ζ ^ m = 1 := by rw [hmdef, pow_mul, hζ.pow_eq_one, one_pow]
  have hrm : r ≤ m := by
    have h1 := Nat.div_add_mod r N
    have h2 := Nat.mod_lt r hNpos
    have h3 : m = N * (r / N) + N := by rw [hmdef]; ring
    omega
  have key : ∀ d, d ≤ m → Tendsto (fun t : ℝ ↦
      n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ (m - d))) (𝓝[>] 0) (𝓝 (n77_ll_a ζ N (m - d))) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := n77_ll_a_rec hNpos hζ.pow_eq_one m
      rw [hm, sub_self, zero_mul, add_zero] at h
      simp only [Nat.sub_zero, h]
      exact hbase m hm
    | succ d ih =>
      intro hd
      have h := hstep (m - (d + 1)) (n77_ll_a ζ N (m - d))
        (by rw [show m - (d + 1) + 1 = m - d by omega]; exact ih (by omega))
      have hrec := n77_ll_a_rec hNpos hζ.pow_eq_one (m - (d + 1))
      rw [show m - (d + 1) + 1 = m - d by omega] at hrec
      convert h using 2
      linear_combination hrec
  have := key (m - r) (by omega)
  rw [show m - (m - r) = r by omega] at this
  exact this

/-- **v166 Observation M44 (a)** at every root of unity: for a primitive root of unity `ζ` of
order `n ≥ 1` and `r ≥ 0`, the radial limit of `σ_r = G(q^r)` at `ζ` is the terminating sum
`1 + Σ_{i<n} (−1)^i ζ^{r+i}(ζ^r; ζ)_i`. -/
theorem n77_ll_M44a {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (r : ℕ) :
    Tendsto (fun t : ℝ ↦ n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)) (𝓝[>] 0)
      (𝓝 (1 + ∑ i ∈ range n, (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i)) := by
  rcases Nat.even_or_odd n with ⟨M, rfl⟩ | h
  · rw [show M + M = 2 * M by ring] at hζ ⊢
    exact n77_ii_M44a hζ (by omega) r
  · exact n77_ll_M44a_odd h hζ r

/-- **v166 Observation M44.** (a) For a primitive root of unity `ζ` of any order `n ≥ 1` and
`r ≥ 0`, the radial limit of `σ_r(q) = G(q^r)` at `ζ` is the terminating sum
`1 + Σ_{i<n} (−1)^i ζ^{r+i}(ζ^r; ζ)_i` (the sum of Lemma P159 (iii) at even order). (b) At every
root of even order `2M` the expansion of Theorem 158 for `d259 = 𝔉_B(1, 0)` holds: with
`q = ζe^{−t}`, `|d259 + 2Σ_{j=1}^{J}(−q; q)_{j−1}Φ(−2j)| ≤ C t^{⌊(J+M)/(2M)⌋ − 2}e^{H/t}`.

Scope: radial limits along `q = ζe^{−t}`, `t → 0+`; (a) at even order is `n77_ii_M44a`, at odd
order `n77_ll_M44a_odd` (a uniform bound `|σ_r| = O(t^{−1/2})` and the functional equation of
`G`); (b) is `n74_a_M44` (Theorem 160 of v168), as in `n77_ii_obsM44`.
[formalises: v166 Observation M44] -/
theorem n77_ll_obsM44 :
    (∀ {n : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ n → 0 < n → ∀ r : ℕ,
      Tendsto (fun t : ℝ ↦ n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)) (𝓝[>] 0)
        (𝓝 (1 + ∑ i ∈ range n, (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i))) ∧
    ∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
    ∀ J : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB ζ t 1 0 + 2 * ∑ j ∈ range J,
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - (1 : ℕ))) *
            n74_a_Phi ζ t ((0 : ℕ) - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 2 * Real.exp (n74_a_H M / t) :=
  ⟨fun hζ hn r ↦ n77_ll_M44a hζ hn r, fun hζ hM ↦ (n77_ii_obsM44 hζ hM).2⟩

end MockTheta.N77
