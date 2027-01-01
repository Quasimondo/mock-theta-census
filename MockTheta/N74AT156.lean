module

public import MockTheta.K159P155
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# v165 Theorem 156: the radial limit at a root of unity of odd order (two factors `1/(−q)`)

For `N` odd, `ζ` a primitive `N`-th root of unity and a positive definite form, the terms of
`f(ρζ) = Σ s₁^m s₂^n (ρζ)^{E(m,n)}/((−q; q)_m(−q; q)_n)` are bounded by `Cθ^{⌊m/N⌋+⌊n/N⌋}`
uniformly for `ρ₀ ≤ ρ < 1`; so `f` is bounded on the radius and `f(ρζ) → f°(ζ)` (Lemma P155,
`MockTheta.K159.lemmaP155`).

The proof follows the text, with a simpler step (4): with `z = ρ^{N²}` and `u = z^{b+1}`, the
`b`-th block contributes `z^{λ(2b+1)}/|B_b| ≤ u^λ/(1 + u − η) ≤ θ`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.K159

variable {N : ℕ} {ζ : ℂ}

/-- The terms `s₁^m s₂^n q^{E(m,n)}/((−q; q)_m(−q; q)_n)` of `f(q)`. At `q = ζ` they are
`kf_term`. -/
def n74_a_ft (q s₁ s₂ : ℂ) (a b c d e : ℤ) (p : ℕ × ℕ) : ℂ :=
  s₁ ^ p.1 * s₂ ^ p.2 * q ^ kf_E a b c d e p.1 p.2 /
    (qPochhammer (-q) q p.1 * qPochhammer (-q) q p.2)

lemma n74_a_poch_eq (q : ℂ) (n : ℕ) :
    qPochhammer (-q) q n = ∏ i ∈ range n, (1 + q ^ (i + 1)) :=
  prod_congr rfl fun i _ ↦ by ring

/-- Step (1): `|Π(1 + uᵢ) − Π(1 + vᵢ)| ≤ 2^{#s}Σ|uᵢ − vᵢ|` for `|uᵢ|, |vᵢ| ≤ 1`. -/
lemma n74_a_prod_sub_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, (1 + v i)‖ ≤ 2 ^ s.card ∧
    ‖∏ i ∈ s, (1 + u i) - ∏ i ∈ s, (1 + v i)‖ ≤ 2 ^ s.card * ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi ↦ hu i (mem_insert_of_mem hi))
      (fun i hi ↦ hv i (mem_insert_of_mem hi))
    have hux := hu x (mem_insert_self x s)
    have hvx := hv x (mem_insert_self x s)
    rw [prod_insert hx, prod_insert hx, sum_insert hx, card_insert_of_notMem hx, pow_succ]
    have h1v : ‖1 + v x‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h1u : ‖1 + u x‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : (0 : ℝ) ≤ 2 ^ s.card := by positivity
    constructor
    · rw [norm_mul]
      have := mul_le_mul h1v ih1 (norm_nonneg _) (by norm_num)
      linarith
    · have e : (1 + u x) * ∏ i ∈ s, (1 + u i) - (1 + v x) * ∏ i ∈ s, (1 + v i) =
          (1 + u x) * (∏ i ∈ s, (1 + u i) - ∏ i ∈ s, (1 + v i)) +
            (u x - v x) * ∏ i ∈ s, (1 + v i) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hS : 0 ≤ ∑ i ∈ s, ‖u i - v i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
      have h3 := mul_le_mul h1u ih2 (norm_nonneg _) (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left ih1 (norm_nonneg (u x - v x))
      nlinarith [norm_nonneg (u x - v x)]

lemma n74_a_prod_roots_succ (hodd : Odd N) (h : IsPrimitiveRoot ζ N) :
    ∏ i ∈ range N, (Polynomial.X - Polynomial.C (ζ ^ (i + 1))) =
      (Polynomial.X ^ N - 1 : Polynomial ℂ) := by
  have h1 := prod_range_succ' (fun i ↦ (Polynomial.X - Polynomial.C (ζ ^ i) : Polynomial ℂ)) N
  rw [prod_range_succ, h.pow_eq_one, pow_zero, kf_prod_roots hodd.pos h] at h1
  exact (mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero 1) h1).symm

/-- `Π_{i=1}^{N}(1 + wζ^i) = 1 + w^N` for `N` odd. -/
lemma n74_a_prod_one_add (hodd : Odd N) (h : IsPrimitiveRoot ζ N) (w : ℂ) :
    ∏ i ∈ range N, (1 + w * ζ ^ (i + 1)) = 1 + w ^ N := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hodd.pos.ne']
  have e := congrArg (Polynomial.eval (-w⁻¹)) (n74_a_prod_roots_succ hodd h)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one] at e
  have h1 : ∏ i ∈ range N, (1 + w * ζ ^ (i + 1)) =
      ∏ i ∈ range N, ((-w) * (-w⁻¹ - ζ ^ (i + 1))) :=
    prod_congr rfl fun i _ ↦ by field_simp; ring
  rw [h1, prod_mul_distrib, e, prod_const, card_range, mul_sub, ← mul_pow,
    show -w * -w⁻¹ = 1 by field_simp, one_pow, hodd.neg_pow]
  ring

/-- Step (3): `|1 + wζ^j| ≥ c > 0` for `0 ≤ w ≤ 1`. -/
lemma n74_a_one_add_lower (hodd : Odd N) (h : IsPrimitiveRoot ζ N) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (j : ℕ) (w : ℝ), 0 ≤ w → w ≤ 1 → c ≤ ‖1 + (w : ℂ) * ζ ^ j‖ := by
  set g : ℕ → ℝ := fun i ↦ 1 - (min (ζ ^ i).re 0) ^ 2
  have hN : 0 < N := hodd.pos
  have hn1 : ‖ζ‖ = 1 := h.norm'_eq_one hN.ne'
  have hg : ∀ i, 0 < g i ∧ g i ≤ 1 ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 → g i ≤ ‖1 + (w : ℂ) * ζ ^ i‖ ^ 2 := by
    intro i
    have hv : (ζ ^ i).re ^ 2 + (ζ ^ i).im ^ 2 = 1 := by
      have h1 : ‖ζ ^ i‖ = 1 := by rw [norm_pow, hn1, one_pow]
      have h2 := Complex.sq_norm (ζ ^ i)
      rw [h1, Complex.normSq_apply] at h2
      nlinarith
    have hne : ζ ^ i ≠ -1 := fun h1 ↦ kf_one_add_ne hodd h i (by rw [h1]; ring)
    have hre : -1 < (ζ ^ i).re := by
      by_contra hc
      have h1 : (ζ ^ i).re = -1 := by nlinarith [sq_nonneg (ζ ^ i).im]
      have h2 : (ζ ^ i).im = 0 := by nlinarith [sq_nonneg (ζ ^ i).im]
      exact hne (Complex.ext (by simp [h1]) (by simp [h2]))
    refine ⟨?_, ?_, fun w hw0 hw1 ↦ ?_⟩
    · simp only [g]
      have : -1 < min (ζ ^ i).re 0 := lt_min hre (by norm_num)
      nlinarith [min_le_right (ζ ^ i).re 0]
    · simp only [g]; nlinarith [sq_nonneg (min (ζ ^ i).re 0)]
    · rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
        Complex.one_im, Complex.im_ofReal_mul, g]
      rcases le_total 0 (ζ ^ i).re with h0 | h0
      · rw [min_eq_right h0]; nlinarith [sq_nonneg (w * (ζ ^ i).im), mul_nonneg hw0 h0]
      · rw [min_eq_left h0]; nlinarith [sq_nonneg (w + (ζ ^ i).re)]
  obtain ⟨i₀, -, hi₀⟩ := (range N).exists_min_image g (nonempty_range_iff.2 hN.ne')
  refine ⟨√(g i₀), Real.sqrt_pos.2 (hg i₀).1,
    (Real.sqrt_le_sqrt (hg i₀).2.1).trans_eq Real.sqrt_one, fun j w hw0 hw1 ↦ ?_⟩
  have hj : ζ ^ j = ζ ^ (j % N) := by
    conv_lhs => rw [← Nat.div_add_mod j N, pow_add, pow_mul, h.pow_eq_one, one_pow, one_mul]
  rw [hj]
  calc √(g i₀) ≤ √(g (j % N)) := Real.sqrt_le_sqrt (hi₀ _ (mem_range.2 (Nat.mod_lt j hN)))
    _ ≤ √(‖1 + (w : ℂ) * ζ ^ (j % N)‖ ^ 2) := Real.sqrt_le_sqrt ((hg _).2.2 w hw0 hw1)
    _ = _ := Real.sqrt_sq (norm_nonneg _)

/-- Step (2): `|B_k| ≥ 1 + ρ^{(kN+1)N} − N2^N(1 − ρ^N)` for the block
`B_k = Π_{i=1}^{N}(1 + q^{kN+i})`, `q = ρζ`. -/
lemma n74_a_block (hodd : Odd N) (h : IsPrimitiveRoot ζ N) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (k : ℕ) :
    1 + ρ ^ ((N * k + 1) * N) - N * 2 ^ N * (1 - ρ ^ N) ≤
      ‖∏ i ∈ range N, (1 + ((ρ : ℂ) * ζ) ^ (N * k + i + 1))‖ := by
  set w : ℝ := ρ ^ (N * k + 1)
  have hn1 : ‖ζ‖ = 1 := h.norm'_eq_one hodd.pos.ne'
  have hterm : ∀ i, ((ρ : ℂ) * ζ) ^ (N * k + i + 1) =
      ((ρ ^ (N * k + i + 1) : ℝ) : ℂ) * ζ ^ (i + 1) := by
    intro i
    rw [mul_pow, show N * k + i + 1 = N * k + (i + 1) by ring, pow_add ζ, pow_mul,
      h.pow_eq_one, one_pow, one_mul]
    push_cast; ring
  have hwle : ∀ i, ρ ^ (N * k + i + 1) ≤ w := fun i ↦
    pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  obtain ⟨-, hdiff⟩ := n74_a_prod_sub_le (range N)
    (fun i ↦ ((ρ ^ (N * k + i + 1) : ℝ) : ℂ) * ζ ^ (i + 1)) (fun i ↦ (w : ℂ) * ζ ^ (i + 1))
    (fun i _ ↦ by
      rw [norm_mul, norm_pow, hn1, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ hρ0 hρ1)
    (fun i _ ↦ by
      rw [norm_mul, norm_pow, hn1, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ hρ0 hρ1)
  rw [n74_a_prod_one_add hodd h, card_range] at hdiff
  have hsum : ∑ i ∈ range N, ‖((ρ ^ (N * k + i + 1) : ℝ) : ℂ) * ζ ^ (i + 1) -
      (w : ℂ) * ζ ^ (i + 1)‖ ≤ N * (1 - ρ ^ N) := by
    have : ∀ i ∈ range N, ‖((ρ ^ (N * k + i + 1) : ℝ) : ℂ) * ζ ^ (i + 1) -
        (w : ℂ) * ζ ^ (i + 1)‖ ≤ 1 - ρ ^ N := by
      intro i hi
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_pow, hn1, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hwle i])]
      have hi' : i < N := mem_range.1 hi
      have e : w - ρ ^ (N * k + i + 1) = w * (1 - ρ ^ i) := by
        simp only [w]; rw [show N * k + i + 1 = N * k + 1 + i by ring, pow_add]; ring
      rw [e]
      have hw1 : w ≤ 1 := pow_le_one₀ hρ0 hρ1
      have hρi : ρ ^ N ≤ ρ ^ i := pow_le_pow_of_le_one hρ0 hρ1 hi'.le
      have hρi1 : ρ ^ i ≤ 1 := pow_le_one₀ hρ0 hρ1
      nlinarith [pow_nonneg hρ0 (N * k + 1)]
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h1w : ‖1 + (w : ℂ) ^ N‖ = 1 + ρ ^ ((N * k + 1) * N) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← pow_mul]
  rw [prod_congr rfl fun i _ ↦ by rw [hterm i]]
  have h3 := norm_sub_norm_le (1 + (w : ℂ) ^ N)
    (∏ i ∈ range N, (1 + ((ρ ^ (N * k + i + 1) : ℝ) : ℂ) * ζ ^ (i + 1)))
  rw [norm_sub_rev] at h3
  have h4 : (0 : ℝ) ≤ 2 ^ N := by positivity
  have h5 := mul_le_mul_of_nonneg_left hsum h4
  rw [h1w] at h3
  nlinarith

/-- The scalar inequality behind step (4): `u^λ ≤ θ(1 + u − η)` on `[0, 1]`. -/
lemma n74_a_scalar {lam η u : ℝ} (hlam : 0 < lam) (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hηl : (2 * η) ^ lam ≤ 1 / 2) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ lam ≤ max (1 / (1 + η)) (2 / 3) * (1 + u - η) := by
  rcases le_total (2 * η) u with h2 | h2
  · have h1 : u ^ lam ≤ 1 := Real.rpow_le_one hu0 hu1 hlam.le
    have : 1 / (1 + η) * (1 + u - η) ≥ 1 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by linarith)]; linarith
    nlinarith [le_max_left (1 / (1 + η)) (2 / 3)]
  · have h1 : u ^ lam ≤ (2 * η) ^ lam := Real.rpow_le_rpow hu0 h2 hlam.le
    nlinarith [le_max_right (1 / (1 + η)) (2 / 3)]

/-- Steps (2)–(4): `ρ^{λm²}c^N ≤ θ^{⌊m/N⌋}|(−q; q)_m|` for `ρ₀ ≤ ρ ≤ 1`, `q = ρζ`. -/
lemma n74_a_poch_lower (hodd : Odd N) (h : IsPrimitiveRoot ζ N) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ₀ θ c : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < c ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ∀ m : ℕ, ρ ^ (lam * m ^ 2) * c ^ N ≤
        θ ^ (m / N) * ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) m‖ := by
  have hN : 0 < N := hodd.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, hc0, hc1, hc⟩ := n74_a_one_add_lower hodd h
  set η := min (1 / 4) ((1 / 2 : ℝ) ^ lam⁻¹ / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη : η ≤ 1 / 4 := min_le_left _ _
  have hηl : (2 * η) ^ lam ≤ 1 / 2 := by
    have : 2 * η ≤ (1 / 2 : ℝ) ^ lam⁻¹ := by
      linarith [min_le_right (1 / 4 : ℝ) ((1 / 2 : ℝ) ^ lam⁻¹ / 2)]
    calc (2 * η) ^ lam ≤ ((1 / 2 : ℝ) ^ lam⁻¹) ^ lam :=
          Real.rpow_le_rpow (by positivity) this hlam.le
      _ = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hlam.ne'
  set θ := max (1 / (1 + η)) (2 / 3)
  have hθ0 : 0 < θ := lt_max_of_lt_right (by norm_num)
  have hθ1 : θ < 1 := max_lt (by rw [div_lt_one (by linarith)]; linarith) (by norm_num)
  set K : ℝ := N ^ 2 * 2 ^ N
  have hK : 0 < K := by positivity
  refine ⟨max (1 / 2) (1 - η / K), θ, c, lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by have : 0 < η / K := by positivity
                             linarith), hθ0, hθ1, hc0, fun ρ hρ hρ1 ↦ ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hρ)
  have hρK : 1 - η / K ≤ ρ := (le_max_right _ _).trans hρ
  -- `N2^N(1 − ρ^N) ≤ η`
  have hη' : N * 2 ^ N * (1 - ρ ^ N) ≤ η := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ ρ - 1 by linarith) N
    rw [add_sub_cancel] at hb
    have h1 : 1 - ρ ^ N ≤ N * (η / K) := by nlinarith
    have h2 : (0 : ℝ) ≤ N * 2 ^ N := by positivity
    calc N * 2 ^ N * (1 - ρ ^ N) ≤ N * 2 ^ N * (N * (η / K)) := mul_le_mul_of_nonneg_left h1 h2
      _ = η := by simp only [K]; field_simp
  set q : ℂ := (ρ : ℂ) * ζ
  have hn1 : ‖ζ‖ = 1 := h.norm'_eq_one hN.ne'
  -- the blocks
  have hblock : ∀ k : ℕ, ρ ^ (lam * (N ^ 2 * (2 * k + 1))) ≤
      θ * ‖∏ i ∈ range N, (1 + q ^ (N * k + i + 1))‖ := by
    intro k
    set u : ℝ := ρ ^ (N ^ 2 * (k + 1))
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have hux : u ≤ ρ ^ ((N * k + 1) * N) := pow_le_pow_of_le_one hρ0.le hρ1 (by nlinarith)
    have hB := n74_a_block hodd h hρ0.le hρ1 k
    have h1 : ρ ^ (lam * (N ^ 2 * (2 * k + 1))) ≤ u ^ lam := by
      rw [show u ^ lam = ρ ^ (((N ^ 2 * (k + 1) : ℕ) : ℝ) * lam) by
        rw [Real.rpow_mul hρ0.le, Real.rpow_natCast]]
      apply Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1
      push_cast
      have : (0 : ℝ) ≤ N ^ 2 * k := by positivity
      nlinarith
    have h2 := n74_a_scalar hlam hη0 hη hηl hu0 hu1
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hθ0.le))
    linarith
  -- the full blocks
  have hfull : ∀ k : ℕ, ρ ^ (lam * ((N * k : ℕ) : ℝ) ^ 2) ≤
      θ ^ k * ‖qPochhammer (-q) q (N * k)‖ := by
    intro k
    induction k with
    | zero => simp [qPochhammer]
    | succ k ih =>
      rw [show N * (k + 1) = N * k + N by ring, n74_a_poch_eq, prod_range_add, ← n74_a_poch_eq,
        norm_mul, pow_succ θ k]
      have e : lam * ((N * k + N : ℕ) : ℝ) ^ 2 =
          lam * ((N * k : ℕ) : ℝ) ^ 2 + lam * (N ^ 2 * (2 * k + 1)) := by push_cast; ring
      rw [e, Real.rpow_add hρ0]
      have hb := hblock k
      simp only [add_assoc] at hb ⊢
      calc ρ ^ (lam * ((N * k : ℕ) : ℝ) ^ 2) * ρ ^ (lam * (N ^ 2 * (2 * k + 1))) ≤
          (θ ^ k * ‖qPochhammer (-q) q (N * k)‖) *
            (θ * ‖∏ i ∈ range N, (1 + q ^ (N * k + (i + 1)))‖) :=
            mul_le_mul ih hb (by positivity) (by positivity)
        _ = _ := by ring
  intro m
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < N ∧ m = N * k + r :=
    ⟨m / N, m % N, Nat.mod_lt m hN, (Nat.div_add_mod m N).symm⟩
  rw [show (N * k + r) / N = k by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hr, zero_add]]
  rw [n74_a_poch_eq, prod_range_add, ← n74_a_poch_eq, norm_mul, norm_prod]
  have hr1 : c ^ N ≤ ∏ i ∈ range r, ‖1 + q ^ (N * k + (i + 1))‖ := by
    calc c ^ N ≤ c ^ r := pow_le_pow_of_le_one hc0.le hc1 hr.le
      _ = ∏ _i ∈ range r, c := by rw [prod_const, card_range]
      _ ≤ _ := by
        refine prod_le_prod₀ (fun _ _ ↦ hc0.le) fun i _ ↦ ?_
        rw [show q ^ (N * k + (i + 1)) = ((ρ ^ (N * k + (i + 1)) : ℝ) : ℂ) * ζ ^ (N * k + (i + 1))
          by simp only [q]; push_cast; ring]
        exact hc _ _ (by positivity) (pow_le_one₀ hρ0.le hρ1)
  have hm : ρ ^ (lam * ((N * k + r : ℕ) : ℝ) ^ 2) ≤ ρ ^ (lam * ((N * k : ℕ) : ℝ) ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1
    have h1 : ((N * k : ℕ) : ℝ) ≤ ((N * k + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h0 : (0 : ℝ) ≤ ((N * k : ℕ) : ℝ) := by positivity
    have h2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hcN : 0 ≤ c ^ N := by positivity
  calc ρ ^ (lam * ((N * k + r : ℕ) : ℝ) ^ 2) * c ^ N
      ≤ (θ ^ k * ‖qPochhammer (-q) q (N * k)‖) * c ^ N :=
        mul_le_mul_of_nonneg_right (hm.trans (hfull k)) hcN
    _ ≤ (θ ^ k * ‖qPochhammer (-q) q (N * k)‖) *
          ∏ i ∈ range r, ‖1 + q ^ (N * k + (i + 1))‖ :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
    _ = _ := by ring_nf

/-- Step (0): `E(m, n) ≥ λ(m² + n²) − C₀` for a positive definite form. -/
lemma n74_a_posdef {a b c d e : ℤ} (had : Even (a - d)) (hce : Even (c - e)) (ha : 0 < a)
    (hdisc : b ^ 2 < a * c) :
    ∃ lam C₀ : ℝ, 0 < lam ∧ 0 ≤ C₀ ∧ ∀ m n : ℕ,
      lam * (m : ℝ) ^ 2 + lam * (n : ℝ) ^ 2 - C₀ ≤ (kf_E a b c d e m n : ℝ) := by
  have hc : 0 < c := by
    by_contra hc
    nlinarith [sq_nonneg b, not_lt.1 hc]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hD : (0 : ℝ) < a * c - b ^ 2 := by
    have : ((b ^ 2 : ℤ) : ℝ) < ((a * c : ℤ) : ℝ) := by exact_mod_cast hdisc
    push_cast at this; linarith
  set μ : ℝ := (a * c - b ^ 2) / (a + c)
  have hμ : 0 < μ := by positivity
  refine ⟨μ / 4, ((d : ℝ) ^ 2 + (e : ℝ) ^ 2) / (4 * μ), by positivity, by positivity,
    fun m n ↦ ?_⟩
  have h2E : (2 * kf_E a b c d e m n : ℝ) =
      a * (m : ℝ) ^ 2 + 2 * b * m * n + c * (n : ℝ) ^ 2 + d * m + e * n := by
    exact_mod_cast kf_two_E had hce m n
  have hQ : μ * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤
      a * (m : ℝ) ^ 2 + 2 * b * m * n + c * (n : ℝ) ^ 2 := by
    simp only [μ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((a : ℝ) * m + b * n), sq_nonneg ((b : ℝ) * m + c * n)]
  have hd : 0 ≤ μ / 2 * (m : ℝ) ^ 2 + d * m + (d : ℝ) ^ 2 / (2 * μ) := by
    have h1 : 0 ≤ (μ * m + d) ^ 2 / (2 * μ) := by positivity
    have e1 : (μ * m + d) ^ 2 / (2 * μ) = μ / 2 * (m : ℝ) ^ 2 + d * m + (d : ℝ) ^ 2 / (2 * μ) := by
      field_simp; ring
    linarith
  have he : 0 ≤ μ / 2 * (n : ℝ) ^ 2 + e * n + (e : ℝ) ^ 2 / (2 * μ) := by
    have h1 : 0 ≤ (μ * n + e) ^ 2 / (2 * μ) := by positivity
    have e1 : (μ * n + e) ^ 2 / (2 * μ) = μ / 2 * (n : ℝ) ^ 2 + e * n + (e : ℝ) ^ 2 / (2 * μ) := by
      field_simp; ring
    linarith
  have hC : ((d : ℝ) ^ 2 + (e : ℝ) ^ 2) / (4 * μ) =
      ((d : ℝ) ^ 2 / (2 * μ) + (e : ℝ) ^ 2 / (2 * μ)) / 2 := by
    field_simp; ring
  rw [hC]
  linarith

/-- `Σ_m θ^{⌊m/N⌋} < ∞` for `0 < θ < 1`. -/
lemma n74_a_summable_div {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 < N) :
    Summable (fun m : ℕ ↦ θ ^ (m / N)) := by
  set r : ℝ := θ ^ ((N : ℝ)⁻¹)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one hθ0.le hθ1 (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left θ⁻¹)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show r ^ m = θ ^ ((m : ℝ) / N) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]; ring_nf]
  rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add hθ0]
  apply Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le
  have h1 := Nat.div_add_mod m N
  have h2 := Nat.mod_lt m hN
  have h3 : (m : ℝ) = N * ((m / N : ℕ) : ℝ) + ((m % N : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h4 : ((m % N : ℕ) : ℝ) < N := by exact_mod_cast h2
  rw [h3, show (-1 : ℝ) + (N * ((m / N : ℕ) : ℝ) + ((m % N : ℕ) : ℝ)) / N =
    ((m / N : ℕ) : ℝ) + (((m % N : ℕ) : ℝ) / N - 1) by field_simp; ring]
  have : ((m % N : ℕ) : ℝ) / N - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hN']; exact h4.le
  linarith

/-- **v165 Theorem 156.** Let `N` be odd and `ζ` a primitive `N`-th root of unity. For two factors
`1/(−q; q)` and a positive definite form, the terms of `f(ρζ)` are bounded, for `ρ₀ ≤ ρ < 1`, by
`C·θ^{⌊m/N⌋+⌊n/N⌋}` with constants `C` and `θ < 1` that do not depend on `ρ`. Hence `f` is
bounded on the radius and `lim_{ρ→1} f(ρζ) = f°(ζ)`.

Scope: `f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)}/((−q; q)_m(−q; q)_n)` with `s₁, s₂ = ±1`,
`E = kf_E a b c d e` (`a ≡ d`, `c ≡ e mod 2`), terms `n74_a_ft`, `f°(ζ) = kf_fcirc` as in
Lemma P155 (`lemmaP155`); "positive definite" is `a > 0`, `b² < ac` (the form
`am² + 2bmn + cn²`). The radius is `ρζ` with real `ρ`; the limit is taken over `ρ → 1−`. The
remarks after the theorem in the text (the census count, `(−q)` factors) are not formalised.
[formalises: v165 Theorem 156] -/
theorem n74_a_T156 (hodd : Odd N) (h : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c d e : ℤ} (had : Even (a - d))
    (hce : Even (c - e)) (ha : 0 < a) (hdisc : b ^ 2 < a * c) :
    ∃ ρ₀ C θ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧
      (∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → ∀ p : ℕ × ℕ,
        ‖n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p‖ ≤ C * θ ^ (p.1 / N + p.2 / N)) ∧
      (∃ B : ℝ, ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        Summable (n74_a_ft (ρ * ζ) s₁ s₂ a b c d e) ∧
          ‖∑' p, n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p‖ ≤ B) ∧
      Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p) (𝓝[<] 1)
        (𝓝 (kf_fcirc N ζ s₁ s₂ a b c d e)) := by
  have hN : 0 < N := hodd.pos
  have hn1 : ‖ζ‖ = 1 := h.norm'_eq_one hN.ne'
  have hz : ζ ≠ 0 := h.ne_zero hN.ne'
  obtain ⟨lam, C₀, hlam, hC₀, hE⟩ := n74_a_posdef had hce ha hdisc
  obtain ⟨ρ₀, θ, κ, hρ₀, hρ₀1, hθ0, hθ1, hc0, hP⟩ := n74_a_poch_lower hodd h hlam
  set C : ℝ := ρ₀ ^ (-C₀) * (κ ^ N)⁻¹ * (κ ^ N)⁻¹
  have hs : ∀ s : ℂ, (s = 1 ∨ s = -1) → ∀ k : ℕ, ‖s ^ k‖ = 1 := by
    rintro s (rfl | rfl) k <;> simp
  have hbound : ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 → ∀ p : ℕ × ℕ,
      ‖n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p‖ ≤ C * θ ^ (p.1 / N + p.2 / N) := by
    intro ρ hρ hρ1 p
    have hρ0 : 0 < ρ := hρ₀.trans_le hρ
    obtain ⟨m, n⟩ := p
    have hPm := hP ρ hρ hρ1 m
    have hPn := hP ρ hρ hρ1 n
    set Pm := ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) m‖
    set Pn := ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) n‖
    have hcN : 0 < κ ^ N := by positivity
    have hPm0 : 0 < Pm := by
      by_contra h0
      have : Pm = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this, mul_zero] at hPm
      have : 0 < ρ ^ (lam * (m : ℝ) ^ 2) * κ ^ N := by positivity
      linarith
    have hPn0 : 0 < Pn := by
      by_contra h0
      have : Pn = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this, mul_zero] at hPn
      have : 0 < ρ ^ (lam * (n : ℝ) ^ 2) * κ ^ N := by positivity
      linarith
    have hnorm : ‖n74_a_ft (ρ * ζ) s₁ s₂ a b c d e (m, n)‖ =
        ρ ^ ((kf_E a b c d e m n : ℤ) : ℝ) / (Pm * Pn) := by
      simp only [n74_a_ft, norm_div, norm_mul, hs s₁ hs₁, hs s₂ hs₂, one_mul, norm_zpow,
        Complex.norm_real, hn1, mul_one, Real.norm_of_nonneg hρ0.le, Real.rpow_intCast, Pm, Pn]
    rw [hnorm, div_le_iff₀ (by positivity)]
    have h1 : ρ ^ ((kf_E a b c d e m n : ℤ) : ℝ) ≤
        ρ ^ (lam * (m : ℝ) ^ 2) * ρ ^ (lam * (n : ℝ) ^ 2) * ρ ^ (-C₀) := by
      rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
      exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by linarith [hE m n])
    have h2 : ρ ^ (-C₀) ≤ ρ₀ ^ (-C₀) := Real.rpow_le_rpow_of_nonpos hρ₀ hρ (by linarith)
    have h3 : 0 ≤ ρ ^ (lam * (m : ℝ) ^ 2) * ρ ^ (lam * (n : ℝ) ^ 2) := by positivity
    have h4 := mul_le_mul hPm hPn (by positivity) (by positivity)
    calc ρ ^ ((kf_E a b c d e m n : ℤ) : ℝ)
        ≤ ρ ^ (lam * (m : ℝ) ^ 2) * ρ ^ (lam * (n : ℝ) ^ 2) * ρ₀ ^ (-C₀) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 h3)
      _ = (ρ ^ (lam * (m : ℝ) ^ 2) * κ ^ N) * (ρ ^ (lam * (n : ℝ) ^ 2) * κ ^ N) *
          (ρ₀ ^ (-C₀) * (κ ^ N)⁻¹ * (κ ^ N)⁻¹) := by field_simp
      _ ≤ (θ ^ (m / N) * Pm) * (θ ^ (n / N) * Pn) * (ρ₀ ^ (-C₀) * (κ ^ N)⁻¹ * (κ ^ N)⁻¹) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = C * θ ^ ((m, n).1 / N + (m, n).2 / N) * (Pm * Pn) := by simp only [C]; ring
  -- the dominating function
  have hsum : Summable (fun p : ℕ × ℕ ↦ C * θ ^ (p.1 / N + p.2 / N)) := by
    have h1 := (n74_a_summable_div hθ0 hθ1 hN).mul_of_nonneg (n74_a_summable_div hθ0 hθ1 hN)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    simpa [pow_add] using h1.mul_left C
  refine ⟨ρ₀, C, θ, hρ₀, hρ₀1, hθ0.le, hθ1, fun ρ hρ hρ1 ↦ hbound ρ hρ hρ1.le,
    ⟨∑' p : ℕ × ℕ, C * θ ^ (p.1 / N + p.2 / N), fun ρ hρ hρ1 ↦
      ⟨Summable.of_norm_bounded hsum (hbound ρ hρ hρ1.le),
        tsum_of_norm_bounded hsum.hasSum (hbound ρ hρ hρ1.le)⟩⟩, ?_⟩
  have hfc := ((lemmaP155 hodd h).2.2.2 s₁ s₂ hs₁ hs₂ a b c d e had hce).2.tsum_eq
  rw [← hfc]
  refine tendsto_tsum_of_dominated_convergence hsum (fun p ↦ ?_) ?_
  · have hcont : ContinuousAt (fun q : ℂ ↦ n74_a_ft q s₁ s₂ a b c d e p) ζ := by
      simp only [n74_a_ft, n74_a_poch_eq]
      refine ContinuousAt.div (continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl hz)))
        (by fun_prop) ?_
      rw [← n74_a_poch_eq, ← n74_a_poch_eq]
      exact mul_ne_zero (kf_poch_ne hodd h _) (kf_poch_ne hodd h _)
    have h2 : ContinuousAt (fun ρ : ℝ ↦ (ρ : ℂ) * ζ) 1 := by fun_prop
    have h3 := (hcont.comp_of_eq h2 (by simp)).tendsto
    simp only [Function.comp_def, Complex.ofReal_one, one_mul] at h3
    exact tendsto_nhdsWithin_of_tendsto_nhds h3
  · filter_upwards [Ioo_mem_nhdsLT hρ₀1] with ρ hρ
    exact hbound ρ hρ.1.le hρ.2.le

/-- **v159 Observation M39, for two factors `1/(−q)`.** At a root `ζ` of odd order,
`lim_{ρ→1} f(ρζ) = f°(ζ)`, and `f` is bounded on the radius.

Scope: the case of two factors `1/(−q)` (Theorem 156 of v165, `n74_a_T156`), with the census
hypothesis "bounded on the radius" replaced by "the form is positive definite" (`a > 0`,
`b² < ac`; all census functions of this type have this property, Remark 1 to Theorem 156), and
boundedness is part of the conclusion. Not formalised: a factor `(−q)_m` (Theorem 179 of v177),
and the numerical comparisons for d1151, d429, d2613, d3711, d900.
[formalises: v159 Observation M39 (two factors 1/(−q))] -/
theorem n74_a_M39 (hodd : Odd N) (h : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c d e : ℤ} (had : Even (a - d))
    (hce : Even (c - e)) (ha : 0 < a) (hdisc : b ^ 2 < a * c) :
    (∃ ρ₀ B : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      ‖∑' p, n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p‖ ≤ B) ∧
    Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p) (𝓝[<] 1)
      (𝓝 (kf_fcirc N ζ s₁ s₂ a b c d e)) := by
  obtain ⟨ρ₀, -, -, -, hρ₀1, -, -, -, ⟨B, hB⟩, hlim⟩ :=
    n74_a_T156 hodd h hs₁ hs₂ had hce ha hdisc
  exact ⟨⟨ρ₀, B, hρ₀1, fun ρ hρ hρ1 ↦ (hB ρ hρ hρ1).2⟩, hlim⟩

end MockTheta.N74
