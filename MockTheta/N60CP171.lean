module

public import MockTheta.N60CP170
public import MockTheta.N57AP171
public import QSeries.Analytic.OddRootRadial
import Mathlib.Tactic

/-!
# v177 Lemma P171 (b) and (c): `P_r(k)` near an odd root of unity

`ζ` is a primitive root of unity of odd order `N`, `q = ζe^{−t}`,
`P_r(k) = (−q; q)_∞/(−e^{−Ntk}q^{r+1}; q)_∞` (`n57_Pr`), `t' = N²t`.

* (b) The factors are grouped in blocks of `N` consecutive indices. In a block the numbers
  `e^{−ti}` are replaced by the first one; since `Π_{c<N}(1 + xζ^c) = 1 + x^N`
  (`QSeries.Analytic.prod_one_add_mul_pow`), the blocks of the numerator and the denominator
  become `1 + e^{−t'(m+1/N)}` and `1 + e^{−t'(s′+m)}`, `s′ = k + (r+1)/N`. The replacement
  costs a factor `e^{±E}` with `E` depending on `N`, `Θ₁` only (`n60c_block`), because every
  factor has `|1 + ye^{iϑ}ζ^j| ≥ δ = e^{−K(Θ₁)}/2^{N−1}` (`n60c_gap`, from the product formula
  and `|1 + y^N e^{iNϑ}| ≥ (1 + y^N)e^{−K}`). The result is Lemma P170 (b) at `t'`, `s′`
  (`n60c_ratio_bound`), with `B(U′⁺) ≤ B(U⁺) + log 2·Nt(r + 1)`. This replaces the
  bounded-variation argument of the text.
-/

@[expose] public section

open Complex Set Filter Finset Topology
open scoped Real

noncomputable section

namespace MockTheta.N60

open QSeries.Analytic MockTheta.N57

/-- The gap `δ = e^{−K(Θ₁)}/2^{N−1}`. -/
def n60c_delta (N : ℕ) (Θ₁ : ℝ) : ℝ := Real.exp (-n60c_K Θ₁) / 2 ^ (N - 1)

lemma n60c_delta_pos (N : ℕ) (Θ₁ : ℝ) : 0 < n60c_delta N Θ₁ := by
  unfold n60c_delta; positivity

lemma n60c_cos_facts {Θ₁ θ : ℝ} (hΘ₁ : Θ₁ < π) (hθ : |θ| ≤ Θ₁) :
    -1 < Real.cos Θ₁ ∧ Real.cos Θ₁ ≤ Real.cos θ := by
  have h0 : 0 ≤ Θ₁ := (abs_nonneg θ).trans hθ
  refine ⟨?_, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl hΘ₁; rwa [Real.cos_pi] at this
  · rw [← Real.cos_abs θ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hΘ₁.le hθ

/-- `(1 + y^N)e^{−K} ≤ |1 + y^N e^{iθ}|` for `|θ| ≤ Θ₁ < π`. -/
lemma n60c_norm_one_add_ge {Θ₁ θ : ℝ} (hΘ₁ : Θ₁ < π) (hθ : |θ| ≤ Θ₁) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-n60c_K Θ₁) ≤ ‖1 + (x : ℂ) * cexp (θ * I)‖ := by
  obtain ⟨hc1, hc⟩ := n60c_cos_facts hΘ₁ hθ
  rw [n60c_norm_one_add (by linarith) hx]
  gcongr
  exact n60c_phi_le_K hc1 hc hx

lemma n60c_one_add_pow_le (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ (N - 1) ≤ 2 ^ (N - 1) * (1 + y ^ N) := by
  rcases le_or_gt y 1 with h | h
  · calc (1 + y) ^ (N - 1) ≤ 2 ^ (N - 1) := by gcongr; linarith
      _ ≤ 2 ^ (N - 1) * (1 + y ^ N) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg hy N])
  · calc (1 + y) ^ (N - 1) ≤ (2 * y) ^ (N - 1) := by gcongr; linarith
      _ = 2 ^ (N - 1) * y ^ (N - 1) := mul_pow _ _ _
      _ ≤ 2 ^ (N - 1) * (1 + y ^ N) := by
          gcongr
          calc y ^ (N - 1) ≤ y ^ N := pow_le_pow_right₀ h.le (Nat.sub_le N 1)
            _ ≤ 1 + y ^ N := by linarith

/-- The gap: `|1 + ye^{iϑ}ζ^j| ≥ δ` for `y ≥ 0`, `|Nϑ| ≤ Θ₁ < π`. -/
lemma n60c_gap {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {Θ₁ ϑ : ℝ}
    (hΘ₁ : Θ₁ < π) (hϑ : |N * ϑ| ≤ Θ₁) {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    n60c_delta N Θ₁ ≤ ‖1 + (y : ℂ) * cexp (ϑ * I) * ζ ^ j‖ := by
  classical
  have hN0 := hN.pos
  set x : ℂ := (y : ℂ) * cexp (ϑ * I) with hx
  have hprod := prod_one_add_mul_pow hζ hN x
  have hxN : x ^ N = ((y ^ N : ℝ) : ℂ) * cexp (((N * ϑ : ℝ)) * I) := by
    rw [hx, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hlow := n60c_norm_one_add_ge hΘ₁ hϑ (pow_nonneg hy N)
  rw [← hxN, ← hprod, norm_prod] at hlow
  have hj : ζ ^ j = ζ ^ (j % N) := by
    conv_lhs => rw [← Nat.div_add_mod j N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hmem : j % N ∈ range N := mem_range.2 (Nat.mod_lt _ hN0)
  rw [← Finset.mul_prod_erase _ _ hmem] at hlow
  have hfac : ∀ l : ℕ, ‖1 + x * ζ ^ l‖ ≤ 1 + y := fun l ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, hx, norm_mul, norm_mul, norm_pow, hζ.norm'_eq_one hN0.ne', one_pow, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy]
  have hrest : ∏ l ∈ (range N).erase (j % N), ‖1 + x * ζ ^ l‖ ≤ (1 + y) ^ (N - 1) := by
    calc _ ≤ ∏ _l ∈ (range N).erase (j % N), (1 + y) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hfac l
      _ = (1 + y) ^ (N - 1) := by rw [prod_const, card_erase_of_mem hmem, card_range]
  have h2 := n60c_one_add_pow_le N hy
  rw [show (y : ℂ) * cexp (ϑ * I) * ζ ^ j = x * ζ ^ (j % N) by rw [hx, hj]]
  set a := ‖1 + x * ζ ^ (j % N)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hpos : 0 < 1 + y ^ N := by positivity
  unfold n60c_delta
  rw [div_le_iff₀ (by positivity)]
  have h3 : (1 + y ^ N) * Real.exp (-n60c_K Θ₁) ≤ a * (2 ^ (N - 1) * (1 + y ^ N)) :=
    hlow.trans (mul_le_mul_of_nonneg_left (hrest.trans h2) ha)
  nlinarith

/-! ### Blocks of `N` factors -/

/-- The factor `1 + Ge^{−t(i₀+i)}e^{iϑ}ζ^{i₀+i}`. -/
def n60c_fA (G t ϑ : ℝ) (ζ : ℂ) (i0 i : ℕ) : ℂ :=
  1 + ((G * Real.exp (-(t * (i0 + i))) : ℝ) : ℂ) * cexp (ϑ * I) * ζ ^ (i0 + i)

/-- The factor with `e^{−t(i₀+Nm)}` in place of `e^{−t(i₀+Nm+c)}`. -/
def n60c_fA0 (N : ℕ) (G t ϑ : ℝ) (ζ : ℂ) (i0 m c : ℕ) : ℂ :=
  1 + ((G * Real.exp (-(t * (i0 + N * m))) : ℝ) : ℂ) * cexp (ϑ * I) * ζ ^ (i0 + (N * m + c))

/-- The block `1 + (Ge^{−t(i₀+Nm)})^N e^{iNϑ}`. -/
def n60c_fB (N : ℕ) (G t ϑ : ℝ) (i0 m : ℕ) : ℂ :=
  1 + (((G * Real.exp (-(t * (i0 + N * m)))) ^ N : ℝ) : ℂ) * cexp (((N * ϑ : ℝ)) * I)

lemma n60c_norm_one_add_le_exp {a b : ℂ} {δ : ℝ} (hδ : 0 < δ) (hb : δ ≤ ‖1 + b‖) :
    ‖1 + a‖ ≤ ‖1 + b‖ * Real.exp (‖a - b‖ / δ) := by
  have h1 : ‖1 + a‖ ≤ ‖1 + b‖ + ‖a - b‖ := by
    calc ‖1 + a‖ = ‖(1 + b) + (a - b)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖a - b‖ ≤ ‖1 + b‖ * (‖a - b‖ / δ) := by
    rw [mul_div_assoc', le_div_iff₀ hδ]; nlinarith [norm_nonneg (a - b)]
  have h3 := Real.add_one_le_exp (‖a - b‖ / δ)
  have h4 : 0 ≤ ‖1 + b‖ := norm_nonneg _
  nlinarith

lemma n60c_prod_fA0 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (G t ϑ : ℝ)
    (i0 m : ℕ) : ∏ c ∈ range N, n60c_fA0 N G t ϑ ζ i0 m c = n60c_fB N G t ϑ i0 m := by
  have h := prod_one_add_mul_pow hζ hN
    (((G * Real.exp (-(t * (i0 + N * m))) : ℝ) : ℂ) * cexp (ϑ * I) * ζ ^ (i0 + N * m))
  have e1 : ∀ c, n60c_fA0 N G t ϑ ζ i0 m c = 1 + ((G * Real.exp (-(t * (i0 + N * m))) : ℝ) : ℂ) *
      cexp (ϑ * I) * ζ ^ (i0 + N * m) * ζ ^ c := fun c ↦ by
    rw [n60c_fA0, ← add_assoc, pow_add (n := c)]; ring
  simp_rw [e1]
  rw [h, n60c_fB, mul_pow, mul_pow, ← pow_mul, mul_comm (i0 + N * m) N, pow_mul, hζ.pow_eq_one,
    one_pow, mul_one, ← Complex.exp_nat_mul]
  push_cast; ring_nf

lemma n60c_diff_le {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) (ϑ : ℝ)
    (N i0 m c : ℕ) (hc : c ≤ N) :
    ‖(((G * Real.exp (-(t * (i0 + ((N * m + c : ℕ) : ℝ)))) : ℝ) : ℂ) * cexp (ϑ * I) *
        ζ ^ (i0 + (N * m + c))) -
      (((G * Real.exp (-(t * (i0 + N * m))) : ℝ) : ℂ) * cexp (ϑ * I) * ζ ^ (i0 + (N * m + c)))‖ ≤
      G * t * N * Real.exp (-(t * N)) ^ m := by
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one,
    Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have e : G * Real.exp (-(t * (i0 + ((N * m + c : ℕ) : ℝ)))) - G * Real.exp (-(t * (i0 + N * m)))
      = -(G * Real.exp (-(t * (i0 + N * m))) * (1 - Real.exp (-(t * c)))) := by
    have : Real.exp (-(t * (i0 + ((N * m + c : ℕ) : ℝ)))) =
        Real.exp (-(t * (i0 + N * m))) * Real.exp (-(t * c)) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [this]; ring
  rw [e, abs_neg]
  have h1 : 0 ≤ 1 - Real.exp (-(t * c)) := by
    have : Real.exp (-(t * c)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); nlinarith)
    linarith
  rw [abs_of_nonneg (by positivity)]
  have h2 : 1 - Real.exp (-(t * c)) ≤ t * N := by
    have := Real.add_one_le_exp (-(t * c))
    have : (c : ℝ) ≤ N := by exact_mod_cast hc
    nlinarith
  have h3 : Real.exp (-(t * (i0 + N * m))) ≤ Real.exp (-(t * N)) ^ m := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := (Nat.cast_nonneg i0 : (0 : ℝ) ≤ i0); nlinarith
  calc G * Real.exp (-(t * (i0 + N * m))) * (1 - Real.exp (-(t * c))) ≤
      G * Real.exp (-(t * N)) ^ m * (t * N) := by gcongr
    _ = _ := by ring

/-- One block: `|Π_{c<N} A| ≤ |1 + x^N|·e^{N²Gtρ^m/δ}` and conversely, `ρ = e^{−tN}`. -/
lemma n60c_block_one {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {Θ₁ ϑ : ℝ}
    (hΘ₁ : Θ₁ < π) (hϑ : |N * ϑ| ≤ Θ₁) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) (i0 m : ℕ) :
    ‖∏ c ∈ range N, n60c_fA G t ϑ ζ i0 (N * m + c)‖ ≤ ‖n60c_fB N G t ϑ i0 m‖ *
        Real.exp (N ^ 2 * G * t * Real.exp (-(t * N)) ^ m / n60c_delta N Θ₁) ∧
    ‖n60c_fB N G t ϑ i0 m‖ ≤ ‖∏ c ∈ range N, n60c_fA G t ϑ ζ i0 (N * m + c)‖ *
        Real.exp (N ^ 2 * G * t * Real.exp (-(t * N)) ^ m / n60c_delta N Θ₁) := by
  have hN0 := hN.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0.ne'
  set δ := n60c_delta N Θ₁
  have hδ := n60c_delta_pos N Θ₁
  set e : ℕ → ℝ := fun c ↦ ‖(((G * Real.exp (-(t * (i0 + ((N * m + c : ℕ) : ℝ)))) : ℝ) : ℂ) *
      cexp (ϑ * I) * ζ ^ (i0 + (N * m + c))) -
      (((G * Real.exp (-(t * (i0 + N * m))) : ℝ) : ℂ) * cexp (ϑ * I) * ζ ^ (i0 + (N * m + c)))‖
  have hsum : ∑ c ∈ range N, e c / δ ≤ N ^ 2 * G * t * Real.exp (-(t * N)) ^ m / δ := by
    rw [← Finset.sum_div]
    gcongr
    calc ∑ c ∈ range N, e c ≤ ∑ _c ∈ range N, G * t * N * Real.exp (-(t * N)) ^ m :=
          Finset.sum_le_sum fun c hc ↦ n60c_diff_le hζ1 hG ht ϑ N i0 m c
            (mem_range.1 hc).le
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have gA : ∀ c, δ ≤ ‖n60c_fA G t ϑ ζ i0 (N * m + c)‖ := fun c ↦
    n60c_gap hN hζ hΘ₁ hϑ (by positivity) _
  have gB : ∀ c, δ ≤ ‖n60c_fA0 N G t ϑ ζ i0 m c‖ := fun c ↦
    n60c_gap hN hζ hΘ₁ hϑ (by positivity) _
  rw [← n60c_prod_fA0 hN hζ, norm_prod, norm_prod]
  constructor
  · calc ∏ c ∈ range N, ‖n60c_fA G t ϑ ζ i0 (N * m + c)‖ ≤
        ∏ c ∈ range N, (‖n60c_fA0 N G t ϑ ζ i0 m c‖ * Real.exp (e c / δ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ ?_
          exact n60c_norm_one_add_le_exp hδ (gB c)
      _ = (∏ c ∈ range N, ‖n60c_fA0 N G t ϑ ζ i0 m c‖) * Real.exp (∑ c ∈ range N, e c / δ) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ _ := by gcongr
  · calc ∏ c ∈ range N, ‖n60c_fA0 N G t ϑ ζ i0 m c‖ ≤
        ∏ c ∈ range N, (‖n60c_fA G t ϑ ζ i0 (N * m + c)‖ * Real.exp (e c / δ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ ?_
          have := n60c_norm_one_add_le_exp hδ (gA c)
            (a := ((G * Real.exp (-(t * (i0 + N * m))) : ℝ) : ℂ) * cexp (ϑ * I) *
              ζ ^ (i0 + (N * m + c)))
          rw [norm_sub_rev] at this
          exact this
      _ = (∏ c ∈ range N, ‖n60c_fA G t ϑ ζ i0 (N * m + c)‖) *
          Real.exp (∑ c ∈ range N, e c / δ) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ _ := by gcongr

lemma n60c_geom_bound {N : ℕ} (hN0 : 0 < N) {G t δ : ℝ} (hG : 0 ≤ G) (ht : 0 < t) (hδ : 0 < δ)
    (M : ℕ) : ∑ m ∈ range M, N ^ 2 * G * t * Real.exp (-(t * N)) ^ m / δ ≤
      G * N * (1 + t * N) / δ := by
  set ρ := Real.exp (-(t * N))
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := (Real.exp_lt_exp.2 (by nlinarith : -(t * N) < 0)).trans_eq Real.exp_zero
  have hs : ∑ m ∈ range M, ρ ^ m ≤ (1 - ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ fun _ _ ↦ by positivity
  have hkey : (1 - ρ)⁻¹ * (t * N) ≤ 1 + t * N := by
    have h1 : (1 + t * N) * ρ ≤ 1 := by
      have := Real.add_one_le_exp (t * N)
      have e : Real.exp (t * N) * ρ = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    rw [inv_mul_le_iff₀ (by linarith)]; nlinarith
  calc ∑ m ∈ range M, N ^ 2 * G * t * ρ ^ m / δ = (N * G / δ) * ((∑ m ∈ range M, ρ ^ m) * (t * N))
        := by rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by field_simp
    _ ≤ (N * G / δ) * ((1 - ρ)⁻¹ * (t * N)) := by gcongr
    _ ≤ (N * G / δ) * (1 + t * N) := by gcongr
    _ = _ := by ring

/-- The blocks: `|Π_{i<NM} A_i| ≤ e^E·|Π_{m<M} B_m|` and conversely, `E = GN(1 + tN)/δ`. -/
lemma n60c_block {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {Θ₁ ϑ : ℝ}
    (hΘ₁ : Θ₁ < π) (hϑ : |N * ϑ| ≤ Θ₁) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) (i0 M : ℕ) :
    ‖∏ i ∈ range (N * M), n60c_fA G t ϑ ζ i0 i‖ ≤ ‖∏ m ∈ range M, n60c_fB N G t ϑ i0 m‖ *
        Real.exp (G * N * (1 + t * N) / n60c_delta N Θ₁) ∧
    ‖∏ m ∈ range M, n60c_fB N G t ϑ i0 m‖ ≤ ‖∏ i ∈ range (N * M), n60c_fA G t ϑ ζ i0 i‖ *
        Real.exp (G * N * (1 + t * N) / n60c_delta N Θ₁) := by
  set δ := n60c_delta N Θ₁
  set β : ℕ → ℝ := fun m ↦ N ^ 2 * G * t * Real.exp (-(t * N)) ^ m / δ
  have key : ‖∏ i ∈ range (N * M), n60c_fA G t ϑ ζ i0 i‖ ≤ ‖∏ m ∈ range M, n60c_fB N G t ϑ i0 m‖ *
        Real.exp (∑ m ∈ range M, β m) ∧
      ‖∏ m ∈ range M, n60c_fB N G t ϑ i0 m‖ ≤ ‖∏ i ∈ range (N * M), n60c_fA G t ϑ ζ i0 i‖ *
        Real.exp (∑ m ∈ range M, β m) := by
    induction M with
    | zero => simp
    | succ M ih =>
      obtain ⟨b1, b2⟩ := n60c_block_one hN hζ hΘ₁ hϑ hG ht i0 M
      rw [mul_add, mul_one, prod_range_add, prod_range_succ, sum_range_succ, Real.exp_add,
        norm_mul, norm_mul]
      constructor
      · calc _ ≤ (‖∏ m ∈ range M, n60c_fB N G t ϑ i0 m‖ * Real.exp (∑ m ∈ range M, β m)) *
              (‖n60c_fB N G t ϑ i0 M‖ * Real.exp (β M)) :=
              mul_le_mul ih.1 b1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · calc _ ≤ (‖∏ i ∈ range (N * M), n60c_fA G t ϑ ζ i0 i‖ * Real.exp (∑ m ∈ range M, β m)) *
              (‖∏ c ∈ range N, n60c_fA G t ϑ ζ i0 (N * M + c)‖ * Real.exp (β M)) :=
              mul_le_mul ih.2 b2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
  have hgeo := n60c_geom_bound hN.pos hG ht (n60c_delta_pos N Θ₁) M
  have hE := Real.exp_le_exp.2 hgeo
  exact ⟨key.1.trans (by gcongr), key.2.trans (by gcongr)⟩

/-! ### Lemma P171 (b) -/

lemma n60c_q_pow (ζ : ℂ) (t : ℝ) (j : ℕ) :
    (ζ * (Real.exp (-t) : ℂ)) ^ j = ((Real.exp (-(t * j)) : ℝ) : ℂ) * ζ ^ j := by
  rw [mul_pow, mul_comm, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 3; ring

lemma n60c_num_fA (ζ : ℂ) (t : ℝ) (n : ℕ) :
    qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n =
      ∏ i ∈ range n, n60c_fA 1 t 0 ζ 1 i := by
  rw [qPochhammer]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [n60c_fA, neg_mul, sub_neg_eq_add, ← pow_succ', n60c_q_pow]
  simp only [one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast; ring_nf

lemma n60c_cexp_Ntk (N : ℕ) (t : ℝ) (k : ℂ) :
    cexp (-(N * t * k)) = ((Real.exp (-(N * t * k.re)) : ℝ) : ℂ) *
      cexp ((-(N * t * k.im) : ℝ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im k]
  push_cast; ring

lemma n60c_den_fA (N : ℕ) (ζ : ℂ) (t : ℝ) (r : ℕ) (k : ℂ) (n : ℕ) :
    qPochhammer (-(cexp (-(N * t * k)) * (ζ * (Real.exp (-t) : ℂ)) ^ (r + 1)))
        (ζ * (Real.exp (-t) : ℂ)) n =
      ∏ i ∈ range n, n60c_fA (Real.exp (-(N * t * k.re))) t (-(N * t * k.im)) ζ (r + 1) i := by
  rw [qPochhammer]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [n60c_fA, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_add, n60c_q_pow, n60c_cexp_Ntk]
  push_cast
  ring_nf

lemma n60c_fB_num_le (N : ℕ) {t : ℝ} (ht : 0 < t) (M : ℕ) :
    ‖∏ m ∈ range (M + 1), n60c_fB N 1 t 0 1 m‖ ≤
      2 * ‖qPochhammer (-n57_q (N ^ 2 * t)) (n57_q (N ^ 2 * t)) M‖ := by
  have hfac : ∀ m, n60c_fB N 1 t 0 1 m = (((1 + Real.exp (-(t * (1 + N * m))) ^ N) : ℝ) : ℂ) := by
    intro m; rw [n60c_fB]; simp
  rw [n60c_num_eq, norm_prod, norm_prod, prod_range_succ']
  simp_rw [hfac, Complex.norm_real]
  have h0 : ‖1 + Real.exp (-(t * (1 + N * ((0 : ℕ) : ℝ)))) ^ N‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (by positivity)]
    have : Real.exp (-(t * (1 + N * ((0 : ℕ) : ℝ)))) ^ N ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by simp; linarith))
    linarith
  have h1 : ∏ i ∈ range M, ‖1 + Real.exp (-(t * (1 + N * ((i + 1 : ℕ) : ℝ)))) ^ N‖ ≤
      ∏ i ∈ range M, ‖1 + Real.exp (-(N ^ 2 * t * (i + 1)))‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  calc _ ≤ (∏ i ∈ range M, ‖1 + Real.exp (-(N ^ 2 * t * (i + 1)))‖) * 2 :=
        mul_le_mul h1 h0 (norm_nonneg _) (prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = _ := by rw [mul_comm]

lemma n60c_fB_den_eq {N : ℕ} (hN0 : 0 < N) (t : ℝ) (r : ℕ) (k : ℂ) (m : ℕ) :
    n60c_fB N (Real.exp (-(N * t * k.re))) t (-(N * t * k.im)) (r + 1) m =
      1 + cexp (-((N ^ 2 * t : ℝ) * ((k + ((r + 1 : ℝ) / N : ℝ)) + ((m : ℝ) : ℂ)))) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  rw [n60c_fB, ← Real.exp_add, ← Real.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  conv_rhs => rw [← Complex.re_add_im k]
  push_cast
  field_simp
  ring

lemma n60c_norm_one_add_cexp_ge {Θ₁ : ℝ} (hΘ₁ : Θ₁ < π) {t : ℝ} {s : ℂ} (h : |t * s.im| ≤ Θ₁)
    (j : ℝ) : Real.exp (-n60c_K Θ₁) ≤ ‖1 + cexp (-(t * (s + j)))‖ := by
  rw [n60c_cexp_split]
  have := n60c_norm_one_add_ge hΘ₁ (θ := -(t * s.im)) (by rwa [abs_neg])
    (Real.exp_pos (-(t * (s.re + j)))).le
  have h2 := Real.exp_pos (-n60c_K Θ₁)
  have h3 := Real.exp_pos (-(t * (s.re + j)))
  nlinarith

lemma n60c_B_lip {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    n60c_B b ≤ n60c_B a + (b - a) * Real.log 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨d, c, an⟩ := n60c_B_data ha
  have h := (antitoneDeriv_step d c an le_rfl hlt).2
  have := n60c_h_le_log_two ha
  nlinarith

lemma n60c_E_le {N : ℕ} {t G δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hG : G ≤ Real.exp (N / 2)) (hδ : 0 < δ) :
    1 * N * (1 + t * N) / δ + G * N * (1 + t * N) / δ ≤
      (N * (1 + N) + Real.exp (N / 2) * N * (1 + N)) / δ := by
  rw [← add_div, div_le_div_iff_of_pos_right hδ]
  have hN := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have ht2 : t * N ≤ N := by nlinarith
  have h1 : 1 * N * (1 + t * N) ≤ N * (1 + N) := by nlinarith
  have h2 : G * N * (1 + t * N) ≤ Real.exp (N / 2) * N * (1 + N) := by
    calc G * N * (1 + t * N) ≤ Real.exp (N / 2) * N * (1 + t * N) := by gcongr
      _ ≤ _ := by gcongr
  linarith

/-- The constant of (b). -/
def n60c_CPr (N : ℕ) (Θ₁ : ℝ) : ℝ :=
  8 * Real.exp ((N * (1 + N) + Real.exp (N / 2) * N * (1 + N)) / n60c_delta N Θ₁) *
    Real.exp (n60c_K Θ₁) * Real.exp (n60c_K Θ₁ / 2)

/-- **(b)** for `0 < t ≤ 1`, `0 ≤ r < N`, with the constant `n60c_CPr N Θ₁`. -/
theorem n60c_Pr_bound {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {Θ₁ : ℝ}
    (hΘ₁ : Θ₁ < π) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {r : ℕ} (hr : r < N) {k : ℂ}
    (hκ : -1 / 2 ≤ k.re) (hΘ : N ^ 2 * t * |k.im| ≤ Θ₁) :
    ‖n57_Pr N ζ t r k‖ ≤ n60c_CPr N Θ₁ *
      Real.exp ((n60c_B (max (N ^ 2 * t * k.re) 0) + (N ^ 2 * t * k.im) ^ 2 / 4) /
        (N ^ 2 * t)) := by
  have hN0 := hN.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set t' : ℝ := (N : ℝ) ^ 2 * t with ht'_def
  have ht' : 0 < t' := by positivity
  set s' : ℂ := k + (((r + 1 : ℝ) / N : ℝ) : ℂ) with hs'_def
  have hs're : s'.re = k.re + (r + 1) / N := by simp [hs'_def]
  have hs'im : s'.im = k.im := by simp [hs'_def]
  set G := Real.exp (-(N * t * k.re)) with hG_def
  set ϑ := -(N * t * k.im) with hϑ_def
  have hΘ0 : 0 ≤ Θ₁ := le_trans (by positivity) hΘ
  have hϑ : |(N : ℝ) * ϑ| ≤ Θ₁ := by
    rw [hϑ_def, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hNr, abs_of_pos ht]
    nlinarith
  have h0ϑ : |(N : ℝ) * 0| ≤ Θ₁ := by simpa using hΘ0
  have hσ' : -1 / 2 ≤ s'.re := by rw [hs're]; have : (0 : ℝ) ≤ (r + 1) / N := by positivity
                                  linarith
  have hθ' : t' * |s'.im| ≤ Θ₁ := by rw [hs'im]; exact hΘ
  have hθ'' : |t' * s'.im| ≤ Θ₁ := by rwa [abs_mul, abs_of_pos ht']
  set K := n60c_K Θ₁
  set δ := n60c_delta N Θ₁
  have hδ := n60c_delta_pos N Θ₁
  set E1 := 1 * N * (1 + t * N) / δ
  set E2 := G * N * (1 + t * N) / δ
  set X := n60c_B (max (t' * s'.re) 0) + (t' * s'.im) ^ 2 / 4
  set num := fun n : ℕ ↦ qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n
  set den := fun n : ℕ ↦ qPochhammer (-(cexp (-(N * t * k)) * (ζ * (Real.exp (-t) : ℂ)) ^ (r + 1)))
    (ζ * (Real.exp (-t) : ℂ)) n
  -- the finite bound
  have hfin : ∀ M : ℕ, ‖num (N * (M + 1)) / den (N * (M + 1))‖ ≤
      2 * Real.exp (E1 + E2 + K) * (2 * Real.exp (K / 2) * Real.exp (X / t')) := by
    intro M
    have hnb := (n60c_block hN hζ hΘ₁ h0ϑ zero_le_one ht 1 (M + 1)).1
    have hdb := (n60c_block hN hζ hΘ₁ hϑ (G := G) (Real.exp_pos _).le ht (r + 1) (M + 1)).2
    have hnum2 := n60c_fB_num_le N ht M
    have hP := n60c_ratio_bound hΘ₁ ht' hσ' hθ' M
    have hden_eq : ∏ m ∈ range (M + 1), n60c_fB N G t ϑ (r + 1) m =
        qPochhammer (-cexp (-(t' * (s' + 1)))) (n57_q t') M *
          (1 + cexp (-(t' * (s' + (0 : ℝ))))) := by
      rw [n60c_den_eq, prod_range_succ']
      simp_rw [hG_def, hϑ_def, n60c_fB_den_eq hN0]
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ht'_def, hs'_def]; congr 2; push_cast; field_simp
      · rw [ht'_def, hs'_def]; congr 2; push_cast; field_simp
    rw [hden_eq, norm_mul] at hdb
    have g1 := n60c_norm_one_add_cexp_ge hΘ₁ hθ'' 0
    have gP : 0 < ‖qPochhammer (-cexp (-(t' * (s' + 1)))) (n57_q t') M‖ := by
      rw [n60c_den_eq, norm_prod]
      exact prod_pos fun i _ ↦ lt_of_lt_of_le (Real.exp_pos _)
        (n60c_norm_one_add_cexp_ge hΘ₁ hθ'' _)
    simp only [num, den]
    rw [n60c_num_fA, n60c_den_fA, norm_div]
    rw [norm_div] at hP
    set a := ‖qPochhammer (-n57_q t') (n57_q t') M‖
    set b := ‖qPochhammer (-cexp (-(t' * (s' + 1)))) (n57_q t') M‖
    set c := ‖1 + cexp (-(t' * (s' + (0 : ℝ))))‖
    have hY : 0 < Real.exp (-K) * b * Real.exp (-E2) := by positivity
    have hden_ge : Real.exp (-K) * b * Real.exp (-E2) ≤
        ‖∏ i ∈ range (N * (M + 1)), n60c_fA G t ϑ ζ (r + 1) i‖ := by
      have h1 : Real.exp (-K) * b ≤ b * c := by nlinarith [norm_nonneg (1 : ℂ)]
      have h2 : b * c * Real.exp (-E2) ≤
          ‖∏ i ∈ range (N * (M + 1)), n60c_fA G t ϑ ζ (r + 1) i‖ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
      nlinarith [Real.exp_pos (-E2)]
    have hnum_le : ‖∏ i ∈ range (N * (M + 1)), n60c_fA 1 t 0 ζ 1 i‖ ≤ 2 * a * Real.exp E1 := by
      have := mul_le_mul_of_nonneg_right hnum2 (Real.exp_pos E1).le
      linarith
    calc _ ≤ (2 * a * Real.exp E1) / (Real.exp (-K) * b * Real.exp (-E2)) :=
          div_le_div₀ (by positivity) hnum_le hY hden_ge
      _ = 2 * Real.exp (E1 + E2 + K) * (a / b) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
          field_simp
      _ ≤ _ := by gcongr
  -- the limit
  have hden0 := n57_Pr_den_ne_zero hN0 hN hζ ht r (k := k) (by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith)
  have hlim := ((tendsto_qPochhammer_qPochhammerInf (-(ζ * (Real.exp (-t) : ℂ)))
    (n57_norm_zq hN0 hζ ht)).div
    (tendsto_qPochhammer_qPochhammerInf _ (n57_norm_zq hN0 hζ ht)) hden0).comp
    (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ N * (M + 1) by nlinarith) tendsto_id)
  have hmain := le_of_tendsto' hlim.norm fun M ↦ hfin M
  -- compare the constants and the exponent
  have hB : n60c_B (max (t' * s'.re) 0) ≤ n60c_B (max (t' * k.re) 0) + t' * Real.log 2 := by
    have e : t' * s'.re = t' * k.re + N * t * (r + 1) := by
      rw [hs're, ht'_def]; field_simp
    have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
    have hd0 : 0 ≤ N * t * ((r : ℝ) + 1) := by positivity
    have hd1 : N * t * ((r : ℝ) + 1) ≤ t' := by
      rw [ht'_def]; calc N * t * ((r : ℝ) + 1) ≤ N * t * N := by gcongr
        _ = _ := by ring
    have hle : max (t' * k.re) 0 ≤ max (t' * s'.re) 0 := by
      rw [e]; exact max_le_max (by linarith) le_rfl
    have hdiff : max (t' * s'.re) 0 - max (t' * k.re) 0 ≤ t' := by
      rw [e]
      have h1 : max (t' * k.re + N * t * (r + 1)) 0 ≤ max (t' * k.re) 0 + N * t * (r + 1) :=
        max_le (by linarith [le_max_left (t' * k.re) 0]) (by linarith [le_max_right (t' * k.re) 0])
      linarith
    have := n60c_B_lip (le_max_right _ _) hle
    have hl2 := Real.log_pos one_lt_two
    nlinarith
  have hX : X / t' ≤ (n60c_B (max (t' * k.re) 0) + (t' * k.im) ^ 2 / 4) / t' + Real.log 2 := by
    have e : (t' * s'.im) = t' * k.im := by rw [hs'im]
    simp only [X, e]
    rw [div_add' _ _ _ ht'.ne', div_le_div_iff_of_pos_right ht']
    linarith
  have hG : G ≤ Real.exp (N / 2) := by
    rw [hG_def, Real.exp_le_exp]; nlinarith
  have hE : E1 + E2 ≤ (N * (1 + N) + Real.exp (N / 2) * N * (1 + N)) / δ :=
    n60c_E_le ht.le ht1 hG hδ
  refine hmain.trans ?_
  unfold n60c_CPr
  have h1 := Real.exp_le_exp.2 hX
  rw [Real.exp_add, Real.exp_log two_pos] at h1
  have h2 := Real.exp_le_exp.2 hE
  rw [Real.exp_add]
  calc 2 * (Real.exp (E1 + E2) * Real.exp K) * (2 * Real.exp (K / 2) * Real.exp (X / t')) ≤
      2 * (Real.exp ((N * (1 + N) + Real.exp (N / 2) * N * (1 + N)) / δ) * Real.exp K) *
        (2 * Real.exp (K / 2) * (Real.exp ((n60c_B (max (t' * k.re) 0) +
          (t' * k.im) ^ 2 / 4) / t') * 2)) := by gcongr
    _ = _ := by ring

end MockTheta.N60
