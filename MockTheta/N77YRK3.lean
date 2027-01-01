module

public import MockTheta.N77YRK2
public import QSeries.Analytic.RootPochLayers
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 for `k = 3`

For `k = 3`, `1 ≤ ℓ ≤ 3` and every root of unity `ξ` (order `m`), `F₁(3, ℓ; q)` and `F₃(3, ℓ; q)`
have the finite sums as radial limits at `ξ`: Tannery's theorem (`n77_yy_radial`) with the
dominating sequence `C(n + 2)²(2ν + 1)(4/5)^ν`, `ν = ⌊n/m⌋`.

The bound for one chain `p₁ ≤ p₂ ≤ N` of `H_N(3, ℓ; b; q)` at `q = ρξ`, with `Q = ρ^{m²} = x²`,
`P_i = ⌊p_i/m⌋`, `μ_i = min(P_i, ν)`: the Gaussian factors `ρ^{p_i²} ≤ x^{2μ_i²}` are put on the
first `μ_i` factors of `ρ^{n(n+1)/2}(Q; Q)_ν ≤ Π_{l<ν}(1 − x^{2l+2})x^{2l+1}`, which raises the
exponent `c_l` of the `l`-th factor to `1 + 2[l < μ₁] + 2[l < μ₂]`, and
`(1 − w)w^c ≤ 1/4, 27/256, 3125/46656` for `c = 1, 3, 5` (`QSeries.Analytic.prod_layers_le`).
The two Gaussian binomials are at most `K·3^a(3/2)^γ` (`a`, `γ` the reduced indices), in total
`≤ K²C·3^ν(27/16)^{μ₁}(9/4)^{μ₂}`. Per factor `l` the product is at most
`max(3/4, 729/1024, 2278125/2985984) < 4/5`.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-! ## Layers -/

lemma n77_yy_ind_sum {μ ν : ℕ} (h : μ ≤ ν) :
    ∑ l ∈ range ν, (2 * l + 1) * (if l < μ then 1 else 0) = μ ^ 2 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, show (range ν).filter (· < μ) = range μ by
    ext l; simp only [mem_filter, mem_range]; omega, sum_range_two_mul_add_one]

lemma n77_yy_ind_prod (a : ℝ) {μ ν : ℕ} (h : μ ≤ ν) :
    ∏ l ∈ range ν, (if l < μ then a else 1) = a ^ μ := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, show (range ν).filter (· < μ) = range μ by
    ext l; simp only [mem_filter, mem_range]; omega, card_range]

/-- The exponents of the layers. -/
def n77_yy_c3 (μ₁ μ₂ l : ℕ) : ℕ :=
  1 + 2 * (if l < μ₁ then 1 else 0) + 2 * (if l < μ₂ then 1 else 0)

/-- The bounds of the layers. -/
def n77_yy_G3 (μ₁ μ₂ l : ℕ) : ℝ :=
  if l < μ₁ then 3125 / 46656 else if l < μ₂ then 27 / 256 else 1 / 4

/-- The binomial growth per factor. -/
def n77_yy_B3 (μ₁ μ₂ l : ℕ) : ℝ :=
  3 * (if l < μ₁ then 27 / 16 else 1) * (if l < μ₂ then 9 / 4 else 1)

lemma n77_yy_G3_spec {μ₁ μ₂ : ℕ} (h : μ₁ ≤ μ₂) (l : ℕ) (w : ℝ) (h0 : 0 ≤ w) (_h1 : w ≤ 1) :
    (1 - w) * w ^ n77_yy_c3 μ₁ μ₂ l ≤ n77_yy_G3 μ₁ μ₂ l := by
  unfold n77_yy_c3 n77_yy_G3
  by_cases h₁ : l < μ₁
  · simp only [h₁, (h₁.trans_le h), ↓reduceIte]; exact one_sub_mul_pow_five_le h0
  · by_cases h₂ : l < μ₂
    · simp only [h₁, h₂, ↓reduceIte]; exact one_sub_mul_pow_three_le h0
    · simp only [h₁, h₂]; exact one_sub_mul_pow_one_le

lemma n77_yy_GB3 {μ₁ μ₂ : ℕ} (h : μ₁ ≤ μ₂) (l : ℕ) :
    n77_yy_G3 μ₁ μ₂ l * n77_yy_B3 μ₁ μ₂ l ≤ 4 / 5 := by
  unfold n77_yy_G3 n77_yy_B3
  by_cases h₁ : l < μ₁
  · simp only [h₁, (h₁.trans_le h), ↓reduceIte]; norm_num
  · by_cases h₂ : l < μ₂
    · simp only [h₁, h₂, ↓reduceIte]; norm_num
    · simp only [h₁, h₂]; norm_num

lemma n77_yy_B3_prod {μ₁ μ₂ ν : ℕ} (h1 : μ₁ ≤ ν) (h2 : μ₂ ≤ ν) :
    ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l = 3 ^ ν * (27 / 16) ^ μ₁ * (9 / 4) ^ μ₂ := by
  unfold n77_yy_B3
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, n77_yy_ind_prod _ h1,
    n77_yy_ind_prod _ h2]

/-- **The main factor for `k = 3`**: `ρ^{N(N+1)/2}ρ^{p₁²}ρ^{p₂²}(Q; Q)_ν ≤ (2ν + 1)Π G_l`. -/
lemma n77_yy_main3 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {m ν N μ₁ μ₂ p₁ p₂ : ℕ}
    (h12 : μ₁ ≤ μ₂) (h2ν : μ₂ ≤ ν) (hN : m * ν ≤ N) (hp₁ : m * μ₁ ≤ p₁) (hp₂ : m * μ₂ ≤ p₂) :
    ρ ^ (N * (N + 1) / 2) * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) *
        ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) ≤
      (2 * ν + 1) * ∏ l ∈ range ν, n77_yy_G3 μ₁ μ₂ l := by
  set σ := Real.sqrt ρ with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ1 : σ ≤ 1 := Real.sqrt_le_one.2 h1
  have hσρ : σ ^ 2 = ρ := Real.sq_sqrt h0
  set x := σ ^ (m * m) with hx
  have hx0 : 0 ≤ x := pow_nonneg hσ0 _
  have hx1 : x ≤ 1 := pow_le_one₀ hσ0 hσ1
  have hQ : ρ ^ (m * m) = x ^ 2 := by rw [hx, ← hσρ, ← pow_mul, ← pow_mul, mul_comm]
  have htri : ρ ^ (N * (N + 1) / 2) ≤ x ^ (ν ^ 2) := by
    have hd : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self N).two_dvd
    rw [← hσρ, ← pow_mul, hd, hx, ← pow_mul]
    apply pow_le_pow_of_le_one hσ0 hσ1
    have : m * ν * (m * ν) ≤ N * N := Nat.mul_le_mul hN hN
    nlinarith
  have hgau : ∀ {μ p : ℕ}, m * μ ≤ p → ρ ^ (p ^ 2) ≤ x ^ (2 * μ ^ 2) := by
    intro μ p hp
    rw [← hσρ, ← pow_mul, hx, ← pow_mul]
    apply pow_le_pow_of_le_one hσ0 hσ1
    have : m * μ * (m * μ) ≤ p * p := Nat.mul_le_mul hp hp
    nlinarith
  have hsum : ν ^ 2 + 2 * μ₁ ^ 2 + 2 * μ₂ ^ 2 =
      ∑ l ∈ range ν, (2 * l + 1) * n77_yy_c3 μ₁ μ₂ l := by
    have e : ∑ l ∈ range ν, (2 * l + 1) * n77_yy_c3 μ₁ μ₂ l = ∑ l ∈ range ν, (2 * l + 1) +
        2 * ∑ l ∈ range ν, (2 * l + 1) * (if l < μ₁ then 1 else 0) +
        2 * ∑ l ∈ range ν, (2 * l + 1) * (if l < μ₂ then 1 else 0) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by unfold n77_yy_c3; ring
    rw [e, sum_range_two_mul_add_one, n77_yy_ind_sum (h12.trans h2ν), n77_yy_ind_sum h2ν]
  have hP0 : 0 ≤ ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) := prod_nonneg fun l _ ↦ by
    rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  calc ρ ^ (N * (N + 1) / 2) * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) *
        ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1))
      ≤ x ^ (ν ^ 2) * x ^ (2 * μ₁ ^ 2) * x ^ (2 * μ₂ ^ 2) *
          ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) := by
        gcongr
        · exact hgau hp₁
        · exact hgau hp₂
    _ = ∏ l ∈ range ν, ((1 - x ^ (2 * l + 2)) * x ^ ((2 * l + 1) * n77_yy_c3 μ₁ μ₂ l)) := by
        rw [← pow_add, ← pow_add, hsum, ← prod_pow_eq_pow_sum, hQ, mul_comm, ← prod_mul_distrib]
        exact prod_congr rfl fun l _ ↦ by rw [← pow_mul]; ring_nf
    _ ≤ _ := prod_layers_le hx0 hx1 ν _ _ (n77_yy_G3_spec h12)

/-! ## The Gaussian binomials -/

lemma n77_yy_div_sub {m : ℕ} (hm : 0 < m) {n p : ℕ} (hp : p ≤ n) : (n - p) / m ≤ n / m - p / m := by
  have hPν : p / m ≤ n / m := Nat.div_le_div_right hp
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 ?_)
  have h1 : n < m * (n / m + 1) := Nat.lt_mul_div_succ n hm
  have h2 : p / m * m ≤ p := Nat.div_mul_le_self p m
  have h3 : p / m * m ≤ n / m * m := Nat.mul_le_mul_right m hPν
  have e1 : (n / m - p / m).succ * m = n / m * m - p / m * m + m := by
    rw [Nat.succ_mul, Nat.sub_mul]
  have e2 : m * (n / m + 1) = n / m * m + m := by ring
  rw [e1]; rw [e2] at h1
  generalize n / m * m = X at *
  generalize p / m * m = Y at *
  omega

lemma n77_yy_div_two {m : ℕ} (hm : 0 < m) {p c : ℕ} (hc : c ≤ 2 * p + 1) :
    c / m ≤ 2 * (p / m) + 1 := by
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 ?_)
  have h1 : p < m * (p / m + 1) := Nat.lt_mul_div_succ p hm
  have e : (2 * (p / m) + 1).succ * m = 2 * (m * (p / m + 1)) := by rw [Nat.succ_mul]; ring
  rw [e]
  generalize m * (p / m + 1) = X at *
  omega

lemma n77_yy_div_four {m : ℕ} (hm : 0 < m) {p₁ p₂ c : ℕ} (hc : c ≤ 2 * p₁ + 2 * p₂ + 2) :
    c / m ≤ 2 * (p₁ / m) + 2 * (p₂ / m) + 3 := by
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 ?_)
  have h1 : p₁ < m * (p₁ / m + 1) := Nat.lt_mul_div_succ p₁ hm
  have h2 : p₂ < m * (p₂ / m + 1) := Nat.lt_mul_div_succ p₂ hm
  have e : (2 * (p₁ / m) + 2 * (p₂ / m) + 3).succ * m =
      2 * (m * (p₁ / m + 1)) + 2 * (m * (p₂ / m + 1)) := by rw [Nat.succ_mul]; ring
  rw [e]
  generalize m * (p₁ / m + 1) = X at *
  generalize m * (p₂ / m + 1) = Y at *
  omega

/-- The two binomials of a chain of `H_N(3, ℓ; b; q)`:
`3^{a₁}(3/2)^{γ₁}3^{a₂}(3/2)^{γ₂} ≤ (81/16)3^{⌊N/m⌋}(27/16)^{P₁}(9/4)^{P₂}`. -/
lemma n77_yy_k3_comb {m : ℕ} (hm : 0 < m) {N p₁ p₂ c₁ c₂ : ℕ} (h12 : p₁ ≤ p₂) (h2N : p₂ ≤ N)
    (hc₁ : c₁ ≤ 2 * p₁ + 1) (hc₂ : c₂ ≤ 2 * p₁ + 2 * p₂ + 2) :
    (3 : ℝ) ^ ((p₂ - p₁) / m) * (3 / 2) ^ (c₁ / m) * (3 ^ ((N - p₂) / m) * (3 / 2) ^ (c₂ / m)) ≤
      81 / 16 * 3 ^ (N / m) * (27 / 16) ^ (p₁ / m) * (9 / 4) ^ (p₂ / m) := by
  have hP12 : p₁ / m ≤ p₂ / m := Nat.div_le_div_right h12
  have hP2N : p₂ / m ≤ N / m := Nat.div_le_div_right h2N
  calc (3 : ℝ) ^ ((p₂ - p₁) / m) * (3 / 2) ^ (c₁ / m) * (3 ^ ((N - p₂) / m) * (3 / 2) ^ (c₂ / m))
      ≤ 3 ^ (p₂ / m - p₁ / m) * (3 / 2) ^ (2 * (p₁ / m) + 1) *
          (3 ^ (N / m - p₂ / m) * (3 / 2) ^ (2 * (p₁ / m) + 2 * (p₂ / m) + 3)) := by
        gcongr
        · norm_num
        · exact n77_yy_div_sub hm h12
        · norm_num
        · exact n77_yy_div_two hm hc₁
        · norm_num
        · exact n77_yy_div_sub hm h2N
        · norm_num
        · exact n77_yy_div_four hm hc₂
    _ = 81 / 16 * 3 ^ (N / m) * (27 / 16) ^ (p₁ / m) * (9 / 4) ^ (p₂ / m) := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hP12
        obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hP2N
        rw [hv, hu, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        generalize p₁ / m = P
        rw [show ((3 : ℝ) / 2) ^ (2 * P + 1) = (9 / 4) ^ P * (3 / 2) by
              rw [pow_succ, pow_mul]; norm_num,
          show ((3 : ℝ) / 2) ^ (2 * P + 2 * (P + u) + 3) = (81 / 16) ^ P * (9 / 4) ^ u * (27 / 8) by
              rw [show 2 * P + 2 * (P + u) + 3 = 4 * P + 2 * u + 3 by ring, pow_add, pow_add,
                pow_mul, pow_mul]; norm_num,
          show ((81 : ℝ) / 16) ^ P = 3 ^ P * (27 / 16) ^ P by rw [← mul_pow]; norm_num]
        ring

/-- **One chain of `H_N(3, ℓ; b; q)`**, with the main factor: at `q = ρξ`, `ρ₀ ≤ ρ < 1`,
`n ≤ N ≤ n + 1`, the chain `p₁ ≤ p₂ ≤ N` contributes at most
`K³·C·(2ν + 1)(4/5)^ν`, `ν = ⌊n/m⌋`, `C = (81/16)·3·(27/16)·(9/4)`. -/
lemma n77_yy_pair3 {m : ℕ} (hm : 0 < m) {ξ : ℂ} {K ρ₀ : ℝ} (hK : 0 ≤ K) (hρ₀ : 0 ≤ ρ₀)
    (hb : ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ N : ℕ, ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_N‖ ≤
        K * ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) ∧
      ∀ A B : ℕ, ‖qChoose ((ρ : ℂ) * ξ) (A + B) A‖ ≤ K * ((A / m + B / m).choose (A / m) : ℝ))
    {ρ : ℝ} (h0 : ρ₀ ≤ ρ) (h1 : ρ < 1) {n N p₁ p₂ c₁ c₂ : ℕ} (hnN : n ≤ N) (hNn : N ≤ n + 1)
    (h12 : p₁ ≤ p₂) (h2N : p₂ ≤ N) (hc₁ : c₁ ≤ 2 * p₁ + 1) (hc₂ : c₂ ≤ 2 * p₁ + 2 * p₂ + 2) :
    ρ ^ (N * (N + 1) / 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) *
        ‖qChoose ((ρ : ℂ) * ξ) (p₂ - p₁ + c₁) (p₂ - p₁)‖ *
        ‖qChoose ((ρ : ℂ) * ξ) (N - p₂ + c₂) (N - p₂)‖ ≤
      K ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) *
        ((2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m)) := by
  have hρ0 : 0 ≤ ρ := hρ₀.trans h0
  set ν := n / m with hν
  set P₁ := p₁ / m
  set P₂ := p₂ / m
  set μ₁ := min P₁ ν
  set μ₂ := min P₂ ν
  have hP12 : P₁ ≤ P₂ := Nat.div_le_div_right h12
  have h12μ : μ₁ ≤ μ₂ := min_le_min_right _ hP12
  have h2ν : μ₂ ≤ ν := min_le_right _ _
  have h1ν : μ₁ ≤ ν := min_le_right _ _
  have hmν : m * ν ≤ N := (Nat.mul_div_le n m).trans hnN
  have hp₁ : m * μ₁ ≤ p₁ := (Nat.mul_le_mul_left m (min_le_left _ _)).trans (Nat.mul_div_le p₁ m)
  have hp₂ : m * μ₂ ≤ p₂ := (Nat.mul_le_mul_left m (min_le_left _ _)).trans (Nat.mul_div_le p₂ m)
  have hN' : N / m ≤ ν + 1 := (Nat.div_le_div_right hNn).trans (n77_yy_succ_div_le hm n)
  have hP2' : P₂ ≤ μ₂ + 1 := by
    have : P₂ ≤ N / m := Nat.div_le_div_right h2N
    omega
  have hP1' : P₁ ≤ μ₁ + 1 := by omega
  -- the binomials
  have hq1 := (hb ρ h0 h1).2 (p₂ - p₁) c₁
  have hq2 := (hb ρ h0 h1).2 (N - p₂) c₂
  have hbin : ‖qChoose ((ρ : ℂ) * ξ) (p₂ - p₁ + c₁) (p₂ - p₁)‖ *
      ‖qChoose ((ρ : ℂ) * ξ) (N - p₂ + c₂) (N - p₂)‖ ≤
      K ^ 2 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) * ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l := by
    rw [n77_yy_B3_prod h1ν h2ν]
    calc _ ≤ (K * (3 ^ ((p₂ - p₁) / m) * (3 / 2) ^ (c₁ / m))) *
          (K * (3 ^ ((N - p₂) / m) * (3 / 2) ^ (c₂ / m))) :=
          mul_le_mul (hq1.trans (mul_le_mul_of_nonneg_left (n77_yy_choose_le _ _) hK))
            (hq2.trans (mul_le_mul_of_nonneg_left (n77_yy_choose_le _ _) hK)) (norm_nonneg _)
            (by positivity)
      _ = K ^ 2 * ((3 : ℝ) ^ ((p₂ - p₁) / m) * (3 / 2) ^ (c₁ / m) *
          (3 ^ ((N - p₂) / m) * (3 / 2) ^ (c₂ / m))) := by ring
      _ ≤ K ^ 2 * (81 / 16 * 3 ^ (N / m) * (27 / 16) ^ P₁ * (9 / 4) ^ P₂) :=
          mul_le_mul_of_nonneg_left (n77_yy_k3_comb hm h12 h2N hc₁ hc₂) (by positivity)
      _ ≤ K ^ 2 * (81 / 16 * 3 ^ (ν + 1) * (27 / 16) ^ (μ₁ + 1) * (9 / 4) ^ (μ₂ + 1)) := by
          gcongr <;> norm_num
      _ = _ := by ring
  have hmain := n77_yy_main3 hρ0 h1.le h12μ h2ν hmν hp₁ hp₂
  have hP := (hb ρ h0 h1).1 n
  rw [← hν] at hP
  set Pr := ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1))
  have hGB : (∏ l ∈ range ν, n77_yy_G3 μ₁ μ₂ l) * ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l ≤
      (4 / 5) ^ ν := by
    rw [← prod_mul_distrib]
    calc _ ≤ ∏ l ∈ range ν, (4 / 5 : ℝ) := prod_le_prod₀ (fun l _ ↦ by
          unfold n77_yy_G3 n77_yy_B3; split_ifs <;> norm_num) fun l _ ↦ n77_yy_GB3 h12μ l
      _ = _ := by rw [prod_const, card_range]
  have hB0 : 0 ≤ ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l := prod_nonneg fun l _ ↦ by
    unfold n77_yy_B3; split_ifs <;> norm_num
  have hρp : 0 ≤ ρ ^ (N * (N + 1) / 2) * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) := by positivity
  calc ρ ^ (N * (N + 1) / 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) *
        ‖qChoose ((ρ : ℂ) * ξ) (p₂ - p₁ + c₁) (p₂ - p₁)‖ *
        ‖qChoose ((ρ : ℂ) * ξ) (N - p₂ + c₂) (N - p₂)‖
      = (ρ ^ (N * (N + 1) / 2) * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) *
          ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖) *
        (‖qChoose ((ρ : ℂ) * ξ) (p₂ - p₁ + c₁) (p₂ - p₁)‖ *
          ‖qChoose ((ρ : ℂ) * ξ) (N - p₂ + c₂) (N - p₂)‖) := by ring
    _ ≤ (K * (ρ ^ (N * (N + 1) / 2) * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) * Pr)) *
        (K ^ 2 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) * ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l) := by
        have hPr0 : 0 ≤ Pr := prod_nonneg fun l _ ↦ by
          rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 h1.le)
        refine mul_le_mul ?_ hbin (by positivity) (mul_nonneg hK (mul_nonneg hρp hPr0))
        calc _ ≤ ρ ^ (N * (N + 1) / 2) * ρ ^ (p₁ ^ 2) * ρ ^ (p₂ ^ 2) * (K * Pr) :=
              mul_le_mul_of_nonneg_left hP hρp
          _ = _ := by ring
    _ ≤ (K * ((2 * ν + 1) * ∏ l ∈ range ν, n77_yy_G3 μ₁ μ₂ l)) *
        (K ^ 2 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) * ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l) := by
        gcongr
    _ = K ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) * ((2 * ν + 1) *
        ((∏ l ∈ range ν, n77_yy_G3 μ₁ μ₂ l) * ∏ l ∈ range ν, n77_yy_B3 μ₁ μ₂ l)) := by ring
    _ ≤ _ := by gcongr

/-- **`H_N(3, ℓ; b; q)` with the main factor**: for `n ≤ N ≤ n + 1`, `b ≤ 1`,
`ρ^{N(N+1)/2}‖(q; q)_n‖‖H_N(3, ℓ; b; q)‖ ≤ (N + 1)²K³C(2ν + 1)(4/5)^ν`. -/
lemma n77_yy_H3_term {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) {K ρ₀ : ℝ}
    (hK : 0 ≤ K) (hρ₀ : 0 ≤ ρ₀)
    (hb : ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ N : ℕ, ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_N‖ ≤
        K * ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) ∧
      ∀ A B : ℕ, ‖qChoose ((ρ : ℂ) * ξ) (A + B) A‖ ≤ K * ((A / m + B / m).choose (A / m) : ℝ))
    {ρ : ℝ} (h0 : ρ₀ ≤ ρ) (h1 : ρ < 1) (ℓ b : ℕ) (hb1 : b ≤ 1) {n N : ℕ} (hnN : n ≤ N)
    (hNn : N ≤ n + 1) :
    ρ ^ (N * (N + 1) / 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ *
        ‖N6.n6_t278_H ((ρ : ℂ) * ξ) 3 ℓ b N‖ ≤
      (N + 1) * ((N + 1) * (K ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) *
        ((2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m)))) := by
  have hρ0 : 0 ≤ ρ := hρ₀.trans h0
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hm.ne'
  have hq : ‖(ρ : ℂ) * ξ‖ = ρ := by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
  set M := K ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) *
    ((2 * (n / m : ℕ) + 1) * (4 / 5 : ℝ) ^ (n / m)) with hM
  have hM0 : 0 ≤ M := by positivity
  set A := ρ ^ (N * (N + 1) / 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ with hA
  have hA0 : 0 ≤ A := by positivity
  have hpw : ∀ e f : ℕ, ‖((ρ : ℂ) * ξ) ^ (e ^ 2 + f)‖ ≤ ρ ^ (e ^ 2) := fun e f ↦ by
    rw [norm_pow, hq, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 h1.le)
  simp only [N6.n6_t278_H, show (3 : ℕ) - 1 = 2 from rfl, N6.n6_t278_cs, zero_add]
  calc A * ‖∑ x ∈ Icc 0 N, _‖ ≤ A * ∑ x ∈ Icc 0 N, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hA0
    _ = ∑ x ∈ Icc 0 N, A * ‖_‖ := mul_sum _ _ _
    _ ≤ ∑ x ∈ Icc 0 N, ((N + 1) * M) := sum_le_sum fun p₁ hp₁ ↦ ?_
    _ = (N + 1) * ((N + 1) * M) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hp₁N : p₁ ≤ N := (mem_Icc.1 hp₁).2
  split_ifs with hc
  swap
  · rw [norm_zero, mul_zero]; positivity
  set c₁ := 2 * p₁ + N6.n6_t278_chi ℓ 1 - b with hc₁
  have hc₁le : c₁ ≤ 2 * p₁ + 1 := by have := n77_yy_chi_le ℓ 1; omega
  rw [norm_mul]
  have hf₁ : ‖N6.n6_t278_facH ((ρ : ℂ) * ξ) b 0 p₁ 0‖ ≤ ρ ^ (p₁ ^ 2) := by
    rw [N6.n6_t278_facH, Nat.sub_zero, add_zero, qChoose_self, mul_one]
    exact hpw _ _
  have hinner : ∀ p₂ ∈ Icc p₁ N, A * ρ ^ (p₁ ^ 2) * ‖(if b ≤ c₁ + 2 * p₂ +
      N6.n6_t278_chi ℓ (1 + 1) then N6.n6_t278_facH ((ρ : ℂ) * ξ) b p₁ p₂ c₁ *
      qChoose ((ρ : ℂ) * ξ) (N - p₂ + (c₁ + 2 * p₂ + N6.n6_t278_chi ℓ (1 + 1) - b)) (N - p₂)
      else 0)‖ ≤ M := by
    intro p₂ hp₂
    have h12 : p₁ ≤ p₂ := (mem_Icc.1 hp₂).1
    have h2N : p₂ ≤ N := (mem_Icc.1 hp₂).2
    split_ifs with hc'
    swap
    · rw [norm_zero, mul_zero]; exact hM0
    set c₂ := c₁ + 2 * p₂ + N6.n6_t278_chi ℓ (1 + 1) - b with hc₂
    have hc₂le : c₂ ≤ 2 * p₁ + 2 * p₂ + 2 := by have := n77_yy_chi_le ℓ (1 + 1); omega
    rw [norm_mul, N6.n6_t278_facH, norm_mul]
    have hpair := n77_yy_pair3 hm hK hρ₀ hb h0 h1 hnN hNn h12 h2N hc₁le hc₂le
    calc A * ρ ^ (p₁ ^ 2) * (‖((ρ : ℂ) * ξ) ^ (p₂ ^ 2 + (1 - b) * p₂)‖ *
          ‖qChoose ((ρ : ℂ) * ξ) (p₂ - p₁ + c₁) (p₂ - p₁)‖ *
          ‖qChoose ((ρ : ℂ) * ξ) (N - p₂ + c₂) (N - p₂)‖)
        ≤ A * ρ ^ (p₁ ^ 2) * (ρ ^ (p₂ ^ 2) * ‖qChoose ((ρ : ℂ) * ξ) (p₂ - p₁ + c₁) (p₂ - p₁)‖ *
          ‖qChoose ((ρ : ℂ) * ξ) (N - p₂ + c₂) (N - p₂)‖) := by
          gcongr; exact hpw _ _
      _ = _ := by rw [hA]; ring
      _ ≤ M := hpair
  calc A * (‖N6.n6_t278_facH ((ρ : ℂ) * ξ) b 0 p₁ 0‖ * ‖∑ x ∈ Icc p₁ N, _‖)
      ≤ A * (ρ ^ (p₁ ^ 2) * ∑ x ∈ Icc p₁ N, ‖_‖) := by
        gcongr
        exact norm_sum_le _ _
    _ = ∑ x ∈ Icc p₁ N, A * ρ ^ (p₁ ^ 2) * ‖_‖ := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ x ∈ Icc p₁ N, M := sum_le_sum hinner
    _ = (N + 1 - p₁ : ℕ) * M := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (N + 1) * M := by
        gcongr
        exact_mod_cast Nat.sub_le (N + 1) p₁

/-- **The dominating sequence for `k = 3`**: the `n`-th terms of `F₁(3, ℓ; q)` and `F₃(3, ℓ; q)`
at `q = ρξ`, `ρ₀ ≤ ρ < 1`, are at most `K(n + 2)²(2⌊n/m⌋ + 1)(4/5)^{⌊n/m⌋}`. -/
theorem n77_yy_k3_terms {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ ℓ n : ℕ, ‖(-1) ^ n * ((ρ : ℂ) * ξ) ^ ((n + 1).choose 2) *
          (((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n * N6.n6_t278_H ((ρ : ℂ) * ξ) 3 ℓ 0 n‖ ≤
        K * ((n + 2) ^ 2 * (2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m))) ∧
      (∀ ℓ n : ℕ, ‖(-1) ^ (n + 1) * ((ρ : ℂ) * ξ) ^ ((n + 2).choose 2) *
          (((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n * N6.n6_t278_H ((ρ : ℂ) * ξ) 3 ℓ 1 (n + 1)‖ ≤
        K * ((n + 2) ^ 2 * (2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m))) := by
  obtain ⟨K₁, ρ₀, hK₁, hρ₀0, hρ₀1, hb⟩ := norm_qChoose_root_le hm hξ
  refine ⟨K₁ ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)), ρ₀, by positivity, hρ₀1,
    fun ρ h0 h1 ↦ ⟨fun ℓ n ↦ ?_, fun ℓ n ↦ ?_⟩⟩
  all_goals
    have hρ0 : 0 ≤ ρ := hρ₀0.trans h0
    have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hm.ne'
    have hq : ‖(ρ : ℂ) * ξ‖ = ρ := by
      rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
  · have hH := n77_yy_H3_term hm hξ hK₁ hρ₀0 hb h0 h1 ℓ 0 (by norm_num) le_rfl (Nat.le_succ n)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hq,
      n77_yy_choose2_succ]
    refine hH.trans ?_
    have hn : ((n : ℝ) + 1) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
    calc ((n : ℝ) + 1) * ((n + 1) * (K₁ ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) *
          ((2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m))))
        = ((n : ℝ) + 1) * (n + 1) * (K₁ ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) *
          ((2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m))) := by ring
      _ ≤ ((n : ℝ) + 2) ^ 2 * (K₁ ^ 3 * (81 / 16 * 3 * (27 / 16) * (9 / 4)) *
          ((2 * (n / m : ℕ) + 1) * (4 / 5) ^ (n / m))) := by gcongr
      _ = _ := by ring
  · have hH := n77_yy_H3_term hm hξ hK₁ hρ₀0 hb h0 h1 ℓ 1 le_rfl (Nat.le_succ n) le_rfl
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hq,
      n77_yy_choose2_succ_succ]
    push_cast at hH
    refine hH.trans (le_of_eq (by ring))

/-- The dominating sequence for `k = 3` is summable. -/
lemma n77_yy_k3_summable {m : ℕ} (hm : 0 < m) (K : ℝ) :
    Summable fun n : ℕ ↦ K * ((n + 2) ^ 2 * (2 * (n / m : ℕ) + 1) * (4 / 5 : ℝ) ^ (n / m)) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_geom_bound_pow_div (x := 4 / 5) (by norm_num) (by norm_num) hm
  refine Summable.mul_left K ?_
  have hn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hs : Summable fun n : ℕ ↦ (5 / 4 : ℝ) * ((n : ℝ) ^ 3 * r ^ n * 2 + (n : ℝ) ^ 2 * r ^ n * 9 +
      (n : ℝ) ^ 1 * r ^ n * 12 + (n : ℝ) ^ 0 * r ^ n * 4) :=
    (((((summable_pow_mul_geometric_of_norm_lt_one 3 hn).mul_right 2).add
      ((summable_pow_mul_geometric_of_norm_lt_one 2 hn).mul_right 9)).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_right 12)).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hn).mul_right 4)).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
  have h1 : ((n / m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
  have h2 := hr n
  rw [show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num] at h2
  calc ((n : ℝ) + 2) ^ 2 * (2 * ((n / m : ℕ) : ℝ) + 1) * (4 / 5) ^ (n / m)
      ≤ ((n : ℝ) + 2) ^ 2 * (2 * n + 1) * (5 / 4 * r ^ n) := by gcongr
    _ = _ := by ring

/-- **(R) for `F₁(3, ℓ; q)`**: at every root of unity the radial limit is the finite sum. -/
theorem n77_yy_R1_k3 (ℓ : ℕ) : n77_xx_R1 3 ℓ := by
  intro x₀
  have hξ := N73.n73f_xi_prim x₀
  have hm := x₀.den_pos
  obtain ⟨K, ρ₀, -, hρ₀, hb⟩ := n77_yy_k3_terms hm hξ
  unfold n77_xx_F1
  rw [n77_xx_F1fin, ← hξ.eq_orderOf]
  refine n77_yy_radial (fun q n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n *
    N6.n6_t278_H q 3 ℓ 0 n) (fun n ↦ ?_) (fun n hn ↦ ?_) _ (n77_yy_k3_summable hm K) ρ₀ hρ₀
    fun ρ h0 h1 n ↦ (hb ρ h0 h1).1 ℓ n
  · exact ((continuous_const.mul (continuous_pow _)).mul (n77_yy_qq_cont n)).mul
      (n77_yy_H_cont 3 ℓ 0 n)
  · simp only [n77_yy_qq_root hξ hm hn, mul_zero, zero_mul]

/-- **(R) for `F₃(3, ℓ; q)`**: at every root of unity the radial limit is the finite sum. -/
theorem n77_yy_R3_k3 (ℓ : ℕ) : n77_xx_R3 3 ℓ := by
  intro x₀
  have hξ := N73.n73f_xi_prim x₀
  have hm := x₀.den_pos
  obtain ⟨K, ρ₀, -, hρ₀, hb⟩ := n77_yy_k3_terms hm hξ
  unfold n77_xx_F3
  rw [n77_xx_F3fin, ← hξ.eq_orderOf]
  refine n77_yy_radial (fun q n ↦ (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n *
    N6.n6_t278_H q 3 ℓ 1 (n + 1)) (fun n ↦ ?_) (fun n hn ↦ ?_) _ (n77_yy_k3_summable hm K) ρ₀
    hρ₀ fun ρ h0 h1 n ↦ (hb ρ h0 h1).2 ℓ n
  · exact ((continuous_const.mul (continuous_pow _)).mul (n77_yy_qq_cont n)).mul
      (n77_yy_H_cont 3 ℓ 1 (n + 1))
  · simp only [n77_yy_qq_root hξ hm hn, mul_zero, zero_mul]

/-- **v99 Corollary 6 for `k = 3`**: for `1 ≤ ℓ ≤ 3` and every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(3, ℓ; ζ⁻¹)` for `(α, β) = (7, 7 − 2ℓ)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(3, ℓ; ζ⁻¹)` for `(α, β) = (1, 7 − 2ℓ)`, with `F_j(3, ℓ; ξ)` the finite
sums up to the order of `ξ`.

Scope: `k = 3` only, no hypotheses: (P) is `n77_xx_P1`, `n77_xx_P3` and (R) is
`n77_yy_R1_k3`, `n77_yy_R3_k3` (Tannery's theorem with the dominating sequence of
`n77_yy_k3_terms`); `N_a^−` and the cone filter are those of `N73.n73f_corollary6`.
[formalises: v99 Corollary 6 (k = 3)] -/
theorem n77_yy_corollary6_k3 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 3) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 3 (n77_xx_i1 3 ℓ h1 h2)) *
        n73f_Nminus 3 (n73f_cls 3 (n77_xx_i1 3 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin 3 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 3 (n77_xx_i3 3 ℓ h1 h2)) *
        n73f_Nminus 3 (n73f_cls 3 (n77_xx_i3 3 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin 3 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) :=
  n77_xx_corollary6 3 ℓ h1 h2 (n77_yy_R1_k3 ℓ) (n77_yy_R3_k3 ℓ) w₀ K

end MockTheta.N77
