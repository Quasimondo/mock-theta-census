module

public import MockTheta.N77XCor6
public import QSeries.Analytic.RootPochTwoSided
public import QSeries.Analytic.OddRootRadial
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 for `k = 2`

For `k = 2`, `1 ≤ ℓ ≤ 2` and every root of unity `ξ` (order `m`), the series
`F₁(2, ℓ; q) = Σ_n (−1)ⁿq^{n(n+1)/2}(q)_n H_n(2, ℓ; 0; q)` and
`F₃(2, ℓ; q) = Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1} H_n(2, ℓ; 1; q)` have the finite sums as radial
limits at `ξ`. Proof: Tannery's theorem with a dominating sequence `C·n²·(3/4)^{⌊n/m⌋}`. With
`q = ρξ`, `Q = ρ^{m²}`, `ν = ⌊n/m⌋` (`QSeries.Analytic.norm_qChoose_root_le`,
`QSeries.Analytic.pow_tri_mul_prod_le`):

* `ρ^{n(n+1)/2}‖(q; q)_n‖ ≤ K·ρ^{n(n+1)/2}(Q; Q)_ν ≤ K(2ν + 1)/4^ν`;
* `‖[A + B; A]_q‖ ≤ K·binom(⌊A/m⌋ + ⌊B/m⌋, ⌊A/m⌋)`, and for the one Gaussian binomial of
  `H_n(2, ℓ; b; q)` (`A = n − p`, `B ≤ 2p + 1`) this is at most `K·(3/2)·3^ν`.

So the `n`-th term is at most `K²·(9/2)(n + 2)(2ν + 1)(3/4)^ν`, uniformly in `ρ` near `1`.
The general chain-sum lemmas (`n77_yy_cs_norm`, `n77_yy_H_cont`, `n77_yy_radial`) hold for every
`k`; for `k ≥ 3` the bound of the binomials by `3^{…}` is too weak (see the report of N77 Y).
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-! ## Chain sums: norms and continuity -/

/-- Norm bound for the chain sums `n6_t278_cs` by the chain sum of the majorants. -/
lemma n77_yy_cs_norm {fac : ℕ → ℕ → ℕ → ℂ} {fac' : ℕ → ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ}
    {g' : ℕ → ℕ → ℝ} (b ℓ N : ℕ) (hf : ∀ p p' c, ‖fac p p' c‖ ≤ fac' p p' c)
    (hg : ∀ m c, ‖g m c‖ ≤ g' m c) (r i p c : ℕ) :
    ‖N6.n6_t278_cs fac b ℓ N g r i p c‖ ≤ N6.n6_t278_cs fac' b ℓ N g' r i p c := by
  induction r generalizing i p c with
  | zero => exact hg p c
  | succ r ih =>
    simp only [N6.n6_t278_cs]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p' _ ↦ ?_)
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul (hf _ _ _) (ih _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (hf _ _ _))
    · simp

/-- `H_n(k, ℓ; b; q)` is a polynomial in `q`, so it is continuous. -/
lemma n77_yy_H_cont (k ℓ b n : ℕ) : Continuous fun q : ℂ ↦ N6.n6_t278_H q k ℓ b n := by
  have hq : ∀ (q : ℂ) (a c : ℕ), (Polynomial.evalRingHom q) (qChoose Polynomial.X a c) =
      qChoose q a c := fun q a c ↦ by
    rw [map_qChoose, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  have h : ∀ q : ℂ, N6.n6_t278_H q k ℓ b n =
      (N6.n6_t278_H (Polynomial.X : Polynomial ℂ) k ℓ b n).eval q := by
    intro q
    rw [← Polynomial.coe_evalRingHom, N6.n6_t278_H, N6.n6_t278_H, N6.n6_t278_map_cs]
    congr 1
    · funext p p' c
      simp only [N6.n6_t278_facH, map_mul, map_pow, hq, Polynomial.coe_evalRingHom,
        Polynomial.eval_X]
    · funext m c
      rw [hq]
  simp_rw [h]
  exact Polynomial.continuous _

/-- **Tannery at a root of unity**: if the terms `t(q, n)` are continuous in `q`, vanish at `ξ`
for `n ≥ m`, and are dominated on the radius near `ξ` by a summable sequence, then the radial
limit of `Σ_n t(q, n)` at `ξ` is the finite sum `Σ_{n<m} t(ξ, n)`. -/
lemma n77_yy_radial {m : ℕ} {ξ : ℂ} (t : ℂ → ℕ → ℂ) (hc : ∀ n, Continuous fun q ↦ t q n)
    (hz : ∀ n, m ≤ n → t ξ n = 0) (B : ℕ → ℝ) (hB : Summable B) (ρ₀ : ℝ) (hρ₀ : ρ₀ < 1)
    (hb : ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → ∀ n, ‖t ((ρ : ℂ) * ξ) n‖ ≤ B n) :
    Tendsto (fun ρ : ℝ ↦ ∑' n, t ((ρ : ℂ) * ξ) n) (𝓝[<] 1) (𝓝 (∑ n ∈ range m, t ξ n)) := by
  have hlin : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * ξ) (𝓝[<] 1) (𝓝 ξ) := by
    have : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * ξ := by fun_prop
    have h := this.tendsto 1
    simp only [ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ∀ n, ‖t ((ρ : ℂ) * ξ) n‖ ≤ B n := by
    have : Set.Ioo ρ₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hρ₀
    filter_upwards [this] with ρ hρ using hb ρ hρ.1.le hρ.2
  have h := tendsto_tsum_of_dominated_convergence hB
    (fun n ↦ ((hc n).tendsto ξ).comp hlin) hev
  rwa [tsum_eq_sum (s := range m) fun n hn ↦ hz n (by simpa using hn)] at h

/-! ## The bounds for `k = 2` -/

/-- `binom(a + g, a) ≤ 3^a (3/2)^g`. -/
lemma n77_yy_choose_le (a g : ℕ) : ((a + g).choose a : ℝ) ≤ 3 ^ a * (3 / 2) ^ g := by
  have h : ((a + g).choose g : ℝ) * 2 ^ g ≤ 3 ^ (a + g) := by
    have := add_pow (2 : ℝ) 1 (a + g)
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at this
    rw [this]
    have hmem : g ∈ range (a + g + 1) := mem_range.2 (by omega)
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i ↦ (2 : ℝ) ^ i * 1 ^ (a + g - i) *
      ((a + g).choose i : ℝ)) (fun i _ ↦ by positivity) hmem)
    simp; ring
  rw [Nat.choose_symm_add] at *
  rw [show (3 : ℝ) ^ a * (3 / 2) ^ g = 3 ^ (a + g) / 2 ^ g by rw [div_pow, pow_add]; ring,
    le_div_iff₀ (by positivity)]
  exact h

/-- The binomial of `H_n(2, ℓ; b; q)`: `3^{⌊(n−p)/m⌋}(3/2)^{⌊c/m⌋} ≤ (3/2)·3^{⌊n/m⌋}` for
`p ≤ n`, `c ≤ 2p + 1`. -/
lemma n77_yy_k2_comb {m : ℕ} (hm : 0 < m) {n p c : ℕ} (hp : p ≤ n) (hc : c ≤ 2 * p + 1) :
    (3 : ℝ) ^ ((n - p) / m) * (3 / 2) ^ (c / m) ≤ 3 / 2 * 3 ^ (n / m) := by
  set P := p / m with hP
  set ν := n / m with hν
  have hPν : P ≤ ν := Nat.div_le_div_right hp
  have ha : (n - p) / m ≤ ν - P := by
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 ?_)
    have h1 : n < m * (ν + 1) := Nat.lt_mul_div_succ n hm
    have h2 : P * m ≤ p := Nat.div_mul_le_self p m
    have h3 : P * m ≤ ν * m := Nat.mul_le_mul_right m hPν
    have e1 : (ν - P).succ * m = ν * m - P * m + m := by
      rw [Nat.succ_mul, Nat.sub_mul]
    have e2 : m * (ν + 1) = ν * m + m := by ring
    rw [e1]; rw [e2] at h1
    generalize ν * m = X at *
    generalize P * m = Y at *
    omega
  have hg : c / m ≤ 2 * P + 1 := by
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 ?_)
    have h1 : p < m * (P + 1) := Nat.lt_mul_div_succ p hm
    have e : (2 * P + 1).succ * m = 2 * (m * (P + 1)) := by rw [Nat.succ_mul]; ring
    rw [e]
    generalize m * (P + 1) = X at *
    omega
  calc (3 : ℝ) ^ ((n - p) / m) * (3 / 2) ^ (c / m) ≤ 3 ^ (ν - P) * (3 / 2) ^ (2 * P + 1) := by
        gcongr
        · norm_num
        · norm_num
    _ = 3 / 2 * (3 ^ (ν - P) * (9 / 4) ^ P) := by rw [pow_succ, pow_mul]; ring
    _ ≤ 3 / 2 * (3 ^ (ν - P) * 3 ^ P) := by gcongr; norm_num
    _ = 3 / 2 * 3 ^ ν := by rw [← pow_add, Nat.sub_add_cancel hPν]

lemma n77_yy_chi_le (ℓ r : ℕ) : N6.n6_t278_chi ℓ r ≤ 1 := by
  unfold N6.n6_t278_chi; split_ifs <;> omega

lemma n77_yy_succ_div_le {m : ℕ} (hm : 0 < m) (n : ℕ) : (n + 1) / m ≤ n / m + 1 := by
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 ?_)
  have h1 : n < m * (n / m + 1) := Nat.lt_mul_div_succ n hm
  have e : (n / m + 1).succ * m = m * (n / m + 1) + m := by rw [Nat.succ_mul]; ring
  rw [e]; omega

/-- `‖H_N(2, ℓ; b; q)‖ ≤ (N + 1)·K·(3/2)·3^{⌊N/m⌋}` at `q = ρξ`, `ρ₀ ≤ ρ < 1`, `b ≤ 1`. -/
lemma n77_yy_H2_norm {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) {K ρ₀ : ℝ}
    (hK : 0 ≤ K) (hρ₀ : 0 ≤ ρ₀)
    (hb : ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → ∀ A B : ℕ,
      ‖qChoose ((ρ : ℂ) * ξ) (A + B) A‖ ≤ K * ((A / m + B / m).choose (A / m) : ℝ))
    {ρ : ℝ} (h0 : ρ₀ ≤ ρ) (h1 : ρ < 1) (ℓ b N : ℕ) (hb1 : b ≤ 1) :
    ‖N6.n6_t278_H ((ρ : ℂ) * ξ) 2 ℓ b N‖ ≤ (N + 1) * (K * (3 / 2 * 3 ^ (N / m))) := by
  have hρ0 : 0 ≤ ρ := hρ₀.trans h0
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hm.ne'
  have hq1 : ‖(ρ : ℂ) * ξ‖ ≤ 1 := by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]; exact h1.le
  simp only [N6.n6_t278_H, show (2 : ℕ) - 1 = 1 from rfl, N6.n6_t278_cs, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ Icc 0 N, ‖_‖ ≤ ∑ p ∈ Icc 0 N, K * (3 / 2 * 3 ^ (N / m)) := sum_le_sum fun p hp ↦ ?_
    _ = (N + 1) * (K * (3 / 2 * 3 ^ (N / m))) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hpN : p ≤ N := (mem_Icc.1 hp).2
  split_ifs with hc
  · rw [norm_mul]
    have hf : ‖N6.n6_t278_facH ((ρ : ℂ) * ξ) b 0 p 0‖ ≤ 1 := by
      rw [N6.n6_t278_facH, Nat.sub_zero, add_zero, qChoose_self, mul_one, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hq1
    set c := 2 * p + N6.n6_t278_chi ℓ 1 - b with hcdef
    have hcle : c ≤ 2 * p + 1 := by have := n77_yy_chi_le ℓ 1; omega
    have hg : ‖qChoose ((ρ : ℂ) * ξ) (N - p + c) (N - p)‖ ≤ K * (3 / 2 * 3 ^ (N / m)) := by
      refine (hb ρ h0 h1 (N - p) c).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact (n77_yy_choose_le _ _).trans (n77_yy_k2_comb hm hpN hcle)
    calc ‖N6.n6_t278_facH ((ρ : ℂ) * ξ) b 0 p 0‖ * ‖qChoose ((ρ : ℂ) * ξ) (N - p + c) (N - p)‖
        ≤ 1 * (K * (3 / 2 * 3 ^ (N / m))) := mul_le_mul hf hg (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [norm_zero]; positivity

lemma n77_yy_choose2_succ (n : ℕ) : (n + 1).choose 2 = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

lemma n77_yy_choose2_succ_succ (n : ℕ) : (n + 2).choose 2 = (n + 1) * (n + 1 + 1) / 2 := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

/-- **The dominating sequence for `k = 2`**: the `n`-th terms of `F₁(2, ℓ; q)` and `F₃(2, ℓ; q)`
at `q = ρξ` are at most `K(n + 2)(2⌊n/m⌋ + 1)(3/4)^{⌊n/m⌋}` for `ρ₀ ≤ ρ < 1`. -/
theorem n77_yy_k2_terms {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ ℓ n : ℕ, ‖(-1) ^ n * ((ρ : ℂ) * ξ) ^ ((n + 1).choose 2) *
          (((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n * N6.n6_t278_H ((ρ : ℂ) * ξ) 2 ℓ 0 n‖ ≤
        K * ((n + 2) * (2 * (n / m : ℕ) + 1) * (3 / 4) ^ (n / m))) ∧
      (∀ ℓ n : ℕ, ‖(-1) ^ (n + 1) * ((ρ : ℂ) * ξ) ^ ((n + 2).choose 2) *
          (((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n * N6.n6_t278_H ((ρ : ℂ) * ξ) 2 ℓ 1 (n + 1)‖ ≤
        K * ((n + 2) * (2 * (n / m : ℕ) + 1) * (3 / 4) ^ (n / m))) := by
  obtain ⟨K₁, ρ₀, hK₁, hρ₀0, hρ₀1, hb⟩ := norm_qChoose_root_le hm hξ
  refine ⟨9 / 2 * K₁ ^ 2, ρ₀, by positivity, hρ₀1, fun ρ h0 h1 ↦ ⟨fun ℓ n ↦ ?_, fun ℓ n ↦ ?_⟩⟩
  all_goals
    have hρ0 : 0 ≤ ρ := hρ₀0.trans h0
    have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hm.ne'
    have hq : ‖(ρ : ℂ) * ξ‖ = ρ := by
      rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
    have hP := (hb ρ h0 h1).1 n
    set ν := n / m with hν
    set P := ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) with hPdef
    have hP0 : 0 ≤ P := prod_nonneg fun l _ ↦ by
      rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 h1.le)
    have hm1 : m * ν ≤ n := Nat.mul_div_le n m
    have h34 : (3 : ℝ) ^ ν / 4 ^ ν = (3 / 4) ^ ν := (div_pow _ _ _).symm
  · have hH := n77_yy_H2_norm hm hξ hK₁ hρ₀0 (hb · · · |>.2) h0 h1 ℓ 0 n (by norm_num)
    have htri := pow_tri_mul_prod_le hρ0 h1.le hm1
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hq,
      n77_yy_choose2_succ]
    calc ρ ^ (n * (n + 1) / 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ *
          ‖N6.n6_t278_H ((ρ : ℂ) * ξ) 2 ℓ 0 n‖
        ≤ ρ ^ (n * (n + 1) / 2) * (K₁ * P) * ((n + 1) * (K₁ * (3 / 2 * 3 ^ ν))) := by
          gcongr
      _ = K₁ ^ 2 * (3 / 2) * (n + 1) * (3 ^ ν * (ρ ^ (n * (n + 1) / 2) * P)) := by ring
      _ ≤ K₁ ^ 2 * (3 / 2) * (n + 1) * (3 ^ ν * ((2 * ν + 1) / 4 ^ ν)) := by gcongr
      _ = 3 / 2 * K₁ ^ 2 * ((n + 1) * (2 * ν + 1) * (3 ^ ν / 4 ^ ν)) := by ring
      _ ≤ 9 / 2 * K₁ ^ 2 * ((n + 2) * (2 * ν + 1) * (3 / 4) ^ ν) := by
          rw [h34]; gcongr
          · norm_num
          · linarith
  · have hH := n77_yy_H2_norm hm hξ hK₁ hρ₀0 (hb · · · |>.2) h0 h1 ℓ 1 (n + 1) le_rfl
    have htri := pow_tri_mul_prod_le hρ0 h1.le (hm1.trans (Nat.le_succ n))
    have h3 : (3 : ℝ) ^ ((n + 1) / m) ≤ 3 * 3 ^ ν := by
      calc (3 : ℝ) ^ ((n + 1) / m) ≤ 3 ^ (ν + 1) :=
            pow_le_pow_right₀ (by norm_num) (n77_yy_succ_div_le hm n)
        _ = 3 * 3 ^ ν := by ring
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hq,
      n77_yy_choose2_succ_succ]
    push_cast at hH
    calc ρ ^ ((n + 1) * (n + 1 + 1) / 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ *
          ‖N6.n6_t278_H ((ρ : ℂ) * ξ) 2 ℓ 1 (n + 1)‖
        ≤ ρ ^ ((n + 1) * (n + 1 + 1) / 2) * (K₁ * P) * ((n + 1 + 1) * (K₁ * (3 / 2 * (3 * 3 ^ ν))))
          := by
          gcongr
          exact hH.trans (by gcongr)
      _ = K₁ ^ 2 * (9 / 2) * (n + 2) * (3 ^ ν * (ρ ^ ((n + 1) * (n + 1 + 1) / 2) * P)) := by ring
      _ ≤ K₁ ^ 2 * (9 / 2) * (n + 2) * (3 ^ ν * ((2 * ν + 1) / 4 ^ ν)) := by gcongr
      _ = 9 / 2 * K₁ ^ 2 * ((n + 2) * (2 * ν + 1) * (3 ^ ν / 4 ^ ν)) := by ring
      _ = 9 / 2 * K₁ ^ 2 * ((n + 2) * (2 * ν + 1) * (3 / 4) ^ ν) := by rw [h34]

/-- The dominating sequence is summable. -/
lemma n77_yy_k2_summable {m : ℕ} (hm : 0 < m) (K : ℝ) :
    Summable fun n : ℕ ↦ K * ((n + 2) * (2 * (n / m : ℕ) + 1) * (3 / 4 : ℝ) ^ (n / m)) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_geom_bound_pow_div (x := 3 / 4) (by norm_num) (by norm_num) hm
  refine Summable.mul_left K ?_
  have hn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hs : Summable fun n : ℕ ↦ (4 / 3 : ℝ) * ((n : ℝ) ^ 2 * r ^ n * 2 + (n : ℝ) ^ 1 * r ^ n * 5 +
      (n : ℝ) ^ 0 * r ^ n * 2) :=
    ((((summable_pow_mul_geometric_of_norm_lt_one 2 hn).mul_right 2).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_right 5)).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hn).mul_right 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
  have h1 : ((n / m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
  have h2 := hr n
  rw [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] at h2
  calc ((n : ℝ) + 2) * (2 * ((n / m : ℕ) : ℝ) + 1) * (3 / 4) ^ (n / m)
      ≤ ((n : ℝ) + 2) * (2 * n + 1) * (4 / 3 * r ^ n) := by gcongr
    _ = _ := by ring

lemma n77_yy_qq_cont (n : ℕ) : Continuous fun q : ℂ ↦ (q; q)_n := by
  simp_rw [qPoch_self_eq_prod]
  exact continuous_finsetProd _ fun i _ ↦ by fun_prop

lemma n77_yy_qq_root {m : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {n : ℕ}
    (hn : m ≤ n) : (ξ; ξ)_n = 0 := by
  rw [qPoch_self_eq_prod]
  refine prod_eq_zero (i := m - 1) (mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel hm, hξ.pow_eq_one, sub_self]

/-- **(R) for `F₁(2, ℓ; q)`**: at every root of unity the radial limit is the finite sum. -/
theorem n77_yy_R1_k2 (ℓ : ℕ) : n77_xx_R1 2 ℓ := by
  intro x₀
  have hξ := N73.n73f_xi_prim x₀
  have hm := x₀.den_pos
  obtain ⟨K, ρ₀, -, hρ₀, hb⟩ := n77_yy_k2_terms hm hξ
  unfold n77_xx_F1
  rw [n77_xx_F1fin, ← hξ.eq_orderOf]
  refine n77_yy_radial (fun q n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n *
    N6.n6_t278_H q 2 ℓ 0 n) (fun n ↦ ?_) (fun n hn ↦ ?_) _ (n77_yy_k2_summable hm K) ρ₀ hρ₀
    fun ρ h0 h1 n ↦ (hb ρ h0 h1).1 ℓ n
  · exact ((continuous_const.mul (continuous_pow _)).mul (n77_yy_qq_cont n)).mul
      (n77_yy_H_cont 2 ℓ 0 n)
  · simp only [n77_yy_qq_root hξ hm hn, mul_zero, zero_mul]

/-- **(R) for `F₃(2, ℓ; q)`**: at every root of unity the radial limit is the finite sum. -/
theorem n77_yy_R3_k2 (ℓ : ℕ) : n77_xx_R3 2 ℓ := by
  intro x₀
  have hξ := N73.n73f_xi_prim x₀
  have hm := x₀.den_pos
  obtain ⟨K, ρ₀, -, hρ₀, hb⟩ := n77_yy_k2_terms hm hξ
  unfold n77_xx_F3
  rw [n77_xx_F3fin, ← hξ.eq_orderOf]
  refine n77_yy_radial (fun q n ↦ (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n *
    N6.n6_t278_H q 2 ℓ 1 (n + 1)) (fun n ↦ ?_) (fun n hn ↦ ?_) _ (n77_yy_k2_summable hm K) ρ₀
    hρ₀ fun ρ h0 h1 n ↦ (hb ρ h0 h1).2 ℓ n
  · exact ((continuous_const.mul (continuous_pow _)).mul (n77_yy_qq_cont n)).mul
      (n77_yy_H_cont 2 ℓ 1 (n + 1))
  · simp only [n77_yy_qq_root hξ hm hn, mul_zero, zero_mul]

/-- **v99 Corollary 6 for `k = 2`**: for `1 ≤ ℓ ≤ 2` and every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(2, ℓ; ζ⁻¹)` for `(α, β) = (5, 5 − 2ℓ)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(2, ℓ; ζ⁻¹)` for `(α, β) = (1, 5 − 2ℓ)`, with `F_j(2, ℓ; ξ)` the finite
sums up to the order of `ξ`.

Scope: `k = 2` only, no hypotheses: (P) is `n77_xx_P1`, `n77_xx_P3` and (R) is
`n77_yy_R1_k2`, `n77_yy_R3_k2` (Tannery's theorem with the dominating sequence of
`n77_yy_k2_terms`; the text only verifies (R) numerically for `k = 2`); `N_a^−` and the cone
filter are those of `N73.n73f_corollary6`.
[formalises: v99 Corollary 6 (k = 2)] -/
theorem n77_yy_corollary6_k2 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 2) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 2 (n77_xx_i1 2 ℓ h1 h2)) *
        n73f_Nminus 2 (n73f_cls 2 (n77_xx_i1 2 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin 2 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 2 (n77_xx_i3 2 ℓ h1 h2)) *
        n73f_Nminus 2 (n73f_cls 2 (n77_xx_i3 2 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin 2 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) :=
  n77_xx_corollary6 2 ℓ h1 h2 (n77_yy_R1_k2 ℓ) (n77_yy_R3_k2 ℓ) w₀ K

end MockTheta.N77
