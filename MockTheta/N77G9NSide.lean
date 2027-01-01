module

public import MockTheta.N77G9G
public import MockTheta.N77YRK2
import Mathlib.Tactic

/-!
# The finite sums at `y = q^{N+1}` near a root of unity

Let `ξᵐ = 1`, `q = ρξ` with `0 < ρ < 1`. If `(N + 1)(1 − ρ) ≤ λ₀ = (2E)^{−m}`,
`E = 4^{(k+1)²+1}`, the terms `n ≥ m` of `Σ_{n≤N} ∏_{i=1}^{n}(y − qⁱ)(q)_n H_n(k, ℓ; b; q)`
are `O(1 − ρ)` in total (`(q)_n` has the small factors `1 − ρ^{jm}`, `|H_n| ≤ 2^{(2n+1)(k+1)²}`).
Hence along `ρ_j → 1`, `N_j → ∞` with `q_j^{N_j+1} → x`, the finite sums differ from
`Λ(y) = Σ_{n<m} ∏_{i=1}^{n}(y − ξⁱ)(ξ)_n H_n(ξ)` at `y = q_j^{N_j+1}` by `o(1)`
(`n77_g9_nside1`, `n77_g9_nside3`).
-/

@[expose] public section

open Finset Filter Topology Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `‖[a; c]_q‖ ≤ (a choose c)` for `‖q‖ ≤ 1`. -/
lemma n77_g9_qChoose_le {q : ℂ} (hq : ‖q‖ ≤ 1) : ∀ a c : ℕ, ‖qChoose q a c‖ ≤ a.choose c
  | 0, 0 => by simp
  | 0, c + 1 => by simp
  | a + 1, 0 => by simp [qChoose_zero]
  | a + 1, c + 1 => by
    rw [qChoose_succ_succ, Nat.choose_succ_succ', Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add (n77_g9_qChoose_le hq a c) ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)).trans
      (n77_g9_qChoose_le hq a (c + 1))

lemma n77_g9_qChoose_le_two_pow {q : ℂ} (hq : ‖q‖ ≤ 1) (a c : ℕ) : ‖qChoose q a c‖ ≤ 2 ^ a :=
  (n77_g9_qChoose_le hq a c).trans (by exact_mod_cast Nat.choose_le_two_pow a c)

/-- The chain sums of `H` are at most `2^{(r+1)c + (2N+1)(r+1)²}`. -/
lemma n77_g9_cs_le {q : ℂ} (hq : ‖q‖ ≤ 1) (b ℓ N : ℕ) {g : ℕ → ℕ → ℂ}
    (hg : ∀ p c, p ≤ N → ‖g p c‖ ≤ 2 ^ (c + (2 * N + 1))) :
    ∀ r i p c, p ≤ N →
      ‖N6.n6_t278_cs (N6.n6_t278_facH q b) b ℓ N g r i p c‖ ≤
        2 ^ ((r + 1) * c + (2 * N + 1) * (r + 1) ^ 2)
  | 0, i, p, c, hp => by
    simp only [N6.n6_t278_cs]
    refine (hg p c hp).trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  | r + 1, i, p, c, hp => by
    simp only [N6.n6_t278_cs]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p' ∈ Icc p N, ‖if b ≤ c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) then
        N6.n6_t278_facH q b p p' c * N6.n6_t278_cs (N6.n6_t278_facH q b) b ℓ N g r (i + 1) p'
          (c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) - b) else 0‖ ≤
        2 ^ (N + c) * 2 ^ ((r + 1) * (c + (2 * N + 1)) + (2 * N + 1) * (r + 1) ^ 2) :=
      fun p' hp' ↦ by
        have hp'N : p' ≤ N := (mem_Icc.mp hp').2
        have hpp' : p ≤ p' := (mem_Icc.mp hp').1
        split_ifs
        · rw [norm_mul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
          · rw [N6.n6_t278_facH, norm_mul, norm_pow]
            refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)).trans ?_
            refine (n77_g9_qChoose_le_two_pow hq _ _).trans ?_
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          · refine (n77_g9_cs_le hq b ℓ N hg r (i + 1) p' _ hp'N).trans ?_
            refine pow_le_pow_right₀ (by norm_num) ?_
            have : c + 2 * p' + N6.n6_t278_chi ℓ (i + 1) - b ≤ c + (2 * N + 1) := by
              have : N6.n6_t278_chi ℓ (i + 1) ≤ 1 := by
                unfold N6.n6_t278_chi; split_ifs <;> omega
              omega
            have := Nat.mul_le_mul_left (r + 1) this
            omega
        · simp
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, ← pow_add]
    have hN1 : ((N + 1 - p : ℕ) : ℝ) ≤ 2 ^ N := by
      have : N + 1 - p ≤ 2 ^ N := by
        have := Nat.lt_two_pow_self (n := N); omega
      exact_mod_cast this
    calc ((N + 1 - p : ℕ) : ℝ) * 2 ^ (N + c + ((r + 1) * (c + (2 * N + 1)) +
          (2 * N + 1) * (r + 1) ^ 2))
        ≤ 2 ^ N * 2 ^ (N + c + ((r + 1) * (c + (2 * N + 1)) + (2 * N + 1) * (r + 1) ^ 2)) := by
          gcongr
      _ = 2 ^ (N + (N + c + ((r + 1) * (c + (2 * N + 1)) + (2 * N + 1) * (r + 1) ^ 2))) := by
          rw [← pow_add]
      _ ≤ 2 ^ ((r + 1 + 1) * c + (2 * N + 1) * (r + 1 + 1) ^ 2) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          ring_nf; nlinarith

/-- `‖H_n(k, ℓ; b; q)‖ ≤ 2^{(2n+1)(k+1)²}` for `‖q‖ ≤ 1`. -/
lemma n77_g9_H_le {q : ℂ} (hq : ‖q‖ ≤ 1) (k ℓ b n : ℕ) :
    ‖N6.n6_t278_H q k ℓ b n‖ ≤ 2 ^ ((2 * n + 1) * (k + 1) ^ 2) := by
  rw [N6.n6_t278_H]
  refine (n77_g9_cs_le hq b ℓ n (fun p c hp ↦ ?_) (k - 1) 0 0 0 (Nat.zero_le _)).trans ?_
  · refine (n77_g9_qChoose_le_two_pow hq _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · refine pow_le_pow_right₀ (by norm_num) ?_
    have : (k - 1 + 1) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

/-- `1 − ρⁿ ≤ n(1 − ρ)` for `0 ≤ ρ ≤ 1`. -/
lemma n77_g9_one_sub_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    1 - ρ ^ n ≤ n * (1 - ρ) := by
  have := one_add_mul_le_pow (a := -(1 - ρ)) (by linarith) n
  have e : 1 + -(1 - ρ) = ρ := by ring
  rw [e] at this
  linarith

/-- `‖(ρξ; ρξ)_n‖ ≤ 2ⁿ ∏_{j=1}^{⌊n/m⌋} jm(1 − ρ)` for `ξᵐ = 1`, `‖ξ‖ = 1`. -/
lemma n77_g9_qq_root_le {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    ‖((ρ : ℂ) * ξ; (ρ : ℂ) * ξ)_n‖ ≤ 2 ^ n * ∏ j ∈ Icc 1 (n / m), (j * m * (1 - ρ)) := by
  have hqn : ‖(ρ : ℂ) * ξ‖ = ρ := by rw [norm_mul, hξ1, Complex.norm_real, Real.norm_of_nonneg h0,
    mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', norm_mul, ← pow_succ']
    have h1ρ : (0 : ℝ) ≤ 1 - ρ := by linarith
    have hP : 0 ≤ ∏ j ∈ Icc 1 (n / m), ((j : ℝ) * m * (1 - ρ)) :=
      prod_nonneg fun j _ ↦ by positivity
    by_cases hd : m ∣ n + 1
    · have hdiv : (n + 1) / m = n / m + 1 := Nat.succ_div_of_dvd hd
      have hfac : ‖(1 : ℂ) - ((ρ : ℂ) * ξ) ^ (n + 1)‖ ≤ ((n / m + 1 : ℕ) : ℝ) * m * (1 - ρ) := by
        obtain ⟨c, hc⟩ := hd
        have hξc : ξ ^ (n + 1) = 1 := by rw [hc, pow_mul, hξ, one_pow]
        rw [mul_pow, hξc, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [pow_le_one₀ h0 h1 (n := n + 1)])]
        have := n77_g9_one_sub_pow_le h0 h1 (n + 1)
        have e : ((n + 1 : ℕ) : ℝ) = ((n / m + 1 : ℕ) : ℝ) * m := by
          rw [← hdiv, hc, Nat.mul_div_cancel_left _ hm]; push_cast; ring
        rw [e] at this
        linarith
      have hI : ∀ ν : ℕ, Icc 1 (ν + 1) = insert (ν + 1) (Icc 1 ν) := fun ν ↦ by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hI' : ∀ ν : ℕ, ν + 1 ∉ Icc 1 ν := fun ν ↦ by simp only [mem_Icc]; omega
      rw [hdiv, hI, prod_insert (hI' _)]
      have hF : 0 ≤ ((n / m + 1 : ℕ) : ℝ) * m * (1 - ρ) := by positivity
      calc ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ * ‖(1 : ℂ) - ((ρ : ℂ) * ξ) ^ (n + 1)‖
          ≤ (2 ^ n * ∏ j ∈ Icc 1 (n / m), (j * m * (1 - ρ))) *
            (((n / m + 1 : ℕ) : ℝ) * m * (1 - ρ)) :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ = 2 ^ n * ((((n / m + 1 : ℕ) : ℝ) * m * (1 - ρ)) *
            ∏ j ∈ Icc 1 (n / m), (j * m * (1 - ρ))) := by ring
        _ ≤ 2 ^ (n + 1) * ((((n / m + 1 : ℕ) : ℝ) * m * (1 - ρ)) *
            ∏ j ∈ Icc 1 (n / m), (j * m * (1 - ρ))) := by
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
              (mul_nonneg hF hP)
    · have hdiv : (n + 1) / m = n / m := Nat.succ_div_of_not_dvd hd
      have hfac : ‖(1 : ℂ) - ((ρ : ℂ) * ξ) ^ (n + 1)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow, hqn]
        linarith [pow_le_one₀ h0 h1 (n := n + 1)]
      rw [hdiv]
      calc ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ * ‖(1 : ℂ) - ((ρ : ℂ) * ξ) ^ (n + 1)‖
          ≤ (2 ^ n * ∏ j ∈ Icc 1 (n / m), (j * m * (1 - ρ))) * 2 :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- `∏_{j=1}^{ν} jm(1 − ρ) ≤ m(1 − ρ)λ^{ν−1}` if `νm(1 − ρ) ≤ λ`, `ν ≥ 1`. -/
lemma n77_g9_prod_le {m ν : ℕ} {ρ lam : ℝ} (h1 : ρ ≤ 1) (hν : 1 ≤ ν)
    (hlam : ν * m * (1 - ρ) ≤ lam) :
    ∏ j ∈ Icc 1 ν, ((j : ℝ) * m * (1 - ρ)) ≤ m * (1 - ρ) * lam ^ (ν - 1) := by
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  rw [show Icc 1 ν = insert 1 (Icc 2 ν) by ext x; simp only [mem_Icc, mem_insert]; omega,
    prod_insert (by simp), Nat.cast_one, one_mul]
  gcongr
  calc ∏ j ∈ Icc 2 ν, ((j : ℝ) * m * (1 - ρ)) ≤ ∏ _j ∈ Icc 2 ν, lam :=
        prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ by
          have : (j : ℝ) ≤ ν := by exact_mod_cast (mem_Icc.mp hj).2
          calc (j : ℝ) * m * (1 - ρ) ≤ ν * m * (1 - ρ) := by gcongr
            _ ≤ lam := hlam
    _ = lam ^ (ν - 1) := by rw [prod_const, Nat.card_Icc]; congr 1

/-- `λ₀ = (2E)^{−m}` with `E = 2B`. -/
def n77_g9_lam (B : ℝ) (m : ℕ) : ℝ := ((2 * (2 * B)) ^ m)⁻¹

/-- The tail bound: `Σ_{m≤n<M} ‖u_n‖ ≤ 2A m(1 − ρ)(4B)^{2m}` if `‖u_n‖ ≤ A Bⁿ ‖(q; q)_n‖`,
`q = ρξ`, `M(1 − ρ) ≤ λ₀`. -/
lemma n77_g9_tail {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) {M : ℕ}
    (hM : (M : ℝ) * (1 - ρ) ≤ n77_g9_lam B m) (u : ℕ → ℂ)
    (hu : ∀ n, ‖u n‖ ≤ A * B ^ n * ‖((ρ : ℂ) * ξ; (ρ : ℂ) * ξ)_n‖) :
    ‖∑ n ∈ Ico m M, u n‖ ≤ 2 * A * (m * (1 - ρ)) * (2 * (2 * B)) ^ (2 * m) := by
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  set E : ℝ := 2 * B with hE
  have hE1 : 1 ≤ 2 * E := by rw [hE]; linarith
  have hterm : ∀ n ∈ Ico m M, ‖u n‖ ≤ A * (m * (1 - ρ)) * (2 * E) ^ (2 * m) * (1 / 2) ^ n :=
    fun n hn ↦ by
      have hmn : m ≤ n := (mem_Ico.mp hn).1
      have hnM : n < M := (mem_Ico.mp hn).2
      set ν := n / m with hν
      have hν1 : 1 ≤ ν := (Nat.one_le_div_iff hm).mpr hmn
      have hνm : ν * m ≤ n := Nat.div_mul_le_self n m
      have hn' : n < m * (ν + 1) := by
        rw [hν, mul_add, mul_one]; exact Nat.lt_div_mul_add hm |>.trans_le (by rw [mul_comm])
      have hlam : (ν : ℝ) * m * (1 - ρ) ≤ n77_g9_lam B m := by
        refine le_trans ?_ hM
        gcongr
        have : (ν * m : ℕ) ≤ M := hνm.trans hnM.le
        exact_mod_cast this
      have hq := n77_g9_qq_root_le hm hξ hξ1 h0 h1 n
      have hp := n77_g9_prod_le h1 hν1 hlam
      have hpow : E ^ n * n77_g9_lam B m ^ (ν - 1) ≤ (2 * E) ^ (2 * m) * (1 / 2) ^ n := by
        rw [n77_g9_lam, ← hE, inv_pow, ← pow_mul]
        rw [show (2 * E) ^ (2 * m) * (1 / 2) ^ n = (2 * E) ^ (2 * m) / 2 ^ n by
          rw [one_div, inv_pow, div_eq_mul_inv]]
        have h2E : 0 < (2 * E) ^ (m * (ν - 1)) := by positivity
        rw [← div_eq_mul_inv, div_le_div_iff₀ h2E (by positivity)]
        calc E ^ n * 2 ^ n = (2 * E) ^ n := (mul_pow 2 E n).symm ▸ mul_comm _ _
          _ ≤ (2 * E) ^ (m * (ν + 1)) := pow_le_pow_right₀ hE1 hn'.le
          _ = (2 * E) ^ (2 * m) * (2 * E) ^ (m * (ν - 1)) := by
            rw [← pow_add]; congr 1
            have : ν + 1 = 2 + (ν - 1) := by omega
            rw [this, mul_add]; ring
      calc ‖u n‖ ≤ A * B ^ n * (2 ^ n * ∏ j ∈ Icc 1 ν, ((j : ℝ) * m * (1 - ρ))) :=
            (hu n).trans (mul_le_mul_of_nonneg_left hq (by positivity))
        _ ≤ A * B ^ n * (2 ^ n * (m * (1 - ρ) * n77_g9_lam B m ^ (ν - 1))) := by gcongr
        _ = A * (m * (1 - ρ)) * (E ^ n * n77_g9_lam B m ^ (ν - 1)) := by
            rw [hE, mul_pow]; ring
        _ ≤ A * (m * (1 - ρ)) * ((2 * E) ^ (2 * m) * (1 / 2) ^ n) := by gcongr
        _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have hg : ∑ n ∈ Ico m M, (1 / 2 : ℝ) ^ n ≤ 2 := by
    calc ∑ n ∈ Ico m M, (1 / 2 : ℝ) ^ n ≤ ∑ n ∈ range M, (1 / 2 : ℝ) ^ n :=
          sum_le_sum_of_subset_of_nonneg (fun n hn ↦ mem_range.mpr (mem_Ico.mp hn).2)
            (fun _ _ _ ↦ by positivity)
      _ ≤ 2 := by
          have := sum_geometric_two_le M; simpa using this
  calc A * (m * (1 - ρ)) * (2 * E) ^ (2 * m) * ∑ n ∈ Ico m M, (1 / 2 : ℝ) ^ n
      ≤ A * (m * (1 - ρ)) * (2 * E) ^ (2 * m) * 2 := by gcongr
    _ = _ := by rw [hE]; ring

/-- **The finite sums near a root of unity**, for a term `u(q, y, n)` continuous in `(q, y)` with
`‖u(q, y, n)‖ ≤ A Bⁿ ‖(q; q)_n‖` for `‖q‖, ‖y‖ ≤ 1`. -/
theorem n77_g9_nside {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1)
    (u : ℂ → ℂ → ℕ → ℂ) (hu_cont : ∀ n, Continuous fun p : ℂ × ℂ ↦ u p.1 p.2 n) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hu : ∀ q y : ℂ, ‖q‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ n, ‖u q y n‖ ≤ A * B ^ n * ‖(q; q)_n‖)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 1)) (hρ01 : ∀ j, 0 < ρ j ∧ ρ j < 1)
    {M : ℕ → ℕ} (hMt : Tendsto M atTop atTop)
    (hMl : ∀ j, (M j : ℝ) * (1 - ρ j) ≤ n77_g9_lam B m)
    {y : ℕ → ℂ} {x : ℂ} (hy : Tendsto y atTop (𝓝 x)) (hy1 : ∀ j, ‖y j‖ ≤ 1) :
    Tendsto (fun j ↦ ∑ n ∈ range (M j), u ((ρ j : ℂ) * ξ) (y j) n -
      ∑ n ∈ range m, u ξ (y j) n) atTop (𝓝 0) := by
  have hq : Tendsto (fun j ↦ (ρ j : ℂ) * ξ) atTop (𝓝 ξ) := by
    have : Tendsto (fun j ↦ ((ρ j : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hρ
    simpa using this.mul_const ξ
  have hqn : ∀ j, ‖(ρ j : ℂ) * ξ‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ01 j).1.le]
    exact (hρ01 j).2.le
  -- the first `m` terms
  have hfirst : Tendsto (fun j ↦ ∑ n ∈ range m, (u ((ρ j : ℂ) * ξ) (y j) n - u ξ (y j) n))
      atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ n ∈ range m, (u ξ x n - u ξ x n) by simp]
    refine tendsto_finsetSum _ fun n _ ↦ Tendsto.sub ?_ ?_
    · exact ((hu_cont n).tendsto (ξ, x)).comp (hq.prodMk_nhds hy)
    · exact ((hu_cont n).tendsto (ξ, x)).comp (tendsto_const_nhds.prodMk_nhds hy)
  -- the tail
  have htail : Tendsto (fun j ↦ ∑ n ∈ Ico m (M j), u ((ρ j : ℂ) * ξ) (y j) n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j ↦ 2 * A * (m * (1 - ρ j)) * (2 * (2 * B)) ^ (2 * m)) atTop
        (𝓝 (2 * A * (m * (1 - 1)) * (2 * (2 * B)) ^ (2 * m))) :=
      ((tendsto_const_nhds.sub hρ).const_mul _ |>.const_mul _).mul_const _
    rw [sub_self, mul_zero, mul_zero, zero_mul] at hlim
    refine squeeze_zero_norm (fun j ↦ ?_) hlim
    exact n77_g9_tail hm hξ hξ1 (hρ01 j).1.le (hρ01 j).2.le hA hB (hMl j) _
      fun n ↦ hu _ _ (hqn j) (hy1 j) n
  have hev : ∀ᶠ j in atTop, m ≤ M j := hMt.eventually_ge_atTop m
  have hsum := hfirst.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with j hj
  rw [← sum_range_add_sum_Ico _ hj, sum_sub_distrib]
  ring

/-- The bound `‖u₁(q, y, n)‖ ≤ 2^{(k+1)²}(2·4^{(k+1)²})ⁿ‖(q)_n‖`. -/
lemma n77_g9_u1_le (k ℓ : ℕ) {q y : ℂ} (hq : ‖q‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖n77_g9_u1 k ℓ q y n‖ ≤ 2 ^ ((k + 1) ^ 2) * (2 * 4 ^ ((k + 1) ^ 2)) ^ n * ‖(q; q)_n‖ := by
  rw [n77_g9_u1, norm_mul, norm_mul]
  have hp : ‖∏ i ∈ range n, (y - q ^ (i + 1))‖ ≤ 2 ^ n := by
    rw [norm_prod]
    refine (prod_le_prod₀ (g := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans
      (by rw [prod_const, card_range])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq (n := i + 1)]
  have hH := n77_g9_H_le hq k ℓ 0 n
  have e : (2 : ℝ) ^ ((2 * n + 1) * (k + 1) ^ 2) = 2 ^ ((k + 1) ^ 2) * (4 ^ ((k + 1) ^ 2)) ^ n := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  calc ‖∏ i ∈ range n, (y - q ^ (i + 1))‖ * ‖(q; q)_n‖ * ‖N6.n6_t278_H q k ℓ 0 n‖
      ≤ 2 ^ n * ‖(q; q)_n‖ * (2 ^ ((k + 1) ^ 2) * (4 ^ ((k + 1) ^ 2)) ^ n) := by
        rw [← e]; gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The bound `‖u₃(q, y, n)‖ ≤ 2^{3(k+1)²+1}(2·4^{(k+1)²})ⁿ‖(q)_n‖`. -/
lemma n77_g9_u3_le (k ℓ : ℕ) {q y : ℂ} (hq : ‖q‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖n77_g9_u3 k ℓ q y n‖ ≤
      2 ^ (3 * (k + 1) ^ 2 + 1) * (2 * 4 ^ ((k + 1) ^ 2)) ^ n * ‖(q; q)_n‖ := by
  rw [n77_g9_u3, norm_mul, norm_mul]
  have hp : ‖∏ i ∈ range (n + 1), (y - q ^ (i + 1))‖ ≤ 2 ^ (n + 1) := by
    rw [norm_prod]
    refine (prod_le_prod₀ (g := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans
      (by rw [prod_const, card_range])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq (n := i + 1)]
  have hH := n77_g9_H_le hq k ℓ 1 (n + 1)
  have e : (2 : ℝ) ^ ((2 * (n + 1) + 1) * (k + 1) ^ 2) =
      2 ^ (3 * (k + 1) ^ 2) * (4 ^ ((k + 1) ^ 2)) ^ n := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  calc ‖∏ i ∈ range (n + 1), (y - q ^ (i + 1))‖ * ‖(q; q)_n‖ *
        ‖N6.n6_t278_H q k ℓ 1 (n + 1)‖
      ≤ 2 ^ (n + 1) * ‖(q; q)_n‖ * (2 ^ (3 * (k + 1) ^ 2) * (4 ^ ((k + 1) ^ 2)) ^ n) := by
        rw [← e]; gcongr
    _ = _ := by rw [mul_pow, pow_succ, pow_add]; ring

lemma n77_g9_u1_cont (k ℓ n : ℕ) : Continuous fun p : ℂ × ℂ ↦ n77_g9_u1 k ℓ p.1 p.2 n := by
  simp only [n77_g9_u1, qPochhammer]
  exact ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ ∏ i ∈ range n, (p.2 - p.1 ^ (i + 1))).mul
    (by fun_prop)).mul ((n77_yy_H_cont k ℓ 0 n).comp continuous_fst)

lemma n77_g9_u3_cont (k ℓ n : ℕ) : Continuous fun p : ℂ × ℂ ↦ n77_g9_u3 k ℓ p.1 p.2 n := by
  simp only [n77_g9_u3, qPochhammer]
  exact ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ ∏ i ∈ range (n + 1), (p.2 - p.1 ^ (i + 1))).mul
    (by fun_prop)).mul ((n77_yy_H_cont k ℓ 1 (n + 1)).comp continuous_fst)

end MockTheta.N77
