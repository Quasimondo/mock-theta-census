module

public import MockTheta.N77QRReg
public import QSeries.Analytic.OddRootRadial
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 from an interval certificate

For `k = r + 2`, a rate `0 < δ ≤ 1/2`, a list of intervals `[u₀, u₁]` each certifying the rate
`−δ` (`n77_qr_Ivl.Valid`) and covering `[2^{−k²}, U]`, and `U > 0` with
`−U/2 + (k − 1)π²/(6U) ≤ −δ`, the `n`-th terms of `F₁(k, ℓ; q)` and `F₃(k, ℓ; q)` at `q = ρξ`
are at most `C(n + 2)^k e^{−δ⌊n/m⌋}` for `ρ` near `1` (`n77_qr_terms`): with `u = εν`,
`ε = −log ρ^{m²}`, `ν = ⌊n/m⌋`, one of `n77_qr_small` (`u ≤ 2^{−k²}`), `n77_qr_mid` (an
interval of the list) and `n77_qr_large` (`u ≥ U`) applies. Hence (R) for `F₁` and `F₃` by
Tannery's theorem (`n77_qr_R_of_cert`).
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-- The chain sum of `H_N(k, ℓ; b; q)` at `q = ρξ` is bounded by the chain sum of the real
majorants `n77_qr_fac`, `n77_qr_g`. -/
lemma n77_qr_H_norm {m : ℕ} {ξ : ℂ} (hξ : ‖ξ‖ = 1) {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ A B : ℕ, ‖qChoose ((ρ : ℂ) * ξ) (A + B) A‖ ≤
      K * qChoose (ρ ^ (m * m)) (A / m + B / m) (A / m)) (k ℓ b N : ℕ) :
    ‖N6.n6_t278_H ((ρ : ℂ) * ξ) k ℓ b N‖ ≤
      N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (k - 1) 0 0 0 := by
  have hq : ‖(ρ : ℂ) * ξ‖ = ρ := by
    rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
  refine n77_yy_cs_norm b ℓ N (fun p p' c ↦ ?_) (fun p c ↦ ?_) _ _ _ _
  · unfold N6.n6_t278_facH n77_qr_fac
    rw [norm_mul, norm_pow, hq]
    have h1 : ρ ^ (p' ^ 2 + (1 - b) * p') ≤ ρ ^ (p' ^ 2) :=
      pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_add_right _ _)
    have h2 := hb (p' - p) c
    calc ρ ^ (p' ^ 2 + (1 - b) * p') * ‖qChoose ((ρ : ℂ) * ξ) (p' - p + c) (p' - p)‖
        ≤ ρ ^ (p' ^ 2) * (K * qChoose (ρ ^ (m * m)) ((p' - p) / m + c / m) ((p' - p) / m)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · unfold n77_qr_g
    exact hb (N - p) c

/-- `(mν)² ≤ 2·binom(n + 1, 2)` for `ν = ⌊n/m⌋`. -/
lemma n77_qr_choose_ge (m n : ℕ) : ((m : ℝ) * (n / m : ℕ)) ^ 2 ≤ 2 * ((n + 1).choose 2 : ℕ) := by
  have h1 : m * (n / m) ≤ n := Nat.mul_div_le n m
  have h2 : 2 * (n + 1).choose 2 = n * (n + 1) := by
    rw [n77_yy_choose2_succ]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have h3 : (m * (n / m)) ^ 2 ≤ 2 * (n + 1).choose 2 := by
    rw [h2]
    have := Nat.pow_le_pow_left h1 2
    nlinarith
  exact_mod_cast h3

/-- `(n + 1)/m ≤ ⌊n/m⌋ + 1`. -/
lemma n77_qr_div_le {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / m ≤ (n / m : ℕ) + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : n + 1 ≤ m * (n / m + 1) := by
    have := Nat.lt_div_mul_add (a := n) hm; nlinarith
  rw [div_le_iff₀ hm']
  have : ((n + 1 : ℕ) : ℝ) ≤ ((m * (n / m + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this ⊢; linarith

/-- **The real majorant of the `n`-th term in all three ranges of `u`.** -/
theorem n77_qr_real_bound {r : ℕ} {δ U : ℝ} (hδ : δ ≤ 1 / 2) (L : List n77_qr_Ivl)
    (hL : ∀ d ∈ L, d.Valid (r + 2) δ) (hU0 : 0 < U)
    (hU : -(U / 2) + (r + 1) * (π ^ 2 / 6 / U) ≤ -δ)
    (hcov : ∀ u : ℝ, (1 / 2) ^ ((r + 2) ^ 2) ≤ u → u ≤ U → ∃ d ∈ L, d.u0 ≤ u ∧ u ≤ d.u1)
    {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {n N M b ℓ : ℕ} (hM : ((m : ℝ) * (n / m : ℕ)) ^ 2 ≤ 2 * M)
    (hX : (N : ℝ) / m ≤ (n / m : ℕ) + 1) (hNn : N ≤ n + 1) :
    ρ ^ M * (∏ l ∈ range (n / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) *
      N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0 ≤
      K ^ (r + 2) * (Real.exp (n77_qr_kapS.E1 r 1 + n77_qr_kapS.Mf r 1 +
        max (-0 - n77_qr_kapS.Af r 1 + 2 * n77_qr_kapS.Mf r 1) 0) + 1 +
        (L.map fun d ↦ d.Cst (r + 2)).sum) * ((n : ℝ) + 2) ^ (r + 2) *
        Real.exp (-δ) ^ (n / m) := by
  set ν := n / m
  set Es := Real.exp (n77_qr_kapS.E1 r 1 + n77_qr_kapS.Mf r 1 +
    max (-0 - n77_qr_kapS.Af r 1 + 2 * n77_qr_kapS.Mf r 1) 0)
  set S := (L.map fun d ↦ d.Cst (r + 2)).sum
  have hCst : ∀ d ∈ L, 0 ≤ d.Cst (r + 2) := fun d hd ↦ by
    have := (hL d hd).1; unfold n77_qr_Ivl.Cst; positivity
  have hS0 : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx; exact hCst d hd
  have hEs : 0 ≤ Es := (Real.exp_pos _).le
  have hn2 : (1 : ℝ) ≤ n + 2 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hpow : ((n : ℝ) + 2) ^ (r + 1) ≤ ((n : ℝ) + 2) ^ (r + 2) :=
    pow_le_pow_right₀ hn2 (by omega)
  have hx0 : 0 ≤ Real.exp (-δ) ^ ν := by positivity
  set u := -Real.log (ρ ^ (m * m)) * ν with hu
  by_cases hs : u ≤ (1 / 2) ^ ((r + 2) ^ 2)
  · refine (n77_qr_small hm hK hρ0 hρ1 hδ hX hNn hs).trans ?_
    have h1 : Es ≤ Es + 1 + S := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
      hpow (by positivity) (by positivity)) hx0
  by_cases hl : U ≤ u
  · refine (n77_qr_large hm hK hρ0 hρ1 hU0 hU hM hX hNn hl).trans ?_
    have h1 : (1 : ℝ) ≤ Es + 1 + S := by linarith
    have h2 : K ^ (r + 2) * ((n : ℝ) + 2) ^ (r + 1) ≤
        K ^ (r + 2) * (Es + 1 + S) * ((n : ℝ) + 2) ^ (r + 2) := by
      have h3 := mul_le_mul h1 hpow (by positivity) (by positivity)
      have hK' : 0 ≤ K ^ (r + 2) := by positivity
      have := mul_le_mul_of_nonneg_left h3 hK'
      linarith
    exact mul_le_mul_of_nonneg_right h2 hx0
  rw [not_le] at hs hl
  obtain ⟨d, hd, hd0, hd1⟩ := hcov u hs.le hl.le
  refine (n77_qr_mid (hL d hd) hm hK hρ0 hρ1 hM hX hNn (Nat.div_le_self n m) hd0 hd1).trans ?_
  have hdS : d.Cst (r + 2) ≤ S :=
    List.single_le_sum (fun x hx ↦ by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx; exact hCst d hd)
      _ (List.mem_map_of_mem hd)
  gcongr
  linarith

/-- **The dominating sequence**: the `n`-th terms of `F₁(k, ℓ; q)` and `F₃(k, ℓ; q)` at
`q = ρξ`, `ρ₀ ≤ ρ < 1`, are at most `C(n + 2)^k e^{−δ⌊n/m⌋}` (`k = r + 2`). -/
theorem n77_qr_terms {r : ℕ} {δ U : ℝ} (hδ : δ ≤ 1 / 2) (L : List n77_qr_Ivl)
    (hL : ∀ d ∈ L, d.Valid (r + 2) δ) (hU0 : 0 < U)
    (hU : -(U / 2) + (r + 1) * (π ^ 2 / 6 / U) ≤ -δ)
    (hcov : ∀ u : ℝ, (1 / 2) ^ ((r + 2) ^ 2) ≤ u → u ≤ U → ∃ d ∈ L, d.u0 ≤ u ∧ u ≤ d.u1)
    {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ C ρ₀ : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ ℓ n : ℕ, ‖(-1) ^ n * ((ρ : ℂ) * ξ) ^ ((n + 1).choose 2) *
          (((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n * N6.n6_t278_H ((ρ : ℂ) * ξ) (r + 2) ℓ 0 n‖ ≤
        C * (((n : ℝ) + 2) ^ (r + 2) * Real.exp (-δ) ^ (n / m))) ∧
      (∀ ℓ n : ℕ, ‖(-1) ^ (n + 1) * ((ρ : ℂ) * ξ) ^ ((n + 2).choose 2) *
          (((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n * N6.n6_t278_H ((ρ : ℂ) * ξ) (r + 2) ℓ 1 (n + 1)‖ ≤
        C * (((n : ℝ) + 2) ^ (r + 2) * Real.exp (-δ) ^ (n / m))) := by
  obtain ⟨K, ρ₀, hK, hρ₀0, hρ₀1, hb⟩ := norm_qChoose_root_le_real hm hξ
  set Cb := Real.exp (n77_qr_kapS.E1 r 1 + n77_qr_kapS.Mf r 1 +
    max (-0 - n77_qr_kapS.Af r 1 + 2 * n77_qr_kapS.Mf r 1) 0) + 1 +
    (L.map fun d ↦ d.Cst (r + 2)).sum
  refine ⟨K * (K ^ (r + 2) * Cb), max ρ₀ (1 / 2), max_lt hρ₀1 (by norm_num),
    fun ρ h0 h1 ↦ ⟨fun ℓ n ↦ ?_, fun ℓ n ↦ ?_⟩⟩
  all_goals
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans h0)
    have hρ₀ : ρ₀ ≤ ρ := (le_max_left _ _).trans h0
    have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hm.ne'
    have hq : ‖(ρ : ℂ) * ξ‖ = ρ := by
      rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    obtain ⟨hP, hB⟩ := hb ρ hρ₀ h1
    have hP0 : 0 ≤ ∏ l ∈ range (n / m), (1 - (ρ ^ (m * m)) ^ (l + 1)) :=
      prod_nonneg fun l _ ↦ by
        rw [sub_nonneg]; exact pow_le_one₀ (by positivity) (pow_le_one₀ hρ0.le h1.le)
    have hcs0 : ∀ b N, 0 ≤ N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N)
        (r + 1) 0 0 0 := fun b N ↦
      (norm_nonneg _).trans (n77_qr_H_norm hξ1 hρ0.le h1.le hB (r + 2) ℓ b N)
  · have hH := n77_qr_H_norm hξ1 hρ0.le h1.le hB (r + 2) ℓ 0 n
    have hR := n77_qr_real_bound hδ L hL hU0 hU hcov hm hK hρ0 h1 (b := 0) (ℓ := ℓ)
      (n77_qr_choose_ge m n) (le_trans (div_le_div_of_nonneg_right (by
        exact_mod_cast Nat.le_succ n) (by positivity)) (n77_qr_div_le hm n)) (Nat.le_succ n)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      hq]
    calc ρ ^ ((n + 1).choose 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ *
          ‖N6.n6_t278_H ((ρ : ℂ) * ξ) (r + 2) ℓ 0 n‖
        ≤ ρ ^ ((n + 1).choose 2) * (K * ∏ l ∈ range (n / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) *
          N6.n6_t278_cs (n77_qr_fac K ρ m) 0 ℓ n (n77_qr_g K ρ m n) (r + 1) 0 0 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hP n) (by positivity)) hH (norm_nonneg _)
            (by positivity)
      _ = K * (ρ ^ ((n + 1).choose 2) * (∏ l ∈ range (n / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) *
          N6.n6_t278_cs (n77_qr_fac K ρ m) 0 ℓ n (n77_qr_g K ρ m n) (r + 1) 0 0 0) := by ring
      _ ≤ K * (K ^ (r + 2) * Cb * ((n : ℝ) + 2) ^ (r + 2) * Real.exp (-δ) ^ (n / m)) :=
          mul_le_mul_of_nonneg_left hR hK
      _ = _ := by ring
  · have hH := n77_qr_H_norm hξ1 hρ0.le h1.le hB (r + 2) ℓ 1 (n + 1)
    have hM : ((m : ℝ) * (n / m : ℕ)) ^ 2 ≤ 2 * ((n + 2).choose 2 : ℕ) := by
      refine (n77_qr_choose_ge m n).trans ?_
      have : (n + 1).choose 2 ≤ (n + 2).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ _)
      have : ((n + 1).choose 2 : ℝ) ≤ (n + 2).choose 2 := by exact_mod_cast this
      linarith
    have hR := n77_qr_real_bound hδ L hL hU0 hU hcov hm hK hρ0 h1 (b := 1) (ℓ := ℓ) hM
      (n77_qr_div_le hm n) le_rfl
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      hq]
    calc ρ ^ ((n + 2).choose 2) * ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_n‖ *
          ‖N6.n6_t278_H ((ρ : ℂ) * ξ) (r + 2) ℓ 1 (n + 1)‖
        ≤ ρ ^ ((n + 2).choose 2) * (K * ∏ l ∈ range (n / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) *
          N6.n6_t278_cs (n77_qr_fac K ρ m) 1 ℓ (n + 1) (n77_qr_g K ρ m (n + 1)) (r + 1) 0 0 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hP n) (by positivity)) hH (norm_nonneg _)
            (by positivity)
      _ = K * (ρ ^ ((n + 2).choose 2) * (∏ l ∈ range (n / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) *
          N6.n6_t278_cs (n77_qr_fac K ρ m) 1 ℓ (n + 1) (n77_qr_g K ρ m (n + 1)) (r + 1) 0 0 0) := by
          ring
      _ ≤ K * (K ^ (r + 2) * Cb * ((n : ℝ) + 2) ^ (r + 2) * Real.exp (-δ) ^ (n / m)) :=
          mul_le_mul_of_nonneg_left hR hK
      _ = _ := by ring

/-- The dominating sequence is summable. -/
lemma n77_qr_summable {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (j : ℕ) :
    Summable fun n : ℕ ↦ C * (((n : ℝ) + 2) ^ j * Real.exp (-δ) ^ (n / m)) := by
  have hx0 : 0 < Real.exp (-δ) := Real.exp_pos _
  have hx1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_geom_bound_pow_div hx0 hx1 hm
  refine Summable.mul_left C ?_
  have hn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hg : Summable fun n : ℕ ↦ (n : ℝ) ^ j * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one j hn
  have hs0 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ j * r ^ (n + 2) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ j * r ^ n) 2).2 hg
  have hs : Summable fun n : ℕ ↦ (Real.exp (-δ))⁻¹ * (r ^ 2)⁻¹ *
      (((n + 2 : ℕ) : ℝ) ^ j * r ^ (n + 2)) := hs0.mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
  have h2 := hr n
  calc ((n : ℝ) + 2) ^ j * Real.exp (-δ) ^ (n / m)
      ≤ ((n : ℝ) + 2) ^ j * ((Real.exp (-δ))⁻¹ * r ^ n) := by gcongr
    _ = _ := by
        have hr2 : r ^ 2 ≠ 0 := by positivity
        rw [pow_add, Nat.cast_add, Nat.cast_ofNat]
        rw [show (Real.exp (-δ))⁻¹ * (r ^ 2)⁻¹ * (((n : ℝ) + 2) ^ j * (r ^ n * r ^ 2)) =
          ((n : ℝ) + 2) ^ j * ((Real.exp (-δ))⁻¹ * r ^ n) * (r ^ 2 * (r ^ 2)⁻¹) by ring,
          mul_inv_cancel₀ hr2, mul_one]

/-- **(R) for `F₁` and `F₃` from an interval certificate** (`k = r + 2`). -/
theorem n77_qr_R_of_cert {r : ℕ} {δ U : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (L : List n77_qr_Ivl) (hL : ∀ d ∈ L, d.Valid (r + 2) δ) (hU0 : 0 < U)
    (hU : -(U / 2) + (r + 1) * (π ^ 2 / 6 / U) ≤ -δ)
    (hcov : ∀ u : ℝ, (1 / 2) ^ ((r + 2) ^ 2) ≤ u → u ≤ U → ∃ d ∈ L, d.u0 ≤ u ∧ u ≤ d.u1)
    (ℓ : ℕ) : n77_xx_R1 (r + 2) ℓ ∧ n77_xx_R3 (r + 2) ℓ := by
  constructor
  · intro x₀
    have hξ := N73.n73f_xi_prim x₀
    have hm := x₀.den_pos
    obtain ⟨C, ρ₀, hρ₀, hb⟩ := n77_qr_terms hδ L hL hU0 hU hcov hm hξ
    unfold n77_xx_F1
    rw [n77_xx_F1fin, ← hξ.eq_orderOf]
    refine n77_yy_radial (fun q n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n *
      N6.n6_t278_H q (r + 2) ℓ 0 n) (fun n ↦ ?_) (fun n hn ↦ ?_) _
      (n77_qr_summable hm hδ0 C (r + 2)) ρ₀ hρ₀ fun ρ h0 h1 n ↦ (hb ρ h0 h1).1 ℓ n
    · exact ((continuous_const.mul (continuous_pow _)).mul (n77_yy_qq_cont n)).mul
        (n77_yy_H_cont (r + 2) ℓ 0 n)
    · simp only [n77_yy_qq_root hξ hm hn, mul_zero, zero_mul]
  · intro x₀
    have hξ := N73.n73f_xi_prim x₀
    have hm := x₀.den_pos
    obtain ⟨C, ρ₀, hρ₀, hb⟩ := n77_qr_terms hδ L hL hU0 hU hcov hm hξ
    unfold n77_xx_F3
    rw [n77_xx_F3fin, ← hξ.eq_orderOf]
    refine n77_yy_radial (fun q n ↦ (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n *
      N6.n6_t278_H q (r + 2) ℓ 1 (n + 1)) (fun n ↦ ?_) (fun n hn ↦ ?_) _
      (n77_qr_summable hm hδ0 C (r + 2)) ρ₀ hρ₀ fun ρ h0 h1 n ↦ (hb ρ h0 h1).2 ℓ n
    · exact ((continuous_const.mul (continuous_pow _)).mul (n77_yy_qq_cont n)).mul
        (n77_yy_H_cont (r + 2) ℓ 1 (n + 1))
    · simp only [n77_yy_qq_root hξ hm hn, mul_zero, zero_mul]

end MockTheta.N77
