module

public import MockTheta.N55DP195
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# v97 Lemma P76 and v98 Lemma P78: `𝒢(−qʲ; q)` at a root of unity

`t_n(q) = (−qʲ)ⁿ q^{n(n+1)/2} (q; q)_n` and `𝒢(−qʲ; q) = Σ_n t_n(q)`. Let `ξ` be a primitive
`k`-th root of unity and `q = ρξ`, `0 < ρ < 1`. The blocks of `k` factors of `(q; q)_n` are
within `D(1 − ρ)ρ^{bk}` of `1 − ρ^{k(bk+1)}` (`N55DEven`, with `z = q`, `z^k = ρ^k`), so:

* P76: `|t_n(ρξ)| ≤ K sⁿ` uniformly in `ρ` (`s < 1`), the series converges uniformly on the
  radius, and its radial limit is the finite sum `Σ_{n<k} t_n(ξ)`;
* P78: `(X − ξ)^{⌊n/k⌋}` divides `t_n`, and `Σ_{n≥Mk} |t_n(ρξ)| ≤ C(1 − ρ)^M`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N55

/-- `t_n(q) = (−qʲ)ⁿ q^{n(n+1)/2} (q; q)_n`. -/
def n55d_t (j : ℕ) (q : ℂ) (n : ℕ) : ℂ := (-q ^ j) ^ n * q ^ (n * (n + 1) / 2) * qPochhammer q q n

lemma n55d_qq_eq (q : ℂ) (n : ℕ) : qPochhammer q q n = ∏ i ∈ range n, (1 - q ^ (i + 1)) := by
  unfold qPochhammer
  exact prod_congr rfl fun i _ ↦ by rw [pow_succ']

/-- `|(q; q)_g| ≤ 2^g (g(1 − ρ))^{⌊g/k⌋}` at `q = ρξ`. -/
lemma n55d_qq_le_nu {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (g : ℕ) :
    ‖qPochhammer ((ρ : ℂ) * ξ) ((ρ : ℂ) * ξ) g‖ ≤ 2 ^ g * ((g : ℝ) * (1 - ρ)) ^ (g / k) := by
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  rw [n55d_qq_eq]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [prod_range_succ, norm_mul]
    have hgg : (g : ℝ) * (1 - ρ) ≤ ((g + 1 : ℕ) : ℝ) * (1 - ρ) := by gcongr; linarith
    have hgn : 0 ≤ (g : ℝ) * (1 - ρ) := by positivity
    by_cases hd : k ∣ g + 1
    · rw [Nat.succ_div_of_dvd hd]
      have hz : ξ ^ (g + 1) = 1 := (hξ.pow_eq_one_iff_dvd _).2 hd
      have hfac : ‖1 - ((ρ : ℂ) * ξ) ^ (g + 1)‖ ≤ ((g + 1 : ℕ) : ℝ) * (1 - ρ) := by
        rw [mul_pow, hz, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by
            linarith [pow_le_one₀ h0 h1 (n := g + 1)])]
        exact one_sub_pow_le_mul h0 _
      calc ‖∏ i ∈ range g, (1 - ((ρ : ℂ) * ξ) ^ (i + 1))‖ * ‖1 - ((ρ : ℂ) * ξ) ^ (g + 1)‖
          ≤ (2 ^ g * ((g : ℝ) * (1 - ρ)) ^ (g / k)) * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ ≤ (2 ^ g * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) ^ (g / k)) * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) := by
            gcongr
        _ ≤ _ := by
            rw [pow_succ 2 g, pow_succ _ (g / k)]
            have : 0 ≤ 2 ^ g * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) ^ (g / k) *
              (((g + 1 : ℕ) : ℝ) * (1 - ρ)) := by positivity
            nlinarith
    · rw [Nat.succ_div_of_not_dvd hd]
      have hfac : ‖1 - ((ρ : ℂ) * ξ) ^ (g + 1)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, n55d_norm_rho_zeta_pow hξ hk h0]
        linarith [pow_le_one₀ h0 h1 (n := g + 1)]
      calc ‖∏ i ∈ range g, (1 - ((ρ : ℂ) * ξ) ^ (i + 1))‖ * ‖1 - ((ρ : ℂ) * ξ) ^ (g + 1)‖
          ≤ (2 ^ g * ((g : ℝ) * (1 - ρ)) ^ (g / k)) * 2 :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ ≤ (2 ^ g * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) ^ (g / k)) * 2 := by gcongr
        _ = _ := by ring

/-- The blocks of the tail `(q^{s+1}; q)_n` are `≤ ½` for `b < L = ⌊(1/(2δ) − A)/k²⌋₊`,
`A = k(s + 1) + D`. -/
lemma n55d_hL_qq {k : ℕ} (hk : 0 < k) (s : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∀ b < ⌊(1 / (2 * (1 - ρ)) - (k * (s + 1) + n55d_D k)) / (k : ℝ) ^ 2⌋₊,
      (1 - ρ ^ ((s + 1) * k) * ρ ^ (b * k * k)) + n55d_D k * (1 - ρ) * ρ ^ (b * k) ≤ 1 / 2 := by
  intro b hb
  set δ := 1 - ρ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set A : ℝ := k * (s + 1) + n55d_D k with hA
  have hD := n55d_D_nonneg k
  have hLpos : 0 < ⌊(1 / (2 * δ) - A) / (k : ℝ) ^ 2⌋₊ := by omega
  have hx1 : 1 ≤ (1 / (2 * δ) - A) / (k : ℝ) ^ 2 := Nat.floor_pos.1 hLpos
  have hbL : ((b : ℝ) + 1) ≤ (1 / (2 * δ) - A) / (k : ℝ) ^ 2 := by
    have : ((b + 1 : ℕ) : ℝ) ≤ ⌊(1 / (2 * δ) - A) / (k : ℝ) ^ 2⌋₊ := by exact_mod_cast hb
    push_cast at this
    exact this.trans (Nat.floor_le (by linarith))
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hk2] at hbL
  have h1y : 1 - ρ ^ ((s + 1) * k) * ρ ^ (b * k * k) ≤ ((s + 1) * k + b * k * k : ℕ) * δ := by
    rw [← pow_add]; exact one_sub_pow_le_mul h0 _
  have hρb : ρ ^ (b * k) ≤ 1 := pow_le_one₀ h0 h1.le
  have hDρ : n55d_D k * (1 - ρ) * ρ ^ (b * k) ≤ n55d_D k * δ := by
    rw [← hδ]; exact mul_le_of_le_one_right (by positivity) hρb
  push_cast at h1y
  have : ((s + 1) * k + b * k * k + n55d_D k) * δ ≤ 1 / 2 := by
    have e : 1 / (2 * δ) * δ = 1 / 2 := by field_simp
    have : ((s + 1) * k + b * k * k + n55d_D k : ℝ) ≤ 1 / (2 * δ) := by
      rw [hA] at hbL; nlinarith
    calc ((s + 1) * k + b * k * k + n55d_D k) * δ ≤ 1 / (2 * δ) * δ :=
          mul_le_mul_of_nonneg_right this hδ0.le
      _ = 1 / 2 := e
  nlinarith

lemma n55d_tail_pow_qq {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (ρ : ℝ) (s : ℕ) :
    (((ρ : ℂ) * ξ) ^ (s + 1)) ^ k = ((ρ ^ ((s + 1) * k) : ℝ) : ℂ) := by
  have h : ξ ^ ((s + 1) * k) = 1 := by rw [mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  rw [← pow_mul, mul_pow, h, mul_one, Complex.ofReal_pow]

/-- The block bound for `(q^{s+1}; q)_n`. -/
lemma n55d_qq_tail_le {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (s : ℕ) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ‖qPochhammer (((ρ : ℂ) * ξ) ^ (s + 1)) ((ρ : ℂ) * ξ) n‖ ≤
      2 ^ k * Real.exp (n55d_D k) * (1 / 2) ^ (min (n / k)
        ⌊(1 / (2 * (1 - ρ)) - (k * (s + 1) + n55d_D k)) / (k : ℝ) ^ 2⌋₊) :=
  n55d_poch_R_le hξ hk h0 h1.le (pow_nonneg h0 _) (pow_le_one₀ h0 h1.le)
    (n55d_tail_pow_qq hξ ρ s) _ (n55d_hL_qq hk s h0 h1) n

lemma n55d_qq_add (q : ℂ) (s n : ℕ) :
    qPochhammer q q (s + n) = qPochhammer q q s * qPochhammer (q ^ (s + 1)) q n := by
  unfold qPochhammer
  rw [prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_add, pow_succ]; ring

lemma n55d_tri_cast (n : ℕ) : ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]; push_cast; ring

/-- **The uniform geometric bound**: `ρ^{n(n+1)/2}|(q; q)_n| ≤ K sⁿ` for `q = ρξ`, all
`0 < ρ < 1` and `n`, with `K`, `s < 1` depending only on `k`. -/
lemma n55d_qq_geom {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) :
    ∃ K s : ℝ, 0 ≤ K ∧ 0 ≤ s ∧ s < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ n : ℕ,
      ρ ^ (n * (n + 1) / 2) * ‖qPochhammer ((ρ : ℂ) * ξ) ((ρ : ℂ) * ξ) n‖ ≤ K * s ^ n := by
  obtain ⟨r₁, hr₁0, hr₁1, hr₁⟩ := exists_geom_bound_pow_div (x := 1 / 2) (by norm_num)
    (by norm_num) hk
  set A : ℝ := k + n55d_D k with hA
  have hD := n55d_D_nonneg k
  have hA0 : 0 < A := by rw [hA]; have : (0 : ℝ) < k := by exact_mod_cast hk
                         positivity
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r₂ := Real.exp (-(1 / (4 * (A + k ^ 2)))) with hr₂
  have hr₂1 : r₂ < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 1 / (4 * (A + k ^ 2)) := by positivity
    linarith)
  set B₀ := 2 ^ k * Real.exp (n55d_D k) with hB₀
  refine ⟨B₀ * 2, max r₁ r₂, by positivity, le_max_of_le_left hr₁0.le,
    max_lt hr₁1 hr₂1, fun ρ hρ0 hρ1 n ↦ ?_⟩
  set δ := 1 - ρ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set L := ⌊(1 / (2 * δ) - A) / (k : ℝ) ^ 2⌋₊ with hL
  have hT := n55d_qq_tail_le hξ hk 0 hρ0.le hρ1 n
  simp only [zero_add, pow_one, Nat.cast_zero, mul_one] at hT
  rw [← hδ, ← hL] at hT
  have hρT1 : ρ ^ (n * (n + 1) / 2) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hs1 : r₁ ^ n ≤ max r₁ r₂ ^ n := pow_le_pow_left₀ hr₁0.le (le_max_left _ _) n
  have hs2 : r₂ ^ n ≤ max r₁ r₂ ^ n := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n
  rcases min_cases (n / k) L with ⟨h, -⟩ | ⟨h, hLn⟩
  · rw [h] at hT
    have h2 : ((1 : ℝ) / 2) ^ (n / k) ≤ 2 * r₁ ^ n := by
      have := hr₁ n; rwa [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at this
    calc ρ ^ (n * (n + 1) / 2) * ‖qPochhammer ((ρ : ℂ) * ξ) ((ρ : ℂ) * ξ) n‖
        ≤ 1 * (B₀ * (2 * r₁ ^ n)) := by
          gcongr
          exact hT.trans (by rw [hB₀]; gcongr)
      _ ≤ B₀ * 2 * max r₁ r₂ ^ n := by nlinarith [show 0 ≤ B₀ by positivity]
  · rw [h] at hT
    -- many blocks: `δ > 1/(2(A + k²(n + 1)))`
    have hLle : L ≤ n := (le_of_lt hLn).trans (Nat.div_le_self n k)
    have hx : (1 / (2 * δ) - A) / (k : ℝ) ^ 2 < L + 1 := Nat.lt_floor_add_one _
    have hLn' : (L : ℝ) ≤ n := by exact_mod_cast hLle
    have h1 : 1 / (2 * δ) < A + k ^ 2 * (n + 1) := by
      rw [div_lt_iff₀ hk2] at hx; nlinarith
    have h2 : 1 / (2 * (A + k ^ 2 * (n + 1))) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hexp : δ * ((n : ℝ) * (n + 1) / 2) ≥ n * (1 / (4 * (A + k ^ 2))) := by
      have hpos : 0 < A + k ^ 2 * (n + 1) := by positivity
      have h3 : (n : ℝ) * (n + 1) / 2 * (1 / (2 * (A + k ^ 2 * (n + 1)))) ≥
          n * (1 / (4 * (A + k ^ 2))) := by
        rw [ge_iff_le, show (n : ℝ) * (n + 1) / 2 * (1 / (2 * (A + k ^ 2 * (n + 1)))) =
          n * ((n + 1) / (4 * (A + k ^ 2 * (n + 1)))) by field_simp; ring]
        refine mul_le_mul_of_nonneg_left ?_ hn0
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2.le (show 0 ≤ (n : ℝ) * (n + 1) / 2 by positivity)]
    have hρT : ρ ^ (n * (n + 1) / 2) ≤ r₂ ^ n := by
      refine (pow_le_exp_neg_mul hρ0.le _).trans ?_
      rw [hr₂, ← Real.exp_nat_mul, n55d_tri_cast]
      apply Real.exp_le_exp.2
      rw [← hδ]; nlinarith
    have hhalf : ((1 : ℝ) / 2) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ρ ^ (n * (n + 1) / 2) * ‖qPochhammer ((ρ : ℂ) * ξ) ((ρ : ℂ) * ξ) n‖
        ≤ r₂ ^ n * (B₀ * 1) := by
          gcongr
          exact hT.trans (by rw [hB₀]; gcongr)
      _ ≤ B₀ * 2 * max r₁ r₂ ^ n := by
          have hB : 0 ≤ B₀ := by positivity
          have hr : 0 ≤ r₂ ^ n := pow_nonneg (Real.exp_pos _).le n
          nlinarith

lemma n55d_t_norm_le (j : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {ξ : ℂ} (hξ1 : ‖ξ‖ = 1)
    (n : ℕ) : ‖n55d_t j ((ρ : ℂ) * ξ) n‖ ≤
      ρ ^ (n * (n + 1) / 2) * ‖qPochhammer ((ρ : ℂ) * ξ) ((ρ : ℂ) * ξ) n‖ := by
  have hq : ‖(ρ : ℂ) * ξ‖ = ρ := by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  rw [n55d_t, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_pow, hq]
  have : (ρ ^ j) ^ n ≤ 1 := pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) this

lemma n55d_qq_root_eq_zero {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) {n : ℕ}
    (hn : k ≤ n) : qPochhammer ξ ξ n = 0 := by
  rw [n55d_qq_eq]
  refine prod_eq_zero (i := k - 1) (mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel hk, hξ.pow_eq_one, sub_self]

/-- **v97 Lemma P76**: let `ξ` be a primitive `k`-th root of unity and `j ≥ 0`. The series
`𝒢(−qʲ; q) = Σ_n (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ` converges uniformly on the segment `q = ρξ`,
`0 < ρ < 1`, and its limit for `ρ → 1` is the finite sum `𝒢(−ξʲ; ξ) = Σ_{n<k} t_n(ξ)`.

Scope: any `j ≥ 0` (the text: `j ∈ {0, 1}`); uniform convergence on the whole open segment
`0 < ρ < 1` (the text: `r₀ ≤ r < 1`), from the bound `|t_n(ρξ)| ≤ K sⁿ` (`s < 1`, uniform in
`ρ`), which is stated as well; the proof uses blocks of `k` factors of `(q; q)_n` instead of the
text's bound `m!(k²ε)^m e^{−εm²k²/2}`.
[formalises: v97 Lemma P76] -/
theorem n55d_lemmaP76 {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j : ℕ) :
    (∃ K s : ℝ, 0 ≤ K ∧ 0 ≤ s ∧ s < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ n : ℕ,
      ‖n55d_t j ((ρ : ℂ) * ξ) n‖ ≤ K * s ^ n) ∧
    TendstoUniformlyOn (fun N : ℕ ↦ fun ρ : ℝ ↦ ∑ n ∈ range N, n55d_t j ((ρ : ℂ) * ξ) n)
      (fun ρ : ℝ ↦ ∑' n, n55d_t j ((ρ : ℂ) * ξ) n) atTop (Set.Ioo 0 1) ∧
    Tendsto (fun ρ : ℝ ↦ ∑' n, n55d_t j ((ρ : ℂ) * ξ) n) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range k, n55d_t j ξ n)) := by
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hk.ne'
  obtain ⟨K, s, hK, hs0, hs1, hb⟩ := n55d_qq_geom hξ hk
  have hbt : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ n : ℕ, ‖n55d_t j ((ρ : ℂ) * ξ) n‖ ≤ K * s ^ n :=
    fun ρ hρ0 hρ1 n ↦ (n55d_t_norm_le j hρ0.le hρ1.le hξ1 n).trans (hb ρ hρ0 hρ1 n)
  have hgeo := (summable_geometric_of_lt_one hs0 hs1).mul_left K
  refine ⟨⟨K, s, hK, hs0, hs1, hbt⟩,
    tendstoUniformlyOn_tsum_nat hgeo fun n ρ hρ ↦ hbt ρ hρ.1 hρ.2 n, ?_⟩
  have hsum : ∑' n, n55d_t j ξ n = ∑ n ∈ range k, n55d_t j ξ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [n55d_t, n55d_qq_root_eq_zero hξ hk (by simpa using hn), mul_zero]
  rw [← hsum]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ K * s ^ n) hgeo (fun n ↦ ?_) ?_
  · have hcont : Continuous (fun ρ : ℝ ↦ n55d_t j ((ρ : ℂ) * ξ) n) := by
      unfold n55d_t qPochhammer; fun_prop
    have := hcont.continuousAt (x := 1) |>.tendsto
    simp only [Complex.ofReal_one, one_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  · have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := by
      have h1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ < 1 := self_mem_nhdsWithin
      have h2 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ :=
        nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      exact h2.and h1
    filter_upwards [hev] with ρ ⟨hρ0, hρ1⟩ n
    exact hbt ρ hρ0 hρ1 n

/-! ## Lemma P78 -/

/-- `(X − ξ)^{⌊n/k⌋}` divides `(X; X)_n` in `ℂ[X]`. -/
lemma n55d_dvd_qq {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (n : ℕ) :
    (Polynomial.X - Polynomial.C ξ) ^ (n / k) ∣
      qPochhammer (Polynomial.X : Polynomial ℂ) Polynomial.X n := by
  classical
  set m := n / k
  have h1 : (Polynomial.X - Polynomial.C ξ) ^ m ∣
      ∏ l ∈ range m, (1 - (Polynomial.X : Polynomial ℂ) ^ ((l + 1) * k)) := by
    rw [show (Polynomial.X - Polynomial.C ξ) ^ m =
      ∏ _l ∈ range m, (Polynomial.X - Polynomial.C ξ) by rw [prod_const, card_range]]
    refine Finset.prod_dvd_prod_of_dvd (fun _ ↦ Polynomial.X - Polynomial.C ξ)
      (fun l ↦ 1 - (Polynomial.X : Polynomial ℂ) ^ ((l + 1) * k)) fun l _ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot, pow_mul', hξ.pow_eq_one]
  refine h1.trans ?_
  have hinj : Set.InjOn (fun l : ℕ ↦ (l + 1) * k - 1) (range m) := by
    intro a _ b _ hab
    simp only at hab
    have ha : 1 ≤ (a + 1) * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hb : 1 ≤ (b + 1) * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (a + 1) * k = (b + 1) * k := by omega
    have := Nat.eq_of_mul_eq_mul_right hk this
    omega
  have hsub : (range m).image (fun l : ℕ ↦ (l + 1) * k - 1) ⊆ range n := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
    have hl' := mem_range.1 hl
    have hmk : m * k ≤ n := Nat.div_mul_le_self n k
    have : (l + 1) * k ≤ m * k := Nat.mul_le_mul_right k hl'
    have ha : 1 ≤ (l + 1) * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact mem_range.2 (by omega)
  have e : ∏ l ∈ range m, (1 - (Polynomial.X : Polynomial ℂ) ^ ((l + 1) * k)) =
      ∏ i ∈ (range m).image (fun l : ℕ ↦ (l + 1) * k - 1),
        (1 - (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ i) := by
    rw [prod_image hinj]
    refine prod_congr rfl fun l _ ↦ ?_
    have ha : 1 ≤ (l + 1) * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [e]
  exact prod_dvd_prod_of_subset _ _ _ hsub

/-- The tail bound `Σ_{n≥Mk} |t_n(ρξ)| ≤ C(1 − ρ)^M`. -/
lemma n55d_P78_tail {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j M : ℕ) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      Summable (fun n : ℕ ↦ ‖n55d_t j ((ρ : ℂ) * ξ) (M * k + n)‖) ∧
      ∑' n : ℕ, ‖n55d_t j ((ρ : ℂ) * ξ) (M * k + n)‖ ≤ C * (1 - ρ) ^ M := by
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hk.ne'
  set s := M * k with hsdef
  set A : ℝ := k * (s + 1) + n55d_D k with hA
  have hD := n55d_D_nonneg k
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA0 : 0 < A := by rw [hA]; positivity
  set B₀ := 2 ^ k * Real.exp (n55d_D k) with hB₀
  set S := ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n / k) with hS
  have hsum1 : Summable fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n / k) :=
    summable_pow_natDiv (by norm_num) (by norm_num) hk
  refine ⟨2 ^ s * (s : ℝ) ^ M * B₀ * (S + 4 * ((k : ℝ) ^ 2 + A)), fun ρ hρ0 hρ1 ↦ ?_⟩
  set δ := 1 - ρ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set L := ⌊(1 / (2 * δ) - A) / (k : ℝ) ^ 2⌋₊ with hL
  set q : ℂ := (ρ : ℂ) * ξ with hq
  have hqs : ‖qPochhammer q q s‖ ≤ 2 ^ s * (s : ℝ) ^ M * δ ^ M := by
    have := n55d_qq_le_nu hξ hk hρ0.le hρ1.le s
    rw [hsdef, Nat.mul_div_cancel _ hk, mul_pow, ← mul_assoc] at this
    rw [hsdef]; exact this
  have hterm : ∀ n : ℕ, ‖n55d_t j q (s + n)‖ ≤
      2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ * ((1 / 2) ^ (n / k) + (1 / 2) ^ L * ρ ^ n) := by
    intro n
    have h1 := n55d_t_norm_le j hρ0.le hρ1.le hξ1 (s + n)
    rw [← hq, n55d_qq_add, norm_mul] at h1
    have hT := n55d_qq_tail_le hξ hk s hρ0.le hρ1 n
    rw [← hδ, ← hA, ← hL, ← hq] at hT
    have hpow : ρ ^ ((s + n) * (s + n + 1) / 2) ≤ ρ ^ n := by
      refine pow_le_pow_of_le_one hρ0.le hρ1.le ?_
      have : n ≤ s + n := by omega
      refine this.trans ?_
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rcases Nat.eq_zero_or_pos (s + n) with h | h
      · rw [h]
      · exact Nat.mul_le_mul_left _ (by omega)
    have hmin : ((1 : ℝ) / 2) ^ (min (n / k) L) ≤ (1 / 2) ^ (n / k) + (1 / 2) ^ L := by
      rcases min_cases (n / k) L with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) L]
      · rw [h]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n / k)]
    have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hB0 : 0 ≤ B₀ := by positivity
    have hX0 : 0 ≤ 2 ^ s * (s : ℝ) ^ M * δ ^ M := by positivity
    calc ‖n55d_t j q (s + n)‖
        ≤ ρ ^ n * (‖qPochhammer q q s‖ * ‖qPochhammer (q ^ (s + 1)) q n‖) :=
          h1.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
      _ ≤ ρ ^ n * ((2 ^ s * (s : ℝ) ^ M * δ ^ M) * (B₀ * ((1 / 2) ^ (n / k) + (1 / 2) ^ L))) := by
          gcongr
          exact hT.trans (by rw [hB₀]; gcongr)
      _ = 2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ * (ρ ^ n * (1 / 2) ^ (n / k) +
            (1 / 2) ^ L * ρ ^ n) := by ring
      _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_left (by positivity) hρn1
  have hgeo := summable_geometric_of_lt_one hρ0.le hρ1
  have hmaj : Summable fun n : ℕ ↦
      2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ * ((1 / 2) ^ (n / k) + (1 / 2) ^ L * ρ ^ n) :=
    (hsum1.add (hgeo.mul_left _)).mul_left _
  have hsum : Summable fun n : ℕ ↦ ‖n55d_t j q (s + n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  refine ⟨hsum, ?_⟩
  have hhalf := n55d_half_pow_floor hkr hA0 hδ0
  rw [← hL] at hhalf
  calc ∑' n : ℕ, ‖n55d_t j q (s + n)‖
      ≤ ∑' n : ℕ, 2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ * ((1 / 2) ^ (n / k) + (1 / 2) ^ L * ρ ^ n) :=
        hsum.tsum_le_tsum hterm hmaj
    _ = 2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ * (S + (1 / 2) ^ L * (1 / δ)) := by
        rw [tsum_mul_left, hsum1.tsum_add (hgeo.mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hρ0.le hρ1, one_div δ]
    _ ≤ 2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ * (S + 4 * ((k : ℝ) ^ 2 + A)) := by
        have h' : (1 / 2 : ℝ) ^ L * (1 / δ) ≤ 4 * ((k : ℝ) ^ 2 + A) := by
          calc (1 / 2 : ℝ) ^ L * (1 / δ) ≤ 4 * ((k : ℝ) ^ 2 + A) * δ * (1 / δ) :=
                mul_le_mul_of_nonneg_right hhalf (by positivity)
            _ = _ := by field_simp
        have : 0 ≤ 2 ^ s * (s : ℝ) ^ M * δ ^ M * B₀ := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

/-- **v98 Lemma P78**, the vanishing order and the tail bound: let `ξ` be a primitive `k`-th
root of unity, `j ≥ 0`, and `t_n(q) = (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ`. Then `t_n` vanishes at `q = ξ`
to the order `⌊n/k⌋` at least, and for every `M` the tail `Σ_{n≥Mk} |t_n(rξ)|` is
`O((1 − r)^M)`; hence `𝒢(−qʲ; rξ) = Σ_{n<Mk} t_n(rξ) + O((1 − r)^M)`.

Scope: the vanishing order as divisibility of `(X; X)_n` by `(X − ξ)^{⌊n/k⌋}` in `ℂ[X]` (the
factor `(−Xʲ)ⁿX^{n(n+1)/2}` is a polynomial); the tail bound for all `0 < r < 1` with a constant
depending on `k, M`; any `j ≥ 0`. Not formalised: the identification of the expansion with the
formal power series `Σ_n t_n(ξe^{2πiw})` in `w` (only the polynomial partial sums are used).
[formalises: v98 Lemma P78 (the vanishing order and the tail bound)] -/
theorem n55d_lemmaP78 {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j : ℕ) :
    (∀ n : ℕ, (Polynomial.X - Polynomial.C ξ) ^ (n / k) ∣
      qPochhammer (Polynomial.X : Polynomial ℂ) Polynomial.X n) ∧
    (∀ M : ℕ, ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      Summable (fun n : ℕ ↦ ‖n55d_t j ((ρ : ℂ) * ξ) (M * k + n)‖) ∧
      ∑' n : ℕ, ‖n55d_t j ((ρ : ℂ) * ξ) (M * k + n)‖ ≤ C * (1 - ρ) ^ M) ∧
    (∀ M : ℕ, ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ‖∑' n : ℕ, n55d_t j ((ρ : ℂ) * ξ) n - ∑ n ∈ range (M * k), n55d_t j ((ρ : ℂ) * ξ) n‖ ≤
        C * (1 - ρ) ^ M) := by
  refine ⟨n55d_dvd_qq hξ hk, n55d_P78_tail hξ hk j, fun M ↦ ?_⟩
  obtain ⟨C, hC⟩ := n55d_P78_tail hξ hk j M
  refine ⟨C, fun ρ hρ0 hρ1 ↦ ?_⟩
  obtain ⟨hs, hle⟩ := hC ρ hρ0 hρ1
  have hsn : Summable fun n : ℕ ↦ ‖n55d_t j ((ρ : ℂ) * ξ) (n + M * k)‖ := by
    simpa [add_comm] using hs
  have hs' : Summable fun n : ℕ ↦ n55d_t j ((ρ : ℂ) * ξ) (n + M * k) := hsn.of_norm
  have hfull : Summable fun n : ℕ ↦ n55d_t j ((ρ : ℂ) * ξ) n :=
    (summable_nat_add_iff (M * k)).1 hs'
  rw [← hfull.sum_add_tsum_nat_add (M * k), add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  simpa [add_comm] using hle

end MockTheta.N55
