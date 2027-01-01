module

public import MockTheta.N76IT237
public import MockTheta.N20T80
import Mathlib.Tactic

/-!
# v227 Corollary 92: the three functions up to the recessive one

Notation of `MockTheta.N76EP288`: `G(c; q) = gc c τ`, `e₁, o₁, e₂, o₂` (`n76_e1`, …), `K₊`, `K₋`;
`𝒪(−q) = gc 1 (τ − πi)` (`MockTheta.V189.hasSum_OE_gc`, `gc_sub_pi_I`), `𝒪(−p) = e₁ + i·o₁`,
`A₃(p) = e₂ − i·o₂` (v226 §3).

* `n76_iv_T31`: `e₁e₂ − o₁o₂ = 1` (Theorem 31 of v41, analytic form), from Lemma W in the base
  `p` (`MockTheta.N20.n20_hh_wronskian`) with `z = i`: `h(±i) = e₁ ± o₁`, `h(±ip) = e₂ ± o₂`.
* `n76_C92a`: the exact relations of part (a).
* `n76_iv_dt_le`, `n76_iv_tail`: for `|p| ≤ 1/2`, `|t_n| ≤ (3/2)|p|^{n(n+2s+1)/2}` and the tails
  of the dual series are at most `(12/7)|p|^{N}`; the numerical bounds of (a).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-! ### Theorem 31 of v41: `e₁e₂ − o₁o₂ = 1` -/

lemma n76_iv_norm_p {τ : ℂ} (hτ : 0 < τ.re) : ‖n76_p τ‖ < 1 := by
  rw [n76_p, norm_exp, Real.exp_lt_one_iff, show -(π : ℂ) ^ 2 / τ = -((π : ℂ) ^ 2 / τ) by ring,
    neg_re]
  linarith [n76_rho_pos hτ]

lemma n76_iv_p_sq (τ : ℂ) : n76_p τ ^ 2 = n76_p2 τ := by
  rw [n76_p, n76_p2, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n76_iv_p_pow (τ : ℂ) (N : ℕ) : n76_p τ ^ N = cexp (-((π : ℂ) ^ 2 / τ) * N) := by
  rw [n76_p, ← Complex.exp_nat_mul]; congr 1; ring

/-- The terms of `h(c·pˢ)`: `(c·pˢ)^m p^{m(m+1)/2}/(p²; p²)_m = (c/i)^m t_m`, `s ∈ {0, 1}`. -/
lemma n76_iv_hh_term (τ : ℂ) (c : ℂ) (s m : ℕ) :
    (c * n76_p τ ^ s) ^ m * n76_p τ ^ (m + 1).choose 2 /
      qPochhammer (n76_p τ ^ 2) (n76_p τ ^ 2) m = (c * (-I)) ^ m * n76_dt s τ m := by
  rw [n76_iv_p_sq, n76_pochQ_eq, n76_dt, mul_pow, ← pow_mul, n76_iv_p_pow, n76_iv_p_pow]
  have e : cexp (-((π : ℂ) ^ 2 / τ) * ((s * m : ℕ) : ℂ)) *
      cexp (-((π : ℂ) ^ 2 / τ) * (((m + 1).choose 2 : ℕ) : ℂ)) =
      cexp (-((π : ℂ) ^ 2 / τ) * ((m : ℂ) * (m + 2 * s + 1) / 2)) := by
    rw [← Complex.exp_add, Nat.cast_choose_two]; congr 1; push_cast; ring
  have e2 : (-I) ^ m * I ^ m = 1 := by rw [← mul_pow]; simp
  rw [mul_assoc (c ^ m), e, mul_pow]
  linear_combination (-(c ^ m * cexp (-((π : ℂ) ^ 2 / τ) * ((m : ℂ) * (m + 2 * s + 1) / 2)) /
    pochQ (n76_p2 τ) m)) * e2

lemma n76_iv_split {τ : ℂ} (hτ : 0 < τ.re) (s : ℕ) :
    Summable (fun n : ℕ ↦ if Even n then n76_dt s τ n else 0) ∧
    Summable (fun n : ℕ ↦ if Even n then 0 else n76_dt s τ n) := by
  have hs := n76_summable_dt hτ s
  exact ⟨Summable.of_norm_bounded hs fun n ↦ by split_ifs <;> simp,
    Summable.of_norm_bounded hs fun n ↦ by split_ifs <;> simp⟩

/-- `h(±i·pˢ) = e ± o` (`e = e₁, e₂`, `o = o₁, o₂` for `s = 0, 1`). -/
lemma n76_iv_hh {τ : ℂ} (hτ : 0 < τ.re) (s : ℕ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    MockTheta.N20.n20_hh (n76_p τ) (ε * I * n76_p τ ^ s) =
      (∑' n : ℕ, if Even n then n76_dt s τ n else 0) +
        ε * ∑' n : ℕ, if Even n then 0 else n76_dt s τ n := by
  obtain ⟨hE, hO⟩ := n76_iv_split hτ s
  rw [MockTheta.N20.n20_hh, ← tsum_mul_left, ← hE.tsum_add (hO.mul_left ε)]
  refine tsum_congr fun n ↦ ?_
  rw [n76_iv_hh_term, show ε * I * -I = ε by rw [mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one]]
  rcases hε with h | h <;> subst h
  · split_ifs <;> simp
  · rcases Nat.even_or_odd n with hn | hn
    · simp [hn, hn.neg_one_pow]
    · simp [Nat.not_even_iff_odd.2 hn, hn.neg_one_pow]

/-- **Theorem 31** of v41 (analytic form): `e₁(p)e₂(p) − o₁(p)o₂(p) = 1` for `Re τ > 0`. -/
theorem n76_iv_T31 {τ : ℂ} (hτ : 0 < τ.re) :
    n76_e1 τ * n76_e2 τ - n76_o1 τ * n76_o2 τ = 1 := by
  have hW := MockTheta.N20.n20_hh_wronskian (n76_iv_norm_p hτ) I
  have h1 := n76_iv_hh hτ 0 1 (Or.inl rfl)
  have h2 := n76_iv_hh hτ 0 (-1) (Or.inr rfl)
  have h3 := n76_iv_hh hτ 1 1 (Or.inl rfl)
  have h4 := n76_iv_hh hτ 1 (-1) (Or.inr rfl)
  rw [show (1 : ℂ) * I * n76_p τ ^ 0 = I by ring] at h1
  rw [show (-1 : ℂ) * I * n76_p τ ^ 0 = -I by ring] at h2
  rw [show (1 : ℂ) * I * n76_p τ ^ 1 = I * n76_p τ by ring] at h3
  rw [show (-1 : ℂ) * I * n76_p τ ^ 1 = -I * n76_p τ by ring] at h4
  rw [h1, h2, h3, h4] at hW
  rw [n76_e1, n76_e2, n76_o1, n76_o2]
  linear_combination hW / 2

/-! ### Part (a): the exact relations -/

/-- **Corollary 92 (a)** of v227, the exact relations: for `Re τ > 0` and `e₁(p) ≠ 0`,
`G(−i; q) = −(o₁/e₁)G(i; q) + K₋/e₁`, `𝒪(−q) = ½(1 + i)(𝒪(−p)/e₁)G(i; q) + ½(1 − i)K₋/e₁`,
`K₊ = G(i; q)/e₁ + (o₂/e₁)K₋`; and for all `Re τ > 0`: `G(i; q) = e₁K₊ − o₂K₋`,
`G(−i; q) = −o₁K₊ + e₂K₋`, `𝒪(−q) = ½(1 + i)𝒪(−p)K₊ + ½(1 − i)A₃(p)K₋`. -/
theorem n76_C92a_exact {τ : ℂ} (hτ : 0 < τ.re) :
    (n76_e1 τ ≠ 0 →
      gc (-I) τ = -(n76_o1 τ / n76_e1 τ) * gc I τ + n76_Km τ / n76_e1 τ ∧
      gc 1 (τ - π * I) = (1 + I) / 2 * ((n76_e1 τ + I * n76_o1 τ) / n76_e1 τ) * gc I τ +
        (1 - I) / 2 * (n76_Km τ / n76_e1 τ) ∧
      n76_Kp τ = gc I τ / n76_e1 τ + n76_o2 τ / n76_e1 τ * n76_Km τ) ∧
    gc I τ = n76_e1 τ * n76_Kp τ - n76_o2 τ * n76_Km τ ∧
    gc (-I) τ = -n76_o1 τ * n76_Kp τ + n76_e2 τ * n76_Km τ ∧
    gc 1 (τ - π * I) = (1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * n76_Kp τ +
      (1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * n76_Km τ := by
  have hW := n76_iv_T31 hτ
  have hO := gc_sub_pi_I hτ
  refine ⟨fun he ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [n76_Km]; field_simp; ring
  · rw [hO, n76_Km]; field_simp; linear_combination (-(gc I τ * n76_o1 τ)) * I_sq
  · rw [n76_Kp, n76_Km]; field_simp; linear_combination (gc I τ) * hW
  · rw [n76_Kp, n76_Km]; linear_combination (-(gc I τ)) * hW
  · rw [n76_Kp, n76_Km]; linear_combination (-(gc (-I) τ)) * hW
  · rw [hO, n76_Kp, n76_Km]
    linear_combination (-(1 + I) / 2 * gc I τ - (1 - I) / 2 * gc (-I) τ) * hW +
      (-(1 / 2) * (gc I τ * n76_o1 τ * n76_e2 τ + gc I τ * n76_o1 τ * n76_o2 τ +
        gc (-I) τ * n76_e1 τ * n76_o2 τ + gc (-I) τ * n76_o1 τ * n76_o2 τ)) * I_sq

/-! ### Bounds for the dual series at `|p| ≤ 1/2` -/

lemma n76_iv_prod_ge (n : ℕ) :
    2 / 3 + 1 / 3 * (1 / 4 : ℝ) ^ n ≤ ∏ k ∈ Finset.range n, (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hx : 0 < (1 / 4 : ℝ) ^ n := by positivity
    have hx1 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4) ^ n / 4 := by rw [pow_succ]; ring
    rw [e]
    have h1 : 0 ≤ 1 - (1 / 4 : ℝ) ^ n / 4 := by linarith
    nlinarith

lemma n76_iv_pochQ_ge {Q : ℂ} (hQ : ‖Q‖ ≤ 1 / 4) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 - (1 / 4 : ℝ) ^ (k + 1)) ≤ ‖pochQ Q n‖ := by
  rw [pochQ, norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have h1 := norm_sub_norm_le (1 : ℂ) (Q ^ (k + 1))
    rw [norm_one, norm_pow] at h1
    have h2 : ‖Q‖ ^ (k + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hQ _
    linarith

lemma n76_iv_norm_p_eq (τ : ℂ) : ‖n76_p τ‖ = Real.exp (-((π : ℂ) ^ 2 / τ).re) := by
  rw [n76_p, norm_exp, show -(π : ℂ) ^ 2 / τ = -((π : ℂ) ^ 2 / τ) by ring, neg_re]

lemma n76_iv_norm_p2 {τ : ℂ} (hp : ‖n76_p τ‖ ≤ 1 / 2) : ‖n76_p2 τ‖ ≤ 1 / 4 := by
  rw [← n76_iv_p_sq, norm_pow]
  calc ‖n76_p τ‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    _ = 1 / 4 := by norm_num

/-- `|t_n| = |p|^{n(n+2s+1)/2}/|(p²; p²)_n|`, with the power written as `e^{−ρx}`. -/
lemma n76_iv_norm_dt (τ : ℂ) (s n : ℕ) :
    ‖n76_dt s τ n‖ = Real.exp (-((π : ℂ) ^ 2 / τ).re * ((n : ℝ) * (n + 2 * s + 1) / 2)) /
      ‖pochQ (n76_p2 τ) n‖ := by
  rw [n76_dt, norm_div, norm_mul, norm_pow, norm_I, one_pow, one_mul,
    show -((π : ℂ) ^ 2 / τ) * ((n : ℂ) * (n + 2 * s + 1) / 2) =
      -((π : ℂ) ^ 2 / τ) * (((n : ℝ) * (n + 2 * s + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    n76_norm_exp_real, neg_re]

lemma n76_iv_dt_le {τ : ℂ} (hp : ‖n76_p τ‖ ≤ 1 / 2) (s n : ℕ) :
    ‖n76_dt s τ n‖ ≤
      3 / 2 * Real.exp (-((π : ℂ) ^ 2 / τ).re * ((n : ℝ) * (n + 2 * s + 1) / 2)) := by
  rw [n76_iv_norm_dt]
  have h1 := (n76_iv_prod_ge n).trans (n76_iv_pochQ_ge (n76_iv_norm_p2 hp) n)
  have h2 : (2 : ℝ) / 3 ≤ ‖pochQ (n76_p2 τ) n‖ := by
    have : (0 : ℝ) ≤ 1 / 3 * (1 / 4) ^ n := by positivity
    linarith
  rw [div_le_iff₀ (by linarith)]
  have := Real.exp_pos (-((π : ℂ) ^ 2 / τ).re * ((n : ℝ) * (n + 2 * s + 1) / 2))
  nlinarith

/-- The tails of the dual series: `Σ_{m≥0}|t_{m+n₀}| ≤ (12/7)e^{−ρx(n₀)}` for `n₀ + s ≥ 2`. -/
lemma n76_iv_tail {τ : ℂ} (hτ : 0 < τ.re) (hp : ‖n76_p τ‖ ≤ 1 / 2) (s n₀ : ℕ)
    (hn : 2 ≤ n₀ + s) :
    Summable (fun m ↦ ‖n76_dt s τ (m + n₀)‖) ∧
    ∑' m, ‖n76_dt s τ (m + n₀)‖ ≤
      12 / 7 * Real.exp (-((π : ℂ) ^ 2 / τ).re * ((n₀ : ℝ) * (n₀ + 2 * s + 1) / 2)) := by
  set ρ := ((π : ℂ) ^ 2 / τ).re with hρ
  have hρ0 : 0 < ρ := n76_rho_pos hτ
  set X := Real.exp (-ρ * ((n₀ : ℝ) * (n₀ + 2 * s + 1) / 2)) with hX
  have hq : Real.exp (-ρ) ^ 3 ≤ 1 / 8 := by
    rw [← n76_iv_norm_p_eq]
    calc ‖n76_p τ‖ ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hp 3
      _ = 1 / 8 := by norm_num
  have hb : ∀ m : ℕ, ‖n76_dt s τ (m + n₀)‖ ≤ 3 / 2 * X * (1 / 8) ^ m := fun m ↦ by
    refine (n76_iv_dt_le hp s (m + n₀)).trans ?_
    rw [mul_assoc]
    gcongr
    have hx : ((↑(m + n₀) : ℝ) * (↑(m + n₀) + 2 * s + 1) / 2) ≥
        (n₀ : ℝ) * (n₀ + 2 * s + 1) / 2 + 3 * m := by
      push_cast
      have : (2 : ℝ) ≤ n₀ + s := by exact_mod_cast hn
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp
      · have hm : (1 : ℝ) ≤ m := by exact_mod_cast h0
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith :
          (0 : ℝ) ≤ m + 2 * n₀ + 2 * s - 5)]
    calc Real.exp (-ρ * ((↑(m + n₀) : ℝ) * (↑(m + n₀) + 2 * s + 1) / 2))
        ≤ Real.exp (-ρ * ((n₀ : ℝ) * (n₀ + 2 * s + 1) / 2 + 3 * m)) := by
          exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hx hρ0.le])
      _ = X * (Real.exp (-ρ) ^ 3) ^ m := by
          rw [hX, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ X * (1 / 8) ^ m := by gcongr
  have hg : Summable fun m : ℕ ↦ 3 / 2 * X * (1 / 8 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable fun m ↦ ‖n76_dt s τ (m + n₀)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hg
  refine ⟨hs, (hs.tsum_le_tsum hb hg).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma n76_iv_exp_le {τ : ℂ} (hp : ‖n76_p τ‖ ≤ 1 / 2) (k : ℕ) :
    Real.exp (-((π : ℂ) ^ 2 / τ).re * k) = ‖n76_p τ‖ ^ k ∧
    Real.exp (-((π : ℂ) ^ 2 / τ).re * k) ≤ (1 / 2) ^ k := by
  have e : Real.exp (-((π : ℂ) ^ 2 / τ).re * k) = ‖n76_p τ‖ ^ k := by
    rw [n76_iv_norm_p_eq, ← Real.exp_nat_mul]; congr 1; ring
  exact ⟨e, e ▸ pow_le_pow_left₀ (norm_nonneg _) hp k⟩

/-- The parts of the dual series: a sum over a parity class, split at `k`. -/
lemma n76_iv_part {τ : ℂ} (hτ : 0 < τ.re) (s k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑' n : ℕ, if P n then n76_dt s τ n else 0) =
      ∑ n ∈ Finset.range k, (if P n then n76_dt s τ n else 0) +
        ∑' m : ℕ, if P (m + k) then n76_dt s τ (m + k) else 0 := by
  have hs : Summable fun n : ℕ ↦ if P n then n76_dt s τ n else 0 :=
    Summable.of_norm_bounded (n76_summable_dt hτ s) fun n ↦ by split_ifs <;> simp
  exact (hs.sum_add_tsum_nat_add k).symm

lemma n76_iv_part_tail {τ : ℂ} (hτ : 0 < τ.re) (hp : ‖n76_p τ‖ ≤ 1 / 2) (s k : ℕ)
    (hk : 2 ≤ k + s) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑' m : ℕ, if P (m + k) then n76_dt s τ (m + k) else 0‖ ≤
      12 / 7 * Real.exp (-((π : ℂ) ^ 2 / τ).re * ((k : ℝ) * (k + 2 * s + 1) / 2)) := by
  obtain ⟨hs, hb⟩ := n76_iv_tail hτ hp s k hk
  have hle : ∀ m : ℕ, ‖if P (m + k) then n76_dt s τ (m + k) else 0‖ ≤ ‖n76_dt s τ (m + k)‖ :=
    fun m ↦ by split_ifs <;> simp
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hs)).trans
    ((Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hs)
      hs).trans hb)

lemma n76_iv_dt_zero (s : ℕ) (τ : ℂ) : n76_dt s τ 0 = 1 := by
  simp [n76_dt, pochQ]

/-- `|e₁(p) − 1| ≤ 0.18`, `|o₁(p)| ≤ 0.69`, `|o₂(p)| ≤ 0.39` for `|p| ≤ 1/2`, and
`|e₁ − 1| ≤ (12/7)|p|³`, `|o₂| ≤ (12/7)|p|²`, `|o₁ − t₁| ≤ (12/7)|p|⁶` with `t₁ = ip/(1 − p²)`. -/
theorem n76_iv_bounds {τ : ℂ} (hτ : 0 < τ.re) (hp : ‖n76_p τ‖ ≤ 1 / 2) :
    ‖n76_e1 τ - 1‖ ≤ 0.18 ∧ ‖n76_o1 τ‖ ≤ 0.69 ∧ ‖n76_o2 τ‖ ≤ 0.39 ∧
    ‖n76_e1 τ - 1‖ ≤ 12 / 7 * ‖n76_p τ‖ ^ 3 ∧ ‖n76_o2 τ‖ ≤ 12 / 7 * ‖n76_p τ‖ ^ 2 ∧
    ‖n76_o1 τ - n76_dt 0 τ 1‖ ≤ 12 / 7 * ‖n76_p τ‖ ^ 6 := by
  set ρ := ((π : ℂ) ^ 2 / τ).re with hρ
  have hQ := n76_iv_norm_p2 hp
  have hev0 : Even 0 := ⟨0, rfl⟩
  -- the explicit terms
  have hd : ∀ (s n : ℕ) (k : ℕ), ((n : ℝ) * (n + 2 * s + 1) / 2) = k →
      ‖n76_dt s τ n‖ ≤ (1 / 2) ^ k / ∏ j ∈ Finset.range n, (1 - (1 / 4 : ℝ) ^ (j + 1)) := by
    intro s n k hk
    rw [n76_iv_norm_dt, hk]
    have h1 := n76_iv_pochQ_ge hQ n
    have h0 : 0 < ∏ j ∈ Finset.range n, (1 - (1 / 4 : ℝ) ^ (j + 1)) := by
      have := n76_iv_prod_ge n; have : (0 : ℝ) ≤ 1 / 3 * (1 / 4) ^ n := by positivity
      linarith
    exact div_le_div₀ (by positivity) (n76_iv_exp_le hp k).2 h0 h1
  have ht : ∀ (s k : ℕ) (N : ℕ), ((k : ℝ) * (k + 2 * s + 1) / 2) = N →
      12 / 7 * Real.exp (-ρ * ((k : ℝ) * (k + 2 * s + 1) / 2)) = 12 / 7 * ‖n76_p τ‖ ^ N := by
    intro s k N hN; rw [hN, (n76_iv_exp_le hp N).1]
  have hpN : ∀ N : ℕ, ‖n76_p τ‖ ^ N ≤ (1 / 2) ^ N := fun N ↦
    pow_le_pow_left₀ (norm_nonneg _) hp N
  -- e₁
  have e1s := n76_iv_part hτ 0 2 (fun n ↦ Even n)
  have e1t := n76_iv_part_tail hτ hp 0 2 (by norm_num) (fun n ↦ Even n)
  rw [ht 0 2 3 (by norm_num)] at e1t
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hev0, ite_true, n76_iv_dt_zero, Nat.not_even_one, ite_false, add_zero] at e1s
  have he1 : ‖n76_e1 τ - 1‖ ≤ 12 / 7 * ‖n76_p τ‖ ^ 3 := by
    rw [n76_e1, e1s, add_sub_cancel_left]; exact e1t
  have e1s4 := n76_iv_part hτ 0 4 (fun n ↦ Even n)
  have e1t4 := n76_iv_part_tail hτ hp 0 4 (by norm_num) (fun n ↦ Even n)
  rw [ht 0 4 10 (by norm_num)] at e1t4
  have hev2 : Even 2 := ⟨1, rfl⟩
  have hev3 : ¬ Even 3 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hev0, ite_true, n76_iv_dt_zero, Nat.not_even_one, ite_false, add_zero, hev2, hev3]
    at e1s4
  have hd2 := hd 0 2 3 (by norm_num)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hd2
  have he1' : ‖n76_e1 τ - 1‖ ≤ 0.18 := by
    rw [n76_e1, e1s4, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    have := hpN 10
    norm_num at hd2 this ⊢
    linarith
  -- o₂
  have o2s := n76_iv_part hτ 1 1 (fun n ↦ ¬ Even n)
  have o2t := n76_iv_part_tail hτ hp 1 1 (by norm_num) (fun n ↦ ¬ Even n)
  rw [ht 1 1 2 (by norm_num)] at o2t
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hev0, not_true_eq_false, ite_false] at o2s
  have ho2 : ‖n76_o2 τ‖ ≤ 12 / 7 * ‖n76_p τ‖ ^ 2 := by
    rw [n76_o2, show (fun n : ℕ ↦ if Even n then (0 : ℂ) else n76_dt 1 τ n) =
      fun n ↦ if ¬ Even n then n76_dt 1 τ n else 0 from funext fun n ↦ by split_ifs <;> rfl,
      o2s]
    exact o2t
  have o2s2 := n76_iv_part hτ 1 2 (fun n ↦ ¬ Even n)
  have o2t2 := n76_iv_part_tail hτ hp 1 2 (by norm_num) (fun n ↦ ¬ Even n)
  rw [ht 1 2 5 (by norm_num)] at o2t2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hev0, not_true_eq_false, ite_false, Nat.not_even_one, not_false_eq_true, ite_true]
    at o2s2
  have hd1 := hd 1 1 2 (by norm_num)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hd1
  have ho2' : ‖n76_o2 τ‖ ≤ 0.39 := by
    rw [n76_o2, show (fun n : ℕ ↦ if Even n then (0 : ℂ) else n76_dt 1 τ n) =
      fun n ↦ if ¬ Even n then n76_dt 1 τ n else 0 from funext fun n ↦ by split_ifs <;> rfl,
      o2s2]
    refine (norm_add_le _ _).trans ?_
    have := hpN 5
    norm_num at hd1 this
    rw [show (0.39 : ℝ) = 39 / 100 by norm_num]
    linarith
  -- o₁
  have o1s := n76_iv_part hτ 0 3 (fun n ↦ ¬ Even n)
  have o1t := n76_iv_part_tail hτ hp 0 3 (by norm_num) (fun n ↦ ¬ Even n)
  rw [ht 0 3 6 (by norm_num)] at o1t
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hev0, not_true_eq_false, ite_false, Nat.not_even_one, not_false_eq_true, ite_true,
    hev2, add_zero] at o1s
  have hO : (fun n : ℕ ↦ if Even n then (0 : ℂ) else n76_dt 0 τ n) =
      fun n ↦ if ¬ Even n then n76_dt 0 τ n else 0 := funext fun n ↦ by split_ifs <;> rfl
  have ho1 : ‖n76_o1 τ - n76_dt 0 τ 1‖ ≤ 12 / 7 * ‖n76_p τ‖ ^ 6 := by
    rw [n76_o1, hO, o1s, add_sub_cancel_left]; exact o1t
  have o1s5 := n76_iv_part hτ 0 5 (fun n ↦ ¬ Even n)
  have o1t5 := n76_iv_part_tail hτ hp 0 5 (by norm_num) (fun n ↦ ¬ Even n)
  rw [ht 0 5 15 (by norm_num)] at o1t5
  have hev4 : Even 4 := ⟨2, rfl⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hev0, not_true_eq_false, ite_false, Nat.not_even_one, not_false_eq_true, ite_true,
    hev2, hev3, hev4, add_zero] at o1s5
  have hd1' := hd 0 1 1 (by norm_num)
  have hd3 := hd 0 3 6 (by norm_num)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hd1' hd3
  have ho1' : ‖n76_o1 τ‖ ≤ 0.69 := by
    rw [n76_o1, hO, o1s5]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have := hpN 15
    norm_num at hd1' hd3 this
    rw [show (0.69 : ℝ) = 69 / 100 by norm_num]
    linarith
  exact ⟨he1', ho1', ho2', he1, ho2, ho1⟩

/-- **Corollary 92 (a)** of v227: the exact relations of `n76_C92a_exact` (for `Re τ > 0`, the
first three where `e₁(p) ≠ 0`), and for `|p| ≤ 1/2`: `|e₁(p) − 1| ≤ 0.18`, `|o₁(p)| ≤ 0.69`,
`|o₂(p)| ≤ 0.39`, and then `e₁(p) ≠ 0`.
Scope: Theorem 31 of v41 is proved here in the analytic form `n76_iv_T31`.
[formalises: v227 Corollary 92 (a)] -/
theorem n76_C92a {τ : ℂ} (hτ : 0 < τ.re) :
    type_of% (n76_C92a_exact hτ) ∧
    (‖n76_p τ‖ ≤ 1 / 2 → ‖n76_e1 τ - 1‖ ≤ 0.18 ∧ ‖n76_o1 τ‖ ≤ 0.69 ∧ ‖n76_o2 τ‖ ≤ 0.39 ∧
      n76_e1 τ ≠ 0) := by
  refine ⟨n76_C92a_exact hτ, fun hp ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := n76_iv_bounds hτ hp
  refine ⟨h1, h2, h3, fun h ↦ ?_⟩
  rw [h, zero_sub, norm_neg, norm_one] at h1
  norm_num at h1

end MockTheta.N76
