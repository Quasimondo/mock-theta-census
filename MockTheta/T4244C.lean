module

public import MockTheta.T4244
public import MockTheta.PropN45
public import QSeries.Analytic.LaurentEval
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# v244 Lemma P329 (b) over `ℂ`: absolute convergence and the identities for `|q| < 1`

The formal identities of `MockTheta.T4244` at `K = ℂ` are evaluated at `q ∈ ℂ`, `|q| < 1`, with
`QSeries.Analytic.LEv`: each side has no negative powers of `X` and its coefficient series
converges absolutely at `q`, with value the analytic sum. On the cones, `2e ≥ |r| + |s|`
(`t4_cone_two_e`), so the cone sums converge absolutely; the `q`-series have terms of size
`≤ |q|^{n(n+1)/2}2ⁿ`.
-/

@[expose] public section

open Finset Filter WithZero Function QSeries.Analytic
open scoped QTheory LaurentSeries

namespace MockTheta.T4

open Theorem31 PropN V104 V105 T2

/-! ## The cone bound -/

lemma t4_cone_two_e {c r s : ℤ} (hc : c = 1 ∨ c = 3) (h : t4_cone c r s) :
    |r| + |s| ≤ 2 * t4_e c r s := by
  have hc' : Odd c := by rcases hc with rfl | rfl <;> decide
  have h2e := t4_two_e c r s hc'
  have hb := t4_cone_bound hc h
  have hsq : (5 * (6 * s + 1)) ^ 2 < (3 * (10 * r + c)) ^ 2 := by
    rw [sq_lt_sq, abs_mul, abs_mul]; simpa using h
  rcases le_or_gt |r| 1 with hr1 | hr1
  · have h1 := abs_le.mp hr1
    have h2 : -2 ≤ s ∧ s ≤ 2 := by omega
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    rw [h2e]
    clear h2e hsq hb hr1
    interval_cases r <;> interval_cases s <;> rcases hc with rfl | rfl <;>
      revert h <;> norm_num [t4_cone]
  · rcases abs_cases r with ⟨hr, hr'⟩ | ⟨hr, hr'⟩ <;>
    rcases abs_cases s with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;> rw [hr, hs] <;> rw [hr] at hb hr1 <;>
    rcases hc with rfl | rfl <;> nlinarith

/-! ## Evaluation of the building blocks -/

lemma t4_lev_pp (Q : ℂ) (n : ℕ) : LEv ((pp : ℂ⸨X⸩) ^ n) Q (Q ^ n) (‖Q‖ ^ n) :=
  LEv.X_pow Q n

lemma t4_lev_C_pp (ε Q : ℂ) (n : ℕ) :
    LEv (HahnSeries.C ε * (pp : ℂ⸨X⸩) ^ n) Q (ε * Q ^ n) (‖ε‖ * ‖Q‖ ^ n) :=
  (LEv.C ε Q).mul (t4_lev_pp Q n)

lemma t4_lev_poch {ε Q : ℂ} (hε : ‖ε‖ ≤ 1) (hQ : ‖Q‖ < 1) (n : ℕ) :
    LEv ((HahnSeries.C ε * pp; (pp : ℂ⸨X⸩))_n) Q ((ε * Q; Q)_n) (2 ^ n) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one Q
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', pow_succ]
    refine ih.mul ?_
    have h := (LEv.one Q).sub (t4_lev_C_pp ε Q (n + 1))
    rw [mul_assoc, ← pow_succ', mul_assoc, ← pow_succ']
    refine h.mono ?_
    have : ‖ε‖ * ‖Q‖ ^ (n + 1) ≤ 1 := by
      calc ‖ε‖ * ‖Q‖ ^ (n + 1) ≤ 1 * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hQ.le
        _ = 1 := one_mul 1
    linarith

lemma t4_C_one : HahnSeries.C (1 : ℂ) * (pp : ℂ⸨X⸩) = pp := by simp

lemma t4_C_neg_one : HahnSeries.C (-1 : ℂ) * (pp : ℂ⸨X⸩) = -pp := by simp

lemma t4_C_zpow (ε : ℂ) (n : ℤ) : (HahnSeries.C ε : ℂ⸨X⸩) ^ n = HahnSeries.C (ε ^ n) :=
  (map_zpow₀ (HahnSeries.C (Γ := ℤ) (R := ℂ)) ε n).symm

lemma t4_lev_zero (Q : ℂ) {B : ℝ} (hB : 0 ≤ B) : LEv (0 : ℂ⸨X⸩) Q 0 B :=
  (by simpa using LEv.C (0 : ℂ) Q : LEv (0 : ℂ⸨X⸩) Q 0 0).mono hB

/-- `σ q^m (εq; q)_n` with `|σ| = 1`, `|ε| ≤ 1`. -/
lemma t4_lev_term {σ ε Q : ℂ} (hσ : ‖σ‖ = 1) (hε : ‖ε‖ ≤ 1) (hQ : ‖Q‖ < 1) (m n : ℕ) :
    LEv (HahnSeries.C σ * (pp : ℂ⸨X⸩) ^ m * (HahnSeries.C ε * pp; (pp : ℂ⸨X⸩))_n) Q
      (σ * Q ^ m * (ε * Q; Q)_n) (‖Q‖ ^ m * 2 ^ n) := by
  have h := (t4_lev_C_pp σ Q m).mul (t4_lev_poch hε hQ n)
  rwa [hσ, one_mul] at h

/-- The summable bound `ρ^{n(n−1)/2}2ⁿ`, `ρ = max(|q|, 1/2)`. -/
lemma t4_bound {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ m n, n.choose 2 ≤ m → ‖Q‖ ^ m * 2 ^ n ≤ B n := by
  set ρ := max ‖Q‖ (1 / 2)
  refine ⟨fun n ↦ ρ ^ n.choose 2 * 2 ^ n, summable_pow_choose_two_mul_pow (by positivity)
    (max_lt hQ (by norm_num)) 2, fun m n hm ↦ ?_⟩
  dsimp only
  gcongr
  calc ‖Q‖ ^ m ≤ ‖Q‖ ^ n.choose 2 := pow_le_pow_of_le_one (norm_nonneg _) hQ.le hm
    _ ≤ ρ ^ n.choose 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _

/-! ## Formal summability -/

lemma t4_summable_nat {K : Type*} [Field K] (f : ℕ → K⸨X⸩)
    (h : ∀ n, Valued.v (f n) ≤ exp (-(n : ℤ))) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine QSeries.Identities.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  refine (h n).trans ?_
  rw [exp_le_exp]
  omega

lemma t4_v_term {K : Type*} [Field K] (a : K⸨X⸩) (ha : Valued.v a < 1) (σ : K⸨X⸩)
    (hσ : Valued.v σ = 1) (n m : ℕ) (hm : n ≤ m) :
    Valued.v (σ * (pp : K⸨X⸩) ^ m * (a; pp)_n) ≤ exp (-(n : ℤ)) := by
  rw [map_mul, map_mul, hσ, one_mul, V104.v_pp_pow,
    QSeries.Identities.valuation_qPochhammer ha v_pp_lt_one.le, mul_one, exp_le_exp]
  omega

lemma t4_le_choose (n : ℕ) : n ≤ (n + 1).choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]
  omega

lemma t4_v_neg_pp {K : Type*} [Field K] : Valued.v (-(pp : K⸨X⸩)) < 1 := by
  rw [Valuation.map_neg]; exact v_pp_lt_one

lemma t4_v_neg_one_pow {K : Type*} [Field K] (n : ℕ) : Valued.v ((-1 : K⸨X⸩) ^ n) = 1 := by
  simp

/-! ## The analytic sides -/

/-- `θ₄(q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}`. -/
noncomputable def t4_cθ (Q : ℂ) : ℂ := ∑' n : ℤ, (-1) ^ n * Q ^ (n ^ 2)

/-- `ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n`. -/
noncomputable def t4_cψ0 (Q : ℂ) : ℂ := ∑' n : ℕ, Q ^ (n + 2).choose 2 * (-Q; Q)_n

/-- `ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n`. -/
noncomputable def t4_cψ1 (Q : ℂ) : ℂ := ∑' n : ℕ, Q ^ (n + 1).choose 2 * (-Q; Q)_n

/-- `F₁(1, 1; q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q; q)_n`. -/
noncomputable def t4_cF1 (Q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * Q ^ (n + 1).choose 2 * (Q; Q)_n

/-- `F₃(1, 1; q) = Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q; q)_{n−1}`. -/
noncomputable def t4_cF3 (Q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * Q ^ (n + 2).choose 2 * (Q; Q)_n

/-- The terms of the cone sum at `q ∈ ℂ`. -/
noncomputable def t4_cg (c : ℤ) (w : ℤ → ℂ) (Q : ℂ) (x : ℤ × ℤ) : ℂ :=
  if t4_cone c x.1 x.2 then w x.1 * (-1) ^ x.2 * Q ^ t4_e c x.1 x.2 else 0

/-- The `q`-series `Σ_n σ_n q^{m_n}(εq; q)_n` with `|σ_n| = 1`, `|ε| ≤ 1`, `m_n ≥ n(n+1)/2`:
the formal series evaluates at `q` to the analytic one, which converges absolutely. -/
lemma t4_series_lev {Q : ℂ} (hQ : ‖Q‖ < 1) (σf : ℕ → ℂ⸨X⸩) (σ : ℕ → ℂ)
    (hσf : ∀ n, σf n = HahnSeries.C (σ n)) (hσ : ∀ n, ‖σ n‖ = 1) (hvσ : ∀ n, Valued.v (σf n) = 1)
    (a : ℂ⸨X⸩) (ε εQ : ℂ) (ha : a = HahnSeries.C ε * pp) (hε : ‖ε‖ ≤ 1) (hεQ : εQ = ε * Q)
    (hva : Valued.v a < 1) (m : ℕ → ℕ) (hm : ∀ n, (n + 1).choose 2 ≤ m n) :
    ∃ B, LEv (∑' n, σf n * (pp : ℂ⸨X⸩) ^ m n * (a; pp)_n) Q
        (∑' n, σ n * Q ^ m n * (εQ; Q)_n) B ∧
      Summable fun n ↦ ‖σ n * Q ^ m n * (εQ; Q)_n‖ := by
  obtain ⟨B, hB, hBle⟩ := t4_bound hQ
  have hs : Summable fun n ↦ σf n * (pp : ℂ⸨X⸩) ^ m n * (a; pp)_n :=
    t4_summable_nat _ fun n ↦ t4_v_term a hva _ (hvσ n) n (m n)
      ((t4_le_choose n).trans (hm n))
  have hl : ∀ n, LEv (σf n * (pp : ℂ⸨X⸩) ^ m n * (a; pp)_n) Q (σ n * Q ^ m n * (εQ; Q)_n)
      (B n) := fun n ↦ by
    rw [hσf, ha, hεQ]
    refine (t4_lev_term (hσ n) hε hQ (m n) n).mono (hBle _ _ ?_)
    exact (Nat.choose_le_succ n 2).trans (hm n)
  obtain ⟨h1, -, h3⟩ := LEv.hasSum hs.hasSum hl hB
  exact ⟨_, h1, h3⟩

lemma t4_C_neg_one_zpow (n : ℤ) : (-1 : ℂ⸨X⸩) ^ n = HahnSeries.C ((-1 : ℂ) ^ n) := by
  rw [← t4_C_zpow, map_neg, map_one]

lemma t4_summable_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Summable fun n : ℤ ↦ t ^ n.natAbs :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one h0 h1)
    (by simpa using summable_geometric_of_lt_one h0 h1)

lemma t4_norm_pow_le {Q : ℂ} (hQ : ‖Q‖ < 1) {k a : ℕ} (h : a ≤ 2 * k) :
    ‖Q‖ ^ k ≤ √‖Q‖ ^ a := by
  have ht : 0 ≤ √‖Q‖ := Real.sqrt_nonneg _
  have ht1 : √‖Q‖ ≤ 1 := Real.sqrt_le_one.mpr hQ.le
  calc ‖Q‖ ^ k = √‖Q‖ ^ (2 * k) := by rw [pow_mul, Real.sq_sqrt (norm_nonneg _)]
    _ ≤ √‖Q‖ ^ a := pow_le_pow_of_le_one ht ht1 h

/-- The cone sum with weights `w(r)`, `|w(r)| ≤ 1`: the formal sum evaluates at `q` to the
analytic one, which converges absolutely. -/
lemma t4_cone_lev {Q : ℂ} (hQ : ‖Q‖ < 1) (c : ℤ) (hc : c = 1 ∨ c = 3) (wf : ℤ → ℂ⸨X⸩)
    (w : ℤ → ℂ) (hwf : ∀ r, wf r = HahnSeries.C (w r)) (hw : ∀ r, ‖w r‖ ≤ 1)
    (hvw : ∀ r, Valued.v (wf r) ≤ 1) :
    ∃ B, LEv (t4_N c wf) Q (∑' x, t4_cg c w Q x) B ∧ Summable fun x ↦ ‖t4_cg c w Q x‖ := by
  set t := √‖Q‖
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (norm_nonneg _) hQ
  have hB : Summable fun x : ℤ × ℤ ↦ t ^ x.1.natAbs * t ^ x.2.natAbs :=
    Summable.mul_of_nonneg (t4_summable_abs ht ht1) (t4_summable_abs ht ht1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hl : ∀ x : ℤ × ℤ, LEv (t4_g c wf x) Q (t4_cg c w Q x)
      (t ^ x.1.natAbs * t ^ x.2.natAbs) := by
    rintro ⟨r, s⟩
    unfold t4_g t4_cg
    dsimp only
    split_ifs with h
    · have he := t4_cone_two_e hc h
      obtain ⟨k, hk⟩ : ∃ k : ℕ, t4_e c r s = k :=
        ⟨_, (Int.toNat_of_nonneg (by have := abs_nonneg r; have := abs_nonneg s; omega)).symm⟩
      rw [hk] at he ⊢
      rw [zpow_natCast, zpow_natCast, hwf, t4_C_neg_one_zpow, ← map_mul]
      refine (t4_lev_C_pp _ Q k).mono ?_
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, ← pow_add]
      calc ‖w r‖ * ‖Q‖ ^ k ≤ 1 * ‖Q‖ ^ k := by gcongr; exact hw r
        _ ≤ t ^ (r.natAbs + s.natAbs) := by
          have h' : ((r.natAbs + s.natAbs : ℕ) : ℤ) ≤ ((2 * k : ℕ) : ℤ) := by
            push_cast [Int.natCast_natAbs]; omega
          rw [one_mul]; exact t4_norm_pow_le hQ (by exact_mod_cast h')
    · exact t4_lev_zero Q (by positivity)
  obtain ⟨h1, -, h3⟩ := LEv.hasSum (t4_summable c hc wf hvw).hasSum hl hB
  exact ⟨_, h1, h3⟩

/-- `θ₄` evaluates at `q` to `Σ_{n∈ℤ} (−1)ⁿq^{n²}`, which converges absolutely. -/
lemma t4_theta_lev {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ B, LEv (theta4 : ℂ⸨X⸩) Q (t4_cθ Q) B ∧
      Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * Q ^ (n ^ 2)‖ := by
  set t := √‖Q‖
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (norm_nonneg _) hQ
  have hl : ∀ n : ℤ, LEv ((-1 : ℂ⸨X⸩) ^ n * (pp : ℂ⸨X⸩) ^ (n ^ 2)) Q ((-1 : ℂ) ^ n * Q ^ (n ^ 2))
      (t ^ n.natAbs) := fun n ↦ by
    have hk : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]
    rw [hk, zpow_natCast, zpow_natCast, t4_C_neg_one_zpow]
    refine (t4_lev_C_pp _ Q _).mono ?_
    rw [norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact t4_norm_pow_le hQ (by nlinarith)
  obtain ⟨h1, -, h3⟩ := LEv.hasSum hasSum_gauss hl (t4_summable_abs ht ht1)
  exact ⟨_, h1, h3⟩

/-- From an evaluation of the left side of a formal cone-sum identity to the analytic identity. -/
lemma t4_ident {Q : ℂ} (hQ : ‖Q‖ < 1) {L : ℂ⸨X⸩} {c : ℤ} (hc : c = 1 ∨ c = 3)
    {wf : ℤ → ℂ⸨X⸩} {w : ℤ → ℂ} (hwf : ∀ r, wf r = HahnSeries.C (w r)) (hw : ∀ r, ‖w r‖ ≤ 1)
    (hvw : ∀ r, Valued.v (wf r) ≤ 1) (hLR : L = t4_N c wf) {v : ℂ} {B : ℝ} (hL : LEv L Q v B) :
    HasSum (t4_cg c w Q) v ∧ Summable fun x ↦ ‖t4_cg c w Q x‖ := by
  obtain ⟨B', hR, hs⟩ := t4_cone_lev hQ c hc wf w hwf hw hvw
  rw [hLR] at hL
  rw [hL.unique hR]
  exact ⟨hs.of_norm.hasSum, hs⟩

lemma t4_sign_w (a b : ℤ) :
    (∀ r : ℤ, (((a * r + b).sign : ℤ) : ℂ⸨X⸩) = HahnSeries.C (((a * r + b).sign : ℤ) : ℂ)) ∧
      (∀ r : ℤ, ‖(((a * r + b).sign : ℤ) : ℂ)‖ ≤ 1) :=
  ⟨fun r ↦ (map_intCast (HahnSeries.C (Γ := ℤ) (R := ℂ)) _).symm, fun r ↦ by
    rcases Int.sign_trichotomy (a * r + b) with h | h | h <;> simp [h]⟩

lemma t4_negpow_w :
    (∀ r : ℤ, (-1 : ℂ⸨X⸩) ^ r = HahnSeries.C ((-1 : ℂ) ^ r)) ∧ (∀ r : ℤ, ‖(-1 : ℂ) ^ r‖ ≤ 1) ∧
      ∀ r : ℤ, Valued.v ((-1 : ℂ⸨X⸩) ^ r) ≤ 1 :=
  ⟨t4_C_neg_one_zpow, fun r ↦ by simp, fun r ↦ by simp⟩

/-- **Lemma P329 (b) over `ℂ`.** For `q ∈ ℂ`, `|q| < 1`, the four cone sums converge absolutely
and
`θ₄ψ₀ = Σ_{3|10r+1| > 5|6s+1|} sgn(10r + 1)(−1)^s q^{(5r² + r − 3s² − s)/2}`,
`θ₄ψ₁ = Σ_{3|10r+3| > 5|6s+1|} sgn(10r + 3)(−1)^s q^{(5r² + 3r − 3s² − s)/2}`,
`−F₃(1, 1; q) = Σ_{3|10r+1| > 5|6s+1|} (−1)^{r+s} q^{(5r² + r − 3s² − s)/2}`,
`F₁(1, 1; q) = Σ_{3|10r+3| > 5|6s+1|} (−1)^{r+s} q^{(5r² + 3r − 3s² − s)/2}`,
with `θ₄(q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}`; the series of `θ₄`, `ψ₀`, `ψ₁`, `F₁`, `F₃` converge
absolutely too. -/
theorem t4_P329_b_complex {Q : ℂ} (hQ : ‖Q‖ < 1) :
    (HasSum (t4_cg 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : ℂ)) Q) (t4_cθ Q * t4_cψ0 Q) ∧
      Summable fun x ↦ ‖t4_cg 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : ℂ)) Q x‖) ∧
    (HasSum (t4_cg 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : ℂ)) Q) (t4_cθ Q * t4_cψ1 Q) ∧
      Summable fun x ↦ ‖t4_cg 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : ℂ)) Q x‖) ∧
    (HasSum (t4_cg 1 (fun r ↦ (-1) ^ r) Q) (-t4_cF3 Q) ∧
      Summable fun x ↦ ‖t4_cg 1 (fun r ↦ (-1) ^ r) Q x‖) ∧
    (HasSum (t4_cg 3 (fun r ↦ (-1) ^ r) Q) (t4_cF1 Q) ∧
      Summable fun x ↦ ‖t4_cg 3 (fun r ↦ (-1) ^ r) Q x‖) ∧
    ((Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * Q ^ (n ^ 2)‖) ∧
      (Summable fun n : ℕ ↦ ‖Q ^ (n + 2).choose 2 * (-Q; Q)_n‖) ∧
      (Summable fun n : ℕ ↦ ‖Q ^ (n + 1).choose 2 * (-Q; Q)_n‖) ∧
      (Summable fun n : ℕ ↦ ‖(-1) ^ (n + 1) * Q ^ (n + 2).choose 2 * (Q; Q)_n‖) ∧
      (Summable fun n : ℕ ↦ ‖(-1) ^ n * Q ^ (n + 1).choose 2 * (Q; Q)_n‖)) := by
  obtain ⟨h0, h1, h3, h4⟩ := lemmaP329_b (K := ℂ)
  obtain ⟨Bθ, hθ, sθ⟩ := t4_theta_lev hQ
  have hσ1 : ∀ n : ℕ, (1 : ℂ⸨X⸩) = HahnSeries.C (1 : ℂ) := fun _ ↦ (map_one _).symm
  have hσs : ∀ n : ℕ, (-1 : ℂ⸨X⸩) ^ n = HahnSeries.C ((-1 : ℂ) ^ n) := fun n ↦ by
    rw [map_pow, map_neg, map_one]
  have hσs' : ∀ n : ℕ, (-1 : ℂ⸨X⸩) ^ (n + 1) = HahnSeries.C ((-1 : ℂ) ^ (n + 1)) :=
    fun n ↦ hσs (n + 1)
  have hn1 : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n ↦ by simp
  obtain ⟨Bψ0, hψ0, sψ0⟩ := t4_series_lev hQ (fun _ ↦ 1) (fun _ ↦ 1) hσ1 (fun _ ↦ by simp)
    (fun _ ↦ by simp) (-pp) (-1) (-Q) t4_C_neg_one.symm (by simp) (by ring) t4_v_neg_pp
    (fun n ↦ (n + 2).choose 2) (fun n ↦ Nat.choose_le_choose 2 (by omega))
  obtain ⟨Bψ1, hψ1, sψ1⟩ := t4_series_lev hQ (fun _ ↦ 1) (fun _ ↦ 1) hσ1 (fun _ ↦ by simp)
    (fun _ ↦ by simp) (-pp) (-1) (-Q) t4_C_neg_one.symm (by simp) (by ring) t4_v_neg_pp
    (fun n ↦ (n + 1).choose 2) (fun n ↦ le_rfl)
  obtain ⟨BF3, hF3, sF3⟩ := t4_series_lev hQ (fun n ↦ (-1) ^ (n + 1)) (fun n ↦ (-1) ^ (n + 1))
    hσs' (fun n ↦ hn1 _) (fun _ ↦ by simp) pp 1 Q t4_C_one.symm (by simp) (by ring)
    v_pp_lt_one (fun n ↦ (n + 2).choose 2) (fun n ↦ Nat.choose_le_choose 2 (by omega))
  obtain ⟨BF1, hF1, sF1⟩ := t4_series_lev hQ (fun n ↦ (-1) ^ n) (fun n ↦ (-1) ^ n)
    hσs hn1 (fun _ ↦ by simp) pp 1 Q t4_C_one.symm (by simp) (by ring)
    v_pp_lt_one (fun n ↦ (n + 1).choose 2) (fun n ↦ le_rfl)
  simp only [one_mul] at hψ0 hψ1 sψ0 sψ1
  refine ⟨t4_ident hQ (c := 1) (Or.inl rfl) (t4_sign_w 10 1).1 (t4_sign_w 10 1).2
      (fun r ↦ t4_v_sign _) h0 (hθ.mul hψ0),
    t4_ident hQ (c := 3) (Or.inr rfl) (t4_sign_w 10 3).1 (t4_sign_w 10 3).2
      (fun r ↦ t4_v_sign _) h1 (hθ.mul hψ1),
    t4_ident hQ (c := 1) (Or.inl rfl) t4_negpow_w.1 t4_negpow_w.2.1 t4_negpow_w.2.2 h3 hF3.neg,
    t4_ident hQ (c := 3) (Or.inr rfl) t4_negpow_w.1 t4_negpow_w.2.1 t4_negpow_w.2.2 h4 hF1,
    sθ, sψ0, sψ1, sF3, sF1⟩

/-- **Lemma P329 (b)** (v244), with the convergence clause: the four Hecke–Rogers identities
`θ₄ψ₀ = Σ_{3|10r+1| > 5|6s+1|} sgn(10r + 1)(−1)^s q^{(5r² + r − 3s² − s)/2}`,
`θ₄ψ₁ = Σ_{3|10r+3| > 5|6s+1|} sgn(10r + 3)(−1)^s q^{(5r² + 3r − 3s² − s)/2}`,
`−F₃(1, 1; q) = Σ_{3|10r+1| > 5|6s+1|} (−1)^{r+s} q^{(5r² + r − 3s² − s)/2}`,
`F₁(1, 1; q) = Σ_{3|10r+3| > 5|6s+1|} (−1)^{r+s} q^{(5r² + 3r − 3s² − s)/2}`
hold as formal series (in `K⸨X⸩` for every field `K`, `lemmaP329_b`), and for every `q ∈ ℂ` with
`|q| < 1` the cone sums converge absolutely and the identities hold for the values
(`t4_P329_b_complex`).

Scope: the formal identities in `K⸨X⸩`, `q = X` (for `K = ℚ` their coefficients are those of the
identities in `ℤ[[q]]`), with `θ₄ = (q; q)∞/(−q; q)∞` (`PropN.theta4`, equal to
`Σ (−1)ⁿq^{n²}` by `PropN.hasSum_gauss`); over `ℂ` with `θ₄(q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}`; cone sums
as sums over `ℤ × ℤ` of the terms `t4_g`, `t4_cg` (zero off the cone); `(−1)^{r+s}` as
`(−1)^r(−1)^s`. The values are obtained from the formal identities at `K = ℂ` by evaluating both
sides (`QSeries.Analytic.LEv`), with `2e ≥ |r| + |s|` on the cones (`t4_cone_two_e`). Nothing of
the statement is omitted.

[formalises: v244 Lemma P329 (b)] -/
theorem lemmaP329_b_full (K : Type*) [Field K] :
    (theta4 * t4_ψ0 (K := K) = t4_N 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : K⸨X⸩)) ∧
      theta4 * t4_ψ1 (K := K) = t4_N 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : K⸨X⸩)) ∧
      -t4_F3 (K := K) = t4_N 1 (fun r ↦ (-1) ^ r) ∧
      t4_F1 (K := K) = t4_N 3 (fun r ↦ (-1) ^ r)) ∧
    ∀ Q : ℂ, ‖Q‖ < 1 →
      (HasSum (t4_cg 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : ℂ)) Q) (t4_cθ Q * t4_cψ0 Q) ∧
        Summable fun x ↦ ‖t4_cg 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : ℂ)) Q x‖) ∧
      (HasSum (t4_cg 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : ℂ)) Q) (t4_cθ Q * t4_cψ1 Q) ∧
        Summable fun x ↦ ‖t4_cg 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : ℂ)) Q x‖) ∧
      (HasSum (t4_cg 1 (fun r ↦ (-1) ^ r) Q) (-t4_cF3 Q) ∧
        Summable fun x ↦ ‖t4_cg 1 (fun r ↦ (-1) ^ r) Q x‖) ∧
      (HasSum (t4_cg 3 (fun r ↦ (-1) ^ r) Q) (t4_cF1 Q) ∧
        Summable fun x ↦ ‖t4_cg 3 (fun r ↦ (-1) ^ r) Q x‖) :=
  ⟨lemmaP329_b, fun _ hQ ↦ by
    obtain ⟨a, b, c, d, -⟩ := t4_P329_b_complex hQ
    exact ⟨a, b, c, d⟩⟩

/-- **Lemma P329** (v244): (a) `(α^{(1)}, 1)` is a Bailey pair relative to `a = q` and
`(α^{(0)}, 𝟏_{n≥1})` one relative to `a = 1`; (b) the four Hecke–Rogers identities for
`θ₄ψ₀`, `θ₄ψ₁`, `−F₃(1, 1; q)`, `F₁(1, 1; q)`, formally and, with absolute convergence of the
cone sums, for `q ∈ ℂ`, `|q| < 1` (`lemmaP329_b_full`).

Scope: (a) as `T2.lemmaP329_a` at `q = X` in `K⸨X⸩`; (b) as `lemmaP329_b_full` (formal
identities in `K⸨X⸩` for every field `K`, and the identities with absolutely convergent cone sums
over `ℂ` for `|q| < 1`, `θ₄(q) = Σ (−1)ⁿq^{n²}`).

[formalises: v244 Lemma P329] -/
theorem lemmaP329_full (K : Type*) [Field K] :
    (Bailey.IsBaileyPair pp pp (t2_α1 (pp : K⸨X⸩)) (fun _ ↦ 1) ∧
      Bailey.IsBaileyPair 1 pp (t2_α0 (pp : K⸨X⸩)) (fun n ↦ if n = 0 then 0 else 1)) ∧
    ((theta4 * t4_ψ0 (K := K) = t4_N 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : K⸨X⸩)) ∧
      theta4 * t4_ψ1 (K := K) = t4_N 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : K⸨X⸩)) ∧
      -t4_F3 (K := K) = t4_N 1 (fun r ↦ (-1) ^ r) ∧
      t4_F1 (K := K) = t4_N 3 (fun r ↦ (-1) ^ r)) ∧
    ∀ Q : ℂ, ‖Q‖ < 1 →
      (HasSum (t4_cg 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : ℂ)) Q) (t4_cθ Q * t4_cψ0 Q) ∧
        Summable fun x ↦ ‖t4_cg 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : ℂ)) Q x‖) ∧
      (HasSum (t4_cg 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : ℂ)) Q) (t4_cθ Q * t4_cψ1 Q) ∧
        Summable fun x ↦ ‖t4_cg 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : ℂ)) Q x‖) ∧
      (HasSum (t4_cg 1 (fun r ↦ (-1) ^ r) Q) (-t4_cF3 Q) ∧
        Summable fun x ↦ ‖t4_cg 1 (fun r ↦ (-1) ^ r) Q x‖) ∧
      (HasSum (t4_cg 3 (fun r ↦ (-1) ^ r) Q) (t4_cF1 Q) ∧
        Summable fun x ↦ ‖t4_cg 3 (fun r ↦ (-1) ^ r) Q x‖)) :=
  ⟨T2.lemmaP329_a Lovejoy.gen_pp, lemmaP329_b_full K⟩

end MockTheta.T4

end
