module

public import MockTheta.N73BCorJ
public import MockTheta.N14AppellLerch
public import QSeries.Modular.RogersRamanujanVector
public import QSeries.AppellLerch.PsiProduct
public import QSeries.Analytic.GaussHalfSum
import Mathlib.Tactic

/-!
# v71 Theorem 62: the second parts of (c) and (d)

* `n73b_frakm_pos_lt_one`: `0 < 𝔪(q) < 1` for `0 < q < 1`, from Gauss's
  `(−q;q)²∞(q;q)∞ = ψ(q) = Σ q^{n(n+1)/2}` and (m2) of v64:
  `4ψ(q)𝔪(q) = 1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)`;
* `n73b_om_neg_bound`: `0 < ω(−e^{−ε}) ≤ 1 + (π/(8ε))^{1/2}`: the terms are positive and at most
  `e^{−2εn²}`;
* `n73b_theorem62_cd`: both together.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N14

lemma n73b_t62_tri_le (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · nlinarith

/-- `0 < 𝔪(q) < 1` for real `0 < q < 1` (Theorem 62 (c), second part, of v71). -/
theorem n73b_frakm_pos_lt_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ m : ℝ, n14_frakm (x : ℂ) = m ∧ 0 < m ∧ m < 1 := by
  set A : ℕ → ℝ := fun n ↦ x ^ ((n + 1) * (n + 2) / 2) / (1 + x ^ (n + 1)) with hA
  set b : ℕ → ℝ := fun n ↦ x ^ ((n + 1) * (n + 1 + 1) / 2) with hb
  set B : ℝ := 1 + 4 * ∑' n : ℕ, A n with hBdef
  set P : ℝ := ∑' n : ℕ, x ^ (n * (n + 1) / 2) with hPdef
  have hx : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hsP : Summable (fun n : ℕ ↦ x ^ (n * (n + 1) / 2)) :=
    Summable.of_nonneg_of_le (fun n ↦ pow_nonneg h0.le _)
      (fun n ↦ pow_le_pow_of_le_one h0.le h1.le (n73b_t62_tri_le n))
      (summable_geometric_of_lt_one h0.le h1)
  have hsb : Summable b := (summable_nat_add_iff 1).2 hsP
  have hAb : ∀ n, A n ≤ b n := fun n ↦
    div_le_self (pow_nonneg h0.le _) (by linarith [pow_nonneg h0.le (n + 1)])
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ div_nonneg (pow_nonneg h0.le _) (by positivity)
  have hsA : Summable A := Summable.of_nonneg_of_le hA0 hAb hsb
  have hP1 : P = 1 + ∑' n : ℕ, b n := by rw [hPdef, hsP.tsum_eq_zero_add]; simp [hb]
  have hBc : (1 + 4 * ∑' n : ℕ, (x : ℂ) ^ ((n + 1) * (n + 2) / 2) / (1 + (x : ℂ) ^ (n + 1))) =
      (B : ℂ) := by
    simp only [hBdef, hA, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hPc : ramPsi (x : ℂ) = (P : ℂ) := by
    rw [ramPsi, ← QSeries.AppellLerch.tsum_psi_eq_qPochhammerInf_div two_ne_zero hx]
    simp only [hPdef, Complex.ofReal_tsum, Complex.ofReal_pow]
  have hm : n14_frakm (x : ℂ) = (B : ℂ) / (4 * (P : ℂ)) := by
    rw [n14_frakm_eq hx0 hx, hBc, ← hPc, ramPsi_eq hx]; ring
  have hsum0 : 0 ≤ ∑' n : ℕ, A n := tsum_nonneg hA0
  have hsumb : ∑' n : ℕ, A n ≤ ∑' n : ℕ, b n := hsA.tsum_le_tsum hAb hsb
  have hP0 : 1 ≤ P := by rw [hP1]; linarith
  refine ⟨B / (4 * P), by rw [hm]; push_cast; ring, by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- `0 < ω(−e^{−ε}) ≤ 1 + (π/(8ε))^{1/2}` for `ε > 0` (Theorem 62 (d), second part, of v71). -/
theorem n73b_om_neg_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, n73b_om (-(Real.exp (-ε) : ℂ)) = w ∧ 0 < w ∧ w ≤ 1 + √(π / (8 * ε)) := by
  set p := Real.exp (-ε) with hpdef
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set t : ℕ → ℝ := fun n ↦ p ^ (2 * n * (n + 1)) / qPochhammer (-p) (p ^ 2) (n + 1) ^ 2 with ht
  have hQ : ∀ k, 1 ≤ qPochhammer (-p) (p ^ 2) k := by
    intro k
    calc (1 : ℝ) = ∏ i ∈ Finset.range k, (1 : ℝ) := by simp
      _ ≤ _ := by
        rw [qPochhammer]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ ?_
        have := mul_nonneg hp0.le (pow_nonneg (sq_nonneg p) i)
        linarith
  have htc : ∀ n : ℕ, (-(p : ℂ)) ^ (2 * n * (n + 1)) /
      qPochhammer (-(p : ℂ)) ((-(p : ℂ)) ^ 2) (n + 1) ^ 2 = (t n : ℂ) := by
    intro n
    rw [Even.neg_pow ⟨n * (n + 1), by ring⟩, neg_sq]
    simp only [ht, qPochhammer]
    push_cast; rfl
  have htpos : ∀ n, 0 < t n := fun n ↦ div_pos (pow_pos hp0 _)
    (pow_pos (lt_of_lt_of_le one_pos (hQ _)) _)
  have hle : ∀ n : ℕ, t n ≤ Real.exp (-(2 * ε) * n ^ 2) := by
    intro n
    refine (div_le_self (pow_nonneg hp0.le _) (one_le_pow₀ (hQ _))).trans ?_
    refine (pow_le_pow_of_le_one hp0.le hp1 (show 2 * n ^ 2 ≤ 2 * n * (n + 1) by nlinarith)).trans
      (le_of_eq ?_)
    rw [hpdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨hsG, hG⟩ :=
    QSeries.Analytic.tsum_exp_neg_mul_sq_le_sharp (a := 2 * ε) (by positivity)
  have hs : Summable t := Summable.of_nonneg_of_le (fun n ↦ (htpos n).le) hle hsG
  have hsq : √(π / (8 * ε)) = √(π / (2 * ε)) / 2 := by
    rw [show π / (8 * ε) = π / (2 * ε) / 2 ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  refine ⟨∑' n, t n, ?_, hs.tsum_pos (fun n ↦ (htpos n).le) 0 (htpos 0), ?_⟩
  · rw [n73b_om, Complex.ofReal_tsum]
    exact tsum_congr htc
  · rw [hsq]
    exact (hs.tsum_le_tsum hle hsG).trans hG

/-- **Theorem 62 (c) and (d), second parts** of v71: `0 < 𝔪(q) < 1` for `0 < q < 1`, and
`0 < ω(−e^{−ε}) ≤ 1 + (π/(8ε))^{1/2}` for `ε > 0`.

Scope: `𝔪 = n14_frakm`, `ω = n73b_om`; the values are real numbers (the statements give a real
`m` resp. `w` equal to the value). The first parts of (c), (d) and parts (a), (b), (e), (f) are
not covered (they need the maxima `Φ*` of Lemma P34 for the dilogarithm densities, and Theorem 51
with Lemma P35 at `u = iε/π`).
[formalises: v71 Theorem 62 (second parts of c and d)] -/
theorem n73b_theorem62_cd :
    (∀ x : ℝ, 0 < x → x < 1 → ∃ m : ℝ, n14_frakm (x : ℂ) = m ∧ 0 < m ∧ m < 1) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ w : ℝ, n73b_om (-(Real.exp (-ε) : ℂ)) = w ∧ 0 < w ∧ w ≤ 1 + √(π / (8 * ε)) :=
  ⟨fun _ h0 h1 ↦ n73b_frakm_pos_lt_one h0 h1, fun _ hε ↦ n73b_om_neg_bound hε⟩

end MockTheta.N73
