module

public import MockTheta.N77AG1C97b
public import MockTheta.N76MP298
public import MockTheta.N76FCor95
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v232 Corollary 97 (c): the tail of `M(n)`, and Theorem 243 and Corollary 97 (b) with `M(n)`

* `n77_ag1_bess_le2`: `|𝔅_j(A₀, n)| ≤ A₀^{j+1}e^{A₀n/(j+2)}/(j + 1)!` (term by term,
  `(j + 1)!(j + 2)ᵐ ≤ (m + j + 1)!`);
* `n77_ag1_tail`: `|M(n) − M_J(n)| ≤ C(A₀/1.95)^J e^{A₀n/(J+2)}` (Theorem 240 (c) of v230);
* `n77_ag1_logq`: `2A₀ + ½log(A₀/1.95) ≤ 0.3` (the text: `0.29991`);
* `n77_ag1_C97c`: `|M(n) − M_{J(n)}(n)| ≤ Ce^{0.3√n}`, and Theorem 243 and Corollary 97 (b) with
  `M(n)` in the place of `M_{J(n)}(n)` (`e^{0.3√n} ≤ 750n^{−5/4}e^{√(Vn)/2}`).
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V190 MockTheta.V210 MockTheta.Z7 MockTheta.N71 MockTheta.N76

/-- The terms of `𝔅_j(A₀, n)`: at most `A₀^{j+1}/(j + 1)!·(A₀n/(j + 2))ᵐ/m!`. -/
lemma n77_ag1_bess_term {n : ℝ} (hn : 0 ≤ n) (j m : ℕ) :
    ‖(A0 : ℂ) ^ (m + j + 1) * (n : ℂ) ^ m / ((m.factorial : ℂ) * ((m + j + 1).factorial : ℂ))‖ ≤
      A0 ^ (j + 1) / (j + 1).factorial * ((A0 * n / (j + 2)) ^ m / m.factorial) := by
  have hA := n76_A0_pos
  have hfm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hfj : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast (j + 1).factorial_pos
  have hdvd : ((j + 1).factorial : ℝ) * (j + 2 : ℝ) ^ m ≤ (m + j + 1).factorial := by
    have h := Nat.factorial_mul_pow_le_factorial (m := j + 1) (n := m)
    rw [show j + 1 + m = m + j + 1 by ring] at h
    exact_mod_cast h
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_natCast, Complex.norm_natCast, Real.norm_of_nonneg hA.le,
    Real.norm_of_nonneg hn]
  calc A0 ^ (m + j + 1) * n ^ m / (m.factorial * (m + j + 1).factorial)
      ≤ A0 ^ (m + j + 1) * n ^ m / (m.factorial * ((j + 1).factorial * (j + 2 : ℝ) ^ m)) := by
        gcongr
    _ = _ := by
        rw [div_pow, mul_pow, show m + j + 1 = m + (j + 1) by ring, pow_add]; field_simp

/-- `|𝔅_j(A₀, n)| ≤ A₀^{j+1}e^{A₀n/(j+2)}/(j + 1)!` for `n ≥ 0`. -/
lemma n77_ag1_bess_le2 {n : ℝ} (hn : 0 ≤ n) (j : ℕ) :
    ‖z7_bess A0 n j‖ ≤ A0 ^ (j + 1) / (j + 1).factorial * Real.exp (A0 * n / (j + 2)) := by
  rw [z7_bess]
  refine (norm_tsum_le_tsum_norm (n76_bess_summable hn j)).trans ?_
  have hs := (Real.summable_pow_div_factorial (A0 * n / (j + 2))).mul_left
    (A0 ^ (j + 1) / (j + 1).factorial)
  refine ((n76_bess_summable hn j).tsum_le_tsum (n77_ag1_bess_term hn j) hs).trans (le_of_eq ?_)
  rw [tsum_mul_left, (n76_hasSum_rexp _).tsum_eq]

/-- **The tail**: `|M(n) − M_J(n)| ≤ C(A₀/1.95)^J e^{A₀n/(J+2)}` for `n ≥ 0`. -/
lemma n77_ag1_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 ≤ n → ∀ J : ℕ,
    ‖n76_fM n - MJn J n‖ ≤ C * (A0 / n76_fR) ^ J * Real.exp (A0 * n / (J + 2)) := by
  obtain ⟨K, hK⟩ := n76_thm240_full.2.2
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0).1; simpa using this
  have hA := n76_A0_pos
  have hR := n76_fR_pos
  set q := A0 / n76_fR
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by have := n76_A0R; simp only [q]; linarith
  set s := √(2 / √5)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨s * (2 * K * A0), by positivity, fun n hn J ↦ ?_⟩
  set E := Real.exp (A0 * n / (J + 2))
  have hterm : ∀ j, J ≤ j → ‖aP j * z7_bess A0 n j‖ ≤ K * A0 * E * q ^ j := fun j hj ↦ by
    rw [norm_mul]
    have hf : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast (j + 1).factorial_pos
    have hfj : (j.factorial : ℝ) / (j + 1).factorial ≤ 1 := by
      rw [div_le_one hf]; exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    have hE : Real.exp (A0 * n / (j + 2)) ≤ E := by
      apply Real.exp_le_exp.2
      have hJj : (J : ℝ) ≤ j := by exact_mod_cast hj
      have : (J : ℝ) + 2 ≤ j + 2 := by linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
    calc ‖aP j‖ * ‖z7_bess A0 n j‖
        ≤ (K * j.factorial * n76_fR⁻¹ ^ j) *
            (A0 ^ (j + 1) / (j + 1).factorial * Real.exp (A0 * n / (j + 2))) :=
          mul_le_mul (hK j).1 (n77_ag1_bess_le2 hn j) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hK j).1)
      _ ≤ (K * j.factorial * n76_fR⁻¹ ^ j) * (A0 ^ (j + 1) / (j + 1).factorial * E) := by
          gcongr
      _ = K * A0 * E * q ^ j * (j.factorial / (j + 1).factorial) := by
          simp only [q]; rw [div_pow, pow_succ, inv_pow]; field_simp
      _ ≤ K * A0 * E * q ^ j * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨hsum, -⟩ := (n76_cor95_full.1.choose_spec n hn)
  have hMJ : MJn J n = ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, aP j * z7_bess A0 n j := by
    rw [MJn]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [z7_Bj_eq_bess]
  rw [n76_fM, hMJ, ← mul_sub, ← hsum.of_norm.sum_add_tsum_nat_add J, add_sub_cancel_left,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsJ : Summable fun j ↦ ‖aP (j + J) * z7_bess A0 n (j + J)‖ :=
    (summable_nat_add_iff J).2 hsum
  have h1 : ‖∑' j, aP (j + J) * z7_bess A0 n (j + J)‖ ≤ K * A0 * E * q ^ J * 2 := by
    refine (norm_tsum_le_tsum_norm hsJ).trans ?_
    have hg : Summable fun j : ℕ ↦ K * A0 * E * q ^ J * q ^ j :=
      (summable_geometric_of_lt_one hq0 (by linarith)).mul_left _
    refine (hsJ.tsum_le_tsum (fun j ↦ (hterm (j + J) (by omega)).trans
      (le_of_eq (by ring))) hg).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
    have h2 : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have : 0 ≤ E := (Real.exp_pos _).le
    gcongr
  calc s * ‖∑' j, aP (j + J) * z7_bess A0 n (j + J)‖ ≤ s * (K * A0 * E * q ^ J * 2) := by gcongr
    _ = _ := by ring

/-- `2A₀ + ½log(A₀/1.95) ≤ 0.3`, i.e. `log(A₀/1.95) ≤ 0.6 − 4A₀`. -/
lemma n77_ag1_logq : Real.log (A0 / n76_fR) ≤ 0.6 - 4 * A0 := by
  have hA := n76_A0_pos
  have hπ := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have hA1 : A0 ≤ 0.4934804 := by unfold A0; nlinarith
  have hA2 : 4 * A0 - 0.6 ≤ 1 + 0.3739214 := by unfold A0; nlinarith
  rw [Real.log_le_iff_le_exp (by unfold n76_fR; positivity)]
  have hT : Real.exp 0.3739214 ≤ ∑ m ∈ Finset.range 8, (0.3739214 : ℝ) ^ m / m.factorial +
      (0.3739214 : ℝ) ^ 8 * (8 + 1) / ((8 : ℕ).factorial * 8) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hT
  have he := Real.exp_one_lt_d9
  have hE : Real.exp (4 * A0 - 0.6) ≤ 2.7182818286 * 1.45343 := by
    calc Real.exp (4 * A0 - 0.6) ≤ Real.exp (1 + 0.3739214) := Real.exp_le_exp.2 hA2
      _ = Real.exp 1 * Real.exp 0.3739214 := Real.exp_add _ _
      _ ≤ 2.7182818286 * 1.45343 :=
          mul_le_mul he.le (by linarith) (Real.exp_pos _).le (by norm_num)
  have h1 : A0 * Real.exp (4 * A0 - 0.6) ≤ n76_fR := by
    unfold n76_fR
    calc A0 * Real.exp (4 * A0 - 0.6) ≤ 0.4934804 * (2.7182818286 * 1.45343) := by
          gcongr
      _ ≤ 1.95 := by norm_num
  have h2 : Real.exp (0.6 - 4 * A0) * Real.exp (4 * A0 - 0.6) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_le_iff₀ (by unfold n76_fR; norm_num)]
  have h3 : 0 < Real.exp (4 * A0 - 0.6) := Real.exp_pos _
  nlinarith [Real.exp_pos (0.6 - 4 * A0)]

/-- `|M(n) − M_{J(n)}(n)| ≤ Ce^{0.3√n}` for `n ≥ 1`. -/
lemma n77_ag1_tail_J : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ‖n76_fM n - MJn (n71_f_J n) n‖ ≤ C * Real.exp (0.3 * √(n : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := n77_ag1_tail
  have hA := n76_A0_pos
  have hR := n76_fR_pos
  set q := A0 / n76_fR
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by have := n76_A0R; simp only [q]; linarith
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  refine ⟨C / q, fun n hn ↦ ?_⟩
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x := √(n : ℝ)
  have hx : 0 < x := Real.sqrt_pos.2 h0
  have hxx : x * x = n := Real.mul_self_sqrt h0.le
  set J := n71_f_J n
  have hJ1 : x / 2 - 1 ≤ J := by
    have := Nat.lt_floor_add_one (x / 2)
    have hJ : (J : ℝ) = (⌊x / 2⌋₊ : ℝ) := rfl
    linarith
  -- `e^{A₀n/(J+2)} ≤ e^{2A₀x}`
  have hE : Real.exp (A0 * n / (J + 2)) ≤ Real.exp (2 * A0 * x) := by
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by positivity)]
    rw [← hxx]
    have := mul_le_mul_of_nonneg_left (show x ≤ 2 * ((J : ℝ) + 2) by linarith)
      (by positivity : 0 ≤ A0 * x)
    linarith
  -- `q^J ≤ e^{(x/2)log q}/q`
  have hqJ : q ^ J ≤ Real.exp (x / 2 * Real.log q) / q := by
    rw [le_div_iff₀ hq0, ← Real.rpow_natCast, ← Real.exp_log hq0, ← Real.exp_mul,
      Real.exp_log hq0]
    calc Real.exp (Real.log q * J) * q = Real.exp (Real.log q * J + Real.log q) := by
          rw [Real.exp_add, Real.exp_log hq0]
      _ ≤ Real.exp (x / 2 * Real.log q) := by
          apply Real.exp_le_exp.2; nlinarith
  have hl := n77_ag1_logq
  have hsum : 2 * A0 * x + x / 2 * Real.log q ≤ 0.3 * x := by nlinarith
  calc ‖n76_fM n - MJn J n‖ ≤ C * q ^ J * Real.exp (A0 * n / (J + 2)) := hC n h0.le J
    _ ≤ C * (Real.exp (x / 2 * Real.log q) / q) * Real.exp (2 * A0 * x) := by gcongr
    _ = C / q * Real.exp (2 * A0 * x + x / 2 * Real.log q) := by
        rw [Real.exp_add]; field_simp
    _ ≤ C / q * Real.exp (0.3 * x) := by gcongr

/-- `e^{0.3√n} ≤ 750n^{−5/4}e^{√(Vn)/2}` for `n ≥ 1`. -/
lemma n77_ag1_absorb3 {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (0.3 * √(n : ℝ)) ≤ 750 * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x := √(n : ℝ)
  have hx1 : 1 ≤ x := Real.one_le_sqrt.2 h1
  have hw : x / 2 ≤ N44.n44_wn n := by
    simp only [N44.n44_wn, x]
    rw [Real.sqrt_mul (by have := Vcl_ge; linarith)]
    have : 1 ≤ √Vcl := Real.one_le_sqrt.2 Vcl_ge
    have : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hp : (n : ℝ) ^ (5 / 4 : ℝ) ≤ x ^ 3 := by
    calc (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = x ^ 3 := by
          rw [show (3 / 2 : ℝ) = 1 / 2 * 3 by norm_num, Real.rpow_mul h0.le,
            ← Real.sqrt_eq_rpow]; norm_cast
  have he : x ^ 3 ≤ 750 * Real.exp (0.2 * x) := by
    have := Real.pow_div_factorial_le_exp (x := 0.2 * x) (by positivity) 3
    norm_num [Nat.factorial] at this
    nlinarith
  have hn54 : (n : ℝ) ^ (-(5 / 4 : ℝ)) * (n : ℝ) ^ (5 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add h0]; norm_num
  have hpos : 0 < (n : ℝ) ^ (-(5 / 4 : ℝ)) := by positivity
  calc Real.exp (0.3 * x) = (n : ℝ) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) ^ (5 / 4 : ℝ) *
        Real.exp (0.3 * x)) := by rw [← mul_assoc, hn54, one_mul]
    _ ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) * (750 * Real.exp (0.2 * x) * Real.exp (0.3 * x)) := by
        gcongr; exact hp.trans he
    _ = (n : ℝ) ^ (-(5 / 4 : ℝ)) * (750 * Real.exp (x / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) * (750 * Real.exp (N44.n44_wn n)) := by gcongr
    _ = _ := by ring

/-- `X_M(n) = OE(n) − M(n) − (−1)ⁿW_J(n)`. -/
def n77_ag1_XM (n : ℕ) : ℂ :=
  (OE n : ℂ) - (n76_fM n + (((-1) ^ n * WJ V190.bP (n71_f_J n) n : ℝ) : ℂ))

/-- `|X_M(n) − X(n)| ≤ Cn^{−5/4}e^w`. -/
lemma n77_ag1_XM_X : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ‖n77_ag1_XM n - n77_ag1_X n‖ ≤ C * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  obtain ⟨C, hC⟩ := n77_ag1_tail_J
  refine ⟨|C| * 750, fun n hn ↦ ?_⟩
  have e : n77_ag1_XM n - n77_ag1_X n = -(n76_fM n - MJn (n71_f_J n) n) := by
    rw [n77_ag1_XM, n77_ag1_X]; ring
  rw [e, norm_neg]
  calc _ ≤ C * Real.exp (0.3 * √(n : ℝ)) := hC n hn
    _ ≤ |C| * Real.exp (0.3 * √(n : ℝ)) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (750 * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) := by
        gcongr; exact n77_ag1_absorb3 hn
    _ = _ := by ring

/-- **v232 Corollary 97 (c)**: `|M(n) − M_{J(n)}(n)| ≤ Ce^{0.3√n}`; so Theorem 243 and
Corollary 97 (b) hold with the full series `M(n)` in the place of `M_{J(n)}(n)`.

Scope: `M(n)` is `N76.n76_fM n` (convergent: Corollary 95 of v230, `n76_cor95_full`), `M_J` is
`MJn`, `J = n71_f_J n = ⌊√n/2⌋`; the bound is for `n ≥ 1`; `e^{(√V/2)√n}` is `exp (n44_wn n)`;
the limsup is stated by its two defining properties as in `n77_ag1_C97b`.
[formalises: v232 Corollary 97 (c)] -/
theorem n77_ag1_C97c :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖n76_fM n - MJn (n71_f_J n) n‖ ≤ C * Real.exp (0.3 * √(n : ℝ))) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖(OE n : ℂ) - (n76_fM n +
        (((-1) ^ n * WJ V190.bP (n71_f_J n) n + n77_ag1_F4 n : ℝ) : ℂ))‖ ≤
        K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (√(Vcl * n) / 2))) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖n77_ag1_XM n‖ ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖n77_ag1_XM n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        ‖n77_ag1_XM n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n))) := by
  obtain ⟨C, hC⟩ := n77_ag1_XM_X
  refine ⟨n77_ag1_tail_J, ?_, ?_⟩
  · obtain ⟨K, N, hK⟩ := n77_ag1_T243
    refine ⟨K + C, max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have e1 := hK n (le_of_max_le_left hn)
    have e2 := hC n hn1
    have hw : Real.exp (√(Vcl * n) / 2) = Real.exp (N44.n44_wn n) := rfl
    rw [hw] at e1 ⊢
    have e : (OE n : ℂ) - (n76_fM n +
        (((-1) ^ n * WJ V190.bP (n71_f_J n) n + n77_ag1_F4 n : ℝ) : ℂ)) =
        ((OE n : ℂ) - (MJn (n71_f_J n) n +
        (((-1) ^ n * WJ V190.bP (n71_f_J n) n + n77_ag1_F4 n : ℝ) : ℂ))) +
          (n77_ag1_XM n - n77_ag1_X n) := by
      rw [n77_ag1_XM, n77_ag1_X]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · obtain ⟨C0, N0, h0⟩ := n77_ag1_X_scaled
    refine n77_ag1_C97b_gen (fun n ↦ ‖n77_ag1_XM n‖) ⟨C0 + C, max N0 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnn : (0 : ℝ) < n := by exact_mod_cast hn1
    have e0 := h0 n (le_of_max_le_left hn)
    have e2 := hC n hn1
    set s := (n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)
    have hs : 0 < s := by positivity
    have e3 : |‖n77_ag1_XM n‖ - ‖n77_ag1_X n‖| * s ≤ C * (√n)⁻¹ := by
      calc |‖n77_ag1_XM n‖ - ‖n77_ag1_X n‖| * s ≤ ‖n77_ag1_XM n - n77_ag1_X n‖ * s := by
            gcongr; exact abs_norm_sub_norm_le _ _
        _ ≤ C * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) * s := by gcongr
        _ = C * (√n)⁻¹ := by rw [mul_assoc, n77_ag1_scale hn1]
    have e4 : |‖n77_ag1_XM n‖ * s - ‖n77_ag1_X n‖ * s| ≤ C * (√n)⁻¹ := by
      rw [← sub_mul, abs_mul, abs_of_pos hs]; exact e3
    change |(‖n77_ag1_XM n‖ * s - n77_ag1_K4 * |n77_ag1_br n|)| ≤ (C0 + C) * (√n)⁻¹
    have := abs_sub_le (‖n77_ag1_XM n‖ * s) (‖n77_ag1_X n‖ * s) (n77_ag1_K4 * |n77_ag1_br n|)
    rw [add_mul]
    linarith

/-- **v232 Corollary 97**, (a), (b) and (c) together (see `n77_ag1_C97a`, `n77_ag1_C97b`,
`n77_ag1_C97c` for the scope).
[formalises: v232 Corollary 97] -/
theorem n77_ag1_C97 :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |n77_ag1_F4 n - n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) *
        n77_ag1_br n| ≤ K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    ((∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖n77_ag1_X n‖ ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖n77_ag1_X n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        ‖n77_ag1_X n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)))) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖n76_fM n - MJn (n71_f_J n) n‖ ≤ C * Real.exp (0.3 * √(n : ℝ))) :=
  ⟨n77_ag1_C97a, n77_ag1_C97b, n77_ag1_C97c.1⟩

end MockTheta.N77
