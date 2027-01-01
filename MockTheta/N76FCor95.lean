module

public import MockTheta.N76FThm240
public import MockTheta.Z7P194
public import MockTheta.Theorem225
import Mathlib.Tactic

/-!
# v230 Corollary 95 (a), (b): the Bessel series `M(n)` converges

`M(n) = (2/√5)^{1/2}Σ_{j≥0} α_j𝔅_j(A₀, n)` with the Bessel terms
`𝔅_j(A, n) = Σ_m A^{m+j+1}nᵐ/(m!(m + j + 1)!) = (A/n)^{(j+1)/2}I_{j+1}(2√(An))` (`Z7.z7_bess`, the
definition of v190 §0 used for Lemma P194; it equals the circle integral `B_j(A, n)` of the cut
series `M_J(n)` of Theorem 221 by `Z7.z7_Bj_eq_bess`). The text's bound
`I_ν(x) ≤ (x/2)^ν e^x/Γ(ν + 1)` becomes `|𝔅_j(A₀, n)| ≤ A₀^{j+1}e^{2√(A₀n)}/(j + 1)!`, from
`(m + j + 1)! ≥ m!(j + 1)!` and `Σ_m xᵐ/m!² ≤ e^{2√x}`.
-/

@[expose] public section

open Complex Real Metric

noncomputable section

namespace MockTheta.N76

open MockTheta.V190 MockTheta.V210 MockTheta.Z7

/-- The full series `M(n) = (2/√5)^{1/2}Σ_j α_j𝔅_j(A₀, n)` (with `α_j = a_j = aP j`). -/
def n76_fM (n : ℝ) : ℂ := ((√(2 / √5) : ℝ) : ℂ) * ∑' j, aP j * z7_bess A0 n j

lemma n76_A0_pos : 0 < A0 := by unfold A0; positivity

/-- The terms of `𝔅_j(A₀, n)`, bounded by `A₀^{j+1}/(j + 1)!·(√(A₀n))ᵐ/m!·e^{√(A₀n)}`. -/
lemma n76_bess_term_le {n : ℝ} (hn : 0 ≤ n) (j m : ℕ) :
    ‖(A0 : ℂ) ^ (m + j + 1) * (n : ℂ) ^ m / ((m.factorial : ℂ) * ((m + j + 1).factorial : ℂ))‖ ≤
      A0 ^ (j + 1) / (j + 1).factorial *
        (√(A0 * n) ^ m / m.factorial * Real.exp √(A0 * n)) := by
  have hA := n76_A0_pos
  set x := √(A0 * n)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hfm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hfj : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast (j + 1).factorial_pos
  have hdvd : (m.factorial : ℝ) * (j + 1).factorial ≤ (m + j + 1).factorial := by
    have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add
      m (j + 1))
    rw [show m + (j + 1) = m + j + 1 by ring] at h
    exact_mod_cast h
  have hxm : x ^ m / m.factorial ≤ Real.exp x := by
    rw [div_le_iff₀ hfm]
    have := Real.pow_div_factorial_le_exp (x := x) hx0 m
    rwa [div_le_iff₀ hfm] at this
  have hsq : (A0 * n) ^ m = x ^ m * x ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_natCast, Complex.norm_natCast, Real.norm_of_nonneg hA.le,
    Real.norm_of_nonneg hn]
  calc A0 ^ (m + j + 1) * n ^ m / (m.factorial * (m + j + 1).factorial)
      ≤ A0 ^ (m + j + 1) * n ^ m / (m.factorial * (m.factorial * (j + 1).factorial)) := by
        gcongr
    _ = A0 ^ (j + 1) / (j + 1).factorial * ((A0 * n) ^ m / m.factorial / m.factorial) := by
        rw [mul_pow, show m + j + 1 = m + (j + 1) by ring, pow_add]; field_simp
    _ = A0 ^ (j + 1) / (j + 1).factorial * (x ^ m / m.factorial * (x ^ m / m.factorial)) := by
        rw [hsq]; ring
    _ ≤ _ := by gcongr

lemma n76_bess_summable {n : ℝ} (hn : 0 ≤ n) (j : ℕ) :
    Summable fun m : ℕ ↦ ‖(A0 : ℂ) ^ (m + j + 1) * (n : ℂ) ^ m /
      ((m.factorial : ℂ) * ((m + j + 1).factorial : ℂ))‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n76_bess_term_le hn j)
    (((Real.summable_pow_div_factorial _).mul_right _).mul_left _)

lemma n76_hasSum_rexp (x : ℝ) : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- `|𝔅_j(A₀, n)| ≤ A₀^{j+1}e^{2√(A₀n)}/(j + 1)!` for `n ≥ 0`. -/
lemma n76_bess_le {n : ℝ} (hn : 0 ≤ n) (j : ℕ) :
    ‖z7_bess A0 n j‖ ≤ A0 ^ (j + 1) / (j + 1).factorial * Real.exp (2 * √(A0 * n)) := by
  rw [z7_bess]
  refine (norm_tsum_le_tsum_norm (n76_bess_summable hn j)).trans ?_
  have hs := ((Real.summable_pow_div_factorial √(A0 * n)).mul_right
    (Real.exp √(A0 * n))).mul_left (A0 ^ (j + 1) / (j + 1).factorial)
  refine ((n76_bess_summable hn j).tsum_le_tsum (n76_bess_term_le hn j) hs).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_mul_right, (n76_hasSum_rexp _).tsum_eq, ← Real.exp_add]
  ring_nf

/-- `A₀/R ≤ 0.26`. -/
lemma n76_A0R : A0 / n76_fR ≤ 0.26 := by
  rw [div_le_iff₀ n76_fR_pos]; have := A0_le_half; norm_num [n76_fR] at *; linarith

/-- **Corollary 95 (a)** of v230: for `n ≥ 0` the series `M(n)` converges absolutely and
`|M(n) − M_J(n)| ≤ C·(A₀/1.95)^J·e^{2√(A₀n)}` for all `J ≥ 0`.

Scope: the Bessel terms are the series `𝔅_j(A₀, n)` (`z7_bess`, equal to
`(A₀/n)^{(j+1)/2}I_{j+1}(2√(A₀n))`; Mathlib has no `I_ν`); `M_J(n)` is `MJn J n` of Theorem 221
(the circle-integral form `B_j(A₀, n) = 𝔅_j(A₀, n)`, Lemma P194 (a)); `α_j = aP j`. Theorem 240
(c) is the hypothesis `h240`; the statement holds for every real `n ≥ 0`.

[formalises: v230 Corollary 95 (a, given Theorem 240 (c))] -/
theorem n76_cor95_a (h240 : ∃ K, ∀ j : ℕ, ‖aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j) :
    ∃ C, ∀ n : ℝ, 0 ≤ n → (Summable fun j ↦ ‖aP j * z7_bess A0 n j‖) ∧
      ∀ J : ℕ, ‖n76_fM n - MJn J n‖ ≤ C * (A0 / n76_fR) ^ J * Real.exp (2 * √(A0 * n)) := by
  obtain ⟨K, hK⟩ := h240
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hA := n76_A0_pos
  have hR := n76_fR_pos
  set q := A0 / n76_fR
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by have := n76_A0R; simp only [q]; linarith
  set s := √(2 / √5)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨s * (2 * K * A0), fun n hn ↦ ?_⟩
  set E := Real.exp (2 * √(A0 * n))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hterm : ∀ j, ‖aP j * z7_bess A0 n j‖ ≤ K * A0 * E * q ^ j := fun j ↦ by
    rw [norm_mul]
    have hf : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast (j + 1).factorial_pos
    have hfj : (j.factorial : ℝ) / (j + 1).factorial ≤ 1 := by
      rw [div_le_one hf]; exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    calc ‖aP j‖ * ‖z7_bess A0 n j‖
        ≤ (K * j.factorial * n76_fR⁻¹ ^ j) * (A0 ^ (j + 1) / (j + 1).factorial * E) :=
          mul_le_mul (hK j) (n76_bess_le hn j) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hK j))
      _ = K * A0 * E * q ^ j * (j.factorial / (j + 1).factorial) := by
          simp only [q]; rw [div_pow, pow_succ, inv_pow]; field_simp
      _ ≤ K * A0 * E * q ^ j * 1 := by gcongr
      _ = _ := mul_one _
  have hsg : Summable fun j : ℕ ↦ K * A0 * E * q ^ j :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hsum : Summable fun j ↦ ‖aP j * z7_bess A0 n j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsg
  refine ⟨hsum, fun J ↦ ?_⟩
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
    refine (hsJ.tsum_le_tsum (fun j ↦ (hterm (j + J)).trans (le_of_eq (by ring))) hg).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
    have h2 : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    gcongr
  calc s * ‖∑' j, aP (j + J) * z7_bess A0 n (j + J)‖ ≤ s * (K * A0 * E * q ^ J * 2) := by gcongr
    _ = _ := by ring

/-- `(A₀/R)^{J(n)}e^{2√(A₀n)} ≤ e·e^{0.994√n}` for `J(n) = ⌊ρ/t_n⌋`, `n > 0`. -/
lemma n76_cut_le {n : ℝ} (hn : 0 < n) :
    (A0 / n76_fR) ^ Jn Vcl n * Real.exp (2 * √(A0 * n)) ≤
      Real.exp 1 * Real.exp (0.994 * √n) := by
  have hA := n76_A0_pos
  have hR := n76_fR_pos
  have hV1 := Vcl_ge
  have hV2 := Vcl_le
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  set x := rhoB / tn Vcl n
  have ht : 0 < tn Vcl n := Real.sqrt_pos.2 (by positivity)
  -- `x ≥ 0.51√n`
  have hx : 0.51 * √n ≤ x := by
    have hx0 : 0 < x := by unfold x rhoB; positivity
    have hx2 : x ^ 2 = rhoB ^ 2 * (4 * n) / Vcl := by
      simp only [x, tn]
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    have : (0.51 * √n) ^ 2 ≤ x ^ 2 := by
      rw [hx2, mul_pow, Real.sq_sqrt hn.le, le_div_iff₀ (by linarith)]
      unfold rhoB; nlinarith
    exact (sq_le_sq₀ (by positivity) hx0.le).1 this
  -- `(A₀/R)^J ≤ e^{−J} ≤ e^{1 − x}`
  have hq : A0 / n76_fR ≤ Real.exp (-1) := by
    have := n76_A0R; have := Real.exp_neg_one_gt_d9; linarith
  have hJ : x - 1 ≤ (Jn Vcl n : ℝ) := by
    have := Nat.lt_floor_add_one x; simp only [Jn]; linarith
  have h1 : (A0 / n76_fR) ^ Jn Vcl n ≤ Real.exp (1 - 0.51 * √n) := by
    calc (A0 / n76_fR) ^ Jn Vcl n ≤ Real.exp (-1) ^ Jn Vcl n := by gcongr
      _ = Real.exp (-(Jn Vcl n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  -- `2√(A₀n) ≤ 1.415√n`
  have h2 : 2 * √(A0 * n) ≤ 1.415 * √n := by
    rw [Real.sqrt_mul hA.le]
    have hA2 : √A0 ≤ 0.7075 := by
      rw [Real.sqrt_le_left (by norm_num)]; have := A0_le_half; linarith
    nlinarith
  calc (A0 / n76_fR) ^ Jn Vcl n * Real.exp (2 * √(A0 * n))
      ≤ Real.exp (1 - 0.51 * √n) * Real.exp (1.415 * √n) := by
        gcongr
    _ = Real.exp 1 * Real.exp (0.905 * √n) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr; nlinarith

/-- **Corollary 95 (b)** of v230: `OE(n) = M(n) + (−1)ⁿW_{⌊√n/4⌋}(n) + O(e^{0.994√n})` with the full
series `M(n)`.

Scope: `M(n)` as in `n76_cor95_a` (Bessel terms `z7_bess`), `W_J(n) = WJ bP J n` and `OE(n)` as in
Theorem 225 of v212 (`V211.theorem225`, formalised); `C`, `N` are not explicit. Theorem 240 (c)
is the hypothesis `h240`.

[formalises: v230 Corollary 95 (b, given Theorem 240 (c))] -/
theorem n76_cor95_b (h240 : ∃ K, ∀ j : ℕ, ‖aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - n76_fM n - (-1) ^ n * (WJ bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤
        C * Real.exp (0.994 * √(n : ℝ)) := by
  obtain ⟨C₁, N₁, h1⟩ := V211.theorem225
  obtain ⟨C₂, h2⟩ := n76_cor95_a h240
  refine ⟨|C₁| + |C₂| * Real.exp 1, max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha := h1 n ((le_max_left _ _).trans hn)
  have hb := (h2 n hn0.le).2 (Jn Vcl n)
  have hc := n76_cut_le hn0
  have e : (V189.OE n : ℂ) - n76_fM n - (-1) ^ n * (WJ bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ) =
      ((V189.OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (WJ bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)) +
        (MJn (Jn Vcl n) n - n76_fM n) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (MJn _ _)]
  have hE := (Real.exp_pos (0.994 * √(n : ℝ))).le
  have hb' : ‖n76_fM n - MJn (Jn Vcl n) n‖ ≤ |C₂| * Real.exp 1 * Real.exp (0.994 * √(n : ℝ)) := by
    refine hb.trans ?_
    have h0 : 0 ≤ (A0 / n76_fR) ^ Jn Vcl n * Real.exp (2 * √(A0 * n)) := by
      have := n76_A0_pos; have := n76_fR_pos; positivity
    calc C₂ * (A0 / n76_fR) ^ Jn Vcl n * Real.exp (2 * √(A0 * n))
        = C₂ * ((A0 / n76_fR) ^ Jn Vcl n * Real.exp (2 * √(A0 * n))) := by ring
      _ ≤ |C₂| * ((A0 / n76_fR) ^ Jn Vcl n * Real.exp (2 * √(A0 * n))) := by
          gcongr; exact le_abs_self _
      _ ≤ |C₂| * (Real.exp 1 * Real.exp (0.994 * √(n : ℝ))) := by gcongr
      _ = _ := by ring
  calc _ ≤ C₁ * Real.exp (0.994 * √(n : ℝ)) + |C₂| * Real.exp 1 * Real.exp (0.994 * √(n : ℝ)) :=
        add_le_add ha hb'
    _ ≤ |C₁| * Real.exp (0.994 * √(n : ℝ)) + |C₂| * Real.exp 1 * Real.exp (0.994 * √(n : ℝ)) := by
        gcongr; exact le_abs_self _
    _ = _ := by ring

end MockTheta.N76
