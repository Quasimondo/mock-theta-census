module

public import MockTheta.N75ACor51
public import MockTheta.N74AT156
import Mathlib.Tactic

/-!
# v187 Theorem 193, v186 Observation M70, v191 Corollary 51 without hypotheses

The hypothesis `f_e(ζe^{−t}) → f°(ζ)` of `n75_thm193`, `n75_obsM70`, `n75_cor51b`, `n75_cor51` is
Theorem 156 of v165 (`N74.n74_a_T156`) for the form `E(m, n) = (m² + m)/2 − mn + (3n² + en)/2`
(`a = 1`, `b = −1`, `c = 3`, `d = 1`, `e = 2k − 1`, positive definite) with the signs
`s₁ = −1`, `s₂ = 1`, composed with `ρ = e^{−t}`.
-/

@[expose] public section

open Filter Topology Finset Complex

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.RK MockTheta.N60 MockTheta.N74 MockTheta.K159

/-- The exponent of `f_e` is `kf_E 1 (−1) 3 1 (2k − 1)`. -/
lemma n75_h_psE_eq (k : ℤ) (m n : ℕ) :
    n75_psE k m n = kf_E 1 (-1) 3 1 (2 * k - 1) m n := by
  have h2 := kf_two_E (a := 1) (b := -1) (c := 3) (d := 1) (e := 2 * k - 1)
    ⟨0, by ring⟩ ⟨2 - k, by ring⟩ m n
  obtain ⟨x, hx⟩ := Int.even_mul_succ_self (m : ℤ)
  obtain ⟨y, hy⟩ := Int.even_mul_pred_self (n : ℤ)
  have e1 : ((m : ℤ) ^ 2 + m) / 2 = x := by
    rw [show (m : ℤ) ^ 2 + m = x * 2 by linear_combination hx]; simp
  have e2 : (3 * (n : ℤ) ^ 2 + (2 * k - 1) * n) / 2 = y + n ^ 2 + k * n := by
    rw [show 3 * (n : ℤ) ^ 2 + (2 * k - 1) * n = (y + n ^ 2 + k * n) * 2 by
      linear_combination hy]
    simp
  rw [n75_psE, e1, e2]
  push_cast at h2 hx hy ⊢
  linarith

/-- The terms of `f_e` are those of Theorem 156 for `s₁ = −1`, `s₂ = 1`. -/
lemma n75_h_fterm_eq (k : ℤ) (q : ℂ) :
    n75_fterm k q = n74_a_ft q (-1) 1 1 (-1) 3 1 (2 * k - 1) := by
  funext p
  simp only [n75_fterm, n74_a_ft, n75_h_psE_eq, one_pow, mul_one]

/-- `f°(ζ)` of `n75_fo` is `kf_fcirc` of Lemma P155. -/
lemma n75_h_fo_eq (k : ℤ) (ζ : ℂ) (N : ℕ) :
    n75_fo k ζ N = kf_fcirc N ζ (-1) 1 1 (-1) 3 1 (2 * k - 1) := by
  rw [n75_fo, kf_fcirc, sum_comm]
  have : ∀ r s : ℕ, n75_fterm k ζ (r, s) = kf_term ζ (-1) 1 1 (-1) 3 1 (2 * k - 1) (r, s) :=
    fun r s ↦ by rw [n75_h_fterm_eq]; rfl
  simp only [this]
  norm_num

/-- **Theorem 156 of v165 for `f_e`**: `f_e(ζe^{−t}) → f°(ζ)` as `t → 0+`. -/
theorem n75_h_T156 {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_fo k ζ N)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlim⟩ := n74_a_T156 hN hζ (s₁ := -1) (s₂ := 1)
    (Or.inr rfl) (Or.inl rfl) (a := 1) (b := -1) (c := 3) (d := 1) (e := 2 * k - 1)
    ⟨0, by ring⟩ ⟨2 - k, by ring⟩ (by norm_num) (by norm_num)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 1) := by
        have := ((Real.continuous_exp.comp continuous_neg).tendsto 0)
        simpa [Function.comp_def] using this
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.exp_lt_one_iff.2 (by linarith)
  rw [n75_h_fo_eq]
  refine (hlim.comp hexp).congr fun t ↦ ?_
  simp only [Function.comp_apply, n75_fe, n75_h_fterm_eq]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- **Theorem 193** of v187: for a primitive root `ζ` of odd order `N` and `e = 2k − 1`,
`φ(ζ) = lim_{t→0+} f_e(ζe^{−t}) = 2·Σ_{0≤m<N} a_m V_e^{(m)} − 2Ψ°V_e°
= Σ_{−N≤m<0} a_m V_e^{(m)} + 4Ψ°V_e°`, the last sum being
`2·Σ_{0≤i<N} (−1)^i (−ζ; ζ)_i·(V_{−e}^{(i)} − 1)`.

Scope: notation of `n75_thm193` (`f_e = n75_fe k`, `a_m = n75_aZ ζ m`, `V_e^{(m)} = n75_VZ ζ k m`,
`Ψ° = n75_Psi ζ`, `V_e° = RK.rk_Vo ζ N k`), every odd `e`; Theorem 156 of v165 is
`N74.n74_a_T156` (through `n75_h_T156`). Nothing of the statement is left out.
[formalises: v187 Theorem 193] -/
theorem n75_h_thm193 {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 * ∑ m ∈ range N, n75_aZ ζ m * n75_VZ ζ k m - 2 * n75_Psi ζ * rk_Vo ζ N k)) ∧
    2 * ∑ m ∈ range N, n75_aZ ζ m * n75_VZ ζ k m - 2 * n75_Psi ζ * rk_Vo ζ N k =
      ∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) +
        4 * n75_Psi ζ * rk_Vo ζ N k ∧
    ∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) =
      ∑ i ∈ range N, 2 * (-1) ^ i * qPochhammer (-ζ) ζ i * (n75_VZ ζ (1 - k) i - 1) :=
  n75_thm193 hN hζ k (n75_h_T156 hN hζ k)

/-- **Observation M70** of v186: for `N` odd, `ζ` a primitive `N`-th root of unity and
`e = 2k − 1`, the series `Σ_m a_m V_e^{(m)}` of Theorem 192 converges absolutely at `q = ζ` with
the sum `−2Ψ°V_e° + 2·Σ_{m<N} a_m V_e^{(m)}`, `Ψ° = (2/3)·Σ_{m<N} a_m(ζ)`; it equals
`φ = lim f_e(ζe^{−t})`, and `Ψ°(ζ)`, `V_e°(ζ)` are the radial limits of `Ψ` and `V_e`.

Scope: notation of `n75_obsM70_algebra` and `n75_obsM70` (`a_m = N55.n55d_am ζ m`,
`V_e(q) = 1 + 2·Σ_{n≥1} c_n(q)`); Theorem 156 of v165 through `n75_h_T156`. Not formalised: the
numerical checks of the text (N = 7, 15, 41, 99), which are not part of the statement.
[formalises: v186 Observation M70] -/
theorem n75_h_obsM70 {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    Summable (fun m : ℕ ↦ ‖n55d_am ζ m * n75_VZ ζ k m‖) ∧
    HasSum (fun m : ℕ ↦ n55d_am ζ m * n75_VZ ζ k m)
      (-2 * (2 / 3 * ∑ m ∈ range N, n55d_am ζ m) * rk_Vo ζ N k +
        2 * ∑ m ∈ range N, n55d_am ζ m * n75_VZ ζ k m) ∧
    Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (∑' m : ℕ, n55d_am ζ m * n75_VZ ζ k m)) ∧
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 / 3 * ∑ m ∈ range N, n55d_am ζ m)) ∧
    Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
      (𝓝[>] 0) (𝓝 (rk_Vo ζ N k)) :=
  ⟨(n75_obsM70_algebra hN hζ k).1, n75_obsM70 hN hζ k (n75_h_T156 hN hζ k)⟩

/-- **Corollary 51 (b)** of v191: for `N` odd the radial limits satisfy
`lim f_e = Σ_{−N≤m<0} a_m(ζ)V_e^{(m)}(ζ) + 4·(lim Ψ)·(lim V_e)`.

Scope: notation of `n75_cor51b`; Theorem 156 of v165 through `n75_h_T156`, so no hypothesis.
[formalises: v191 Corollary 51 (b)] -/
theorem n75_h_cor51b {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    ∃ LΨ LV : ℂ, Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 LΨ) ∧
      Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
        (𝓝[>] 0) (𝓝 LV) ∧
      Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) + 4 * LΨ * LV)) :=
  n75_cor51b hN hζ k (n75_h_T156 hN hζ k)

/-- **Corollary 51** of v191, both parts: (a) at every root of unity the radial limit of `Ψ` is
minus the (at odd order regularised) sum of the `a_m` over the negative indices; (b) for `N` odd,
`lim f_e = Σ_{−N≤m<0} a_m V_e^{(m)} + 4·(lim Ψ)·(lim V_e)`.

Scope: as in `n75_cor51a` and `n75_h_cor51b`; no hypotheses.
[formalises: v191 Corollary 51] -/
theorem n75_h_cor51 :
    ((∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-∑ i ∈ range M, n75_aZ ζ (-1 - i))) ∧ ∀ i : ℕ, M ≤ i → n75_aZ ζ (-1 - i) = 0) ∧
    (∀ {N : ℕ} {ζ : ℂ}, Odd N → IsPrimitiveRoot ζ N →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-(1 / 3) * ∑ i ∈ range N, n75_aZ ζ (-1 - i))) ∧
      ∀ m : ℤ, n75_aZ ζ (m - N) = -2 * n75_aZ ζ m)) ∧
    (∀ {N : ℕ} {ζ : ℂ}, Odd N → IsPrimitiveRoot ζ N → ∀ k : ℤ,
      ∃ LΨ LV : ℂ, Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 LΨ) ∧
        Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
          (𝓝[>] 0) (𝓝 LV) ∧
        Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
          (𝓝 (∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) + 4 * LΨ * LV))) :=
  ⟨n75_cor51a, fun hN hζ k ↦ n75_h_cor51b hN hζ k⟩

end MockTheta.N75
