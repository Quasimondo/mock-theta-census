module

public import MockTheta.N74AC34
public import MockTheta.N57DT163
public import MockTheta.N74BC38b
public import MockTheta.N75OT174
import Mathlib.Tactic

/-!
# v175 Corollary 40 whole: the 24 functions without saddle volume

Part (i) of Corollary 40 collects the census statements of v167 to v175 for the 24 functions of
the four classes without saddle volume (v160): the classes `𝔉_B`, `𝔉_A` (d259, …, d170) at
`q = −1` (Corollary 34, Theorem 159), the class `𝔉_C` at `q = 1` (Theorem 163), and the class of
d1151 at `q = −1` (Theorem 165, Corollary 38, Theorem 174). Together with (ii), (iii)
(`N75.n75_o_corollary40`) this is the whole corollary.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N77

open MockTheta.N55 MockTheta.N57 MockTheta.N74 MockTheta.N75

/-- The `λ` values of Corollary 34 used in (i) are not zero. -/
lemma n77_qq_lam_ne :
    (∀ k : ℕ, k ≤ 2 → n74_a_lam 1 (-1) ((k : ℤ) - 1) / n74_a_Lam 1 (-1) 0 ≠ 0) ∧
    (∀ k : ℕ, k ≤ 2 → n74_a_lam 1 (-1) ((k : ℤ) + 1) / n74_a_Lam 1 (-1) 0 ≠ 0) := by
  obtain ⟨-, ⟨-, v1, v2, v3, v4, v5, -, -⟩, -⟩ := n74_a_C34
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> interval_cases k
  · rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, v1]; exact neg_ne_zero.2 (pow_ne_zero _ hφ)
  · rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, v2]; exact one_ne_zero
  · rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, v3]; exact neg_ne_zero.2 hφ
  · rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, v3]; exact neg_ne_zero.2 hφ
  · rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, v4]; exact inv_ne_zero hφ
  · rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, v5]; norm_num

/-- **v175 Corollary 40 (i).** Each of the 24 functions of the four classes without saddle volume
has its census exponent proved, with a leading term, at `q = −1` or `q = 1`:
* `𝔉_B(2r − 1, e)`, `𝔉_A(2k₀ − 1, e)` (`e ≤ 4`; the census: `r, k₀ ∈ {1, 2}`, d259, …, d170) at
  `q = −e^{−t}`: `t·log|𝔉| → π²/60` and `𝔉/f₀ → c ≠ 0`, with
  `c·√t·e^{π²/(60t)} ≤ |f₀| ≤ (13/t²)·e^{π²/(60t)}`;
* `𝔉_C(d, e)` (`d ∈ {1, 3}`, `e ∈ {0, 2, 4}`) at `q = e^{−t}`: `t·log 𝔉_C → π²/60`,
  `𝔉_C/ψ_d → 2φ/√5` and `c·e^{π²/(60t)} ≤ ψ_d ≤ (C/t)·e^{π²/(60t)}`;
* the class of d1151 at `q = −e^{−t}`: `t·log|f| → π²/24` for all six, `d1151/E₂ → 4/(1 − √2)`,
  the ratios `−1/2, 1/2, −1/4, 1/4` of d1176, d1201, d1268, d1328 to d1151, and
  `d1243/(t·d1151) → 1/4`. -/
theorem n77_qq_cor40i :
    ((∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, k ≤ 2 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FB (-1) t r k‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60)) ∧
        ∃ c : ℂ, c ≠ 0 ∧
          Tendsto (fun t ↦ n74_a_FB (-1) t r k / n74_a_Phi (-1) t 0) (𝓝[>] 0) (𝓝 c)) ∧
      (∀ (k₀ : ℤ) (k : ℕ), k ≤ 2 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FA (-1) t k₀ k‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60)) ∧
        ∃ c : ℂ, c ≠ 0 ∧
          Tendsto (fun t ↦ n74_a_FA (-1) t k₀ k / n74_a_Phi (-1) t 0) (𝓝[>] 0) (𝓝 c)) ∧
      ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        c * √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖ ∧
        ‖n74_a_Phi (-1) t 0‖ ≤ 13 / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t)) ∧
    (∀ d e : ℝ, (d = 1 ∨ d = 3) → (e = 0 ∨ e = 2 ∨ e = 4) →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        c * Real.exp (Real.pi ^ 2 / (60 * t)) ≤ n55c_psi d t ∧
          n55c_psi d t ≤ C / t * Real.exp (Real.pi ^ 2 / (60 * t))) ∧
      Tendsto (fun t ↦ n57d_F d e t / n55c_psi d t) (𝓝[>] 0)
        (𝓝 (2 * Real.goldenRatio / √5)) ∧
      Tendsto (fun t ↦ t * Real.log (n57d_F d e t)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60))) ∧
    ((∀ kl ∈ ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)} : Finset (ℕ × ℕ)),
        Tendsto (fun t ↦ t * Real.log ‖n74_b_Fde (-1) t kl.1 kl.2‖) (𝓝[>] 0)
          (𝓝 (Real.pi ^ 2 / 24))) ∧
      Tendsto (fun t ↦ t * Real.log ‖n75_o_F (-1) t 1 1‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 24)) ∧
      Tendsto (fun t ↦ n75_o_F (-1) t 0 0 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
        (𝓝 (4 / (1 - (√2 : ℝ)))) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 0 1 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 0 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 1 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (-1 / 4)) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 2 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0)
        (𝓝 (1 / 4))) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, hBl, hAl⟩, hBlog, hAlog⟩ := n74_a_C34
  obtain ⟨hne1, hne2⟩ := n77_qq_lam_ne
  obtain ⟨-, c, t₀, hc, ht₀, h159⟩ := n74_a_T159
  obtain ⟨-, -, -, r01, r02, -, r12, r22, hlog⟩ := n74_b_corollary38
  obtain ⟨-, h1243, hlog1243, -, -⟩ := n75_o_theorem174
  have h00 := n75_o_lim170 n75_o_neg_one one_pos 0 0
  rw [n75_o_Xi00_neg_one] at h00
  simp only [zpow_zero, one_mul] at h00
  have hneg : (-1 : ℂ) ^ (2 : ℕ) = 1 := by norm_num
  refine ⟨⟨fun r hr k hk ↦ ⟨hBlog r hr k hk, _, ?_, hBl r hr k⟩,
    fun k₀ k hk ↦ ⟨hAlog k₀ k hk, _, ?_, hAl k₀ k⟩,
    c, t₀, hc, ht₀, fun t ht htt ↦ ⟨(h159 t ht htt).2.2.1, (h159 t ht htt).2.2.2⟩⟩,
    fun d e hd _ ↦ ?_, ⟨hlog, hlog1243, h00, r01, r02, r12, r22, h1243⟩⟩
  · refine mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))) (hne1 k hk)
  · refine mul_ne_zero (mul_ne_zero two_ne_zero (zpow_ne_zero _ (by norm_num))) (hne2 k hk)
  · have hd0 : 0 < d := by rcases hd with rfl | rfl <;> norm_num
    have he0 : 0 ≤ e := by rename_i he; rcases he with rfl | rfl | rfl <;> norm_num
    obtain ⟨hb, -, hl, hlg⟩ := n57d_theorem163 hd0 he0
    exact ⟨hb, hl, hlg⟩

/-- **v175 Corollary 40.** (i) Each of the 24 functions of the four classes without saddle volume
has its census exponent proved, with a leading term, at `q = −1` or `q = 1` (`n77_qq_cor40i`);
(ii) the zeros of Observation M50 (a) of v174 are zeros for every `N`; (iii) `𝔉(−2k, 2k)` with
`k` odd has the exponent at most `1/60` at every root of even order, while
`d1243/(t·d1151) → 1/4` at `q = −1`, where `Ξ_{2,2}(−1) = Ξ_{−2,2}(−1)`.

Scope: (i) as in `n77_qq_cor40i`: the census exponent is the limit of `t·log|f|` (`π²/60` for
the classes `𝔉_B`, `𝔉_A`, `𝔉_C`, `π²/24` for the class of d1151), the leading term is a limit
of `f` divided by a function with two-sided bounds of that exponent (`f₀`, `ψ_d`, `E₂`, d1151);
the functions are those of `N74.n74_a_C34`, `N57.n57d_theorem163`, `N74.n74_b_corollary38`,
`N75.n75_o_theorem174`; (ii), (iii) as in `N75.n75_o_corollary40`. Nothing is left out.
[formalises: v175 Corollary 40] -/
theorem n77_qq_corollary40 :
    ((∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, k ≤ 2 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FB (-1) t r k‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60)) ∧
        ∃ c : ℂ, c ≠ 0 ∧
          Tendsto (fun t ↦ n74_a_FB (-1) t r k / n74_a_Phi (-1) t 0) (𝓝[>] 0) (𝓝 c)) ∧
      (∀ (k₀ : ℤ) (k : ℕ), k ≤ 2 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FA (-1) t k₀ k‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60)) ∧
        ∃ c : ℂ, c ≠ 0 ∧
          Tendsto (fun t ↦ n74_a_FA (-1) t k₀ k / n74_a_Phi (-1) t 0) (𝓝[>] 0) (𝓝 c)) ∧
      ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        c * √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖ ∧
        ‖n74_a_Phi (-1) t 0‖ ≤ 13 / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t)) ∧
    (∀ d e : ℝ, (d = 1 ∨ d = 3) → (e = 0 ∨ e = 2 ∨ e = 4) →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        c * Real.exp (Real.pi ^ 2 / (60 * t)) ≤ n55c_psi d t ∧
          n55c_psi d t ≤ C / t * Real.exp (Real.pi ^ 2 / (60 * t))) ∧
      Tendsto (fun t ↦ n57d_F d e t / n55c_psi d t) (𝓝[>] 0)
        (𝓝 (2 * Real.goldenRatio / √5)) ∧
      Tendsto (fun t ↦ t * Real.log (n57d_F d e t)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60))) ∧
    ((∀ kl ∈ ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)} : Finset (ℕ × ℕ)),
        Tendsto (fun t ↦ t * Real.log ‖n74_b_Fde (-1) t kl.1 kl.2‖) (𝓝[>] 0)
          (𝓝 (Real.pi ^ 2 / 24))) ∧
      Tendsto (fun t ↦ t * Real.log ‖n75_o_F (-1) t 1 1‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 24)) ∧
      Tendsto (fun t ↦ n75_o_F (-1) t 0 0 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
        (𝓝 (4 / (1 - (√2 : ℝ)))) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 0 1 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 0 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 1 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (-1 / 4)) ∧
      Tendsto (fun t ↦ n74_b_Fde (-1) t 2 2 / n74_b_Fde (-1) t 0 0) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0)
        (𝓝 (1 / 4))) ∧
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ i j : ℤ,
      ((((2 * M : ℕ) : ℤ) ∣ i + j ∧ Odd i) ∨ (Even M ∧
        ((((2 * M : ℕ) : ℤ) ∣ i - M ∧ ((2 * M : ℕ) : ℤ) ∣ j - (M + 1)) ∨
          (((2 * M : ℕ) : ℤ) ∣ i - (M + 1) ∧ ((2 * M : ℕ) : ℤ) ∣ j - M)))) →
      n75_o_Xi M ζ i j = 0 ∧ n74_b_Xif M ζ (-1) 1 2 (-1) 2 (i - M) j = 0) ∧
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ k : ℤ, Odd k →
      (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖n75_o_F ζ t (-k) k‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t)) ∧
      Tendsto (fun t ↦ n75_o_F ζ t (-k) k / n75_o_E2 M ζ t) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    n75_o_Xi 1 (-1) 1 1 = n75_o_Xi 1 (-1) (-1) 1 :=
  ⟨n77_qq_cor40i.1, n77_qq_cor40i.2.1, n77_qq_cor40i.2.2, n75_o_corollary40⟩

end MockTheta.N77
