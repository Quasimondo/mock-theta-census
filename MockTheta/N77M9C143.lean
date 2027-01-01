module

public import MockTheta.N77M9T307
public import MockTheta.N63HCircle
import Mathlib.Tactic

/-!
# v276 Corollary 143: the trivial sector to all orders in `F` and `S_X`

Notation of `MockTheta.N63HCross` (v262 Theorem 295) and `MockTheta.N63HCircle` (v263 Theorem
297): `X ∈ ℕ`, `x = 1/X` (`N46.n46_xX X`), `t = −2πi/X`, `z = e^{2πia}`, `Π(1 + ρ₊) =
n63_c_Rp a X`, `Π(1 + ρ₁) = n63_c_R1 a X`, `E₀ = n63_c_E0 a X = iPe^{−πia}z^X I(a/b)` (so
`z^{−X}E₀ = iPe^{−πia}I(a/b)` and `E = E₀`), `S_X = n50_t282_S X`, `F` the finite sum of v22
Theorem 14 at `X = 2M`, `c_k(z) = n77_m9_c k z`.

* `n77_m9_cor143_one` (tagged): part (1);
* `n77_m9_cor143_two` (tagged): part (2), the four formulas, from Theorem 307 and the exact
  decompositions (`N63.n63_c_F_eq`, `N63.n63_h_F_eq_R1`, `N63.n63_c_t284` (1)).
-/

@[expose] public section

open Complex Set Finset
open scoped Real Nat QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46 MockTheta.N47
  MockTheta.N50 MockTheta.N53 MockTheta.N62 MockTheta.N63

lemma n77_m9_Bt {X : ℕ} (hX : 0 < X) (B : ℝ) :
    B * ‖n62_s_t (n46_xX X)‖ = 2 * π * B / X := by
  rw [n62_s_norm_t, Complex.norm_real, n46_xX, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **v276 Corollary 143 (1)**: for every fixed `a ∈ (0, 1)` there are `A, B, X₀ > 0` with
`|iPe^{−πia}J(a/b) − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for all real `X ≥ X₀` and all `K`.

Scope: notation of `n77_m9_thm307_one` (Theorem 307 (1) with `a₁ = a`).
[formalises: v276 Corollary 143 (1)] -/
theorem n77_m9_cor143_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ K : ℕ,
      ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
          n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
          n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K := by
  obtain ⟨A, B, X₀, hA, hB, hX₀, h⟩ := n77_m9_thm307_one ha0
  exact ⟨A, B, X₀, hA, hB, hX₀, fun X hX K ↦ h X hX a le_rfl ha1.le K⟩

/-- **v276 Corollary 143 (2)**: with `T_K = Σ_{k<K} c_k(z)tᵏ`, `t = −2πi/X`:
for `a₁ < γ₀` there are `A, B, X₀` such that for `0 < a ≤ a₁`, all `K`,
`|F − Π(1 + ρ₊) − iPe^{−πia}I(a/b) − T_K| ≤ A·K!·(B/X)ᴷ` (`X = 2M ≥ X₀`) and
`|S_X − Π(1 + ρ₊) − iPe^{−πia}I(a/b) − (1 − 2z^X)T_K| ≤ A·K!·(B/X)ᴷ` (odd `X ≥ X₀`); and there
are `A, B, X₀` such that for `0.15 ≤ a < 1`, all `K`,
`|F − Π(1 + ρ₁) − E − T_K| ≤ A·K!·(B/X)ᴷ` (`X = 2M ≥ X₀`) and
`|S_X − Π(1 + ρ₁) − E − (1 − 2z^X)T_K| ≤ A·K!·(B/X)ᴷ` (odd `X ≥ X₀`).

Scope: notation of `N63.n63_h_thm295` and `N63.n63_h_thm297`; `iPe^{−πia}I(a/b)` is written
`z^{−X}E₀` as there.
[formalises: v276 Corollary 143 (2)] -/
theorem n77_m9_cor143_two :
    (∀ a₁ : ℝ, a₁ < n45_gamma → ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0 < a → a ≤ a₁ → ∀ K : ℕ,
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) - n63_c_Rp a (2 * M) -
          (cexp (2 * π * I * a) ^ (2 * M))⁻¹ * n63_c_E0 a (2 * M) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t (n46_xX (2 * M)) ^ k‖ ≤ A * K ! * (B / (2 * M : ℕ)) ^ K) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ → ∀ K : ℕ,
        ‖n50_t282_S X (cexp (2 * π * I * a)) - n63_c_Rp a X -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) * ∑ k ∈ Finset.range K,
            n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t (n46_xX X) ^ k‖ ≤
          A * K ! * (B / X) ^ K)) ∧
    (∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0.15 ≤ a → a < 1 → ∀ K : ℕ,
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) - n63_c_R1 a (2 * M) - n63_c_E0 a (2 * M) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t (n46_xX (2 * M)) ^ k‖ ≤ A * K ! * (B / (2 * M : ℕ)) ^ K) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0.15 ≤ a → a < 1 → ∀ K : ℕ,
        ‖n50_t282_S X (cexp (2 * π * I * a)) - n63_c_R1 a X - n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) * ∑ k ∈ Finset.range K,
            n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t (n46_xX X) ^ k‖ ≤
          A * K ! * (B / X) ^ K)) := by
  have hpi := Real.pi_pos
  obtain ⟨C₄, -, h284⟩ := n63_c_t284
  refine ⟨fun a₁ ha₁ ↦ ?_, ?_⟩
  · obtain ⟨A, B, X₀, hA, hB, hX₀, h⟩ := n77_m9_thm307_two ha₁
    refine ⟨3 * A, 2 * π * B, max 1 X₀, by positivity, by positivity,
      lt_max_of_lt_left one_pos, fun M hX a h0 h1 K ↦ ?_, fun X hXo hX a h0 h1 K ↦ ?_⟩
    · have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith [le_max_left 1 X₀]
      have hXn : 0 < 2 * M := by exact_mod_cast hX0
      have hM : 0 < M := by omega
      have hb := h ((2 * M : ℕ) : ℝ) ((le_max_right _ _).trans hX) a h0.le h1 K
      rw [n77_m9_Bt hXn] at hb
      rw [n63_c_F_eq hM (by linarith [n63_h_gamma_bounds.2])]
      have hz : cexp (2 * π * I * a) ^ (2 * M) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have e : n63_c_Rp a (2 * M) + I * n33_P (n46_xX (2 * M)) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M))) -
          n63_c_Rp a (2 * M) - (cexp (2 * π * I * a) ^ (2 * M))⁻¹ * n63_c_E0 a (2 * M) =
          I * n33_P (n46_xX (2 * M)) * cexp (-(π * I * a)) *
            (n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M))) -
              n29_FI (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M)))) := by
        unfold n63_c_E0; field_simp; ring
      rw [e]
      refine hb.trans ?_
      have : 0 ≤ A * K ! * (2 * π * B / (2 * M : ℕ)) ^ K := by positivity
      linarith
    · have hX0 : (0 : ℝ) < X := by linarith [le_max_left 1 X₀]
      have hXn : 0 < X := by exact_mod_cast hX0
      have hb := h (X : ℝ) ((le_max_right _ _).trans hX) a h0.le h1 K
      rw [n77_m9_Bt hXn] at hb
      obtain ⟨⟨-, hS, -⟩, -⟩ := h284 X hXo a h0 (by linarith [n63_h_gamma_bounds.2])
      have hz : cexp (2 * π * I * a) ^ X ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      set T := ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
        n62_s_t (n46_xX X) ^ k
      have e : n50_t282_S X (cexp (2 * π * I * a)) - n63_c_Rp a X -
            (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X -
            (1 - 2 * cexp (2 * π * I * a) ^ X) * T =
          (1 - 2 * cexp (2 * π * I * a) ^ X) *
            (I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
              (n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
                n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))) - T) := by
        rw [hS]; unfold n63_c_EJ n63_c_E0; field_simp; ring
      rw [e, norm_mul]
      calc _ ≤ 3 * (A * K ! * (2 * π * B / X) ^ K) :=
            mul_le_mul (n63_h_one_sub_two_zX a X) hb (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  · obtain ⟨A, B, X₀, hA, hB, hX₀, h⟩ := n77_m9_thm307_one (a₁ := 0.15) (by norm_num)
    refine ⟨3 * A, 2 * π * B, max 1 X₀, by positivity, by positivity,
      lt_max_of_lt_left one_pos, fun M hX a h0 h1 K ↦ ?_, fun X hXo hX a h0 h1 K ↦ ?_⟩
    · have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith [le_max_left 1 X₀]
      have hXn : 0 < 2 * M := by exact_mod_cast hX0
      have hM : 0 < M := by omega
      have hb := h ((2 * M : ℕ) : ℝ) ((le_max_right _ _).trans hX) a h0 h1.le K
      rw [n77_m9_Bt hXn] at hb
      rw [n63_h_F_eq_R1 hM h1.le]
      have e : n63_c_R1 a (2 * M) + n63_c_E0 a (2 * M) + I * n33_P (n46_xX (2 * M)) *
            cexp (-(π * I * a)) * n29_FJ (π / 18) (n46_xX (2 * M))
              (a / z9_b (n46_xX (2 * M))) - n63_c_R1 a (2 * M) - n63_c_E0 a (2 * M) =
          I * n33_P (n46_xX (2 * M)) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M))) := by ring
      rw [e]
      refine hb.trans ?_
      have : 0 ≤ A * K ! * (2 * π * B / (2 * M : ℕ)) ^ K := by positivity
      linarith
    · have hX0 : (0 : ℝ) < X := by linarith [le_max_left 1 X₀]
      have hXn : 0 < X := by exact_mod_cast hX0
      have hb := h (X : ℝ) ((le_max_right _ _).trans hX) a h0 h1.le K
      rw [n77_m9_Bt hXn] at hb
      obtain ⟨⟨hS, -, -⟩, -⟩ := h284 X hXo a (by linarith) h1
      set T := ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
        n62_s_t (n46_xX X) ^ k
      have e : n50_t282_S X (cexp (2 * π * I * a)) - n63_c_R1 a X - n63_c_E0 a X -
            (1 - 2 * cexp (2 * π * I * a) ^ X) * T =
          (1 - 2 * cexp (2 * π * I * a) ^ X) *
            (I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
              n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) - T) := by
        rw [hS]; unfold n63_c_EJ; ring
      rw [e, norm_mul]
      calc _ ≤ 3 * (A * K ! * (2 * π * B / X) ^ K) :=
            mul_le_mul (n63_h_one_sub_two_zX a X) hb (norm_nonneg _) (by norm_num)
        _ = _ := by ring

/-- **v276 Corollary 143**: parts (1) and (2) (`n77_m9_cor143_one`, `n77_m9_cor143_two`).

Scope: as in the two parts.
[formalises: v276 Corollary 143] -/
theorem n77_m9_cor143 :
    (∀ a : ℝ, 0 < a → a < 1 →
      ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ K : ℕ,
        ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K) ∧
    ((∀ a₁ : ℝ, a₁ < n45_gamma → ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0 < a → a ≤ a₁ → ∀ K : ℕ,
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) - n63_c_Rp a (2 * M) -
          (cexp (2 * π * I * a) ^ (2 * M))⁻¹ * n63_c_E0 a (2 * M) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t (n46_xX (2 * M)) ^ k‖ ≤ A * K ! * (B / (2 * M : ℕ)) ^ K) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ → ∀ K : ℕ,
        ‖n50_t282_S X (cexp (2 * π * I * a)) - n63_c_Rp a X -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) * ∑ k ∈ Finset.range K,
            n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t (n46_xX X) ^ k‖ ≤
          A * K ! * (B / X) ^ K)) ∧
    (∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0.15 ≤ a → a < 1 → ∀ K : ℕ,
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) - n63_c_R1 a (2 * M) - n63_c_E0 a (2 * M) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
            n62_s_t (n46_xX (2 * M)) ^ k‖ ≤ A * K ! * (B / (2 * M : ℕ)) ^ K) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0.15 ≤ a → a < 1 → ∀ K : ℕ,
        ‖n50_t282_S X (cexp (2 * π * I * a)) - n63_c_R1 a X - n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) * ∑ k ∈ Finset.range K,
            n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t (n46_xX X) ^ k‖ ≤
          A * K ! * (B / X) ^ K))) :=
  ⟨fun _ ha0 ha1 ↦ n77_m9_cor143_one ha0 ha1, n77_m9_cor143_two⟩

end MockTheta.N77
