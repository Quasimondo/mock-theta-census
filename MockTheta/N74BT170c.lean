module

public import MockTheta.N74BT170b
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 3: phases in the window and the value near the maximum

* `n74_b_phase1`: the phases of `T_{Nb}(0) = q^{(Nb)²}/(−q)_{Nb}` over a window
  `|Nbt − u₀| ≤ ε` lie within `1/4` of one unit, for small `ε` and `t`;
* `n74_b_He_near`: `H_even ≥ μ − K₀h` on `[U* − h, U*] × [V* − h, V*]`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- The unit `z/|z|`. -/
def n74_b_unit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma n74_b_norm_unit {z : ℂ} (hz : z ≠ 0) : ‖n74_b_unit z‖ = 1 := by
  rw [n74_b_unit, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.2 hz)]

lemma n74_b_unit_mul_real {z w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ≠ 0) (hw : w ≠ 0) :
    n74_b_unit (z * w * ρ) = n74_b_unit z * n74_b_unit w := by
  unfold n74_b_unit
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h2 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  have h3 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp

/-- **Phases in a window** (one variable). -/
lemma n74_b_phase1 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {u₀ ε t : ℝ}
    (hu₀ : 0 < u₀) (hε : 0 < ε) (hεu : ε ≤ u₀ / 2) (ht : 0 < t)
    (hEct : 2 * (n69_c_E (2 * M) + 1) * t < 1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (u₀ / 2))))
    (hεd : 32 * (n69_c_E (2 * M) + 1) * ε ≤
      ((2 * M : ℕ) : ℝ) * (1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (u₀ / 2))))) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ b : ℕ, |((2 * M : ℕ) : ℝ) * b * t - u₀| ≤ ε →
      ‖n74_b_unit (n57c_T ζ t 0 (2 * M * b)) - v‖ ≤ 1 / 4 := by
  set Nr : ℝ := ((2 * M : ℕ) : ℝ) with hNr
  have hN0 : 0 < Nr := by rw [hNr]; positivity
  set d := 1 - Real.exp (-(Nr * (u₀ / 2))) with hd
  set Ec := n69_c_E (2 * M) + 1 with hEc
  have hE0 : 0 ≤ n69_c_E (2 * M) := n69_c_E_nonneg (by omega)
  have hdpos : 0 < d := lt_of_le_of_lt (by positivity) hEct
  by_cases hex : ∃ b : ℕ, |Nr * b * t - u₀| ≤ ε
  swap
  · exact ⟨1, by simp, fun b hb ↦ absurd ⟨b, hb⟩ hex⟩
  classical
  set b₀ := Nat.find hex
  have hb₀ : |Nr * b₀ * t - u₀| ≤ ε := Nat.find_spec hex
  refine ⟨n74_b_unit (n57c_T ζ t 0 (2 * M * b₀)),
    n74_b_norm_unit (n74_b_a_T_ne hζ hM ht 0 _), fun b hb ↦ ?_⟩
  have hle : b₀ ≤ b := Nat.find_min' hex hb
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hstep : ∀ i < j, ‖n74_b_unit (n57c_T ζ t 0 (2 * M * (b₀ + i + 1))) -
      n74_b_unit (n57c_T ζ t 0 (2 * M * (b₀ + i)))‖ ≤ 4 * (Ec * t) / d := by
    intro i _
    have := n74_b_a_step hζ hM ht (u := u₀) (b₀ + i) ?_ hEct
    · unfold n74_b_unit; exact this
    · have h1 := (abs_le.1 hb₀).1
      have : Nr * b₀ * t ≤ Nr * ((b₀ + i : ℕ) : ℝ) * t := by
        have : (b₀ : ℝ) ≤ ((b₀ + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right b₀ i
        have := mul_le_mul_of_nonneg_left this hN0.le
        nlinarith
      linarith
  have htel := n74_b_a_telescope (fun b ↦ n74_b_unit (n57c_T ζ t 0 (2 * M * b))) b₀ j hstep
  refine htel.trans ?_
  have hj : (j : ℝ) * (Nr * t) ≤ 2 * ε := by
    have h1 := (abs_le.1 hb₀).1
    have h2 := (abs_le.1 hb).2
    push_cast at h2
    nlinarith
  rw [mul_div_assoc', div_le_iff₀ hdpos]
  have : (j : ℝ) * (4 * (Ec * t)) * Nr = 4 * Ec * ((j : ℝ) * (Nr * t)) := by ring
  have h3 : (j : ℝ) * (4 * (Ec * t)) * Nr ≤ 8 * Ec * ε := by
    rw [this]; have : 0 ≤ 4 * Ec := by positivity
    nlinarith
  have h4 : (j : ℝ) * (4 * (Ec * t)) * Nr ≤ 1 / 4 * d * Nr := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hN0

/-- **`H_even` near its maximum**: for `0 ≤ h ≤ min(1, U*/2, V*/2)` and
`U* − h ≤ U ≤ U*`, `V* − h ≤ V ≤ V*`: `H_even(U, V) ≥ μ − K₀h`. -/
lemma n74_b_He_near {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) {U₀ V₀ : ℝ} (hU₀ : 0 < U₀)
    (hV₀ : 0 < V₀) {h U V : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hhU : h ≤ U₀ / 2) (hhV : h ≤ V₀ / 2)
    (hU1 : U₀ - h ≤ U) (hU2 : U ≤ U₀) (hV1 : V₀ - h ≤ V) (hV2 : V ≤ V₀) :
    n74_b_He a b c U₀ V₀ - (n74_b_gA (U₀ / 2) + n74_b_gA (V₀ / 2) +
      (a * U₀ + |(b : ℝ)| * (U₀ + V₀) + c * V₀) + (a + 2 * |(b : ℝ)| + c)) * h ≤
      n74_b_He a b c U V := by
  have hUp : 0 < U := by linarith
  have hVp : 0 < V := by linarith
  have hA1 : n57c_A U₀ - n57c_A U ≤ (U₀ - U) * n74_b_gA (U₀ / 2) := by
    refine (n74_b_A_sub_le hUp hU2).trans ?_
    exact mul_le_mul_of_nonneg_left (n74_b_gA_anti (by linarith) (by linarith)) (by linarith)
  have hA2 : n57c_A V₀ - n57c_A V ≤ (V₀ - V) * n74_b_gA (V₀ / 2) := by
    refine (n74_b_A_sub_le hVp hV2).trans ?_
    exact mul_le_mul_of_nonneg_left (n74_b_gA_anti (by linarith) (by linarith)) (by linarith)
  have hg1 := n74_b_gA_pos (show 0 < U₀ / 2 by linarith)
  have hg2 := n74_b_gA_pos (show 0 < V₀ / 2 by linarith)
  have hA1' : (U₀ - U) * n74_b_gA (U₀ / 2) ≤ h * n74_b_gA (U₀ / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hg1.le
  have hA2' : (V₀ - V) * n74_b_gA (V₀ / 2) ≤ h * n74_b_gA (V₀ / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hg2.le
  -- the quadratic part
  set h₁ := U₀ - U
  set h₂ := V₀ - V
  have h10 : 0 ≤ h₁ := by simp only [h₁]; linarith
  have h20 : 0 ≤ h₂ := by simp only [h₂]; linarith
  have h11 : h₁ ≤ h := by simp only [h₁]; linarith
  have h21 : h₂ ≤ h := by simp only [h₂]; linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hQ : n74_b_Q a b c U V - n74_b_Q a b c U₀ V₀ ≤
      ((a * U₀ + |(b : ℝ)| * (U₀ + V₀) + c * V₀) + (a + 2 * |(b : ℝ)| + c)) * h := by
    have eU : U = U₀ - h₁ := by simp only [h₁]; ring
    have eV : V = V₀ - h₂ := by simp only [h₂]; ring
    rw [eU, eV]
    unfold n74_b_Q
    have e : ((a : ℝ) * (U₀ - h₁) ^ 2 + 2 * b * (U₀ - h₁) * (V₀ - h₂) + c * (V₀ - h₂) ^ 2) / 2 -
        (a * U₀ ^ 2 + 2 * b * U₀ * V₀ + c * V₀ ^ 2) / 2 =
        -(a * U₀ * h₁) - b * (U₀ * h₂ + V₀ * h₁) - c * V₀ * h₂ +
          (a * h₁ ^ 2 + 2 * b * h₁ * h₂ + c * h₂ ^ 2) / 2 := by ring
    rw [e]
    have hb1 : -((b : ℝ) * (U₀ * h₂ + V₀ * h₁)) ≤ |(b : ℝ)| * (U₀ + V₀) * h := by
      have : |(b : ℝ) * (U₀ * h₂ + V₀ * h₁)| ≤ |(b : ℝ)| * (U₀ + V₀) * h := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ U₀ * h₂ + V₀ * h₁), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith
      linarith [neg_abs_le ((b : ℝ) * (U₀ * h₂ + V₀ * h₁))]
    have hp : h₁ * h₂ ≤ h := by
      have := mul_le_mul h11 (h21.trans hh1) h20 hh; linarith
    have hb2a : (b : ℝ) * (h₁ * h₂) ≤ |(b : ℝ)| * (h₁ * h₂) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hb2b : |(b : ℝ)| * (h₁ * h₂) ≤ |(b : ℝ)| * h := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have hp1 : h₁ * h₁ ≤ h := by
      have := mul_le_mul h11 (h11.trans hh1) h10 hh; linarith
    have hp2 : h₂ * h₂ ≤ h := by
      have := mul_le_mul h21 (h21.trans hh1) h20 hh; linarith
    have hq1 : (a : ℝ) * (h₁ * h₁) ≤ a * h := mul_le_mul_of_nonneg_left hp1 ha'.le
    have hq2 : (c : ℝ) * (h₂ * h₂) ≤ c * h := mul_le_mul_of_nonneg_left hp2 hc'.le
    have : 0 ≤ (a : ℝ) * U₀ * h₁ := by positivity
    have : 0 ≤ (c : ℝ) * V₀ * h₂ := by positivity
    have e2 : ((a : ℝ) * h₁ ^ 2 + 2 * b * h₁ * h₂ + c * h₂ ^ 2) / 2 =
        ((a : ℝ) * (h₁ * h₁) + 2 * (b * (h₁ * h₂)) + c * (h₂ * h₂)) / 2 := by ring
    rw [e2]
    have : 0 ≤ (a : ℝ) * U₀ * h := by positivity
    have : 0 ≤ (c : ℝ) * V₀ * h := by positivity
    have : 0 ≤ |(b : ℝ)| * h := by positivity
    have : 0 ≤ (a : ℝ) * h := by positivity
    have : 0 ≤ (c : ℝ) * h := by positivity
    linarith
  unfold n74_b_He
  linarith

end MockTheta.N74
