module

public import MockTheta.N77J8Cone
import Mathlib.Tactic

/-!
# Zwegers' indefinite theta series with null boundary vectors

Zwegers' series `n77_vv_zwegers A a b c₁ c₂` of signature `(n − 1, 1)` (`N77VZwegers`), where each
of `c₁`, `c₂` is a negative vector (`Q(c) < 0`) or a null vector (`Q(c) = 0`) and
`B(c₁, c₂) < 0`, lies in `n77_j8_linTheta n` (polynomial growth in `1/Im X`) when the shifted
lattice avoids the null hyperplanes: `|B(c, ν + a)| ≥ δ > 0` for the null `c`
(`n77_j8_zwegers_null`). For rational data (`D·Ac ∈ ℤⁿ`) this follows from `B(c, ν + a) ≠ 0` for
all `ν ∈ ℤⁿ` (`n77_j8_delta_of_rat`), which is the condition under which the series converges
absolutely.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- The exponent on the support region `B(c₁, y) ≥ 0 ≥ B(c₂, y)` for `Q(c₁), Q(c₂) ≤ 0`,
`B(c₁, c₂) < 0`, with `|B(c, y)| ≥ δ` for the null `c`: `Q(y) ≥ κ·Σᵢ|yᵢ| − K`. -/
theorem n77_j8_region {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : n77_vv_lorentz A)
    {c₁ c₂ : Fin n → ℝ} (hq₁ : n77_vv_Q A c₁ ≤ 0) (hq₂ : n77_vv_Q A c₂ ≤ 0)
    (hb : n77_vv_B A c₁ c₂ < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ K : ℝ, 0 < κ ∧ ∀ y : Fin n → ℝ, 0 ≤ n77_vv_B A c₁ y → n77_vv_B A c₂ y ≤ 0 →
      (n77_vv_Q A c₁ = 0 → δ ≤ |n77_vv_B A c₁ y|) →
      (n77_vv_Q A c₂ = 0 → δ ≤ |n77_vv_B A c₂ y|) → κ * ∑ i, |y i| ≤ n77_vv_Q A y + K := by
  rcases eq_or_lt_of_le hq₂ with h₂ | h₂
  · -- `c₂` null
    obtain ⟨κ, K, hκ, h⟩ := n77_j8_null_core hA hq₁ h₂ hb hδ
    refine ⟨κ, K, hκ, fun y hy₁ hy₂ hn₁ hn₂ ↦ h y hy₁ ?_ fun h0 ↦ ?_⟩
    · have := hn₂ h₂; rw [abs_of_nonpos hy₂] at this; linarith
    · have := hn₁ h0; rwa [abs_of_nonneg hy₁] at this
  rcases eq_or_lt_of_le hq₁ with h₁ | h₁
  · -- `c₁` null, `c₂` negative: the core lemma for `(c₂, c₁)` at `−y`
    have hb' : n77_vv_B A c₂ c₁ < 0 := by rw [n77_vv_B_symm hA.1]; exact hb
    obtain ⟨κ, K, hκ, h⟩ := n77_j8_null_core hA hq₂ h₁ hb' hδ
    refine ⟨κ, K, hκ, fun y hy₁ hy₂ hn₁ _ ↦ ?_⟩
    have hδ₁ : δ ≤ n77_vv_B A c₁ y := by
      have := hn₁ h₁; rwa [abs_of_nonneg hy₁] at this
    have := h (-y) (by rw [n77_j8_B_neg]; linarith) (by rw [n77_j8_B_neg]; linarith)
      (fun h0 ↦ absurd h0 h₂.ne)
    simpa [n77_j8_Q_neg] using this
  · -- both negative
    obtain ⟨ε₀, hε₀, hunif⟩ := n77_vv_cone_unif hA h₁ h₂ hb
    refine ⟨ε₀, ε₀ * n / 4, hε₀, fun y hy₁ hy₂ _ _ ↦ ?_⟩
    have h1 := hunif y hy₁ hy₂
    have h2 := mul_le_mul_of_nonneg_left (n77_j8_sum_abs_le y) hε₀.le
    nlinarith

/-- A boundary vector of Zwegers' series: negative, or null with the shifted lattice at
distance `≥ δ` from its null hyperplane. -/
def n77_j8_bdry {n : ℕ} (A : Fin n → Fin n → ℝ) (a c : Fin n → ℝ) (δ : ℝ) : Prop :=
  n77_vv_Q A c < 0 ∨
    (n77_vv_Q A c = 0 ∧ ∀ ν : Fin n → ℤ, δ ≤ |n77_vv_B A c (fun i ↦ ν i + a i)|)

lemma n77_j8_bdry_le {n : ℕ} {A : Fin n → Fin n → ℝ} {a c : Fin n → ℝ} {δ : ℝ}
    (h : n77_j8_bdry A a c δ) : n77_vv_Q A c ≤ 0 := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

lemma n77_j8_bdry_null {n : ℕ} {A : Fin n → Fin n → ℝ} {a c : Fin n → ℝ} {δ : ℝ}
    (h : n77_j8_bdry A a c δ) (h0 : n77_vv_Q A c = 0) (ν : Fin n → ℤ) :
    δ ≤ |n77_vv_B A c (fun i ↦ ν i + a i)| := by
  rcases h with h | h
  · exact absurd h0 h.ne
  · exact h.2 ν

/-- **Zwegers' indefinite theta series with null boundary vectors.** For a form of signature
`(n − 1, 1)` and boundary vectors `c₁`, `c₂` each negative or null (with the shifted lattice at
distance `≥ δ > 0` from the null hyperplanes) in the same component (`B(c₁, c₂) < 0`), the series
is a theta series with linear support bound. -/
theorem n77_j8_zwegers_null {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : n77_vv_lorentz A)
    {a b c₁ c₂ : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (h₁ : n77_j8_bdry A a c₁ δ)
    (h₂ : n77_j8_bdry A a c₂ δ) (h₁₂ : n77_vv_B A c₁ c₂ < 0) :
    n77_j8_linTheta n (n77_vv_zwegers A a b c₁ c₂) := by
  obtain ⟨κ, K, hκ, hreg⟩ :=
    n77_j8_region hA (n77_j8_bdry_le h₁) (n77_j8_bdry_le h₂) h₁₂ hδ
  set ρ : (Fin n → ℤ) → ℝ := fun ν ↦ (Real.sign (n77_vv_B A c₁ (fun i ↦ ν i + a i)) -
    Real.sign (n77_vv_B A c₂ (fun i ↦ ν i + a i))) / 2
  refine ⟨fun i j ↦ A i j / 2, fun i ↦ ∑ j, (A i j + A j i) * a j / 2, n77_vv_Q A a, κ,
    K + κ * ∑ i, |a i|,
    fun ν ↦ (ρ ν : ℂ) * cexp (2 * π * I * (n77_vv_B A (fun i ↦ ν i + a i) b : ℝ)),
    hκ, fun ν ↦ ?_, fun ν hν ↦ ?_, fun X _ ↦ ?_⟩
  · rw [norm_mul, show 2 * π * I * ((n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) =
      ((2 * π * n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [ρ, abs_div, abs_two]
    have := abs_sub (Real.sign (n77_vv_B A c₁ (fun i ↦ ν i + a i)))
      (Real.sign (n77_vv_B A c₂ (fun i ↦ ν i + a i)))
    linarith [n77_vv_sign_le (n77_vv_B A c₁ (fun i ↦ ν i + a i)),
      n77_vv_sign_le (n77_vv_B A c₂ (fun i ↦ ν i + a i))]
  · rw [← n77_vv_Q_shift]
    set y : Fin n → ℝ := fun i ↦ ν i + a i with hyd
    have hρ : ρ ν ≠ 0 := by
      intro h; apply hν; simp only [h, ofReal_zero, zero_mul]
    have hsg : Real.sign (n77_vv_B A c₁ y) ≠ Real.sign (n77_vv_B A c₂ y) := by
      intro h; apply hρ; simp only [ρ]; change (Real.sign (n77_vv_B A c₁ y) -
        Real.sign (n77_vv_B A c₂ y)) / 2 = 0; rw [h]; simp
    have hn₁ := n77_j8_bdry_null h₁
    have hn₂ := n77_j8_bdry_null h₂
    have hcone : κ * ∑ i, |y i| ≤ n77_vv_Q A y + K := by
      rcases n77_vv_sign_cases hsg with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
      · exact hreg y hb₁ hb₂ (fun h0 ↦ hn₁ h0 ν) (fun h0 ↦ hn₂ h0 ν)
      · have := hreg (-y) (by rw [n77_j8_B_neg]; linarith) (by rw [n77_j8_B_neg]; linarith)
          (fun h0 ↦ by rw [n77_j8_B_neg, abs_neg]; exact hn₁ h0 ν)
          (fun h0 ↦ by rw [n77_j8_B_neg, abs_neg]; exact hn₂ h0 ν)
        simpa [n77_j8_Q_neg] using this
    have hsh := n77_j8_shift_abs ν a
    have : κ * ∑ i, |(ν i : ℝ)| ≤ κ * (∑ i, |y i| + ∑ i, |a i|) :=
      mul_le_mul_of_nonneg_left hsh hκ.le
    nlinarith
  · simp only [n77_vv_zwegers]
    refine tsum_congr fun ν ↦ ?_
    rw [n77_vv_Q_shift]

/-- `B(c, y) = Σⱼ (Σᵢ Aᵢⱼcᵢ)·yⱼ`. -/
lemma n77_j8_B_row {n : ℕ} (A : Fin n → Fin n → ℝ) (c y : Fin n → ℝ) :
    n77_vv_B A c y = ∑ j, (∑ i, A i j * c i) * y j := by
  unfold n77_vv_B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

/-- The distance from `g + m` (`m ∈ ℤ`, `g + m ≠ 0`) to `0` is bounded below uniformly in `m`. -/
lemma n77_j8_int_gap (g : ℝ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ m : ℤ, g + m ≠ 0 → δ₀ ≤ |g + m| := by
  by_cases hg : g = ⌊g⌋
  · refine ⟨1, one_pos, fun m hm ↦ ?_⟩
    have e : g + m = ((⌊g⌋ + m : ℤ) : ℝ) := by rw [hg]; push_cast; simp
    rw [e] at hm ⊢
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hm)
  · have hf0 : 0 < Int.fract g := Int.fract_pos.2 hg
    have hf1 : Int.fract g < 1 := Int.fract_lt_one g
    refine ⟨min (Int.fract g) (1 - Int.fract g), lt_min hf0 (by linarith), fun m _ ↦ ?_⟩
    have e : g + m = Int.fract g + ((⌊g⌋ + m : ℤ) : ℝ) := by
      unfold Int.fract; push_cast; ring
    rcases le_or_gt 0 (⌊g⌋ + m) with hN | hN
    · have hN' : (0 : ℝ) ≤ ((⌊g⌋ + m : ℤ) : ℝ) := by exact_mod_cast hN
      rw [e, abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hN' : ((⌊g⌋ + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊g⌋ + m ≤ -1)
      rw [e, abs_of_neg (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

/-- **Rational data.** If `D·Σᵢ Aᵢⱼcᵢ ∈ ℤ` for every `j` (`D ≥ 1`) and `B(c, ν + a) ≠ 0` for every
`ν ∈ ℤⁿ`, then `|B(c, ν + a)| ≥ δ` for some `δ > 0`. -/
theorem n77_j8_delta_of_rat {n : ℕ} (A : Fin n → Fin n → ℝ) (c a : Fin n → ℝ) {D : ℕ}
    (hD : 0 < D) (hr : ∀ j, ∃ k : ℤ, (D : ℝ) * ∑ i, A i j * c i = k)
    (hne : ∀ ν : Fin n → ℤ, n77_vv_B A c (fun i ↦ ν i + a i) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : Fin n → ℤ, δ ≤ |n77_vv_B A c (fun i ↦ ν i + a i)| := by
  choose k hk using hr
  obtain ⟨δ₀, hδ₀, hgap⟩ := n77_j8_int_gap ((D : ℝ) * n77_vv_B A c a)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨δ₀ / D, by positivity, fun ν ↦ ?_⟩
  have e : (D : ℝ) * n77_vv_B A c (fun i ↦ ν i + a i) =
      (D : ℝ) * n77_vv_B A c a + ((∑ j, k j * ν j : ℤ) : ℝ) := by
    rw [n77_j8_B_row, n77_j8_B_row]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hk j]; ring
  have hne' : (D : ℝ) * n77_vv_B A c a + ((∑ j, k j * ν j : ℤ) : ℝ) ≠ 0 := by
    rw [← e]; exact mul_ne_zero hD'.ne' (hne ν)
  have h := hgap _ hne'
  rw [← e, abs_mul, abs_of_pos hD'] at h
  rw [div_le_iff₀ hD']
  linarith

end MockTheta.N77

end
