module

public import MockTheta.N74BT170d
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 5: the largest block, the phases of the window, splitting a sum

* `n74_b_central`: `|τ_{b*}| ≥ c₁t²e^{μ/(N²t)}` for `b* = (⌊U*/(N²t)⌋, ⌊V*/(N²t)⌋)`;
* `n74_b_phase2`: in the window the phases of `τ_b` lie within `1/2` of one unit;
* `n74_b_split`: `|A − Σ_{b∈W} g_b| ≤ Σ R` for `HasSum g A` and `|g_b| ≤ R_b` outside `W`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- `|e^{−a} − e^{−b}| ≤ |a − b|` for `a, b ≥ 0` (as in the Theorem 161 file). -/
lemma n74_b_abs_exp_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (by linarith)
  have e : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h1 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    linarith [Real.exp_le_one_iff.2 (show -(b - a) ≤ 0 by linarith)]
  have h2 := n55d_one_sub_exp_le (t := b - a)
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [e, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1), abs_sub_comm,
    abs_of_nonneg (by linarith)]
  nlinarith [Real.exp_pos (-a)]

/-- `e^{−x} ≤ 5040/x⁷` for `x > 0`. -/
lemma n74_b_exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 5040 / x ^ 7 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 7
  rw [Real.exp_neg]
  have hpos : 0 < x ^ 7 / (Nat.factorial 7) := by positivity
  calc (Real.exp x)⁻¹ ≤ (x ^ 7 / (Nat.factorial 7))⁻¹ := inv_anti₀ hpos h
    _ = 5040 / x ^ 7 := by simp [Nat.factorial]

/-- Splitting a sum into a finite part and a remainder. -/
lemma n74_b_split {g : ℕ × ℕ → ℂ} {A : ℂ} (hg : HasSum g A) (W : Finset (ℕ × ℕ))
    {R : ℕ × ℕ → ℝ} (hR : Summable R) (hR0 : ∀ b, 0 ≤ R b) (hle : ∀ b ∉ W, ‖g b‖ ≤ R b) :
    ‖A - ∑ b ∈ W, g b‖ ≤ ∑' b, R b := by
  classical
  have h1 : HasSum (fun b ↦ if b ∈ W then g b else 0) (∑ b ∈ W, g b) := by
    have : HasSum (fun b ↦ if b ∈ W then g b else 0)
        (∑ b ∈ W, (fun b ↦ if b ∈ W then g b else 0) b) :=
      hasSum_sum_of_ne_finset_zero (fun b hb ↦ by simp [hb])
    convert this using 1
    exact (sum_congr rfl fun b hb ↦ by simp [hb]).symm
  have h2 := hg.sub h1
  refine h2.norm_le_of_bounded hR.hasSum fun b ↦ ?_
  by_cases hb : b ∈ W
  · simp [hb, hR0 b]
  · simpa [hb] using hle b hb

/-- **The largest block.** -/
lemma n74_b_central {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {a b c : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (hae : Even a) (hce : Even c) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((2 * M : ℕ) : ℝ) ^ 2 * t ≤
        min 1 (min ((n74_b_pstar a b c).1 / 2) ((n74_b_pstar a b c).2 / 2)) →
      c₁ * t ^ 2 * Real.exp (n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 /
          (((2 * M : ℕ) : ℝ) ^ 2 * t)) ≤
        ‖n74_b_tau2 M ζ t a b c (⌊(n74_b_pstar a b c).1 / (((2 * M : ℕ) : ℝ) ^ 2 * t)⌋₊,
          ⌊(n74_b_pstar a b c).2 / (((2 * M : ℕ) : ℝ) ^ 2 * t)⌋₊)‖ := by
  have hN : 0 < 2 * M := by omega
  obtain ⟨C₀, hC₀, hge⟩ := n74_b_term_ge hN hζ (Or.inl rfl) (Or.inl rfl) a b c 0 0
    (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (Or.inl rfl)
  obtain ⟨hU₀, hV₀, -⟩ := n74_b_pstar_spec ha hc hb
  set U₀ := (n74_b_pstar a b c).1
  set V₀ := (n74_b_pstar a b c).2
  set K₀ := n74_b_gA (U₀ / 2) + n74_b_gA (V₀ / 2) +
      (a * U₀ + |(b : ℝ)| * (U₀ + V₀) + c * V₀) + (a + 2 * |(b : ℝ)| + c)
  refine ⟨Real.exp (-K₀ - 2 * C₀), Real.exp_pos _, fun t ht ht1 hh ↦ ?_⟩
  set Nr : ℝ := ((2 * M : ℕ) : ℝ) with hNr
  have hN0 : 0 < Nr := by rw [hNr]; exact_mod_cast hN
  set h := Nr ^ 2 * t with hhdef
  have hpos : 0 < h := by positivity
  set b₁ := ⌊U₀ / h⌋₊
  set b₂ := ⌊V₀ / h⌋₊
  have hb₁ : h * b₁ ≤ U₀ := by
    have := Nat.floor_le (show 0 ≤ U₀ / h by positivity)
    rw [le_div_iff₀ hpos] at this; linarith
  have hb₁' : U₀ - h ≤ h * b₁ := by
    have := Nat.lt_floor_add_one (U₀ / h)
    rw [div_lt_iff₀ hpos] at this; nlinarith
  have hb₂ : h * b₂ ≤ V₀ := by
    have := Nat.floor_le (show 0 ≤ V₀ / h by positivity)
    rw [le_div_iff₀ hpos] at this; linarith
  have hb₂' : V₀ - h ≤ h * b₂ := by
    have := Nat.lt_floor_add_one (V₀ / h)
    rw [div_lt_iff₀ hpos] at this; nlinarith
  have hh1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have hhU : h ≤ U₀ / 2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhV : h ≤ V₀ / 2 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnear := n74_b_He_near (b := b) ha hc hU₀ hV₀ hpos.le hh1 hhU hhV hb₁' hb₁ hb₂' hb₂
  have hg := hge t ht ht1 (2 * M * b₁) (2 * M * b₂)
  have eU : (((2 * M : ℕ) : ℝ)) * ((((2 * M * b₁ : ℕ) : ℝ)) * t) = h * b₁ := by
    rw [hhdef, hNr]; push_cast; ring
  have eV : (((2 * M : ℕ) : ℝ)) * ((((2 * M * b₂ : ℕ) : ℝ)) * t) = h * b₂ := by
    rw [hhdef, hNr]; push_cast; ring
  rw [eU, eV, n74_b_H_even_eq (even_two_mul M)] at hg
  simp only [Int.cast_zero, abs_zero, zero_mul, add_zero, zero_div, sub_zero] at hg
  have hτ : n74_b_tau2 M ζ t a b c (b₁, b₂) =
      n74_b_term ζ t 1 1 a b c 0 0 1 1 (2 * M * b₁, 2 * M * b₂) := rfl
  have hne : n74_b_tau2 M ζ t a b c (b₁, b₂) ≠ 0 := by
    obtain ⟨ρ, hρ, he⟩ := n74_b_tau2_eq hζ hM t hae hce b₁ b₂
    rw [he]
    exact mul_ne_zero (mul_ne_zero (n74_b_a_T_ne hζ hM ht 0 _) (n74_b_a_T_ne hζ hM ht 0 _))
      (by exact_mod_cast hρ.ne')
  rw [← hτ] at hg
  have hn0 : 0 < ‖n74_b_tau2 M ζ t a b c (b₁, b₂)‖ := norm_pos_iff.2 hne
  have hlow : n74_b_He a b c U₀ V₀ / h - K₀ - 2 * C₀ - 2 * Real.log (1 / t) ≤
      Real.log ‖n74_b_tau2 M ζ t a b c (b₁, b₂)‖ := by
    have : n74_b_He a b c U₀ V₀ / h - K₀ ≤ n74_b_He a b c (h * b₁) (h * b₂) / h := by
      rw [div_sub' hpos.ne', div_le_div_iff_of_pos_right hpos]
      nlinarith
    linarith
  have := Real.exp_le_exp.2 hlow
  rw [Real.exp_log hn0] at this
  refine le_trans (le_of_eq ?_) this
  have e1 : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  rw [e1]
  have e2 : n74_b_He a b c U₀ V₀ / h - K₀ - 2 * C₀ - 2 * -Real.log t =
      (-K₀ - 2 * C₀) + (Real.log t + Real.log t) + n74_b_He a b c U₀ V₀ / h := by ring
  rw [e2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log ht]
  ring

/-- **The phases in the window** (two variables). -/
lemma n74_b_phase2 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {a b c : ℤ}
    (hae : Even a) (hce : Even c) {U₀ V₀ ε t : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 < V₀) (hε : 0 < ε)
    (hεU : ε ≤ U₀ / 2) (hεV : ε ≤ V₀ / 2) (ht : 0 < t)
    (hEU : 2 * (n69_c_E (2 * M) + 1) * t <
      1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (U₀ / ((2 * M : ℕ) : ℝ) / 2))))
    (hEV : 2 * (n69_c_E (2 * M) + 1) * t <
      1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (V₀ / ((2 * M : ℕ) : ℝ) / 2))))
    (hdU : 32 * (n69_c_E (2 * M) + 1) * (ε / ((2 * M : ℕ) : ℝ)) ≤ ((2 * M : ℕ) : ℝ) *
      (1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (U₀ / ((2 * M : ℕ) : ℝ) / 2)))))
    (hdV : 32 * (n69_c_E (2 * M) + 1) * (ε / ((2 * M : ℕ) : ℝ)) ≤ ((2 * M : ℕ) : ℝ) *
      (1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (V₀ / ((2 * M : ℕ) : ℝ) / 2))))) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ p : ℕ × ℕ, n74_b_inW M U₀ V₀ ε t p →
      n74_b_tau2 M ζ t a b c p ≠ 0 →
      ‖n74_b_tau2 M ζ t a b c p / (‖n74_b_tau2 M ζ t a b c p‖ : ℂ) - v‖ ≤ 1 / 2 := by
  set Nr : ℝ := ((2 * M : ℕ) : ℝ) with hNr
  have hN0 : 0 < Nr := by rw [hNr]; have : 0 < 2 * M := by omega
                          exact_mod_cast this
  obtain ⟨v₁, hv₁, h₁⟩ := n74_b_phase1 hζ hM (u₀ := U₀ / Nr) (ε := ε / Nr) (t := t)
    (by positivity) (by positivity)
    (by rw [div_right_comm]; exact div_le_div_of_nonneg_right hεU hN0.le) ht hEU hdU
  obtain ⟨v₂, hv₂, h₂⟩ := n74_b_phase1 hζ hM (u₀ := V₀ / Nr) (ε := ε / Nr) (t := t)
    (by positivity) (by positivity)
    (by rw [div_right_comm]; exact div_le_div_of_nonneg_right hεV hN0.le) ht hEV hdV
  refine ⟨v₁ * v₂, by rw [norm_mul, hv₁, hv₂, one_mul], fun p hp _ ↦ ?_⟩
  have hw : ∀ (x X : ℝ), |Nr ^ 2 * x * t - X| ≤ ε → |Nr * x * t - X / Nr| ≤ ε / Nr := by
    intro x X hx
    have e : Nr * x * t - X / Nr = (Nr ^ 2 * x * t - X) / Nr := by field_simp
    rw [e, abs_div, abs_of_pos hN0]
    exact div_le_div_of_nonneg_right hx hN0.le
  have hu₁ := h₁ p.1 (hw _ _ hp.1)
  have hu₂ := h₂ p.2 (hw _ _ hp.2)
  obtain ⟨ρ, hρ, he⟩ := n74_b_tau2_eq hζ hM t hae hce p.1 p.2
  have hT₁ := n74_b_a_T_ne hζ hM ht 0 (2 * M * p.1)
  have hT₂ := n74_b_a_T_ne hζ hM ht 0 (2 * M * p.2)
  have hu : n74_b_tau2 M ζ t a b c p / (‖n74_b_tau2 M ζ t a b c p‖ : ℂ) =
      n74_b_unit (n57c_T ζ t 0 (2 * M * p.1)) * n74_b_unit (n57c_T ζ t 0 (2 * M * p.2)) := by
    rw [← n74_b_unit_mul_real hρ hT₁ hT₂, ← he]; rfl
  rw [hu]
  have e : n74_b_unit (n57c_T ζ t 0 (2 * M * p.1)) * n74_b_unit (n57c_T ζ t 0 (2 * M * p.2)) -
      v₁ * v₂ = (n74_b_unit (n57c_T ζ t 0 (2 * M * p.1)) - v₁) *
        n74_b_unit (n57c_T ζ t 0 (2 * M * p.2)) +
        v₁ * (n74_b_unit (n57c_T ζ t 0 (2 * M * p.2)) - v₂) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n74_b_norm_unit hT₂, hv₁, mul_one, one_mul]
  linarith

end MockTheta.N74
