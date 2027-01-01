module

public import MockTheta.N77AB3Frame
public import MockTheta.N71DPer
public import MockTheta.N71DT230a
import Mathlib.Tactic

/-!
# The circle method for `OE(n)` (v232 Theorem 243): the frame

`OE(n)` are the coefficients of `𝒪(q) = Σ q^{m(m+1)/2}/(q²; q²)_m` (`V215.oeF`). With
`F(θ) = g₁(t − iθ)e^{n(t−iθ)}`, `g₁(τ) = 𝒪(e^{−τ})`:
* Cauchy's formula `OE(n) = (1/2π)∫_a^{a+2π} F(θ)dθ` (`n77_ag1_cauchy`);
* the split of the circle into the sectors of half-width `Λt` at `θ = 0, π` and `λt` at
  `θ = π/2, 3π/2` (`Λ = √224`, `λ = √15`) and the rest, where Theorem 230 (a) of v217 applies
  (`n77_ag1_split`, `n77_ag1_rest_bound`);
* the sectors in the variable `τ = t(1 + iσ)`: at `q = 1` the integrand `g₁(τ)e^{nτ}`; at
  `q = −1`, by `𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ)`, the function
  `(−1)ⁿ(½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ))e^{nτ}`; at `q = ±i` the functions
  `(−i)ⁿ𝒪(ie^{−τ})e^{nτ}` and its conjugate at `−σ`.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V215 MockTheta.N71

/-- The integrand `F(θ) = g₁(t − iθ)e^{n(t−iθ)}` of Cauchy's formula for `OE(n)`. -/
def n77_ag1_F (t : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))

lemma n77_ag1_continuous_F {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (n77_ag1_F t n) := by
  have h : Continuous fun θ : ℝ ↦ gc 1 ((t : ℂ) - θ * I) :=
    (continuousOn_gc' (by simp)).comp_continuous (by fun_prop) fun θ ↦ by
      change 0 < ((t : ℂ) - θ * I).re; simpa using ht
  unfold n77_ag1_F; fun_prop

/-- **Cauchy's formula** for `OE(n)`. -/
theorem n77_ag1_cauchy {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) :
    (OE n : ℂ) = (2 * π)⁻¹ * ∫ θ in a..a + 2 * π, n77_ag1_F t n θ := by
  rw [QSeries.Analytic.coeff_eq_integral_exp (c := fun m ↦ (OE m : ℂ)) (f := oeF)
    (fun x hx ↦ hasSum_OE hx) ht a n]
  congr 2
  funext θ
  rw [n77_ag1_F, n71_d_oeF_eq_gc (by simpa using ht)]

/-- **The split of the circle**: if `|F| ≤ M` on the rest, then
`|OE(n) − (2π)^{−1}(S₁ + S_i + S_{−1} + S_{−i})| ≤ M`. -/
lemma n77_ag1_split {n : ℕ} {t M : ℝ} (ht : 0 < t) (htl : (√224 + √15) * t ≤ π / 2)
    (hM : ∀ θ, θ ∈ Icc (√224 * t) (π / 2 - √15 * t) ∪ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
      Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪ Icc (3 * π / 2 + √15 * t) (2 * π - √224 * t) →
      ‖n77_ag1_F t n θ‖ ≤ M) :
    ‖(OE n : ℂ) - (2 * π : ℂ)⁻¹ *
        ((∫ θ in (-(√224 * t))..(√224 * t), n77_ag1_F t n θ) +
          (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n77_ag1_F t n θ) +
          (∫ θ in (π - √224 * t)..(π + √224 * t), n77_ag1_F t n θ) +
          ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n77_ag1_F t n θ)‖ ≤ M := by
  have hπ := Real.pi_pos
  have hL : 0 ≤ √224 * t := by positivity
  have hl : 0 ≤ √15 * t := by positivity
  set a := -(√224 * t)
  have hc := n77_ag1_cauchy ht a n
  have hi : ∀ x y, IntervalIntegrable (n77_ag1_F t n) volume x y := fun x y ↦
    (n77_ag1_continuous_F ht n).intervalIntegrable x y
  set F := n77_ag1_F t n
  have e8 : a + 2 * π = 2 * π - √224 * t := by simp only [a]; ring
  have hsplit : ∫ θ in a..a + 2 * π, F θ =
      (∫ θ in a..(√224 * t), F θ) + (∫ θ in (√224 * t)..(π / 2 - √15 * t), F θ) +
      (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), F θ) +
      (∫ θ in (π / 2 + √15 * t)..(π - √224 * t), F θ) +
      (∫ θ in (π - √224 * t)..(π + √224 * t), F θ) +
      (∫ θ in (π + √224 * t)..(3 * π / 2 - √15 * t), F θ) +
      (∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), F θ) +
      (∫ θ in (3 * π / 2 + √15 * t)..(2 * π - √224 * t), F θ) := by
    rw [e8]
    simp only [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [hsplit] at hc
  set P1 := ∫ θ in (√224 * t)..(π / 2 - √15 * t), F θ
  set P2 := ∫ θ in (π / 2 + √15 * t)..(π - √224 * t), F θ
  set P3 := ∫ θ in (π + √224 * t)..(3 * π / 2 - √15 * t), F θ
  set P4 := ∫ θ in (3 * π / 2 + √15 * t)..(2 * π - √224 * t), F θ
  have he : (OE n : ℂ) - (2 * π : ℂ)⁻¹ *
      ((∫ θ in a..(√224 * t), F θ) +
        (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), F θ) +
        (∫ θ in (π - √224 * t)..(π + √224 * t), F θ) +
        ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), F θ) =
      (2 * π : ℂ)⁻¹ * (P1 + P2 + P3 + P4) := by
    rw [hc]; push_cast; field_simp; ring
  rw [he]
  have hb : ∀ {x y : ℝ}, x ≤ y → (∀ θ ∈ Icc x y, ‖F θ‖ ≤ M) →
      ‖∫ θ in x..y, F θ‖ ≤ M * (y - x) := by
    intro x y hxy hxyM
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (fun θ hθ ↦ hxyM θ (by rw [uIoc_of_le hxy] at hθ; exact ⟨hθ.1.le, hθ.2⟩))
    rwa [abs_of_nonneg (by linarith)] at this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (π / 2 + √15 * t) (Or.inl (Or.inl (Or.inr
    ⟨le_rfl, by linarith⟩))))
  have h1 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inl (Or.inl (Or.inl hθ)))
  have h2 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inl (Or.inl (Or.inr hθ)))
  have h3 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inl (Or.inr hθ))
  have h4 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inr hθ)
  rw [norm_mul, norm_inv]
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos hπ]
  rw [hn2]
  have hsum : ‖P1 + P2 + P3 + P4‖ ≤ M * (2 * π) := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_))
    nlinarith
  calc (2 * π)⁻¹ * ‖P1 + P2 + P3 + P4‖ ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

/-- The rest: `|F| ≤ e^{π²/(180t) + Ct^{−1/2}log(1/t) + nt}` (Theorem 230 (a) of v217). -/
lemma n77_ag1_rest_bound :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ (n : ℕ) (t θ : ℝ), 0 < t → t ≤ t₀ → (√224 + √15) * t ≤ π / 2 →
      θ ∈ Icc (√224 * t) (π / 2 - √15 * t) ∪ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
        Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪ Icc (3 * π / 2 + √15 * t) (2 * π - √224 * t) →
      ‖n77_ag1_F t n θ‖ ≤
        Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t) + n * t) := by
  obtain ⟨t₀, ht₀, C, hC⟩ := n71_d_T230a
  refine ⟨t₀, ht₀, C, fun n t θ ht htt htl hθ ↦ ?_⟩
  obtain ⟨c0, c1, c2⟩ := n77_ab3_rest_cond ht htl hθ
  have h := hC t θ ht htt c0 c1 c2
  rw [n77_ag1_F, norm_mul, Real.exp_add, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) - θ * I)).re = n * t := by simp
  rw [hre]
  gcongr

/-! ### The sectors in the variable `τ = t(1 + iσ)` -/

/-- `∫_{θ_c−μt}^{θ_c+μt} F = t∫_{−μ}^{μ} F(θ_c − tσ)dσ`. -/
lemma n77_ag1_sector_sub {t : ℝ} (ht : 0 < t) (n : ℕ) (c μ : ℝ) :
    ∫ θ in (c - μ * t)..(c + μ * t), n77_ag1_F t n θ =
      (t : ℂ) * ∫ σ in (-μ)..μ, n77_ag1_F t n (c - t * σ) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := -μ) (b := μ) (n77_ag1_F t n)
    (c := t) ht.ne' c
  rw [show c - t * μ = c - μ * t by ring, show c - t * -μ = c + μ * t by ring] at h
  rw [h, Complex.real_smul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast; field_simp

/-- At `q = 1`: `F(−tσ) = g₁(τ)e^{nτ}`. -/
lemma n77_ag1_F_one (t : ℝ) (n : ℕ) (σ : ℝ) :
    n77_ag1_F t n (0 - t * σ) = gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) := by
  rw [n77_ag1_F, n77_ab3_arg]; push_cast; ring_nf

/-- At `q = −1`: `F(π − tσ) = (−1)ⁿ(½(1 + i)g_i(τ)e^{nτ} + ½(1 − i)g_{−i}(τ)e^{nτ})`. -/
lemma n77_ag1_F_minus {t : ℝ} (ht : 0 < t) (n : ℕ) (σ : ℝ) :
    n77_ag1_F t n (π - t * σ) = (-1) ^ n *
      ((1 + I) / 2 * gc I ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))) +
        (1 - I) / 2 * gc (-I) ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))) := by
  have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  rw [n77_ag1_F, n77_ab3_arg, gc_sub_pi_I hre]
  have he : cexp (n * ((t : ℂ) * (1 + σ * I) - π * I)) =
      (-1) ^ n * cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    have h1 : cexp (n * (-(π * I))) = (-1) ^ n := by
      rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; simp
    rw [show (n : ℂ) * ((t : ℂ) * (1 + σ * I) - π * I) =
      n * ((t : ℂ) * (1 + σ * I)) + n * (-(π * I)) by ring, Complex.exp_add, h1]; ring
  rw [he]; ring

/-- `𝒪(ie^{−τ}) = g₁(τ − iπ/2)`. -/
lemma n77_ag1_oeF_I {τ : ℂ} (hτ : 0 < τ.re) :
    oeF (I * cexp (-τ)) = gc 1 (τ - (π / 2 : ℝ) * I) := by
  have hre : 0 < (τ - (π / 2 : ℝ) * I).re := by simpa using hτ
  rw [← n71_d_oeF_eq_gc hre]
  congr 1
  rw [show -(τ - (π / 2 : ℝ) * I) = -τ + (π / 2 : ℝ) * I by ring, Complex.exp_add]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]; ring

/-- At `q = i`: `F(π/2 − tσ) = (−i)ⁿ𝒪(ie^{−τ})e^{nτ}`. -/
lemma n77_ag1_F_i {t : ℝ} (ht : 0 < t) (n : ℕ) (σ : ℝ) :
    n77_ag1_F t n (π / 2 - t * σ) = (-I) ^ n *
      (oeF (I * cexp (-((t : ℂ) * (1 + σ * I)))) * cexp (n * ((t : ℂ) * (1 + σ * I)))) := by
  have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  rw [n77_ag1_F, n77_ab3_arg, n77_ag1_oeF_I hre]
  have e2 : cexp (n * ((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I)) =
      (-I) ^ n * cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    have h1 : cexp (n * (-((π / 2 : ℝ) * I))) = (-I) ^ n := by
      rw [Complex.exp_nat_mul, Complex.exp_neg]; push_cast
      rw [Complex.exp_pi_div_two_mul_I, inv_I]
    rw [show (n : ℂ) * ((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I) =
      n * ((t : ℂ) * (1 + σ * I)) + n * (-((π / 2 : ℝ) * I)) by ring, Complex.exp_add, h1]
    ring
  rw [e2]; ring

/-- At `q = −i`: `F(3π/2 − tσ)` is the conjugate of `F(π/2 + tσ)`. -/
lemma n77_ag1_F_negi {t : ℝ} (ht : 0 < t) (n : ℕ) (σ : ℝ) :
    n77_ag1_F t n (3 * π / 2 - t * σ) = starRingEnd ℂ (n77_ag1_F t n (π / 2 - t * (-σ))) := by
  have hp : gc 1 ((t : ℂ) - ((3 * π / 2 - t * σ : ℝ) : ℂ) * I) =
      gc 1 ((t : ℂ) - ((-(π / 2 - t * -σ) : ℝ) : ℂ) * I) := by
    rw [show (t : ℂ) - ((3 * π / 2 - t * σ : ℝ) : ℂ) * I =
      (t : ℂ) - ((-(π / 2 - t * -σ) : ℝ) : ℂ) * I + (-(2 * π * I)) by push_cast; ring]
    rw [← n71_d_oeF_eq_gc (by simpa using ht), ← n71_d_oeF_eq_gc (by simpa using ht),
      neg_add, Complex.exp_add, neg_neg, Complex.exp_two_pi_mul_I, mul_one]
  have hc : gc 1 ((t : ℂ) - ((-(π / 2 - t * -σ) : ℝ) : ℂ) * I) =
      starRingEnd ℂ (gc 1 ((t : ℂ) - ((π / 2 - t * -σ : ℝ) : ℂ) * I)) := by
    rw [← gc_conj]; congr 1
    · simp
    · simp [Complex.conj_ofReal, map_ofNat]; ring
  have he : cexp (n * ((t : ℂ) - ((3 * π / 2 - t * σ : ℝ) : ℂ) * I)) =
      starRingEnd ℂ (cexp (n * ((t : ℂ) - ((π / 2 - t * -σ : ℝ) : ℂ) * I))) := by
    rw [← Complex.exp_conj]
    rw [show (n : ℂ) * ((t : ℂ) - ((3 * π / 2 - t * σ : ℝ) : ℂ) * I) =
      starRingEnd ℂ (n * ((t : ℂ) - ((π / 2 - t * -σ : ℝ) : ℂ) * I)) + n * (-(2 * π * I)) by
        simp [Complex.conj_ofReal, map_ofNat]; ring]
    rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp
  rw [n77_ag1_F, n77_ag1_F, hp, hc, he, map_mul]

end MockTheta.N77
