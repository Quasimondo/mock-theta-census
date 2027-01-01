module

public import MockTheta.N77AB1P403b
public import MockTheta.Theorem195
public import MockTheta.Z2V224
public import QSeries.Analytic.PowerSeriesCauchyExp
import Mathlib.Tactic

/-!
# The circle method for `g(n)` (v285 Theorem 329): the frame

`g(n)` are the coefficients of `G(−1; q) = Σ (−1)^m q^{m(m+1)/2}/(q²; q²)_m` (`V224.zf_g`). With
`F(θ) = g_{−1}(t − iθ)e^{n(t−iθ)}`, `g_{−1}(τ) = G(−1; e^{−τ})`:
* Cauchy's formula `g(n) = (1/2π)∫_a^{a+2π} F(θ)dθ` (`n77_ab3_cauchy`);
* the split of the circle into the sectors of half-width `Λt` at `θ = 0, π` and `λt` at
  `θ = π/2, 3π/2` (`Λ = √224`, `λ = √15`) and the rest, where Lemma P403 (3) applies
  (`n77_ab3_split`, `n77_ab3_rest_bound`);
* the sectors in the variable `τ = t(1 + iσ)` (`θ = θ_c − tσ`): at `q = 1` the integrand
  `g_{−1}(τ)e^{nτ}`; at `q = −1`, by Lemma P284 (c) of v224,
  `(−1)ⁿ(Gm(σ) + conj Gm(−σ))` with `Gm(σ) = ½(1 − i)g_i(τ)e^{nτ}`; at `q = ±i` the functions
  `(−i)ⁿG(−1; ie^{−τ})e^{nτ}` and its conjugate at `−σ` (`n77_ab3_sector_*`).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V224

/-- The integrand `F(θ) = g_{−1}(t − iθ)e^{n(t−iθ)}` of Cauchy's formula for `g(n)`. -/
def n77_ab3_F (t : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  gc (-1) ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))

lemma n77_ab3_continuous_F {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (n77_ab3_F t n) := by
  have h : Continuous fun θ : ℝ ↦ gc (-1) ((t : ℂ) - θ * I) :=
    (continuousOn_gc' (by simp)).comp_continuous (by fun_prop) fun θ ↦ by
      change 0 < ((t : ℂ) - θ * I).re; simpa using ht
  unfold n77_ab3_F; fun_prop

/-- **Cauchy's formula** for `g(n)`. -/
theorem n77_ab3_cauchy {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) :
    (zf_g n : ℂ) = (2 * π)⁻¹ * ∫ θ in a..a + 2 * π, n77_ab3_F t n θ := by
  rw [QSeries.Analytic.coeff_eq_integral_exp (c := fun m ↦ (zf_g m : ℂ)) (f := Gs (-1))
    (fun x hx ↦ zf_hasSum_g hx) ht a n]
  congr 2
  funext θ
  rw [n77_ab3_F, n77_ab1_Gs_eq_gc (by simpa using ht)]

/-! ### The split of the circle -/

/-- If `d ≤ y − pm ≤ p − d` for one integer `m`, then `d ≤ |y − pk|` for every integer `k`
(`N71.n71_f_dist`). -/
lemma n77_ab3_dist {y p d : ℝ} (hp : 0 < p) (m : ℤ) (h1 : d ≤ y - p * m)
    (h2 : y - p * m ≤ p - d) : ∀ k : ℤ, d ≤ |y - p * k| := by
  intro k
  rcases le_or_gt k m with hk | hk
  · have : (k : ℝ) ≤ m := by exact_mod_cast hk
    have : 0 ≤ p * ((m : ℝ) - k) := mul_nonneg hp.le (by linarith)
    exact le_trans (by nlinarith) (le_abs_self _)
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have : p ≤ p * ((k : ℝ) - m) := by nlinarith
    exact le_trans (by nlinarith) (neg_le_abs _)

/-- The points of the rest satisfy the conditions of Lemma P403 (3). -/
lemma n77_ab3_rest_cond {t θ : ℝ} (ht : 0 < t) (htl : (√224 + √15) * t ≤ π / 2)
    (hθ : θ ∈ Icc (√224 * t) (π / 2 - √15 * t) ∪ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
      Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪ Icc (3 * π / 2 + √15 * t) (2 * π - √224 * t)) :
    (∀ k : ℤ, √224 * t ≤ |θ - 2 * π * k|) ∧ (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) ∧
      (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) := by
  have hπ := Real.pi_pos
  have hL : 0 ≤ √224 * t := by positivity
  have hl : 0 ≤ √15 * t := by positivity
  have hLl : √15 * t ≤ √224 * t :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) ht.le
  have h0 : ∀ k : ℤ, |θ - 2 * π * k| = |θ - 0 - 2 * π * k| := fun k ↦ by ring_nf
  simp only [h0]
  rcases hθ with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · refine ⟨n77_ab3_dist (by positivity) 0 ?_ ?_, n77_ab3_dist (by positivity) (-1) ?_ ?_,
      n77_ab3_dist hπ (-1) ?_ ?_⟩ <;> push_cast <;> linarith
  · refine ⟨n77_ab3_dist (by positivity) 0 ?_ ?_, n77_ab3_dist (by positivity) (-1) ?_ ?_,
      n77_ab3_dist hπ 0 ?_ ?_⟩ <;> push_cast <;> linarith
  · refine ⟨n77_ab3_dist (by positivity) 0 ?_ ?_, n77_ab3_dist (by positivity) 0 ?_ ?_,
      n77_ab3_dist hπ 0 ?_ ?_⟩ <;> push_cast <;> linarith
  · refine ⟨n77_ab3_dist (by positivity) 0 ?_ ?_, n77_ab3_dist (by positivity) 0 ?_ ?_,
      n77_ab3_dist hπ 1 ?_ ?_⟩ <;> push_cast <;> linarith

/-- **The split of the circle**: if `|F| ≤ M` on the rest, then
`|g(n) − (2π)^{−1}(S₁ + S_i + S_{−1} + S_{−i})| ≤ M`. -/
lemma n77_ab3_split {n : ℕ} {t M : ℝ} (ht : 0 < t) (htl : (√224 + √15) * t ≤ π / 2)
    (hM : ∀ θ, θ ∈ Icc (√224 * t) (π / 2 - √15 * t) ∪ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
      Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪ Icc (3 * π / 2 + √15 * t) (2 * π - √224 * t) →
      ‖n77_ab3_F t n θ‖ ≤ M) :
    ‖(zf_g n : ℂ) - (2 * π : ℂ)⁻¹ *
        ((∫ θ in (-(√224 * t))..(√224 * t), n77_ab3_F t n θ) +
          (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n77_ab3_F t n θ) +
          (∫ θ in (π - √224 * t)..(π + √224 * t), n77_ab3_F t n θ) +
          ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n77_ab3_F t n θ)‖ ≤ M := by
  have hπ := Real.pi_pos
  have hL : 0 ≤ √224 * t := by positivity
  have hl : 0 ≤ √15 * t := by positivity
  set a := -(√224 * t)
  have hc := n77_ab3_cauchy ht a n
  have hi : ∀ x y, IntervalIntegrable (n77_ab3_F t n) volume x y := fun x y ↦
    (n77_ab3_continuous_F ht n).intervalIntegrable x y
  set F := n77_ab3_F t n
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
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have he : (zf_g n : ℂ) - (2 * π : ℂ)⁻¹ *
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

/-- The rest: `|F| ≤ e^{π²/(180t) + Ct^{−1/2}log(1/t) + nt}` (Lemma P403 (3)). -/
lemma n77_ab3_rest_bound :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ (n : ℕ) (t θ : ℝ), 0 < t → t ≤ t₀ → (√224 + √15) * t ≤ π / 2 →
      θ ∈ Icc (√224 * t) (π / 2 - √15 * t) ∪ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
        Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪ Icc (3 * π / 2 + √15 * t) (2 * π - √224 * t) →
      ‖n77_ab3_F t n θ‖ ≤
        Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t) + n * t) := by
  obtain ⟨t₀, ht₀, C, hC⟩ := n77_ab1_P403c
  refine ⟨t₀, ht₀, C, fun n t θ ht htt htl hθ ↦ ?_⟩
  obtain ⟨c0, c1, c2⟩ := n77_ab3_rest_cond ht htl hθ
  have h := hC t θ ht htt c0 c1 c2
  rw [show -(t : ℂ) + θ * I = -((t : ℂ) - θ * I) by ring,
    n77_ab1_Gs_eq_gc (by simpa using ht)] at h
  rw [n77_ab3_F, norm_mul, Real.exp_add, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) - θ * I)).re = n * t := by simp
  rw [hre]
  gcongr

/-! ### The sectors in the variable `τ = t(1 + iσ)` -/

/-- `∫_{θ_c−μt}^{θ_c+μt} F = t∫_{−μ}^{μ} F(θ_c − tσ)dσ`. -/
lemma n77_ab3_sector_sub {t : ℝ} (ht : 0 < t) (n : ℕ) (c μ : ℝ) :
    ∫ θ in (c - μ * t)..(c + μ * t), n77_ab3_F t n θ =
      (t : ℂ) * ∫ σ in (-μ)..μ, n77_ab3_F t n (c - t * σ) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := -μ) (b := μ) (n77_ab3_F t n)
    (c := t) ht.ne' c
  rw [show c - t * μ = c - μ * t by ring, show c - t * -μ = c + μ * t by ring] at h
  rw [h, Complex.real_smul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast; field_simp

lemma n77_ab3_arg (t c σ : ℝ) :
    (t : ℂ) - ((c - t * σ : ℝ) : ℂ) * I = (t : ℂ) * (1 + σ * I) - c * I := by
  push_cast; ring

/-- At `q = 1`: `F(−tσ) = g_{−1}(τ)e^{nτ}`. -/
lemma n77_ab3_F_one (t : ℝ) (n : ℕ) (σ : ℝ) :
    n77_ab3_F t n (0 - t * σ) = gc (-1) ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) := by
  rw [n77_ab3_F, n77_ab3_arg]; push_cast; ring_nf

/-- `g_{−1}(τ − πi) = ½(1 − i)g_i(τ) + ½(1 + i)g_{−i}(τ)` (Lemma P284 (c) of v224). -/
lemma n77_ab3_gcm_sub_pi_I {τ : ℂ} (hτ : 0 < τ.re) :
    gc (-1) (τ - π * I) = (1 - I) / 2 * gc I τ + (1 + I) / 2 * gc (-I) τ := by
  have hI : ‖I‖ ≤ 1 := by simp
  have hI' : ‖-I‖ ≤ 1 := by simp
  rw [gc, gc, gc, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_gc hI hτ).mul_left _).tsum_add ((summable_gc hI' hτ).mul_left _)]
  refine tsum_congr fun k ↦ ?_
  have e1 : cexp (-(τ - π * I)) = cexp (-τ) * (-1) := by
    rw [show -(τ - π * I) = -τ + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  have e2 : cexp (-2 * (τ - π * I)) = cexp (-2 * τ) := by
    rw [show -2 * (τ - π * I) = -2 * τ + (1 : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [cexp_tri, cexp_tri, e1, e2, mul_pow, neg_one_pow_tri]
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, h.neg_pow]; ring
  · rw [h.neg_one_pow, h.neg_pow]; ring

/-- At `q = −1`: `F(π − tσ) = (−1)ⁿ(½(1 − i)g_i(τ)e^{nτ} + ½(1 + i)g_{−i}(τ)e^{nτ})`. -/
lemma n77_ab3_F_minus {t : ℝ} (ht : 0 < t) (n : ℕ) (σ : ℝ) :
    n77_ab3_F t n (π - t * σ) = (-1) ^ n *
      ((1 - I) / 2 * gc I ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))) +
        (1 + I) / 2 * gc (-I) ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))) := by
  have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  rw [n77_ab3_F, n77_ab3_arg, n77_ab3_gcm_sub_pi_I hre]
  have he : cexp (n * ((t : ℂ) * (1 + σ * I) - π * I)) =
      (-1) ^ n * cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    have h1 : cexp (n * (-(π * I))) = (-1) ^ n := by
      rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; simp
    rw [show (n : ℂ) * ((t : ℂ) * (1 + σ * I) - π * I) =
      n * ((t : ℂ) * (1 + σ * I)) + n * (-(π * I)) by ring, Complex.exp_add, h1]; ring
  rw [he]; ring

/-- At `q = i`: `F(π/2 − tσ) = (−i)ⁿG(−1; ie^{−τ})e^{nτ}`. -/
lemma n77_ab3_F_i {t : ℝ} (ht : 0 < t) (n : ℕ) (σ : ℝ) :
    n77_ab3_F t n (π / 2 - t * σ) = (-I) ^ n *
      (Gs (-1) (I * cexp (-((t : ℂ) * (1 + σ * I)))) * cexp (n * ((t : ℂ) * (1 + σ * I)))) := by
  have hre : 0 < ((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I).re := by simpa using ht
  rw [n77_ab3_F, n77_ab3_arg, ← n77_ab1_Gs_eq_gc hre]
  have e1 : cexp (-((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I)) =
      I * cexp (-((t : ℂ) * (1 + σ * I))) := by
    rw [show -((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I) =
      -((t : ℂ) * (1 + σ * I)) + (π / 2 : ℝ) * I by ring, Complex.exp_add]
    push_cast
    rw [show (π : ℂ) / 2 * I = π / 2 * I from rfl, Complex.exp_pi_div_two_mul_I]; ring
  have e2 : cexp (n * ((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I)) =
      (-I) ^ n * cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    have h1 : cexp (n * (-((π / 2 : ℝ) * I))) = (-I) ^ n := by
      rw [Complex.exp_nat_mul, Complex.exp_neg]; push_cast
      rw [Complex.exp_pi_div_two_mul_I, inv_I]
    rw [show (n : ℂ) * ((t : ℂ) * (1 + σ * I) - (π / 2 : ℝ) * I) =
      n * ((t : ℂ) * (1 + σ * I)) + n * (-((π / 2 : ℝ) * I)) by ring, Complex.exp_add, h1]
    ring
  rw [e1, e2]; ring

/-- At `q = −i`: `F(3π/2 − tσ)` is the conjugate of `F(π/2 + tσ)`. -/
lemma n77_ab3_F_negi {t : ℝ} (ht : 0 < t) (n : ℕ) (σ : ℝ) :
    n77_ab3_F t n (3 * π / 2 - t * σ) = starRingEnd ℂ (n77_ab3_F t n (π / 2 - t * (-σ))) := by
  have hre : ∀ θ : ℝ, 0 < ((t : ℂ) - θ * I).re := fun θ ↦ by simpa using ht
  have hp : gc (-1) ((t : ℂ) - ((3 * π / 2 - t * σ : ℝ) : ℂ) * I) =
      gc (-1) ((t : ℂ) - ((-(π / 2 - t * -σ) : ℝ) : ℂ) * I) := by
    rw [show (t : ℂ) - ((3 * π / 2 - t * σ : ℝ) : ℂ) * I =
      (t : ℂ) - ((-(π / 2 - t * -σ) : ℝ) : ℂ) * I + (-(2 * π * I)) by push_cast; ring]
    rw [← n77_ab1_Gs_eq_gc (by simpa using ht), ← n77_ab1_Gs_eq_gc (by simpa using ht),
      neg_add, Complex.exp_add, neg_neg, Complex.exp_two_pi_mul_I, mul_one]
  have hc : gc (-1) ((t : ℂ) - ((-(π / 2 - t * -σ) : ℝ) : ℂ) * I) =
      starRingEnd ℂ (gc (-1) ((t : ℂ) - ((π / 2 - t * -σ : ℝ) : ℂ) * I)) := by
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
  rw [n77_ab3_F, n77_ab3_F, hp, hc, he, map_mul]

end MockTheta.N77
