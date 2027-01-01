module

public import MockTheta.N71FHyp
import Mathlib.Tactic

/-!
# The circle of Theorem 231 of v218: three sectors and the rest

Cauchy's formula `c(n) = (1/2π)∫θ₄(q)𝒪(q)q^{−n}dθ` (`N60.n60d_c_eq_integral`), `q = e^{−t+iθ}`,
over `[π/2 − λt, 5π/2 − λt]` is split into the sector of width `Λ = √224` at `q = −1`
(`|θ − π| ≤ Λt`), the sectors of width `λ = √15` at `q = ±i` (`|θ − π/2| ≤ λt`,
`|θ − 3π/2| ≤ λt`) and the rest (`n71_f_split`), on which Corollary 81 applies
(`n71_f_rest_cond`). The sector at `q = −1` is `2π(−1)ⁿRe[(t/2π)(1 + i)∫_{−Λ}^{Λ}θ₃(e^{−τ})g_i(τ)
e^{nτ}dσ]` (`n71_f_arc_minus`, the proof of `N60.n60d_arc_minus` for any width).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.N60

/-- If `d ≤ y − pm ≤ p − d` for one integer `m`, then `d ≤ |y − pk|` for every integer `k`. -/
lemma n71_f_dist {y p d : ℝ} (hp : 0 < p) (m : ℤ) (h1 : d ≤ y - p * m) (h2 : y - p * m ≤ p - d) :
    ∀ k : ℤ, d ≤ |y - p * k| := by
  intro k
  rcases le_or_gt k m with hk | hk
  · have : (k : ℝ) ≤ m := by exact_mod_cast hk
    have : 0 ≤ p * ((m : ℝ) - k) := mul_nonneg hp.le (by linarith)
    exact le_trans (by nlinarith) (le_abs_self _)
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have : p ≤ p * ((k : ℝ) - m) := by nlinarith
    exact le_trans (by nlinarith) (neg_le_abs _)

/-- The points of the rest satisfy the conditions of Corollary 81. -/
lemma n71_f_rest_cond {t θ : ℝ} (ht : 0 < t) (htl : (√224 + √15) * t ≤ π / 2)
    (hθ : θ ∈ Icc (π / 2 + √15 * t) (π - √224 * t) ∪ Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪
      Icc (3 * π / 2 + √15 * t) (5 * π / 2 - √15 * t)) :
    (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) ∧ (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) := by
  have hπ := Real.pi_pos
  have hL : 0 ≤ √224 * t := by positivity
  have hl : 0 ≤ √15 * t := by positivity
  have hLl : √15 * t ≤ √224 * t :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) ht.le
  rcases hθ with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · refine ⟨n71_f_dist (by positivity) (-1) ?_ ?_, n71_f_dist hπ 0 ?_ ?_⟩ <;> push_cast <;>
      linarith
  · refine ⟨n71_f_dist (by positivity) 0 ?_ ?_, n71_f_dist hπ 0 ?_ ?_⟩ <;> push_cast <;>
      linarith
  · refine ⟨n71_f_dist (by positivity) 0 ?_ ?_, n71_f_dist hπ 1 ?_ ?_⟩ <;> push_cast <;>
      linarith

/-- **The split of the circle**: if `|θ₄𝒪q^{−n}| ≤ M` on the rest, then
`|c(n) − (2π)^{−1}(A_i + A_{−1} + A_{−i})| ≤ M`. -/
lemma n71_f_split {n : ℕ} {t M : ℝ} (ht : 0 < t) (htl : (√224 + √15) * t ≤ π / 2)
    (hM : ∀ θ, θ ∈ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
      Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪
      Icc (3 * π / 2 + √15 * t) (5 * π / 2 - √15 * t) → ‖n60d_F t n θ‖ ≤ M) :
    ‖(N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ *
        ((∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ) +
          (∫ θ in (π - √224 * t)..(π + √224 * t), n60d_F t n θ) +
          ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n60d_F t n θ)‖ ≤ M := by
  have hπ := Real.pi_pos
  have hL : 0 ≤ √224 * t := by positivity
  have hl : 0 ≤ √15 * t := by positivity
  set a := π / 2 - √15 * t
  have hc := N60.n60d_c_eq_integral ht a n
  have hi : ∀ x y, IntervalIntegrable (n60d_F t n) volume x y := fun x y ↦
    (n60d_continuous_F ht n).intervalIntegrable x y
  have hF : (∫ θ in a..a + 2 * π,
      N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * gc 1 ((t : ℂ) - θ * I) *
        cexp (n * ((t : ℂ) - θ * I))) = ∫ θ in a..a + 2 * π, n60d_F t n θ := by
    simp only [n60d_F, cI, mul_assoc]
  rw [hF] at hc
  have e6 : a + 2 * π = 5 * π / 2 - √15 * t := by simp only [a]; ring
  have hsplit : ∫ θ in a..a + 2 * π, n60d_F t n θ =
      (∫ θ in a..(π / 2 + √15 * t), n60d_F t n θ) +
      (∫ θ in (π / 2 + √15 * t)..(π - √224 * t), n60d_F t n θ) +
      (∫ θ in (π - √224 * t)..(π + √224 * t), n60d_F t n θ) +
      (∫ θ in (π + √224 * t)..(3 * π / 2 - √15 * t), n60d_F t n θ) +
      (∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n60d_F t n θ) +
      (∫ θ in (3 * π / 2 + √15 * t)..(5 * π / 2 - √15 * t), n60d_F t n θ) := by
    rw [e6]
    simp only [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [hsplit] at hc
  set P2 := ∫ θ in (π / 2 + √15 * t)..(π - √224 * t), n60d_F t n θ
  set P4 := ∫ θ in (π + √224 * t)..(3 * π / 2 - √15 * t), n60d_F t n θ
  set P6 := ∫ θ in (3 * π / 2 + √15 * t)..(5 * π / 2 - √15 * t), n60d_F t n θ
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have he : (N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ *
      ((∫ θ in a..(π / 2 + √15 * t), n60d_F t n θ) +
        (∫ θ in (π - √224 * t)..(π + √224 * t), n60d_F t n θ) +
        ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n60d_F t n θ) =
      (2 * π : ℂ)⁻¹ * (P2 + P4 + P6) := by
    rw [hc]; push_cast; field_simp; ring
  rw [he]
  have hb : ∀ {x y : ℝ}, x ≤ y → (∀ θ ∈ Icc x y, ‖n60d_F t n θ‖ ≤ M) →
      ‖∫ θ in x..y, n60d_F t n θ‖ ≤ M * (y - x) := by
    intro x y hxy hxyM
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (fun θ hθ ↦ hxyM θ (by rw [uIoc_of_le hxy] at hθ; exact ⟨hθ.1.le, hθ.2⟩))
    rwa [abs_of_nonneg (by linarith)] at this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (π / 2 + √15 * t) (Or.inl (Or.inl
    ⟨le_rfl, by linarith⟩)))
  have h2 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inl (Or.inl hθ))
  have h4 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inl (Or.inr hθ))
  have h6 := hb (by linarith) fun θ hθ ↦ hM θ (Or.inr hθ)
  rw [norm_mul, norm_inv]
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos hπ]
  rw [hn2]
  have hsum : ‖P2 + P4 + P6‖ ≤ M * (2 * π) := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    nlinarith
  calc (2 * π)⁻¹ * ‖P2 + P4 + P6‖ ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

/-- The rest: `|θ₄𝒪q^{−n}| ≤ e^{π²/(180t) + Ct^{−1/2}log(1/t) + nt}` from Corollary 81. -/
lemma n71_f_rest_bound (h81 : n71_f_H81) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ (n : ℕ) (t θ : ℝ), 0 < t → t ≤ t₀ → (√224 + √15) * t ≤ π / 2 →
      θ ∈ Icc (π / 2 + √15 * t) (π - √224 * t) ∪ Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪
        Icc (3 * π / 2 + √15 * t) (5 * π / 2 - √15 * t) →
      ‖n60d_F t n θ‖ ≤
        Real.exp (π ^ 2 / (180 * t) + C * t ^ (-(1 / 2 : ℝ)) * Real.log (1 / t) + n * t) := by
  obtain ⟨t₀, ht₀, C, hC⟩ := h81
  refine ⟨t₀, ht₀, C, fun n t θ ht htt htl hθ ↦ ?_⟩
  obtain ⟨c1, c2⟩ := n71_f_rest_cond ht htl hθ
  have h := hC t θ ht htt c1 c2
  rw [n60d_F, cI, ← mul_assoc, norm_mul, Real.exp_add, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) - θ * I)).re = n * t := by simp
  rw [hre]
  gcongr

/-! ### The sector at `q = −1` for any width -/

/-- The sector at `q = −1` of width `L`:
`∫_{π−Lt}^{π+Lt} = 2π(−1)ⁿRe[(t/2π)(1 + i)∫_{−L}^{L}θ₃(e^{−τ})g_i(τ)e^{nτ}dσ]`. -/
lemma n71_f_arc_minus {t : ℝ} (ht : 0 < t) (n : ℕ) (L : ℝ) :
    ∫ θ in (π - L * t)..(π + L * t), n60d_F t n θ =
      2 * π * ((-1) ^ n * (((((t / (2 * π) : ℝ) : ℂ) *
        ((1 + I) * ∫ σ in (-L)..L, n60d_G3 t n σ)).re : ℝ) : ℂ)) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := -L) (b := L) (n60d_F t n)
    (c := t) ht.ne' π
  set H : ℝ → ℂ := fun σ ↦ N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I)))) *
    (gc (-I) ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))))
  have e : ∀ σ : ℝ, n60d_F t n (π - t * σ) =
      (-1) ^ n * ((1 + I) / 2 * n60d_G3 t n σ + (1 - I) / 2 * H σ) := fun σ ↦ by
    have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
    have e1 : (t : ℂ) - ((π - t * σ : ℝ) : ℂ) * I = (t : ℂ) * (1 + σ * I) - π * I := by
      push_cast; ring
    have e2 : -cexp (-((t : ℂ) * (1 + σ * I) - π * I)) = cexp (-((t : ℂ) * (1 + σ * I))) := by
      rw [show -((t : ℂ) * (1 + σ * I) - π * I) = -((t : ℂ) * (1 + σ * I)) + π * I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [n60d_F, cI, e1, e2, cexp_sub_pi_I, gc_sub_pi_I hre, n60d_G3, H]
    ring
  simp only [e] at h
  rw [show π - t * L = π - L * t by ring, show π - t * -L = π + L * t by ring] at h
  have hG := (n60d_continuous_G3 ht n).intervalIntegrable (μ := volume) (-L) L
  have hHc : Continuous H := (n60d_continuous_theta3_line ht).mul
    (continuous_gc_line (c := -I) (by simp) ht n)
  have hH := hHc.intervalIntegrable (μ := volume) (-L) L
  have hHG : ∀ σ : ℝ, H σ = starRingEnd ℂ (n60d_G3 t n (-σ)) := fun σ ↦ by
    have hc : starRingEnd ℂ ((t : ℂ) * (1 + ((-σ : ℝ) : ℂ) * I)) = (t : ℂ) * (1 + σ * I) := by
      simp [Complex.conj_ofReal]
    simp only [H, n60d_G3, map_mul, ← gc_conj, ← Complex.exp_conj, ← n60d_theta3_conj,
      hc, Complex.conj_I, Complex.conj_natCast]
  have hHi : ∫ σ in (-L)..L, H σ = starRingEnd ℂ (∫ σ in (-L)..L, n60d_G3 t n σ) := by
    simp_rw [hHG]
    rw [intervalIntegral.intervalIntegral_conj, intervalIntegral.integral_comp_neg, neg_neg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hG.const_mul _)
    (hH.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hHi] at h
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h' : ∫ θ in (π - L * t)..(π + L * t), n60d_F t n θ = (t : ℂ) * ((-1) ^ n *
      ((1 + I) / 2 * (∫ σ in (-L)..L, n60d_G3 t n σ) + (1 - I) / 2 *
        starRingEnd ℂ (∫ σ in (-L)..L, n60d_G3 t n σ))) := by
    rw [h, Complex.real_smul]; push_cast; field_simp
  rw [h']
  generalize (∫ σ in (-L)..L, n60d_G3 t n σ) = X
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rcases neg_one_pow_eq_or ℂ n with hn | hn <;> rw [hn] <;> apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re,
      Complex.neg_im] <;> field_simp <;> ring

end MockTheta.N71
