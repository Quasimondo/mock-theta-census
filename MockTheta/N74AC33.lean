module

public import MockTheta.N74AT159
import Mathlib.Tactic

/-!
# v166 Corollary 33: `d259/f₀ = 2 − 2ρ + (4 − 6ρ)t + O(t²)` at `q = −e^{−t}`, given (H)

`d259 = 𝔉_B(1, 0)`. By Theorem 158 (`n74_a_T160B` at `ζ = −1`) with `J` so large that the error
is `O(t²)|f₀|` under (H), `d259 = −2Σ_{j<J}(−q)_jΦ(−2(j+1)) + O(t²)f₀`. The terms `j ≥ 3` have
`(−q)_j = O(t²)` (Lemma P162 (b)) and `Φ(−2(j+1))/f₀` bounded (Theorem 161 (iii) at `ζ = −1`).
The terms `j = 0, 1, 2` are written with Lemma P156 through `f₀`, `f₁`, `1` and expanded with
`1 + q = t + O(t²)`, `1 + 1/q = −t + O(t²)`, `1 + q² = 2 + O(t)`, `q^{−2} = 1 + O(t)`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69

/-- The algebra of the three first terms. -/
lemma n74_a_C33_alg {u v w s g ρ : ℂ} {t G R : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hG : 0 ≤ G)
    (_hR : 0 ≤ R) (hu : ‖u - t‖ ≤ t ^ 2) (hv : ‖v + t‖ ≤ t ^ 2) (hw : ‖w - 2‖ ≤ 4 * t)
    (hs : ‖s - 1‖ ≤ 4 * t) (hg : ‖g‖ ≤ G * t ^ 2) (hρ : ‖ρ‖ ≤ R) :
    ‖-4 * g - 2 * u * v + 2 * (u - t) * ρ - 2 * (u * w - 2 * t) * (2 * ρ - 1) -
      2 * (u * w) * (4 * g + (s - 1) * (2 * g + ρ - 1) - v)‖ ≤
      (4 * G + 8 + 2 * R + 20 * (2 * R + 1) + 24 * (12 * G + 4 * R + 6)) * t ^ 2 := by
  have htt : t ^ 2 ≤ t := by nlinarith
  have nt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  have hu' : ‖u‖ ≤ 2 * t := by
    have := norm_le_insert' u (t : ℂ)
    calc ‖u‖ ≤ ‖u - t‖ + ‖(t : ℂ)‖ := by
          have := norm_add_le (u - t) (t : ℂ); rwa [sub_add_cancel] at this
      _ ≤ 2 * t := by rw [nt]; linarith
  have hv' : ‖v‖ ≤ 2 * t := by
    calc ‖v‖ ≤ ‖v + t‖ + ‖(t : ℂ)‖ := by
          have := norm_sub_le (v + t) (t : ℂ); rwa [add_sub_cancel_right] at this
      _ ≤ 2 * t := by rw [nt]; linarith
  have hw' : ‖w‖ ≤ 6 := by
    calc ‖w‖ ≤ ‖w - 2‖ + ‖(2 : ℂ)‖ := by
          have := norm_add_le (w - 2) (2 : ℂ); rwa [sub_add_cancel] at this
      _ ≤ 6 := by rw [Complex.norm_two]; linarith
  have huw : ‖u * w‖ ≤ 12 * t := by
    rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg w]
  have huw2 : ‖u * w - 2 * t‖ ≤ 10 * t ^ 2 := by
    have e : u * w - 2 * t = (u - t) * w + t * (w - 2) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nt]
    nlinarith [norm_nonneg (u - t), norm_nonneg w, norm_nonneg (w - 2)]
  have hg1 : ‖g‖ ≤ G := by nlinarith
  have h2g : ‖2 * g + ρ - 1‖ ≤ 2 * G + R + 1 := by
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) (by simp)
    rw [norm_mul, Complex.norm_two]; linarith
  have hZ : ‖4 * g + (s - 1) * (2 * g + ρ - 1) - v‖ ≤ (12 * G + 4 * R + 6) * t := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖4 * g‖ ≤ 4 * G * t := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; nlinarith
    have h2 : ‖(s - 1) * (2 * g + ρ - 1)‖ ≤ 4 * t * (2 * G + R + 1) := by
      rw [norm_mul]; exact mul_le_mul hs h2g (norm_nonneg _) (by positivity)
    have := norm_add_le (4 * g) ((s - 1) * (2 * g + ρ - 1))
    nlinarith
  have hρ2 : ‖2 * ρ - 1‖ ≤ 2 * R + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_two, norm_one]; linarith
  have n2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_two
  have hA : ‖-4 * g‖ ≤ 4 * G * t ^ 2 := by
    rw [norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have hB : ‖2 * u * v‖ ≤ 8 * t ^ 2 := by
    rw [norm_mul, norm_mul, n2]; nlinarith [norm_nonneg u, norm_nonneg v]
  have hC : ‖2 * (u - t) * ρ‖ ≤ 2 * R * t ^ 2 := by
    rw [norm_mul, norm_mul, n2]; nlinarith [norm_nonneg (u - t), norm_nonneg ρ]
  have hD : ‖2 * (u * w - 2 * t) * (2 * ρ - 1)‖ ≤ 20 * (2 * R + 1) * t ^ 2 := by
    rw [norm_mul, norm_mul, n2]; nlinarith [norm_nonneg (u * w - 2 * t), norm_nonneg (2 * ρ - 1)]
  have hE : ‖2 * (u * w) * (4 * g + (s - 1) * (2 * g + ρ - 1) - v)‖ ≤
      24 * (12 * G + 4 * R + 6) * t ^ 2 := by
    rw [norm_mul, norm_mul, n2]
    have := mul_le_mul huw hZ (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg (u * w)]
  have := norm_sub_le (-4 * g - 2 * u * v + 2 * (u - t) * ρ - 2 * (u * w - 2 * t) * (2 * ρ - 1))
    (2 * (u * w) * (4 * g + (s - 1) * (2 * g + ρ - 1) - v))
  have := norm_sub_le (-4 * g - 2 * u * v + 2 * (u - t) * ρ) (2 * (u * w - 2 * t) * (2 * ρ - 1))
  have := norm_add_le (-4 * g - 2 * u * v) (2 * (u - t) * ρ)
  have := norm_sub_le (-4 * g) (2 * u * v)
  nlinarith

section Q

/-- `q = −e^{−t}` as a real number. -/
lemma n74_a_q_neg_one (t : ℝ) : (-1 : ℂ) * cexp (-(t : ℂ)) = ((-Real.exp (-t) : ℝ) : ℂ) := by
  push_cast; ring

lemma n74_a_q_bounds {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖(1 + (-1 : ℂ) * cexp (-(t : ℂ))) - t‖ ≤ t ^ 2 ∧
    ‖(1 + ((-1 : ℂ) * cexp (-(t : ℂ)))⁻¹) + t‖ ≤ t ^ 2 ∧
    ‖(1 + ((-1 : ℂ) * cexp (-(t : ℂ))) ^ 2) - 2‖ ≤ 4 * t ∧
    ‖(((-1 : ℂ) * cexp (-(t : ℂ))) ^ 2)⁻¹ - 1‖ ≤ 4 * t := by
  rw [n74_a_q_neg_one]
  have h1 : |-t| ≤ 1 := by rw [abs_neg, abs_of_pos ht]; linarith
  have h2 : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have h3 : |-(2 * t)| ≤ 1 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have h4 : |2 * t| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℂ) + ((-Real.exp (-t) : ℝ) : ℂ) - t = ((-(Real.exp (-t) - 1 - -t)) : ℝ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    simpa using Real.abs_exp_sub_one_sub_id_le h1
  · rw [show (1 : ℂ) + (((-Real.exp (-t) : ℝ) : ℂ))⁻¹ + t = ((-(Real.exp t - 1 - t)) : ℝ) by
      push_cast; rw [inv_neg, ← Complex.exp_neg, neg_neg]; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg]
    simpa using Real.abs_exp_sub_one_sub_id_le h2
  · rw [show (1 : ℂ) + ((-Real.exp (-t) : ℝ) : ℂ) ^ 2 - 2 = ((Real.exp (-(2 * t)) - 1 : ℝ) : ℂ) by
      push_cast; rw [neg_sq, ← Complex.exp_nat_mul]; push_cast; ring_nf,
      Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 2 * |-(2 * t)| := Real.abs_exp_sub_one_le h3
      _ = 4 * t := by rw [abs_neg, abs_of_pos (by linarith)]; ring
  · rw [show (((-Real.exp (-t) : ℝ) : ℂ) ^ 2)⁻¹ - 1 = ((Real.exp (2 * t) - 1 : ℝ) : ℂ) by
      push_cast; rw [neg_sq, ← Complex.exp_nat_mul, ← Complex.exp_neg]; push_cast; ring_nf,
      Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 2 * |2 * t| := Real.abs_exp_sub_one_le h4
      _ = 4 * t := by rw [abs_of_pos (by linarith)]; ring

end Q

/-- An eventual property near `0+` holds on some `(0, t₀]`. -/
lemma n74_a_ev_t0 {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → p t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u / 2, by linarith [hu.out], fun t ht htt ↦ hsub ⟨ht, by linarith [hu.out]⟩⟩

/-- `Φ(e)/f₀ → λ_e/Λ₀` where `Λ₀(ζ) ≠ 0` (Theorem 161 (iii)). -/
lemma n74_a_ratio_tendsto {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h0 : n74_a_Lam M ζ 0 ≠ 0) (k : ℤ) :
    Tendsto (fun t ↦ n74_a_Phi ζ t k / n74_a_Phi ζ t 0) (𝓝[>] 0)
      (𝓝 (n74_a_lam M ζ k / n74_a_Lam M ζ 0)) := by
  obtain ⟨⟨c, C, t₀, hc, ht₀, hb⟩, -, hiii, -⟩ := n74_a_T161 hζ hM
  have hk := hiii k
  have h0' := hiii 0
  rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, n74_a_lam_nat] at h0'
  refine (hk.div h0' h0).congr' ?_
  obtain ⟨δ, hδ, hsub⟩ := (⟨t₀, ht₀, fun t ht htt ↦ (hb t ht htt).1⟩ : ∃ δ > (0 : ℝ),
    ∀ t, 0 < t → t ≤ δ → c * t * Real.exp (n74_a_H M / t) ≤ ‖n74_a_E M ζ t‖)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨δ, hδ, fun t ht ↦ ht⟩
  filter_upwards [hev] with t ht
  have hE : n74_a_E M ζ t ≠ 0 := by
    intro h
    have := hsub t ht.1 ht.2.le
    rw [h, norm_zero] at this
    have : 0 < c * t * Real.exp (n74_a_H M / t) := by have := ht.1; positivity
    linarith
  exact div_div_div_cancel_right₀ hE _ _

/-- The three first terms of the expansion of `d259`, written through `f₀`, `f₁` (Lemma P156). -/
lemma n74_a_C33_id {q f₀ f₁ p1 p2 p3 : ℂ} (t : ℝ) (hq : q ≠ 0) (hf : f₀ ≠ 0)
    (h1 : p1 + f₀ = 2 + f₁) (h2 : p2 + p1 = 2 + q⁻¹ * f₀) (h3 : p3 + p2 = 2 + (q ^ 2)⁻¹ * p1) :
    -2 * (p1 + (1 + q) * p2 + (1 + q) * (1 + q ^ 2) * p3) / f₀ -
      (2 - 2 * (f₁ / f₀) + (4 - 6 * (f₁ / f₀)) * t) =
    -4 * f₀⁻¹ - 2 * (1 + q) * (1 + q⁻¹) + 2 * ((1 + q) - t) * (f₁ / f₀) -
      2 * ((1 + q) * (1 + q ^ 2) - 2 * t) * (2 * (f₁ / f₀) - 1) -
      2 * ((1 + q) * (1 + q ^ 2)) *
        (4 * f₀⁻¹ + ((q ^ 2)⁻¹ - 1) * (2 * f₀⁻¹ + f₁ / f₀ - 1) - (1 + q⁻¹)) := by
  have e1 : p1 = 2 + f₁ - f₀ := by linear_combination h1
  have e2 : p2 = q⁻¹ * f₀ - f₁ + f₀ := by linear_combination h2 - h1
  have e3 : p3 = 2 + (q ^ 2)⁻¹ * (2 + f₁ - f₀) - (q⁻¹ * f₀ - f₁ + f₀) := by
    rw [← e1, ← e2]; linear_combination h3
  rw [e3, e2, e1]
  field_simp
  ring

/-- **v166 Corollary 33.** Let (H) hold at `q = −e^{−t}`: there are `a, c > 0` with
`|f₀| ≥ c·t^a·e^{π²/(60t)}` for small `t`, and `ρ = f₁/f₀` is bounded there. Then
`d259/f₀ = 2 − 2ρ + (4 − 6ρ)·t + O(t²)`.

Scope: `d259 = 𝔉_B(1, 0) = n74_a_FB (-1) t 1 0`, `f₀ = n74_a_Phi (-1) t 0`,
`f₁ = n74_a_Phi (-1) t 1` at `q = (−1)·e^{−t}`; (H) and the conclusion for `0 < t ≤ t₀`, the
`O(t²)` as `|·| ≤ C·t²`. The boundedness of `Φ(−2j)/f₀` is taken from Theorem 161 (iii) of v168
at `ζ = −1` (`n74_a_ratio_tendsto`) instead of the coefficients of Lemma P156; (H) is used for
the error term and for `1/f₀ = O(t²)`. Nothing is left out.
[formalises: v166 Corollary 33] -/
theorem n74_a_C33
    (hH : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      c * t ^ a * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖)
    (hρ : ∃ R t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0‖ ≤ R) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0 -
        (2 - 2 * (n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0) +
          (4 - 6 * (n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0)) * t)‖ ≤ C * t ^ 2 := by
  obtain ⟨a, c, tH, ha, hc, htH, hHb⟩ := hH
  obtain ⟨R, tR, htR, hRb⟩ := hρ
  set R' := max R 0
  set m := ⌈a⌉₊ + 4
  set J := 2 * m
  have hν : (J + 1) / (2 * 1) = m := by omega
  have hJ3 : 3 ≤ J := by omega
  obtain ⟨CE, tE, htE, hE⟩ := n74_a_T160B n74_a_neg_one_prim one_pos 1 le_rfl 0 J
  rw [hν, n74_a_H_one] at hE
  obtain ⟨-, ⟨hPoch, -⟩, -⟩ := n69_c_lemmaP162 n74_a_neg_one_prim one_pos
  have hL0 : n74_a_Lam 1 (-1) 0 ≠ 0 := by
    rw [n74_a_Lam_neg_one_zero]; exact_mod_cast n74_a_Lam_neg_one_facts.1.ne
  set B : ℕ → ℝ := fun j ↦ ‖n74_a_lam 1 (-1) (((0 : ℕ) : ℤ) - (j + 1 : ℕ)) /
    n74_a_Lam 1 (-1) 0‖ + 1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ∈ range J,
      ‖n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ)) / n74_a_Phi (-1) t 0‖ ≤ B j := by
    rw [eventually_all_finset]
    intro j _
    exact ((n74_a_ratio_tendsto n74_a_neg_one_prim one_pos hL0 _).norm).eventually
      (eventually_le_nhds (lt_add_one _))
  obtain ⟨tB, htB, hBb⟩ := n74_a_ev_t0 hev
  set m' := ⌈a⌉₊ + 2
  set G := (m'.factorial / (Real.pi ^ 2 / 60) ^ m') / c
  set Calg := 4 * G + 8 + 2 * R' + 20 * (2 * R' + 1) + 24 * (12 * G + 4 * R' + 6)
  set Kt := ∑ j ∈ Ico 3 J, 2 * (2 ^ j * (j : ℝ) ^ ((j + 1) / (2 * 1))) * B j
  refine ⟨|CE| / c + Calg + Kt, min (min tH tR) (min tE (min tB (1 / 2))), by
    simp only [lt_min_iff]; exact ⟨⟨htH, htR⟩, htE, htB, by norm_num⟩, fun t ht htt ↦ ?_⟩
  simp only [le_min_iff] at htt
  obtain ⟨⟨htH', htR'⟩, htE', htB', ht2⟩ := htt
  have ht1 : t ≤ 1 := by linarith
  set q := (-1 : ℂ) * cexp (-(t : ℂ))
  set f₀ := n74_a_Phi (-1) t 0
  set f₁ := n74_a_Phi (-1) t 1
  have hq0 : q ≠ 0 := n74_a_q_ne n74_a_neg_one_prim one_pos t
  have hEt : Real.exp (Real.pi ^ 2 / 60 / t) > 0 := Real.exp_pos _
  have hf₀b := hHb t ht htH'
  have hf₀pos : 0 < ‖f₀‖ := lt_of_lt_of_le (by positivity) hf₀b
  have hf₀ : f₀ ≠ 0 := norm_pos_iff.1 hf₀pos
  -- Lemma P156 at `k = −1, −2, −3`
  have P := fun k ↦ n74_a_lemmaP156 n74_a_neg_one_prim one_pos ht ht1 k
  have h1 : n74_a_Phi (-1) t (-1) + f₀ = 2 + f₁ := by
    have := P (-1); norm_num at this; simpa [f₀, f₁] using this
  have h2 : n74_a_Phi (-1) t (-2) + n74_a_Phi (-1) t (-1) = 2 + q⁻¹ * f₀ := by
    have := P (-2); norm_num at this; simpa [f₀, q, zpow_neg_one] using this
  have h3 : n74_a_Phi (-1) t (-3) + n74_a_Phi (-1) t (-2) =
      2 + (q ^ 2)⁻¹ * n74_a_Phi (-1) t (-1) := by
    have := P (-3); norm_num at this; simpa [q] using this
  -- the expansion of Theorem 158
  have hEt' := hE t ht htE'
  set Err := n74_a_FB (-1) t 1 0 + 2 * ∑ j ∈ range J,
    qPochhammer (-((-1) * cexp (-t))) ((-1) * cexp (-t)) j *
      ((-1) * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - ((1 : ℕ) : ℤ))) *
        n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ)) with hErr
  have hsum : ∑ j ∈ range J, qPochhammer (-((-1) * cexp (-t))) ((-1) * cexp (-t)) j *
      ((-1) * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - ((1 : ℕ) : ℤ))) *
        n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ)) =
      (n74_a_Phi (-1) t (-1) + (1 + q) * n74_a_Phi (-1) t (-2) +
        (1 + q) * (1 + q ^ 2) * n74_a_Phi (-1) t (-3)) +
      ∑ j ∈ Ico 3 J, qPochhammer (-q) q j * n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ)) := by
    rw [← sum_range_add_sum_Ico _ hJ3]
    congr 1
    · simp [sum_range_succ, q]
      ring_nf
    · refine sum_congr rfl fun j _ ↦ ?_
      simp [q]
  have hdec : n74_a_FB (-1) t 1 0 / f₀ - (2 - 2 * (f₁ / f₀) + (4 - 6 * (f₁ / f₀)) * t) =
      Err / f₀ + (-2 * (n74_a_Phi (-1) t (-1) + (1 + q) * n74_a_Phi (-1) t (-2) +
        (1 + q) * (1 + q ^ 2) * n74_a_Phi (-1) t (-3)) / f₀ -
          (2 - 2 * (f₁ / f₀) + (4 - 6 * (f₁ / f₀)) * t)) +
      -2 * (∑ j ∈ Ico 3 J, qPochhammer (-q) q j *
        n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ))) / f₀ := by
    rw [hErr, hsum]; field_simp; ring
  rw [hdec, n74_a_C33_id t hq0 hf₀ h1 h2 h3]
  -- the three bounds
  have hErrb : ‖Err / f₀‖ ≤ |CE| / c * t ^ 2 := by
    rw [norm_div]
    have hX : ‖Err‖ ≤ |CE| * t ^ m / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t) := by
      refine hEt'.trans ?_
      gcongr
      exact le_abs_self _
    have hm : t ^ m ≤ t ^ a * t ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast t 4, ← Real.rpow_add ht]
      refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
      simp only [m]; push_cast; linarith [Nat.le_ceil a]
    rw [div_le_iff₀ hf₀pos]
    calc ‖Err‖ ≤ |CE| * t ^ m / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t) := hX
      _ ≤ |CE| * (t ^ a * t ^ 4) / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t) := by gcongr
      _ = |CE| / c * t ^ 2 * (c * t ^ a * Real.exp (Real.pi ^ 2 / 60 / t)) := by
          field_simp
      _ ≤ |CE| / c * t ^ 2 * ‖f₀‖ := by gcongr
  have hg : ‖f₀⁻¹‖ ≤ G * t ^ 2 := by
    rw [norm_inv]
    have hexp := n74_a_exp_neg_div_le_pow (c := Real.pi ^ 2 / 60) (by positivity) ht m'
    have hm' : t ^ m' ≤ t ^ a * t ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add ht]
      refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
      simp only [m']; push_cast; linarith [Nat.le_ceil a]
    rw [inv_le_iff_one_le_mul₀ hf₀pos]
    have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht a
    calc (1 : ℝ) = (Real.exp (-(Real.pi ^ 2 / 60) / t) * Real.exp (Real.pi ^ 2 / 60 / t)) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ (m'.factorial / (Real.pi ^ 2 / 60) ^ m' * (t ^ a * t ^ 2)) *
            Real.exp (Real.pi ^ 2 / 60 / t) := by
          gcongr
          exact hexp.trans (by gcongr)
      _ = G * t ^ 2 * (c * t ^ a * Real.exp (Real.pi ^ 2 / 60 / t)) := by
          simp only [G]; field_simp
      _ ≤ G * t ^ 2 * ‖f₀‖ := by gcongr
  have hρ' : ‖f₁ / f₀‖ ≤ R' := (hRb t ht htR').trans (le_max_left _ _)
  have hqb := n74_a_q_bounds ht ht2
  have halg := n74_a_C33_alg (u := 1 + q) (v := 1 + q⁻¹) (w := 1 + q ^ 2) (s := (q ^ 2)⁻¹)
    (g := f₀⁻¹) (ρ := f₁ / f₀) ht.le ht1 (by positivity) (le_max_right _ _) hqb.1 hqb.2.1
    hqb.2.2.1 hqb.2.2.2 hg hρ'
  have htail : ‖-2 * (∑ j ∈ Ico 3 J, qPochhammer (-q) q j *
      n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ))) / f₀‖ ≤ Kt * t ^ 2 := by
    rw [mul_div_assoc, sum_div, norm_mul, norm_neg, Complex.norm_two]
    simp only [Kt]
    rw [sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hj := mem_Ico.1 hj
    rw [mul_div_assoc, norm_mul]
    have hP := hPoch t ht j
    have hBj := hBb t ht htB' j (mem_range.2 hj.2)
    have hν2 : 2 ≤ (j + 1) / (2 * 1) := by omega
    have hP' : ‖qPochhammer (-q) q j‖ ≤ 2 ^ j * (j : ℝ) ^ ((j + 1) / (2 * 1)) * t ^ 2 := by
      refine hP.trans ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hν2) (by positivity)
    calc 2 * (‖qPochhammer (-q) q j‖ *
          ‖n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ)) / f₀‖)
        ≤ 2 * ((2 ^ j * (j : ℝ) ^ ((j + 1) / (2 * 1)) * t ^ 2) * B j) := by
          gcongr
      _ = _ := by ring
  have n1 := norm_add_le (Err / f₀ + (-4 * f₀⁻¹ - 2 * (1 + q) * (1 + q⁻¹) +
    2 * ((1 + q) - t) * (f₁ / f₀) - 2 * ((1 + q) * (1 + q ^ 2) - 2 * t) * (2 * (f₁ / f₀) - 1) -
      2 * ((1 + q) * (1 + q ^ 2)) *
        (4 * f₀⁻¹ + ((q ^ 2)⁻¹ - 1) * (2 * f₀⁻¹ + f₁ / f₀ - 1) - (1 + q⁻¹))))
    (-2 * (∑ j ∈ Ico 3 J, qPochhammer (-q) q j *
      n74_a_Phi (-1) t (((0 : ℕ) : ℤ) - (j + 1 : ℕ))) / f₀)
  have n2 := norm_add_le (Err / f₀) (-4 * f₀⁻¹ - 2 * (1 + q) * (1 + q⁻¹) +
    2 * ((1 + q) - t) * (f₁ / f₀) - 2 * ((1 + q) * (1 + q ^ 2) - 2 * t) * (2 * (f₁ / f₀) - 1) -
      2 * ((1 + q) * (1 + q ^ 2)) *
        (4 * f₀⁻¹ + ((q ^ 2)⁻¹ - 1) * (2 * f₀⁻¹ + f₁ / f₀ - 1) - (1 + q⁻¹)))
  have e : (|CE| / c + Calg + Kt) * t ^ 2 = |CE| / c * t ^ 2 + Calg * t ^ 2 + Kt * t ^ 2 := by
    ring
  rw [e]
  linarith [halg, hErrb, htail]

end MockTheta.N74
