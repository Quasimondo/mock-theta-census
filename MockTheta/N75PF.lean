module

public import MockTheta.N75PE
public import QSeries.Analytic.RectIntSides
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the residue theorem in two variables

`n75_p_contour2`: for `G` entire in each variable,
`Σ_{k,l=0}^{K} (−1)^{k+l} G(k − J, l − J) = ∮_k A(k)·∮_l G(k − J, l − J)A(l) dl dk` over the
rectangles `[−½, K + ½] × [−η₁, η₁]` and `[−½, K + ½] × [−η₂, η₂]` (the residue theorem in `l`
for every fixed `k`, then in `k`; no holomorphy of the inner integral is needed, since the sum
over `l` is finite). `n75_p_iter_bound`: the norm of the iterated integral from pointwise bounds on
the sides.
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- **The residue theorem in two variables** (finite rectangles). -/
lemma n75_p_contour2 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (α δ b γ ε : ℤ) (σ σ' : ℂ)
    {t : ℝ} (ht : 0 < t) (r r' J K : ℕ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    ∑ k ∈ range (K + 1), ∑ l ∈ range (K + 1), (-1 : ℂ) ^ k * (-1) ^ l *
        n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J) =
      rectInt (fun x ↦ altKer x * rectInt (fun y ↦ n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J)
        (y - J) * altKer y) (-1 / 2) (K + 1 / 2) (-η₂) η₂) (-1 / 2) (K + 1 / 2) (-η₁) η₁ := by
  set G := n75_p_G M ζ α δ b γ ε σ σ' t r r'
  have hdl := n75_p_G_diff_left hζ hM α δ b γ ε σ σ' ht r r'
  have hdr := n75_p_G_diff_right hζ hM α δ b γ ε σ σ' ht r r'
  have inner : ∀ x : ℂ, ∑ l ∈ range (K + 1), (-1 : ℂ) ^ l * G (x - J) ((l : ℂ) - J) =
      rectInt (fun y ↦ G (x - J) (y - J) * altKer y) (-1 / 2) (K + 1 / 2) (-η₂) η₂ := by
    intro x
    refine alt_sum_eq_rectInt (f := fun y ↦ G (x - J) (y - J)) isOpen_univ ?_ hη₂ K
      (fun _ _ _ _ ↦ Set.mem_univ _)
    exact ((hdr (x - J)).comp (f := fun y : ℂ ↦ y - J) (by fun_prop)).differentiableOn
  have outer : ∀ l : ℕ, ∑ k ∈ range (K + 1), (-1 : ℂ) ^ k * G ((k : ℂ) - J) ((l : ℂ) - J) =
      rectInt (fun x ↦ G (x - J) ((l : ℂ) - J) * altKer x) (-1 / 2) (K + 1 / 2) (-η₁) η₁ := by
    intro l
    refine alt_sum_eq_rectInt (f := fun x ↦ G (x - J) ((l : ℂ) - J)) isOpen_univ ?_ hη₁ K
      (fun _ _ _ _ ↦ Set.mem_univ _)
    exact ((hdl ((l : ℂ) - J)).comp (f := fun x : ℂ ↦ x - J) (by fun_prop)).differentiableOn
  have hint : ∀ l ∈ range (K + 1), RectSidesIntegrable
      (fun x ↦ ((-1 : ℂ) ^ l * G (x - J) ((l : ℂ) - J)) * altKer x) (-1 / 2) (K + 1 / 2)
        (-η₁) η₁ := by
    intro l _
    refine intervalIntegrable_sides_mul_altKer ?_ K hη₁
    exact continuous_const.mul ((hdl ((l : ℂ) - J)).continuous.comp (by fun_prop))
  calc ∑ k ∈ range (K + 1), ∑ l ∈ range (K + 1), (-1 : ℂ) ^ k * (-1) ^ l *
        G ((k : ℂ) - J) ((l : ℂ) - J)
      = ∑ l ∈ range (K + 1), (-1 : ℂ) ^ l *
          ∑ k ∈ range (K + 1), (-1 : ℂ) ^ k * G ((k : ℂ) - J) ((l : ℂ) - J) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ l ∈ range (K + 1), rectInt (fun x ↦ ((-1 : ℂ) ^ l * G (x - J) ((l : ℂ) - J)) *
          altKer x) (-1 / 2) (K + 1 / 2) (-η₁) η₁ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [outer l, ← rectInt_const_mul]
        congr 1
        funext x
        ring
    _ = rectInt (fun x ↦ ∑ l ∈ range (K + 1), ((-1 : ℂ) ^ l * G (x - J) ((l : ℂ) - J)) *
          altKer x) (-1 / 2) (K + 1 / 2) (-η₁) η₁ := (rectInt_finset_sum _ _ _ _ _ _ hint).symm
    _ = _ := by
        congr 1
        funext x
        rw [← inner x, ← Finset.sum_mul, mul_comm]

/-- **The iterated integral from bounds on the sides.** `P1`: on the horizontal and left sides
of both rectangles `|A(x)A(y)G(x, y)| ≤ B·ω(Re x)ω(Re y)`; `P2`: on all sides
`|A(x)A(y)G(x, y)| ≤ Q·ω(Re x)²ω(Re y)²`, with `0 ≤ ω ≤ 1` continuous and `Λ = ∫_{−½}^{K+½} ω`. -/
lemma n75_p_iter_bound (G : ℂ → ℂ → ℂ) (K : ℕ) {η₁ η₂ B Q : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (ω : ℝ → ℝ) (hωc : Continuous ω) (hω0 : ∀ s, 0 ≤ ω s)
    (hω1 : ∀ s, ω s ≤ 1)
    (hP1 : ∀ x y : ℂ,
      ((-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ (x.re = -1 / 2 ∧ |x.im| ≤ η₁)) →
      ((-1 / 2 ≤ y.re ∧ y.re ≤ K + 1 / 2 ∧ |y.im| = η₂) ∨ (y.re = -1 / 2 ∧ |y.im| ≤ η₂)) →
      ‖altKer x‖ * ‖altKer y‖ * ‖G x y‖ ≤ B * (ω x.re * ω y.re))
    (hP2 : ∀ x y : ℂ, -1 / 2 ≤ x.re → x.re ≤ K + 1 / 2 → |x.im| ≤ η₁ →
      -1 / 2 ≤ y.re → y.re ≤ K + 1 / 2 → |y.im| ≤ η₂ →
      ((-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ x.re = -1 / 2 ∨ x.re = K + 1 / 2) →
      ((-1 / 2 ≤ y.re ∧ y.re ≤ K + 1 / 2 ∧ |y.im| = η₂) ∨ y.re = -1 / 2 ∨ y.re = K + 1 / 2) →
      ‖altKer x‖ * ‖altKer y‖ * ‖G x y‖ ≤ Q * (ω x.re ^ 2 * ω y.re ^ 2)) :
    ‖rectInt (fun x ↦ altKer x * rectInt (fun y ↦ G x y * altKer y) (-1 / 2) (K + 1 / 2)
        (-η₂) η₂) (-1 / 2) (K + 1 / 2) (-η₁) η₁‖ ≤
      (2 * (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s) + 2 * η₁) *
          (2 * (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s) + 2 * η₂) * B +
        Q * ω (K + 1 / 2) ^ 2 * ((2 * (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s) + 2 * η₁) *
          (2 * η₂) + 2 * η₁ * (2 * (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s) + 4 * η₂)) := by
  set Λ := ∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s with hΛ
  set ωK := ω (K + 1 / 2)
  have hK : (-1 / 2 : ℝ) ≤ K + 1 / 2 := by have : (0 : ℝ) ≤ K := K.cast_nonneg; linarith
  have hωi : IntervalIntegrable ω volume (-1 / 2 : ℝ) (K + 1 / 2) := hωc.intervalIntegrable _ _
  have hΛ0 : 0 ≤ Λ := intervalIntegral.integral_nonneg hK fun s _ ↦ hω0 s
  have hωK0 : 0 ≤ ωK := hω0 _
  have hωK1 : ωK ≤ 1 := hω1 _
  have hsq : ∀ s, ω s ^ 2 ≤ ω s := fun s ↦ by nlinarith [hω0 s, hω1 s]
  set Φ := 2 * B * Λ + 2 * η₂ * B + 2 * η₂ * Q * ωK ^ 2 with hΦ
  set ΦR := Q * ωK ^ 2 * (2 * Λ + 4 * η₂) with hΦR
  have hΦ0 : 0 ≤ Φ := by positivity
  have hcI : ∀ c : ℝ, (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), c * ω s) = c * Λ := fun c ↦
    intervalIntegral.integral_const_mul _ _
  have hconst : ∀ (c η : ℝ), (∫ _ in (-η : ℝ)..η, c) = 2 * η * c := fun c η ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- the inner integral as a boundary integral of `A(x)·G(x, y)A(y)`
  have hin : ∀ x : ℂ, altKer x * rectInt (fun y ↦ G x y * altKer y) (-1 / 2) (K + 1 / 2) (-η₂) η₂
      = rectInt (fun y ↦ altKer x * (G x y * altKer y)) (-1 / 2) (K + 1 / 2) (-η₂) η₂ :=
    fun x ↦ (rectInt_const_mul _ _ _ _ _ _).symm
  have hnorm : ∀ x y : ℂ, ‖altKer x * (G x y * altKer y)‖ = ‖altKer x‖ * ‖altKer y‖ * ‖G x y‖ :=
    fun x y ↦ by rw [norm_mul, norm_mul]; ring
  have hη₁' : -η₁ ≤ η₁ := by linarith
  have hη₂' : -η₂ ≤ η₂ := by linarith
  have habs : ∀ {s η : ℝ}, s ∈ Set.Icc (-η) η → |s| ≤ η := fun hs ↦ abs_le.2 ⟨hs.1, hs.2⟩
  have hre : ∀ s η : ℝ, ((s : ℂ) + (η : ℂ) * I).re = s := fun s η ↦ by simp
  have him : ∀ s η : ℝ, ((s : ℂ) + (η : ℂ) * I).im = η := fun s η ↦ by simp
  have hKre : ((K : ℝ) + 1 / 2 : ℝ) = (K : ℝ) + 1 / 2 := rfl
  -- inner bound for `x` on a horizontal or left side
  have hinner : ∀ x : ℂ,
      ((-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ (x.re = -1 / 2 ∧ |x.im| ≤ η₁)) →
      ‖altKer x * rectInt (fun y ↦ G x y * altKer y) (-1 / 2) (K + 1 / 2) (-η₂) η₂‖ ≤
        ω x.re * Φ := by
    intro x hx
    have hxr : -1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| ≤ η₁ := by
      rcases hx with h | h
      · exact ⟨h.1, h.2.1, h.2.2.le⟩
      · exact ⟨h.1.ge, by rw [h.1]; exact hK, h.2⟩
    have hx' : (-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ x.re = -1 / 2 ∨
        x.re = K + 1 / 2 := by
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.1)
    rw [hin]
    refine (norm_rectInt_le_of_bounds _ hK hη₂' (fun s ↦ B * ω x.re * ω s)
      (fun s ↦ B * ω x.re * ω s) (fun _ ↦ Q * ω x.re ^ 2 * ωK ^ 2) (fun _ ↦ B * ω x.re * 1)
      ?_ ?_ ?_ ?_ ((hωc.intervalIntegrable _ _).const_mul _)
      ((hωc.intervalIntegrable _ _).const_mul _) intervalIntegrable_const
      intervalIntegrable_const).trans ?_
    · intro s hs
      rw [hnorm]
      have := hP1 x (s + (-η₂ : ℝ) * I) hx (Or.inl ⟨by rw [hre]; exact hs.1,
        by rw [hre]; exact hs.2, by rw [him, abs_neg, abs_of_pos hη₂]⟩)
      rw [hre] at this
      linarith [mul_assoc B (ω x.re) (ω s)]
    · intro s hs
      rw [hnorm]
      have := hP1 x (s + (η₂ : ℝ) * I) hx (Or.inl ⟨by rw [hre]; exact hs.1,
        by rw [hre]; exact hs.2, by rw [him, abs_of_pos hη₂]⟩)
      rw [hre] at this
      linarith [mul_assoc B (ω x.re) (ω s)]
    · intro s hs
      rw [hnorm]
      have := hP2 x (((K + 1 / 2 : ℝ) : ℂ) + s * I) hxr.1 hxr.2.1 hxr.2.2
        (by rw [hre]; exact hK) (by rw [hre]) (by rw [him]; exact habs hs) hx'
        (Or.inr (Or.inr (by rw [hre])))
      rw [hre] at this
      change _ ≤ Q * (ω x.re ^ 2 * ωK ^ 2) at this
      linarith [mul_assoc Q (ω x.re ^ 2) (ωK ^ 2)]
    · intro s hs
      rw [hnorm]
      have := hP1 x ((((-1 / 2 : ℝ)) : ℂ) + s * I) hx (Or.inr ⟨by rw [hre],
        by rw [him]; exact habs hs⟩)
      rw [hre] at this
      have h1 : ω (-1 / 2) ≤ 1 := hω1 _
      have h2 : B * ω x.re * ω (-1 / 2) ≤ B * ω x.re * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hB (hω0 _))
      linarith [mul_assoc B (ω x.re) (ω (-1 / 2))]
    · simp only [hcI, hconst]
      have h1 : Q * ω x.re ^ 2 * ωK ^ 2 ≤ Q * ω x.re * ωK ^ 2 := by
        have := hsq x.re
        have : 0 ≤ Q * ωK ^ 2 := by positivity
        nlinarith
      have h2 : 2 * η₂ * (Q * ω x.re ^ 2 * ωK ^ 2) ≤ 2 * η₂ * (Q * ω x.re * ωK ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have e : ω x.re * Φ = B * ω x.re * Λ + B * ω x.re * Λ + 2 * η₂ * (Q * ω x.re * ωK ^ 2) +
          2 * η₂ * (B * ω x.re * 1) := by rw [hΦ]; ring
      rw [e]
      linarith
  -- inner bound for `x` on the right side
  have hinnerR : ∀ x : ℂ, x.re = K + 1 / 2 → |x.im| ≤ η₁ →
      ‖altKer x * rectInt (fun y ↦ G x y * altKer y) (-1 / 2) (K + 1 / 2) (-η₂) η₂‖ ≤ ΦR := by
    intro x hx hxi
    have hxr : -1 / 2 ≤ x.re := by rw [hx]; exact hK
    have hP2' : ∀ y : ℂ, -1 / 2 ≤ y.re → y.re ≤ K + 1 / 2 → |y.im| ≤ η₂ →
        ((-1 / 2 ≤ y.re ∧ y.re ≤ K + 1 / 2 ∧ |y.im| = η₂) ∨ y.re = -1 / 2 ∨ y.re = K + 1 / 2) →
        ‖altKer x * (G x y * altKer y)‖ ≤ Q * ωK ^ 2 * ω y.re := by
      intro y h1 h2 h3 h4
      rw [hnorm]
      have := hP2 x y hxr hx.le hxi h1 h2 h3 (Or.inr (Or.inr hx)) h4
      rw [hx] at this
      change _ ≤ Q * (ωK ^ 2 * ω y.re ^ 2) at this
      have := hsq y.re
      have : 0 ≤ Q * ωK ^ 2 := by positivity
      nlinarith
    rw [hin]
    refine (norm_rectInt_le_of_bounds _ hK hη₂' (fun s ↦ Q * ωK ^ 2 * ω s)
      (fun s ↦ Q * ωK ^ 2 * ω s) (fun _ ↦ Q * ωK ^ 2) (fun _ ↦ Q * ωK ^ 2)
      ?_ ?_ ?_ ?_ ((hωc.intervalIntegrable _ _).const_mul _)
      ((hωc.intervalIntegrable _ _).const_mul _) intervalIntegrable_const
      intervalIntegrable_const).trans ?_
    · intro s hs
      have := hP2' (s + (-η₂ : ℝ) * I) (by rw [hre]; exact hs.1) (by rw [hre]; exact hs.2)
        (by rw [him, abs_neg, abs_of_pos hη₂]) (Or.inl ⟨by rw [hre]; exact hs.1,
          by rw [hre]; exact hs.2, by rw [him, abs_neg, abs_of_pos hη₂]⟩)
      rwa [hre] at this
    · intro s hs
      have := hP2' (s + (η₂ : ℝ) * I) (by rw [hre]; exact hs.1) (by rw [hre]; exact hs.2)
        (by rw [him, abs_of_pos hη₂]) (Or.inl ⟨by rw [hre]; exact hs.1,
          by rw [hre]; exact hs.2, by rw [him, abs_of_pos hη₂]⟩)
      rwa [hre] at this
    · intro s hs
      have := hP2' (((K + 1 / 2 : ℝ) : ℂ) + s * I) (by rw [hre]; exact hK) (by rw [hre])
        (by rw [him]; exact habs hs) (Or.inr (Or.inr (by rw [hre])))
      refine this.trans ?_
      have : ω ((((K + 1 / 2 : ℝ) : ℂ) + s * I).re) ≤ 1 := hω1 _
      have : 0 ≤ Q * ωK ^ 2 := by positivity
      nlinarith
    · intro s hs
      have := hP2' ((((-1 / 2 : ℝ)) : ℂ) + s * I) (by rw [hre]) (by rw [hre]; exact hK)
        (by rw [him]; exact habs hs) (Or.inr (Or.inl (by rw [hre])))
      refine this.trans ?_
      have : ω (((((-1 / 2 : ℝ)) : ℂ) + s * I).re) ≤ 1 := hω1 _
      have : 0 ≤ Q * ωK ^ 2 := by positivity
      nlinarith
    · simp only [hcI, hconst]
      rw [hΦR]
      linarith
  -- the outer integral
  refine (norm_rectInt_le_of_bounds _ hK hη₁' (fun s ↦ ω s * Φ) (fun s ↦ ω s * Φ)
    (fun _ ↦ ΦR) (fun _ ↦ Φ) ?_ ?_ ?_ ?_ ((hωc.intervalIntegrable _ _).mul_const _)
    ((hωc.intervalIntegrable _ _).mul_const _) intervalIntegrable_const
    intervalIntegrable_const).trans ?_
  · intro s hs
    have := hinner (s + (-η₁ : ℝ) * I) (Or.inl ⟨by rw [hre]; exact hs.1, by rw [hre]; exact hs.2,
      by rw [him, abs_neg, abs_of_pos hη₁]⟩)
    rwa [hre] at this
  · intro s hs
    have := hinner (s + (η₁ : ℝ) * I) (Or.inl ⟨by rw [hre]; exact hs.1, by rw [hre]; exact hs.2,
      by rw [him, abs_of_pos hη₁]⟩)
    rwa [hre] at this
  · intro s hs
    exact hinnerR (((K + 1 / 2 : ℝ) : ℂ) + s * I) (by rw [hre]) (by rw [him]; exact habs hs)
  · intro s hs
    have := hinner ((((-1 / 2 : ℝ)) : ℂ) + s * I) (Or.inr ⟨by rw [hre],
      by rw [him]; exact habs hs⟩)
    refine this.trans ?_
    have : ω (((((-1 / 2 : ℝ)) : ℂ) + s * I).re) ≤ 1 := hω1 _
    nlinarith
  · have e1 : (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s * Φ) = Λ * Φ :=
      intervalIntegral.integral_mul_const _ _
    simp only [e1, hconst]
    rw [hΦ, hΦR]
    nlinarith

end MockTheta.N75
