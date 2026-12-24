module

public import MockTheta.N72T270Law
public import MockTheta.N72CheckT270
public import MockTheta.N70T270
public import MockTheta.N41T270
public import QSeries.Modular.ResidueProjection
public import QSeries.Modular.ValenceThreeTwenty
import Mathlib.Tactic

/-!
# v247 Theorem 270 (1): `3c_D(F₁₀) ≡ 3H(D) (mod 2)` for all `D ≡ 3 (mod 8)`

Scope: the congruence of v247 Theorem 270 (1) (`MockTheta.N25.n25_HypT270`), with `3c_D(F₁₀)`
defined by the formula of that part (`n25_F10`; that it is a Fourier coefficient of a holomorphic
projection is not formalised). The proof deviates from v247 §2: instead of the holomorphic
projection `F₁₀ = π_hol(G₁₀)`, the Eisenstein-type form `E_B`, Sturm's theorem modulo `2` on
`M₄(Γ₀(160))` and Lemma P336, it proves an exact identity in characteristic `0`,

  `3c_D(F₁₀) = 3Σ_{y ∈ ℤ} H(D − 10y²) + 2(5p₂(D) − p₁(D))`   (`D ≡ 3 (mod 8)`, `n72_tt_identity`),

with `p₁`, `p₂` the numbers of odd positive solutions of `2n₁² + 2n₂² + 2n₃² + 5n₄² = D` and
`2n₁² + 5n₂² + 10n₃² + 10n₄² = D`, from which the congruence is visible: the terms `±y` pair up,
`H(D − 10y²) = 0` for odd `y`, `3H` is an integer on `3 (mod 4)`.

The identity: `Ψ = (3/2)(θ₂(20τ)Ĥ(2τ) − N̂_F/480) − 3(θ(10τ)Ĥ(τ) − N̂_G/480) − 2(5P₂ − P₁)`
(`MockTheta.N72T270Law`) is holomorphic with the `q`-expansion `Σ a(D)q^D` (`n72_ttPsi_hasSum`,
Vignéras completions `N̂_F`, `N̂_G` of `MockTheta.N72Vig10`, `MockTheta.N72Vig10G`), polynomially
bounded coefficients (`n72_tta_polyBd`), and `Ψ(γτ) = (10 / d)(cτ + d)²Ψ(τ)` on `Γ₀(160)`. On
`D ≡ 3 (mod 8)`, `a(D)` is the difference of the two sides of the identity (`n72_ttaQ_class`). The
projection `F = Σ_{j < 8} c_j Ψ(τ + j/8) = Σ_{D ≡ 3 (8)} a(D)q^D` has the same law on `Γ₀(320)`
(`n72_ttF_moebius`: `d ≡ a (mod 8)`, so no reindexing is needed), `a(D) = 0` for `D < 97` by the
kernel check `n72_T270_lt`, and `2·[SL₂(ℤ) : Γ₀(320)] ≤ 1152 < 12·97`, so `F = 0`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular
open MockTheta.N25 MockTheta.Z4 MockTheta.N70 MockTheta.N41
open UpperHalfPlane hiding I
open scoped MatrixGroups Manifold

namespace MockTheta.N72

/-! ## The coefficients of `Ψ` -/

/-- The coefficients of `Ψ`:
`(3/2)(A_F − C_F/480) − 3(A_G − C_G/480) − 2(5p₂ − p₁)`. -/
def n72_ttaQ (D : ℕ) : ℚ :=
  3 / 2 * (n72_taA D - n72_taC D / 480) - 3 * (n72_tbA D - n72_tbC D / 480) -
    2 * (5 * (oddCount 2 5 10 10 D : ℚ) - (oddCount 2 2 2 5 D : ℚ))

/-- The coefficients of `Ψ` in `ℂ`. -/
def n72_tta (D : ℕ) : ℂ := (n72_ttaQ D : ℂ)

/-- **The `q`-expansion of `Ψ`**. -/
theorem n72_ttPsi_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ n72_tta D * cexp (2 * π * I * τ * D)) (n72_ttPsi τ) := by
  have hF := n72_ta_hasSum hτ
  have hG := n72_tb_hasSum hτ
  have h1 : HasSum (fun D : ℕ ↦ (oddCount 2 2 2 5 D : ℂ) * cexp (2 * π * I * τ * D))
      (n72_ttP1 τ) := by
    have := hasSum_oddTh_four (a1 := 2) (a2 := 2) (a3 := 2) (a4 := 5) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hτ
    simpa only [Nat.cast_ofNat, n72_ttP1] using this
  have h2 : HasSum (fun D : ℕ ↦ (oddCount 2 5 10 10 D : ℂ) * cexp (2 * π * I * τ * D))
      (n72_ttP2 τ) := by
    have := hasSum_oddTh_four (a1 := 2) (a2 := 5) (a3 := 10) (a4 := 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hτ
    simpa only [Nat.cast_ofNat, n72_ttP2] using this
  rw [n72_ttPsi]
  convert ((hF.mul_left (3 / 2)).sub (hG.mul_left 3)).sub
    (((h2.mul_left 5).sub h1).mul_left 2) using 1
  funext D
  rw [n72_tta, n72_ttaQ]
  push_cast
  ring

/-- `Ψ = Σ_D a(D) q^D` on `ℍ`. -/
theorem n72_ttPsi_eq_qser {τ : ℂ} (hτ : 0 < τ.im) : n72_ttPsi τ = qser n72_tta τ :=
  (n72_ttPsi_hasSum hτ).tsum_eq.symm

/-! ## Polynomial bounds -/

lemma n72_tt_sum_bd {ι : Type*} (s : Finset ι) (f : ι → ℚ) {c B : ℚ}
    (hc : (s.card : ℚ) ≤ c) (hB : ∀ i ∈ s, |f i| ≤ B) (hB0 : 0 ≤ B) :
    |∑ i ∈ s, f i| ≤ c * B :=
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := sum_le_sum hB
    _ = s.card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ c * B := by gcongr

lemma n72_tt_card_Icc {X : ℤ} (hX : 0 ≤ X) : ((Icc (-X) X).card : ℚ) = 2 * X + 1 := by
  rw [Int.card_Icc]
  have : (X + 1 - -X).toNat = ((2 * X + 1 : ℤ)).toNat := by congr 1; ring
  rw [this, show (((2 * X + 1 : ℤ)).toNat : ℚ) = (((2 * X + 1 : ℤ).toNat : ℤ) : ℚ) by
    push_cast; rfl, Int.toNat_of_nonneg (by omega)]
  push_cast; ring

lemma n72_tt_card_box {p : ℤ × ℤ → Prop} [DecidablePred p] {X Y : ℤ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) : ((((Icc (-X) X) ×ˢ (Icc (-Y) Y)).filter p).card : ℚ) ≤
      (2 * X + 1) * (2 * Y + 1) := by
  have h := card_filter_le ((Icc (-X) X) ×ˢ (Icc (-Y) Y)) p
  rw [card_product] at h
  have h' : ((((Icc (-X) X) ×ˢ (Icc (-Y) Y)).filter p).card : ℚ)
      ≤ ((Icc (-X) X).card : ℚ) * ((Icc (-Y) Y).card : ℚ) := by
    exact_mod_cast h
  rwa [n72_tt_card_Icc hX, n72_tt_card_Icc hY] at h'

lemma n72_tt_hurwitz_bd (D k : ℕ) (hk : k ≤ D) : |hurwitzH k| ≤ 27 * ((D : ℚ) + 1) ^ 3 := by
  refine (abs_hurwitzH_le k).trans ?_
  have h1 : (k : ℚ) ≤ D := by exact_mod_cast hk
  have h0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have : (k : ℚ) ^ 3 ≤ (D : ℚ) ^ 3 := by gcongr
  nlinarith [sq_nonneg (D : ℚ), Nat.cast_nonneg (α := ℚ) D]

lemma n72_tt_sign_bd (a : ℤ) : -1 ≤ Int.sign a ∧ Int.sign a ≤ 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos h]; omega

lemma n72_tt_sign_abs (a b : ℤ) : |Int.sign a - Int.sign b| ≤ 2 := by
  have := n72_tt_sign_bd a; have := n72_tt_sign_bd b
  rw [abs_le]; constructor <;> omega

lemma n72_abs_taA (D : ℕ) : |n72_taA D| ≤ 54 * ((D : ℚ) + 1) ^ 4 := by
  have hc : ((n72_taYs D).card : ℚ) ≤ 2 * ((D : ℚ) + 1) := by
    have h1 : (n72_taYs D).card ≤ (Icc (-(D : ℤ)) D).card := card_filter_le _ _
    have h2 := n72_tt_card_Icc (X := (D : ℤ)) (by positivity)
    have h1' : ((n72_taYs D).card : ℚ) ≤ ((Icc (-(D : ℤ)) D).card : ℚ) := by exact_mod_cast h1
    rw [h2] at h1'; push_cast at h1'; linarith
  have h := n72_tt_sum_bd (n72_taYs D) _ hc
    (fun m _ ↦ n72_tt_hurwitz_bd D ((D - 5 * m.natAbs ^ 2) / 2) (by omega)) (by positivity)
  rw [n72_taA]
  calc _ ≤ _ := h
    _ = _ := by ring

lemma n72_abs_tbA (D : ℕ) : |n72_tbA D| ≤ 54 * ((D : ℚ) + 1) ^ 4 := by
  have hc : ((n72_tbYs D).card : ℚ) ≤ 2 * ((D : ℚ) + 1) := by
    have h1 : (n72_tbYs D).card ≤ (Icc (-(D : ℤ)) D).card := card_filter_le _ _
    have h2 := n72_tt_card_Icc (X := (D : ℤ)) (by positivity)
    have h1' : ((n72_tbYs D).card : ℚ) ≤ ((Icc (-(D : ℤ)) D).card : ℚ) := by exact_mod_cast h1
    rw [h2] at h1'; push_cast at h1'; linarith
  have h := n72_tt_sum_bd (n72_tbYs D) _ hc
    (fun m _ ↦ n72_tt_hurwitz_bd D (D - 10 * m.natAbs ^ 2) (by omega)) (by positivity)
  rw [n72_tbA]
  calc _ ≤ _ := h
    _ = _ := by ring

lemma n72_abs_taC (D : ℕ) : |(n72_taC D : ℚ)| ≤ 4 * 10 ^ 9 * ((D : ℚ) + 1) ^ 4 := by
  have hc := n72_tt_card_box (p := fun n : ℤ × ℤ ↦ 5 * n.1 ^ 2 - 2 * n.2 ^ 2 = (D : ℤ))
    (X := 80 * (D : ℤ)) (Y := 160 * (D : ℤ)) (by positivity) (by positivity)
  have hB : ∀ n ∈ n72_taT D, |((if n.1 % 2 = 1 then n72_taW n else 0 : ℤ) : ℚ)| ≤
      68800 * D := fun n hn ↦ by
    simp only [n72_taT, mem_filter, mem_product, mem_Icc] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hn
    have hz : |(if n.1 % 2 = 1 then n72_taW n else 0 : ℤ)| ≤ 68800 * D := by
      split_ifs
      · unfold n72_taW
        rw [abs_mul]
        have hL : |190 * n.1 - 120 * n.2| ≤ 34400 * D := by rw [abs_le]; constructor <;> omega
        calc _ ≤ 2 * (34400 * (D : ℤ)) :=
              mul_le_mul (n72_tt_sign_abs _ _) hL (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      · simp
    exact_mod_cast hz
  have h := n72_tt_sum_bd (n72_taT D) _ hc hB (by positivity)
  rw [n72_taC, Int.cast_sum]
  push_cast at hc h ⊢
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg D
  refine h.trans ?_
  have e5 : (0 : ℚ) ≤ ((D : ℚ) + 1) ^ 3 := by positivity
  have e1 : (2 * (80 * (D : ℚ)) + 1) ≤ 160 * ((D : ℚ) + 1) := by linarith
  have e2 : (2 * (160 * (D : ℚ)) + 1) ≤ 320 * ((D : ℚ) + 1) := by linarith
  have e3 : (68800 * (D : ℚ)) ≤ 68800 * ((D : ℚ) + 1) := by linarith
  have e4 : ((D : ℚ) + 1) ^ 3 ≤ ((D : ℚ) + 1) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ (160 * ((D : ℚ) + 1)) * (320 * ((D : ℚ) + 1)) * (68800 * ((D : ℚ) + 1)) := by
        gcongr
    _ = 3522560000 * ((D : ℚ) + 1) ^ 3 := by ring
    _ ≤ _ := by linarith

lemma n72_abs_tbC (D : ℕ) : |(n72_tbC D : ℚ)| ≤ 4 * 10 ^ 9 * ((D : ℚ) + 1) ^ 4 := by
  have hc := n72_tt_card_box (p := fun n : ℤ × ℤ ↦ 10 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ))
    (X := 40 * (D : ℤ)) (Y := 160 * (D : ℤ)) (by positivity) (by positivity)
  have hB : ∀ n ∈ n72_tbT D, |((n72_tbW n : ℤ) : ℚ)| ≤ 68800 * D := fun n hn ↦ by
    simp only [n72_tbT, mem_filter, mem_product, mem_Icc] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hn
    have hz : |n72_tbW n| ≤ 68800 * D := by
      unfold n72_tbW
      rw [abs_mul]
      have hL : |380 * n.1 - 120 * n.2| ≤ 34400 * D := by rw [abs_le]; constructor <;> omega
      calc _ ≤ 2 * (34400 * (D : ℤ)) :=
            mul_le_mul (n72_tt_sign_abs _ _) hL (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    exact_mod_cast hz
  have h := n72_tt_sum_bd (n72_tbT D) _ hc hB (by positivity)
  rw [n72_tbC, Int.cast_sum]
  push_cast at hc h ⊢
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg D
  refine h.trans ?_
  have e5 : (0 : ℚ) ≤ ((D : ℚ) + 1) ^ 3 := by positivity
  have e1 : (2 * (40 * (D : ℚ)) + 1) ≤ 80 * ((D : ℚ) + 1) := by linarith
  have e2 : (2 * (160 * (D : ℚ)) + 1) ≤ 320 * ((D : ℚ) + 1) := by linarith
  have e3 : (68800 * (D : ℚ)) ≤ 68800 * ((D : ℚ) + 1) := by linarith
  have e4 : ((D : ℚ) + 1) ^ 3 ≤ ((D : ℚ) + 1) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ (80 * ((D : ℚ) + 1)) * (320 * ((D : ℚ) + 1)) * (68800 * ((D : ℚ) + 1)) := by
        gcongr
    _ = 1761280000 * ((D : ℚ) + 1) ^ 3 := by ring
    _ ≤ _ := by linarith

lemma n72_oddCount_le (a1 a2 a3 a4 D : ℕ) :
    (oddCount a1 a2 a3 a4 D : ℚ) ≤ ((D : ℚ) + 1) ^ 4 := by
  have h := card_filter_le ((range (D + 1) ×ˢ range (D + 1)) ×ˢ
    (range (D + 1) ×ˢ range (D + 1))) (fun v : (ℕ × ℕ) × (ℕ × ℕ) ↦
      v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
        a1 * v.1.1 ^ 2 + a2 * v.1.2 ^ 2 + a3 * v.2.1 ^ 2 + a4 * v.2.2 ^ 2 = D)
  simp only [card_product, card_range] at h
  have h' : (oddCount a1 a2 a3 a4 D : ℚ) ≤
      ((D + 1) * (D + 1) * ((D + 1) * (D + 1)) : ℕ) := by exact_mod_cast h
  push_cast at h'
  linarith [show ((D : ℚ) + 1) ^ 4 = ((D : ℚ) + 1) * ((D : ℚ) + 1) *
    (((D : ℚ) + 1) * ((D : ℚ) + 1)) by ring]

/-- **The coefficients of `Ψ` are polynomially bounded**: `‖a(D)‖ ≤ 10⁸ (D + 1)⁴`. -/
theorem n72_tta_polyBd : PolyBdC n72_tta := by
  refine ⟨10 ^ 8, 4, fun D ↦ ?_⟩
  rw [n72_tta, norm_ratCast]
  obtain ⟨l1, u1⟩ := abs_le.1 (n72_abs_taA D)
  obtain ⟨l2, u2⟩ := abs_le.1 (n72_abs_taC D)
  obtain ⟨l3, u3⟩ := abs_le.1 (n72_abs_tbA D)
  obtain ⟨l4, u4⟩ := abs_le.1 (n72_abs_tbC D)
  have p1 := n72_oddCount_le 2 2 2 5 D
  have p2 := n72_oddCount_le 2 5 10 10 D
  have p1' : (0 : ℚ) ≤ oddCount 2 2 2 5 D := Nat.cast_nonneg _
  have p2' : (0 : ℚ) ≤ oddCount 2 5 10 10 D := Nat.cast_nonneg _
  have hq : |n72_ttaQ D| ≤ 10 ^ 8 * ((D : ℚ) + 1) ^ 4 := by
    rw [n72_ttaQ, abs_le]
    constructor <;> linarith
  have hq' : ((|n72_ttaQ D| : ℚ) : ℝ) ≤ ((10 ^ 8 * ((D : ℚ) + 1) ^ 4 : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hq' ⊢
  exact hq'

/-! ## The coefficients on `D ≡ 3 (mod 8)` -/

/-- A sum of an even function over a symmetric set without `0` is twice the sum over its
positive part. -/
lemma n72_sum_symm {s : Finset ℤ} (hs : ∀ y ∈ s, -y ∈ s) (h0 : (0 : ℤ) ∉ s) {f : ℤ → ℚ}
    (hf : ∀ y, f (-y) = f y) : ∑ y ∈ s, f y = 2 * ∑ y ∈ s.filter (0 < ·), f y := by
  rw [← sum_filter_add_sum_filter_not s (0 < ·)]
  have himg : s.filter (fun y ↦ ¬ 0 < y) = (s.filter (0 < ·)).image Neg.neg := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hy, hy'⟩
      have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
      exact ⟨-y, ⟨hs y hy, by omega⟩, by ring⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨hs z hz, by omega⟩
  rw [himg, sum_image (fun x _ y _ h ↦ neg_injective h)]
  simp only [hf]
  ring

lemma n72_natAbs_sq_mod8 {m : ℤ} (hm : m % 2 = 1) : (m.natAbs ^ 2) % 8 = 1 := by
  have h := n72_odd_sq_mod8 hm
  have e : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq m
  omega

/-- On `D ≡ 3 (mod 8)`: `A_F(D) = (2/3)·Σ_{j ≥ 1 odd, 5j² < D} 3H((D − 5j²)/2)`. -/
lemma n72_taA_class {D : ℕ} (h8 : D % 8 = 3) : n72_taA D = 2 / 3 * n25_e_F10hol D := by
  have hsymm : ∀ y ∈ n72_taYs D, -y ∈ n72_taYs D := fun y hy ↦ by
    simp only [n72_taYs, mem_filter, mem_Icc, Int.natAbs_neg] at hy ⊢
    omega
  have h0 : (0 : ℤ) ∉ n72_taYs D := by simp [n72_taYs]
  rw [n72_taA, n72_sum_symm hsymm h0 (f := fun m ↦ hurwitzH ((D - 5 * m.natAbs ^ 2) / 2))
    (fun y ↦ by simp only [Int.natAbs_neg]), n25_e_F10hol]
  suffices key : ∑ y ∈ (n72_taYs D).filter (0 < ·), hurwitzH ((D - 5 * y.natAbs ^ 2) / 2) =
      ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
        z4_H3 ((D - 5 * j ^ 2) / 2) / 3 by
    rw [key, ← sum_div]; ring
  refine sum_nbij' (fun m ↦ m.natAbs) (fun n ↦ (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [n72_taYs, mem_filter, mem_Icc] at hm
    obtain ⟨⟨⟨h1, h2⟩, hm2, h5, -⟩, hpos⟩ := hm
    have hs := n72_natAbs_sq_mod8 hm2
    have ha : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hpos.le
    simp only [mem_filter, mem_range]
    refine ⟨by omega, by omega, ?_⟩
    rcases h5.lt_or_eq with h | h
    · exact h
    · exfalso; omega
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hn1, hn2, hn3⟩ := hn
    have hs := n72_natAbs_sq_mod8 (m := (n : ℤ)) (by omega)
    simp only [Int.natAbs_natCast] at hs
    have hnn : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    simp only [n72_taYs, mem_filter, mem_Icc, Int.natAbs_natCast]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩
  · intro m hm
    simp only [mem_filter] at hm
    exact Int.natAbs_of_nonneg hm.2.le
  · intro n _
    simp
  · intro m hm
    simp only [n72_taYs, mem_filter, mem_Icc] at hm
    obtain ⟨⟨-, hm2, h5, -⟩, hpos⟩ := hm
    have hs := n72_natAbs_sq_mod8 hm2
    rw [n72_z4H3_eq_hurwitz (by omega)]
    ring

/-- On `D ≡ 3 (mod 8)`: `(3/2)(A_F − C_F/480) = 3c_D(F₁₀)`. -/
lemma n72_taF_class {D : ℕ} (h8 : D % 8 = 3) :
    3 / 2 * (n72_taA D - n72_taC D / 480) = n25_F10 D := by
  rw [n72_ta_coeff h8, n72_taA_class h8, n25_F10, n25_e_F10non, ← sum_div]
  push_cast
  ring

/-- **On `D ≡ 3 (mod 8)`, `a(D)` is the difference of the two sides of the identity**. -/
lemma n72_ttaQ_class {D : ℕ} (h8 : D % 8 = 3) :
    n72_ttaQ D = n25_F10 D - 3 * n72_tbA D -
      2 * (5 * (oddCount 2 5 10 10 D : ℚ) - (oddCount 2 2 2 5 D : ℚ)) := by
  rw [n72_ttaQ, n72_taF_class h8, n72_tbC_eq_zero h8]
  push_cast
  ring

/-- The residue `3` mod `8`. -/
def n72_ttS : Finset ℕ := {3}

lemma n72_ttS_lt : ∀ s ∈ n72_ttS, s < 8 := by decide

lemma n72_mem_ttS {D : ℕ} : D % 8 ∈ n72_ttS ↔ D % 8 = 3 := by simp [n72_ttS]

/-- The projected coefficients vanish below `97` (kernel check `n72_T270_lt`). -/
lemma n72_ttb_lt {D : ℕ} (hD : D < 97) : residueProj 8 n72_ttS n72_tta D = 0 := by
  unfold residueProj
  split_ifs with h
  · have h8 := n72_mem_ttS.1 h
    rw [n72_tta, n72_ttaQ_class h8, n72_T270_lt hD h8]
    push_cast
    ring
  · rfl

/-! ## The projection and its law on `Γ₀(320)` -/

/-- `F = Σ_{D ≡ 3 (mod 8)} a(D) q^D`. -/
def n72_ttF (τ : ℂ) : ℂ := qser (residueProj 8 n72_ttS n72_tta) τ

/-- `F(τ) = Σ_{j < 8} c_j Ψ(τ + j/8)`. -/
lemma n72_ttF_eq_sum {τ : ℂ} (hτ : 0 < τ.im) :
    n72_ttF τ = ∑ j ∈ range 8, projCoef 8 n72_ttS j * n72_ttPsi (τ + j / 8) := by
  rw [n72_ttF, ← qser_residueProj n72_tta_polyBd (by norm_num) n72_ttS_lt hτ]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [n72_ttPsi_eq_qser (by simpa using hτ)]
  push_cast
  rfl

/-- `ad ≡ 1 (mod 8)` forces `d ≡ a (mod 8)`. -/
lemma n72_tt_dma {a d : ℤ} (h : a * d % 8 = 1) : (d - a) % 8 = 0 := by
  have ha : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 := by omega
  have hd : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨ d % 8 = 4 ∨ d % 8 = 5 ∨
      d % 8 = 6 ∨ d % 8 = 7 := by omega
  rw [Int.mul_emod] at h
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;>
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd <;>
    rw [ha, hd] at h <;> norm_num at h <;> omega

/-- **One shifted term**: for `ad − bc = 1`, `c = 320k`,
`Ψ(γτ + j/8) = (10 / d)(cτ + d)² Ψ(τ + j/8)`. -/
lemma n72_ttPsi_shift {a b c d : ℤ} (hdet : a * d - b * c = 1) {k : ℤ} (hc : c = 320 * k)
    (j : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    n72_ttPsi ((a * τ + b) / (c * τ + d) + j / 8) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * n72_ttPsi (τ + j / 8) := by
  have had : a * d % 8 = 1 := by
    rw [show a * d = 1 + 8 * (40 * b * k) by rw [hc] at hdet; linear_combination hdet,
      Int.add_mul_emod_self_left]
    rfl
  obtain ⟨t, ht⟩ : (8 : ℤ) ∣ d - a := Int.dvd_of_emod_eq_zero (n72_tt_dma had)
  have hdetj : (a + 40 * k * j) * (d - 40 * k * j) - (b + j * t - 5 * k * j * j) * c = 1 := by
    linear_combination hdet + 40 * k * j * ht + (-(j * t - 5 * k * j * j)) * hc
  have hσ : 0 < (τ + (j : ℂ) / 8).im := by simpa using hτ
  have h := n72_ttPsi_moebius hdetj ⟨2 * k, by rw [hc]; ring⟩ hσ
  have hW0 : (c : ℂ) * τ + d ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him
    rcases mul_eq_zero.1 him with h1 | h1
    · have hc0 : c = 0 := by exact_mod_cast h1
      have hd0 : d = 0 := by
        have : (d : ℝ) = 0 := by simpa [hc0] using congrArg Complex.re h0
        exact_mod_cast this
      rw [hc0, hd0] at hdet; simp at hdet
    · linarith
  have hcC : (c : ℂ) = 320 * k := by rw [hc]; push_cast; ring
  have htC : (d : ℂ) - a = 8 * t := by exact_mod_cast ht
  have hden : (c : ℂ) * (τ + (j : ℂ) / 8) + ((d - 40 * k * j : ℤ) : ℂ) = c * τ + d := by
    push_cast; rw [hcC]; ring
  have harg : (((a + 40 * k * j : ℤ) : ℂ) * (τ + (j : ℂ) / 8) +
      ((b + j * t - 5 * k * j * j : ℤ) : ℂ)) /
      ((c : ℂ) * (τ + (j : ℂ) / 8) + ((d - 40 * k * j : ℤ) : ℂ)) =
      (a * τ + b) / (c * τ + d) + j / 8 := by
    rw [hden, div_add' _ _ _ hW0]
    congr 1
    push_cast
    linear_combination (-((j : ℂ) * τ / 8)) * hcC + (-(j : ℂ) / 8) * htC
  have hchi : moebChi 10 1 (d - 40 * k * j) = moebChi 10 1 d := by
    refine moebChi_congr 10 1 ?_
    rw [show d - 40 * k * j = d + ((4 * (10 * 1) : ℕ) : ℤ) * (-(k * j)) by push_cast; ring,
      Int.add_mul_emod_self_left]
  rw [harg, hchi, hden] at h
  exact h

/-- **The law of `F` on `Γ₀(320)`**: for `ad − bc = 1` with `320 ∣ c`,
`F(γτ) = (10 / d)(cτ + d)² F(τ)`. -/
theorem n72_ttF_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 320 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_ttF ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_ttF τ := by
  obtain ⟨k, hk⟩ := hc
  have hw := im_moebius_pos hdet hτ
  rw [n72_ttF_eq_sum hw, n72_ttF_eq_sum hτ, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [n72_ttPsi_shift hdet hk j hτ]
  ring

/-! ## The valence step -/

/-- **`F = 0`**: `F` is projectively invariant of weight `2` on `Γ₀(320)`,
`O(e^{−2π·97 Im τ})` at `i∞`, and `2·576 < 12·97`. -/
theorem n72_ttF_eq_zero {τ : ℂ} (hτ : 0 < τ.im) : n72_ttF τ = 0 := by
  have hb := polyBdC_residueProj n72_tta_polyBd 8 n72_ttS
  set f : ℍ → ℂ := fun τ ↦ n72_ttF τ with hf
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (qser_differentiableOn hb).congr fun τ hτ ↦ ?_
    simp only [hf, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
    rfl
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 320 → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * f τ := by
    intro γ hγ
    refine ⟨moebChi 10 1 (γ 1 1), fun τ ↦ ?_⟩
    have hc : (320 : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 320).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.2; rw [Matrix.det_fin_two] at this; exact this
    have h := n72_ttF_moebius hdet hc τ.im_pos
    simp only [hf]
    rw [coe_specialLinearGroup_apply]
    simpa using h
  obtain ⟨K, A, hK⟩ := qser_growth hb
  obtain ⟨K', hK'⟩ := qser_decay hb (B := 97) fun n hn ↦ n72_ttb_lt hn
  have hzero := eq_zero_of_projInvariant_Gamma0 (N := 320) (by norm_num) (k := 2) f hmd hinv
    ⟨K, A, fun τ ↦ hK τ τ.im_pos⟩ 97 ⟨K', 1, fun τ hτ ↦ by
      have := hK' τ hτ; push_cast at this; exact this⟩
    576 index_Gamma0_threeTwenty_le (by norm_num)
  exact hzero ⟨τ, hτ⟩

/-- **The exact identity**: for every `D ≡ 3 (mod 8)`,
`3c_D(F₁₀) = 3Σ_{y ∈ ℤ} H(D − 10y²) + 2(5p₂(D) − p₁(D))`. -/
theorem n72_tt_identity {D : ℕ} (h8 : D % 8 = 3) :
    n25_F10 D = 3 * n72_tbA D +
      2 * (5 * (oddCount 2 5 10 10 D : ℚ) - (oddCount 2 2 2 5 D : ℚ)) := by
  have hz := qser_eq_zero (polyBdC_residueProj n72_tta_polyBd 8 n72_ttS)
    (fun τ hτ ↦ n72_ttF_eq_zero hτ) D
  simp only [residueProj, n72_mem_ttS.2 h8, ↓reduceIte, n72_tta] at hz
  have h : n72_ttaQ D = 0 := by exact_mod_cast hz
  rw [n72_ttaQ_class h8] at h
  linarith

/-! ## The congruence -/

/-- `3H(D − 10y²)` is an integer for `D ≡ 3 (mod 8)`, `10y² ≤ D` (it is `0` for odd `y`). -/
lemma n72_tt_term_int {D : ℕ} (h8 : D % 8 = 3) {y : ℤ} (hy : 10 * y.natAbs ^ 2 ≤ D) :
    ∃ n : ℤ, 3 * hurwitzH (D - 10 * y.natAbs ^ 2) = n := by
  rcases Nat.even_or_odd y.natAbs with ⟨u, hu⟩ | hodd
  · have ht : y.natAbs ^ 2 = 4 * u ^ 2 := by rw [hu]; ring
    have hk : (D - 10 * y.natAbs ^ 2) % 4 = 3 := by omega
    obtain ⟨m, hm, -⟩ := z4_H3_mod hk
    exact ⟨m, by rw [← n72_z4H3_eq_hurwitz (by omega), hm]⟩
  · have hs := n72_natAbs_sq_mod8 (m := (y.natAbs : ℤ)) (by
      obtain ⟨u, hu⟩ := hodd; omega)
    simp only [Int.natAbs_natCast] at hs
    refine ⟨0, ?_⟩
    rw [hurwitzH_eq_zero_of_mod (by omega)]
    simp

/-- **v247 Theorem 270 (1), the congruence**: for every `D ≡ 3 (mod 8)`, `3c_D(F₁₀)` and `3H(D)`
are integers and `3c_D(F₁₀) ≡ 3H(D) (mod 2)` (`n25_HypT270`).

Scope: `3c_D(F₁₀)` is by definition the right-hand side `n25_F10 D` of the formula of part (1)
(that it is a Fourier coefficient of a holomorphic projection is not formalised), and `3H` is
`Z4.z4_H3`. Instead of the holomorphic projection, `E_B`, Sturm's theorem mod `2` and Lemma P336
of v247 §2, the proof uses the exact identity `n72_tt_identity` (two Vignéras completions over
`ℚ(√10)` and two products of odd theta series, valence on `Γ₀(320)`, kernel check for `D < 97`).
[formalises: v247 Theorem 270 (1, the congruence)] -/
theorem n72_T270 : n25_HypT270 := by
  intro D h8
  have hid := n72_tt_identity h8
  have h0 : (0 : ℤ) ∈ n72_tbYs D := by simp [n72_tbYs]
  have hsymm : ∀ y ∈ (n72_tbYs D).erase 0, -y ∈ (n72_tbYs D).erase 0 := fun y hy ↦ by
    simp only [n72_tbYs, mem_erase, mem_filter, mem_Icc, Int.natAbs_neg] at hy ⊢
    omega
  have hA : n72_tbA D = hurwitzH D + 2 * ∑ y ∈ ((n72_tbYs D).erase 0).filter (0 < ·),
      hurwitzH (D - 10 * y.natAbs ^ 2) := by
    rw [n72_tbA, ← add_sum_erase _ _ h0,
      n72_sum_symm hsymm (notMem_erase 0 _)
        (f := fun y ↦ hurwitzH (D - 10 * y.natAbs ^ 2)) (fun y ↦ by simp only [Int.natAbs_neg])]
    simp
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∑ y ∈ ((n72_tbYs D).erase 0).filter (0 < ·),
      3 * hurwitzH (D - 10 * y.natAbs ^ 2) = N := by
    refine sum_induction _ (fun x : ℚ ↦ ∃ n : ℤ, x = n) ?_ ⟨0, by simp⟩ ?_
    · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨m + n, by push_cast; ring⟩
    · intro y hy
      simp only [mem_filter, mem_erase, n72_tbYs, mem_Icc] at hy
      exact n72_tt_term_int h8 hy.1.2.2
  obtain ⟨b, hb, -⟩ := z4_H3_mod (D := D) (by omega)
  have hH : z4_H3 D = 3 * hurwitzH D := n72_z4H3_eq_hurwitz (by omega)
  refine ⟨b + 2 * N + 2 * (5 * (oddCount 2 5 10 10 D : ℤ) - (oddCount 2 2 2 5 D : ℤ)), b, ?_,
    hb, ?_⟩
  · have hN' : 3 * ∑ y ∈ ((n72_tbYs D).erase 0).filter (0 < ·),
        hurwitzH (D - 10 * y.natAbs ^ 2) = N := by rw [mul_sum]; exact hN
    have hb' : 3 * hurwitzH D = b := hH.symm.trans hb
    rw [hid, hA]
    push_cast
    linear_combination hb' + 2 * hN'
  · unfold Int.ModEq
    omega

/-- The small-divisor form of the congruence (`n70_LatT270`). -/
theorem n72_latT270 : n70_LatT270 := n70_hypT270_iff_lat.1 n72_T270

/-- **v247 Theorem 270**: (1) for every `D ≡ 3 (mod 8)`, `3c_D(F₁₀)` is an integer and
`3c_D(F₁₀) ≡ 3H(D) (mod 2)`; (2) for `D ≡ 3 (mod 8)` with `(D/5) = +1`, the statement of
`n41_theorem270_two`.

Scope: `3c_D(F₁₀)` is by definition the right-hand side `n25_F10 D` of the formula of part (1);
that it is the `D`-th coefficient of the holomorphic projection `F₁₀ = π_hol(G₁₀)` is not
formalised. Part (1) is `n72_T270` (exact identity and valence instead of Sturm's theorem mod
`2`), part (2) is `n41_theorem270_two` (elementary).
[formalises: v247 Theorem 270 (1 and 2, with 3c_D(F₁₀) defined by its formula)] -/
theorem n72_theorem270 :
    (∀ D : ℕ, D % 8 = 3 → (∃ a : ℤ, n25_F10 D = a) ∧
      ∃ a b : ℤ, n25_F10 D = a ∧ z4_H3 D = b ∧ a ≡ b [ZMOD 2]) ∧
    (∀ D : ℕ, D % 8 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
      (∀ j m : ℤ, 5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ)) ∧ n25_e_F10non D = 0 ∧
        (2 : ℤ) ∣ n25_nh5 D ∧
        ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2]) := by
  refine ⟨fun D h8 ↦ ?_, fun D h8 h5 ↦ n41_theorem270_two D h8 h5⟩
  obtain ⟨a, b, ha, hb, hab⟩ := n72_T270 D h8
  exact ⟨⟨a, ha⟩, a, b, ha, hb, hab⟩

end MockTheta.N72
