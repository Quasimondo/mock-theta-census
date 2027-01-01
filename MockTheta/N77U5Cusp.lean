module

public import MockTheta.N77U5Nu
public import QSeries.Modular.ThetaCuspDecay
import Mathlib.Tactic

/-!
# v282 Lemma P393 (1): vanishing at every cusp with invariant order `≥ 1/40`

For every `γ = (a b; c d) ∈ SL₂(ℤ)` and `Im τ ≥ 20`, each of the eight functions satisfies
`‖f(γτ)‖ ≤ 4e^{18} ‖cτ + d‖^{3/2} e^{−2π Im τ/40}` (`n77_u5_cusp`), i.e. `f ∣_{3/2} γ` is
`O(e^{−2π Im τ/40})` at `i∞`: invariant order `≥ 1/40` at the cusp `γ∞`.

Each theta factor `S_{K,ν}(Mτ) = −iΘ_{(A/2B, 0)}(Bτ)` (`B = KM`, `A = M(2ν − K)`) decays at the
cusp `γ∞` with order `D²/(8B)`, `D = hermDist(Aa, gcd(B, c))` (`norm_thetaChar_scaled_decay`).
`D` depends only on `a mod 80` and `c mod 40`, and the sum of the orders over the three factors
of each `W` is `≥ 1/40`: a finite check over `a < 80`, `c < 40` (`n77_u5_check`, by `decide`).
-/

@[expose] public section

open Complex
open scoped QTheory Real MatrixGroups
open UpperHalfPlane hiding I

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Modular

/-- Decay of one theta factor `S_{K,ν}(M·γτ)`. -/
lemma n77_u5_S_decay {K M : ℕ} (hK : 0 < K) (hM : 0 < M) (ν : ℤ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hτ : ((K * M : ℕ) : ℝ) ≤ τ.im) :
    ‖signedTheta K ν (M * ((γ • τ : ℍ) : ℂ))‖ ≤ Real.exp 6 * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) *
      Real.exp (-(π * τ.im * (hermDist (M * (2 * ν - K) * γ 0 0)
        (Int.gcd ((K * M : ℕ) : ℤ) (γ 1 0)) : ℝ) ^ 2 / (4 * ((K * M : ℕ) : ℝ)))) := by
  have h := norm_thetaChar_scaled_decay (B := K * M) (by positivity) (M * (2 * ν - K)) γ τ hτ
  rw [signedTheta_eq_thetaChar hK, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e1 : ((ν : ℂ) / K - 1 / 2) = (((M * (2 * ν - K) : ℤ) / (2 * (K * M : ℕ)) : ℝ) : ℂ) := by
    push_cast; field_simp
  have e2 : (K : ℂ) * (M * ((γ • τ : ℍ) : ℂ)) = ((K * M : ℕ) : ℂ) * ((γ • τ : ℍ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  exact h

lemma n77_u5_exp_comb {y D1 D2 D3 : ℝ} (hy : 0 ≤ y) (h : 4 ≤ 10 * D1 ^ 2 + 5 * D2 ^ 2 + D3 ^ 2) :
    Real.exp (-(π * y * D1 ^ 2 / (4 * 2))) * Real.exp (-(π * y * D2 ^ 2 / (4 * 4))) *
      Real.exp (-(π * y * D3 ^ 2 / (4 * 20))) ≤ Real.exp (-(2 * π * y / 40)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have := Real.pi_pos
  nlinarith [mul_nonneg this.le hy]

/-! ### The finite check -/

/-- The three `D`-values of one `W` give total order `≥ 1/40`. -/
def n77_u5_ok (A1 A2 A3 : ℤ) (a c : ℤ) : Prop :=
  4 ≤ 10 * hermDist (A1 * a) (Int.gcd 2 c) ^ 2 + 5 * hermDist (A2 * a) (Int.gcd 4 c) ^ 2 +
    hermDist (A3 * a) (Int.gcd 20 c) ^ 2

/-- Boolean form of `n77_u5_ok`. -/
def n77_u5_okb (A1 A2 A3 : ℤ) (a c : ℤ) : Bool :=
  decide (4 ≤ 10 * hermDist (A1 * a) (Int.gcd 2 c) ^ 2 + 5 * hermDist (A2 * a) (Int.gcd 4 c) ^ 2 +
    hermDist (A3 * a) (Int.gcd 20 c) ^ 2)

lemma n77_u5_ok_of {A1 A2 A3 a c : ℤ} (h : n77_u5_okb A1 A2 A3 a c = true) :
    n77_u5_ok A1 A2 A3 a c := by
  simpa [n77_u5_okb, n77_u5_ok] using h

lemma n77_u5_check : ∀ a : ℕ, a < 80 → ∀ c : ℕ, c < 40 → ¬(a % 2 = 0 ∧ c % 2 = 0) →
    ¬(a % 5 = 0 ∧ c % 5 = 0) →
    (n77_u5_okb (-2) (-4) (-18) a c && n77_u5_okb (-2) (-4) 2 a c &&
    n77_u5_okb (-2) (-4) (-14) a c && n77_u5_okb (-2) (-4) 6 a c &&
    n77_u5_okb (-2) (-6) (-8) a c && n77_u5_okb (-2) (-6) (-16) a c) = true := by
  decide +kernel

lemma n77_u5_hd_red {B : ℕ} (hB : 0 < B) (hB40 : B ∣ 40) (A a c : ℤ) :
    hermDist (A * a) (Int.gcd B c) = hermDist (A * (a % 80)) (Int.gcd B (c % 40)) := by
  obtain ⟨t, ht⟩ := hB40
  have hg : Int.gcd B c = Int.gcd B (c % 40) := by
    have : c = c % 40 + (t * (c / 40)) * (B : ℤ) := by
      have := Int.mul_ediv_add_emod c 40
      rw [show (40 : ℤ) = (B * t : ℕ) by exact_mod_cast ht] at this ⊢
      push_cast at this ⊢
      linear_combination -this
    conv_lhs => rw [this]
    exact Int.gcd_add_mul_right_right _ _ _
  rw [← hg]
  set g := Int.gcd B c
  have hgB : g ∣ B := Int.gcd_dvd_left (a := (B : ℤ)) (b := c) |> fun h ↦ by exact_mod_cast h
  obtain ⟨s, hs⟩ : (2 * g : ℤ) ∣ 80 := by
    obtain ⟨u, hu⟩ := hgB
    exact ⟨u * t, by
      rw [show (80 : ℤ) = 2 * ((B * t : ℕ) : ℤ) by rw [← ht]; norm_num, hu]; push_cast; ring⟩
  simp only [hermDist]
  have : A * a + g = A * (a % 80) + g + (2 * g) * (A * s * (a / 80)) := by
    have := Int.mul_ediv_add_emod a 80
    linear_combination (-A) * this + A * (a / 80) * hs
  rw [this, Int.add_mul_emod_self_left]

lemma n77_u5_S_decay2 {K M B : ℕ} (hK : 0 < K) (hM : 0 < M) (hB : B = K * M) (ν A : ℤ)
    (hA : A = M * (2 * ν - K)) (γ : SL(2, ℤ)) (τ : ℍ) (hτ : (B : ℝ) ≤ τ.im) :
    ‖signedTheta K ν (M * ((γ • τ : ℍ) : ℂ))‖ ≤ Real.exp 6 * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) *
      Real.exp (-(π * τ.im * (hermDist (A * γ 0 0) (Int.gcd (B : ℤ) (γ 1 0)) : ℝ) ^ 2 /
        (4 * (B : ℝ)))) := by
  subst hB hA; exact n77_u5_S_decay hK hM ν γ τ hτ

/-- The six checks at the entries of `γ`. -/
lemma n77_u5_ok_gamma (γ : SL(2, ℤ)) :
    n77_u5_ok (-2) (-4) (-18) (γ 0 0) (γ 1 0) ∧ n77_u5_ok (-2) (-4) 2 (γ 0 0) (γ 1 0) ∧
    n77_u5_ok (-2) (-4) (-14) (γ 0 0) (γ 1 0) ∧ n77_u5_ok (-2) (-4) 6 (γ 0 0) (γ 1 0) ∧
    n77_u5_ok (-2) (-6) (-8) (γ 0 0) (γ 1 0) ∧ n77_u5_ok (-2) (-6) (-16) (γ 0 0) (γ 1 0) := by
  have hdet := det_entries γ
  set a := γ 0 0
  set c := γ 1 0
  have ha0 := Int.emod_nonneg a (show (80 : ℤ) ≠ 0 by norm_num)
  have ha1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 80 by norm_num)
  have hc0 := Int.emod_nonneg c (show (40 : ℤ) ≠ 0 by norm_num)
  have hc1 := Int.emod_lt_of_pos c (show (0 : ℤ) < 40 by norm_num)
  have ea : ((a % 80).toNat : ℤ) = a % 80 := Int.toNat_of_nonneg ha0
  have ec : ((c % 40).toNat : ℤ) = c % 40 := Int.toNat_of_nonneg hc0
  have hp : ∀ p : ℤ, p ∣ a → p ∣ c → p ∣ 1 := fun p hpa hpc ↦ by
    rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_left hpa _) (dvd_mul_of_dvd_right hpc _)
  have h := n77_u5_check (a % 80).toNat (by omega) (c % 40).toNat (by omega)
    (fun ⟨h1, h2⟩ ↦ by
      have := hp 2 (by omega) (by omega); norm_num at this)
    (fun ⟨h1, h2⟩ ↦ by
      have := hp 5 (by omega) (by omega); norm_num at this)
  rw [ea, ec] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h
  have r2 := fun A ↦ n77_u5_hd_red (B := 2) (by norm_num) (by norm_num) A a c
  have r4 := fun A ↦ n77_u5_hd_red (B := 4) (by norm_num) (by norm_num) A a c
  have r20 := fun A ↦ n77_u5_hd_red (B := 20) (by norm_num) (by norm_num) A a c
  simp only [Nat.cast_ofNat] at r2 r4 r20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold n77_u5_ok; rw [r2, r4, r20]
    first
    | exact n77_u5_ok_of g1 | exact n77_u5_ok_of g2 | exact n77_u5_ok_of g3
    | exact n77_u5_ok_of g4 | exact n77_u5_ok_of g5 | exact n77_u5_ok_of g6

lemma n77_u5_comb {x1 x2 x3 P E1 E2 E3 X : ℝ} (hP : 0 ≤ P) (h1 : x1 ≤ Real.exp 6 * P * E1)
    (h2 : x2 ≤ Real.exp 6 * P * E2) (h3 : x3 ≤ Real.exp 6 * P * E3) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hx3 : 0 ≤ x3) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE : E1 * E2 * E3 ≤ X) :
    x1 * x2 * x3 ≤ Real.exp 18 * P ^ 3 * X := by
  calc x1 * x2 * x3 ≤ (Real.exp 6 * P * E1) * (Real.exp 6 * P * E2) * (Real.exp 6 * P * E3) := by
        gcongr
    _ = Real.exp 6 ^ 3 * P ^ 3 * (E1 * E2 * E3) := by ring
    _ ≤ Real.exp 6 ^ 3 * P ^ 3 * X := by gcongr
    _ = Real.exp 18 * P ^ 3 * X := by rw [← Real.exp_nat_mul]; norm_num

lemma n77_u5_P3 (γ : SL(2, ℤ)) (τ : ℍ) :
    (‖dnm γ τ‖ ^ (1 / 2 : ℝ)) ^ 3 = ‖dnm γ τ‖ ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num

lemma n77_u5_im_smul (γ : SL(2, ℤ)) (τ : ℍ) : 0 < ((γ • τ : ℍ) : ℂ).im := (γ • τ).im_pos

/-- Combination for three factors at `B = 2, 4, 20`. -/
lemma n77_u5_comb3 {x1 x2 x3 P y : ℝ} {D1 D2 D3 : ℤ} (hP : 0 ≤ P) (hy : 0 ≤ y)
    (h1 : x1 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D1 : ℝ) ^ 2 / (4 * 2))))
    (h2 : x2 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D2 : ℝ) ^ 2 / (4 * 4))))
    (h3 : x3 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D3 : ℝ) ^ 2 / (4 * 20))))
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (o : 4 ≤ 10 * D1 ^ 2 + 5 * D2 ^ 2 + D3 ^ 2) :
    x1 * x2 * x3 ≤ Real.exp 18 * P ^ 3 * Real.exp (-(2 * π * y / 40)) :=
  n77_u5_comb hP h1 h2 h3 hx1 hx2 hx3 (by positivity) (by positivity)
    (n77_u5_exp_comb hy (by exact_mod_cast o))

/-- Combination for two factors at `B = 2, 4` and a sum of two at `B = 20`. -/
lemma n77_u5_comb4 {x1 x2 x3 x4 P y : ℝ} {D1 D2 D3 D4 : ℤ} (hP : 0 ≤ P) (hy : 0 ≤ y)
    (h1 : x1 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D1 : ℝ) ^ 2 / (4 * 2))))
    (h2 : x2 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D2 : ℝ) ^ 2 / (4 * 4))))
    (h3 : x3 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D3 : ℝ) ^ 2 / (4 * 20))))
    (h4 : x4 ≤ Real.exp 6 * P * Real.exp (-(π * y * (D4 : ℝ) ^ 2 / (4 * 20))))
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (o3 : 4 ≤ 10 * D1 ^ 2 + 5 * D2 ^ 2 + D3 ^ 2) (o4 : 4 ≤ 10 * D1 ^ 2 + 5 * D2 ^ 2 + D4 ^ 2) :
    x1 * x2 * (x3 + x4) ≤ 2 * Real.exp 18 * P ^ 3 * Real.exp (-(2 * π * y / 40)) := by
  have a := n77_u5_comb3 hP hy h1 h2 h3 hx1 hx2 hx3 o3
  have b := n77_u5_comb3 hP hy h1 h2 h4 hx1 hx2 hx4 o4
  linarith

/-- Cusp bound for `W₁,₁` and `W₃,₁`. -/
lemma n77_u5_cusp_W1 (γ : SL(2, ℤ)) (τ : ℍ) (hτ : 20 ≤ τ.im) :
    ‖n77_u5_W11 ((γ • τ : ℍ) : ℂ)‖ ≤
      2 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40)) ∧
    ‖n77_u5_W31 ((γ • τ : ℍ) : ℂ)‖ ≤
      2 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40)) := by
  obtain ⟨o1, o2, o3, o4, -, -⟩ := n77_u5_ok_gamma γ
  have hy : (0 : ℝ) ≤ τ.im := τ.im_pos.le
  have s1 := n77_u5_S_decay2 (K := 1) (M := 2) (B := 2) one_pos two_pos rfl 0 (-2) (by norm_num)
    γ τ (by norm_num; linarith)
  have s2 := n77_u5_S_decay2 (K := 1) (M := 4) (B := 4) one_pos (by norm_num) rfl 0 (-4)
    (by norm_num) γ τ (by norm_num; linarith)
  have s3 := n77_u5_S_decay2 (K := 20) (M := 1) (B := 20) (by norm_num) one_pos rfl 1 (-18)
    (by norm_num) γ τ (by norm_num; linarith)
  have s4 := n77_u5_S_decay2 (K := 20) (M := 1) (B := 20) (by norm_num) one_pos rfl 11 2
    (by norm_num) γ τ (by norm_num; linarith)
  have s5 := n77_u5_S_decay2 (K := 20) (M := 1) (B := 20) (by norm_num) one_pos rfl 3 (-14)
    (by norm_num) γ τ (by norm_num; linarith)
  have s6 := n77_u5_S_decay2 (K := 20) (M := 1) (B := 20) (by norm_num) one_pos rfl 13 6
    (by norm_num) γ τ (by norm_num; linarith)
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at s1 s2 s3 s4 s5 s6
  unfold n77_u5_ok at o1 o2 o3 o4
  have hP : 0 ≤ ‖dnm γ τ‖ ^ (1 / 2 : ℝ) := by positivity
  have hγ := n77_u5_im_smul γ τ
  constructor
  · have key := n77_u5_comb4 hP hy s1 s2 s3 s4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) o1 o2
    rw [n77_u5_W11_eq hγ, norm_mul, norm_mul, ← n77_u5_P3]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans key
  · have key := n77_u5_comb4 hP hy s1 s2 s5 s6 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) o3 o4
    rw [n77_u5_W31_eq hγ, norm_mul, norm_mul, ← n77_u5_P3]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans key

/-- Cusp bound for `W₁,₂` and `W₃,₂`. -/
lemma n77_u5_cusp_W2 (γ : SL(2, ℤ)) (τ : ℍ) (hτ : 20 ≤ τ.im) :
    ‖n77_u5_W12 ((γ • τ : ℍ) : ℂ)‖ ≤
      2 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40)) ∧
    ‖n77_u5_W32 ((γ • τ : ℍ) : ℂ)‖ ≤
      2 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40)) := by
  obtain ⟨-, -, -, -, o5, o6⟩ := n77_u5_ok_gamma γ
  have hy : (0 : ℝ) ≤ τ.im := τ.im_pos.le
  have s1 := n77_u5_S_decay2 (K := 1) (M := 2) (B := 2) one_pos two_pos rfl 0 (-2) (by norm_num)
    γ τ (by norm_num; linarith)
  have s2 := n77_u5_S_decay2 (K := 4) (M := 1) (B := 4) (by norm_num) one_pos rfl (-1) (-6)
    (by norm_num) γ τ (by norm_num; linarith)
  have s3 := n77_u5_S_decay2 (K := 10) (M := 2) (B := 20) (by norm_num) two_pos rfl 3 (-8)
    (by norm_num) γ τ (by norm_num; linarith)
  have s4 := n77_u5_S_decay2 (K := 10) (M := 2) (B := 20) (by norm_num) two_pos rfl 1 (-16)
    (by norm_num) γ τ (by norm_num; linarith)
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at s1 s2 s3 s4
  unfold n77_u5_ok at o5 o6
  have hP : 0 ≤ ‖dnm γ τ‖ ^ (1 / 2 : ℝ) := by positivity
  have hγ := n77_u5_im_smul γ τ
  constructor
  · have key := n77_u5_comb3 hP hy s1 s2 s3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) o5
    rw [n77_u5_W12_eq hγ, norm_mul, norm_mul, norm_mul, ← n77_u5_P3, Complex.norm_two]
    linarith
  · have key := n77_u5_comb3 hP hy s1 s2 s4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) o6
    rw [n77_u5_W32_eq hγ, norm_mul, norm_mul, norm_mul, ← n77_u5_P3, Complex.norm_two]
    linarith

/-- **Cusp bounds**: for every `γ ∈ SL₂(ℤ)` and `Im τ ≥ 20` each of the eight functions satisfies
`‖f(γτ)‖ ≤ 4e^{18} ‖cτ + d‖^{3/2} e^{−2π Im τ/40}`. -/
theorem n77_u5_cusp (γ : SL(2, ℤ)) (τ : ℍ) (hτ : 20 ≤ τ.im) :
    let C := 4 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40))
    let w := ((γ • τ : ℍ) : ℂ)
    ‖n77_u5_W11 w‖ ≤ C ∧ ‖n77_u5_W12 w‖ ≤ C ∧ ‖n77_u5_T11 w‖ ≤ C ∧ ‖n77_u5_R 1 w‖ ≤ C ∧
    ‖n77_u5_W31 w‖ ≤ C ∧ ‖n77_u5_W32 w‖ ≤ C ∧ ‖n77_u5_T31 w‖ ≤ C ∧ ‖n77_u5_R 3 w‖ ≤ C := by
  intro C w
  obtain ⟨a1, a3⟩ := n77_u5_cusp_W1 γ τ hτ
  obtain ⟨a2, a4⟩ := n77_u5_cusp_W2 γ τ hτ
  have hγ := n77_u5_im_smul γ τ
  have h0 : 0 ≤ 2 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40)) := by
    positivity
  have hC : C = 2 * (2 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) *
      Real.exp (-(2 * π * τ.im / 40))) := by simp only [C]; ring
  rw [hC]
  refine ⟨by linarith, by linarith, ?_, ?_, by linarith, by linarith, ?_, ?_⟩
  · rw [n77_u5_T11_eq hγ]; exact (norm_sub_le _ _).trans (by linarith)
  · rw [n77_u5_R1_eq hγ]; exact (norm_add_le _ _).trans (by linarith)
  · rw [n77_u5_T31_eq hγ]; exact (norm_sub_le _ _).trans (by linarith)
  · rw [n77_u5_R3_eq hγ]; exact (norm_add_le _ _).trans (by linarith)

/-- **v282 Lemma P393 (1)**: the eight functions `W₁,₁, W₁,₂, T₁,₁, R₁, W₃,₁, W₃,₂, T₃,₁, R₃` are
holomorphic on `ℍ`, and at every cusp `γ∞` (`γ = (a b; c d) ∈ SL₂(ℤ)`) they vanish with invariant
order `≥ 1/40`: `(cτ + d)^{−3/2} f(γτ) = O(e^{−2π Im τ/40})` uniformly for `Im τ ≥ 20`.
[formalises: v282 Lemma P393 (1)] -/
theorem n77_u5_P393_1 :
    (DifferentiableOn ℂ n77_u5_W11 {z | 0 < z.im} ∧ DifferentiableOn ℂ n77_u5_W12 {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_T11 {z | 0 < z.im} ∧
      DifferentiableOn ℂ (n77_u5_R 1) {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_W31 {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_W32 {z | 0 < z.im} ∧
      DifferentiableOn ℂ n77_u5_T31 {z | 0 < z.im} ∧
      DifferentiableOn ℂ (n77_u5_R 3) {z | 0 < z.im}) ∧
    ∀ (γ : SL(2, ℤ)) (τ : ℍ), 20 ≤ τ.im →
      let C := 4 * Real.exp 18 * ‖dnm γ τ‖ ^ (3 / 2 : ℝ) * Real.exp (-(2 * π * τ.im / 40))
      let w := ((γ • τ : ℍ) : ℂ)
      ‖n77_u5_W11 w‖ ≤ C ∧ ‖n77_u5_W12 w‖ ≤ C ∧ ‖n77_u5_T11 w‖ ≤ C ∧ ‖n77_u5_R 1 w‖ ≤ C ∧
      ‖n77_u5_W31 w‖ ≤ C ∧ ‖n77_u5_W32 w‖ ≤ C ∧ ‖n77_u5_T31 w‖ ≤ C ∧ ‖n77_u5_R 3 w‖ ≤ C :=
  ⟨n77_u5_differentiableOn, n77_u5_cusp⟩

end MockTheta.N77
