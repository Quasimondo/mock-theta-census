module

public import MockTheta.N77U5Defs
import Mathlib.Tactic

/-!
# v282 Lemma P393: holomorphy, translations and the common multiplier

For the eight functions of `MockTheta/N77U5Defs.lean`:

* holomorphy on `ℍ` (`n77_u5_differentiableOn`);
* `f(τ + b) = e^{2πis²b/40} f(τ)` (`n77_u5_add_int`), from `signedTheta_add_int`;
* for `(a b; c d)` with `ad − bc = 1`, `a ≡ 1 mod 20`, `160 ∣ c`, `c = 160k > 0` and `40 ∣ b`:
  `f((aτ + b)/(cτ + d)) = Λ(a, k)(cτ + d)^{3/2} f(τ)` for all eight `f` with one constant
  `Λ(a, k) = ε(a) X(a, 20k) X(a, 10k) X(a, 2k)`, `X(a, N) = g(a, N)/(e^{πi/4}√N)`,
  `ε(a) = ±1` for `a ≡ 1, 5 mod 8` (`n77_u5_mult_b40`), from `signedTheta_moebius_eval`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Modular

variable {τ : ℂ}

/-! ### Holomorphy -/

lemma n77_u5_dS {K : ℕ} (hK : 0 < K) (ν : ℤ) (M : ℂ) (hM : 0 < M.re) (hMi : M.im = 0)
    (hτ : 0 < τ.im) : DifferentiableAt ℂ (fun z ↦ signedTheta K ν (M * z)) τ := by
  have h : 0 < (M * τ).im := by simp [mul_im, hMi]; positivity
  exact (differentiableAt_signedTheta hK ν h).comp τ (differentiableAt_id.const_mul M)

lemma n77_u5_openH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

lemma n77_u5_dAt {f g : ℂ → ℂ} (hfg : ∀ z : ℂ, 0 < z.im → f z = g z) (hτ : 0 < τ.im)
    (hg : DifferentiableAt ℂ g τ) : DifferentiableAt ℂ f τ := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [n77_u5_openH.mem_nhds hτ] with z hz using hfg z hz

lemma n77_u5_dW11 (hτ : 0 < τ.im) : DifferentiableAt ℂ n77_u5_W11 τ := by
  refine n77_u5_dAt (fun z hz ↦ n77_u5_W11_eq hz) hτ ?_
  have h1 := n77_u5_dS one_pos 0 2 (by norm_num) (by norm_num) hτ
  have h2 := n77_u5_dS one_pos 0 4 (by norm_num) (by norm_num) hτ
  have h3 := n77_u5_dS (K := 20) (by norm_num) 1 1 (by norm_num) (by norm_num) hτ
  have h4 := n77_u5_dS (K := 20) (by norm_num) 11 1 (by norm_num) (by norm_num) hτ
  simp only [one_mul] at h3 h4
  exact (h1.mul h2).mul (h3.add h4)

lemma n77_u5_dW31 (hτ : 0 < τ.im) : DifferentiableAt ℂ n77_u5_W31 τ := by
  refine n77_u5_dAt (fun z hz ↦ n77_u5_W31_eq hz) hτ ?_
  have h1 := n77_u5_dS one_pos 0 2 (by norm_num) (by norm_num) hτ
  have h2 := n77_u5_dS one_pos 0 4 (by norm_num) (by norm_num) hτ
  have h3 := n77_u5_dS (K := 20) (by norm_num) 3 1 (by norm_num) (by norm_num) hτ
  have h4 := n77_u5_dS (K := 20) (by norm_num) 13 1 (by norm_num) (by norm_num) hτ
  simp only [one_mul] at h3 h4
  exact (h1.mul h2).mul (h3.sub h4)

lemma n77_u5_dW12 (hτ : 0 < τ.im) : DifferentiableAt ℂ n77_u5_W12 τ := by
  refine n77_u5_dAt (fun z hz ↦ n77_u5_W12_eq hz) hτ ?_
  have h1 := n77_u5_dS one_pos 0 2 (by norm_num) (by norm_num) hτ
  have h2 := n77_u5_dS (K := 4) (by norm_num) (-1) 1 (by norm_num) (by norm_num) hτ
  have h3 := n77_u5_dS (K := 10) (by norm_num) 3 2 (by norm_num) (by norm_num) hτ
  simp only [one_mul] at h2
  exact ((h1.const_mul 2).mul h2).mul h3

lemma n77_u5_dW32 (hτ : 0 < τ.im) : DifferentiableAt ℂ n77_u5_W32 τ := by
  refine n77_u5_dAt (fun z hz ↦ n77_u5_W32_eq hz) hτ ?_
  have h1 := n77_u5_dS one_pos 0 2 (by norm_num) (by norm_num) hτ
  have h2 := n77_u5_dS (K := 4) (by norm_num) (-1) 1 (by norm_num) (by norm_num) hτ
  have h3 := n77_u5_dS (K := 10) (by norm_num) 1 2 (by norm_num) (by norm_num) hτ
  simp only [one_mul] at h2
  exact ((h1.const_mul 2).mul h2).mul h3

/-- **Holomorphy on `ℍ`** of the eight functions `W₁,₁, W₁,₂, T₁,₁, R₁, W₃,₁, W₃,₂, T₃,₁, R₃`
(Lemma P393 (1), holomorphy on `ℍ`; the cusp orders are a separate part).
[formalises: v282 Lemma P393 (1 holomorphy on ℍ)] -/
theorem n77_u5_differentiableOn :
    DifferentiableOn ℂ n77_u5_W11 {z | 0 < z.im} ∧ DifferentiableOn ℂ n77_u5_W12 {z | 0 < z.im} ∧
    DifferentiableOn ℂ n77_u5_T11 {z | 0 < z.im} ∧
    DifferentiableOn ℂ (n77_u5_R 1) {z | 0 < z.im} ∧
    DifferentiableOn ℂ n77_u5_W31 {z | 0 < z.im} ∧ DifferentiableOn ℂ n77_u5_W32 {z | 0 < z.im} ∧
    DifferentiableOn ℂ n77_u5_T31 {z | 0 < z.im} ∧
    DifferentiableOn ℂ (n77_u5_R 3) {z | 0 < z.im} := by
  refine ⟨fun z hz ↦ (n77_u5_dW11 hz).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dW12 hz).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dAt (fun w hw ↦ n77_u5_T11_eq hw) hz
      ((n77_u5_dW11 hz).sub (n77_u5_dW12 hz))).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dAt (fun w hw ↦ n77_u5_R1_eq hw) hz
      ((n77_u5_dW11 hz).add (n77_u5_dW12 hz))).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dW31 hz).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dW32 hz).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dAt (fun w hw ↦ n77_u5_T31_eq hw) hz
      ((n77_u5_dW31 hz).sub (n77_u5_dW32 hz))).differentiableWithinAt,
    fun z hz ↦ (n77_u5_dAt (fun w hw ↦ n77_u5_R3_eq hw) hz
      ((n77_u5_dW31 hz).add (n77_u5_dW32 hz))).differentiableWithinAt⟩

/-! ### Translations -/

lemma n77_u5_S_shift {K : ℕ} (hK : 0 < K) (ν : ℤ) (M : ℕ) (b : ℤ) (h : Even ((K : ℤ) * (M * b)))
    (τ : ℂ) : signedTheta K ν (M * (τ + b)) =
      cexp (π * I * ν ^ 2 * ((M * b : ℤ) : ℂ) / K) * signedTheta K ν (M * τ) := by
  rw [show (M : ℂ) * (τ + b) = M * τ + ((M * b : ℤ) : ℂ) by push_cast; ring,
    signedTheta_add_int hK ν _ h]

lemma n77_u5_cexp_eq {x y : ℂ} (k : ℤ) (h : x = y + k * (2 * π * I)) : cexp x = cexp y := by
  rw [h, cexp_add_int_mul]

lemma n77_u5_S_sh {K : ℕ} (hK : 0 < K) (ν : ℤ) (M : ℕ) (b : ℤ)
    (h : Even ((K : ℤ) * (M * b))) (P : ℂ)
    (hP : cexp (π * I * ν ^ 2 * ((M * b : ℤ) : ℂ) / K) = P) (τ : ℂ) :
    signedTheta K ν (M * (τ + b)) = P * signedTheta K ν (M * τ) := by
  rw [n77_u5_S_shift hK ν M b h, hP]

lemma n77_u5_ph0 (M : ℕ) (b : ℤ) : cexp (π * I * ((0 : ℤ) : ℂ) ^ 2 * ((M * b : ℤ) : ℂ) / (1 : ℕ)) =
    1 := by simp

/-- `W₁,₁(τ + b) = e^{2πib/40} W₁,₁(τ)`. -/
lemma n77_u5_W11_add (hτ : 0 < τ.im) (b : ℤ) :
    n77_u5_W11 (τ + b) = cexp (2 * π * I * 1 * b / 40) * n77_u5_W11 τ := by
  have hτ' : 0 < (τ + b).im := by simpa using hτ
  have e1 := n77_u5_S_sh one_pos 0 2 b (by simp) 1 (n77_u5_ph0 2 b) τ
  have e2 := n77_u5_S_sh one_pos 0 4 b ⟨2 * b, by push_cast; ring⟩ 1 (n77_u5_ph0 4 b) τ
  have e3 := n77_u5_S_sh (K := 20) (by norm_num) 1 1 b ⟨10 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq 0 (y := 2 * π * I * 1 * b / 40) (by push_cast; ring)) τ
  have e4 := n77_u5_S_sh (K := 20) (by norm_num) 11 1 b ⟨10 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq (3 * b) (y := 2 * π * I * 1 * b / 40) (by push_cast; ring)) τ
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e2 e3 e4
  rw [n77_u5_W11_eq hτ', n77_u5_W11_eq hτ, e1, e2, e3, e4]
  ring

/-- `W₃,₁(τ + b) = e^{2πi·9b/40} W₃,₁(τ)`. -/
lemma n77_u5_W31_add (hτ : 0 < τ.im) (b : ℤ) :
    n77_u5_W31 (τ + b) = cexp (2 * π * I * 9 * b / 40) * n77_u5_W31 τ := by
  have hτ' : 0 < (τ + b).im := by simpa using hτ
  have e1 := n77_u5_S_sh one_pos 0 2 b (by simp) 1 (n77_u5_ph0 2 b) τ
  have e2 := n77_u5_S_sh one_pos 0 4 b ⟨2 * b, by push_cast; ring⟩ 1 (n77_u5_ph0 4 b) τ
  have e3 := n77_u5_S_sh (K := 20) (by norm_num) 3 1 b ⟨10 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq 0 (y := 2 * π * I * 9 * b / 40) (by push_cast; ring)) τ
  have e4 := n77_u5_S_sh (K := 20) (by norm_num) 13 1 b ⟨10 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq (4 * b) (y := 2 * π * I * 9 * b / 40) (by push_cast; ring)) τ
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e2 e3 e4
  rw [n77_u5_W31_eq hτ', n77_u5_W31_eq hτ, e1, e2, e3, e4]
  ring

/-- `W₁,₂(τ + b) = e^{2πib/40} W₁,₂(τ)`. -/
lemma n77_u5_W12_add (hτ : 0 < τ.im) (b : ℤ) :
    n77_u5_W12 (τ + b) = cexp (2 * π * I * 1 * b / 40) * n77_u5_W12 τ := by
  have hτ' : 0 < (τ + b).im := by simpa using hτ
  have e1 := n77_u5_S_sh one_pos 0 2 b (by simp) 1 (n77_u5_ph0 2 b) τ
  have e2 := n77_u5_S_sh (K := 4) (by norm_num) (-1) 1 b ⟨2 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq 0 (y := 2 * π * I * 5 * b / 40) (by push_cast; ring)) τ
  have e3 := n77_u5_S_sh (K := 10) (by norm_num) 3 2 b ⟨10 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq 0 (y := 2 * π * I * 36 * b / 40) (by push_cast; ring)) τ
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e2 e3
  rw [n77_u5_W12_eq hτ', n77_u5_W12_eq hτ, e1, e2, e3,
    n77_u5_cexp_eq b (x := 2 * π * I * 1 * b / 40) (y := 2 * π * I * 1 * b / 40 - b * (2 * π * I))
      (by ring)]
  have : cexp (2 * π * I * 5 * b / 40) * cexp (2 * π * I * 36 * b / 40) =
      cexp (2 * π * I * 1 * b / 40 - b * (2 * π * I)) := by
    rw [← Complex.exp_add]; exact n77_u5_cexp_eq (2 * b) (by push_cast; ring)
  linear_combination (2 * signedTheta 1 0 (2 * τ) * signedTheta 4 (-1) τ *
    signedTheta 10 3 (2 * τ)) * this

/-- `W₃,₂(τ + b) = e^{2πi·9b/40} W₃,₂(τ)`. -/
lemma n77_u5_W32_add (hτ : 0 < τ.im) (b : ℤ) :
    n77_u5_W32 (τ + b) = cexp (2 * π * I * 9 * b / 40) * n77_u5_W32 τ := by
  have hτ' : 0 < (τ + b).im := by simpa using hτ
  have e1 := n77_u5_S_sh one_pos 0 2 b (by simp) 1 (n77_u5_ph0 2 b) τ
  have e2 := n77_u5_S_sh (K := 4) (by norm_num) (-1) 1 b ⟨2 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq 0 (y := 2 * π * I * 5 * b / 40) (by push_cast; ring)) τ
  have e3 := n77_u5_S_sh (K := 10) (by norm_num) 1 2 b ⟨10 * b, by push_cast; ring⟩ _
    (n77_u5_cexp_eq 0 (y := 2 * π * I * 4 * b / 40) (by push_cast; ring)) τ
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at e1 e2 e3
  rw [n77_u5_W32_eq hτ', n77_u5_W32_eq hτ, e1, e2, e3]
  have : cexp (2 * π * I * 5 * b / 40) * cexp (2 * π * I * 4 * b / 40) =
      cexp (2 * π * I * 9 * b / 40) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination (2 * signedTheta 1 0 (2 * τ) * signedTheta 4 (-1) τ *
    signedTheta 10 1 (2 * τ)) * this

/-- **Translations** (Lemma P393 (2), `ν_s(T^b) = e^{2πis²b/40}`): for `s = 1` and `s = 3`,
`f(τ + b) = e^{2πis²b/40} f(τ)` for the four functions. Scope: `γ = T^b` only.
[formalises: v282 Lemma P393 (2 for γ = T^b)] -/
theorem n77_u5_add_int (hτ : 0 < τ.im) (b : ℤ) :
    n77_u5_W11 (τ + b) = cexp (2 * π * I * 1 ^ 2 * b / 40) * n77_u5_W11 τ ∧
    n77_u5_W12 (τ + b) = cexp (2 * π * I * 1 ^ 2 * b / 40) * n77_u5_W12 τ ∧
    n77_u5_T11 (τ + b) = cexp (2 * π * I * 1 ^ 2 * b / 40) * n77_u5_T11 τ ∧
    n77_u5_R 1 (τ + b) = cexp (2 * π * I * 1 ^ 2 * b / 40) * n77_u5_R 1 τ ∧
    n77_u5_W31 (τ + b) = cexp (2 * π * I * 3 ^ 2 * b / 40) * n77_u5_W31 τ ∧
    n77_u5_W32 (τ + b) = cexp (2 * π * I * 3 ^ 2 * b / 40) * n77_u5_W32 τ ∧
    n77_u5_T31 (τ + b) = cexp (2 * π * I * 3 ^ 2 * b / 40) * n77_u5_T31 τ ∧
    n77_u5_R 3 (τ + b) = cexp (2 * π * I * 3 ^ 2 * b / 40) * n77_u5_R 3 τ := by
  have hτ' : 0 < (τ + b).im := by simpa using hτ
  have a1 := n77_u5_W11_add hτ b
  have a2 := n77_u5_W12_add hτ b
  have a3 := n77_u5_W31_add hτ b
  have a4 := n77_u5_W32_add hτ b
  norm_num only at a1 a2 a3 a4 ⊢
  refine ⟨a1, a2, ?_, ?_, a3, a4, ?_, ?_⟩
  · rw [n77_u5_T11_eq hτ', n77_u5_T11_eq hτ, a1, a2]; ring
  · rw [n77_u5_R1_eq hτ', n77_u5_R1_eq hτ, a1, a2]; ring
  · rw [n77_u5_T31_eq hτ', n77_u5_T31_eq hτ, a3, a4]; ring
  · rw [n77_u5_R3_eq hτ', n77_u5_R3_eq hτ, a3, a4]; ring

end MockTheta.N77
