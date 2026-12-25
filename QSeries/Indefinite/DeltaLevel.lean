module

public import QSeries.Indefinite.ThetaHatMoebius
public import QSeries.Indefinite.DeltaMoebius
public import QSeries.Indefinite.ThetaHolDiff
import Mathlib.Tactic

/-!
# `L̂ − R̂` transforms like a form of weight `3/2` on `Γ(80)`

For `γ = (a, b; C, d)` with `C > 0` and `a ≡ d ≡ 1`, `b ≡ C ≡ 0 (mod 80)` the three pieces
`Û(τ/2)`, `Û((τ + 1)/2)` and `R̂(τ)` of the completed sides of v247 Theorem 269 transform with
the common factor `ψ(τ) = (Cτ + d)·(−i(Cτ + d)/C)^{1/2}` times constants:

* `Th5hat_moebius`, `F10hat_moebius`: the Möbius laws of `Θ̂_u`, `F̂_u`
  (`thetaHat_moebius_nat`);
* `Uhat_half_moebius`, `Uhat_half1_moebius`, `Rhat_moebius`: with `θ₃`, `θ₄` (`ThetaLaws`);
* `delta_moebius`: by `delta_moebius_of` the constants agree, so
  `Δ(γτ) = C_γ ψ(τ) Δ(τ)` for `Δ = L̂_u − R̂_{u′}`;
* `delta_sq_moebius`: `Δ(γτ)² = C′_γ (Cτ + d)³ Δ(τ)²`;
* `projInv_of_lev80`: such laws for all `Lev80` matrices plus `F(τ + 80) = F(τ)` give
  `F(γτ) = C_γ (cτ + d)³ F(τ)` for all `γ ∈ Γ(80)` (`c < 0` through the inverse matrix).
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Modular

namespace QSeries.Indefinite

lemma char10_eq_ten (u δ : ℤ) :
    char10 u δ = (((2 * u : ℤ) : ℝ) / 20, ((4 * δ : ℤ) : ℝ) / 8) := by
  simp only [char10, Prod.mk.injEq]; push_cast; constructor <;> ring

lemma den_ne_zero {C : ℕ} (hC : 0 < C) (d : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    (C : ℂ) * τ + d ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, intCast_im, zero_im,
    mul_eq_zero, Nat.cast_eq_zero] at this
  rcases this with h1 | h1
  · exact hC.ne' (by exact_mod_cast h1)
  · linarith

lemma moeb_im_pos {a b d : ℤ} {C : ℕ} (hC : 0 < C) (hdet : a * d - b * C = 1) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < ((a * τ + b) / (C * τ + d)).im := by
  have hn : 0 < normSq ((C : ℂ) * τ + d) := normSq_pos.2 (den_ne_zero hC d hτ)
  have e : ((a * τ + b) / (C * τ + d)).im = τ.im / normSq ((C : ℂ) * τ + d) := by
    rw [Complex.div_im]
    have hd : ((a * d - b * C : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
    push_cast at hd
    simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, natCast_re,
      natCast_im, zero_mul, sub_zero, add_zero]
    field_simp
    linear_combination hd
  rw [e]; positivity

/-- **Möbius law of `Θ̂_u`** for `20 ∣ b, C`, `10 ∣ d − 1`. -/
theorem Th5hat_moebius {a b d : ℤ} {C : ℕ} (hC : 0 < C) (hdet : a * d - b * C = 1)
    (hb : 20 ∣ b) (hc : 20 ∣ (C : ℤ)) (hd : 10 ∣ d - 1) :
    ∃ K : ℂ, ∀ (u : ℤ) (τ : ℂ), 0 < τ.im →
      Th5hat u ((a * τ + b) / (C * τ + d)) = (C * τ + d) * K * Th5hat u τ := by
  obtain ⟨K, h⟩ := thetaHat_moebius 10 2 (by decide) (by decide)
    (c1 := c5₁) (c2 := c5₂) (by exact_mod_cast negCone5₁) (by exact_mod_cast negCone5₂)
    hdet (by positivity) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
    (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
  simp only [Nat.cast_ofNat, Int.cast_natCast] at h
  refine ⟨K, fun u τ hτ ↦ ?_⟩
  simp only [Th5hat]
  rw [char10, char10, h _ _ τ hτ, h _ _ τ hτ]
  ring

/-- **Möbius law of `F̂_u`** for `80 ∣ b, C, d − 1`. -/
theorem F10hat_moebius {a b d : ℤ} {C : ℕ} (hC : 0 < C) (hdet : a * d - b * C = 1)
    (hb : 80 ∣ b) (hc : 80 ∣ (C : ℤ)) (hd : 80 ∣ d - 1) :
    ∃ K : ℂ, ∀ (u : ℤ) (τ : ℂ), 0 < τ.im →
      F10hat u ((a * τ + b) / (C * τ + d)) = (C * τ + d) * K * F10hat u τ := by
  obtain ⟨K, h⟩ := thetaHat_moebius 20 8 (by decide) (by decide)
    (c1 := c10₁) (c2 := c10₂) (by exact_mod_cast negCone10₁) (by exact_mod_cast negCone10₂)
    hdet (by positivity) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
    (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
  simp only [Nat.cast_ofNat, Int.cast_natCast] at h
  refine ⟨K, fun u τ hτ ↦ ?_⟩
  simp only [F10hat]
  rw [char10_eq_ten, char10_eq_ten, h _ _ τ hτ, h _ _ τ hτ]
  ring

/-- The common factor `ψ(τ) = (Cτ + d)(−i(Cτ + d)/C)^{1/2}`. -/
def moebPsi (C : ℕ) (d : ℤ) (τ : ℂ) : ℂ :=
  (C * τ + d) * (-I * ((C * τ + d) / C)) ^ (1 / 2 : ℂ)

/-- Congruence conditions `γ ≡ 1 (mod 80)`, `C > 0`. -/
structure Lev80 (a b d : ℤ) (C : ℕ) : Prop where
  pos : 0 < C
  det : a * d - b * C = 1
  ha : 80 ∣ a - 1
  hb : 80 ∣ b
  hc : 80 ∣ (C : ℤ)
  hd : 80 ∣ d - 1

theorem Uhat_half_moebius {a b d : ℤ} {C : ℕ} (hγ : Lev80 a b d C) :
    ∃ K : ℂ, ∀ (u : ℤ) (τ : ℂ), 0 < τ.im →
      Uhat u ((a * τ + b) / (C * τ + d) / 2) = moebPsi C d τ * K * Uhat u (τ / 2) := by
  obtain ⟨b', rfl⟩ : 2 ∣ b := by have := hγ.hb; omega
  have hdet' : a * d - b' * (2 * C : ℕ) = 1 := by push_cast; linarith [hγ.det]
  obtain ⟨K, hK⟩ := Th5hat_moebius (by have := hγ.pos; omega) hdet'
    (by have := hγ.hb; omega) (by have := hγ.hc; push_cast; omega) (by have := hγ.hd; omega)
  refine ⟨gaussQ a C * K, fun u τ hτ ↦ ?_⟩
  have hτ2 : 0 < (τ / 2).im := by simp; linarith
  have e : (a * τ + ((2 * b' : ℤ) : ℂ)) / (C * τ + d) / 2 =
      (a * (τ / 2) + b') / (((2 * C : ℕ) : ℂ) * (τ / 2) + d) := by
    have h0 := den_ne_zero hγ.pos d hτ
    push_cast
    rw [show (2 : ℂ) * C * (τ / 2) = C * τ by ring]
    field_simp
  have e2 : ((2 * C : ℕ) : ℂ) * (τ / 2) + d = C * τ + d := by push_cast; ring
  rw [Uhat, Uhat, th3_half_moebius hγ.det hγ.pos (even_iff_two_dvd.2 (by have := hγ.hc; omega))
    ⟨b', by ring⟩ hτ, e, hK u _ hτ2, e2, moebPsi]
  ring

theorem Uhat_half1_moebius {a b d : ℤ} {C : ℕ} (hγ : Lev80 a b d C) :
    ∃ K : ℂ, ∀ (u : ℤ) (τ : ℂ), 0 < τ.im →
      Uhat u (((a * τ + b) / (C * τ + d) + 1) / 2) =
        moebPsi C d τ * K * Uhat u ((τ + 1) / 2) := by
  obtain ⟨b2, hb2⟩ : 2 ∣ b + d - a - C := by
    have := hγ.hb; have := hγ.hc; have := hγ.hd; have := hγ.ha; omega
  have hdet' : (a + C) * (d - C) - b2 * (2 * C : ℕ) = 1 := by
    push_cast; linear_combination hγ.det + (C : ℤ) * hb2
  obtain ⟨K, hK⟩ := Th5hat_moebius (by have := hγ.pos; omega) hdet'
    (by have := hγ.hb; have := hγ.hc; have := hγ.hd; have := hγ.ha; omega)
    (by have := hγ.hc; push_cast; omega) (by have := hγ.hd; have := hγ.hc; omega)
  refine ⟨gaussQ (a + C) C * K, fun u τ hτ ↦ ?_⟩
  have hτ2 : 0 < ((τ + 1) / 2).im := by simp; linarith
  have h0 := den_ne_zero hγ.pos d hτ
  have hb2c : (b2 : ℂ) = ((b : ℂ) + d - a - C) / 2 := by
    have : ((b + d - a - C : ℤ) : ℂ) = ((2 * b2 : ℤ) : ℂ) := by rw [hb2]
    push_cast at this; linear_combination -this / 2
  have e : ((a * τ + b) / (C * τ + d) + 1) / 2 =
      (((a + C : ℤ) : ℂ) * ((τ + 1) / 2) + b2) /
        (((2 * C : ℕ) : ℂ) * ((τ + 1) / 2) + ((d - C : ℤ) : ℂ)) := by
    rw [hb2c]
    have e3 : ((2 * C : ℕ) : ℂ) * ((τ + 1) / 2) + ((d - C : ℤ) : ℂ) = C * τ + d := by
      push_cast; ring
    rw [e3, div_add_one h0, div_div, div_eq_div_iff (mul_ne_zero h0 two_ne_zero) h0]
    push_cast; ring
  have e2 : ((2 * C : ℕ) : ℂ) * ((τ + 1) / 2) + ((d - C : ℤ) : ℂ) = C * τ + d := by
    push_cast; ring
  have hev : Even (b + d - a - C) := ⟨b2, by omega⟩
  rw [Uhat, Uhat, th3_half1_moebius hγ.det hγ.pos (even_iff_two_dvd.2
    (by have := hγ.hc; omega)) hev hτ, e, hK u _ hτ2, e2, moebPsi]
  ring

theorem Rhat_moebius {a b d : ℤ} {C : ℕ} (hγ : Lev80 a b d C) :
    ∃ K : ℂ, ∀ (u : ℤ) (τ : ℂ), 0 < τ.im →
      Rhat u ((a * τ + b) / (C * τ + d)) = moebPsi C d τ * K * Rhat u τ := by
  obtain ⟨K, hK⟩ := F10hat_moebius hγ.pos hγ.det hγ.hb hγ.hc hγ.hd
  obtain ⟨C', rfl⟩ : 2 ∣ C := by have := hγ.hc; omega
  have hC' : 0 < C' := by have := hγ.pos; omega
  refine ⟨((√2 : ℝ) : ℂ) * gaussQ (a + C') C' * K, fun u τ hτ ↦ ?_⟩
  have hdet' : a * d - b * (2 * C' : ℕ) = 1 := hγ.det
  rw [Rhat, Rhat, th4_moebius (C' := C') (by push_cast at hdet' ⊢; linarith) hC'
    (even_iff_two_dvd.2 (by have := hγ.hc; omega))
    (even_iff_two_dvd.2 (by
      have := hγ.hc; have := hγ.hd; have := hγ.ha; omega)) hτ,
    hK u τ hτ, moebPsi]
  ring

lemma moebPsi_differentiableOn {C : ℕ} (hC : 0 < C) (d : ℤ) :
    DifferentiableOn ℂ (moebPsi C d) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  refine DifferentiableAt.differentiableWithinAt ?_
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.cpow_const (by fun_prop) ?_)
  left
  have : (-I * ((C * τ + d) / C)).re = τ.im := by
    have hc0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    rw [show -I * ((C * τ + d) / C) = -I * τ - I * ((d : ℂ) / C) by field_simp; ring]
    simp [Complex.div_re, Complex.normSq]
  rw [this]; exact hτ'

lemma moebPsi_ne_zero {C : ℕ} (hC : 0 < C) (d : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    moebPsi C d τ ≠ 0 := by
  have h0 := den_ne_zero hC d hτ
  have hc0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  refine mul_ne_zero h0 (cpow_ne_zero_iff.2 (Or.inl ?_))
  exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (div_ne_zero h0 hc0)

lemma moebPsi_sq {C : ℕ} (d : ℤ) (τ : ℂ) :
    moebPsi C d τ ^ 2 = -I / C * (C * τ + d) ^ 3 := by
  rw [moebPsi, mul_pow, one_div, cpow_ofNat_inv_pow]
  ring

/-- `Δ = L̂ − R̂ = L − R` is holomorphic. -/
theorem delta_differentiableOn {u ε u' w0 : ℤ} (hdiv : 10 ∣ w0 ^ 2 + ε)
    (hsh5 : ∀ z : ℂ, 0 < z.im → Th5hat u z - Th5hol u z = th4 z * H5 w0 z)
    (hsh10 : ∀ τ : ℂ, 0 < τ.im → F10hat u' τ - F10hol u' τ = th4 τ * G10 w0 τ) :
    DifferentiableOn ℂ (fun τ ↦ Lhat u ε τ - Rhat u' τ) {τ : ℂ | 0 < τ.im} := by
  refine ((Lhol_differentiableOn u ε).sub (Rhol_differentiableOn u')).congr fun τ hτ ↦ ?_
  have h1 := Lhat_sub hsh5 hdiv τ hτ
  have h2 : Rhat u' τ - Rhol u' τ = th4 τ ^ 2 * G10 w0 τ := by
    rw [Rhat, Rhol, ← mul_sub, hsh10 τ hτ]; ring
  simp only [Pi.sub_apply]
  linear_combination h1 - h2

/-- **`Δ = L̂_u − R̂_{u′}` on `Γ(80)`**: `Δ(γτ) = C_γ ψ(τ) Δ(τ)`. -/
theorem delta_moebius {u ε u' w0 : ℤ} (hw0 : w0 = 1 ∨ w0 = 3) (hdiv : 10 ∣ w0 ^ 2 + ε)
    (hsh5 : ∀ z : ℂ, 0 < z.im → Th5hat u z - Th5hol u z = th4 z * H5 w0 z)
    (hsh10 : ∀ τ : ℂ, 0 < τ.im → F10hat u' τ - F10hol u' τ = th4 τ * G10 w0 τ)
    {a b d : ℤ} {C : ℕ} (hγ : Lev80 a b d C) :
    ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      Lhat u ε ((a * τ + b) / (C * τ + d)) - Rhat u' ((a * τ + b) / (C * τ + d)) =
        K * moebPsi C d τ * (Lhat u ε τ - Rhat u' τ) := by
  obtain ⟨K1, h1⟩ := Uhat_half_moebius hγ
  obtain ⟨K2, h2⟩ := Uhat_half1_moebius hγ
  obtain ⟨K3, h3⟩ := Rhat_moebius hγ
  refine ⟨K3, delta_moebius_of hw0 hdiv hsh5 hsh10 (g := fun τ ↦ (a * τ + b) / (C * τ + d))
    ?_ (fun τ hτ ↦ moeb_im_pos hγ.pos hγ.det hτ) (moebPsi_differentiableOn hγ.pos d)
    (fun τ hτ ↦ moebPsi_ne_zero hγ.pos d hτ) (fun τ hτ ↦ h1 u τ hτ) (fun τ hτ ↦ h2 u τ hτ)
    (fun τ hτ ↦ h3 u' τ hτ) (delta_differentiableOn hdiv hsh5 hsh10)
    (Uhol_half_differentiableOn u) (Uhol_half1_differentiableOn u) (Rhol_differentiableOn u')⟩
  intro τ hτ
  have h1 : DifferentiableAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) τ := by fun_prop
  have h2 : DifferentiableAt ℂ (fun τ : ℂ ↦ (C : ℂ) * τ + d) τ := by fun_prop
  exact (h1.div h2 (den_ne_zero hγ.pos d hτ)).differentiableWithinAt

/-- **`Δ²` on `Γ(80)`**: `Δ(γτ)² = C′_γ (Cτ + d)³ Δ(τ)²`. -/
theorem delta_sq_moebius {u ε u' w0 : ℤ} (hw0 : w0 = 1 ∨ w0 = 3) (hdiv : 10 ∣ w0 ^ 2 + ε)
    (hsh5 : ∀ z : ℂ, 0 < z.im → Th5hat u z - Th5hol u z = th4 z * H5 w0 z)
    (hsh10 : ∀ τ : ℂ, 0 < τ.im → F10hat u' τ - F10hol u' τ = th4 τ * G10 w0 τ)
    {a b d : ℤ} {C : ℕ} (hγ : Lev80 a b d C) :
    ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      (Lhat u ε ((a * τ + b) / (C * τ + d)) - Rhat u' ((a * τ + b) / (C * τ + d))) ^ 2 =
        K * (C * τ + d) ^ 3 * (Lhat u ε τ - Rhat u' τ) ^ 2 := by
  obtain ⟨K, hK⟩ := delta_moebius hw0 hdiv hsh5 hsh10 hγ
  refine ⟨K ^ 2 * (-I / C), fun τ hτ ↦ ?_⟩
  rw [hK τ hτ, mul_pow, mul_pow, moebPsi_sq]
  ring

/-! ### From the laws to projective invariance under `Γ(80)` -/

section Gamma80

open UpperHalfPlane CongruenceSubgroup

lemma gamma80_entries {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 80) :
    80 ∣ γ 0 0 - 1 ∧ 80 ∣ γ 0 1 ∧ 80 ∣ γ 1 0 ∧ 80 ∣ γ 1 1 - 1 ∧
      γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.1 hγ
  have e1 : ∀ x : ℤ, (x : ZMod 80) = 1 → 80 ∣ x - 1 := fun x hx ↦ by
    have : ((x : ℤ) : ZMod 80) = ((1 : ℤ) : ZMod 80) := by simpa using hx
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    have := this; push_cast at this ⊢; omega
  refine ⟨e1 _ h00, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h01,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h10, e1 _ h11, ?_⟩
  have := γ.2; rwa [Matrix.det_fin_two] at this

lemma coe_smul_int (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
  rw [coe_specialLinearGroup_apply]; simp

lemma F_add_int_mul {F : ℂ → ℂ} (hper : ∀ τ : ℂ, 0 < τ.im → F (τ + 80) = F τ) (m : ℤ)
    (τ : ℂ) (hτ : 0 < τ.im) : F (τ + 80 * m) = F τ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show τ + 80 * (n + 1) = (τ + 80 * n) + 80 by ring, hper _ (by simpa using hτ), ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h := hper (τ + 80 * (-(n : ℂ) - 1)) (by simpa using hτ)
    rw [show τ + 80 * (-(n : ℂ) - 1) + 80 = τ + 80 * -(n : ℂ) by ring, ih] at h
    exact h.symm

lemma inv_moeb_alg {A B C D z : ℂ} (hdc : A * D - B * C = 1) (hden : C * z + D ≠ 0) :
    (D * ((A * z + B) / (C * z + D)) + -B) / (-C * ((A * z + B) / (C * z + D)) + A) = z ∧
      -C * ((A * z + B) / (C * z + D)) + A = (C * z + D)⁻¹ := by
  have h1 : D + z * C ≠ 0 := by rw [add_comm, mul_comm]; exact hden
  have h3 : z * C + D ≠ 0 := by rw [mul_comm]; exact hden
  have h2 : -C * ((A * z + B) / (C * z + D)) + A = (A * D - B * C) / (C * z + D) := by
    field_simp; ring
  have hn : D * ((A * z + B) / (C * z + D)) + -B = z * (A * D - B * C) / (C * z + D) := by
    field_simp; ring
  rw [h2, hn, hdc]
  refine ⟨?_, one_div _⟩
  rw [mul_one, div_div_div_cancel_right₀ hden, div_one]

/-- **From `Lev80` laws to projective invariance under `Γ(80)`.** -/
theorem projInv_of_lev80 {F : ℂ → ℂ}
    (hF : ∀ (a b d : ℤ) (C : ℕ), Lev80 a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 3 * F τ)
    (hper : ∀ τ : ℂ, 0 < τ.im → F (τ + 80) = F τ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma 80) :
    ∃ K : ℂ, ∀ τ : ℍ, F ((γ • τ : ℍ) : ℂ) = K * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 3 * F τ := by
  obtain ⟨ha, hb, hc, hd, hdet⟩ := gamma80_entries hγ
  rcases lt_trichotomy (γ 1 0) 0 with hneg | hzero | hpos
  · -- `c < 0`: use the law for the inverse matrix
    set C : ℕ := (-γ 1 0).toNat with hC
    have hCc : ((C : ℤ)) = -γ 1 0 := Int.toNat_of_nonneg (by omega)
    have hL : Lev80 (γ 1 1) (-γ 0 1) (γ 0 0) C :=
      ⟨by omega, by rw [hCc]; linarith, hd, by omega, by rw [hCc]; omega, ha⟩
    obtain ⟨K, hK⟩ := hF _ _ _ _ hL
    have hCC : (C : ℂ) = -(γ 1 0 : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) hCc; push_cast at this; exact this
    have key : ∀ τ : ℍ, F τ = K * ((γ 1 0 : ℂ) * τ + γ 1 1)⁻¹ ^ 3 * F ((γ • τ : ℍ) : ℂ) := by
      intro τ
      have hden : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [Fin.isValue, add_im, mul_im, intCast_re, coe_im, intCast_im, coe_re, zero_mul,
          add_zero, zero_im, mul_eq_zero, Int.cast_eq_zero] at this
        rcases this with h1 | h1
        · exact hneg.ne (by exact_mod_cast h1)
        · exact τ.im_pos.ne' h1
      have hdc : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ℂ) = 1 := by exact_mod_cast hdet
      push_cast at hdc
      have h := hK ((γ • τ : ℍ) : ℂ) (γ • τ).im_pos
      rw [coe_smul_int, hCC] at h
      push_cast at h
      obtain ⟨e1, e2⟩ := inv_moeb_alg hdc hden
      rw [e1, e2] at h
      rw [coe_smul_int]
      exact h
    by_cases hK0 : K = 0
    · refine ⟨0, fun τ ↦ ?_⟩
      have := key (γ • τ)
      rw [hK0] at this
      simp only [zero_mul] at this
      rw [this]; ring
    · refine ⟨K⁻¹, fun τ ↦ ?_⟩
      have hden : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [Fin.isValue, add_im, mul_im, intCast_re, coe_im, intCast_im, coe_re, zero_mul,
          add_zero, zero_im, mul_eq_zero, Int.cast_eq_zero] at this
        rcases this with h1 | h1
        · exact hneg.ne (by exact_mod_cast h1)
        · exact τ.im_pos.ne' h1
      rw [key τ]
      field_simp
  · -- `c = 0`: a translation
    have h1 : γ 0 0 * γ 1 1 = 1 := by rw [hzero] at hdet; linarith
    have ha1 : γ 0 0 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
      · exact h
      · rw [h] at ha; omega
    have hd1 : γ 1 1 = 1 := by rw [ha1, one_mul] at h1; exact h1
    obtain ⟨m, hm⟩ := hb
    refine ⟨1, fun τ ↦ ?_⟩
    rw [coe_smul_int, ha1, hd1, hzero, hm]
    push_cast
    simp only [zero_mul, zero_add, one_mul, div_one, one_pow]
    exact F_add_int_mul hper m τ τ.im_pos
  · -- `c > 0`
    set C : ℕ := (γ 1 0).toNat with hC
    have hCc : ((C : ℤ)) = γ 1 0 := Int.toNat_of_nonneg hpos.le
    have hL : Lev80 (γ 0 0) (γ 0 1) (γ 1 1) C :=
      ⟨by omega, by rw [hCc]; exact hdet, ha, hb, by rw [hCc]; exact hc, hd⟩
    obtain ⟨K, hK⟩ := hF _ _ _ _ hL
    have hCC : (C : ℂ) = (γ 1 0 : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) hCc; push_cast at this; exact this
    refine ⟨K, fun τ ↦ ?_⟩
    have h := hK τ τ.im_pos
    rw [hCC] at h
    rw [coe_smul_int]
    exact h

end Gamma80

end QSeries.Indefinite
