module

public import MockTheta.N36Defs
public import QSeries.Modular.GaussSquare
public import QSeries.Modular.ThetaResUnit
public import QSeries.Modular.ThetaPairForm
public import QSeries.Indefinite.DeltaLevel
public import QSeries.Indefinite.ThetaLaws
import Mathlib.Tactic

/-!
# Transformation laws of the valence step of v245 Theorem 265

`docs/addendum-v245.md` §3. For `γ = (a b; C d)` with `n36_G a b d C` (`C > 0`, `40 ∣ C`,
`160 ∣ b`, `d ≡ 1 mod 10`), `s = n36_s C d τ = (−i(Cτ + d)/C)^{1/2}` and `χ = n36_chi a`:

* `n36_RHS_law`: `RHS_{R,i}(γτ) = K_R·s⁹·RHS_{R,i}(τ)` for `R = R₁, R₂` and every `i`, with
  `K_R = C⁴ g(20a, C) χ/√20` (`n36_KR`); the factors are `θ₃`, `θ₂`
  (`n36_th3_dis`, a Möbius law of `θ₃(kx)` for `x = γ'σ`), `θ₄⁶` (`th4_moebius`) and the
  residue theta series (`thetaRes_moebius_unit`, which swaps `−1 ↔ 9`, `−3 ↔ 7` if
  `a ≡ 11 mod 20`);
* `n36_W_law`: `W_u(γτ/8) = K_W·s⁹·W_u(τ/8)` for `u = 2, 4`, with the explicit constant
  `n36_KW` from `thetaHat_moebius_nat` at `(a, b/8; 8C, d)`;
* `n36_KW_eq_KR`: `K_W = K_R` (Gauss sum identities `gaussQ_four_mul`, `gaussQ_mul_scale`,
  `gaussQ_mul_conj`);
* `n36_W_law_shift`: for every shift `j`, `W_u((γτ + j)/8) = K·s⁹·W_u((τ + j)/8)` for some
  constant `K`, via `γ_j = (a + jC, (b + j(d − a) − j²C)/8; 8C, d − jC)`, the `T`-law
  `Θ̂_u(σ + 1) = e(u²/20)Θ̂_u(σ)` for even `u` (`n36_Th5hat_add_one`) and `Th5hat_moebius`.
-/

@[expose] public section

noncomputable section

open Complex QSeries.Indefinite QSeries.Modular
open scoped Real

namespace MockTheta.N36

/-- The constant of the law of `RHS_{R,i}`: `C⁴ g(20a, C) χ(a)/√20`. -/
def n36_KR (a : ℤ) (C : ℕ) : ℂ :=
  (C : ℂ) ^ 4 * gaussQ (20 * a) C * n36_chi a / ((√20 : ℝ) : ℂ)

/-- The constant of the law of `W_u(τ/8)`:
`g(a, 4C) C³ χ(a) g(10a, 8C) conj g(2a, 8C)/(16√20)`. -/
def n36_KW (a : ℤ) (C : ℕ) : ℂ :=
  gaussQ a (4 * C) * (C : ℂ) ^ 3 * n36_chi a * gaussQ (10 * a) (8 * C) *
    starRingEnd ℂ (gaussQ (2 * a) (8 * C)) / (16 * ((√20 : ℝ) : ℂ))

/-! ### Arithmetic of `n36_G` -/

/-- Under `n36_G`, `a ≡ 1 mod 10`. -/
theorem n36_a_mod {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) : (10 : ℤ) ∣ a - 1 := by
  obtain ⟨-, hdet, ⟨c, hc⟩, -, ⟨k, hk⟩⟩ := hG
  exact ⟨4 * b * c - a * k, by linear_combination hdet - a * hk + b * hc⟩

/-- Under `n36_G`, `a ≡ d mod 40`. -/
theorem n36_d_sub_a {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) : (40 : ℤ) ∣ d - a := by
  obtain ⟨-, hdet, ⟨c, hc⟩, -, ⟨k, hk⟩⟩ := hG
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨-d * b * c + a * t * (10 * t + 1), by
      linear_combination (-d) * hdet + (-d * b) * hc + (a * (d + 1) + 10 * k * a) * hk +
        20 * a * (5 * (k + 2 * t) + 1) * ht⟩
  · exact ⟨-d * b * c + a * (2 * t + 1) * (5 * t + 3), by
      linear_combination (-d) * hdet + (-d * b) * hc + (a * (d + 1) + 10 * k * a) * hk +
        20 * a * (5 * (k + 2 * t + 1) + 1) * ht⟩

/-- `χ(a)² = 1`. -/
theorem n36_chi_sq (a : ℤ) : n36_chi a ^ 2 = 1 := by
  unfold n36_chi; split_ifs <;> norm_num

/-! ### `θ₃` at `k·γ'σ` -/

/-- **Möbius law of `θ₃(kx)`**, `x = (aσ + β)/(C₀σ + d')`, `C₀ = 2kC'`, `C'` even. -/
theorem n36_th3_scale {a β d' : ℤ} {C₀ k C' : ℕ} (hdet : a * d' - β * C₀ = 1) (hk : 0 < k)
    (hC : C₀ = 2 * k * C') (hC0 : 0 < C') (hCe : Even C') {σ : ℂ} (hσ : 0 < σ.im) :
    th3 (k * ((a * σ + β) / (C₀ * σ + d'))) =
      (-I * ((C₀ * σ + d') / C')) ^ (1 / 2 : ℂ) * gaussQ a C' * th3 (k * σ) := by
  have hdet' : a * d' - (2 * k * β) * (C' : ℤ) = 1 := by
    rw [hC] at hdet; push_cast at hdet; linear_combination hdet
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hσ' : 0 < ((2 * k : ℂ) * σ).im := by
    have : ((2 * k : ℂ) * σ).im = 2 * k * σ.im := by simp
    rw [this]; positivity
  have h := th3_half_moebius hdet' hC0 (by exact_mod_cast hCe) ⟨k * β, by ring⟩ hσ'
  have hC₀ : 0 < C₀ := by rw [hC]; positivity
  have hD : (C₀ : ℂ) * σ + d' ≠ 0 := den_ne_zero hC₀ d' hσ
  have hD' : (C' : ℂ) * ((2 * k : ℂ) * σ) + d' = C₀ * σ + d' := by rw [hC]; push_cast; ring
  rw [hD', show (2 * k : ℂ) * σ / 2 = k * σ by ring] at h
  rw [← h]
  congr 1
  push_cast
  field_simp

/-- `(−i(Cτ + d)/C')^{1/2} = √(C/C')·s`. -/
theorem n36_cpow_conv {C C' : ℕ} (hC : 0 < C) (hC' : 0 < C') (d : ℤ) (τ : ℂ) :
    (-I * ((C * τ + d) / C')) ^ (1 / 2 : ℂ) = ((√((C : ℝ) / C') : ℝ) : ℂ) * n36_s C d τ := by
  rw [n36_s, ← cpow_half_ofReal_mul (by positivity)]
  have : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have : (C' : ℂ) ≠ 0 := by exact_mod_cast hC'.ne'
  congr 1
  push_cast
  field_simp

/-- **`θ₃(kx)` with the multiplier `s`**: for `γ' = (a, β; 8C, d')`, `8C = 2kC'`, `C'` even and
`8Cσ + d' = Cτ + d`, `θ₃(k·γ'σ) = √(C/C')·s(τ)·g(a, C')·θ₃(kσ)`. -/
theorem n36_th3_dis {a β d' d : ℤ} {C k C' : ℕ} (hdet : a * d' - β * (8 * C : ℕ) = 1)
    (hC : 0 < C) (hk : 0 < k) (hkC : 8 * C = 2 * k * C') (hC0 : 0 < C') (hCe : Even C')
    {σ τ : ℂ} (hσ : 0 < σ.im) (hστ : ((8 * C : ℕ) : ℂ) * σ + d' = C * τ + d) :
    th3 (k * ((a * σ + β) / ((8 * C : ℕ) * σ + d'))) =
      ((√((C : ℝ) / C') : ℝ) : ℂ) * n36_s C d τ * gaussQ a C' * th3 (k * σ) := by
  rw [n36_th3_scale hdet hk hkC hC0 hCe hσ, hστ, n36_cpow_conv hC hC0]

/-! ### The `θ₃`, `θ₂` factors at `γτ` -/

/-- `√((pm)/(qm)) = √(p/q)`. -/
theorem n36_sqrt_ratio (p q m : ℕ) (hm : 0 < m) :
    √(((p * m : ℕ) : ℝ) / ((q * m : ℕ) : ℝ)) = √((p : ℝ) / q) := by
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  rw [mul_div_mul_right _ _ this]

/-- `θ₃(k·γτ/8) = √(C/C')·s·g(a, C')·θ₃(kτ/8)` for `8C = 2kC'`, `C'` even, `160 ∣ b`. -/
theorem n36_th3_k0 {a b d β₀ : ℤ} {C k C' : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hb : b = 160 * β₀) (hk : 0 < k) (hkC : 8 * C = 2 * k * C') (hC0 : 0 < C')
    (hCe : Even C') {τ : ℂ} (hτ : 0 < τ.im) :
    th3 (k * ((a * τ + b) / (C * τ + d) / 8)) =
      ((√((C : ℝ) / C') : ℝ) : ℂ) * n36_s C d τ * gaussQ a C' * th3 (k * (τ / 8)) := by
  have hdet' : a * d - (20 * β₀) * ((8 * C : ℕ) : ℤ) = 1 := by
    push_cast; rw [hb] at hdet; linear_combination hdet
  have hσ : 0 < (τ / 8).im := by simp; linarith
  have hστ : ((8 * C : ℕ) : ℂ) * (τ / 8) + d = C * τ + d := by push_cast; ring
  have h := n36_th3_dis hdet' hC hk hkC hC0 hCe hσ hστ
  rw [hστ] at h
  rw [← h, hb]
  congr 2
  push_cast
  ring

/-- `√(1/2)·2 = √2`. -/
theorem n36_sqrt_half : √(1 / 2 : ℝ) * 2 = √2 := by
  have h := Real.sqrt_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num) 4
  rw [show (1 / 2 : ℝ) * 4 = 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h
  rw [h]

/-- The constant `A = √2·g(a, C/2)` of `θ₃(γτ)`, `θ₃(γτ/4)` and `θ₂(γτ)`. -/
def n36_A (a : ℤ) (m : ℕ) : ℂ := ((√2 : ℝ) : ℂ) * gaussQ a (20 * m)

section Factors

variable {a b d β₀ : ℤ} {C m : ℕ} (hdet : a * d - b * C = 1) (hCm : C = 40 * m) (hm : 0 < m)
  (hb : b = 160 * β₀) (ha : Odd a) {τ : ℂ} (hτ : 0 < τ.im)
include hdet hCm hm hb hτ

/-- `θ₃(γτ) = A·s·θ₃(τ)`. -/
theorem n36_th3_z :
    th3 ((a * τ + b) / (C * τ + d)) = n36_A a m * n36_s C d τ * th3 τ := by
  have h := n36_th3_k0 hdet (by omega) hb (k := 8) (C' := 20 * m) (by norm_num)
    (by omega) (by omega) ⟨10 * m, by ring⟩ hτ
  rw [hCm, n36_sqrt_ratio 40 20 m hm] at h
  rw [hCm, n36_A]
  push_cast at h ⊢
  rw [show (8 : ℂ) * ((a * τ + b) / (40 * m * τ + d) / 8) = (a * τ + b) / (40 * m * τ + d) by
    ring, show (8 : ℂ) * (τ / 8) = τ by ring, show (40 : ℝ) / 20 = 2 by norm_num] at h
  rw [h]
  ring

include ha in
/-- `θ₃(γτ/4) = A·s·θ₃(τ/4)`. -/
theorem n36_th3_z4 :
    th3 ((a * τ + b) / (C * τ + d) / 4) = n36_A a m * n36_s C d τ * th3 (τ / 4) := by
  have h := n36_th3_k0 hdet (by omega) hb (k := 2) (C' := 80 * m) (by norm_num)
    (by omega) (by omega) ⟨40 * m, by ring⟩ hτ
  rw [hCm, n36_sqrt_ratio 40 80 m hm, show 80 * m = 4 * (20 * m) by ring,
    gaussQ_four_mul ha ⟨10 * m, by ring⟩] at h
  rw [hCm, n36_A, ← n36_sqrt_half]
  push_cast at h ⊢
  rw [show (2 : ℂ) * ((a * τ + b) / (40 * m * τ + d) / 8) = (a * τ + b) / (40 * m * τ + d) / 4
    by ring, show (2 : ℂ) * (τ / 8) = τ / 4 by ring, show (40 : ℝ) / 80 = 1 / 2 by norm_num] at h
  rw [h]
  ring

/-- `θ₃(γτ/2) = B·s·θ₃(τ/2)`, `B = g(a, C)`. -/
theorem n36_th3_z2 :
    th3 ((a * τ + b) / (C * τ + d) / 2) = gaussQ a C * n36_s C d τ * th3 (τ / 2) := by
  have h := n36_th3_k0 hdet (by omega) hb (k := 4) (C' := C) (by norm_num)
    (by omega) (by omega) ⟨20 * m, by omega⟩ hτ
  rw [div_self (by exact_mod_cast (show 0 < C by omega).ne'), Real.sqrt_one] at h
  push_cast at h
  rw [show (4 : ℂ) * ((a * τ + b) / (C * τ + d) / 8) = (a * τ + b) / (C * τ + d) / 2
    by ring, show (4 : ℂ) * (τ / 8) = τ / 2 by ring] at h
  rw [h]
  ring

include ha in
/-- `θ₃(γτ/8) = B·s·θ₃(τ/8)`. -/
theorem n36_th3_z8 :
    th3 ((a * τ + b) / (C * τ + d) / 8) = gaussQ a C * n36_s C d τ * th3 (τ / 8) := by
  have h := n36_th3_k0 hdet (by omega) hb (k := 1) (C' := 4 * C) (by norm_num)
    (by omega) (by omega) ⟨2 * C, by ring⟩ hτ
  rw [gaussQ_four_mul ha ⟨20 * m, by omega⟩] at h
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show 0 < C by omega).ne'
  rw [show ((4 * C : ℕ) : ℝ) = 4 * C by push_cast; ring, div_mul_cancel_right₀ hC0,
    show (4 : ℝ)⁻¹ = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  push_cast at h
  rw [one_mul, one_mul] at h
  rw [h]
  ring

include ha in
/-- `θ₃(2γτ) = B·s·θ₃(2τ)`. -/
theorem n36_th3_2z :
    th3 (2 * ((a * τ + b) / (C * τ + d))) = gaussQ a C * n36_s C d τ * th3 (2 * τ) := by
  have h := n36_th3_k0 hdet (by omega) hb (k := 16) (C' := 10 * m) (by norm_num)
    (by omega) (by omega) ⟨5 * m, by ring⟩ hτ
  rw [hCm, n36_sqrt_ratio 40 10 m hm] at h
  rw [hCm, show gaussQ a (40 * m) = 2 * gaussQ a (10 * m) by
    rw [show 40 * m = 4 * (10 * m) by ring]; exact gaussQ_four_mul ha ⟨5 * m, by ring⟩]
  push_cast at h ⊢
  rw [show (16 : ℂ) * ((a * τ + b) / (40 * m * τ + d) / 8) = 2 * ((a * τ + b) / (40 * m * τ + d))
    by ring, show (16 : ℂ) * (τ / 8) = 2 * τ by ring, show (40 : ℝ) / 10 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h
  rw [h]
  push_cast
  ring

include ha in
/-- `θ₂(γτ) = A·s·θ₂(τ)`. -/
theorem n36_th2_z :
    n36_th2 ((a * τ + b) / (C * τ + d)) = n36_A a m * n36_s C d τ * n36_th2 τ := by
  rw [n36_th2, n36_th2, n36_th3_z4 hdet hCm hm hb ha hτ, n36_th3_z hdet hCm hm hb hτ]
  ring

include ha in
/-- `θ₂(γτ/2) = B·s·θ₂(τ/2)`. -/
theorem n36_th2_z2 :
    n36_th2 ((a * τ + b) / (C * τ + d) / 2) = gaussQ a C * n36_s C d τ * n36_th2 (τ / 2) := by
  rw [n36_th2, n36_th2, show (a * τ + b) / (C * τ + d) / 2 / 4 = (a * τ + b) / (C * τ + d) / 8
    by ring, show τ / 2 / 4 = τ / 8 by ring, n36_th3_z8 hdet hCm hm hb ha hτ,
    n36_th3_z2 hdet hCm hm hb hτ]
  ring

include ha in
/-- `θ₂(2γτ) = B·s·θ₂(2τ)`. -/
theorem n36_th2_2z :
    n36_th2 (2 * ((a * τ + b) / (C * τ + d))) =
      gaussQ a C * n36_s C d τ * n36_th2 (2 * τ) := by
  rw [n36_th2, n36_th2, show 2 * ((a * τ + b) / (C * τ + d)) / 4 = (a * τ + b) / (C * τ + d) / 2
    by ring, show 2 * τ / 4 = τ / 2 by ring, n36_th3_z2 hdet hCm hm hb hτ,
    n36_th3_2z hdet hCm hm hb ha hτ]
  ring

end Factors

/-! ### Squares of the constants, `θ₄⁶` and the residue series -/

/-- `A² = iCχ(a)`. -/
theorem n36_A_sq {a b d : ℤ} {C m : ℕ} (hdet : a * d - b * C = 1) (hCm : C = 40 * m)
    (hm : 0 < m) : n36_A a m ^ 2 = I * C * n36_chi a := by
  subst hCm
  have hcop : IsCoprime a ((20 * m : ℕ) : ℤ) :=
    ⟨d, -(2 * b), by push_cast at hdet ⊢; linear_combination hdet⟩
  have h := gaussQ_sq ⟨10 * m, by ring⟩ (by omega) hcop
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [n36_A, mul_pow, h2, h, n36_chi]
  push_cast
  ring

/-- `g(a, C)² = iCχ(a)`. -/
theorem n36_B_sq {a b d : ℤ} {C : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hCe : Even C) : gaussQ a C ^ 2 = I * C * n36_chi a :=
  gaussQ_sq hCe hC ⟨d, -b, by linear_combination hdet⟩

/-- `θ₄(γτ)⁶ = −iC³χ(a)·s⁶·θ₄(τ)⁶`. -/
theorem n36_th4_z {a b d : ℤ} {C m : ℕ} (hdet : a * d - b * C = 1) (hCm : C = 40 * m)
    (hm : 0 < m) (hda : (40 : ℤ) ∣ d - a) {τ : ℂ} (hτ : 0 < τ.im) :
    th4 ((a * τ + b) / (C * τ + d)) ^ 6 =
      -I * C ^ 3 * n36_chi a * n36_s C d τ ^ 6 * th4 τ ^ 6 := by
  subst hCm
  obtain ⟨e, he⟩ := hda
  have h := th4_moebius (C' := 20 * m) (a := a) (b := b) (d := d)
    (by push_cast at hdet ⊢; linear_combination hdet) (by omega) ⟨10 * m, by push_cast; ring⟩
    ⟨b + 20 * e - 10 * m, by push_cast; linear_combination he⟩ hτ
  rw [show 2 * (20 * m) = 40 * m by ring] at h
  have hcop : IsCoprime (a + ((20 * m : ℕ) : ℤ)) ((20 * m : ℕ) : ℤ) :=
    ⟨d, -(2 * b) - d, by push_cast at hdet ⊢; linear_combination hdet⟩
  have hg := gaussQ_sq ⟨10 * m, by ring⟩ (by omega) hcop
  have hχ : (if (a + ((20 * m : ℕ) : ℤ)) % 4 = 1 then (1 : ℂ) else -1) = n36_chi a := by
    unfold n36_chi
    have : (a + ((20 * m : ℕ) : ℤ)) % 4 = a % 4 := by push_cast; omega
    rw [this]
  rw [hχ] at hg
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h, show (-I * ((((40 * m : ℕ) : ℂ) * τ + d) / ((40 * m : ℕ) : ℂ))) ^ (1 / 2 : ℂ) =
    n36_s (40 * m) d τ from rfl]
  have hc := n36_chi_sq a
  set g := gaussQ (a + ((20 * m : ℕ) : ℤ)) (20 * m)
  set χ := n36_chi a
  set s := n36_s (40 * m) d τ
  have e6 : (((√2 : ℝ) : ℂ) * s * g * th4 τ) ^ 6 =
      (((√2 : ℝ) : ℂ) ^ 2) ^ 3 * s ^ 6 * (g ^ 2) ^ 3 * th4 τ ^ 6 := by ring
  rw [e6, h2, hg]
  push_cast
  linear_combination (64000 * (m : ℂ) ^ 3 * s ^ 6 * th4 τ ^ 6) *
    (I * χ ^ 3 * I_sq - I * χ * hc)

/-- `θ_{20,ν}(γτ) = g(20a, C)/√20·s·θ_{20,ν'}(τ)` for `ν' ≡ aν mod 20`, `40 ∣ C, b`. -/
theorem n36_thetaRes_z {a b d : ℤ} {C : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hC40 : (40 : ℤ) ∣ C) (hb40 : (40 : ℤ) ∣ b) (ν ν' : ℤ) (hν : (20 : ℤ) ∣ ν' - a * ν)
    {τ : ℂ} (hτ : 0 < τ.im) :
    thetaRes 20 ν ((a * τ + b) / (C * τ + d)) =
      ((√20 : ℝ) : ℂ)⁻¹ * gaussQ (20 * a) C * n36_s C d τ * thetaRes 20 ν' τ := by
  have hKC : 2 * 20 ∣ C := by exact_mod_cast hC40
  rw [thetaRes_moebius_unit (K := 20) (by norm_num) ν ν' hdet hC hKC (by exact_mod_cast hb40)
    (by exact_mod_cast hν) hτ]
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have e : -I * ((C * τ + d) / (((20 : ℕ) : ℂ) * C)) =
      (((20 : ℝ)⁻¹ : ℝ) : ℂ) * (-I * ((C * τ + d) / C)) := by
    push_cast; field_simp
  rw [e, cpow_half_ofReal_mul (by norm_num), Real.sqrt_inv,
    show (-I * ((C * τ + d) / C)) ^ (1 / 2 : ℂ) = n36_s C d τ from rfl]
  push_cast
  ring_nf

/-- `R(γτ) = χ(a)·g(20a, C)/√20·s·R(τ)` for `R = R₁, R₂`. -/
theorem n36_R_law {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) {R : ℂ → ℂ}
    (hR : R = n36_R1 ∨ R = n36_R2) {τ : ℂ} (hτ : 0 < τ.im) :
    R ((a * τ + b) / (C * τ + d)) =
      n36_chi a * ((√20 : ℝ) : ℂ)⁻¹ * gaussQ (20 * a) C * n36_s C d τ * R τ := by
  have ha := n36_a_mod hG
  obtain ⟨hC, hdet, hC40, hb160, -⟩ := hG
  have hb40 : (40 : ℤ) ∣ b := dvd_trans (by norm_num) hb160
  have key := fun ν ν' hν ↦ n36_thetaRes_z hdet hC hC40 hb40 ν ν' hν hτ
  have h20 : a % 20 = 1 ∨ a % 20 = 11 := by omega
  rcases h20 with h20 | h20
  · have hχ : n36_chi a = 1 := by
      unfold n36_chi; split_ifs <;> first | rfl | (exfalso; omega)
    rcases hR with rfl | rfl
    · rw [n36_R1, n36_R1, key (-1) (-1) (by omega), key 9 9 (by omega), hχ]; ring
    · rw [n36_R2, n36_R2, key (-3) (-3) (by omega), key 7 7 (by omega), hχ]; ring
  · have hχ : n36_chi a = -1 := by
      unfold n36_chi; split_ifs <;> first | rfl | (exfalso; omega)
    rcases hR with rfl | rfl
    · rw [n36_R1, n36_R1, key (-1) 9 (by omega), key 9 (-1) (by omega), hχ]; ring
    · rw [n36_R2, n36_R2, key (-3) 7 (by omega), key 7 (-3) (by omega), hχ]; ring

/-- `P_i(γτ) = iCχ(a)·s²·P_i(τ)`. -/
theorem n36_P_z {a b d β₀ : ℤ} {C m : ℕ} (hdet : a * d - b * C = 1) (hCm : C = 40 * m)
    (hm : 0 < m) (hb : b = 160 * β₀) (ha : Odd a) {τ : ℂ} (hτ : 0 < τ.im) (i : ℕ) :
    n36_P i ((a * τ + b) / (C * τ + d)) = I * C * n36_chi a * n36_s C d τ ^ 2 * n36_P i τ := by
  have hA := n36_A_sq hdet hCm hm
  have hB := n36_B_sq hdet (show 0 < C by omega) ⟨20 * m, by omega⟩
  rcases i with _ | _ | _ | _ | i
  · simp only [n36_P]
    rw [n36_th3_z hdet hCm hm hb hτ]
    linear_combination (n36_s C d τ ^ 2 * th3 τ ^ 2) * hA
  · simp only [n36_P]
    rw [n36_th3_z hdet hCm hm hb hτ, n36_th2_z hdet hCm hm hb ha hτ]
    linear_combination (n36_s C d τ ^ 2 * n36_th2 τ * th3 τ) * hA
  · simp only [n36_P]
    rw [n36_th2_z hdet hCm hm hb ha hτ]
    linear_combination (n36_s C d τ ^ 2 * n36_th2 τ ^ 2) * hA
  · simp only [n36_P]
    rw [n36_th2_z2 hdet hCm hm hb ha hτ, n36_th3_2z hdet hCm hm hb ha hτ]
    linear_combination (n36_s C d τ ^ 2 * n36_th2 (τ / 2) * th3 (2 * τ)) * hB
  · simp only [n36_P]
    rw [n36_th2_z2 hdet hCm hm hb ha hτ, n36_th2_2z hdet hCm hm hb ha hτ]
    linear_combination (n36_s C d τ ^ 2 * n36_th2 (τ / 2) * n36_th2 (2 * τ)) * hB

/-- `n36_G` in coordinates: `C = 40m`, `b = 160β₀`, `a` odd. -/
theorem n36_G_coord {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) :
    ∃ m : ℕ, ∃ β₀ : ℤ, C = 40 * m ∧ 0 < m ∧ b = 160 * β₀ ∧ Odd a := by
  have ha := n36_a_mod hG
  obtain ⟨hC, -, hC40, ⟨β₀, hβ⟩, -⟩ := hG
  have h40 : 40 ∣ C := by exact_mod_cast hC40
  obtain ⟨m, hm⟩ := h40
  exact ⟨m, β₀, hm, by omega, hβ, by obtain ⟨t, ht⟩ := ha; exact ⟨5 * t, by omega⟩⟩

/-! ### The law of the right-hand sides -/

/-- **Law of `RHS_{R,i}`**: `RHS_{R,i}(γτ) = K_R·s⁹·RHS_{R,i}(τ)` for `R = R₁, R₂`. -/
theorem n36_RHS_law {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) {R : ℂ → ℂ}
    (hR : R = n36_R1 ∨ R = n36_R2) (i : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_RHS R i ((a * τ + b) / (C * τ + d)) = n36_KR a C * n36_s C d τ ^ 9 * n36_RHS R i τ := by
  obtain ⟨m, β₀, hCm, hm, hb, ha⟩ := n36_G_coord hG
  have hdet := hG.2.1
  rw [n36_RHS, n36_RHS, n36_th4_z hdet hCm hm (n36_d_sub_a hG) hτ,
    n36_P_z hdet hCm hm hb ha hτ i, n36_R_law hG hR hτ, n36_KR]
  have hc := n36_chi_sq a
  set χ := n36_chi a
  set K := (C : ℂ) ^ 4 * gaussQ (20 * a) C * ((√20 : ℝ) : ℂ)⁻¹ * n36_s C d τ ^ 9 *
    th4 τ ^ 6 * n36_P i τ * R τ
  linear_combination (-K * χ ^ 3) * I_sq + (K * χ) * hc

/-! ### The law of `W_u(τ/8)` -/

/-- `Θ̂_u(γτ/8) = i s² g(10a, 8C) conj g(2a, 8C)/(8√20)·Θ̂_u(τ/8)`. -/
theorem n36_Th5hat_z8 {a b d β₀ : ℤ} {C : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hC40 : (40 : ℤ) ∣ C) (hb : b = 160 * β₀) (hd : (10 : ℤ) ∣ d - 1) (u : ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    Th5hat u ((a * τ + b) / (C * τ + d) / 8) =
      I * n36_s C d τ ^ 2 * gaussQ (10 * a) (8 * C) * starRingEnd ℂ (gaussQ (2 * a) (8 * C)) /
        (8 * ((√20 : ℝ) : ℂ)) * Th5hat u (τ / 8) := by
  have hdet' : a * d - (20 * β₀) * ((8 * C : ℕ) : ℤ) = 1 := by
    push_cast; rw [hb] at hdet; linear_combination hdet
  have hσ : 0 < (τ / 8).im := by simp; linarith
  have h := fun k1 k2 ↦ thetaHat_moebius_nat 10 2 (by decide) (by decide) (c1 := c5₁)
    (c2 := c5₂) (by exact_mod_cast negCone5₁) (by exact_mod_cast negCone5₂) (8 * C)
    (by omega) hdet' (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
    (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) k1 k2 (τ / 8) hσ
  simp only [Nat.cast_ofNat] at h
  have hz : (a * τ + b) / (C * τ + d) / 8 =
      (a * (τ / 8) + ((20 * β₀ : ℤ) : ℂ)) / (((8 * C : ℕ) : ℂ) * (τ / 8) + d) := by
    rw [hb]; push_cast; ring
  rw [hz]
  simp only [Th5hat]
  rw [char10, char10, h, h]
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have h20 : ((√20 : ℝ) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
  have hs2 : n36_s C d τ ^ 2 = -I * ((C * τ + d) / C) := cpow_half_sq _
  have hK : (((8 * C : ℕ) : ℂ) * (τ / 8) + d) * (moebGauss 10 a (8 * C) *
      starRingEnd ℂ (moebGauss 2 a (8 * C)) / (((8 * C : ℕ) : ℂ) * ((√(10 * 2) : ℝ) : ℂ))) =
      I * n36_s C d τ ^ 2 * gaussQ (10 * a) (8 * C) * starRingEnd ℂ (gaussQ (2 * a) (8 * C)) /
        (8 * ((√20 : ℝ) : ℂ)) := by
    rw [moebGauss_eq_gaussQ 10 (by norm_num), moebGauss_eq_gaussQ 2 (by norm_num),
      show (10 : ℝ) * 2 = 20 by norm_num, hs2, mul_comm a, mul_comm a]
    push_cast
    field_simp
    linear_combination ((C * τ + d) * gaussQ (10 * a) (8 * C) *
      starRingEnd ℂ (gaussQ (2 * a) (8 * C))) * I_sq
  linear_combination ((thetaHat 10 2 c5₁ c5₂ (↑u / 10, ↑(0 : ℤ) / 2) 0 (τ / 8) -
    thetaHat 10 2 c5₁ c5₂ (↑(u + 5) / 10, ↑(1 : ℤ) / 2) 0 (τ / 8)) / 2) * hK

/-- **Law of `W_u(τ/8)`**: `W_u(γτ/8) = K_W·s⁹·W_u(τ/8)` (for every `u`, in particular
`u = 2, 4`). -/
theorem n36_W_law {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) (u : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_W u ((a * τ + b) / (C * τ + d) / 8) = n36_KW a C * n36_s C d τ ^ 9 * n36_W u (τ / 8) := by
  obtain ⟨m, β₀, hCm, hm, hb, ha⟩ := n36_G_coord hG
  obtain ⟨hC, hdet, hC40, -, hd⟩ := hG
  have hA := n36_A_sq hdet hCm hm
  have hB := n36_B_sq hdet hC ⟨20 * m, by omega⟩
  have hc := n36_chi_sq a
  have g4 : gaussQ a (4 * C) = 2 * gaussQ a C := gaussQ_four_mul ha ⟨20 * m, by omega⟩
  rw [n36_W, n36_W, show 2 * ((a * τ + b) / (C * τ + d) / 8) = (a * τ + b) / (C * τ + d) / 4 by
    ring, show 4 * ((a * τ + b) / (C * τ + d) / 8) = (a * τ + b) / (C * τ + d) / 2 by ring,
    show 2 * (τ / 8) = τ / 4 by ring, show 4 * (τ / 8) = τ / 2 by ring,
    n36_th3_z8 hdet hCm hm hb ha hτ, n36_th3_z4 hdet hCm hm hb ha hτ,
    n36_th3_z2 hdet hCm hm hb hτ, n36_Th5hat_z8 hdet hC hC40 hb hd u hτ, n36_KW, g4]
  set A := n36_A a m
  set B := gaussQ a C
  set χ := n36_chi a
  set s := n36_s C d τ
  set y := I * (C : ℂ) * χ
  set P := B * s ^ 9 * (gaussQ (10 * a) (8 * C) * starRingEnd ℂ (gaussQ (2 * a) (8 * C)) /
    (8 * ((√20 : ℝ) : ℂ))) * th3 (τ / 8) * th3 (τ / 4) ^ 2 * th3 (τ / 2) ^ 4 * Th5hat u (τ / 8)
  linear_combination P * (B ^ 4 * I * hA + y * I * (B ^ 2 + y) * hB +
    (C : ℂ) ^ 3 * χ ^ 3 * (I ^ 2 - 1) * I_sq + (C : ℂ) ^ 3 * χ * hc)

/-- **`K_W = K_R`**: `g(a, 4C)·g(10a, 8C)·conj g(2a, 8C) = 16C·g(20a, C)`. -/
theorem n36_KW_eq_KR {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) : n36_KW a C = n36_KR a C := by
  obtain ⟨m, β₀, hCm, hm, hb, ha⟩ := n36_G_coord hG
  obtain ⟨hC, hdet, -, -, -⟩ := hG
  have g4 : gaussQ a (4 * C) = 2 * gaussQ a C := gaussQ_four_mul ha ⟨20 * m, by omega⟩
  have g2 : gaussQ (2 * a) (8 * C) = 4 * gaussQ a C := by
    rw [show 2 * a = a * ((2 : ℕ) : ℤ) by push_cast; ring, show 8 * C = 2 * (4 * C) by ring,
      gaussQ_mul_scale a 2 ⟨2 * C, by ring⟩, g4]
    push_cast; ring
  have g10 : gaussQ (10 * a) (8 * C) = 2 * gaussQ (20 * a) C := by
    rw [hCm, show 10 * a = a * ((10 : ℕ) : ℤ) by push_cast; ring,
      show 8 * (40 * m) = 10 * (4 * (4 * (2 * m))) by ring,
      gaussQ_mul_scale a 10 ⟨16 * m, by ring⟩, gaussQ_four_mul ha ⟨4 * m, by ring⟩,
      gaussQ_four_mul ha ⟨m, by ring⟩, show 20 * a = a * ((20 : ℕ) : ℤ) by push_cast; ring,
      show 40 * m = 20 * (2 * m) by ring, gaussQ_mul_scale a 20 ⟨m, by ring⟩]
    push_cast; ring
  have hBB := gaussQ_mul_conj (a := a) (A := C) ⟨20 * m, by omega⟩ hC
    ⟨d, -b, by linear_combination hdet⟩
  rw [n36_KW, n36_KR, g4, g2, g10, map_mul, map_ofNat]
  have h20 : ((√20 : ℝ) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
  field_simp
  linear_combination (16 * (C : ℂ) ^ 3 * n36_chi a * gaussQ (20 * a) C) * hBB

/-! ### Shifts: the `T`-law of `Θ̂_u` and the law of `W_u((τ + j)/8)` -/

/-- **`T`-law of `Θ̂_u`** for even `u`: `Θ̂_u(x + 1) = e(u²/20)·Θ̂_u(x)`. -/
theorem n36_Th5hat_add_one {u : ℤ} (hu : Even u) (x : ℂ) :
    Th5hat u (x + 1) = moebE ((u : ℝ) ^ 2 / 20) * Th5hat u x := by
  have key : ∀ p : ℝ × ℝ, (∀ n : ℤ × ℤ, ∃ k : ℤ, Qf 10 2 (lpt p n) - (u : ℝ) ^ 2 / 20 = k) →
      thetaHat 10 2 c5₁ c5₂ p 0 (x + 1) = moebE ((u : ℝ) ^ 2 / 20) *
        thetaHat 10 2 c5₁ c5₂ p 0 x := by
    intro p hp
    have h := thetaHat_add_real 10 2 c5₁ c5₂ p 0 x 1
    rw [ofReal_one] at h
    rw [h, thetaHat, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨k, hk⟩ := hp n
    rw [moebE_eq_of_sub (1 * Qf 10 2 (lpt p n) + Bf 10 2 (lpt p n) 0) ((u : ℝ) ^ 2 / 20) k
      (by simp only [Bf]; simp; linarith)]
    ring
  obtain ⟨v, hv⟩ := hu
  unfold Th5hat
  rw [key _ fun n ↦ ⟨u * n.1 + 5 * n.1 ^ 2 - n.2 ^ 2, by
      simp only [Qf, lpt, char10, Prod.fst_add, Prod.snd_add]; push_cast; ring⟩,
    key _ fun n ↦ ⟨v + 1 + (u + 5) * n.1 + 5 * n.1 ^ 2 - n.2 - n.2 ^ 2, by
      simp only [Qf, lpt, char10, Prod.fst_add, Prod.snd_add]; subst hv; push_cast; ring⟩]
  ring

/-- `Θ̂_u(x + n) = e(u²/20)ⁿ·Θ̂_u(x)` for even `u` and `n ∈ ℤ`. -/
theorem n36_Th5hat_add_int {u : ℤ} (hu : Even u) (x : ℂ) (n : ℤ) :
    Th5hat u (x + n) = moebE ((u : ℝ) ^ 2 / 20) ^ n * Th5hat u x := by
  have he : moebE ((u : ℝ) ^ 2 / 20) ≠ 0 := Complex.exp_ne_zero _
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, n36_Th5hat_add_one hu, ih, zpow_add_one₀ he]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := n36_Th5hat_add_one hu (x + (-(k : ℂ) - 1))
    rw [show x + (-(k : ℂ) - 1) + 1 = x + -(k : ℂ) by ring, ih] at h
    rw [zpow_sub_one₀ he]
    field_simp
    linear_combination -h

/-- **Law of `W_u((τ + j)/8)`** for every shift `j`: with
`γ_j = (a + jC, (b + j(d − a) − j²C)/8; 8C, d − jC)`, `(γτ + j)/8 = γ_j((τ + j)/8)`, there is
a constant `K` with `W_u((γτ + j)/8) = K·s⁹·W_u((τ + j)/8)`. -/
theorem n36_W_law_shift {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) {u : ℤ} (hu : u = 2 ∨ u = 4)
    (j : ℕ) : ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      n36_W u (((a * τ + b) / (C * τ + d) + j) / 8) =
        K * n36_s C d τ ^ 9 * n36_W u ((τ + j) / 8) := by
  have hue : Even u := by rcases hu with rfl | rfl <;> decide
  obtain ⟨m, β₀, hCm, hm, hb, ha⟩ := n36_G_coord hG
  obtain ⟨e, he⟩ := n36_d_sub_a hG
  obtain ⟨hC, hdet, -, -, ⟨k, hk⟩⟩ := hG
  subst hCm hb
  set a' : ℤ := a + j * (40 * m)
  set d' : ℤ := d - j * (40 * m)
  set β : ℤ := 20 * β₀ + 5 * j * e - 5 * j ^ 2 * m
  have hdetj : a' * d' - β * ((8 * (40 * m) : ℕ) : ℤ) = 1 := by
    push_cast at hdet ⊢
    linear_combination hdet + 40 * m * j * he
  set n0 : ℤ := β * d'
  have hn : (20 : ℤ) ∣ β - n0 * d' := ⟨-β * (k - 4 * j * m) * (5 * (k - 4 * j * m) + 1), by
    linear_combination (-β * (d - 40 * j * m + 1 + 10 * k - 40 * j * m)) * hk⟩
  have hdet'' : (a' - n0 * ((8 * (40 * m) : ℕ) : ℤ)) * d' -
      (β - n0 * d') * ((8 * (40 * m) : ℕ) : ℤ) = 1 := by linear_combination hdetj
  obtain ⟨K5, hK5⟩ := Th5hat_moebius (by omega) hdet'' hn (by push_cast; omega)
    ⟨k - 4 * j * m, by simp only [d']; linear_combination hk⟩
  set C : ℕ := 40 * m with hCdef
  have hC0 : 0 < C := by omega
  set e1 := moebE ((u : ℝ) ^ 2 / 20)
  refine ⟨((√((C : ℝ) / ((4 * C : ℕ) : ℝ)) : ℝ) : ℂ) * gaussQ a' (4 * C) *
    (((√((C : ℝ) / ((2 * C : ℕ) : ℝ)) : ℝ) : ℂ) * gaussQ a' (2 * C)) ^ 2 *
    (((√((C : ℝ) / (C : ℝ)) : ℝ) : ℂ) * gaussQ a' C) ^ 4 * e1 ^ n0 * (I * C) * K5,
    fun τ hτ ↦ ?_⟩
  set σ : ℂ := (τ + j) / 8
  have hσ : 0 < σ.im := by simp [σ]; linarith
  have hστ : ((8 * C : ℕ) : ℂ) * σ + d' = C * τ + d := by
    simp only [σ, d', hCdef]; push_cast; ring
  have hden : (C : ℂ) * τ + d ≠ 0 := den_ne_zero hC0 d hτ
  have hz : ((a * τ + ((160 * β₀ : ℤ) : ℂ)) / (C * τ + d) + j) / 8 =
      (a' * σ + β) / (((8 * C : ℕ) : ℂ) * σ + d') := by
    have heC : (d : ℂ) - a = 40 * e := by exact_mod_cast he
    rw [hστ, eq_div_iff hden, div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hden]
    simp only [σ, a', β, hCdef]
    push_cast
    linear_combination ((j : ℂ) / 8) * heC
  have hD : ((8 * C : ℕ) : ℂ) * σ + d' ≠ 0 := den_ne_zero (by omega) d' hσ
  have hT : (a' * σ + β) / (((8 * C : ℕ) : ℂ) * σ + d') =
      (((a' - n0 * ((8 * C : ℕ) : ℤ) : ℤ) : ℂ) * σ + ((β - n0 * d' : ℤ) : ℂ)) /
        (((8 * C : ℕ) : ℂ) * σ + d') + n0 := by
    rw [div_add' _ _ _ hD]; congr 1; push_cast; ring
  have hs2 : n36_s C d τ ^ 2 = -I * ((C * τ + d) / C) := cpow_half_sq _
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
  have hw : ((8 * C : ℕ) : ℂ) * σ + d' = I * C * n36_s C d τ ^ 2 := by
    rw [hστ, hs2]
    field_simp
    linear_combination I_sq
  have h1 := n36_th3_dis hdetj hC0 (k := 1) (C' := 4 * C) (by norm_num) (by ring) (by omega)
    ⟨2 * C, by ring⟩ hσ hστ
  have h2 := n36_th3_dis hdetj hC0 (k := 2) (C' := 2 * C) (by norm_num) (by ring) (by omega)
    ⟨C, by ring⟩ hσ hστ
  have h4 := n36_th3_dis hdetj hC0 (k := 4) (C' := C) (by norm_num) (by ring) (by omega)
    ⟨20 * m, by omega⟩ hσ hστ
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h4
  rw [hz, n36_W, n36_W, h1, h2, h4, hT, n36_Th5hat_add_int hue, hK5 u σ hσ, hw]
  ring

end MockTheta.N36
