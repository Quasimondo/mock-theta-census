module

public import MockTheta.N77AI3Phi
import Mathlib.Tactic

/-!
# The S-law of the completed order-7 theta vector

Notation of `MockTheta.N77AI3Phi`. With `ζ = e^{2πi/14}`:

* `n77_ai3_gauss`: the finite Fourier identity
  `Σ_{j<14, l<2} X_i(j, l)·e(j′j/14 − l′l/2) = −i√28·Σ_k M^{(7)}_{ik}X_k(j′, l′)`, reduced to
  integer identities in `ℤ[ζ]/(ζ⁷ + 1)` checked by `decide +kernel` (`n77_ai3_D_zero`);
* `n77_ai3_Phi_S`: `Φ(−1/τ) = iτ·M^{(7)}Φ(τ)` on `ℍ`.
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### The finite identity in `ℤ[ζ]/(ζ⁷ + 1)` -/

/-- The exponent `7(i + k + 2) + 6(i + 1)(k + 1)` of `(−1)^{i+k}e^{iθ}`. -/
def n77_ai3_fe1 (i k : ℕ) : ℕ := 7 * (i + k + 2) + 6 * (i + 1) * (k + 1)

/-- The exponent `7(i + k + 2) + 78(i + 1)(k + 1)` of `(−1)^{i+k}e^{−iθ}`. -/
def n77_ai3_fe2 (i k : ℕ) : ℕ := 7 * (i + k + 2) + 78 * (i + 1) * (k + 1)

/-- The coefficient of `ζᵐ` in `LHS − RHS`. -/
def n77_ai3_D (i : Fin ((7 - 1) / 2)) (j' : Fin 14) (l' : Fin 2) (m : ℕ) : ℤ :=
  ∑ p : Fin 14 × Fin 2, n77_ai3_XZ i ((p.1 : ℕ), (p.2 : ℕ)) *
      n77_ai3_dl ((j' : ℕ) * p.1 + 7 * (l' : ℕ) * p.2) m -
    ∑ k : Fin ((7 - 1) / 2), 2 * n77_ai3_XZ k ((j' : ℕ), (l' : ℕ)) *
      n77_ai3_dl (n77_ai3_fe1 i k) m +
    ∑ k : Fin ((7 - 1) / 2), 2 * n77_ai3_XZ k ((j' : ℕ), (l' : ℕ)) *
      n77_ai3_dl (n77_ai3_fe2 i k) m

lemma n77_ai3_D_zero : ∀ i : Fin ((7 - 1) / 2), ∀ j' : Fin 14, ∀ l' : Fin 2, ∀ m : Fin 7,
    n77_ai3_D i j' l' m = 0 := by
  decide +kernel

/-- `ev(c) = Σ_{m<7} c(m)ζᵐ`. -/
def n77_ai3_ev (c : ℕ → ℤ) : ℂ := ∑ m ∈ range 7, (c m : ℂ) * n77_ai3_z ^ m

lemma n77_ai3_sum_red {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → ℕ) :
    ∑ t ∈ s, (c t : ℂ) * n77_ai3_z ^ e t =
      n77_ai3_ev fun m ↦ ∑ t ∈ s, c t * n77_ai3_dl (e t) m := by
  rw [n77_ai3_ev, sum_congr rfl fun t _ ↦ by rw [n77_ai3_z_red (e t)]]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun t _ ↦ by ring

lemma n77_ai3_ev_sub_add (c d f : ℕ → ℤ) :
    n77_ai3_ev c - n77_ai3_ev d + n77_ai3_ev f = n77_ai3_ev fun m ↦ c m - d m + f m := by
  simp only [n77_ai3_ev, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  push_cast; ring

lemma n77_ai3_ev_zero (c : ℕ → ℤ) (h : ∀ m < 7, c m = 0) : n77_ai3_ev c = 0 := by
  refine sum_eq_zero fun m hm ↦ ?_
  rw [h m (mem_range.1 hm)]; simp

lemma n77_ai3_zeta_id (i : Fin ((7 - 1) / 2)) (j' : Fin 14) (l' : Fin 2) :
    ∑ p : Fin 14 × Fin 2, (n77_ai3_XZ i ((p.1 : ℕ), (p.2 : ℕ)) : ℂ) *
        n77_ai3_z ^ ((j' : ℕ) * p.1 + 7 * (l' : ℕ) * p.2) =
      ∑ k : Fin ((7 - 1) / 2), ((2 * n77_ai3_XZ k ((j' : ℕ), (l' : ℕ)) : ℤ) : ℂ) *
        (n77_ai3_z ^ n77_ai3_fe1 i k - n77_ai3_z ^ n77_ai3_fe2 i k) := by
  simp only [mul_sub, sum_sub_distrib]
  rw [n77_ai3_sum_red, n77_ai3_sum_red, n77_ai3_sum_red, ← sub_eq_zero,
    show ∀ A B C : ℂ, A - (B - C) = A - B + C from fun A B C ↦ by ring, n77_ai3_ev_sub_add]
  exact n77_ai3_ev_zero _ fun m hm ↦ n77_ai3_D_zero i j' l' ⟨m, hm⟩

/-! ### From `ζ` to the exponentials and to `M^{(7)}` -/

lemma n77_ai3_eB (j j' l l' : ℕ) :
    cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_a j' l') (n77_ai3_a j l)) =
      n77_ai3_z ^ (j' * j + 7 * l' * l) := by
  rw [n77_ai3_z_pow]
  have e : 2 * π * I * (((j' * j + 7 * l' * l : ℕ) : ℂ)) / 14 =
      2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_a j' l') (n77_ai3_a j l) +
        ((l' * l : ℕ) : ℂ) * (2 * π * I) := by
    simp only [Bf, n77_ai3_a]; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma n77_ai3_k12_7 : n77_ac2_k12 ((7 : ℕ) : ℤ) = -1 := by decide

/-- `−i√28·M^{(7)}_{ik} = 2((−1)^{i+k}e^{iθ} − (−1)^{i+k}e^{−iθ})`, `θ = 6π(i+1)(k+1)/7`. -/
lemma n77_ai3_M (i k : Fin ((7 - 1) / 2)) :
    -I * ((√28 : ℝ) : ℂ) * n77_ac2_MpMat 7 i k =
      2 * (n77_ai3_z ^ n77_ai3_fe1 i k - n77_ai3_z ^ n77_ai3_fe2 i k) := by
  set m : ℕ := ((i : ℕ) + 1) * ((k : ℕ) + 1) with hm
  set θ : ℂ := 6 * π * m / 7 with hθ
  have h1 : n77_ai3_z ^ n77_ai3_fe1 i k = (-1) ^ ((i : ℕ) + k + 2) * cexp (θ * I) := by
    rw [n77_ai3_fe1, pow_add, pow_mul, n77_ai3_z7, n77_ai3_z_pow, show 6 * ((i : ℕ) + 1) *
      ((k : ℕ) + 1) = 6 * m by rw [hm]; ring]
    congr 2; rw [hθ]; push_cast; ring
  have h2 : n77_ai3_z ^ n77_ai3_fe2 i k = (-1) ^ ((i : ℕ) + k + 2) * cexp (-θ * I) := by
    rw [n77_ai3_fe2, pow_add, pow_mul, n77_ai3_z7, n77_ai3_z_pow, show 78 * ((i : ℕ) + 1) *
      ((k : ℕ) + 1) = 78 * m by rw [hm]; ring]
    congr 1
    have e : 2 * π * I * ((78 * m : ℕ) : ℂ) / 14 = -θ * I + ((6 * m : ℕ) : ℂ) * (2 * π * I) := by
      rw [hθ]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hs : ((Real.sin (6 * π * ((i : ℕ) + 1 : ℕ) * ((k : ℕ) + 1 : ℕ) / 7) : ℝ) : ℂ) =
      (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
    rw [Complex.ofReal_sin]
    have := Complex.two_sin (x := θ)
    rw [show (((6 * π * ((i : ℕ) + 1 : ℕ) * ((k : ℕ) + 1 : ℕ) / 7 : ℝ)) : ℂ) = θ by
      rw [hθ, hm]; push_cast; ring]
    linear_combination this / 2
  have h28 : ((√28 : ℝ) : ℂ) = 2 * ((√7 : ℝ) : ℂ) := by
    have : √(28 : ℝ) = 2 * √7 := by
      rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [this]; push_cast; ring
  have h7 : ((√7 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  simp only [n77_ac2_MpMat, n77_ac2_Mp, n77_ai3_k12_7]
  push_cast
  rw [h1, h2, h28]
  push_cast at hs
  rw [hs]
  have e2 : ((-1 : ℂ)) ^ ((i : ℕ) + 1 + ((k : ℕ) + 1)) = (-1) ^ ((i : ℕ) + k + 2) := by
    congr 1; ring
  rw [e2]
  set A := cexp (θ * I)
  set B := cexp (-θ * I)
  set S : ℂ := (-1) ^ ((i : ℕ) + k + 2)
  field_simp
  linear_combination (S * (B - A)) * I_sq

/-- **The finite Fourier identity**:
`Σ_{j<14, l<2} X_i(j, l)·e(B((j′/14, l′/2), (j/14, l/2))) = −i√28·Σ_k M^{(7)}_{ik}X_k(j′, l′)`. -/
lemma n77_ai3_gauss (i : Fin ((7 - 1) / 2)) (j' : Fin 14) (l' : Fin 2) :
    ∑ j : Fin 14, ∑ l : Fin 2, n77_ai3_X i ((j : ℕ), (l : ℕ)) *
        cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_a j' l') (n77_ai3_a j l)) =
      -I * ((√28 : ℝ) : ℂ) * ∑ k : Fin ((7 - 1) / 2),
        n77_ac2_MpMat 7 i k * n77_ai3_X k ((j' : ℕ), (l' : ℕ)) := by
  simp only [n77_ai3_eB]
  have hz := n77_ai3_zeta_id i j' l'
  rw [Fintype.sum_prod_type] at hz
  simp only [n77_ai3_X]
  rw [hz, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, n77_ai3_M]
  push_cast
  ring

/-! ### The S-law -/

/-- **The S-law of `Φ`**: `Φ(−1/τ) = iτ·M^{(7)}Φ(τ)`. -/
theorem n77_ai3_Phi_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ai3_Phi (-1 / τ) = (I * τ) • (n77_ac2_MpMat 7).mulVec (n77_ai3_Phi τ) := by
  have hS : ∀ j l : ℕ, n77_ai3_Th (n77_ai3_a j l) 0 (-1 / τ) =
      -τ / ((√((14 : ℕ) * (2 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ j' : Fin 14, ∑ l' : Fin 2,
        cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_a j' l') (n77_ai3_a j l)) *
          n77_ai3_Th (n77_ai3_a j' l') 0 τ := by
    intro j l
    rw [n77_ai3_Th, thetaHat_S 14 2 n77_ai3_cone1 n77_ai3_cone2 _ _ τ hτ]
    have hB : Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_a j l) 0 = 0 := by simp [Bf]
    rw [hB]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero, zero_add]
    congr 1
    refine sum_congr rfl fun j' _ ↦ sum_congr rfl fun l' _ ↦ ?_
    have := thetaHat_add_dual (N1 := ((14 : ℕ) : ℝ)) (N2 := ((2 : ℕ) : ℝ)) (by norm_num)
      (by norm_num) n77_ai3_c1 n77_ai3_c2 (n77_ai3_a j' l') 0 ((j : ℤ), (l : ℤ)) τ
    simp only [zero_add, Int.cast_natCast] at this
    simp only [n77_ai3_Th, n77_ai3_a] at this ⊢
    rw [this]
  have hsq : ((√((14 : ℕ) * (2 : ℕ) : ℝ) : ℝ) : ℂ) = ((√28 : ℝ) : ℂ) := by norm_num
  have hs0 : ((√28 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √28 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  funext i
  simp only [n77_ai3_Phi, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, hS, hsq]
  have hL : ∀ F : Fin 14 → Fin 2 → Fin 14 → Fin 2 → ℂ,
      ∑ j, ∑ l, ∑ j', ∑ l', F j l j' l' = ∑ j', ∑ l', ∑ j, ∑ l, F j l j' l' := by
    intro F
    calc _ = ∑ j, ∑ j', ∑ l, ∑ l', F j l j' l' := sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j', ∑ j, ∑ l, ∑ l', F j l j' l' := Finset.sum_comm
      _ = ∑ j', ∑ j, ∑ l', ∑ l, F j l j' l' :=
          sum_congr rfl fun j' _ ↦ sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := sum_congr rfl fun j' _ ↦ Finset.sum_comm
  have hL3 : ∀ F : Fin 14 → Fin 2 → Fin ((7 - 1) / 2) → ℂ,
      ∑ j, ∑ l, ∑ k, F j l k = ∑ k, ∑ j, ∑ l, F j l k := by
    intro F
    calc _ = ∑ j, ∑ k, ∑ l, F j l k := sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc _ = -τ / ((√28 : ℝ) : ℂ) * ∑ j' : Fin 14, ∑ l' : Fin 2,
        (∑ j : Fin 14, ∑ l : Fin 2, n77_ai3_X i ((j : ℕ), (l : ℕ)) *
          cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_a j' l')
            (n77_ai3_a j l))) * n77_ai3_Th (n77_ai3_a j' l') 0 τ := by
        simp only [mul_sum, sum_mul]
        rw [hL]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
          sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        simp only [n77_ai3_gauss, mul_sum, sum_mul]
        rw [hL3]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
        field_simp

end MockTheta.N77
