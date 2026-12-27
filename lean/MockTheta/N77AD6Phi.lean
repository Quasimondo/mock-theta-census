module

public import MockTheta.N77AD3P409
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): a 24-dimensional `S`, `T`-closed family containing `D̂`

For integers `A, B, C, D` and `σ ∈ ℍ` put `a = A/3`, `b = B/3`, `c = C/2`, `d = D/2` and
`Φ_{A,B,C,D}(σ) = e^{−πi(a−c)²σ}·μ̂(aσ + b, cσ + d; σ)` (Zwegers' completed `μ̂`).

* `n77_ad6_Phi_S`: `Φ_{A,B,C,D}(−1/σ) = −(−iσ)^{1/2}e^{2πi(a−c)(b−d)}Φ_{B,−A,D,−C}(σ)`;
* `n77_ad6_Phi_T`: `Φ_{A,B,C,D}(σ + 1) = e^{−πi(a−c)² − πi/4}Φ_{A,A+B,C,C+D}(σ)`;
* `n77_ad6_Phi_shiftB`, `n77_ad6_Phi_shiftD`: `Φ_{A,B+3,C,D} = Φ_{A,B,C,D+2} = −Φ_{A,B,C,D}`;
* `n77_ad6_Phi_closed`: the 24 functions with `0 ≤ A, B < 3`, `0 ≤ C, D < 2`, `(A, B) ≠ 0`,
  `(C, D) ≠ 0` are permuted, up to explicit constants and the weight-`1/2` factor, by
  `S : σ ↦ −1/σ` and `T : σ ↦ σ + 1`; on indices `S`, `T` act by the matrices
  `(a, b) ↦ (a, b)(0 −1; 1 0)`, `(a, b) ↦ (a, b)(1 1; 0 1)` on both pairs, reduced mod `ℤ`;
* `n77_ad6_Dhat_Phi`: `D̂(τ) = 2i(Φ_{0,2,1,0}(2τ) − Φ_{0,1,1,0}(2τ))`.
-/

@[expose] public section

open Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch

/-- `Φ_{A,B,C,D}(σ) = e^{−πi(A/3−C/2)²σ}μ̂(Aσ/3 + B/3, Cσ/2 + D/2; σ)`. -/
def n77_ad6_Phi (A B C D : ℤ) (σ : ℂ) : ℂ :=
  cexp (-(π * I * ((A : ℂ) / 3 - C / 2) ^ 2 * σ)) *
    zwMuHat ((A : ℂ) / 3 * σ + B / 3) ((C : ℂ) / 2 * σ + D / 2) σ

/-- `rσ + s` is off the lattice `ℤ + σℤ` unless `r, s ∈ ℤ`. -/
lemma n77_ad6_zwOff_lin {σ : ℂ} (hσ : 0 < σ.im) (r s : ℝ)
    (h : ∀ m n : ℤ, s = m → r = n → False) : ZwOff σ ((r : ℂ) * σ + s) := by
  intro m n e
  have him := congrArg Complex.im e
  have hre := congrArg Complex.re e
  simp at him hre
  have hr : r = n := by
    rcases him with h1 | h1
    · exact h1
    · linarith
  rw [hr] at hre
  exact h m n (by linarith) hr

lemma n77_ad6_Phi_shiftB (A B C D : ℤ) (σ : ℂ) :
    n77_ad6_Phi A (B + 3) C D σ = -n77_ad6_Phi A B C D σ := by
  rw [n77_ad6_Phi, n77_ad6_Phi]
  push_cast
  rw [show ((A : ℂ) / 3 * σ + (B + 3) / 3) = ((A : ℂ) / 3 * σ + B / 3) + 1 by ring,
    zwMuHat_add_one]
  ring

lemma n77_ad6_Phi_shiftD (A B C D : ℤ) (σ : ℂ) :
    n77_ad6_Phi A B C (D + 2) σ = -n77_ad6_Phi A B C D σ := by
  rw [n77_ad6_Phi, n77_ad6_Phi]
  push_cast
  rw [show ((C : ℂ) / 2 * σ + (D + 2) / 2) = ((C : ℂ) / 2 * σ + D / 2) + 1 by ring,
    zwMuHat_add_one_right]
  ring

/-- `T`: `Φ_{A,B,C,D}(σ + 1) = e^{−πi(a−c)² − πi/4}Φ_{A,A+B,C,C+D}(σ)`. -/
theorem n77_ad6_Phi_T (A B C D : ℤ) (σ : ℂ) :
    n77_ad6_Phi A B C D (σ + 1) =
      cexp (-(π * I * ((A : ℂ) / 3 - C / 2) ^ 2) - π * I / 4) *
        n77_ad6_Phi A (A + B) C (C + D) σ := by
  rw [n77_ad6_Phi, n77_ad6_Phi]
  push_cast
  rw [show (A : ℂ) / 3 * (σ + 1) + B / 3 = (A : ℂ) / 3 * σ + (A + B) / 3 by ring,
    show (C : ℂ) / 2 * (σ + 1) + D / 2 = (C : ℂ) / 2 * σ + (C + D) / 2 by ring, zwMuHat_T]
  have e : cexp (-(π * I * ((A : ℂ) / 3 - C / 2) ^ 2 * (σ + 1))) * cexp (-(π * I / 4)) =
      cexp (-(π * I * ((A : ℂ) / 3 - C / 2) ^ 2) - π * I / 4) *
        cexp (-(π * I * ((A : ℂ) / 3 - C / 2) ^ 2 * σ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination zwMuHat ((A : ℂ) / 3 * σ + (A + B) / 3) ((C : ℂ) / 2 * σ + (C + D) / 2) σ * e

/-- `S`: `Φ_{A,B,C,D}(−1/σ) = −(−iσ)^{1/2}e^{2πi(a−c)(b−d)}Φ_{B,−A,D,−C}(σ)`, for `(A, B)`
and `(C, D)` with `Bσ/3 − A/3`, `Dσ/2 − C/2` off the lattice. -/
theorem n77_ad6_Phi_S {A B C D : ℤ} {σ : ℂ} (hσ : 0 < σ.im)
    (hu : ZwOff σ ((B : ℂ) / 3 * σ + (-A : ℤ) / 3))
    (hv : ZwOff σ ((D : ℂ) / 2 * σ + (-C : ℤ) / 2)) :
    n77_ad6_Phi A B C D (-1 / σ) = -(-I * σ) ^ (1 / 2 : ℂ) *
      cexp (2 * π * I * ((A : ℂ) / 3 - C / 2) * ((B : ℂ) / 3 - D / 2)) *
        n77_ad6_Phi B (-A) D (-C) σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hS := zwMuHat_S hσ hu hv
  rw [show ((B : ℂ) / 3 * σ + (-A : ℤ) / 3) / σ = (A : ℂ) / 3 * (-1 / σ) + B / 3 by
      push_cast; field_simp; ring,
    show ((D : ℂ) / 2 * σ + (-C : ℤ) / 2) / σ = (C : ℂ) / 2 * (-1 / σ) + D / 2 by
      push_cast; field_simp; ring] at hS
  rw [n77_ad6_Phi, n77_ad6_Phi, hS]
  have e : cexp (-(π * I * ((A : ℂ) / 3 - C / 2) ^ 2 * (-1 / σ))) *
      cexp (-(π * I * ((B : ℂ) / 3 * σ + (-A : ℤ) / 3 - ((D : ℂ) / 2 * σ + (-C : ℤ) / 2)) ^ 2 /
        σ)) = cexp (2 * π * I * ((A : ℂ) / 3 - C / 2) * ((B : ℂ) / 3 - D / 2)) *
      cexp (-(π * I * ((B : ℂ) / 3 - ((-C : ℤ) : ℂ) * 0 - D / 2) ^ 2 * σ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  push_cast at e ⊢
  simp only [mul_zero, sub_zero] at e
  linear_combination (-(-I * σ) ^ (1 / 2 : ℂ) *
    zwMuHat ((B : ℂ) / 3 * σ + -(A : ℂ) / 3) ((D : ℂ) / 2 * σ + -(C : ℂ) / 2) σ) * e

/-- The 24 indices: `0 ≤ A, B < 3`, `0 ≤ C, D < 2`, `(A, B) ≠ (0, 0)`, `(C, D) ≠ (0, 0)`. -/
def n77_ad6_Idx (p : ℤ × ℤ × ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ p.1 < 3 ∧ 0 ≤ p.2.1 ∧ p.2.1 < 3 ∧ 0 ≤ p.2.2.1 ∧ p.2.2.1 < 2 ∧
    0 ≤ p.2.2.2 ∧ p.2.2.2 < 2 ∧ (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ (p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0)

/-- `Φ_p` for an index quadruple. -/
def n77_ad6_PhiI (p : ℤ × ℤ × ℤ × ℤ) (σ : ℂ) : ℂ := n77_ad6_Phi p.1 p.2.1 p.2.2.1 p.2.2.2 σ

/-- The action of `S = (0 −1; 1 0)`: `(A, B, C, D) ↦ (B, −A mod 3, D, −C mod 2)`. -/
def n77_ad6_idxS (p : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (p.2.1, (-p.1) % 3, p.2.2.2, (-p.2.2.1) % 2)

/-- The action of `T = (1 1; 0 1)`: `(A, B, C, D) ↦ (A, A + B mod 3, C, C + D mod 2)`. -/
def n77_ad6_idxT (p : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (p.1, (p.1 + p.2.1) % 3, p.2.2.1, (p.2.2.1 + p.2.2.2) % 2)

/-- The constant of `S`: `−(−1)^{⌊−A/3⌋+⌊−C/2⌋}e^{2πi(a−c)(b−d)}`. -/
def n77_ad6_cS (p : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  -(-1) ^ ((-p.1) / 3 + (-p.2.2.1) / 2) *
    cexp (2 * π * I * ((p.1 : ℂ) / 3 - p.2.2.1 / 2) * ((p.2.1 : ℂ) / 3 - p.2.2.2 / 2))

/-- The constant of `T`: `(−1)^{⌊(A+B)/3⌋+⌊(C+D)/2⌋}e^{−πi(a−c)² − πi/4}`. -/
def n77_ad6_cT (p : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  (-1) ^ ((p.1 + p.2.1) / 3 + (p.2.2.1 + p.2.2.2) / 2) *
    cexp (-(π * I * ((p.1 : ℂ) / 3 - p.2.2.1 / 2) ^ 2) - π * I / 4)

/-- Reduction of the second and fourth index: `Φ_{A,B+3k,C,D+2l} = (−1)^{k+l}Φ_{A,B,C,D}`. -/
lemma n77_ad6_Phi_shift (A B C D : ℤ) (k l : ℕ) (σ : ℂ) :
    n77_ad6_Phi A (B + 3 * k) C (D + 2 * l) σ = (-1) ^ (k + l) * n77_ad6_Phi A B C D σ := by
  induction k with
  | zero =>
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show D + 2 * ((l + 1 : ℕ) : ℤ) = D + 2 * l + 2 by push_cast; ring,
        n77_ad6_Phi_shiftD, ih]
      ring
  | succ k ih =>
    rw [show B + 3 * ((k + 1 : ℕ) : ℤ) = B + 3 * k + 3 by push_cast; ring,
      n77_ad6_Phi_shiftB, ih]
    ring

/-- `Φ_{A,B,C,D} = (−1)^{⌊B/3⌋+⌊D/2⌋}Φ_{A,B mod 3,C,D mod 2}` for `B, D ≥ −3`. -/
lemma n77_ad6_Phi_reduce (A B C D : ℤ) (hB : -3 ≤ B) (hD : -2 ≤ D) (σ : ℂ) :
    n77_ad6_Phi A B C D σ = (-1) ^ (B / 3 + D / 2) * n77_ad6_Phi A (B % 3) C (D % 2) σ := by
  have hb0 : -1 ≤ B / 3 := by omega
  have hd0 : -1 ≤ D / 2 := by omega
  -- write `B % 3 = B + 3k`, `D % 2 = D + 2l` with `k, l ∈ ℕ` after a shift by one period
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = B / 3 + 1 := ⟨(B / 3 + 1).toNat, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = D / 2 + 1 := ⟨(D / 2 + 1).toNat, by omega⟩
  have h1 := n77_ad6_Phi_shift A (B % 3 - 3) C (D % 2 - 2) k l σ
  rw [show B % 3 - 3 + 3 * (k : ℤ) = B by omega, show D % 2 - 2 + 2 * (l : ℤ) = D by omega] at h1
  have h2 := n77_ad6_Phi_shift A (B % 3 - 3) C (D % 2 - 2) 1 1 σ
  push_cast at h2
  rw [show B % 3 - 3 + 3 = B % 3 by ring, show D % 2 - 2 + 2 = D % 2 by ring] at h2
  have hz : ((-1 : ℂ) ^ (B / 3 + D / 2)) = (-1) ^ (k + l) := by
    rw [← zpow_natCast]
    have : ((k + l : ℕ) : ℤ) = B / 3 + D / 2 + 2 := by push_cast; omega
    rw [this, zpow_add₀ (by norm_num) (B / 3 + D / 2) 2]
    norm_num
  rw [h1, h2, hz]
  norm_num

lemma n77_ad6_zwOff_idx {σ : ℂ} (hσ : 0 < σ.im) {K X Y : ℤ} (hK : 2 ≤ K)
    (hX : 0 ≤ X ∧ X < K) (hY : 0 ≤ Y ∧ Y < K) (h : X ≠ 0 ∨ Y ≠ 0) :
    ZwOff σ ((X : ℂ) / K * σ + (-Y : ℤ) / K) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have := n77_ad6_zwOff_lin hσ ((X : ℝ) / K) (((-Y : ℤ) : ℝ) / K) (fun m n hm hn ↦ by
    rw [div_eq_iff hK0] at hm hn
    have hm' : (-Y : ℤ) = m * K := by exact_mod_cast hm
    have hn' : X = n * K := by exact_mod_cast hn
    rcases h with h | h
    · have : n = 0 := by
        rcases lt_trichotomy n 0 with h1 | h1 | h1
        · nlinarith
        · exact h1
        · nlinarith
      subst this; omega
    · have : m = 0 := by
        rcases lt_trichotomy m 0 with h1 | h1 | h1
        · nlinarith
        · exact h1
        · nlinarith
      subst this; omega)
  push_cast at this ⊢
  exact this

/-- **Closure**: the 24 functions `Φ_p` are permuted by `S` and `T` up to explicit constants
and the weight-`1/2` factor `(−iσ)^{1/2}`. -/
theorem n77_ad6_Phi_closed {p : ℤ × ℤ × ℤ × ℤ} (hp : n77_ad6_Idx p) {σ : ℂ} (hσ : 0 < σ.im) :
    n77_ad6_Idx (n77_ad6_idxS p) ∧ n77_ad6_Idx (n77_ad6_idxT p) ∧
    n77_ad6_PhiI p (-1 / σ) =
      n77_ad6_cS p * (-I * σ) ^ (1 / 2 : ℂ) * n77_ad6_PhiI (n77_ad6_idxS p) σ ∧
    n77_ad6_PhiI p (σ + 1) = n77_ad6_cT p * n77_ad6_PhiI (n77_ad6_idxT p) σ := by
  obtain ⟨A, B, C, D⟩ := p
  simp only [n77_ad6_Idx] at hp
  obtain ⟨hA0, hA3, hB0, hB3, hC0, hC2, hD0, hD2, hAB, hCD⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [n77_ad6_Idx, n77_ad6_idxS]; omega
  · simp only [n77_ad6_Idx, n77_ad6_idxT]; omega
  · simp only [n77_ad6_PhiI, n77_ad6_idxS, n77_ad6_cS]
    have hu := n77_ad6_zwOff_idx hσ (K := 3) (by norm_num) ⟨hB0, hB3⟩ ⟨hA0, hA3⟩ hAB.symm
    have hv := n77_ad6_zwOff_idx hσ (K := 2) (by norm_num) ⟨hD0, hD2⟩ ⟨hC0, hC2⟩ hCD.symm
    push_cast at hu hv
    rw [n77_ad6_Phi_S hσ (by push_cast; exact hu) (by push_cast; exact hv),
      n77_ad6_Phi_reduce B (-A) D (-C) (by omega) (by omega)]
    ring
  · simp only [n77_ad6_PhiI, n77_ad6_idxT, n77_ad6_cT]
    rw [n77_ad6_Phi_T, n77_ad6_Phi_reduce A (A + B) C (C + D) (by omega) (by omega)]
    ring

/-- `D̂(τ) = 2i(Φ_{0,2,1,0}(2τ) − Φ_{0,1,1,0}(2τ))`. -/
theorem n77_ad6_Dhat_Phi {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_Dhat τ = 2 * I * (n77_ad6_Phi 0 2 1 0 (2 * τ) - n77_ad6_Phi 0 1 1 0 (2 * τ)) := by
  rw [n77_ad3_Dhat_mu hτ, n77_ad6_Phi, n77_ad6_Phi]
  push_cast
  have e : cexp (-(π * I * (0 / 3 - 1 / 2) ^ 2 * (2 * τ))) = cexp (-(π * I * τ / 2)) := by
    congr 1; ring
  rw [e, show (0 : ℂ) / 3 * (2 * τ) + 2 / 3 = 2 / 3 by ring,
    show (0 : ℂ) / 3 * (2 * τ) + 1 / 3 = 1 / 3 by ring,
    show (1 : ℂ) / 2 * (2 * τ) + 0 / 2 = τ by ring]
  ring

end MockTheta.N77
