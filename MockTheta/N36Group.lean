module

public import MockTheta.N36Defs
public import QSeries.Indefinite.DeltaLevel
public import QSeries.Modular.ProjValenceSet
import Mathlib.Tactic

/-!
# The group-theoretic part of the valence step of v245 Theorem 265

`docs/addendum-v245.md` §3. Let `H = {γ ∈ SL₂(ℤ) : 40 ∣ c, d ≡ ±1 (mod 10)}`.

* `n36_lawH`: Möbius laws `F(γτ) = K_γ (Cτ + d)⁹ F(τ)` for the matrices of `n36_G`
  (`C > 0`, `40 ∣ C`, `160 ∣ b`, `d ≡ 1 (10)`) together with `F(τ + 1) = c F(τ)`, `c ≠ 0`,
  give such a law for every `γ ∈ H`. Translations move `b` into `160ℤ` (`160 ∣ d⁸ − 1`),
  `−γ` and `γ⁻¹` handle `d ≡ −1` and `C ≤ 0`.
* `n36_S`: the `320` matrices `ε·Tᵇ·D_k` (`ε = ±1`, `0 ≤ b < 40`, `k < 4`) with
  `D_k = (d_k, b_k; 40, d_k)`, `(b_k, d_k) = (0, 1), (3, 11), (11, 21), (24, 31)`; they lie in
  `H` (`n36_S_mem`) and are pairwise inequivalent modulo `Γ(40)` (`n36_S_inj`), so
  `n36_S.card = 320` (`n36_S_card`). Inequivalence: `(t₀₁, t₁₁) mod 40` determines the
  parameters, since `±d_k` are eight distinct units mod `40` with `d_k² = 1 + 40 b_k`.
-/

@[expose] public section

noncomputable section

open Complex QSeries.Indefinite QSeries.Modular CongruenceSubgroup

namespace MockTheta.N36

/-! ### Law extension -/

/-- The law `F((Aτ + B)/(Cτ + D)) = K (Cτ + D)⁹ F(τ)` on the upper half-plane. -/
def n36_L (F : ℂ → ℂ) (A B C D : ℤ) : Prop :=
  ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im → F ((A * τ + B) / (C * τ + D)) = K * (C * τ + D) ^ 9 * F τ

/-- The denominator `Cτ + D` of a determinant-one matrix does not vanish on `ℍ`. -/
lemma n36_den_ne {A B C D : ℤ} (hdet : A * D - B * C = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    (C : ℂ) * τ + D ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
  rcases mul_eq_zero.1 him with h1 | h1
  · have hC : C = 0 := by exact_mod_cast h1
    subst hC
    simp only [Int.cast_zero, zero_mul, zero_add, intCast_re, zero_re] at hre
    have hD : D = 0 := by exact_mod_cast hre
    subst hD; simp at hdet
  · linarith

/-- A determinant-one Möbius transformation preserves `ℍ`. -/
lemma n36_im_pos {A B C D : ℤ} (hdet : A * D - B * C = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((A * τ + B) / (C * τ + D)).im := by
  have hn : 0 < normSq ((C : ℂ) * τ + D) := normSq_pos.2 (n36_den_ne hdet hτ)
  have e : ((A * τ + B) / (C * τ + D)).im = τ.im / normSq ((C : ℂ) * τ + D) := by
    rw [Complex.div_im]
    have hd : ((A * D - B * C : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
    push_cast at hd
    simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
      add_zero]
    field_simp
    linear_combination hd
  rw [e]; positivity

/-- `F(τ + 1) = c F(τ)` with `c ≠ 0` gives `F(τ + n) = cⁿ F(τ)` for `n ∈ ℤ`. -/
lemma n36_shift {F : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = c * F τ) (n : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    F (τ + n) = c ^ n * F τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show τ + (n + 1) = (τ + n) + 1 by ring, hT _ (by simpa using hτ), ih,
      zpow_add_one₀ hc]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := hT (τ + (-(n : ℂ) - 1)) (by simpa using hτ)
    rw [show τ + (-(n : ℂ) - 1) + 1 = τ + -(n : ℂ) by ring, ih] at h
    rw [zpow_sub_one₀ hc]
    have h' : F (τ + (-(n : ℂ) - 1)) = c⁻¹ * (c ^ (-(n : ℤ)) * F τ) := by
      rw [h]; field_simp
    rw [h']; ring

/-- Translations: a law for `(A, B; C, D)` gives one for `(A + nC, B + nD; C, D)`. -/
lemma n36_L_shift {F : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = c * F τ) {A B C D : ℤ} (hdet : A * D - B * C = 1)
    (h : n36_L F A B C D) (n : ℤ) : n36_L F (A + n * C) (B + n * D) C D := by
  obtain ⟨K, hK⟩ := h
  refine ⟨c ^ n * K, fun τ hτ ↦ ?_⟩
  have hden := n36_den_ne hdet hτ
  have e : (((A + n * C : ℤ) : ℂ) * τ + ((B + n * D : ℤ) : ℂ)) / (C * τ + D) =
      (A * τ + B) / (C * τ + D) + n := by
    push_cast; field_simp; ring
  rw [e, n36_shift hc hT n _ (n36_im_pos hdet hτ), hK τ hτ]
  ring

/-- `L(A, B, C, D) ⇒ L(−A, −B, −C, −D)`. -/
lemma n36_L_neg {F : ℂ → ℂ} {A B C D : ℤ} (h : n36_L F A B C D) :
    n36_L F (-A) (-B) (-C) (-D) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨-K, fun τ hτ ↦ ?_⟩
  have e1 : ((-A : ℤ) : ℂ) * τ + ((-B : ℤ) : ℂ) = -(A * τ + B) := by push_cast; ring
  have e2 : ((-C : ℤ) : ℂ) * τ + ((-D : ℤ) : ℂ) = -(C * τ + D) := by push_cast; ring
  rw [e1, e2, neg_div_neg_eq, hK τ hτ]
  ring

/-- The algebra of the inverse matrix `(D, −B; −C, A)`. -/
lemma n36_inv_alg {A B C D z : ℂ} (hdc : A * D - B * C = 1) (hden : -C * z + A ≠ 0) :
    (A * ((D * z + -B) / (-C * z + A)) + B) / (C * ((D * z + -B) / (-C * z + A)) + D) = z ∧
      C * ((D * z + -B) / (-C * z + A)) + D = (-C * z + A)⁻¹ := by
  have h2 : C * ((D * z + -B) / (-C * z + A)) + D = (A * D - B * C) / (-C * z + A) := by
    rw [mul_div_assoc', div_add' _ _ _ hden]; congr 1; ring
  have hn : A * ((D * z + -B) / (-C * z + A)) + B = z * (A * D - B * C) / (-C * z + A) := by
    rw [mul_div_assoc', div_add' _ _ _ hden]; congr 1; ring
  rw [h2, hn, hdc]
  refine ⟨?_, one_div _⟩
  rw [mul_one, div_div_div_cancel_right₀ hden, div_one]

/-- Inverse matrices: `L(A, B, C, D) ⇒ L(D, −B, −C, A)` (`AD − BC = 1`). -/
lemma n36_L_inv {F : ℂ → ℂ} {A B C D : ℤ} (hdet : A * D - B * C = 1)
    (h : n36_L F A B C D) : n36_L F D (-B) (-C) A := by
  obtain ⟨K, hK⟩ := h
  have hdet' : D * A - (-B) * (-C) = 1 := by linear_combination hdet
  have hdc : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  have key : ∀ τ : ℂ, 0 < τ.im → F τ = K * ((-(C : ℂ)) * τ + A)⁻¹ ^ 9 *
      F ((D * τ + -(B : ℂ)) / (-(C : ℂ) * τ + A)) := by
    intro τ hτ
    have hden := n36_den_ne hdet' hτ
    have hw := n36_im_pos hdet' hτ
    push_cast at hden hw
    have hk := hK _ hw
    obtain ⟨e1, e2⟩ := n36_inv_alg hdc hden
    rw [e1, e2] at hk
    exact hk
  by_cases hK0 : K = 0
  · refine ⟨0, fun τ hτ ↦ ?_⟩
    have hw := n36_im_pos hdet' hτ
    push_cast at hw ⊢
    rw [key _ hw, hK0]; ring
  · refine ⟨K⁻¹, fun τ hτ ↦ ?_⟩
    have hden := n36_den_ne hdet' hτ
    push_cast at hden ⊢
    have hden2 : -(τ * C) + A ≠ 0 := fun h ↦ hden (by linear_combination h)
    rw [key τ hτ]
    field_simp

/-- `d ≡ 1 (mod 10)` implies `160 ∣ d⁸ − 1`. -/
lemma n36_D8 {D : ℤ} (h : 10 ∣ D - 1) : 160 ∣ D ^ 8 - 1 := by
  have h1 : D ≡ D % 160 [ZMOD 160] := (Int.mod_modEq D 160).symm
  have h2 := h1.pow 8
  have hr : ∀ r : Fin 160, ((r : ℕ) : ℤ) % 10 = 1 → (((r : ℕ) : ℤ) ^ 8) % 160 = 1 := by
    decide +kernel
  have h0 : 0 ≤ D % 160 := Int.emod_nonneg _ (by norm_num)
  have h3 : D % 160 < 160 := Int.emod_lt_of_pos _ (by norm_num)
  have h4 := hr ⟨(D % 160).toNat, by omega⟩ (by simp only [Int.toNat_of_nonneg h0]; omega)
  simp only [Int.toNat_of_nonneg h0] at h4
  have h5 : D ^ 8 % 160 = 1 := by rw [h2]; exact h4
  omega

/-- The laws of `n36_G` and the translation law give the law for `C > 0`, `40 ∣ C`,
`d ≡ 1 (mod 10)` and any `b`. -/
lemma n36_L_pos {F : ℂ → ℂ}
    (hG : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 9 * F τ)
    {c : ℂ} (hc : c ≠ 0) (hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = c * F τ)
    {A B C D : ℤ} (hdet : A * D - B * C = 1) (hC : 0 < C) (h40 : 40 ∣ C)
    (hD : 10 ∣ D - 1) : n36_L F A B C D := by
  set n := B * D ^ 7 with hn
  have hCt : ((C.toNat : ℕ) : ℤ) = C := Int.toNat_of_nonneg hC.le
  have hCC : ((C.toNat : ℕ) : ℂ) = (C : ℂ) := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hCt; push_cast at this; exact this
  have hdet1 : (A - n * C) * D - (B - n * D) * C = 1 := by linear_combination hdet
  have h160 : (160 : ℤ) ∣ B - n * D := by
    have := (n36_D8 hD).mul_left B
    have e : B - n * D = -(B * (D ^ 8 - 1)) := by rw [hn]; ring
    rw [e]; exact dvd_neg.2 this
  have hGm : n36_G (A - n * C) (B - n * D) D C.toNat :=
    ⟨by omega, by rw [hCt]; exact hdet1, by rw [hCt]; exact h40, h160, hD⟩
  obtain ⟨K, hK⟩ := hG _ _ _ _ hGm
  have h1 : n36_L F (A - n * C) (B - n * D) C D := ⟨K, fun τ hτ ↦ by
    have := hK τ hτ; rw [hCC] at this; exact this⟩
  have h2 := n36_L_shift hc hT hdet1 h1 n
  simpa using h2

/-- The law for `C > 0`, `40 ∣ C`, `d ≡ ±1 (mod 10)`. -/
lemma n36_L_posC {F : ℂ → ℂ}
    (hG : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 9 * F τ)
    {c : ℂ} (hc : c ≠ 0) (hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = c * F τ)
    {A B C D : ℤ} (hdet : A * D - B * C = 1) (hC : 0 < C) (h40 : 40 ∣ C)
    (hD : 10 ∣ D - 1 ∨ 10 ∣ D + 1) : n36_L F A B C D := by
  rcases hD with hD | hD
  · exact n36_L_pos hG hc hT hdet hC h40 hD
  · have hA : (10 : ℤ) ∣ A + 1 := by
      have h1 : (10 : ℤ) ∣ A * D - 1 := by
        rw [show A * D - 1 = B * C by linear_combination hdet]
        exact (dvd_trans (by norm_num) h40).mul_left B
      have h2 : (10 : ℤ) ∣ A * (D + 1) := hD.mul_left A
      have h3 := dvd_sub h2 h1
      rwa [show A * (D + 1) - (A * D - 1) = A + 1 by ring] at h3
    have h1 : n36_L F (-D) B C (-A) :=
      n36_L_pos hG hc hT (by linear_combination hdet) hC h40 (by omega)
    have h2 := n36_L_neg (n36_L_inv (by linear_combination hdet) h1)
    simpa using h2

/-- The law for every determinant-one `(A, B; C, D)` with `40 ∣ C`, `D ≡ ±1 (mod 10)`. -/
lemma n36_L_all {F : ℂ → ℂ}
    (hG : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 9 * F τ)
    {c : ℂ} (hc : c ≠ 0) (hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = c * F τ)
    {A B C D : ℤ} (hdet : A * D - B * C = 1) (h40 : 40 ∣ C)
    (hD : 10 ∣ D - 1 ∨ 10 ∣ D + 1) : n36_L F A B C D := by
  rcases lt_trichotomy C 0 with hneg | hzero | hpos
  · have h := n36_L_posC hG hc hT (A := -A) (B := -B) (C := -C) (D := -D)
      (by linear_combination hdet) (by omega) (dvd_neg.2 h40) (by omega)
    simpa using n36_L_neg h
  · subst hzero
    have hid : n36_L F 1 0 0 1 := ⟨1, fun τ _ ↦ by simp⟩
    have hAD : A * D = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hAD with hA | hA
    · have hD1 : D = 1 := by rw [hA, one_mul] at hAD; exact hAD
      subst hA hD1
      simpa using n36_L_shift hc hT (by norm_num) hid B
    · have hD1 : D = -1 := by rw [hA] at hAD; linarith
      subst hA hD1
      simpa using n36_L_neg (n36_L_shift hc hT (by norm_num) hid (-B))
  · exact n36_L_posC hG hc hT hdet hpos h40 hD

/-- **Law extension to `H`.** Laws of weight `9` for the matrices of `n36_G` and
`F(τ + 1) = c F(τ)` (`c ≠ 0`) give `F(γτ) = K_γ (cτ + d)⁹ F(τ)` for all `γ ∈ SL₂(ℤ)` with
`40 ∣ c`, `d ≡ ±1 (mod 10)`. -/
theorem n36_lawH {F : ℂ → ℂ}
    (hG : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 9 * F τ)
    {c : ℂ} (hc : c ≠ 0) (hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = c * F τ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : 40 ∣ γ 1 0)
    (hd : 10 ∣ γ 1 1 - 1 ∨ 10 ∣ γ 1 1 + 1) :
    ∃ K : ℂ, ∀ τ : UpperHalfPlane, F ((γ • τ : UpperHalfPlane) : ℂ) =
      K * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 9 * F τ := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  obtain ⟨K, hK⟩ := n36_L_all hG hc hT hdet hγ hd
  refine ⟨K, fun τ ↦ ?_⟩
  rw [coe_smul_int]
  exact hK τ τ.im_pos

/-! ### `320` matrices of `H` pairwise inequivalent modulo `Γ(40)` -/

/-- The signs `ε = ±1`. -/
def n36_sg : Fin 2 → ℤ := ![1, -1]

/-- `d_k = 1, 11, 21, 31` (also the upper left entry of `D_k`). -/
def n36_dk : Fin 4 → ℤ := ![1, 11, 21, 31]

/-- `b_k = 0, 3, 11, 24`, so that `d_k² − 40 b_k = 1`. -/
def n36_bk : Fin 4 → ℤ := ![0, 3, 11, 24]

/-- The entries of `ε·Tᵇ·D_k = ε·(d_k + 40b, b_k + b d_k; 40, d_k)` as an integer matrix. -/
def n36_M (p : Fin 2 × Fin 4 × Fin 40) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![n36_sg p.1 * (n36_dk p.2.1 + 40 * (p.2.2 : ℕ)),
     n36_sg p.1 * (n36_bk p.2.1 + (p.2.2 : ℕ) * n36_dk p.2.1);
     n36_sg p.1 * 40, n36_sg p.1 * n36_dk p.2.1]

/-- `ε·Tᵇ·D_k` has determinant one. -/
lemma n36_M_det (p : Fin 2 × Fin 4 × Fin 40) : (n36_M p).det = 1 := by
  have h1 : ∀ i : Fin 2, n36_sg i * n36_sg i = 1 := by decide
  have h2 : ∀ k : Fin 4, n36_dk k * n36_dk k - 40 * n36_bk k = 1 := by decide
  rw [n36_M, Matrix.det_fin_two_of]
  linear_combination (n36_dk p.2.1 * n36_dk p.2.1 - 40 * n36_bk p.2.1) * h1 p.1 + h2 p.2.1

/-- `ε·Tᵇ·D_k` as an element of `SL₂(ℤ)`. -/
def n36_mat (p : Fin 2 × Fin 4 × Fin 40) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨n36_M p, n36_M_det p⟩

/-- The set of the `320` matrices `ε·Tᵇ·D_k`. -/
def n36_S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (Finset.univ : Finset (Fin 2 × Fin 4 × Fin 40)).image n36_mat

/-- The entry `(0, 1)` of `ε·Tᵇ·D_k`. -/
lemma n36_mat_01 (p : Fin 2 × Fin 4 × Fin 40) :
    n36_mat p 0 1 = n36_sg p.1 * (n36_bk p.2.1 + (p.2.2 : ℕ) * n36_dk p.2.1) := rfl

/-- The entry `(1, 0)` of `ε·Tᵇ·D_k`. -/
lemma n36_mat_10 (p : Fin 2 × Fin 4 × Fin 40) : n36_mat p 1 0 = n36_sg p.1 * 40 := rfl

/-- The entry `(1, 1)` of `ε·Tᵇ·D_k`. -/
lemma n36_mat_11 (p : Fin 2 × Fin 4 × Fin 40) :
    n36_mat p 1 1 = n36_sg p.1 * n36_dk p.2.1 := rfl

/-- The entries `(0, 1)`, `(1, 1)` modulo `40` determine the parameters. -/
lemma n36_param_eq (p q : Fin 2 × Fin 4 × Fin 40) (h01 : 40 ∣ n36_mat q 0 1 - n36_mat p 0 1)
    (h11 : 40 ∣ n36_mat q 1 1 - n36_mat p 1 1) : p = q := by
  obtain ⟨i, k, b⟩ := p
  obtain ⟨i', k', b'⟩ := q
  rw [n36_mat_11, n36_mat_11] at h11
  rw [n36_mat_01, n36_mat_01] at h01
  simp only at h11 h01
  have hik : ∀ (i i' : Fin 2) (k k' : Fin 4),
      (40 : ℤ) ∣ n36_sg i' * n36_dk k' - n36_sg i * n36_dk k → i = i' ∧ k = k' := by
    decide
  obtain ⟨rfl, rfl⟩ := hik i i' k k' h11
  have hu : ∀ (i : Fin 2) (k : Fin 4),
      (n36_sg i * n36_dk k) * (n36_sg i * n36_dk k) = 1 + 40 * n36_bk k := by decide
  set u := n36_sg i * n36_dk k with hu_def
  set x : ℤ := ((b' : ℕ) : ℤ) - ((b : ℕ) : ℤ) with hx
  have h1 : (40 : ℤ) ∣ u * x := by
    rw [show u * x = n36_sg i * (n36_bk k + ((b' : ℕ) : ℤ) * n36_dk k) -
      n36_sg i * (n36_bk k + ((b : ℕ) : ℤ) * n36_dk k) by rw [hu_def, hx]; ring]
    exact h01
  have h2 : (40 : ℤ) ∣ x := by
    have h3 := h1.mul_left u
    rw [← mul_assoc, hu i k] at h3
    have h4 : (40 : ℤ) ∣ 40 * n36_bk k * x := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h5 := dvd_sub h3 h4
    rwa [show (1 + 40 * n36_bk k) * x - 40 * n36_bk k * x = x by ring] at h5
  have hb : b = b' := by
    have := b.isLt; have := b'.isLt
    apply Fin.ext; omega
  rw [hb]

/-- `ε·Tᵇ·D_k` determines its parameters. -/
lemma n36_mat_injective : Function.Injective n36_mat := by
  intro p q h
  refine n36_param_eq p q ?_ ?_ <;> rw [h] <;> simp

/-- **`|S| = 320`.** -/
theorem n36_S_card : n36_S.card = 320 := by
  rw [n36_S, Finset.card_image_of_injective _ n36_mat_injective]
  simp

/-- **`S ⊆ H`**: `40 ∣ c` and `d ≡ ±1 (mod 10)`. -/
theorem n36_S_mem : ∀ s ∈ n36_S, 40 ∣ s 1 0 ∧ (10 ∣ s 1 1 - 1 ∨ 10 ∣ s 1 1 + 1) := by
  intro s hs
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
  rw [n36_mat_10, n36_mat_11]
  refine ⟨dvd_mul_left _ _, ?_⟩
  have : ∀ (i : Fin 2) (k : Fin 4), (10 : ℤ) ∣ n36_sg i * n36_dk k - 1 ∨
      (10 : ℤ) ∣ n36_sg i * n36_dk k + 1 := by decide
  exact this p.1 p.2.1

/-- `s⁻¹ t ∈ Γ(40)` gives `t ≡ s` modulo `40` in the second column. -/
lemma n36_gamma40_col {s t : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : s⁻¹ * t ∈ CongruenceSubgroup.Gamma 40) :
    40 ∣ t 0 1 - s 0 1 ∧ 40 ∣ t 1 1 - s 1 1 := by
  obtain ⟨-, h01, -, h11⟩ := Gamma_mem.1 h
  set g := s⁻¹ * t with hg
  have hst : t = s * g := by rw [hg, mul_inv_cancel_left]
  have d01 : (40 : ℤ) ∣ g 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h01
  have d11 : (40 : ℤ) ∣ g 1 1 - 1 := by
    have : ((g 1 1 : ℤ) : ZMod 40) = ((1 : ℤ) : ZMod 40) := by simpa using h11
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    have := this; omega
  have e : ∀ j : Fin 2, t j 1 = s j 0 * g 0 1 + s j 1 * g 1 1 := by
    intro j
    rw [hst, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have key : ∀ j : Fin 2, (40 : ℤ) ∣ t j 1 - s j 1 := by
    intro j
    rw [e j, show s j 0 * g 0 1 + s j 1 * g 1 1 - s j 1 = s j 0 * g 0 1 + s j 1 * (g 1 1 - 1)
      by ring]
    exact dvd_add (d01.mul_left _) (d11.mul_left _)
  exact ⟨key 0, key 1⟩

/-- **Inequivalence modulo `Γ(40)`**: distinct elements of `S` are incongruent. -/
theorem n36_S_inj : ∀ s ∈ n36_S, ∀ t ∈ n36_S,
    s⁻¹ * t ∈ CongruenceSubgroup.Gamma 40 → s = t := by
  intro s hs t ht h
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2⟩ := n36_gamma40_col h
  rw [n36_param_eq p q h1 h2]

end MockTheta.N36
