module

public import MockTheta.T325
import Mathlib.Tactic

/-!
# v237 Lemma P316: the transfer matrix at `x = ζ⁻¹` and `S′_{m−1}(1; ζ)`

`S_k(x; q)`, `T_k(x; q)` are Schur's polynomials of v234 Lemma P309 (`Z2.zf_S`, `Z2.zf_T`), and
`N(x; ζ) = (S_m T_m; S_{m−1} T_{m−1})` (`T3.t3_N`). For `m` odd, `5 ∣ m`, `gcd(h, m) = 1`,
`h ≡ ±1 (mod 5)`, `ζ = e(h/m)`:

(a) `N(ζ⁻¹; ζ) = M_m(1)⁻¹ N(1; ζ) M_m(1) = (−1/φ 0; ζ√5 φ)`, `M_m(1) = (1 ζ⁻¹; 1 0)`;
(b) `ζ⁻¹ S′_m(ζ⁻¹; ζ) + m/√5 = S′_{m−1}(1; ζ) = (1/φ) Σ_{j≤m−2} (−1)^j ζ^{−j(j+1)/2} S_j S_{j+1}`;
(c) the derivative of the amplitude `A(h/m; z)` at `z = ζ` and its modulus;
(d) for `m = 5`: `S₄(x; ζ) = 1 − x(1 + ζ⁴) + x²ζ⁴`, `S′₄(1; ζ) = ζ⁻¹ − 1`,
`|S′₄(1; ζ)| = 2 sin(π/5)`.

The derivatives are `deriv` in `x` over `ℂ`; they are computed by the differentiated recurrence
(`t4_dP`). The sum formula in (b) is proved by variation of constants for the inhomogeneous
recurrence of `S′_k(1)` (in place of the matrix product formula for `N′(1)` in v237).
-/

@[expose] public section

open Finset Complex ComplexConjugate

noncomputable section

namespace MockTheta.T4

open MockTheta.Z2 MockTheta.T3

/-! ## Derivatives in `x` -/

/-- `∂ₓ zf_P`: `0, 0`, and `D_{n+2} = D_{n+1} + q^n (P_n + x D_n)`. -/
def t4_dP (q x a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | n + 2 => t4_dP q x a b (n + 1) + q ^ n * (zf_P q x a b n + x * t4_dP q x a b n)

lemma t4_hasDerivAt_P (q a b x : ℂ) (n : ℕ) :
    HasDerivAt (fun y ↦ zf_P q y a b n) (t4_dP q x a b n) x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simpa [zf_P, t4_dP] using hasDerivAt_const x a
    · simpa [zf_P, t4_dP] using hasDerivAt_const x b
    · have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have := h1.add ((((hasDerivAt_id x).mul_const (q ^ n)).mul h0))
      convert this using 1
      · funext y; simp only [zf_P, id, Pi.add_apply, Pi.mul_apply]
      · simp only [t4_dP, id]; ring

lemma t4_deriv_S (q x : ℂ) (k : ℕ) :
    deriv (fun y ↦ zf_S q y k) x = t4_dP q x 0 1 (k + 1) :=
  (t4_hasDerivAt_P q 0 1 x (k + 1)).deriv

lemma t4_deriv_T (q x : ℂ) (k : ℕ) :
    deriv (fun y ↦ zf_T q y k) x = t4_dP q x 1 0 (k + 1) :=
  (t4_hasDerivAt_P q 1 0 x (k + 1)).deriv

/-! ## Variation of constants at `x = 1` -/

/-- `S′_n(1; q) = Σ_{j<n} (−1)^j q^{−j(j+1)/2} S_j (S_n T_{j+1} − T_n S_{j+1})` (at `x = 1`). -/
lemma t4_vc {q : ℂ} (hq : q ≠ 0) (n : ℕ) :
    t4_dP q 1 0 1 (n + 1) = ∑ j ∈ range n, (-1) ^ j * q ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)) *
      zf_P q 1 0 1 (j + 1) *
        (zf_P q 1 0 1 (n + 1) * zf_P q 1 1 0 (j + 2) -
          zf_P q 1 1 0 (n + 1) * zf_P q 1 0 1 (j + 2)) := by
  set c : ℕ → ℂ := fun j ↦ (-1) ^ j * q ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)) with hc
  set S : ℕ → ℂ := fun j ↦ zf_P q 1 0 1 (j + 1)
  set T : ℕ → ℂ := fun j ↦ zf_P q 1 1 0 (j + 1)
  set A : ℕ → ℂ := fun n ↦ ∑ j ∈ range n, c j * S j * T (j + 1)
  set B : ℕ → ℂ := fun n ↦ ∑ j ∈ range n, c j * S j * S (j + 1)
  have hF : ∀ n, ∑ j ∈ range n, c j * zf_P q 1 0 1 (j + 1) *
      (zf_P q 1 0 1 (n + 1) * zf_P q 1 1 0 (j + 2) - zf_P q 1 1 0 (n + 1) * zf_P q 1 0 1 (j + 2)) =
      S n * A n - T n * B n := by
    intro n
    simp only [A, B, S, T, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have key : ∀ n, c n * ((-1) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1) / 2)) = q ^ (n + 1) := by
    intro n
    have e : (n + 2) * (n + 2 - 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show n + 2 - 1 = n + 1 by omega, show (n + 2) * (n + 1) = (n + 1 + 1) * (n + 1) by ring,
        zf_tri (n + 1), show n + 1 - 1 = n by omega, mul_comm (n + 1) n]
    simp only [c, e, pow_add, zpow_neg, zpow_natCast]
    field_simp
    simp [neg_one_pow_eq_or ℂ n]
  suffices h : ∀ n, t4_dP q 1 0 1 (n + 1) = S n * A n - T n * B n by
    rw [h n]; exact (hF n).symm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [t4_dP, A, B]
    · simp [t4_dP, A, B, S, T, zf_P]
    · have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hA : A (n + 2) = A n + c n * S n * T (n + 1) + c (n + 1) * S (n + 1) * T (n + 2) := by
        simp only [A, sum_range_succ]
      have hB : B (n + 2) = B n + c n * S n * S (n + 1) + c (n + 1) * S (n + 1) * S (n + 2) := by
        simp only [B, sum_range_succ]
      have hA1 : A (n + 1) = A n + c n * S n * T (n + 1) := by simp only [A, sum_range_succ]
      have hB1 : B (n + 1) = B n + c n * S n * S (n + 1) := by simp only [B, sum_range_succ]
      have hS : S (n + 2) = S (n + 1) + q ^ (n + 1) * S n := by
        simp only [S, zf_P]; ring
      have hT : T (n + 2) = T (n + 1) + q ^ (n + 1) * T n := by
        simp only [T, zf_P]; ring
      have hdet := zf_det q 1 (n + 2)
      have hd : S (n + 2) * T (n + 1) - S (n + 1) * T (n + 2) =
          (-1) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1) / 2) := by
        simpa [S, T] using hdet
      have hrec : t4_dP q 1 0 1 (n + 2 + 1) =
          t4_dP q 1 0 1 (n + 1 + 1) + q ^ (n + 1) * (S n + t4_dP q 1 0 1 (n + 1)) := by
        simp only [t4_dP, S, one_mul]
      rw [hrec, h1, h0, hA, hB, hA1, hB1]
      linear_combination (-A n) * hS + B n * hT - c n * S n * hd - S n * key n

/-! ## (a): the transfer matrix at `x = ζ⁻¹` -/

/-- The golden ratio `φ = (1 + √5)/2`. -/
def t4_φ : ℝ := (1 + √5) / 2

lemma t4_φ_pos : 0 < t4_φ := by unfold t4_φ; positivity

lemma t4_wφ_eq : (zf_wφ : ℂ) = (t4_φ : ℂ)⁻¹ := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : zf_wφ = t4_φ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [zf_wφ, t4_φ]; linear_combination h5 / 4
  rw [this]; push_cast; rfl

lemma t4_φ_add : (t4_φ : ℂ) + (t4_φ : ℂ)⁻¹ = √5 := by
  rw [← t4_wφ_eq, zf_wφ, t4_φ]; push_cast; ring

lemma t4_φ_ne : (t4_φ : ℂ) ≠ 0 := by exact_mod_cast t4_φ_pos.ne'

lemma t4_sqrt5_ne : ((√5 : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < √5 := by positivity
  exact_mod_cast this.ne'

section Root

variable {m h : ℕ} {ζ : ℂ}

lemma t4_prim (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) : IsPrimitiveRoot ζ m :=
  hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop

/-- The values at `x = 1`: `S_m = φ`, `T_m = 0`, `S_{m−1} = 0`, `T_{m−1} = −1/φ`. -/
lemma t4_vals (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) :
    zf_S ζ 1 m = t4_φ ∧ zf_T ζ 1 m = 0 ∧ zf_S ζ 1 (m - 1) = 0 ∧
      zf_T ζ 1 (m - 1) = -(t4_φ : ℂ)⁻¹ := by
  have hζ := t4_prim hodd hcop hζd
  have hw : (0 : ℝ) ≤ zf_wφ := zf_wφ_pos.le
  set y : ℝ := zf_wφ ^ ((m : ℝ)⁻¹)
  have hy0 : 0 < y := Real.rpow_pos_of_pos zf_wφ_pos _
  have hy : y ^ m = zf_wφ := Real.rpow_inv_natCast_pow hw hodd.pos.ne'
  obtain ⟨hT, hS⟩ := zf_cor99_c3 hodd hcop hζd hy0 hy h5
  have h3 := (zf_cor99_vals hodd hcop hζd).2.2.1 h5 hh
  have hwne : (zf_wφ : ℂ) ≠ 0 := by exact_mod_cast zf_wφ_pos.ne'
  have hSm : zf_S ζ 1 m = t4_φ := by
    have : (zf_wφ : ℂ) + zf_S ζ 1 m = √5 := mul_left_cancel₀ hwne (by rw [h3]; ring)
    have e := t4_φ_add
    rw [← t4_wφ_eq] at e
    linear_combination this - e
  refine ⟨hSm, hT, hS, ?_⟩
  have := zf_S_add_T hζ (by obtain ⟨d, rfl⟩ := hodd; omega) 1
  rw [hSm] at this
  have e := t4_φ_add
  have e2 : (t4_φ : ℂ) - (t4_φ : ℂ)⁻¹ = 1 := by
    rw [← t4_wφ_eq, zf_wφ, t4_φ]; push_cast; ring
  linear_combination this - e2

/-- `M_m(1) = (1 ζ^{m−1}; 1 0) = (1 ζ⁻¹; 1 0)`. -/
def t4_M (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, ζ⁻¹; 1, 0]

lemma t4_M_inv (hζ0 : ζ ≠ 0) : (t4_M ζ)⁻¹ = !![0, 1; ζ, -ζ] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [t4_M, Matrix.mul_apply, hζ0]

lemma t4_N_entries (x : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    t3_N ζ x m = !![zf_S ζ x m, zf_T ζ x m; zf_S ζ x (m - 1), zf_T ζ x (m - 1)] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [t3_N, zf_S, zf_T, t3_P_eq_zf]

/-- **Lemma P316 (a)**. -/
lemma t4_a (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) :
    t3_N ζ ζ⁻¹ m = (t4_M ζ)⁻¹ * t3_N ζ 1 m * t4_M ζ ∧
      t3_N ζ 1 m = !![(t4_φ : ℂ), 0; 0, -(t4_φ : ℂ)⁻¹] ∧
      (t4_M ζ)⁻¹ * t3_N ζ 1 m * t4_M ζ = !![-(t4_φ : ℂ)⁻¹, 0; ζ * √5, (t4_φ : ℂ)] ∧
      zf_S ζ ζ⁻¹ (m - 1) = ζ * √5 := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  obtain ⟨vS, vT, vS1, vT1⟩ := t4_vals hodd hcop hζd h5 hh
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : ζ ^ k = ζ⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])
  have h1 : t3_N ζ ζ⁻¹ (k + 1) = t3_N ζ 1 k * t4_M ζ := by
    rw [add_comm, t3_N_add, pow_one, inv_mul_cancel₀ hζ0, t3_N_succ, t3_N_zero, mul_one]
    simp [t4_M]
  have h2 : t3_N ζ 1 (k + 1) = t4_M ζ * t3_N ζ 1 k := by
    rw [t3_N_add, one_mul, hk, t3_N_succ, t3_N_zero, mul_one]
    simp [t4_M]
  have hinv : (t4_M ζ)⁻¹ * t4_M ζ = 1 := by
    rw [t4_M_inv hζ0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [t4_M, Matrix.mul_apply, hζ0]
  have hN1 : t3_N ζ 1 (k + 1) = !![(t4_φ : ℂ), 0; 0, -(t4_φ : ℂ)⁻¹] := by
    rw [t4_N_entries 1 (by omega), vS, vT, vS1, vT1]
  have ha : t3_N ζ ζ⁻¹ (k + 1) = (t4_M ζ)⁻¹ * t3_N ζ 1 (k + 1) * t4_M ζ := by
    rw [h1, h2, ← mul_assoc (t4_M ζ)⁻¹, hinv, one_mul]
  have hprod : (t4_M ζ)⁻¹ * t3_N ζ 1 (k + 1) * t4_M ζ =
      !![-(t4_φ : ℂ)⁻¹, 0; ζ * √5, (t4_φ : ℂ)] := by
    rw [hN1, t4_M_inv hζ0, ← t4_φ_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [t4_M, Matrix.mul_apply] <;> field_simp
  refine ⟨ha, hN1, hprod, ?_⟩
  have := congrArg (fun M ↦ M 1 0) (ha.trans hprod)
  simpa [t4_N_entries _ (by omega : 1 ≤ k + 1)] using this

/-- **Lemma P316 (b)**. -/
lemma t4_b (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) :
    ζ⁻¹ * deriv (fun x ↦ zf_S ζ x m) ζ⁻¹ + m / √5 = deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ∧
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 = (t4_φ : ℂ)⁻¹ * ∑ j ∈ range (m - 1),
        (-1) ^ j * ζ ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)) * zf_S ζ 1 j * zf_S ζ 1 (j + 1) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  obtain ⟨-, -, vS1, vT1⟩ := t4_vals hodd hcop hζd h5 hh
  obtain ⟨ha, -, hprod, -⟩ := t4_a hodd hcop hζd h5 hh
  have hN := ha.trans hprod
  rw [t4_N_entries _ hm] at hN
  have e00 := congrArg (fun M ↦ M 0 0) hN
  have e01 := congrArg (fun M ↦ M 0 1) hN
  have e10 := congrArg (fun M ↦ M 1 0) hN
  have e11 := congrArg (fun M ↦ M 1 1) hN
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01 e10 e11
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e10 e11 vS1 vT1 ⊢
  rw [t4_deriv_S, t4_deriv_S]
  refine ⟨?_, ?_⟩
  · -- the derivative of `S_m + T_{m−1} = 1`
    have hsum := (t4_hasDerivAt_P ζ 0 1 ζ⁻¹ (k + 2)).add (t4_hasDerivAt_P ζ 1 0 ζ⁻¹ (k + 1))
    have hs1 : (fun y ↦ zf_P ζ y 0 1 (k + 2)) + (fun y ↦ zf_P ζ y 1 0 (k + 1)) = fun _ ↦ 1 := by
      funext y
      have := zf_S_add_T hζ hm y
      simpa [zf_S, zf_T] using this
    rw [hs1] at hsum
    have dsum := hsum.unique (hasDerivAt_const _ _)
    -- the derivative of the determinant identity
    have hdet := ((t4_hasDerivAt_P ζ 0 1 ζ⁻¹ (k + 2)).mul (t4_hasDerivAt_P ζ 1 0 ζ⁻¹ (k + 1))).sub
      ((t4_hasDerivAt_P ζ 0 1 ζ⁻¹ (k + 1)).mul (t4_hasDerivAt_P ζ 1 0 ζ⁻¹ (k + 2)))
    have hd1 : ((fun y ↦ zf_P ζ y 0 1 (k + 2)) * (fun y ↦ zf_P ζ y 1 0 (k + 1))) -
        ((fun y ↦ zf_P ζ y 0 1 (k + 1)) * (fun y ↦ zf_P ζ y 1 0 (k + 2))) =
          fun y ↦ -y ^ (k + 1) := by
      funext y
      have := zf_det_root hζ hodd y
      simpa [zf_S, zf_T] using this
    rw [hd1] at hdet
    have ddet := hdet.unique ((hasDerivAt_pow (k + 1) ζ⁻¹).neg)
    -- `T_m(x) = x S_{m−1}(xζ)`
    have hT := ((hasDerivAt_id ζ⁻¹).mul ((t4_hasDerivAt_P ζ 0 1 (ζ⁻¹ * ζ) (k + 1)).comp ζ⁻¹
      ((hasDerivAt_id ζ⁻¹).mul_const ζ)))
    have hT1 : (id * ((fun y ↦ zf_P ζ y 0 1 (k + 1)) ∘ fun y ↦ id y * ζ)) =
        fun y ↦ zf_P ζ y 1 0 (k + 2) := by
      funext y
      have := (zf_T_succ ζ y k).1
      simp only [zf_T, zf_S] at this
      simp [this]
    rw [hT1] at hT
    have dT := (t4_hasDerivAt_P ζ 1 0 ζ⁻¹ (k + 2)).unique hT
    simp only [id, Function.comp_apply, inv_mul_cancel₀ hζ0, one_mul] at dT
    have hpow : (ζ⁻¹) ^ k = ζ := by
      rw [inv_pow, inv_eq_iff_eq_inv]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])
    simp only [zf_S, zf_T] at e00 e01 e10 e11 vS1
    rw [show k + 1 + 1 = k + 2 from rfl] at e00 e01
    rw [e00, e01, e10, e11, Nat.add_sub_cancel, hpow] at ddet
    rw [vS1, zero_add, mul_comm (t4_dP ζ 1 0 1 (k + 1)), ← mul_assoc, inv_mul_cancel₀ hζ0,
      one_mul] at dT
    have h5' := t4_φ_add
    have hs5 := t4_sqrt5_ne
    rw [dT] at ddet
    have key : (√5 : ℂ) * t4_dP ζ ζ⁻¹ 0 1 (k + 2) - ζ * √5 * t4_dP ζ 1 0 1 (k + 1) =
        -((k + 1 : ℂ) * ζ) := by
      push_cast at ddet
      linear_combination ddet + (t4_φ : ℂ)⁻¹ * dsum - t4_dP ζ ζ⁻¹ 0 1 (k + 2) * h5'
    rw [show k + 1 + 1 = k + 2 from rfl]
    generalize t4_dP ζ ζ⁻¹ 0 1 (k + 2) = dS at key ⊢
    push_cast
    field_simp
    linear_combination key
  · rw [t4_vc hζ0 k, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [zf_S, zf_T] at vS1 vT1
    rw [vS1, vT1]
    simp only [zf_S]
    ring

/-- `|sin(πh/5)| = sin(π/5)` for `h ≡ ±1 (mod 5)`. -/
lemma t4_abs_sin {h : ℕ} (hh : h % 5 = 1 ∨ h % 5 = 4) :
    |Real.sin (Real.pi * h / 5)| = Real.sin (Real.pi / 5) := by
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have e : Real.pi * h / 5 = Real.pi * (h % 5 : ℕ) / 5 + (h / 5 : ℕ) * Real.pi := by
    have := Nat.mod_add_div h 5
    rw [show (h : ℝ) = ((h % 5 : ℕ) : ℝ) + 5 * ((h / 5 : ℕ) : ℝ) by exact_mod_cast this.symm]
    ring
  rw [e, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases hh with hh | hh <;> rw [hh]
  · simp [abs_of_pos hpos]
  · rw [show Real.pi * ((4 : ℕ) : ℝ) / 5 = Real.pi - Real.pi / 5 by push_cast; ring,
      Real.sin_pi_sub, abs_of_pos hpos]

/-- **Lemma P316 (d)**: for `m = 5`, `S₄(x; ζ) = 1 − x(1 + ζ⁴) + x²ζ⁴`, `S′₄(1; ζ) = ζ⁻¹ − 1`,
of modulus `2 sin(π/5) ≠ 0`. -/
lemma t4_d {h : ℕ} (hh : h % 5 = 1 ∨ h % 5 = 4)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / 5))) :
    (∀ x : ℂ, zf_S ζ x 4 = 1 - x * (1 + ζ ^ 4) + x ^ 2 * ζ ^ 4) ∧
      deriv (fun x ↦ zf_S ζ x 4) 1 = ζ⁻¹ - 1 ∧
      ‖ζ⁻¹ - 1‖ = 2 * Real.sin (Real.pi / 5) ∧ ζ⁻¹ - 1 ≠ 0 := by
  have hcop : h.Coprime 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_five]; omega
  have hζ : IsPrimitiveRoot ζ 5 :=
    t4_prim (m := 5) (by decide) hcop (by rw [hζd]; push_cast; rfl)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hg : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ, add_assoc] using this
  have hinv : ζ⁻¹ = ζ ^ 4 := by
    exact (eq_inv_of_mul_eq_one_left (show ζ ^ 4 * ζ = 1 by
      rw [← pow_succ, hζ.pow_eq_one])).symm
  have hsin : ‖ζ⁻¹ - 1‖ = 2 * Real.sin (Real.pi / 5) := by
    have e : ζ⁻¹ = Complex.exp (Complex.I * ((-(2 * Real.pi * h / 5) : ℝ) : ℂ)) := by
      rw [hζd, ← Complex.exp_neg]; push_cast; ring_nf
    rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show -(2 * Real.pi * h / 5) / 2 = -(Real.pi * h / 5) by ring, Real.sin_neg, abs_neg,
      t4_abs_sin hh]
    norm_num
  refine ⟨fun x ↦ ?_, ?_, hsin, ?_⟩
  · simp only [zf_S, zf_P]
    linear_combination x * hg
  · rw [t4_deriv_S, hinv]
    simp only [t4_dP, zf_P]
    linear_combination hg
  · intro h0
    rw [h0, norm_zero] at hsin
    have : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith

/-! ## (c): the derivative of the amplitude at `z = ζ` -/

lemma t4_cc_z (ξ z y : ℂ) (r : ℕ) : zf_cc ξ z y r = z ^ r * zf_cc ξ 1 y r := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih => simp only [zf_cc, ih]; ring

lemma t4_cc_diff (ξ : ℂ) {Y : ℂ → ℂ} {z₀ : ℂ} (hY : DifferentiableAt ℂ Y z₀) (r : ℕ) :
    DifferentiableAt ℂ (fun z ↦ zf_cc ξ z (Y z) r) z₀ := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih =>
    simp only [zf_cc]
    exact ih.mul (by fun_prop)

lemma t4_Wc_diff (m : ℕ) (ξ : ℂ) {Y : ℂ → ℂ} {z₀ : ℂ} (hY : DifferentiableAt ℂ Y z₀) (j : ℤ) :
    DifferentiableAt ℂ (fun z ↦ zf_Wc m ξ z (Y z) j) z₀ := by
  simp only [zf_Wc]
  exact DifferentiableAt.fun_sum fun r _ ↦ (t4_cc_diff ξ hY r).mul_const _

/-- `ζ⁻¹ = e(h(m − 1)/m)`. -/
lemma t4_inv_exp (hm : 0 < m) (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) :
    ζ⁻¹ = Complex.exp (2 * Real.pi * Complex.I * ((h * (m - 1) : ℕ) / m)) := by
  rw [← zf_exp_neg hζd, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-h, ?_⟩
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

/-- `A(h/m; ζ) = 0` and `Ã(h/m; ζ) = y·conj A(h/m; 1)` (`Ã` formed with `ζ⁻¹`). -/
lemma t4_A_vals (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) {y : ℝ} (hy : y ^ m = zf_wφ) :
    zf_Wc m ζ ζ y 0 = 0 ∧ zf_Wc m ζ⁻¹ ζ y 0 = y * conj (zf_Wc m ζ 1 y 0) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  refine ⟨?_, ?_⟩
  · rw [← (zf_cor99_c2 hodd hcop hζd hy).2 ⟨h5, hh⟩]
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one, one_mul, zpow_natCast]
    exact sum_congr rfl fun r _ ↦ by rw [t4_cc_z]; ring
  · -- `W̃_{−1} = y W̃₀ + y² ζ⁻¹ W̃₁` at `z = 1`, and `W̃₁ = 0`
    have hζi : IsPrimitiveRoot ζ⁻¹ m := hζ.inv
    have hA := (theorem245 hζi hodd (zf_wφ_eq m) one_ne_zero hyc).1.2.2.1
    have hA1 := congrFun hA (-1)
    simp only [zf_A, one_mul] at hA1
    have hcop' : (h * (m - 1)).Coprime m := by
      refine Nat.Coprime.mul_left hcop ?_
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp
    have hh' : (h * (m - 1)) % 5 = 1 ∨ (h * (m - 1)) % 5 = 4 := by
      rw [Nat.mul_mod, show (m - 1) % 5 = 4 by omega]
      rcases hh with e | e <;> rw [e] <;> norm_num
    have hW1 := (zf_cor99_c2 hodd hcop' (t4_inv_exp hm hζd) hy).2 ⟨h5, hh'⟩
    rw [show (-1 : ℤ) + 2 = 1 by norm_num, hW1, show (-1 : ℤ) + 1 = 0 by norm_num,
      zpow_zero, mul_one, mul_zero, add_zero] at hA1
    rw [← zf_W0_conj (hζ.norm'_eq_one hm.ne'), hA1]
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [t4_cc_z, neg_one_mul, zpow_neg, zpow_natCast, inv_pow, inv_inv]
    ring

/-- `z·dw/dz = −m/√5` at `z = ζ`, for a branch `w(z) = Y(z)^m` with `w² + w = z^{−m}` near `ζ`
and `w(ζ) = 1/φ`. -/
lemma t4_dw (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {Y : ℂ → ℂ}
    (hYd : DifferentiableAt ℂ Y ζ) (hYζ : Y ζ ^ m = zf_wφ)
    (hYw : ∀ᶠ z in nhds ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    ζ * deriv (fun z ↦ Y z ^ m) ζ = -(m / √5) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hW : HasDerivAt (fun z ↦ Y z ^ m) (deriv (fun z ↦ Y z ^ m) ζ) ζ :=
    (hYd.pow m).hasDerivAt
  have hL := (hW.pow 2).add hW
  have hR := ((hasDerivAt_pow m ζ).inv (pow_ne_zero m hζ0)).congr_of_eventuallyEq hYw
  have e := hL.unique hR
  rw [hYζ, hζ.pow_eq_one] at e
  have hk : ζ ^ (m - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hζ.pow_eq_one]
  have h5 : (1 : ℂ) + 2 * zf_wφ = √5 := by rw [zf_wφ]; push_cast; ring
  have hs5 := t4_sqrt5_ne
  rw [← neg_div, eq_div_iff hs5]
  simp only [Nat.cast_ofNat, pow_one, one_pow, div_one, show 2 - 1 = 1 from rfl] at e
  rw [← h5]
  linear_combination ζ * e - (m : ℂ) * hk

/-- The values at `x = ζ⁻¹` (Lemma P316 (a)). -/
lemma t4_vals_inv (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) :
    zf_S ζ ζ⁻¹ m = -(t4_φ : ℂ)⁻¹ ∧ zf_T ζ ζ⁻¹ m = 0 := by
  obtain ⟨ha, -, hprod, -⟩ := t4_a hodd hcop hζd h5 hh
  have hN := ha.trans hprod
  rw [t4_N_entries _ hodd.pos] at hN
  exact ⟨congrArg (fun M ↦ M 0 0) hN, congrArg (fun M ↦ M 0 1) hN⟩

/-- **Lemma P316 (c)**, first identity:
`(z dA/dz)(ζ) = −m S′_{m−1}(1; ζ)/((1 + w) ζ y² (1 + y) conj A(h/m; 1))`. -/
lemma t4_c1 (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ}
    (hYd : DifferentiableAt ℂ Y ζ) (hYζ : Y ζ = y)
    (hYw : ∀ᶠ z in nhds ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ =
      -(m / ((1 + (t4_φ : ℂ)⁻¹) * ζ * y ^ 2 * (1 + y) * conj (zf_Wc m ζ 1 y 0))) *
        deriv (fun x ↦ zf_S ζ x (m - 1)) 1 := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have h1y : (1 : ℂ) + y ≠ 0 := by
    have : (0 : ℝ) < 1 + y := by linarith
    exact_mod_cast this.ne'
  have hφ1 : (1 : ℂ) + (t4_φ : ℂ)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < 1 + t4_φ⁻¹ := by have := t4_φ_pos; positivity
    exact_mod_cast this.ne'
  have hA1 : zf_Wc m ζ 1 y 0 ≠ 0 := fun e ↦ by
    have := ((zf_cor99_c1 hodd hcop hζd hy0 hy).1 e).2; omega
  have hcA1 : conj (zf_Wc m ζ 1 y 0) ≠ 0 := (map_ne_zero _).2 hA1
  obtain ⟨hA0, hAt⟩ := t4_A_vals hodd hcop hζd h5 hh hy
  obtain ⟨vS, -⟩ := t4_vals_inv hodd hcop hζd h5 hh
  obtain ⟨hb, -⟩ := t4_b hodd hcop hζd h5 hh
  have hYm : Y ζ ^ m = zf_wφ := by rw [hYζ, hyc]
  have hdw := t4_dw hζ hm hYd hYm hYw
  -- derivatives
  have hAd := (t4_Wc_diff m ζ hYd 0).hasDerivAt
  have hAtd := (t4_Wc_diff m ζ⁻¹ hYd 0).hasDerivAt
  have hW : HasDerivAt (fun z ↦ Y z ^ m) (deriv (fun z ↦ Y z ^ m) ζ) ζ :=
    (hYd.pow m).hasDerivAt
  have hS : HasDerivAt (fun z ↦ zf_S ζ z⁻¹ m) (t4_dP ζ ζ⁻¹ 0 1 (m + 1) * (-(ζ ^ 2)⁻¹)) ζ :=
    (t4_hasDerivAt_P ζ 0 1 ζ⁻¹ (m + 1)).comp ζ (hasDerivAt_inv hζ0)
  have hN := (hW.add hS).const_mul (m : ℂ)
  have hDd : DifferentiableAt ℂ (fun z ↦ (1 + Y z ^ m) * z * Y z * (1 + Y z)) ζ := by fun_prop
  have hD0 : (1 + Y ζ ^ m) * ζ * Y ζ * (1 + Y ζ) ≠ 0 := by
    rw [hYm, hYζ]
    rw [← t4_wφ_eq] at hφ1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hφ1 hζ0) hy0') h1y
  have hR := hN.div hDd.hasDerivAt hD0
  have hev : (fun z ↦ zf_Wc m ζ z (Y z) 0 * zf_Wc m ζ⁻¹ z (Y z) 0) =ᶠ[nhds ζ]
      fun z ↦ m * (Y z ^ m + zf_S ζ z⁻¹ m) / ((1 + Y z ^ m) * z * Y z * (1 + Y z)) := by
    filter_upwards [hYw, eventually_ne_nhds hζ0] with z hw hz
    exact zf_thm245_d hζ hodd hw hz rfl
  have e := (hAd.mul hAtd).unique (hR.congr_of_eventuallyEq hev)
  simp only [Pi.add_apply, hYζ, hA0, hAt, zero_mul, add_zero] at e
  rw [hyc, vS, ← t4_wφ_eq, add_neg_cancel, mul_zero, zero_mul, sub_zero] at e
  rw [← t4_deriv_S] at e
  -- solve
  rw [← hb, ← t4_wφ_eq]
  rw [← t4_wφ_eq] at hφ1
  have hs5 := t4_sqrt5_ne
  set dA := deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ
  set dS := deriv (fun x ↦ zf_S ζ x m) ζ⁻¹
  set dW := deriv (fun z ↦ Y z ^ m) ζ
  set cA := conj (zf_Wc m ζ 1 y 0)
  have key : ζ ^ 3 * dA * (1 + zf_wφ) * y ^ 2 * (1 + y) * cA = m * (ζ ^ 2 * dW - dS) := by
    field_simp at e
    linear_combination e
  have hdw' : (√5 : ℂ) * (ζ * dW) = -m := by rw [hdw]; field_simp
  rw [← sub_eq_zero]
  field_simp
  linear_combination (√5 : ℂ) * key + (m : ℂ) * ζ * hdw'

/-- **Lemma P316 (c)**, second identity:
`|(2πm²/β)^{1/2}·(𝔤(y)/m²)·(z dA/dz)(ζ)| = (π/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)|`,
`β = √5/φ`. -/
lemma t4_c2 (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ}
    (hYd : DifferentiableAt ℂ Y ζ) (hYζ : Y ζ = y)
    (hYw : ∀ᶠ z in nhds ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    ‖((√(2 * Real.pi * m ^ 2 / (√5 / t4_φ)) : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
        (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)‖ =
      √(Real.pi / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [t4_c1 hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw]
  set S' := deriv (fun x ↦ zf_S ζ x (m - 1)) 1
  -- the real quantities
  have hφ := t4_φ_pos
  have hw : zf_wφ = t4_φ⁻¹ := by exact_mod_cast t4_wφ_eq
  have hw2 : zf_wφ * (1 + zf_wφ) = 1 := by
    have := zf_wφ_eq m
    simp only [one_pow, inv_one] at this
    have h' : ((zf_wφ * (1 + zf_wφ) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; linear_combination this
    exact_mod_cast h'
  have hwpos := zf_wφ_pos
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5p : (0 : ℝ) < √5 := by positivity
  have hG := zf_g_norm hζ hodd hy0 hy
  have hA := zf_cor99_a hζ hodd hy0 hy
  rw [mul_assoc (m : ℂ), (zf_cor99_vals hodd hcop hζd).2.2.1 h5 hh] at hA
  have hA' : ‖zf_Wc m ζ 1 y 0‖ ^ 2 = m * (√5 * zf_wφ) / (y * (1 + y)) := by
    have : ((‖zf_Wc m ζ 1 y 0‖ ^ 2 : ℝ) : ℂ) = ((m * (√5 * zf_wφ) / (y * (1 + y)) : ℝ) : ℂ) := by
      rw [hA]; push_cast; ring
    exact_mod_cast this
  have hApos : 0 < ‖zf_Wc m ζ 1 y 0‖ := norm_pos_iff.2 fun e ↦ by
    have := ((zf_cor99_c1 hodd hcop hζd hy0 hy).1 e).2; omega
  have hyφ : t4_φ ^ ((m : ℝ)⁻¹) = y⁻¹ := by
    have : t4_φ = y⁻¹ ^ m := by rw [inv_pow, hy, hw, inv_inv]
    rw [this, Real.pow_rpow_inv_natCast (by positivity) hm.ne']
  rw [hyφ]
  -- the norm of the left side
  have hc1 : (1 + (t4_φ : ℂ)⁻¹) = ((1 + zf_wφ : ℝ) : ℂ) := by rw [hw]; push_cast; ring
  have hc2 : (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) := by push_cast; ring
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  rw [hc1, hc2]
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_natCast, hn, RCLike.norm_conj, abs_of_pos hy0]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + zf_wφ),
    abs_of_pos (by positivity : (0 : ℝ) < 1 + y),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow]
  have h1w : 1 + zf_wφ = zf_wφ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hw2)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hG, hA', div_eq_mul_inv √5 t4_φ,
    ← hw, h1w]
  field_simp
  linear_combination (-‖S'‖ ^ 2) * hs5

/-- **Lemma P316** (v237). Let `m` be odd with `5 ∣ m`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`,
`ζ = e(h/m)`, `φ = (1 + √5)/2`; `S_k(x; ζ)`, `T_k(x; ζ)` are Schur's polynomials (`zf_S`,
`zf_T`), `N(x; ζ) = (S_m T_m; S_{m−1} T_{m−1})` (`t3_N`), `M_m(1) = (1 ζ⁻¹; 1 0)` (`t4_M`).
(a) `N(ζ⁻¹; ζ) = M_m(1)⁻¹ N(1; ζ) M_m(1)`, `N(1; ζ) = diag(φ, −1/φ)`, and the product is
`(−1/φ 0; ζ√5 φ)`, so `S_{m−1}(ζ⁻¹; ζ) = ζ√5`.
(b) `ζ⁻¹ S′_m(ζ⁻¹; ζ) + m/√5 = S′_{m−1}(1; ζ)` and
`S′_{m−1}(1; ζ) = (1/φ) Σ_{j=0}^{m−2} (−1)^j ζ^{−j(j+1)/2} S_j S_{j+1}` (at `x = 1`).
(c) With `w = 1/φ`, `y = φ^{−1/m}`, `β = √5/φ` and the amplitude `A(h/m; z) = W₀`
(`zf_Wc m ζ z (y(z)) 0`, Theorem 245 of v234):
`(z dA/dz)(ζ) = −m S′_{m−1}(1; ζ)/((1 + w) ζ y² (1 + y) conj A(h/m; 1))` and
`|(2πm²/β)^{1/2} (𝔤(y)/m²) (z dA/dz)(ζ)| = (π/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)|`.
(d) For `m = 5`: `S₄(x; ζ) = 1 − x(1 + ζ⁴) + x²ζ⁴`, `S′₄(1; ζ) = ζ⁻¹ − 1`, and
`|S′₄(1; ζ)| = 2 sin(π/5) ≠ 0`.

Scope: in `ℂ`, derivatives are `deriv`. The branch `y(z)` of (c) is any function `Y`
differentiable at `ζ` with `w(z) = Y(z)^m` satisfying `w² + w = z^{−m}` near `ζ` and
`Y(ζ) = y`, `y > 0` real with `y^m = 1/φ` (so `y = φ^{−1/m}`, the branch of v237 through
`w = 1/φ`); `φ^{1/m}` is the real power `φ^{(1/m)}`; `𝔤` is `zf_g` of Corollary 99. The inputs
Lemma P309, Theorem 245 and Corollary 99 of v234 are the formalised `Z2.lemmaP309`,
`Z2.theorem245`, `Z2.corollary99_abcd` (and their lemmas), not hypotheses. The sum formula in (b)
is proved by variation of constants for the recurrence of `S′_k(1)` instead of the product
formula for `N′(1)`; the condition `m ≥ 5` follows from `m` odd and `5 ∣ m`. Nothing omitted.

[formalises: v237 Lemma P316] -/
theorem lemmaP316 (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) (h5 : m % 5 = 0)
    (hh : h % 5 = 1 ∨ h % 5 = 4) :
    (t3_N ζ ζ⁻¹ m = (t4_M ζ)⁻¹ * t3_N ζ 1 m * t4_M ζ ∧
      t3_N ζ 1 m = !![(t4_φ : ℂ), 0; 0, -(t4_φ : ℂ)⁻¹] ∧
      (t4_M ζ)⁻¹ * t3_N ζ 1 m * t4_M ζ = !![-(t4_φ : ℂ)⁻¹, 0; ζ * √5, (t4_φ : ℂ)] ∧
      zf_S ζ ζ⁻¹ (m - 1) = ζ * √5) ∧
    (ζ⁻¹ * deriv (fun x ↦ zf_S ζ x m) ζ⁻¹ + m / √5 = deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ∧
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 = (t4_φ : ℂ)⁻¹ * ∑ j ∈ range (m - 1),
        (-1) ^ j * ζ ^ (-((j * (j + 1) / 2 : ℕ) : ℤ)) * zf_S ζ 1 j * zf_S ζ 1 (j + 1)) ∧
    (∀ {y : ℝ} {Y : ℂ → ℂ}, 0 < y → y ^ m = zf_wφ → DifferentiableAt ℂ Y ζ → Y ζ = y →
      (∀ᶠ z in nhds ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) →
      ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ =
        -(m / ((1 + (t4_φ : ℂ)⁻¹) * ζ * y ^ 2 * (1 + y) * conj (zf_Wc m ζ 1 y 0))) *
          deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ∧
      ‖((√(2 * Real.pi * m ^ 2 / (√5 / t4_φ)) : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
          (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)‖ =
        √(Real.pi / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) *
          ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖) ∧
    (m = 5 → (∀ x : ℂ, zf_S ζ x 4 = 1 - x * (1 + ζ ^ 4) + x ^ 2 * ζ ^ 4) ∧
      deriv (fun x ↦ zf_S ζ x 4) 1 = ζ⁻¹ - 1 ∧
      ‖ζ⁻¹ - 1‖ = 2 * Real.sin (Real.pi / 5) ∧ ζ⁻¹ - 1 ≠ 0) := by
  refine ⟨t4_a hodd hcop hζd h5 hh, t4_b hodd hcop hζd h5 hh,
    fun hy0 hy hYd hYζ hYw ↦ ⟨t4_c1 hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw,
      t4_c2 hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw⟩, fun hm5 ↦ ?_⟩
  subst hm5
  exact t4_d hh (by rw [hζd]; push_cast; rfl)

end Root

end MockTheta.T4

end
