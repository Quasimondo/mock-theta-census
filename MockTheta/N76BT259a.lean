module

public import MockTheta.Z3M97
public import MockTheta.T4237
import Mathlib.Tactic

/-!
# v241 Theorem 259 (a): the amplitude `|𝔤(y)V₁|` in the four classes modulo `5`

`m` odd, `gcd(h, m) = 1`, `ζ = e(h/m)`, `w = 1/φ`, `y > 0` with `y^m = w`,
`V₁ = yζA(h/m; ζ)` (`zf_Vc m ζ 1 y 1`, Lemma P308 (c) of v234). The text's evaluation:

* `5 ∤ m`: `|𝔤V₁| = |𝔤V₀|·|V₁/V₀|` with Corollary 99 (b), (d) of v234;
* `5 ∣ m`, `h ≡ ±1`: `V₁ = 0` (Corollary 99 (c));
* `5 ∣ m`, `h ≡ ±2`: Theorem 245 (d) of v234 at `z = ζ`, with `W̃₀(ζ⁻¹, z = ζ) = conj W₋₁`,
  `W₋₁ = y²ζW₁` (Lemma P308 (b), `W₀ = 0`), and `S_m(ζ⁻¹; ζ) = φ` from
  `N(ζ⁻¹; ζ) = M_m(1)⁻¹N(1; ζ)M_m(1)`, `N(1; ζ) = diag(−1/φ, φ)` (Lemma P310, Corollary 99 (c));
  so `|V₁|² = m√5w/(y(1 + y))`.
-/

@[expose] public section

open Complex Finset ComplexConjugate

noncomputable section

namespace MockTheta.N76

open MockTheta.Z2 MockTheta.Z3 MockTheta.T3 MockTheta.T4

/-- `V₁ = yζA(h/m; ζ)`. -/
lemma n76_V1_eq (m : ℕ) (ζ y : ℂ) : zf_Vc m ζ 1 y 1 = y * ζ * zf_Wc m ζ ζ y 0 := by
  have e := z3_Wc_pow m ζ y 1
  rw [pow_one, Nat.cast_one] at e
  rw [zf_Vc, e]; norm_num

/-- `c_r(ζ⁻¹; z = ζ) = ζ^r conj(c_r(ζ; z = 1))` for real `y`, `|ζ| = 1`. -/
lemma n76_cc_inv {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ℝ) (r : ℕ) :
    zf_cc ζ⁻¹ ζ y r = ζ ^ r * conj (zf_cc ζ 1 y r) := by
  have hc : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj hζ).symm
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  induction r with
  | zero => simp [zf_cc]
  | succ r ih =>
    simp only [zf_cc, ih, map_mul, map_add, map_one, map_pow, hc, Complex.conj_ofReal]
    field_simp
    ring

/-- `W̃₀(ζ⁻¹; z = ζ) = conj W₋₁`. -/
lemma n76_W_inv {m : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ℝ) :
    zf_Wc m ζ⁻¹ ζ y 0 = conj (zf_Wc m ζ 1 y (-1)) := by
  have hc : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj hζ).symm
  simp only [zf_Wc, map_sum, zero_mul, zpow_zero, mul_one, n76_cc_inv hζ, map_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [neg_one_mul, zpow_neg, zpow_natCast, map_inv₀, map_pow, hc, inv_pow, inv_inv]
  ring

/-- `S_m(ζ⁻¹; ζ) = T_{m−1}(1; ζ)` when `T_m(1; ζ) = S_{m−1}(1; ζ) = 0`. -/
lemma n76_S_inv {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 1 ≤ m)
    (hT : zf_T ζ 1 m = 0) (hS : zf_S ζ 1 (m - 1) = 0) :
    zf_S ζ ζ⁻¹ m = zf_T ζ 1 (m - 1) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : ζ ^ k = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])
  have h1 : t3_N ζ ζ⁻¹ (k + 1) = t3_N ζ 1 k * t4_M ζ := by
    rw [add_comm, t3_N_add, pow_one, inv_mul_cancel₀ hζ0, t3_N_succ, t3_N_zero, mul_one]
    simp [t4_M]
  have h2 : t3_N ζ 1 (k + 1) = t4_M ζ * t3_N ζ 1 k := by
    rw [t3_N_add, one_mul, hk, t3_N_succ, t3_N_zero, mul_one]
    simp [t4_M]
  have hinv : (t4_M ζ)⁻¹ * t4_M ζ = 1 := by
    rw [t4_M_inv hζ0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [t4_M, Matrix.mul_apply, hζ0]
  have ha : t3_N ζ ζ⁻¹ (k + 1) = (t4_M ζ)⁻¹ * t3_N ζ 1 (k + 1) * t4_M ζ := by
    rw [h1, h2, ← mul_assoc (t4_M ζ)⁻¹, hinv, one_mul]
  rw [t4_M_inv hζ0] at ha
  simp only [t4_N_entries _ (by omega : 1 ≤ k + 1)] at ha
  have e := congrArg (fun M ↦ M 0 0) ha
  rw [Nat.add_sub_cancel] at hS ⊢
  simpa [t4_M, Matrix.mul_apply, Fin.sum_univ_two, hT, hS] using e

/-- At `5 ∣ m`, `h ≡ ±2`: `|V₁|² = m√5w/(y(1 + y))`. -/
lemma n76_V1_sq {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3) :
    ((‖zf_Vc m ζ 1 y 1‖ ^ 2 : ℝ) : ℂ) = m * (√5 * zf_wφ) / (y * (1 + y)) := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  set w : ℂ := (zf_wφ : ℂ) with hwd
  have hw1 : w ^ 2 + w = 1 := by have := zf_wφ_eq m; rwa [one_pow, inv_one] at this
  have hyc : (y : ℂ) ^ m = w := by rw [hwd]; exact_mod_cast hy
  -- `S_m(1) = −w`, `T_m(1) = S_{m−1}(1) = 0`, `T_{m−1}(1) = 1 + w`
  obtain ⟨hT, hS1⟩ := zf_cor99_c3 hodd hcop hζd hy0 hy h5
  have v4 := (zf_cor99_vals hodd hcop hζd).2.2.2 h5 hh
  have hw0 : w ≠ 0 := by rw [hwd]; exact_mod_cast zf_wφ_pos.ne'
  have hSm : zf_S ζ 1 m = -w := by rw [v4]
  have hT1 : zf_T ζ 1 (m - 1) = 1 + w := by
    have := zf_S_add_T hζ hm 1
    rw [hSm] at this; linear_combination this
  have hSi : zf_S ζ ζ⁻¹ m = 1 + w := (n76_S_inv hζ hm hT hS1).trans hT1
  -- Theorem 245 (d) at `z = ζ`
  have hwz : w ^ 2 + w = (ζ ^ m)⁻¹ := by rw [hζ.pow_eq_one, inv_one, hw1]
  have hd := zf_thm245_d hζ hodd hwz hζ0 hyc
  rw [hSi] at hd
  -- `W̃₀ = y²ζ⁻¹ conj W₁`
  have hP := (lemmaP308 hζ hodd (zf_wφ_eq m) one_ne_zero hyc).2.1.1 (-1)
  have hW0 : zf_Wc m ζ 1 y 0 = 0 := (zf_cor99_c1 hodd hcop hζd hy0 hy).2 ⟨h5, hh⟩
  norm_num at hP
  rw [hW0, mul_zero, zero_add] at hP
  have hWt : zf_Wc m ζ⁻¹ ζ y 0 = (y : ℂ) ^ 2 * ζ⁻¹ * conj (zf_Wc m ζ 1 y 1) := by
    rw [n76_W_inv hn, hP, map_mul, map_mul, map_pow, Complex.conj_ofReal,
      ← Complex.inv_eq_conj hn]
  have e1 := z3_Wc_pow m ζ y 1
  rw [pow_one, Nat.cast_one] at e1
  rw [e1, hWt] at hd
  -- `|W₁|²`
  set W := zf_Wc m ζ 1 y 1
  have hWW : W * conj W = ((‖W‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hV : ((‖zf_Vc m ζ 1 y 1‖ ^ 2 : ℝ) : ℂ) = (y : ℂ) ^ 2 * ((‖W‖ ^ 2 : ℝ) : ℂ) := by
    rw [n76_V1_eq, ← e1, norm_mul, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    push_cast; ring
  have h5c : ((√5 : ℝ) : ℂ) = 1 + 2 * w := by rw [hwd, zf_wφ]; push_cast; ring
  have hy0c : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hy1c : (1 : ℂ) + y ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + y ≠ 0)
  have hw1c : (1 : ℂ) + w ≠ 0 := by
    rw [hwd]; exact_mod_cast (by linarith [zf_wφ_pos] : (1 : ℝ) + zf_wφ ≠ 0)
  rw [hV, h5c, ← hWW]
  have hd' : W * conj W * ((y : ℂ) ^ 2 * ζ⁻¹) =
      m * (w + (1 + w)) / ((1 + w) * ζ * y * (1 + y)) := by rw [← hd]; ring
  have hfin : W * conj W = m * (w + (1 + w)) / ((1 + w) * y * (1 + y)) / y ^ 2 := by
    field_simp at hd' ⊢
    linear_combination hd'
  rw [hfin]
  field_simp
  linear_combination (-(↑m * (2 * w + 1))) * hw1

/-- The amplitude of Theorem 259 (a) of v241: `V₁ = yζA(h/m; ζ)` and
`|𝔤(y)V₁|/(m/2)^{1/2} = 1/φ, 1, (√5/φ)^{1/2}, 0` in the classes `m ≡ ±1`, `m ≡ ±2`,
`5 ∣ m` with `h ≡ ±2`, `5 ∣ m` with `h ≡ ±1 (mod 5)` (`1/φ = w`, `(√5/φ)^{1/2} = (√5w)^{1/2}`). -/
theorem n76_t259_amp {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    zf_Vc m ζ 1 y 1 = y * ζ * zf_Wc m ζ ζ y 0 ∧
    ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * zf_wφ) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2)) ∧
    (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
      ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * √(√5 * zf_wφ)) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → zf_Vc m ζ 1 y 1 = 0) := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  obtain ⟨-, ⟨hg, b1, b2, -, -⟩, ⟨c1, c2, -⟩, hd⟩ := corollary99_abcd hodd hcop hζd hy0 hy
  have hV0 : zf_Vc m ζ 1 y 0 = zf_Wc m ζ 1 y 0 := by simp [zf_Vc]
  have hwφ := zf_wφ_pos
  -- `5 ∤ m`: `|𝔤V₁| = |𝔤V₀|·|V₁/V₀|`
  have hsplit : m % 5 ≠ 0 → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ =
      ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ * ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ := fun h5 ↦ by
    have hne : zf_Wc m ζ 1 y 0 ≠ 0 := fun h ↦ h5 (c1.1 h).1
    rw [hV0, norm_mul, norm_mul, norm_div]
    field_simp [norm_ne_zero_iff.2 hne]
  refine ⟨n76_V1_eq m ζ y, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h5 hh ↦ ?_, fun h5 hh ↦ ?_⟩
  · have h5 : m % 5 ≠ 0 := by omega
    rw [hsplit h5, b1 h1, (hd h5).2.1 h1]
  · have h5 : m % 5 ≠ 0 := by omega
    rw [hsplit h5, b2 h1, (hd h5).2.2 h1, mul_assoc]
    have : zf_wφ * ((1 + √5) / 2) = 1 := by
      unfold zf_wφ
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    rw [this, mul_one]
  · have hV := n76_V1_sq hodd hcop hζd hy0 hy h5 hh
    have hV' : ‖zf_Vc m ζ 1 y 1‖ ^ 2 = m * (√5 * zf_wφ) / (y * (1 + y)) := by exact_mod_cast hV
    have hy1 : 0 < y * (1 + y) := by positivity
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg _), norm_mul, mul_pow, hg,
      hV']
    congr 1
    field_simp
  · rw [n76_V1_eq]
    have := c2.2 ⟨h5, hh⟩
    have e1 := z3_Wc_pow m ζ y 1
    rw [pow_one, Nat.cast_one] at e1
    rw [e1, this, mul_zero]

end MockTheta.N76
