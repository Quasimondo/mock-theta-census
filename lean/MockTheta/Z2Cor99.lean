module

public import MockTheta.Z2Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# v234 Corollary 99 (a)–(d): the case `z = 1`

`m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `z = 1`, `w = 1/φ = (√5 − 1)/2`, `y > 0` with
`y^m = w`, `A = W₀`.
-/

@[expose] public section

open Finset ComplexConjugate

noncomputable section

namespace MockTheta.Z2

/-- `w = 1/φ`. -/
def zf_wφ : ℝ := (√5 - 1) / 2

lemma zf_wφ_eq (m : ℕ) : (zf_wφ : ℂ) ^ 2 + zf_wφ = ((1 : ℂ) ^ m)⁻¹ := by
  have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow]; simp [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  simp only [zf_wφ, one_pow, inv_one]
  push_cast
  linear_combination h5 / 4

lemma zf_wφ_pos : 0 < zf_wφ := by
  unfold zf_wφ
  have : (1 : ℝ) < √5 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma zf_two_w_ne : 1 + 2 * (zf_wφ : ℂ) ≠ 0 := by
  have := zf_wφ_pos
  exact_mod_cast (by linarith : (1 : ℝ) + 2 * zf_wφ ≠ 0)

lemma zf_cc_conj (ζ z y : ℂ) (r : ℕ) :
    conj (zf_cc ζ z y r) = zf_cc (conj ζ) (conj z) (conj y) r := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih => simp [zf_cc, ih]

/-- For real `y` and `|ζ| = 1`: `W̃₀ = conj W₀`. -/
lemma zf_W0_conj {m : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ℝ) :
    zf_Wc m ζ⁻¹ 1 y 0 = conj (zf_Wc m ζ 1 y 0) := by
  simp only [zf_Wc, zero_mul, zpow_zero, mul_one, map_sum, zf_cc_conj, Complex.inv_eq_conj hζ,
    map_one, Complex.conj_ofReal]

lemma zf_sqrt5_sq : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
  rw [← Complex.ofReal_pow]; simp [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

section Cor99

variable {m h : ℕ} {ζ : ℂ}

/-- `|A|² = m w (w + S_m(1; ζ))/(y(1 + y))`. -/
lemma zf_cor99_a (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    ((‖zf_Wc m ζ 1 y 0‖ ^ 2 : ℝ) : ℂ) =
      m * zf_wφ * (zf_wφ + zf_S ζ 1 m) / (y * (1 + y)) := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hodd.pos.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hd := zf_thm245_d hζ hodd (zf_wφ_eq m) one_ne_zero hyc
  rw [zf_W0_conj hn, Complex.mul_conj', inv_one] at hd
  push_cast
  rw [hd]
  have hw := zf_wφ_eq m
  simp only [one_pow, inv_one] at hw
  have h1w : 1 + (zf_wφ : ℂ) ≠ 0 := by
    have := zf_wφ_pos; exact_mod_cast (by linarith : (1 : ℝ) + zf_wφ ≠ 0)
  have hy1 : (y : ℂ) * (1 + y) ≠ 0 := by
    have : (y : ℝ) * (1 + y) ≠ 0 := by positivity
    exact_mod_cast this
  rw [div_eq_div_iff (by simpa [mul_assoc] using mul_ne_zero h1w hy1) hy1]
  linear_combination (-(m : ℂ) * (zf_wφ + zf_S ζ 1 m) * y * (1 + y)) * hw

/-- The four values of `w (w + S_m(1; ζ))`. -/
lemma zf_cor99_vals {h : ℕ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) :
    ((m % 5 = 1 ∨ m % 5 = 4) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 1) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = zf_wφ ^ 2) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
      (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = √5 * zf_wφ) ∧
    (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) → zf_S ζ 1 m = -zf_wφ) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  obtain ⟨S1, S2, S0⟩ := zf_S_one_root hζ hodd
  have hw := zf_wφ_eq m
  simp only [one_pow, inv_one] at hw
  refine ⟨fun h1 ↦ by rw [S1 h1]; linear_combination hw, fun h2 ↦ by rw [S2 h2]; ring,
    fun h5 hh ↦ ?_, fun h5 hh ↦ ?_⟩
  · have := (zf_eps_value (h : ℤ) hodd.pos h5).1 (by omega)
    simp only [Int.cast_natCast, ← hζd] at this
    rw [S0 h5, this, zf_wφ]
    push_cast; ring
  · have := (zf_eps_value (h : ℤ) hodd.pos h5).2 (by omega)
    simp only [Int.cast_natCast, ← hζd] at this
    rw [S0 h5, this, zf_wφ]
    push_cast; ring

/-- `𝔤(y) = y^{1/2} Π_{ρ=1}^{m} ((1 + ζ^ρ y)/(1 + ζ^ρ))^{ρ/m − 1/2}` (principal powers). -/
def zf_g (m : ℕ) (ζ y : ℂ) : ℂ :=
  y ^ ((1 / 2 : ℝ) : ℂ) * ∏ ρ ∈ range m,
    ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) ^ ((((ρ + 1 : ℕ) : ℝ) / m - 1 / 2 : ℝ) : ℂ)

lemma zf_one_add_root_ne (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (k : ℕ) : 1 + ζ ^ k ≠ 0 := by
  intro h
  have e : ζ ^ k = -1 := by linear_combination h
  have := congrArg (· ^ m) e
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, hodd.neg_one_pow] at this
  norm_num at this

/-- `|𝔤|² = y(1 + y)/2` for real `y > 0` with `y^m = w`. -/
lemma zf_g_norm (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) : ‖zf_g m ζ y‖ ^ 2 = y * (1 + y) / 2 := by
  have hm := hodd.pos
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  set B : ℕ → ℝ := fun k ↦ ‖(1 + ζ ^ k * y) / (1 + ζ ^ k)‖ with hB
  set e : ℕ → ℝ := fun k ↦ (k : ℝ) / m - 1 / 2 with he
  have hBpos : ∀ k, 0 < B k := fun k ↦ norm_pos_iff.2 (div_ne_zero
    (zf_one_add_ne hodd (zf_wφ_eq m) one_ne_zero hyc hζ.pow_eq_one k)
    (zf_one_add_root_ne hζ hodd k))
  have hBsym : ∀ k, k ≤ m → B (m - k) = B k := fun k hk ↦ by
    have hc : ζ ^ (m - k) = conj (ζ ^ k) := by
      rw [← Complex.inv_eq_conj (by rw [norm_pow, hn, one_pow])]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hk, hζ.pow_eq_one])
    have hc2 : (1 + ζ ^ (m - k) * y) / (1 + ζ ^ (m - k)) =
        conj ((1 + ζ ^ k * y) / (1 + ζ ^ k)) := by
      rw [hc]; simp [map_div₀, Complex.conj_ofReal]
    simp only [hB]
    rw [hc2, Complex.norm_conj]
  have hesym : ∀ k, k ≤ m → e (m - k) = -e k := fun k hk ↦ by
    simp only [he]
    rw [Nat.cast_sub hk]
    field_simp
    ring
  obtain ⟨n, hn1⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set P := ∏ j ∈ range n, B (j + 1) ^ e (j + 1) with hP
  have hPpos : 0 < P := prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hBpos _) _
  have hPinv : P⁻¹ = P := by
    rw [hP, ← prod_inv_distrib, ← prod_range_reflect (fun j ↦ B (j + 1) ^ e (j + 1)) n]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    rw [show n - 1 - j + 1 = m - (j + 1) by omega, hBsym _ (by omega), hesym _ (by omega),
      Real.rpow_neg (hBpos _).le]
  have hP1 : P = 1 := by
    have : P * P = 1 := by
      nth_rewrite 1 [← hPinv]
      exact inv_mul_cancel₀ hPpos.ne'
    nlinarith
  have hnorm : ‖zf_g m ζ y‖ = y ^ (1 / 2 : ℝ) * (P * ((1 + y) / 2) ^ (1 / 2 : ℝ)) := by
    rw [zf_g, norm_mul, norm_prod, Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg
      hy0.le]
    congr 1
    rw [show range m = range (n + 1) by rw [hn1], prod_range_succ]
    congr 1
    · refine prod_congr rfl fun j _ ↦ ?_
      rw [Complex.norm_cpow_real]
    · rw [Complex.norm_cpow_real, ← hn1, hζ.pow_eq_one, one_mul]
      have : (m : ℝ) / m - 1 / 2 = 1 / 2 := by
        field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']; ring
      rw [this]
      congr 1
      rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  rw [hnorm, hP1, one_mul, mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt hy0.le, Real.sq_sqrt (by positivity)]
  ring

lemma zf_h_mod (hcop : h.Coprime m) (h5 : m % 5 = 0) : h % 5 ≠ 0 := by
  intro hh
  have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hh) (Nat.dvd_of_mod_eq_zero h5)
  rw [hcop] at this
  norm_num at this

lemma zf_exp_neg {h : ℕ} (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) :
    Complex.exp (2 * Real.pi * Complex.I * (((-(h : ℤ) : ℤ) : ℂ) / m)) = ζ⁻¹ := by
  rw [hζd, ← Complex.exp_neg]
  push_cast
  ring_nf

/-- Corollary 99 (c), first statement: `A(h/m; 1) = 0` iff `5 ∣ m` and `h ≡ ±2 (mod 5)`. -/
lemma zf_cor99_c1 {h : ℕ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    zf_Wc m ζ 1 y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  have ha := zf_cor99_a hζ hodd hy0 hy
  obtain ⟨v1, v2, v3, v4⟩ := zf_cor99_vals hodd hcop hζd
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hodd.pos.ne'
  have hy1 : (y : ℂ) * (1 + y) ≠ 0 := by
    have : (y : ℝ) * (1 + y) ≠ 0 := by positivity
    exact_mod_cast this
  have hwp := zf_wφ_pos
  have hw0 : (zf_wφ : ℂ) ≠ 0 := by exact_mod_cast hwp.ne'
  have key : zf_Wc m ζ 1 y 0 = 0 ↔ (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 0 := by
    rw [← norm_eq_zero, ← pow_eq_zero_iff (n := 2) two_ne_zero, ← Complex.ofReal_eq_zero, ha,
      div_eq_zero_iff, mul_assoc, mul_eq_zero, or_iff_left hy1, or_iff_right hm0]
  have h5 : (0 : ℝ) < √5 := by positivity
  rw [key]
  constructor
  · intro hz
    by_contra hc
    have : m % 5 = 0 → h % 5 = 1 ∨ h % 5 = 4 := fun h0 ↦ by
      have := zf_h_mod hcop h0; omega
    rcases (by omega : m % 5 = 1 ∨ m % 5 = 4 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 0) with
      h1 | h1 | h1 | h1 | h1
    · rw [v1 (Or.inl h1)] at hz; exact one_ne_zero hz
    · rw [v1 (Or.inr h1)] at hz; exact one_ne_zero hz
    · rw [v2 (Or.inl h1)] at hz; exact hw0 (pow_eq_zero_iff two_ne_zero |>.1 hz)
    · rw [v2 (Or.inr h1)] at hz; exact hw0 (pow_eq_zero_iff two_ne_zero |>.1 hz)
    · rw [v3 h1 (this h1)] at hz
      exact mul_ne_zero (by exact_mod_cast h5.ne') hw0 hz
  · rintro ⟨h0, hh⟩
    rw [v4 h0 hh]; ring

/-- Corollary 99 (c), second statement: `W₁ = A(h/m; ζ) = 0` iff `5 ∣ m` and `h ≡ ±1 (mod 5)`. -/
lemma zf_cor99_c2 {h : ℕ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ}
    (hy : y ^ m = zf_wφ) :
    zf_Wc m ζ 1 y 1 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 1 ∨ h % 5 = 4) := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  obtain ⟨y', hy'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 - (zf_wφ : ℂ)) hm
  have hw := zf_wφ_eq m
  have hw' : (-1 - (zf_wφ : ℂ)) ^ 2 + (-1 - zf_wφ) = ((1 : ℂ) ^ m)⁻¹ := by
    linear_combination hw
  have h2w' : 1 + 2 * (-1 - (zf_wφ : ℂ)) ≠ 0 := fun e ↦ zf_two_w_ne (by linear_combination -e)
  rw [zf_thm245_e hζ hodd hw one_ne_zero hyc zf_two_w_ne hy',
    (zf_thm245_c hζ.inv hodd hw' one_ne_zero hy' h2w').1, inv_one]
  obtain ⟨-, -, S0⟩ := zf_S_one_root hζ.inv hodd
  obtain ⟨T1, T0⟩ := zf_T_one_root hζ.inv hodd
  have hn : ‖ζ⁻¹‖ = 1 := hζ.inv.norm'_eq_one hm.ne'
  by_cases h5 : m % 5 = 0
  · simp only [h5, true_and, T0 h5, S0 h5]
    have e := zf_eps_value (-(h : ℤ)) hm h5
    simp only [zf_exp_neg hζd] at e
    have hh := zf_h_mod hcop h5
    have hφ : ((1 + √5) / 2 : ℝ) = (-(-1 - zf_wφ) : ℂ) := by
      rw [zf_wφ]; push_cast; ring
    rcases (by omega : h % 5 = 1 ∨ h % 5 = 4 ∨ h % 5 = 2 ∨ h % 5 = 3) with h1 | h1 | h1 | h1
    · simp only [h1, true_or, iff_true]
      rw [e.1 (by omega), hφ]
    · simp only [h1, or_true, iff_true]
      rw [e.1 (by omega), hφ]
    · simp only [h1]
      rw [e.2 (by omega)]
      refine iff_of_false (fun he ↦ zf_two_w_ne ?_) (by omega)
      rw [zf_wφ] at he ⊢; push_cast at he ⊢; linear_combination -he
    · simp only [h1]
      rw [e.2 (by omega)]
      refine iff_of_false (fun he ↦ zf_two_w_ne ?_) (by omega)
      rw [zf_wφ] at he ⊢; push_cast at he ⊢; linear_combination -he
  · simp only [h5, false_and, iff_false, not_and]
    intro hT
    exfalso
    obtain ⟨k, hk | hk⟩ := T1 h5 <;> rw [hk] at hT
    · exact zpow_ne_zero k (fun e ↦ by rw [e, norm_zero] at hn; exact zero_ne_one hn) hT
    · exact zpow_ne_zero k (fun e ↦ by rw [e, norm_zero] at hn; exact zero_ne_one hn)
        (neg_eq_zero.1 hT)

/-- Corollary 99 (c), third statement: for `5 ∣ m` the matrix `N` is diagonal. -/
lemma zf_cor99_c3 (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) (h5 : m % 5 = 0) : zf_T ζ 1 m = 0 ∧ zf_S ζ 1 (m - 1) = 0 := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hw := zf_wφ_eq m
  refine ⟨(zf_T_one_root hζ hodd).2 h5, ?_⟩
  -- `S_{m−1} V₀ + T_{m−1} V₁ = λ V₁` with `V₁ = 0` forces `S_{m−1} = 0`
  have key : ∀ {w y : ℂ}, w ^ 2 + w = ((1 : ℂ) ^ m)⁻¹ → y ^ m = w →
      zf_Wc m ζ 1 y 1 = 0 → zf_S ζ 1 (m - 1) = 0 := fun {w y} hw hy hW ↦ by
    obtain ⟨-, -, -, -, e⟩ := zf_thm245_b hζ hodd hw one_ne_zero hy
    have hV1 : zf_Vc m ζ 1 y 1 = 0 := by rw [zf_V1, hW, mul_zero]
    have hV0 : zf_Vc m ζ 1 y 0 ≠ 0 := by
      rcases zf_V_ne hζ hodd hw one_ne_zero hy with h | h
      · exact h
      · exact absurd hV1 h
    rw [hV1, inv_one, mul_zero, add_zero, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right hV0
  have hh := zf_h_mod hcop h5
  rcases (by omega : (h % 5 = 1 ∨ h % 5 = 4) ∨ (h % 5 = 2 ∨ h % 5 = 3)) with h1 | h1
  · exact key hw hyc ((zf_cor99_c2 hodd hcop hζd hy).2 ⟨h5, h1⟩)
  · obtain ⟨y', hy'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 - (zf_wφ : ℂ)) hm
    have hw' : (-1 - (zf_wφ : ℂ)) ^ 2 + (-1 - zf_wφ) = ((1 : ℂ) ^ m)⁻¹ := by
      linear_combination hw
    have h2w' : 1 + 2 * (-1 - (zf_wφ : ℂ)) ≠ 0 := fun e ↦ zf_two_w_ne (by linear_combination -e)
    have hyy : (y : ℂ) ^ m = -1 - (-1 - (zf_wφ : ℂ)) := by rw [hyc]; ring
    refine key hw' hy' ((zf_thm245_e hζ hodd hw' one_ne_zero hy' h2w' hyy).2 ?_)
    rw [zf_W0_conj (hζ.norm'_eq_one hm.ne'), (zf_cor99_c1 hodd hcop hζd hy0 hy).2 ⟨h5, h1⟩,
      map_zero]

/-- Corollary 99 (d): for `5 ∤ m`, `V₁/V₀ = (1 + w − S_m)/T_m`, of absolute value `w = 1/φ`
for `m ≡ ±1` and `φ` for `m ≡ ±2 (mod 5)`. -/
lemma zf_cor99_d (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) (h5 : m % 5 ≠ 0) :
    zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0 = (1 + zf_wφ - zf_S ζ 1 m) / zf_T ζ 1 m ∧
    ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = zf_wφ) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = (1 + √5) / 2) := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hV0 : zf_Vc m ζ 1 y 0 ≠ 0 := by
    rw [zf_V0]; intro h0
    exact h5 ((zf_cor99_c1 hodd hcop hζd hy0 hy).1 h0).1
  obtain ⟨k, hk⟩ := (zf_T_one_root hζ hodd).1 h5
  have hTn : ‖zf_T ζ 1 m‖ = 1 := by
    rcases hk with hk | hk <;> rw [hk] <;> simp [norm_zpow, hn]
  have hT0 : zf_T ζ 1 m ≠ 0 := fun e ↦ by rw [e, norm_zero] at hTn; exact zero_ne_one hTn
  obtain ⟨-, -, -, e, -⟩ := zf_thm245_b hζ hodd (zf_wφ_eq m) one_ne_zero hyc
  rw [inv_one] at e
  have hq : zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0 = (1 + zf_wφ - zf_S ζ 1 m) / zf_T ζ 1 m := by
    rw [div_eq_div_iff hV0 hT0]; linear_combination e
  have hnq : ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = ‖1 + (zf_wφ : ℂ) - zf_S ζ 1 m‖ := by
    rw [hq, norm_div, hTn, div_one]
  obtain ⟨S1, S2, -⟩ := zf_S_one_root hζ hodd
  have hwp := zf_wφ_pos
  refine ⟨hq, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [hnq, S1 h1, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hwp.le]
  · rw [hnq, S2 h1, sub_zero, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), zf_wφ]
    ring

/-- `|𝔤 A| = (m/2)^{1/2} c^{1/2}` when `w (w + S_m) = c`. -/
lemma zf_gA_norm (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) {c : ℝ} (hc : (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = c) :
    ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2) * √c := by
  have ha := zf_cor99_a hζ hodd hy0 hy
  rw [mul_assoc, hc] at ha
  have hA : ‖zf_Wc m ζ 1 y 0‖ ^ 2 = m * c / (y * (1 + y)) := by exact_mod_cast ha
  rw [← Real.sqrt_sq (norm_nonneg _), norm_mul, mul_pow, zf_g_norm hζ hodd hy0 hy, hA,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

end Cor99

section Cor99Whole

variable {m h : ℕ} {ζ : ℂ}

/-- **Corollary 99 (a)–(d)** (v234). `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `z = 1`,
`w = 1/φ`, `y = φ^{−1/m}`, `A = A(h/m; 1) = W₀`, `𝔤 = 𝔤(y)`.
(a) `|A|² = m w (w + S_m(1; ζ))/(y(1 + y))`, and `w(w + S_m) = 1, w², √5 w, 0` in the four cases
`m ≡ ±1`; `m ≡ ±2`; `5 ∣ m, h ≡ ±1`; `5 ∣ m, h ≡ ±2 (mod 5)`.
(b) `|𝔤|² = y(1 + y)/2`, so `|𝔤A| = (m/2)^{1/2}·(1, 1/φ, (√5/φ)^{1/2}, 0)` in these cases.
(c) `A(h/m; 1) = 0` iff `5 ∣ m` and `h ≡ ±2`; `A(h/m; ζ) = W₁ = 0` iff `5 ∣ m` and `h ≡ ±1`;
for `5 ∣ m` the matrix `N` is diagonal (`T_m = S_{m−1} = 0`).
(d) For `5 ∤ m`: `V₁/V₀ = (1 + w − S_m)/T_m`, of absolute value `1/φ` for `m ≡ ±1` and `φ`
for `m ≡ ±2 (mod 5)`.

Scope: `y` is any real `y > 0` with `y^m = 1/φ` (that is `φ^{−1/m}`); the powers in `𝔤` are
principal powers with real exponents (`zf_g`); `1/φ = (√5 − 1)/2` and `(√5/φ)^{1/2}` is written
`√(√5 w)`. Lemma P88 of v107 enters through Lemma P310 (`lemmaP310`). Part (e), which rests on
Theorem 241 (v231), is `Z8.corollary99_e`, and the whole is `Z8.corollary99` (`Z8Thm241.lean`).

[formalises: v234 Corollary 99 (a, b, c and d)] -/
theorem corollary99_abcd (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    (((‖zf_Wc m ζ 1 y 0‖ ^ 2 : ℝ) : ℂ) = m * zf_wφ * (zf_wφ + zf_S ζ 1 m) / (y * (1 + y)) ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 1) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = zf_wφ ^ 2) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
        (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = √5 * zf_wφ) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 0)) ∧
    (‖zf_g m ζ y‖ ^ 2 = y * (1 + y) / 2 ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2)) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2) * zf_wφ) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
        ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2) * √(√5 * zf_wφ)) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = 0)) ∧
    ((zf_Wc m ζ 1 y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∧
      (zf_Wc m ζ 1 y 1 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 1 ∨ h % 5 = 4)) ∧
      (m % 5 = 0 → zf_T ζ 1 m = 0 ∧ zf_S ζ 1 (m - 1) = 0)) ∧
    (m % 5 ≠ 0 →
      zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0 = (1 + zf_wφ - zf_S ζ 1 m) / zf_T ζ 1 m ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = zf_wφ) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = (1 + √5) / 2)) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  obtain ⟨v1, v2, v3, v4⟩ := zf_cor99_vals hodd hcop hζd
  have v4' : m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
      (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 0 := fun a b ↦ by rw [v4 a b]; ring
  have hwp := zf_wφ_pos
  refine ⟨⟨zf_cor99_a hζ hodd hy0 hy, v1, v2, v3, v4'⟩,
    ⟨zf_g_norm hζ hodd hy0 hy, fun h1 ↦ ?_, fun h1 ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩,
    ⟨zf_cor99_c1 hodd hcop hζd hy0 hy, zf_cor99_c2 hodd hcop hζd hy,
      zf_cor99_c3 hodd hcop hζd hy0 hy⟩, zf_cor99_d hodd hcop hζd hy0 hy⟩
  · rw [zf_gA_norm hζ hodd hy0 hy (c := 1) (by rw [v1 h1]; simp), Real.sqrt_one, mul_one]
  · rw [zf_gA_norm hζ hodd hy0 hy (c := zf_wφ ^ 2) (by rw [v2 h1]; push_cast; ring),
      Real.sqrt_sq hwp.le]
  · rw [zf_gA_norm hζ hodd hy0 hy (c := √5 * zf_wφ) (by rw [v3 a b]; push_cast; ring)]
  · rw [zf_gA_norm hζ hodd hy0 hy (c := 0) (by rw [v4' a b]; simp), Real.sqrt_zero, mul_zero]

end Cor99Whole

end MockTheta.Z2
