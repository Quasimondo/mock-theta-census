module

public import MockTheta.N77AK7Split
import Mathlib.Tactic

/-!
# The Fricke law `Θ₀(1/(2V), u) = (V/√2)·Θ_D(V, u)`

The weight of `Θ₀` is `χ(ν)(−1)^m = √2·Re e(1/8 + ν/4 + m/2)` (`n77_ak7_cos8`), so `Θ₀` is the
real part of a Siegel theta function of `Q(r) = (3r₁² − 4r₂²)/2` on `(1/6, 0) + ℤ²` with
characteristic `(1/12, −1/8)`, at `c(u)` with `Q(c) = −1` (`n77_ak7_cu`): `λ = 6r₁ + 4√3r₂`.
The S-law `QSeries.Indefinite.siegel_S` at `τ = 2iV` turns it into the sum over
`r = ((4m₁ − 1)/12, (1 − 2m₂)/8)` with weights `cos(π(2m₁ + 1)/6) = (√3/2)ε(m₁)`
(`n77_ak7_cos6`); the classes `m₁ ≡ 2, 0 (mod 3)` are the lattice of `Θ_D` (the second one after
`(A, B) ↦ (−A, −B)`), the class `m₁ ≡ 1` has weight `0` (`n77_ak7_Fricke`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory Complex

noncomputable section

namespace MockTheta.N77

open QSeries.Indefinite

/-! ### Cosines -/

lemma n77_ak7_cos8 (k : ℤ) : Real.cos (π * (2 * k + 1) / 4) = √2 / 2 * n77_ak7_chi k := by
  have hk : k = 4 * (k / 4) + k % 4 := by omega
  have e : π * (2 * (k : ℝ) + 1) / 4 = π * (2 * ((k % 4 : ℤ) : ℝ) + 1) / 4 +
      ((k / 4 : ℤ) : ℝ) * (2 * π) := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, n77_ak7_chi_mod (Int.emod_emod_of_dvd k (dvd_refl 4)).symm]
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> simp only [n77_ak7_chi] <;> norm_num
  · rw [show π * 3 / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [show π * 5 / 4 = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  · rw [show π * 7 / 4 = 2 * π - π / 4 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_four]

/-- `ε(k) = 1, 0, −1, −1, 0, 1` for `k ≡ 0, …, 5 (mod 6)`. -/
def n77_ak7_eps6 (k : ℤ) : ℝ :=
  if k % 6 = 0 ∨ k % 6 = 5 then 1 else if k % 6 = 2 ∨ k % 6 = 3 then -1 else 0

lemma n77_ak7_cos6 (k : ℤ) : Real.cos (π * (2 * k + 1) / 6) = √3 / 2 * n77_ak7_eps6 k := by
  have hk : k = 6 * (k / 6) + k % 6 := by omega
  have e : π * (2 * (k : ℝ) + 1) / 6 = π * (2 * ((k % 6 : ℤ) : ℝ) + 1) / 6 +
      ((k / 6 : ℤ) : ℝ) * (2 * π) := by
    conv_lhs => rw [hk]
    push_cast; ring
  have he : n77_ak7_eps6 k = n77_ak7_eps6 (k % 6) := by
    unfold n77_ak7_eps6; rw [Int.emod_emod_of_dvd k (dvd_refl 6)]
  rw [e, Real.cos_add_int_mul_two_pi, he]
  have hr : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h <;> rw [h] <;> simp only [n77_ak7_eps6] <;> norm_num
  · rw [show π * 3 / 6 = π / 2 by ring, Real.cos_pi_div_two]
  · rw [show π * 5 / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  · rw [show π * 7 / 6 = π / 6 + π by ring, Real.cos_add_pi, Real.cos_pi_div_six]
  · rw [show π * 9 / 6 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two]
    simp
  · rw [show π * 11 / 6 = 2 * π - π / 6 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_six]

/-! ### The point `c(u)` and the exponents -/

/-- `c(u) = (−(eᵘ − e⁻ᵘ)/√6, (eᵘ + e⁻ᵘ)/(2√2))`. -/
def n77_ak7_cu (u : ℝ) : ℝ × ℝ :=
  (-(rexp u - rexp (-u)) * √2 * √3 / 6, (rexp u + rexp (-u)) * √2 / 4)

lemma n77_ak7_eE (u : ℝ) : rexp u * rexp (-u) = 1 := by rw [← Real.exp_add]; simp

lemma n77_ak7_cu_form (u : ℝ) :
    (3 : ℝ) * (n77_ak7_cu u).1 ^ 2 - 4 * (n77_ak7_cu u).2 ^ 2 = -2 := by
  have e2 := n77_ak7_s2sq
  have e3 := n77_ak7_s3
  have eE := n77_ak7_eE u
  set E := rexp u; set F := rexp (-u)
  simp only [n77_ak7_cu]
  linear_combination ((E ^ 2 * √3 ^ 2 - 3 * E ^ 2 - 2 * E * F * √3 ^ 2 - 6 * E * F +
    F ^ 2 * √3 ^ 2 - 3 * F ^ 2) / 12) * e2 + ((E - F) ^ 2 / 6) * e3 + (-2) * eE

/-- The exponent on the side `τ′ = iw`. -/
lemma n77_ak7_exL (w u x y : ℝ) :
    -(2 * π * w) * ((3 * (1 / 6 + x) ^ 2 - 4 * y ^ 2) / 2) -
      π * w * (3 * (1 / 6 + x) * (n77_ak7_cu u).1 - 4 * y * (n77_ak7_cu u).2) ^ 2 =
    -(π * w / 24) * ((6 * x + 1 + 4 * √3 * y) ^ 2 * rexp u ^ 2 +
      (6 * x + 1 - 4 * √3 * y) ^ 2 * rexp (-u) ^ 2) := by
  have e2 := n77_ak7_s2sq
  have e3 := n77_ak7_s3
  have eE := n77_ak7_eE u
  set E := rexp u; set F := rexp (-u)
  simp only [n77_ak7_cu]
  linear_combination (-(2 * w) * π * (6 * E * √3 * x + E * √3 + 12 * E * y - 6 * F * √3 * x -
    F * √3 + 12 * F * y) ^ 2 / 288) * e2 + (-(2 * w) * π * (36 * E ^ 2 * x ^ 2 + 12 * E ^ 2 * x -
    48 * E ^ 2 * y ^ 2 + E ^ 2 - 72 * E * F * x ^ 2 - 24 * E * F * x - 2 * E * F +
    36 * F ^ 2 * x ^ 2 + 12 * F ^ 2 * x - 48 * F ^ 2 * y ^ 2 + F ^ 2) / 144) * e3 +
    ((2 * w) * π * (36 * x ^ 2 + 12 * x - 48 * y ^ 2 + 1) / 24) * eE

/-- The exponent on the side `τ = 2iV`. -/
lemma n77_ak7_exR (V u A B : ℝ) :
    -(2 * π * (2 * V)) * ((3 * (A / 12) ^ 2 - 4 * (B / 8) ^ 2) / 2) -
      π * (2 * V) * (3 * (A / 12) * (n77_ak7_cu u).1 - 4 * (B / 8) * (n77_ak7_cu u).2) ^ 2 =
    -(π * V / 24) * ((A + √3 * B) ^ 2 / 2 * rexp u ^ 2 + (A - √3 * B) ^ 2 / 2 * rexp (-u) ^ 2) := by
  have e2 := n77_ak7_s2sq
  have e3 := n77_ak7_s3
  have eE := n77_ak7_eE u
  set E := rexp u; set F := rexp (-u)
  simp only [n77_ak7_cu]
  linear_combination (-V * π * (A * E * √3 - A * F * √3 + 3 * B * E + 3 * B * F) ^ 2 / 288) * e2 +
    (-V * π * (A ^ 2 * E ^ 2 - 2 * A ^ 2 * E * F + A ^ 2 * F ^ 2 - 3 * B ^ 2 * E ^ 2 -
      3 * B ^ 2 * F ^ 2) / 144) * e3 + (V * π * (A ^ 2 - 3 * B ^ 2) / 24) * eE

/-! ### The terms -/

/-- `a = (1/6, 0)`, `b = (1/12, −1/8)`. -/
def n77_ak7_a : ℝ × ℝ := (1 / 6, 0)
def n77_ak7_b : ℝ × ℝ := (1 / 12, -1 / 8)

lemma n77_ak7_f_exp (V u a b : ℝ) : n77_ak7_f V u a b =
    rexp (-(π * V / 24) * (a ^ 2 * rexp u ^ 2 + b ^ 2 * rexp (-u) ^ 2)) := by
  rw [n77_ak7_f, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma n77_ak7_termL {w : ℝ} (u : ℝ) (n : ℤ × ℤ) :
    thT 3 4 ((w : ℂ) * I) (n77_ak7_cu u) n77_ak7_b (n77_ak7_a + ((n.1 : ℝ), (n.2 : ℝ))) =
      (n77_ak7_f w u (n77_ak7_l0 n) (n77_ak7_l0c n) : ℂ) *
        cexp (2 * π * I * (((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2 : ℝ) : ℂ)) := by
  have hx := n77_ak7_exL w u n.1 n.2
  rw [n77_ak7_f_exp, thT, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Qf, Bf, n77_ak7_a, n77_ak7_b, n77_ak7_l0, n77_ak7_l0c, Prod.fst_add, Prod.snd_add,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hxc := congrArg (fun t : ℝ ↦ (t : ℂ)) hx
  push_cast at hxc ⊢
  linear_combination hxc + (2 * π * w * ((3 * (1 / 6 + (n.1 : ℂ)) ^ 2 - 4 * (n.2 : ℂ) ^ 2) / 2)) *
    Complex.I_sq

lemma n77_ak7_termR {V : ℝ} (u : ℝ) (m : ℤ × ℤ) :
    thT 3 4 ((2 * V : ℝ) * I) (n77_ak7_cu u) n77_ak7_a
        (((m.1 : ℝ) / 3, -(m.2 : ℝ) / 4) - n77_ak7_b) =
      (rexp (-(π * V / 24) * ((4 * m.1 - 1 + √3 * (1 - 2 * m.2)) ^ 2 / 2 * rexp u ^ 2 +
        (4 * m.1 - 1 - √3 * (1 - 2 * m.2)) ^ 2 / 2 * rexp (-u) ^ 2)) : ℂ) *
        cexp (2 * π * I * (((4 * m.1 - 1) / 24 : ℝ) : ℂ)) := by
  have hx := n77_ak7_exR V u (4 * m.1 - 1) (1 - 2 * m.2)
  rw [thT, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have e1 : (m.1 : ℝ) / 3 - 1 / 12 = (4 * m.1 - 1) / 12 := by ring
  have e2 : -(m.2 : ℝ) / 4 - -1 / 8 = (1 - 2 * m.2) / 8 := by ring
  simp only [Qf, Bf, n77_ak7_a, n77_ak7_b, Prod.fst_sub, Prod.snd_sub, e1, e2,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hxc := congrArg (fun t : ℝ ↦ (t : ℂ)) hx
  push_cast at hxc ⊢
  linear_combination hxc + (2 * π * (2 * V) * ((3 * ((4 * (m.1 : ℂ) - 1) / 12) ^ 2 -
    4 * ((1 - 2 * (m.2 : ℂ)) / 8) ^ 2) / 2)) * Complex.I_sq

/-! ### Assembly -/

lemma n77_ak7_re_mul_cexp (a x : ℝ) :
    ((a : ℂ) * cexp (2 * π * I * (x : ℂ))).re = a * Real.cos (2 * π * x) := by
  rw [show 2 * π * I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma n77_ak7_norm_ofReal_mul_cexp {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ‖(a : ℂ) * cexp (2 * π * I * (x : ℂ))‖ = a := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha,
    show 2 * π * I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A majorant-free summability statement for `f` over a lattice. -/
lemma n77_ak7_summable_f {V u κ s₁ s₂ o₁ o₂ : ℝ} (hV : 0 < V) (hκ : 0 < κ) (h₁ : s₁ ≠ 0)
    (h₂ : s₂ ≠ 0) {a b : ℤ × ℤ → ℝ}
    (hab : ∀ p, κ * ((s₁ * p.1 + o₁) ^ 2 + (s₂ * p.2 + o₂) ^ 2) ≤ a p ^ 2 + b p ^ 2) :
    Summable fun p ↦ n77_ak7_f V u (a p) (b p) := by
  have := n77_ak7_maj_summable (u := u) (F := fun p v ↦ 1 * n77_ak7_f V v (a p) (b p))
    (n77_ak7_maj (M := |u|) (H := 1) hV hκ h₁ h₂ (fun p ↦ by
      rw [abs_one]; nlinarith [sq_nonneg (a p), sq_nonneg (b p)]) hab)
  simpa using this

/-- The point `Λ` of the dual side. -/
def n77_ak7_lR (m : ℤ × ℤ) : ℝ := (4 * m.1 - 1 + √3 * (1 - 2 * m.2)) / √2
def n77_ak7_lRc (m : ℤ × ℤ) : ℝ := (4 * m.1 - 1 - √3 * (1 - 2 * m.2)) / √2

lemma n77_ak7_lR_exp (V u : ℝ) (m : ℤ × ℤ) :
    rexp (-(π * V / 24) * ((4 * m.1 - 1 + √3 * (1 - 2 * m.2)) ^ 2 / 2 * rexp u ^ 2 +
        (4 * m.1 - 1 - √3 * (1 - 2 * m.2)) ^ 2 / 2 * rexp (-u) ^ 2)) =
      n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m) := by
  rw [n77_ak7_f_exp, n77_ak7_lR, n77_ak7_lRc, div_pow, div_pow, n77_ak7_s2sq]

lemma n77_ak7_summable_R {V : ℝ} (hV : 0 < V) (u : ℝ) :
    Summable fun m ↦ n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m) := by
  refine n77_ak7_summable_f (κ := 1) (s₁ := 4) (s₂ := -2) (o₁ := -1) (o₂ := 1) hV one_pos
    (by norm_num) (by norm_num) fun m ↦ ?_
  have e : n77_ak7_lR m ^ 2 + n77_ak7_lRc m ^ 2 =
      (4 * m.1 - 1) ^ 2 + 3 * (1 - 2 * (m.2 : ℝ)) ^ 2 := by
    rw [n77_ak7_lR, n77_ak7_lRc, div_pow, div_pow, n77_ak7_s2sq]
    linear_combination ((1 - 2 * (m.2 : ℝ)) ^ 2) * n77_ak7_s3
  rw [e]; nlinarith [sq_nonneg (1 - 2 * (m.2 : ℝ))]

lemma n77_ak7_summable_L {w : ℝ} (hw : 0 < w) (u : ℝ) :
    Summable fun n ↦ n77_ak7_f w u (n77_ak7_l0 n) (n77_ak7_l0c n) :=
  n77_ak7_summable_f (κ := 1) (s₁ := 6) (s₂ := 4) (o₁ := 1) (o₂ := 0) hw one_pos
    (by norm_num) (by norm_num)
    (fun p ↦ by rw [n77_ak7_l0_sq]; nlinarith [sq_nonneg (p.2 : ℝ)])

/-- The reindexing of the dual side onto the lattice of `Θ_D`. -/
def n77_ak7_ER : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (Sum.elim (fun p ↦ (3 * p.1 + 2, -p.2)) (fun p ↦ (3 * p.1, p.2 + 1)))
    (fun p ↦ (3 * p.1 + 1, p.2))

lemma n77_ak7_ER_bij : Function.Bijective n77_ak7_ER := by
  constructor
  · rintro ((a | a) | a) ((b | b) | b) e <;>
      simp only [n77_ak7_ER, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;>
      first | (ext <;> omega) | omega
  · rintro ⟨a, j⟩
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h
    · refine ⟨Sum.inl (Sum.inr (a / 3, j - 1)), ?_⟩
      simp only [n77_ak7_ER, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]; omega
    · refine ⟨Sum.inr (a / 3, j), ?_⟩
      simp only [n77_ak7_ER, Sum.elim_inr, Prod.mk.injEq, and_true]; omega
    · refine ⟨Sum.inl (Sum.inl (a / 3, -j)), ?_⟩
      simp only [n77_ak7_ER, Sum.elim_inl, Prod.mk.injEq]; omega

/-- The splitting of the lattice of `Θ_D` by the parity of `ν`. -/
def n77_ak7_ED : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun p ↦ (2 * p.1 + 1, p.2)) (fun p ↦ (-2 * p.1, p.2))

lemma n77_ak7_ED_bij : Function.Bijective n77_ak7_ED := by
  constructor
  · rintro (a | a) (b | b) e <;>
      simp only [n77_ak7_ED, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;>
      first | (ext <;> omega) | omega
  · rintro ⟨a, j⟩
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · refine ⟨Sum.inr (-(a / 2), j), ?_⟩
      simp only [n77_ak7_ED, Sum.elim_inr, Prod.mk.injEq, and_true]; omega
    · refine ⟨Sum.inl (a / 2, j), ?_⟩
      simp only [n77_ak7_ED, Sum.elim_inl, Prod.mk.injEq, and_true]; omega

lemma n77_ak7_dual_inl (V u : ℝ) (k j : ℤ) :
    n77_ak7_eps6 (3 * k + 2) * n77_ak7_f V u (n77_ak7_lR (3 * k + 2, -j))
      (n77_ak7_lRc (3 * k + 2, -j)) =
    n77_ak7_chi (2 * k + 1) * 1 * n77_ak7_f V u (n77_ak7_lD (2 * k + 1, j))
      (n77_ak7_lDc (2 * k + 1, j)) := by
  rw [mul_one]
  congr 1
  · unfold n77_ak7_eps6 n77_ak7_chi
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> split_ifs <;> first | omega | norm_num
  · refine n77_ak7_f_sq ?_ ?_ <;>
    · simp only [n77_ak7_lR, n77_ak7_lRc, n77_ak7_lD, n77_ak7_lDc]; push_cast; ring

lemma n77_ak7_dual_inr (V u : ℝ) (k j : ℤ) :
    n77_ak7_eps6 (3 * k) * n77_ak7_f V u (n77_ak7_lR (3 * k, j + 1))
      (n77_ak7_lRc (3 * k, j + 1)) =
    n77_ak7_chi (-2 * k) * 1 * n77_ak7_f V u (n77_ak7_lD (-2 * k, j))
      (n77_ak7_lDc (-2 * k, j)) := by
  rw [mul_one]
  congr 1
  · unfold n77_ak7_eps6 n77_ak7_chi
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> split_ifs <;> first | omega | norm_num
  · refine n77_ak7_f_sq ?_ ?_ <;>
    · simp only [n77_ak7_lR, n77_ak7_lRc, n77_ak7_lD, n77_ak7_lDc]; push_cast; ring

lemma n77_ak7_eps6_zero (k : ℤ) : n77_ak7_eps6 (3 * k + 1) = 0 := by
  unfold n77_ak7_eps6; split_ifs <;> first | omega | rfl

/-- `Σ_m ε(m₁) f(V, u, Λ_m) = Θ_D[1](V, u)`. -/
lemma n77_ak7_dual_eq {V : ℝ} (hV : 0 < V) (u : ℝ) :
    HasSum (fun m ↦ n77_ak7_eps6 m.1 * n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m))
      (n77_ak7_ThD (fun _ ↦ 1) V u) := by
  have hW : n77_ak7_HW fun _ ↦ (1 : ℝ) := ⟨1, fun n ↦ by
    rw [abs_one]; linarith [abs_nonneg (n : ℝ)]⟩
  let TD : ℤ × ℤ → ℝ := fun q ↦ n77_ak7_chi q.1 * 1 *
    n77_ak7_f V u (n77_ak7_lD q) (n77_ak7_lDc q)
  have hT : HasSum TD (n77_ak7_ThD (fun _ ↦ 1) V u) := (n77_ak7_summableD hW hV u).hasSum
  let eD := Equiv.ofBijective n77_ak7_ED n77_ak7_ED_bij
  have hD : HasSum (fun x ↦ TD (eD x)) (n77_ak7_ThD (fun _ ↦ 1) V u) := eD.hasSum_iff.2 hT
  have s1 : HasSum (fun x : ℤ × ℤ ↦ TD (n77_ak7_ED (Sum.inl x)))
      (∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inl x))) :=
    ((n77_ak7_summableD hW hV u).comp_injective
      (n77_ak7_ED_bij.1.comp Sum.inl_injective)).hasSum
  have s2 : HasSum (fun x : ℤ × ℤ ↦ TD (n77_ak7_ED (Sum.inr x)))
      (∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inr x))) :=
    ((n77_ak7_summableD hW hV u).comp_injective
      (n77_ak7_ED_bij.1.comp Sum.inr_injective)).hasSum
  set a1 := ∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inl x))
  set a2 := ∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inr x))
  have hsum : HasSum (fun x ↦ TD (n77_ak7_ED x)) (a1 + a2) :=
    HasSum.sum (f := fun x ↦ TD (n77_ak7_ED x)) s1 s2
  have heq : n77_ak7_ThD (fun _ ↦ 1) V u = a1 + a2 := hD.unique hsum
  rw [heq]
  refine (Equiv.ofBijective _ n77_ak7_ER_bij).hasSum_iff.1 ?_
  have h0 : HasSum (fun _ : ℤ × ℤ ↦ (0 : ℝ)) 0 := hasSum_zero
  have hs3 := HasSum.sum (f := Sum.elim (Sum.elim (fun x ↦ TD (n77_ak7_ED (Sum.inl x)))
    (fun x ↦ TD (n77_ak7_ED (Sum.inr x)))) (fun _ ↦ (0 : ℝ)))
    (HasSum.sum (f := Sum.elim (fun x ↦ TD (n77_ak7_ED (Sum.inl x)))
      (fun x ↦ TD (n77_ak7_ED (Sum.inr x)))) s1 s2) h0
  rw [add_zero] at hs3
  refine hs3.congr_fun ?_
  rintro ((⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩)
  · exact n77_ak7_dual_inl V u k j
  · exact n77_ak7_dual_inr V u k j
  · change n77_ak7_eps6 (3 * k + 1) * _ = 0
    rw [n77_ak7_eps6_zero, zero_mul]

/-- **The Fricke law** `Θ₀[1](1/(2V), u) = (V/√2)·Θ_D[1](V, u)`. -/
theorem n77_ak7_Fricke {V : ℝ} (hV : 0 < V) (u : ℝ) :
    n77_ak7_Th0 (fun _ ↦ 1) (1 / (2 * V)) u = V / √2 * n77_ak7_ThD (fun _ ↦ 1) V u := by
  have hw : (0 : ℝ) < 1 / (2 * V) := by positivity
  set τ : ℂ := ((2 * V : ℝ) : ℂ) * I with hτdef
  have hτ : 0 < τ.im := by simp [hτdef]; linarith
  have hneg : -1 / τ = ((1 / (2 * V) : ℝ) : ℂ) * I := by
    rw [hτdef]; have : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    push_cast; field_simp; rw [Complex.I_sq]
  have S := siegel_S 3 4 (by norm_num) (by norm_num) (n77_ak7_cu u) (n77_ak7_cu_form u)
    n77_ak7_a n77_ak7_b τ hτ
  rw [hneg] at S
  have hnorm : ‖τ‖ = 2 * V := by
    rw [hτdef, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg]
    linarith
  have hB : Bf 3 4 n77_ak7_a n77_ak7_b = 1 / 24 := by
    simp only [Bf, n77_ak7_a, n77_ak7_b]; norm_num
  rw [hnorm, hB, hτdef] at S
  simp only [n77_ak7_termL, n77_ak7_termR] at S
  simp only [n77_ak7_lR_exp] at S
  -- the left side as a real part
  set FL := fun n : ℤ × ℤ ↦ n77_ak7_f (1 / (2 * V)) u (n77_ak7_l0 n) (n77_ak7_l0c n)
  set FR := fun m : ℤ × ℤ ↦ n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m)
  set zL := fun n : ℤ × ℤ ↦ (FL n : ℂ) *
    cexp (2 * π * I * (((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2 : ℝ) : ℂ))
  set zR := fun m : ℤ × ℤ ↦ (FR m : ℂ) * cexp (2 * π * I * (((4 * m.1 - 1) / 24 : ℝ) : ℂ))
  have sL : Summable zL := Summable.of_norm_bounded (n77_ak7_summable_L hw u) fun n ↦ by
    simp only [zL]; rw [n77_ak7_norm_ofReal_mul_cexp (n77_ak7_f_pos _ _ _ _).le]
  have sR : Summable zR := Summable.of_norm_bounded (n77_ak7_summable_R hV u) fun m ↦ by
    simp only [zR]; rw [n77_ak7_norm_ofReal_mul_cexp (n77_ak7_f_pos _ _ _ _).le]
  have eL : ∀ n, n77_ak7_phi0 n * (fun _ ↦ (1 : ℝ)) (n77_ak7_N0 n) * FL n =
      ((√2 : ℂ) * (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)) * zL n)).re := by
    intro n
    have : (√2 : ℂ) * (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)) * zL n) =
        ((√2 * FL n : ℝ) : ℂ) * cexp (2 * π * I *
          ((1 / 12 + ((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2) : ℝ) : ℂ)) := by
      simp only [zL]
      rw [show 2 * (π : ℂ) * I * ((1 / 12 + ((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2) : ℝ) : ℂ) =
        2 * π * I * ((1 / 12 : ℝ) : ℂ) + 2 * π * I * (((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2 : ℝ) : ℂ)
        by push_cast; ring, Complex.exp_add]
      push_cast; ring
    rw [this, n77_ak7_re_mul_cexp,
      show 2 * π * (1 / 12 + ((1 + 6 * (n.1 : ℝ)) / 24 + n.2 / 2)) =
        π * (2 * ((n.1 + 2 * n.2 : ℤ) : ℝ) + 1) / 4 by push_cast; ring,
      n77_ak7_cos8, n77_ak7_chi_add_two_mul, n77_ak7_phi0]
    have := n77_ak7_s2sq
    linear_combination (-(FL n) * n77_ak7_chi n.1 * n77_ak7_par n.2 / 2) * this
  have eR : ∀ m, V / √2 * (n77_ak7_eps6 m.1 * FR m) =
      ((√2 : ℂ) * (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)) *
        (((2 * V / √(3 * 4) : ℝ) : ℂ) * cexp (2 * π * I * ((1 / 24 : ℝ) : ℂ)) * zR m))).re := by
    intro m
    have : (√2 : ℂ) * (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)) *
        (((2 * V / √(3 * 4) : ℝ) : ℂ) * cexp (2 * π * I * ((1 / 24 : ℝ) : ℂ)) * zR m)) =
        ((√2 * (2 * V / √(3 * 4)) * FR m : ℝ) : ℂ) * cexp (2 * π * I *
          ((1 / 12 + 1 / 24 + (4 * m.1 - 1) / 24 : ℝ) : ℂ)) := by
      simp only [zR]
      rw [show 2 * (π : ℂ) * I * ((1 / 12 + 1 / 24 + (4 * m.1 - 1) / 24 : ℝ) : ℂ) =
        2 * π * I * ((1 / 12 : ℝ) : ℂ) + 2 * π * I * ((1 / 24 : ℝ) : ℂ) +
          2 * π * I * (((4 * m.1 - 1) / 24 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_add]
      push_cast; ring
    rw [this, n77_ak7_re_mul_cexp,
      show 2 * π * (1 / 12 + 1 / 24 + (4 * (m.1 : ℝ) - 1) / 24) =
        π * (2 * (m.1 : ℝ) + 1) / 6 by ring, n77_ak7_cos6]
    have h12 : √(3 * 4 : ℝ) = 2 * √3 := by
      rw [show (3 * 4 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h12]
    have h2 := n77_ak7_s2_pos.ne'
    have h3 := n77_ak7_s3_pos.ne'
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have k1 : √2 * (2 * V / (2 * √3)) * (√3 / 2) = √2 * V / 2 := by field_simp
    have k2 : √2 * V / 2 = V / √2 := by
      rw [eq_div_iff h2]; linear_combination (V / 2) * hs
    rw [← k2, ← k1]; ring
  -- combine
  have hL : HasSum (fun n ↦ n77_ak7_phi0 n * (fun _ ↦ (1 : ℝ)) (n77_ak7_N0 n) * FL n)
      ((√2 : ℂ) * (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)) * ∑' n, zL n)).re := by
    have := ((sL.hasSum.mul_left (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)))).mul_left
      (√2 : ℂ)).mapL Complex.reCLM
    exact this.congr_fun fun n ↦ by rw [eL n]; rfl
  have hR : HasSum (fun m ↦ V / √2 * (n77_ak7_eps6 m.1 * FR m))
      ((√2 : ℂ) * (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)) *
        (((2 * V / √(3 * 4) : ℝ) : ℂ) * cexp (2 * π * I * ((1 / 24 : ℝ) : ℂ)) *
          ∑' m, zR m))).re := by
    have := (((sR.hasSum.mul_left (((2 * V / √(3 * 4) : ℝ) : ℂ) *
      cexp (2 * π * I * ((1 / 24 : ℝ) : ℂ)))).mul_left
      (cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ)))).mul_left (√2 : ℂ)).mapL Complex.reCLM
    exact this.congr_fun fun m ↦ by rw [eR m]; rfl
  have hS : ∑' n, zL n = ((2 * V / √(3 * 4) : ℝ) : ℂ) * cexp (2 * π * I * ((1 / 24 : ℝ) : ℂ)) *
      ∑' m, zR m := by
    simp only [zL, zR, FL, FR]; rw [S]
  rw [hS] at hL
  rw [n77_ak7_Th0, hL.tsum_eq, ← hR.tsum_eq, tsum_mul_left, (n77_ak7_dual_eq hV u).tsum_eq]

end MockTheta.N77
