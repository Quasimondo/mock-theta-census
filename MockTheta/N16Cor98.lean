module

public import MockTheta.N15T244
public import MockTheta.Z8Thm241
public import MockTheta.Z10Thm241c
import Mathlib.Tactic

/-!
# v233 Corollary 98: the amplitude of v231 is an entry of the Rogers–Ramanujan representation

For odd `m`, `gcd(h, m) = 1`, `ζ = e(h/m)`, `𝔤 = 𝔤(y)` and `A = A(h/m; 1)` the quantities of
Theorem 241 of v231 at `z = 1` (`w = 1/φ`, `y^m = 1/φ`), and `γ = (−h −d; m −c)` as in
Theorem 244 of v233:

* `n16_cor98_a`: `|𝔤A| = (m/2)^{1/2}|ϱ(γ)₁₁|/((2/√5)s₂)`;
* `n16_cor98`: the whole corollary, with the four values of `|𝔤A|(2/m)^{1/2}` and
  `A = 0 ⟺ 5 ∣ m and h ≡ ±2 (mod 5)`.

The proof is the one of the text: Theorem 241 (a) at `z = 1` (`Z8.theorem241_a_one`) and
Theorem 244 (`N15.n15_t244`) give two asymptotic forms of `ψ₁(ζe^{−t})`; dividing by
`(π/(mt))^{1/2}e^{π²/(60m²t)}` and letting `t → 0⁺` gives `(2/(mβ))^{1/2}|𝔤A| = |ϱ(γ)₁₁|`, and
`β^{−1/2} = (2/√5)s₂`.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix ModularGroup
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N16

open N6 N15 MockTheta.V231 MockTheta.Z2 MockTheta.Z8 MockTheta.Z10 QSeries.Modular

/-- `ψ₁(q) = F(1; q)`. -/
lemma n16_psi1_eq (q : ℂ) : n6_c101_psi1 q = Fz 1 q := by
  rw [n6_c101_psi1, Fz]
  refine tsum_congr fun n ↦ ?_
  have h1 : qPochhammer (-q) q n = pochN q n := by
    unfold qPochhammer pochN
    refine prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  rw [h1, one_pow, one_mul]

/-- Two numbers that differ by at most `D√t` for all small `t > 0` are equal. -/
lemma n16_eq_of_le_sqrt {x y D t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → |x - y| ≤ D * √t) : x = y := by
  by_contra hne
  have hδ : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
  set δ := |x - y|
  set s := δ / (2 * (|D| + 1)) with hs
  have hD : 0 ≤ |D| := abs_nonneg D
  have hs0 : 0 < s := by positivity
  have ht : 0 < min t₀ (s ^ 2) := lt_min ht₀ (by positivity)
  have h1 := h _ ht (min_le_left _ _)
  have h2 : √(min t₀ (s ^ 2)) ≤ s := by
    rw [show s = √(s ^ 2) from (Real.sqrt_sq hs0.le).symm]
    exact Real.sqrt_le_sqrt (by rw [Real.sqrt_sq hs0.le]; exact min_le_right _ _)
  have h3 : D * √(min t₀ (s ^ 2)) ≤ |D| * s :=
    (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 hD)
  have h4 : |D| * s < δ := by
    have e : |D| * s = δ * (|D| / (2 * (|D| + 1))) := by rw [hs]; ring
    have h5 : |D| / (2 * (|D| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    rw [e]
    nlinarith
  linarith

/-- The comparison of the two asymptotic forms: if
`|κ·L(t)·a − e^{11t/60}·L(t)·b| ≤ C₁(t^{1/2}e^{π²/(60m²t)} + 1) + C₂` for small `t`, with
`L(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}`, then `κa = b`. -/
lemma n16_compare {m : ℕ} (hm : 0 < m) {a b κ C₁ C₂ t₁ : ℝ} (hb : 0 ≤ b) (ht₁ : 0 < t₁)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₁ →
      |κ * (√(π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) * a -
        Real.exp (11 * t / 60) * (√(π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) * b| ≤
        C₁ * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1) + C₂) : κ * a = b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  set r := √(m / π) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  refine n16_eq_of_le_sqrt (D := (2 * |C₁| + |C₂|) * r + b) (lt_min ht₁ one_pos)
    fun t ht htt ↦ ?_
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have h0 := h t ht (htt.trans (min_le_left _ _))
  set e := Real.exp (π ^ 2 / (60 * m ^ 2 * t)) with he
  set s := √(π / (m * t)) with hs
  set E := Real.exp (11 * t / 60) with hE
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsr : s * √t * r = 1 := by
    rw [hs, hr, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    rw [show π / (m * t) * t * (m / π) = 1 by field_simp, Real.sqrt_one]
  have htt' : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
  have hts : t ≤ √t := by nlinarith
  have hL : 0 < s * e := by positivity
  -- divide by `L = s·e`
  have e1 : κ * (s * e) * a - E * (s * e) * b = s * e * (κ * a - E * b) := by ring
  rw [e1, abs_mul, abs_of_pos hL] at h0
  have h1 : C₁ * (√t * e + 1) + C₂ ≤ |C₁| * (√t * e + 1) + |C₂| :=
    add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (le_abs_self _)
  have h2 : |C₁| * (√t * e + 1) + |C₂| ≤ s * e * ((2 * |C₁| + |C₂|) * r * √t) := by
    have e2 : s * e * ((2 * |C₁| + |C₂|) * r * √t) =
        (2 * |C₁| + |C₂|) * e * (s * √t * r) := by ring
    rw [e2, hsr, mul_one]
    have hC1 := abs_nonneg C₁
    have hC2 := abs_nonneg C₂
    have h3 : √t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
    have h4 : √t * e + 1 ≤ 2 * e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hC1, mul_le_mul_of_nonneg_left he1 hC2]
  have h5 : |κ * a - E * b| ≤ (2 * |C₁| + |C₂|) * r * √t :=
    le_of_mul_le_mul_left ((h0.trans h1).trans h2) hL
  have h6b : |11 * t / 60| = 11 * t / 60 := abs_of_pos (by positivity)
  have h6 : |E - 1| ≤ 2 * |11 * t / 60| := Real.abs_exp_sub_one_le (by rw [h6b]; linarith)
  rw [h6b] at h6
  have h7 : |κ * a - b| ≤ |κ * a - E * b| + |E - 1| * b := by
    have : κ * a - b = (κ * a - E * b) + (E - 1) * b := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hb]
  have h8 : |E - 1| * b ≤ √t * b :=
    mul_le_mul_of_nonneg_right (by linarith) hb
  linarith

lemma n16_sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `1/β = (1 + w)/(1 + 2w) = ((2/√5)s₂)²` for `w = 1/φ`. -/
lemma n16_beta : (1 + zf_wφ) / (1 + 2 * zf_wφ) = rrCosA ^ 2 := by
  rw [rrCosA_sq, zf_wφ]
  have h5 := n16_sqrt5_sq
  have h0 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  rw [div_eq_div_iff (by nlinarith) (by norm_num)]
  nlinarith

/-- `(2π/(m²tβ))^{1/2} = (2/m)^{1/2}·(2/√5)s₂·(π/(mt))^{1/2}`. -/
lemma n16_sqrt_K {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    √(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) =
      √(2 / m) * rrCosA * √(π / (m * t)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := zf_wφ_pos
  have hpi := Real.pi_pos
  have e : 2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ))) =
      2 / m * rrCosA ^ 2 * (π / (m * t)) := by
    rw [← n16_beta]; field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq rrCosA_pos.le]

/-- **Corollary 98 (a)** (v233): `|𝔤·A(h/m; 1)| = (m/2)^{1/2}·|ϱ(γ)₁₁|/((2/√5)·s₂)`.

[formalises: v233 Corollary 98 (a)]

Scope: `m` odd, `md + hc = 1` with `c` even (so `gcd(h, m) = 1`), `γ = (−h −d; m −c)`,
`ζ = e(h/m)`, `y` any real `y > 0` with `y^m = 1/φ` (`Z2.zf_wφ`); `𝔤` is `Z2.zf_g m ζ y`
(principal powers), `A = A(h/m; 1)` is `Z2.zf_Wc m ζ 1 y 0`, `ϱ` is
`QSeries.Modular.rrRho`. The proof is the one of the text, from Theorem 241 (a) of v231 at
`z = 1` (`Z8.theorem241_a_one`) and Theorem 244 of v233 (`N15.n15_t244`). -/
theorem n16_cor98_a {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1)
    (hc : Even c) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ =
      √(m / 2) * ‖rrRho γ 0 0‖ / (2 / √5 * Real.sin (2 * π / 5)) := by
  have hm0 := hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcop := n15_coprime hdet
  obtain ⟨C₁, t₁, ht₁, h241⟩ := theorem241_a_one hm hcop hζ hy0 hy
  obtain ⟨⟨E, C₂, t₂, ht₂, hE, hb⟩, -⟩ := n15_t244 hm hdet hc hγ hζ
  set GA := zf_g m ζ y * zf_Wc m ζ 1 y 0 with hGA
  have key : √(2 / m) * rrCosA * ‖GA‖ = ‖rrRho γ 0 0‖ := by
    refine n16_compare hm0 (norm_nonneg _) (lt_min ht₁ ht₂) (C₁ := C₁) (C₂ := C₂)
      fun t ht htt ↦ ?_
    have ha := h241 t ht (htt.trans (min_le_left _ _))
    have hb' := (hb t ht (htt.trans (min_le_right _ _))).2.1
    rw [n16_psi1_eq, Complex.ofReal_exp, Complex.ofReal_neg] at hb'
    have hn1 : ‖((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
        Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * GA‖ =
        √(2 / m) * rrCosA * (√(π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) * ‖GA‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        n16_sqrt_K hm0 ht]
      ring
    have hn2 : ‖qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t *
        rrRho γ 0 0‖ = Real.exp (11 * t / 60) *
          (√(π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) * ‖rrRho γ 0 0‖ := by
      rw [norm_mul, (hE t ht).2.1]
    rw [← hn1, ← hn2]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have := norm_sub_le_norm_sub_add_norm_sub
      (((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
        Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * GA)
      (Fz 1 (ζ * cexp (-(t : ℂ))))
      (qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t * rrRho γ 0 0)
    rw [norm_sub_rev] at ha
    linarith
  have hA := rrCosA_pos
  have h2 : (0 : ℝ) < √(2 / m) := Real.sqrt_pos.2 (by positivity)
  have h3 : √(m / 2) * √(2 / m) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (m : ℝ) / 2 * (2 / m) = 1 by field_simp,
      Real.sqrt_one]
  rw [← rrCosA_eq, ← key, eq_div_iff hA.ne']
  linear_combination -(rrCosA * ‖GA‖) * h3

lemma n16_sin_ratio : Real.sin (π / 5) / Real.sin (2 * π / 5) = 1 / ((1 + √5) / 2) := by
  have hA := rrCosA_pos
  have hB := rrCosB_pos
  have h5 := n16_sqrt5_sq
  have h0 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have e : Real.sin (π / 5) / Real.sin (2 * π / 5) = rrCosB / rrCosA := by
    rw [rrCosA_eq, rrCosB_eq]; field_simp
  rw [e, div_eq_div_iff hA.ne' (by positivity)]
  have h1 := rrCosA_sq
  have h2 := rrCosB_sq
  have h3 : (rrCosB * ((1 + √5) / 2)) ^ 2 = (1 * rrCosA) ^ 2 := by
    rw [mul_pow, h2, one_mul, h1]; nlinarith
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 h3

lemma n16_inv_cosA : 1 / (2 / √5 * Real.sin (2 * π / 5)) = √(√5 / ((1 + √5) / 2)) := by
  rw [← rrCosA_eq]
  have hA := rrCosA_pos
  have h5 := n16_sqrt5_sq
  have h0 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have e : √5 / ((1 + √5) / 2) = (1 / rrCosA) ^ 2 := by
    rw [one_div, inv_pow, rrCosA_sq]
    field_simp
    nlinarith
  rw [e, Real.sqrt_sq (by positivity)]

lemma n16_num : |√(√5 / ((1 + √5) / 2)) - 1.17557| < 1 / 10 ^ 5 := by
  have h5 := n16_sqrt5_sq
  have h0 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have e : √5 / ((1 + √5) / 2) = (5 - √5) / 2 := by
    field_simp
    nlinarith
  have l1 : (2.23606 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have l2 : √5 < (2.23607 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have l3 : (1.17556 : ℝ) < √((5 - √5) / 2) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have l4 : √((5 - √5) / 2) < (1.17558 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  rw [e, abs_lt]
  constructor <;> linarith

/-- **Corollary 98** (v233). Let `m` be odd, `gcd(h, m) = 1`, `𝔤`, `A = A(h/m; 1)` the
quantities of Theorem 241 of v231 at `z = 1` (`w = 1/φ`, `y = φ^{−1/m}`), `γ` as in Theorem 244.
(a) `|𝔤·A(h/m; 1)| = (m/2)^{1/2}·|ϱ(γ)₁₁|/((2/√5)·s₂)`. (b) `|𝔤·A|·(2/m)^{1/2}` is `1` for
`m ≡ ±1 (mod 5)`, `s₁/s₂ = 1/φ` for `m ≡ ±2 (mod 5)`, `1/((2/√5)s₂) = (√5/φ)^{1/2} = 1.17557`
for `5 ∣ m`, `h ≡ ±1 (mod 5)`, and `0` for `5 ∣ m`, `h ≡ ±2 (mod 5)`. (c) `A(h/m; 1) = 0` if
and only if `5 ∣ m` and `h ≡ ±2 (mod 5)`; the amplitude vanishes exactly where `ψ₁` is bounded
on the radius.

[formalises: v233 Corollary 98]

Scope: `m` odd, `md + hc = 1` with `c` even (so `gcd(h, m) = 1`; `h` a natural number),
`γ = (−h −d; m −c)`, `ζ = e(h/m)`, `y` any real `y > 0` with `y^m = 1/φ` (`Z2.zf_wφ`); `𝔤` is
`Z2.zf_g m ζ y` (principal powers), `A` is `Z2.zf_Wc m ζ 1 y 0`, `ϱ` is
`QSeries.Modular.rrRho`, `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`, `φ = (1 + √5)/2`. `1.17557` is a
value to five decimals (`|x − 1.17557| < 10⁻⁵`). Bounded on the radius means
`|ψ₁(ζe^{−t})| ≤ C` for `0 < t ≤ t₁`. (a) is proved as in the text from Theorem 241 (a) of v231
at `z = 1` (`Z8.theorem241_a_one`) and Theorem 244 of v233 (`N15.n15_t244`); (b) from (a) and
the table of Theorem 244; (c) from (a), (b) and `𝔤 ≠ 0`. -/
theorem n16_cor98 {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1)
    (hc : Even c) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ =
      √(m / 2) * ‖rrRho γ 0 0‖ / (2 / √5 * Real.sin (2 * π / 5)) ∧
    ((m % 5 = 1 ∨ m % 5 = 4 → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ * √(2 / m) = 1) ∧
      (m % 5 = 2 ∨ m % 5 = 3 → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ * √(2 / m) =
        Real.sin (π / 5) / Real.sin (2 * π / 5)) ∧
      (5 ∣ m → (h % 5 = 1 ∨ h % 5 = 4 → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ * √(2 / m) =
          1 / (2 / √5 * Real.sin (2 * π / 5))) ∧
        (h % 5 = 2 ∨ h % 5 = 3 → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ * √(2 / m) = 0)) ∧
      Real.sin (π / 5) / Real.sin (2 * π / 5) = 1 / ((1 + √5) / 2) ∧
      1 / (2 / √5 * Real.sin (2 * π / 5)) = √(√5 / ((1 + √5) / 2)) ∧
      |√(√5 / ((1 + √5) / 2)) - 1.17557| < 1 / 10 ^ 5) ∧
    (zf_Wc m ζ 1 y 0 = 0 ↔ 5 ∣ m ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∧
    ((∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C) ↔ zf_Wc m ζ 1 y 0 = 0) := by
  have hm0 := hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcop := n15_coprime hdet
  have ha := n16_cor98_a hm hdet hc hγ hζ hy0 hy
  obtain ⟨-, ⟨tb1, tb2, tb5⟩, hbd1, -⟩ := n15_t244 hm hdet hc hγ hζ
  have hA := rrCosA_pos
  have hB := rrCosB_pos
  have h3 : √(m / 2) * √(2 / m) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (m : ℝ) / 2 * (2 / m) = 1 by field_simp,
      Real.sqrt_one]
  have h2 : (0 : ℝ) < √(m / 2) := Real.sqrt_pos.2 (by positivity)
  rw [← rrCosA_eq] at ha
  have hmain : ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ * √(2 / m) = ‖rrRho γ 0 0‖ / rrCosA := by
    rw [ha]
    field_simp
    linear_combination ‖rrRho γ 0 0‖ * h3
  -- `𝔤 ≠ 0`
  have hy1 : y < 1 := by
    by_contra hge
    have h1 : 1 ≤ y ^ m := one_le_pow₀ (not_lt.1 hge)
    have h5 : (√5 : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [hy, zf_wφ] at h1
    linarith
  have hζp : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hcop
  have hg : zf_g m ζ y ≠ 0 :=
    z10_g_ne_zero hm hζp (by exact_mod_cast hy0.ne') (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]; exact hy1)
  have hzero : zf_Wc m ζ 1 y 0 = 0 ↔ ‖rrRho γ 0 0‖ = 0 := by
    constructor
    · intro h0
      rw [h0, mul_zero, norm_zero] at ha
      have : ‖rrRho γ 0 0‖ / rrCosA = 0 := by
        rcases mul_eq_zero.1 (by rw [← mul_div_assoc]; exact ha.symm :
          √(m / 2) * (‖rrRho γ 0 0‖ / rrCosA) = 0) with h | h
        · exact absurd h h2.ne'
        · exact h
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h hA.ne'
    · intro h0
      rw [h0, mul_zero, zero_div, norm_eq_zero] at ha
      exact (mul_eq_zero.1 ha).resolve_left hg
  have hc98 : zf_Wc m ζ 1 y 0 = 0 ↔ 5 ∣ m ∧ (h % 5 = 2 ∨ h % 5 = 3) := by
    rw [hzero]
    constructor
    · intro h0
      by_cases h5 : 5 ∣ m
      · refine ⟨h5, ?_⟩
        by_contra hneg
        have hh0 : h % 5 ≠ 0 := fun hh0 ↦ by
          have h1 : 5 ∣ Nat.gcd h m := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hh0) h5
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          omega
        have hc' : h % 5 = 1 ∨ h % 5 = 4 := by omega
        rw [((tb5 h5).1 hc').1] at h0
        exact one_ne_zero h0
      · exfalso
        have hc' : (m % 5 = 1 ∨ m % 5 = 4) ∨ (m % 5 = 2 ∨ m % 5 = 3) := by omega
        rcases hc' with hc' | hc'
        · rw [(tb1 hc').1, ← rrCosA_eq] at h0; exact hA.ne' h0
        · rw [(tb2 hc').1, ← rrCosB_eq] at h0; exact hB.ne' h0
    · rintro ⟨h5, hh⟩
      rw [((tb5 h5).2 hh).1, norm_zero]
  refine ⟨by rw [ha, ← rrCosA_eq], ⟨fun hc' ↦ ?_, fun hc' ↦ ?_, fun h5 ↦ ⟨fun hc' ↦ ?_,
    fun hc' ↦ ?_⟩, n16_sin_ratio, n16_inv_cosA, n16_num⟩, hc98, hbd1.trans hc98.symm⟩
  · rw [hmain, (tb1 hc').1, ← rrCosA_eq, div_self hA.ne']
  · rw [hmain, (tb2 hc').1, rrCosA_eq]
    have h0 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
    have hs : 0 < Real.sin (2 * π / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    field_simp
  · rw [hmain, ((tb5 h5).1 hc').1, ← rrCosA_eq]
  · rw [hmain, ((tb5 h5).2 hc').1, norm_zero, zero_div]

end MockTheta.N16
