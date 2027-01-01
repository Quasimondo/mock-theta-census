module

public import MockTheta.N27DSeries
public import MockTheta.N21Thm17
import Mathlib.Tactic

/-!
# Theorem 20 of v30: the matrix of state integrals as `𝐉̃⁻¹·Δ·𝐉`

Notation of v12, v30 (`MockTheta.N21`): `Im x > 0`, `b = √x`, `q = e(x)`, `p = e(−1/(2x))`,
`q^α = e(αx)`, `p^α = e(α·(−1/x)/2)`, `I`, `J` the state and kernel integrals on
`L = e^{−iδ}ℝ`, `0 < δ < π/2 − arg b`. For `a ∈ ℂ`, `ζ = e^{πia}`, `z = ζ²`, `ζ̃ = e^{πia/x}`,
`T = p·ζ̃²`:

* `n27_d_S`: `𝐒 = [1, 𝒥(a), 𝒥(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)]`;
* `n27_d_Jq`, `n27_d_Jt`, `n27_d_Del`: the `q`-frame `𝐉`, the dual frame `𝐉̃`, `Δ = diag(1, δ, δ)`;
* `n27_d_i0_eq`, `n27_d_i1_eq`: rows 2 and 3 of `𝐒` by Theorem C (in the form of Theorem Z);
* `n27_d_rows23`: `𝐉̃·𝐒 = Δ·𝐉` (rows 2, 3 by Lemma W in the base `p²`, row 1 by the strip form
  of Theorem Z);
* `n27_d_del_eq`: `δ = (e^{πi/4}/(2b))·q^{−5/24}·p^{1/24}·e^{−πia − πia²/(2x)}`;
* `n27_d_det_S_eq`: `det 𝐒 = −(i/(2x))·q^{−7/6}·p^{7/12}·e^{−3πia + πia/x − πia²/x}`;
* `n27_theorem20`: Theorem 20 of v30.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 QSeries.Modular QSeries.Analytic

/-- The prefactor `i·P·e^{−πia}` of the entries of `𝐒` (v30 §0, item 2). -/
def n27_d_pre (x a : ℂ) : ℂ := I * n21_P x * cexp (-(π * I * a))
/-- `𝒥(a) = i·P·e^{−πia}·J(a/b)`, `J` the kernel integral on `L = e^{−iδ}ℝ`. -/
def n27_d_cJ (x : ℂ) (δ : ℝ) (a : ℂ) : ℂ := n27_d_pre x a * n21_J x δ (a / z9_b x)
/-- `𝒾₀(a) = i·P·e^{−πia}·I(a/b)`. -/
def n27_d_i0 (x : ℂ) (δ : ℝ) (a : ℂ) : ℂ := n27_d_pre x a * n21_I x δ (a / z9_b x)
/-- `𝒾₁(a) = i·P·e^{−πia}·I((a − 1)/b)`. -/
def n27_d_i1 (x : ℂ) (δ : ℝ) (a : ℂ) : ℂ := n27_d_pre x a * n21_I x δ ((a - 1) / z9_b x)
/-- The Jacobi factor `δ(a, x) = i·P·c·e^{−πia − πia²/(2x)}` (v30 §2.1). -/
def n27_d_del (x a : ℂ) : ℂ :=
  I * n21_P x * n21_c x * cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x))
/-- `μ = q^{−3/4}·ζ⁻¹`, `ζ = e^{πia}`. -/
def n27_d_mu (x a : ℂ) : ℂ := qOf (-(3 * x / 4)) * (cexp (π * I * a))⁻¹
/-- `T = p·z̃ = p·e^{2πia/x}`. -/
def n27_d_T (x a : ℂ) : ℂ := n21_p x * cexp (2 * π * I * a / x)
/-- `𝐒(a, x) = [1, 𝒥(a), 𝒥(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)]` (v30 §0). -/
def n27_d_S (x : ℂ) (δ : ℝ) (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n27_d_cJ x δ a, n27_d_cJ x δ (a + x);
    0, n27_d_i0 x δ a, n27_d_i0 x δ (a + x);
    0, n27_d_i1 x δ a, n27_d_i1 x δ (a + x)]
/-- The `q`-frame `𝐉(ζ; q) = [1, F(z), F(zq); 0, H(ζ), μH(ζq^{1/2}); 0, H(−ζ), −μH(−ζq^{1/2})]`,
`z = e^{2πia}`, `ζ = e^{πia}`, `q^{1/2} = e(x/2)`, `H = H(·; q)` (v30 §2.1). -/
def n27_d_Jq (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n21_F (qOf x) (cexp (2 * π * I * a)), n21_F (qOf x) (cexp (2 * π * I * a) * qOf x);
    0, n21_H x (cexp (π * I * a)), n27_d_mu x a * n21_H x (cexp (π * I * a) * qOf (x / 2));
    0, n21_H x (-cexp (π * I * a)), -(n27_d_mu x a * n21_H x (-(cexp (π * I * a) * qOf (x / 2))))]
/-- The dual frame `𝐉̃(ζ̃; p) = [1, pT𝒲(p²T), −𝒲(T); 0, H̃_e(ζ̃p²), ζ̃⁻¹p^{−1/2}H̃_o(ζ̃p);
0, H̃_o(ζ̃p²), ζ̃⁻¹p^{−1/2}H̃_e(ζ̃p)]`, `ζ̃ = e^{πia/x}`, `H̃ = H(·; p²)`, `p^{1/2} = e(−1/(4x))`
(v30 §2.1). -/
def n27_d_Jt (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n21_p x * n27_d_T x a * n21_W (n21_p x) (n21_p x ^ 2 * n27_d_T x a),
      -n21_W (n21_p x) (n27_d_T x a);
    0, n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2),
      (cexp (π * I * a / x))⁻¹ * (qOf (1 / 2 * (-1 / x) / 2))⁻¹ *
        n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x);
    0, n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2),
      (cexp (π * I * a / x))⁻¹ * (qOf (1 / 2 * (-1 / x) / 2))⁻¹ *
        n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x)]
/-- `Δ(a, x) = diag(1, δ, δ)`. -/
def n27_d_Del (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, n27_d_del x a, 0; 0, 0, n27_d_del x a]

variable {x : ℂ} {δ : ℝ}

lemma n27_d_i0_eq (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_i0 x δ a = n27_d_del x a *
      (n21_H x (cexp (π * I * a)) * n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x) -
        n21_H x (-cexp (π * I * a)) * n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x)) := by
  obtain ⟨-, -, -, h4, h5, -, -⟩ := n21_thmZ hx hδ hδ' a
  have e : cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) =
      cexp (-(π * I * a)) * cexp (-(π * I * a ^ 2 / (2 * x))) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [n27_d_i0, n27_d_pre, n27_d_del, h4, h5, e]
  simp only [n21_He, n21_Ho]
  ring

/-- Row 3 of `𝐒`: `𝒾₁(a) = δ·ζ̃p^{1/2}·[H(−ζ)H̃_e(ζ̃p²) − H(ζ)H̃_o(ζ̃p²)]`. -/
lemma n27_d_i1_eq (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_i1 x δ a = n27_d_del x a * (cexp (π * I * a / x) * qOf (1 / 2 * (-1 / x) / 2)) *
      (n21_H x (-cexp (π * I * a)) * n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2) -
        n21_H x (cexp (π * I * a)) * n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)) := by
  have hx0 := z9_ne_zero hx
  obtain ⟨-, -, -, h4, h5, -, -⟩ := n21_thmZ hx hδ hδ' (a - 1)
  obtain ⟨-, -, -, -, -, -, s1, s2⟩ := n21_thmZ hx hδ hδ' a
  have e : cexp (-(π * I * (a - 1) ^ 2 / (2 * x))) = cexp (-(π * I * a ^ 2 / (2 * x))) *
      (cexp (π * I * a / x) * qOf (1 / 2 * (-1 / x) / 2)) := by
    rw [qOf, ← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
  have e2 : cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) =
      cexp (-(π * I * a)) * cexp (-(π * I * a ^ 2 / (2 * x))) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [n27_d_i1, n27_d_pre, n27_d_del, h4, h5, e, e2, s1, s2,
    show cexp (π * I * a / x) * n21_p x * n21_p x = cexp (π * I * a / x) * n21_p x ^ 2 by ring]
  simp only [n21_He, n21_Ho, neg_neg]
  ring

/-- The substitution `a → a + x`. -/
lemma n27_d_shift (hx : 0 < x.im) (a : ℂ) :
    cexp (π * I * (a + x)) = cexp (π * I * a) * qOf (x / 2) ∧
    cexp (π * I * (a + x) / x) = -cexp (π * I * a / x) ∧
    cexp (2 * π * I * (a + x)) = cexp (2 * π * I * a) * qOf x ∧
    n27_d_T x (a + x) = n27_d_T x a ∧
    n27_d_del x (a + x) = n27_d_del x a * n27_d_mu x a := by
  have hx0 := z9_ne_zero hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qOf, ← Complex.exp_add]; congr 1; ring
  · rw [show π * I * (a + x) / x = π * I * a / x + π * I by field_simp, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  · rw [qOf, ← Complex.exp_add]; congr 1; ring
  · rw [n27_d_T, n27_d_T, show 2 * π * I * (a + x) / x = 2 * π * I * a / x + 2 * π * I by
      field_simp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have e : cexp (-(π * I * (a + x)) - π * I * (a + x) ^ 2 / (2 * x)) =
        cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) *
          (cexp (2 * π * I * -(3 * x / 4)) * cexp (-(π * I * a))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
    rw [n27_d_del, n27_d_del, n27_d_mu, qOf, ← Complex.exp_neg, e]
    ring

/-- Lemma W of v30 in the base `p²`: `H̃_e(ζ̃p)H̃_e(ζ̃p²) − H̃_o(ζ̃p)H̃_o(ζ̃p²) = 1`. -/
lemma n27_d_lemmaW_dual (hx : 0 < x.im) (a : ℂ) :
    n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x) *
        n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2) -
      n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x) *
        n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2) = 1 := by
  have h := (n27_d_lemmaW_H (z9_im_neg_inv hx) (cexp (π * I * a / x) * n21_p x)).2
  have hp : cexp (π * I * (-1 / x)) = n21_p x := by rw [n21_p, qOf]; congr 1; ring
  rwa [hp, show cexp (π * I * a / x) * n21_p x * n21_p x =
    cexp (π * I * a / x) * n21_p x ^ 2 by ring] at h

/-- `𝐉̃·𝐒 = Δ·𝐉` (the matrix identity of Theorem 20). -/
lemma n27_d_rows23 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_Jt x a * n27_d_S x δ a = n27_d_Del x a * n27_d_Jq x a := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := n27_d_shift hx a
  have hW := n27_d_lemmaW_dual hx a
  have z0 : cexp (π * I * a / x) ≠ 0 := Complex.exp_ne_zero _
  have q0 : qOf (1 / 2 * (-1 / x) / 2) ≠ 0 := qOf_ne_zero _
  have hz := mul_inv_cancel₀ z0
  have hq := mul_inv_cancel₀ q0
  obtain ⟨-, -, F1, -, -, -, -⟩ := n21_thmZ hx hδ hδ' a
  obtain ⟨-, -, F2, -, -, -, -⟩ := n21_thmZ hx hδ hδ' (a + x)
  have i0a := n27_d_i0_eq hx hδ hδ' a
  have i1a := n27_d_i1_eq hx hδ hδ' a
  have i0b := n27_d_i0_eq hx hδ hδ' (a + x)
  have i1b := n27_d_i1_eq hx hδ hδ' (a + x)
  rw [s1, s2, s5] at i0b i1b
  simp only [neg_mul, n21_He_neg, n21_Ho_neg] at i0b i1b
  simp only [one_div] at i1a i1b hq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [n27_d_Jt, n27_d_S, n27_d_Del, n27_d_Jq, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta, Matrix.cons_val, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply,
      add_zero, zero_add, mul_neg, neg_mul, mul_one, one_mul, mul_zero, zero_mul, neg_zero, one_div]
  · unfold n27_d_cJ n27_d_i0 n27_d_i1 n27_d_pre n27_d_T
    rw [F1]; ring
  · unfold n27_d_cJ n27_d_i0 n27_d_i1 n27_d_pre n27_d_T
    unfold n27_d_T at s4
    rw [← s3, F2, s4]; ring
  · rw [i0a, i1a]
    set Hz := n21_H x (cexp (π * I * a))
    set Hm := n21_H x (-cexp (π * I * a))
    set Hq := n21_H x (cexp (π * I * a) * qOf (x / 2))
    set Hmq := n21_H x (-(cexp (π * I * a) * qOf (x / 2)))
    set E1 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set O1 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set E2 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set O2 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set z := cexp (π * I * a / x)
    set s := qOf (2⁻¹ * (-1 / x) / 2)
    set d := n27_d_del x a
    set m := n27_d_mu x a
    linear_combination (Hz*d) * hW + (O1*d*s*s⁻¹*(E2*Hm - Hz*O2)) * hz +
      (O1*d*(E2*Hm - Hz*O2)) * hq
  · rw [i0b, i1b]
    set Hz := n21_H x (cexp (π * I * a))
    set Hm := n21_H x (-cexp (π * I * a))
    set Hq := n21_H x (cexp (π * I * a) * qOf (x / 2))
    set Hmq := n21_H x (-(cexp (π * I * a) * qOf (x / 2)))
    set E1 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set O1 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set E2 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set O2 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set z := cexp (π * I * a / x)
    set s := qOf (2⁻¹ * (-1 / x) / 2)
    set d := n27_d_del x a
    set m := n27_d_mu x a
    linear_combination (Hq*d*m) * hW + (-O1*d*m*s*s⁻¹*(E2*Hmq + Hq*O2)) *
      hz + (-O1*d*m*(E2*Hmq + Hq*O2)) * hq
  · rw [i0a, i1a]
    set Hz := n21_H x (cexp (π * I * a))
    set Hm := n21_H x (-cexp (π * I * a))
    set Hq := n21_H x (cexp (π * I * a) * qOf (x / 2))
    set Hmq := n21_H x (-(cexp (π * I * a) * qOf (x / 2)))
    set E1 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set O1 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set E2 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set O2 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set z := cexp (π * I * a / x)
    set s := qOf (2⁻¹ * (-1 / x) / 2)
    set d := n27_d_del x a
    set m := n27_d_mu x a
    linear_combination (Hm*d*s*s⁻¹*z*z⁻¹) * hW + (-d*s*s⁻¹*(E1*Hz*O2 -
      Hm*O1*O2 - Hm)) * hz + (-d*(E1*Hz*O2 - Hm*O1*O2 - Hm)) * hq
  · rw [i0b, i1b]
    set Hz := n21_H x (cexp (π * I * a))
    set Hm := n21_H x (-cexp (π * I * a))
    set Hq := n21_H x (cexp (π * I * a) * qOf (x / 2))
    set Hmq := n21_H x (-(cexp (π * I * a) * qOf (x / 2)))
    set E1 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set O1 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set E2 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set O2 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set z := cexp (π * I * a / x)
    set s := qOf (2⁻¹ * (-1 / x) / 2)
    set d := n27_d_del x a
    set m := n27_d_mu x a
    linear_combination (-Hmq*d*m*s*s⁻¹*z*z⁻¹) * hW +
      (-d*m*s*s⁻¹*(E1*Hq*O2 + Hmq*O1*O2 + Hmq)) * hz + (-d*m*(E1*Hq*O2 + Hmq*O1*O2 +
      Hmq)) * hq

/-- `δ = (e^{πi/4}/(2b))·q^{−5/24}·p^{1/24}·e^{−πia − πia²/(2x)}` (by `n21_m_P`). -/
lemma n27_d_del_eq (hx : 0 < x.im) (a : ℂ) :
    n27_d_del x a = cexp (π * I / 4) / (2 * z9_b x) * qOf (-(5 * x / 24)) *
      qOf (1 / 24 * (-1 / x) / 2) * cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have e1 : I * cexp (-(π * I / 4)) = cexp (π * I / 4) := by
    have h : cexp (π * I / 4) = cexp (π / 2 * I) * cexp (-(π * I / 4)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h, exp_pi_div_two_mul_I]
  have e2 : qOf (-x / 6) * qOf (-x / 24) = qOf (-(5 * x / 24)) := by
    rw [← qOf_add]; congr 1; ring
  have e3 : qOf (1 / (48 * x)) * qOf (-1 / x / 24) = qOf (1 / 24 * (-1 / x) / 2) := by
    rw [← qOf_add]; congr 1; field_simp; ring
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  rw [n27_d_del, n21_m_P hx, n21_c, ← e1, ← e2, ← e3, ← h2]
  field_simp

/-- `det 𝐒 = 𝒾₀(a)𝒾₁(a+x) − 𝒾₀(a+x)𝒾₁(a)`. -/
lemma n27_d_det_S (x : ℂ) (δ : ℝ) (a : ℂ) :
    (n27_d_S x δ a).det =
      n27_d_i0 x δ a * n27_d_i1 x δ (a + x) - n27_d_i0 x δ (a + x) * n27_d_i1 x δ a := by
  simp [n27_d_S, Matrix.det_fin_three]

/-- The exponentials of `det 𝐒`. -/
lemma n27_d_det_exp (hx0 : x ≠ 0) (a : ℂ) :
    cexp (π * I / 4) ^ 2 * qOf (-(5 * x / 24)) ^ 2 * qOf (1 / 24 * (-1 / x) / 2) ^ 2 *
      cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) ^ 2 * qOf (-(3 * x / 4)) *
      cexp (-(π * I * a)) * (cexp (π * I * a / x) * qOf (1 / 2 * (-1 / x) / 2)) =
      cexp (π / 2 * I) * qOf (-(7 * x / 6)) * qOf (7 / 12 * (-1 / x) / 2) *
        cexp (-(3 * π * I * a) + π * I * a / x - π * I * a ^ 2 / x) := by
  unfold qOf
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; field_simp; push_cast; ring

/-- `det 𝐒 = −(i/(2x))·q^{−7/6}·p^{7/12}·e^{−3πia + πia/x − πia²/x}`. -/
lemma n27_d_det_S_eq (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    (n27_d_S x δ a).det = -(I / (2 * x)) * qOf (-(7 * x / 6)) * qOf (7 / 12 * (-1 / x) / 2) *
      cexp (-(3 * π * I * a) + π * I * a / x - π * I * a ^ 2 / x) := by
  have hx0 := z9_ne_zero hx
  have hb2 := z9_b_sq hx
  obtain ⟨s1, s2, -, -, s5⟩ := n27_d_shift hx a
  have hW := n27_d_lemmaW_dual hx a
  have hWq := (n27_d_lemmaW_H hx (cexp (π * I * a))).1
  rw [show cexp (π * I * x) = qOf (x / 2) by rw [qOf]; congr 1; ring] at hWq
  have i0a := n27_d_i0_eq hx hδ hδ' a
  have i1a := n27_d_i1_eq hx hδ hδ' a
  have i0b := n27_d_i0_eq hx hδ hδ' (a + x)
  have i1b := n27_d_i1_eq hx hδ hδ' (a + x)
  rw [s1, s2, s5] at i0b i1b
  simp only [neg_mul, n21_He_neg, n21_Ho_neg] at i0b i1b
  have h1 : (n27_d_S x δ a).det = -2 * n27_d_del x a ^ 2 * n27_d_mu x a *
      (cexp (π * I * a / x) * qOf (1 / 2 * (-1 / x) / 2)) := by
    rw [n27_d_det_S, i0a, i1a, i0b, i1b]
    set Hz := n21_H x (cexp (π * I * a))
    set Hm := n21_H x (-cexp (π * I * a))
    set Hq := n21_H x (cexp (π * I * a) * qOf (x / 2))
    set Hmq := n21_H x (-(cexp (π * I * a) * qOf (x / 2)))
    set E1 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set O1 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x)
    set E2 := n21_He (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set O2 := n21_Ho (-1 / x) (cexp (π * I * a / x) * n21_p x ^ 2)
    set z := cexp (π * I * a / x)
    set s := qOf (1 / 2 * (-1 / x) / 2)
    set d := n27_d_del x a
    set m := n27_d_mu x a
    linear_combination (-d ^ 2 * m * s * z * (Hm * Hq + Hmq * Hz)) * hW - (d ^ 2 * m * s * z) * hWq
  have hE := n27_d_det_exp hx0 a
  rw [exp_pi_div_two_mul_I] at hE
  rw [h1, n27_d_del_eq hx, n27_d_mu, ← Complex.exp_neg,
    show (cexp (π * I / 4) / (2 * z9_b x) * qOf (-(5 * x / 24)) * qOf (1 / 24 * (-1 / x) / 2) *
      cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x))) ^ 2 =
      cexp (π * I / 4) ^ 2 * qOf (-(5 * x / 24)) ^ 2 * qOf (1 / 24 * (-1 / x) / 2) ^ 2 *
        cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) ^ 2 / (4 * z9_b x ^ 2) by ring, hb2]
  linear_combination (-2 / (4 * x)) * hE

/-- `det 𝐉̃ = ζ̃⁻¹p^{−1/2}` (Lemma W). -/
lemma n27_d_det_Jt (hx : 0 < x.im) (a : ℂ) :
    (n27_d_Jt x a).det = (cexp (π * I * a / x))⁻¹ * (qOf (1 / 2 * (-1 / x) / 2))⁻¹ := by
  have hW := n27_d_lemmaW_dual hx a
  simp only [n27_d_Jt, Matrix.det_fin_three]
  simp
  linear_combination ((cexp (π * I * a / x))⁻¹ * (qOf (2⁻¹ * (-1 / x) / 2))⁻¹) * hW

/-- **Theorem 20** of v30. For `Im x > 0` and every `a ∈ ℂ`: `𝐉̃(a; x)·𝐒(a, x) = Δ(a, x)·𝐉(a; x)`,
that is `𝐒 = 𝐉̃⁻¹·Δ·𝐉`; here `δ = i·P·c·e^{−πia − πia²/(2x)} =
(e^{πi/4}/(2b))·q^{−5/24}·p^{1/24}·e^{−πia − πia²/(2x)}`. Moreover
`det 𝐒 = 𝒾₀(a)𝒾₁(a+x) − 𝒾₀(a+x)𝒾₁(a) = −(i/(2x))·q^{−7/6}·p^{7/12}·e^{−3πia + πia/x − πia²/x}`.

Scope: `𝐒`, `𝐉`, `𝐉̃`, `Δ` are `n27_d_S`, `n27_d_Jq`, `n27_d_Jt`, `n27_d_Del` (3 × 3 matrices
over `ℂ`); `I`, `J` are `n21_I x δ`, `n21_J x δ` on `L = e^{−iδ}ℝ` for any
`0 < δ < π/2 − arg b`; `P`, `c` are `n21_P x`, `n21_c x`; `F = n21_F (qOf x)`,
`𝒲 = n21_W (n21_p x)`, `H = n21_H x`, `H̃ = n21_H (−1/x)` with its parts `n21_He`, `n21_Ho`;
`q^α = qOf (α·x)`, `p^α = qOf (α·(−1/x)/2)`, `p^{−1/2}` is written `(p^{1/2})⁻¹`; the inverse is
`Matrix.inv` (`det 𝐉̃ = ζ̃⁻¹p^{−1/2} ≠ 0`). The value of `δ` (stated with the definition of `Δ`
in §2.1 of the text) is included.
[formalises: v30 Theorem 20] -/
theorem n27_theorem20 {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_Jt x a * n27_d_S x δ a = n27_d_Del x a * n27_d_Jq x a ∧
    n27_d_S x δ a = (n27_d_Jt x a)⁻¹ * n27_d_Del x a * n27_d_Jq x a ∧
    n27_d_del x a = cexp (π * I / 4) / (2 * z9_b x) * qOf (-(5 * x / 24)) *
      qOf (1 / 24 * (-1 / x) / 2) * cexp (-(π * I * a) - π * I * a ^ 2 / (2 * x)) ∧
    (n27_d_S x δ a).det =
      n27_d_i0 x δ a * n27_d_i1 x δ (a + x) - n27_d_i0 x δ (a + x) * n27_d_i1 x δ a ∧
    (n27_d_S x δ a).det = -(I / (2 * x)) * qOf (-(7 * x / 6)) * qOf (7 / 12 * (-1 / x) / 2) *
      cexp (-(3 * π * I * a) + π * I * a / x - π * I * a ^ 2 / x) := by
  have h := n27_d_rows23 hx hδ hδ' a
  have hdet : IsUnit (n27_d_Jt x a).det := by
    rw [n27_d_det_Jt hx]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _))
      (inv_ne_zero (qOf_ne_zero _)))
  refine ⟨h, ?_, n27_d_del_eq hx a, n27_d_det_S x δ a, n27_d_det_S_eq hx hδ hδ' a⟩
  rw [Matrix.mul_assoc, ← h, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

end MockTheta.N27
