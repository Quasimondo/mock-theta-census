module

public import MockTheta.N21CSeries
public import MockTheta.N21CFubini
import Mathlib.Tactic

/-!
# v12 Theorem C: the kernel-free state integral as a bilinear series

Notation of `MockTheta.N21Defs`. For `Im x > 0`, `u ∈ ℂ` and `0 < ν < ½`,

  `I(u) = c·e^{−πiu²/2}·D(u)` (`n21_Il_eq`),

where `I(u) = ∫ g_u(y) dy`, `g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y)`, over the line `{i(Mb + ν/b)}`
in the direction `−ib` (`n21_Il`), `D(u)` is the double series `n21_D` and
`c = 2^{−1/2}e^{−iπ/4}q^{−1/24}q̃^{1/24}` (`n21_c`).

Proof: `MockTheta.N21CFubini` gives `𝓡(u′) = (1 + i)·C_g·K₀·e^{−2πi(u′−c_b)² + 2πic_b²}·I(u)` at
`u′ = (c_b − iu)/2`, `𝓡` the closed form of Theorem 120 of v110. At this `u′` the variables of
`𝓡` are `Y = e^{πiub}`, `Ỹ = −p·e^{πiu/b}` (`n21_c_Y`, `n21_c_Yt`), so its bracket is `D(u)`
(`n21_c_bracket`, by `n21_D_eq_H`); the constants combine to `c·e^{−πiu²/2}` by
`K₀ = (−ix)^{−1/2}(q̃; q̃)_∞/(q; q)_∞` and the transformation of Dedekind's `η`
(`MockTheta.Z7.z7_Pq_div`): `c·(1 + i)·K₀ = 1` (`n21_c_const`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 MockTheta.Z7 MockTheta.V118C QSeries.Modular

variable {x : ℂ}

/-- At `u′ = (c_b − iu)/2`: `Y = i·q^{1/4}e^{−2πu′b} = e^{πiub}`. -/
lemma n21_c_Y (hx : 0 < x.im) (u : ℂ) :
    z7_Y x ((z7_cb x - I * u) / 2) = cexp (π * I * u * z9_b x) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hI : (I : ℂ) = cexp (π * I / 2) := by simpa using z9_pow_I 1
  rw [z7_Y, z7_r, z7_cb]
  nth_rewrite 1 [hI]
  rw [← Complex.exp_add, ← Complex.exp_add]
  refine congrArg cexp ?_
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  field_simp
  ring

/-- At `u′ = (c_b − iu)/2`: `Ỹ = −i·q̃^{1/4}e^{−2πu′/b} = −p·e^{πiu/b}`. -/
lemma n21_c_Yt (hx : 0 < x.im) (u : ℂ) :
    z7_Yt x ((z7_cb x - I * u) / 2) = -(n21_p x * cexp (π * I * u / z9_b x)) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hI : (-I : ℂ) = cexp (-(π * I / 2)) := by simpa using z9_pow_neg_I 1
  have hneg : -(n21_p x * cexp (π * I * u / z9_b x)) =
      cexp (π * I + 2 * π * I * (-1 / x / 2) + π * I * u / z9_b x) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, n21_p, qOf]; ring
  rw [hneg, z7_Yt, crt, z7_cb, hI, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-1, ?_⟩
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  push_cast
  field_simp
  ring

/-- The bracket of `𝓡(u′)` at `u′ = (c_b − iu)/2` is `D(u)`. -/
lemma n21_c_bracket (hx : 0 < x.im) (u : ℂ) :
    cE (z7_r x) (z7_Y x ((z7_cb x - I * u) / 2)) *
        cE (crt x) (z7_Yt x ((z7_cb x - I * u) / 2)) +
      cE (z7_r x) (z7_Y x ((z7_cb x - I * u) / 2)) *
        cO (crt x) (z7_Yt x ((z7_cb x - I * u) / 2)) +
      cO (z7_r x) (z7_Y x ((z7_cb x - I * u) / 2)) *
        cE (crt x) (z7_Yt x ((z7_cb x - I * u) / 2)) -
      cO (z7_r x) (z7_Y x ((z7_cb x - I * u) / 2)) *
        cO (crt x) (z7_Yt x ((z7_cb x - I * u) / 2)) = n21_D x u := by
  rw [(n21_D_eq_H hx u).2, n21_c_Y hx, n21_c_Yt hx, n21_He, n21_Ho, n21_c_H_eq, n21_c_H_eq,
    n21_c_H_eq, n21_c_H_eq, ← n21_c_crt_eq]
  simp only [cE, cO, neg_neg]
  ring

/-- `(−ix)^{1/2} = b·(1 − i)/√2`. -/
lemma n21_c_cpow_neg_I (hx : 0 < x.im) :
    (-I * x) ^ (1 / 2 : ℂ) = z9_b x * (1 - I) / (√2 : ℝ) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hre : 0 < (z9_b x * (1 - I) / (√2 : ℝ)).re := by
    obtain ⟨h1, h3⟩ := z9_b_re_im_pos hx
    rw [div_ofReal_re]
    simp only [mul_re, sub_re, one_re, I_re, sub_zero, mul_one, sub_im, one_im, I_im, zero_sub,
      mul_neg, sub_neg_eq_add]
    positivity
  have e : -I * x = (z9_b x * (1 - I) / (√2 : ℝ)) ^ 2 := by
    rw [div_pow, hr2]
    generalize z9_b x = c at hb h2 ⊢; subst h2
    linear_combination (-(c ^ 2) / 2) * I_sq
  rw [e, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, Complex.sq_cpow_two_inv hre]

/-- The constant of Theorem C: `c·(1 + i)·K₀ = 1`. -/
lemma n21_c_const (hx : 0 < x.im) : n21_c x * ((1 + I) * z9_K0 x) = 1 := by
  have hb := z9_b_ne_zero hx
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hQ := z9_Q_inf_ne_zero hx
  have hQt := z9_Qt_inf_ne_zero hx
  have hI1 : (1 - I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hsI : Complex.sqrt I ≠ 0 := z7_sqrt_ne I_ne_zero
  have hP := z7_Pq_div hx
  rw [z9_Pq_eq hx, z9_Pqt_eq hx, show Complex.sqrt x = z9_b x from rfl] at hP
  have hP' : (z9_Qt x; z9_Qt x)_∞ / (z9_Q x; z9_Q x)_∞ =
      z9_b x * cexp (2 * π * I * x / 24) / (Complex.sqrt I * cexp (2 * π * I * (-1 / x) / 24)) := by
    rw [← inv_div, hP, inv_div]
  have e1 : qOf (-x / 24) = (cexp (2 * π * I * x / 24))⁻¹ := by
    rw [qOf, ← Complex.exp_neg]; congr 1; ring
  have e2 : qOf (-1 / x / 24) = cexp (2 * π * I * (-1 / x) / 24) := by
    rw [qOf]; congr 1; ring
  rw [n21_c, z9_K0, n21_c_cpow_neg_I hx, mul_div_assoc _ (z9_Qt x; z9_Qt x)_∞, hP', e1, e2,
    ← z7_neg_I_sqrt_I]
  have h3 : cexp (2 * π * I * x / 24) ≠ 0 := exp_ne_zero _
  have h4 : cexp (2 * π * I * (-1 / x) / 24) ≠ 0 := exp_ne_zero _
  field_simp
  linear_combination (-1 : ℂ) * I_sq

/-- **Theorem C of v12** (the kernel-free state integral):
`I(u) = c·e^{−πiu²/2}·D(u)`.

Scope: `Im x > 0`, every `u ∈ ℂ`, `b = x^{1/2}` principal; `I(u)` is the integral of
`g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y)` over the line `{i(Mb + ν/b) : M ∈ ℝ}`, `0 < ν < ½`, in the
direction `−ib` (`n21_Il`; the line `L = e^{−iδ}ℝ` of the text is not treated here),
`D(u)` is the unordered double sum `n21_D` (absolutely convergent, `n21_D_eq_H`) and
`c = 2^{−1/2}e^{−iπ/4}q^{−1/24}q̃^{1/24}` (`n21_c`). The proof is a variant of that of the text
with one Fourier transform: Theorem 120 of v110 on `Γ(½, ½)`, a Gaussian linearisation with
Fubini, the Fourier transform of `Φ_b` (`n21_c_fourier`), and the inversion relation. -/
theorem n21_Il_eq {x : ℂ} (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1 / 2) :
    n21_Il x ν u = n21_c x * cexp (-(π * I * u ^ 2 / 2)) * n21_D x u := by
  have hb := z9_b_ne_zero hx
  have hQ := z9_Q_inf_ne_zero hx
  have hQt := z9_Qt_inf_ne_zero hx
  have h1 := n21_c_R120_Il hx u hν hν'
  rw [z7_R120, n21_c_bracket hx, z9_Pq_eq hx, z9_Pqt_eq hx, n21_c_Cg,
    show Complex.sqrt x = z9_b x from rfl] at h1
  have hc := n21_c_const hx
  set u' := (z7_cb x - I * u) / 2 with hu'
  have he : cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u' * z7_cb x) =
      cexp (-(π * I * u ^ 2 / 2)) * (cexp (-(π * I * z7_cb x ^ 2)) *
        cexp (-(2 * π * I * (u' - z7_cb x) ^ 2) + 2 * π * I * z7_cb x ^ 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    refine congrArg cexp ?_
    rw [hu']
    linear_combination (π * I * u ^ 2 / 2) * I_sq
  rw [he] at h1
  set A := -I * z9_b x * ((z9_Q x; z9_Q x)_∞ / (z9_Qt x; z9_Qt x)_∞) with hA
  have hA0 : A ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hb) (div_ne_zero hQ hQt)
  set E := cexp (-(π * I * z7_cb x ^ 2)) *
    cexp (-(2 * π * I * (u' - z7_cb x) ^ 2) + 2 * π * I * z7_cb x ^ 2) with hE
  have hE0 : E ≠ 0 := mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  have key : cexp (-(π * I * u ^ 2 / 2)) * n21_D x u = (1 + I) * z9_K0 x * n21_Il x ν u := by
    apply mul_left_cancel₀ (mul_ne_zero hA0 hE0)
    linear_combination h1
  linear_combination (-n21_c x) * key - n21_Il x ν u * hc

end MockTheta.N21
