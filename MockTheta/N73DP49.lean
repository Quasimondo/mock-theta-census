module

public import MockTheta.N73EP57
import Mathlib.Tactic

/-!
# v83 Lemma P49: the relations of the integrals of `y = −q`

v83 works with the member `c₀ = 0` of the family of v88 (`y = −q`, `κ = x/2`, `w̃ = E = 1`,
`a₁ = a`). Its integrals are those of `MockTheta.N73EP57` at `c₀ = 0`:

  `j₀(a) = c_a·J(a/b)`, `i₀(a) = −c_a·I((a−1)/b)`, `i₁(a) = c_a·P⁻¹T·I(a/b)`,

with `c_a = ν_y(a)` (`n39_nu x a 0`), `J = J₀(·; 1)` along a line admissible for the strip `0`
(one exists for every `x` below the axis: `n73d_adm_zero`), `I = n33_FI`; `L = L_1` and the
equation of the pair is `(E_{P², −P})`. So Lemma P49 is Lemma P57 at `c₀ = 0` (`n73d_lemmaP49`).

Links with the objects of v72, v73 (`MockTheta.N27Defs`, used in Theorem 64):

* `n73d_FI_eq`: `I(u) = n27_I x 0 u` (the state integral along the line of v55, Lemma P58 (i));
* `n73d_nu_eq`: `c_a = C(x)·n27_ca x a` with a constant `C(x)` (both are `e^{−πia}` times a
  factor that does not depend on `a`);
* `n73d_i0_eq`, `n73d_i1_eq`: `i₀`, `i₁` in the form of `n27_calM`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 MockTheta.N39

variable {x : ℂ}

lemma n73d_wt_zero (x : ℂ) : n73e_wt x 0 = 1 := by simp [n73e_wt]

lemma n73d_E_zero : n73e_E 0 = 1 := by simp [n73e_E]

/-- `κ̂ = ½` at `c₀ = 0`. -/
lemma n73d_kh_zero (x : ℂ) : n28_kh x 0 = 1 / 2 := by simp [n28_kh]

/-- Below the axis there is a line admissible for the strip `0` at `c₀ = 0`. -/
theorem n73d_adm_zero (hx : x.im < 0) : ∃ δ h₀ : ℝ, n34_l_adm x 0 0 δ h₀ :=
  n73e_adm_of_kh hx 0 (by rw [n73d_kh_zero]; norm_num)

/-- `κ = x/2` is not a pole of `ν_y` below the axis. -/
lemma n73d_notMem_P (hx : x.im < 0) : (0 : ℂ) + x / 2 ∉ n34_mc_P x := by
  rintro ⟨m, n, h⟩
  have him := congrArg Complex.im h
  simp only [zero_add, Complex.div_ofNat_im, Complex.add_im, Complex.mul_im,
    Complex.natCast_im, Complex.one_im] at him
  norm_num at him
  have hm : (m : ℝ) = 0 := by
    have : ((m : ℝ)) * x.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · linarith
  have hm' : m = 0 := by exact_mod_cast hm
  subst hm'
  have hre := congrArg Complex.re h
  simp at hre
  linarith [n.cast_nonneg (α := ℝ)]

/-- `I(u)` below the axis is the integral `n27_I x 0 u` along the line of v55 (Lemma P58 (i)). -/
theorem n73d_FI_eq (hx : x.im < 0) (u : ℂ) : n33_FI x u = n27_I x 0 u := by
  have hs := n33_lower_slit hx
  have hd := n33_d0_adm hs
  rw [n28_lemmaP58_i hx u (by norm_num) hd.1 (by rw [n73e_n27_b hs]; exact hd.2)]
  simp [n33_FI, n29_FI, not_lt.2 hx.le, hx]

/-- `c_a = ν_y(a)` at `c₀ = 0` is `C(x)·n27_ca x a`, `C(x) = Φ_b(s₀)/(b·q^{1/8}·P₀)`. -/
theorem n73d_nu_eq (hx : x ∈ slitPlane) (a : ℂ) :
    n39_nu x a 0 = n39_Phi x (n34_l_s x 0 0) / (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) *
      n27_ca x a := by
  have hb := n33_b_ne hx
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hP0 : n27_P0 x ≠ 0 := by
    unfold n27_P0 n27_Qp n27_Pp
    rw [n73e_n27_b hx]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (inv_ne_zero hs) hb) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  have he := Complex.exp_ne_zero (2 * π * I * x / 8)
  unfold n39_nu n27_ca
  field_simp
  simp

/-- `i₀(a) = −c_a·I((a − 1)/b)` with `I = n27_I x 0`, `b = n27_b x`. -/
theorem n73d_i0_eq (hx : x.im < 0) (a : ℂ) :
    n73e_i0 x 0 a = -(n39_nu x a 0 * n27_I x 0 ((a - 1) / n27_b x)) := by
  rw [n73e_i0, n73d_wt_zero, n73e_n27_b (n33_lower_slit hx), sub_zero, n73d_FI_eq hx, mul_one]

/-- `i₁(a) = c_a·P⁻¹·T·I(a/b)` with `I = n27_I x 0`, `b = n27_b x`. -/
theorem n73d_i1_eq (hx : x.im < 0) (a : ℂ) :
    n73e_i1 x 0 a = n39_nu x a 0 * (n27_P x)⁻¹ * n73e_T x a * n27_I x 0 (a / n27_b x) := by
  rw [n73e_i1, n73d_wt_zero, n73e_n27_b (n33_lower_slit hx), sub_zero, n73d_FI_eq hx, mul_one]
  rfl

/-- **Lemma P49** (v83). Let `Im x < 0`, `L·y = y(a) − (z/Q)·y(a + x) − (z/Q²)·y(a + 2x)`, and
`j₀, i₀, i₁` the integrals of `y = −q`, `j₀` along a line admissible for the strip `0`. Then
(a) `L·j₀ = 1`, `L·i₀ = L·i₁ = 0`;
(b) `j₀(a + 1) + i₀(a + 1) = j₀(a)`, `−T·i₀(a + 1) + i₁(a + 1) = i₀(a)`,
`(T/P)·i₀(a + 1) = i₁(a)`;
(c) if `g(w) = 1 + (w/B)g(w/B) + R·(w/B²)g(w/B²)` (`B = P²`, `R = −P`), then `Φ[g]` has period
`1` in `a` and `L·Φ[g] = 1`; if `n` solves the same equation without the `1`, then `𝒦[n]` has
period `1` and `L·𝒦[n] = 0`.

Scope: `j₀, i₀, i₁, Φ, 𝒦` are those of v88 at `c₀ = 0` (`n73e_j0 x 0`, …; `c_a = n39_nu x a 0`,
which is a constant multiple of `n27_ca x a` by `n73d_nu_eq`, `I = n33_FI = n27_I x 0` by
`n73d_FI_eq`, `J = n39_J` along the given line); `L = n73e_LE x 0`. The equation of `g` is
assumed at all `w ≠ 0`; meromorphy of `g` is not needed. The proof is Lemma P57 of v88 at
`c₀ = 0`, which rests on Proposition Q (i) of v30 and Lemma P56 of v88.
[formalises: v83 Lemma P49] -/
theorem n73d_lemmaP49 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    (∀ a, n73e_LE x 0 (n73e_j0 x 0 δ h₀) a = 1 ∧ n73e_LE x 0 (n73e_i0 x 0) a = 0 ∧
      n73e_LE x 0 (n73e_i1 x 0) a = 0) ∧
    (∀ a, n73e_j0 x 0 δ h₀ (a + 1) + n73e_i0 x 0 (a + 1) = n73e_j0 x 0 δ h₀ a ∧
      -n73e_T x a * n73e_i0 x 0 (a + 1) + n73e_i1 x 0 (a + 1) = n73e_i0 x 0 a ∧
      n73e_T x a / n73e_P x * n73e_i0 x 0 (a + 1) = n73e_i1 x 0 a) ∧
    (∀ g : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → g w = 1 + w / n73e_P x ^ 2 * g (w / n73e_P x ^ 2) +
      -n73e_P x * (w / (n73e_P x ^ 2) ^ 2) * g (w / (n73e_P x ^ 2) ^ 2)) →
      ∀ a, n73e_Phi x 0 δ h₀ g (a + 1) = n73e_Phi x 0 δ h₀ g a ∧
        n73e_LE x 0 (n73e_Phi x 0 δ h₀ g) a = 1) ∧
    (∀ n : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → n w = 0 + w / n73e_P x ^ 2 * n (w / n73e_P x ^ 2) +
      -n73e_P x * (w / (n73e_P x ^ 2) ^ 2) * n (w / (n73e_P x ^ 2) ^ 2)) →
      ∀ a, n73e_K x 0 n (a + 1) = n73e_K x 0 n a ∧ n73e_LE x 0 (n73e_K x 0 n) a = 0) := by
  obtain ⟨A, B, C, D⟩ := n73e_lemmaP57 (n33_lower_slit hx) ha (n73d_notMem_P hx)
  simp only [n73d_wt_zero, one_mul] at A B C D
  exact ⟨A, B, C, D⟩

end MockTheta.N73
