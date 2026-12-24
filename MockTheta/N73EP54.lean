module

public import MockTheta.N73EP57
import Mathlib.Tactic

/-!
# v87 Lemma P54: the relations of `j₀`, `i₀`, `i₁` for the member `y = −q^{1/2}`

v87 works with the member `c₀ = −x/2` of the family of v88: `κ = 0`, `w̃ = −1`,
`E = e^{−πix} = R` (`R = Q^{1/2}`), `a₁ = a + x/2`. Then (`MockTheta.N73EP57`)

  `j₀(a) = ν_c(a)·J(a₁/b; −1)`, `i₀(a) = ν_c(a)·I((a₁−1)/b)`, `i₁(a) = −ν_c(a)·P⁻¹T·I(a₁/b)`

(`n73e_i0_half`, `n73e_i1_half`), `L_R = L_E` and `(E_{P², −w̃P}) = (E_{P², P})`. Lemma P54 is
Lemma P57 of v88 at this member (`n73e_lemmaP54`); a line admissible for the strip `0` exists for
every `x` in the cut plane (`n73e_adm_half`), and `κ = 0 ∉ P`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N28 MockTheta.N33 MockTheta.N34 MockTheta.N39

variable {x : ℂ}

lemma n73e_wt_half (hx0 : x ≠ 0) : n73e_wt x (-x / 2) = -1 := by
  rw [n73e_wt, show 2 * π * I * (-x / 2) / x = -(π * I) by field_simp, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

lemma n73e_E_half : n73e_E (-x / 2) = cexp (-(π * I * x)) := by
  rw [n73e_E]; congr 1; ring

lemma n73e_i0_half (hx0 : x ≠ 0) (a : ℂ) :
    n73e_i0 x (-x / 2) a = n39_nu x a (-x / 2) * n33_FI x ((a + x / 2 - 1) / z9_b x) := by
  rw [n73e_i0, n73e_wt_half hx0, show a - -x / 2 - 1 = a + x / 2 - 1 by ring]; ring

lemma n73e_i1_half (hx0 : x ≠ 0) (a : ℂ) :
    n73e_i1 x (-x / 2) a =
      -(n39_nu x a (-x / 2) * (n73e_P x)⁻¹ * n73e_T x a * n33_FI x ((a + x / 2) / z9_b x)) := by
  rw [n73e_i1, n73e_wt_half hx0, show a - -x / 2 = a + x / 2 by ring]; ring

/-- `κ = 0` is not a pole of `ν`. -/
lemma n73e_zero_notMem_P (hx : x ∈ slitPlane) : -x / 2 + x / 2 ∉ n34_mc_P x := by
  rintro ⟨m, n, h⟩
  have hx' : x = -((n : ℂ) + 1 / 2) / ((m : ℂ) + 1 / 2) := by
    have hm : (m : ℂ) + 1 / 2 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [m.cast_nonneg (α := ℝ)]
    rw [eq_div_iff hm]
    linear_combination -h
  have hre : x.re < 0 := by
    rw [hx']
    have : ((-((n : ℂ) + 1 / 2) / ((m : ℂ) + 1 / 2)) : ℂ) =
        (((-((n : ℝ) + 1 / 2) / ((m : ℝ) + 1 / 2)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]
    exact div_neg_of_neg_of_pos (by linarith [n.cast_nonneg (α := ℝ)])
      (by linarith [m.cast_nonneg (α := ℝ)])
  have him : x.im = 0 := by
    rw [hx']
    have : ((-((n : ℂ) + 1 / 2) / ((m : ℂ) + 1 / 2)) : ℂ) =
        (((-((n : ℝ) + 1 / 2) / ((m : ℝ) + 1 / 2)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_im]
  rcases hx with h | h
  · linarith
  · exact h him

/-- At `c₀ = −x/2` there is a line admissible for the strip `0` for every `x` in the cut plane:
the kernel poles are `s_k = ikb`, of heights `k·h(ib)`. -/
theorem n73e_adm_half (hx : x ∈ slitPlane) : ∃ δ h₀ : ℝ, n34_l_adm x (-x / 2) 0 δ h₀ := by
  have hx0 := slitPlane_ne_zero hx
  have hb := n33_b_ne hx
  have harg : |arg (z9_b x)| < π / 2 := by
    rw [abs_lt]; constructor
    · exact (neg_pi_div_two_lt_arg_iff.2 (Or.inl (n33_b_re_pos hx)))
    · exact (arg_lt_pi_div_two_iff.2 (Or.inl (n33_b_re_pos hx)))
  set δ := (π / 2 - |arg (z9_b x)|) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hδ' : δ < π / 2 - |arg (z9_b x)| := by simp only [δ]; linarith
  have hH := (n33_m_ht_pos hb hδ hδ').1
  have hcb := n39_ht_cb_neg hx hδ hδ'
  have hs : ∀ k : ℤ, n28_ht δ (n34_l_s x (-x / 2) k) = k * n28_ht δ (I * z9_b x) := by
    intro k
    have e : n34_l_s x (-x / 2) k = ((k : ℝ) : ℂ) * (I * z9_b x) := by
      unfold n34_l_s; push_cast; field_simp; ring
    rw [e, n33_m_ht_smul]
  set m := max (-n28_ht δ (I * z9_b x)) (n28_ht δ (-n34_l_cb x))
  have hm : m < 0 := max_lt (by linarith) hcb
  refine ⟨δ, m / 2, hδ, hδ', ?_, ?_, ?_⟩
  · rw [hs]; push_cast
    have := le_max_left (-n28_ht δ (I * z9_b x)) (n28_ht δ (-n34_l_cb x))
    linarith
  · have := le_max_right (-n28_ht δ (I * z9_b x)) (n28_ht δ (-n34_l_cb x))
    linarith
  · rw [hs]; push_cast; linarith

/-- **Lemma P54** (v87). Let `x ∈ ℂ ∖ (−∞, 0]`, `R = e^{−πix}`, `L_R·y = y(a) − (z/Q)·y(a + x) −
R·(z/Q²)·y(a + 2x)`, and `j₀, i₀, i₁` the integrals of the member `y = −q^{1/2}` (`c₀ = −x/2`),
`j₀` along a line admissible for the strip `0`. Then
(a) `L_R·j₀ = 1`, `L_R·i₀ = L_R·i₁ = 0`;
(b) `j₀(a + 1) + i₀(a + 1) = j₀(a)`, `−T·i₀(a + 1) + i₁(a + 1) = i₀(a)`,
`−(T/P)·i₀(a + 1) = i₁(a)`;
(c) if `g` solves `(E_{P², P})`, then `Φ♮[g]` has period `1` in `a` and `L_R·Φ♮[g] = 1`; if `n`
solves it without the `1`, then `𝒦♮[n]` has period `1` and `L_R·𝒦♮[n] = 0`.

Scope: the case `c₀ = −x/2` of `n73e_lemmaP57` (`w̃ = −1`, `E = R`: `n73e_wt_half`,
`n73e_E_half`; `i₀`, `i₁` in the form of v87: `n73e_i0_half`, `n73e_i1_half`); the relation for
`j₀` holds on the whole cut plane, by Lemma P56 of v88. The equation of `g` is assumed at all
`w ≠ 0`.
[formalises: v87 Lemma P54] -/
theorem n73e_lemmaP54 (hx : x ∈ slitPlane) {δ h₀ : ℝ} (ha : n34_l_adm x (-x / 2) 0 δ h₀) :
    n73e_E (-x / 2) = cexp (-(π * I * x)) ∧
    (∀ a, n73e_LE x (-x / 2) (n73e_j0 x (-x / 2) δ h₀) a = 1 ∧
      n73e_LE x (-x / 2) (n73e_i0 x (-x / 2)) a = 0 ∧
      n73e_LE x (-x / 2) (n73e_i1 x (-x / 2)) a = 0) ∧
    (∀ a, n73e_j0 x (-x / 2) δ h₀ (a + 1) + n73e_i0 x (-x / 2) (a + 1) =
        n73e_j0 x (-x / 2) δ h₀ a ∧
      -n73e_T x a * n73e_i0 x (-x / 2) (a + 1) + n73e_i1 x (-x / 2) (a + 1) =
        n73e_i0 x (-x / 2) a ∧
      -(n73e_T x a / n73e_P x) * n73e_i0 x (-x / 2) (a + 1) = n73e_i1 x (-x / 2) a) ∧
    (∀ g : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → g w = 1 + w / n73e_P x ^ 2 * g (w / n73e_P x ^ 2) +
      n73e_P x * (w / (n73e_P x ^ 2) ^ 2) * g (w / (n73e_P x ^ 2) ^ 2)) →
      ∀ a, n73e_Phi x (-x / 2) δ h₀ g (a + 1) = n73e_Phi x (-x / 2) δ h₀ g a ∧
        n73e_LE x (-x / 2) (n73e_Phi x (-x / 2) δ h₀ g) a = 1) ∧
    (∀ n : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → n w = w / n73e_P x ^ 2 * n (w / n73e_P x ^ 2) +
      n73e_P x * (w / (n73e_P x ^ 2) ^ 2) * n (w / (n73e_P x ^ 2) ^ 2)) →
      ∀ a, n73e_K x (-x / 2) n (a + 1) = n73e_K x (-x / 2) n a ∧
        n73e_LE x (-x / 2) (n73e_K x (-x / 2) n) a = 0) := by
  have hx0 := slitPlane_ne_zero hx
  obtain ⟨hA, hB, hC, hD⟩ := n73e_lemmaP57 hx ha (n73e_zero_notMem_P hx)
  have hs : -(n73e_wt x (-x / 2) * n73e_P x) = n73e_P x := by rw [n73e_wt_half hx0]; ring
  refine ⟨n73e_E_half, hA, fun a ↦ ⟨(hB a).1, (hB a).2.1, ?_⟩, fun g hg ↦ hC g ?_,
    fun n hn ↦ hD n ?_⟩
  · rw [← (hB a).2.2, n73e_wt_half hx0]; ring
  · intro w hw; rw [hs]; exact hg w hw
  · intro w hw; rw [hs, zero_add]; exact hn w hw

end MockTheta.N73
