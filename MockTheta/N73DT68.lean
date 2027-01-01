module

public import MockTheta.N27T67
public import MockTheta.N27AEuler
import Mathlib.Tactic

/-!
# v74 Theorem 68: `W(−P)` through the kernel integrals `K̃` along `L*`

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, `c_j = Q^{j²/2}/(Q; Q)_j`, `K̃` the kernel
integral along the line `L*` of v55 (`MockTheta.N27.n27_Kint x 1 0`):

  `W(−P) = (2/κ₊)·X(Q) + 𝒞(x)·[h′_e·Σ_j c_j·K̃(½ + jx) − Q^{−1/4}h_o·Σ_j c_j·K̃(½ + (j+1)x)]`,
  `𝒞(x) = −2P₀b/κ₊ = √2·(ix)^{1/2}Q^{−1/24}P^{5/24}`  (`n73d_theorem68`).

Proof as in v74: Theorem 67 of v73 (`n₊ = X − ½κ₊W(−P)`), the component `n₊` of `𝒩` in the frame
(`det[U₊, U₋] = Q`) and Lemma P9 of v55.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27

variable {x : ℂ}

lemma n73d_b_ne (hx : x.im < 0) : n27_b x ≠ 0 :=
  inv_ne_zero (MockTheta.Z7.z7_sqrt_ne (inv_ne_zero (n27_x_ne_zero hx)))

/-- `𝒞 = −2P₀b/κ₊ = √2·(ix)^{1/2}Q^{−1/24}P^{5/24}`. -/
lemma n73d_t68_C (hx : x.im < 0) :
    -2 * n27_P0 x * n27_b x / n27_kapP x =
      ((√2 : ℝ) : ℂ) * (I * x) ^ (1 / 2 : ℂ) * n27_Qp x (-(1 / 24)) * n27_Pp x (5 / 24) := by
  have hb := n73d_b_ne hx
  have hx0 := n27_x_ne_zero hx
  have hIx : I * x ≠ 0 := mul_ne_zero I_ne_zero hx0
  have hc : (I * x) ^ (-(1 / 2) : ℂ) = ((I * x) ^ (1 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
  have hc0 : (I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hQ : n27_Qp x (1 / 6) = n27_Qp x (5 / 24) * n27_Qp x (-(1 / 24)) := by
    simp only [n27_Qp, ← Complex.exp_add]; congr 1; ring
  have hP : n27_Pp x (1 / 24) = n27_Pp x (5 / 24) * n27_Pp x (-(1 / 6)) := by
    simp only [n27_Pp, ← Complex.exp_add]; congr 1; ring
  have hs2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hs2; norm_num at hs2
  have hQ5 : n27_Qp x (5 / 24) ≠ 0 := Complex.exp_ne_zero _
  have hP6 : n27_Pp x (-(1 / 6)) ≠ 0 := Complex.exp_ne_zero _
  rw [n27_kapP, n27_P0, hc, hP, hQ]
  field_simp
  linear_combination (-(n27_Qp x (-(1 / 24)) * n27_Pp x (5 / 24))) * hs2

/-- **Theorem 68** (v74): for `Im x < 0`,
`W(−P) = (2/κ₊)·X(Q) + 𝒞(x)·[h′_e·Σ_{j≥0} c_j·K̃(½ + jx) − Q^{−1/4}h_o·Σ_{j≥0} c_j·K̃(½ + (j+1)x)]`
with `𝒞(x) = −2P₀b/κ₊ = √2·(ix)^{1/2}Q^{−1/24}P^{5/24}`.

Scope: without hypotheses (Theorem 67 of v73 and Lemma P9 of v55 are formalised). `K̃` is
`n27_Kint x 1 0` (the kernel integral along `L*`, kernel `1/(1 + w)`), `c_j` is `n27_c x j`,
`h′_e = U₋₂/Q` and `Q^{−1/4}h_o = Q^{−1/2}·U₋₁` with `U₋ = T5.cUm Q`; `(ix)^{1/2}` principal. The
corollary on the radius `x = −iπ/ε` (the bound on `δ`) is not part of this statement.
[formalises: v74 Theorem 68] -/
theorem n73d_theorem68 (hx : x.im < 0) :
    n18_W (-n27_P x) = 2 / n27_kapP x * n18_X (n27_Q x) +
        -2 * n27_P0 x * n27_b x / n27_kapP x *
          ((T5.cUm (n27_Q x)).2 / n27_Q x *
              ∑' j : ℕ, n27_c x j * n27_Kint x 1 0 (1 / 2 + j * x) -
            n27_Qp x (-(1 / 2)) * (T5.cUm (n27_Q x)).1 *
              ∑' j : ℕ, n27_c x j * n27_Kint x 1 0 (1 / 2 + (j + 1) * x)) ∧
      -2 * n27_P0 x * n27_b x / n27_kapP x =
        ((√2 : ℝ) : ℂ) * (I * x) ^ (1 / 2 : ℂ) * n27_Qp x (-(1 / 24)) * n27_Pp x (5 / 24) := by
  refine ⟨?_, n73d_t68_C hx⟩
  have hx0 := n27_x_ne_zero hx
  have hQ0 : n27_Q x ≠ 0 := Complex.exp_ne_zero _
  have hdet := n27_h_frame_det hQ0 (n27_a_norm_Q hx)
  have hk : n27_kapP x ≠ 0 := by
    rw [n27_kapP, neg_ne_zero]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hx0]
  have h67 := (n27_theorem67 hx).1
  have h1 := congrArg Prod.fst h67
  have h2 := congrArg Prod.snd h67
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, n27_calN]
    at h1 h2
  have hJ0 := ((n27_lemmaP9 hx (1 / 2)).1).2
  have hJ1 := ((n27_lemmaP9 hx (1 / 2 + x)).1).2
  have e1 : (fun j : ℕ ↦ n27_c x j * n27_Kint x 1 0 (1 / 2 + x + j * x)) =
      fun j : ℕ ↦ n27_c x j * n27_Kint x 1 0 (1 / 2 + (j + 1) * x) := by
    funext j; congr 2; ring
  rw [e1] at hJ1
  have hc0 : n27_ca x (1 / 2) = n27_P0 x := by
    rw [n27_ca, show -(π * I * (1 / 2 : ℂ)) = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I]
    field_simp
  have hc1 : n27_ca x (1 / 2 + x) = n27_P0 x * n27_Qp x (1 / 2) := by
    rw [n27_ca, show -(π * I * (1 / 2 + x)) = -(π / 2 * I) + -(2 * π * I * (1 / 2) * x) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, n27_Qp]
    field_simp
  have hQh : n27_Qp x (-(1 / 2)) * n27_Q x = n27_Qp x (1 / 2) := by
    simp only [n27_Qp, n27_Q, ← Complex.exp_add]; congr 1; ring
  rw [hc0, hJ0] at h1
  rw [hc1, hJ1] at h2
  set S0 := ∑' j : ℕ, n27_c x j * n27_Kint x 1 0 (1 / 2 + j * x)
  set S1 := ∑' j : ℕ, n27_c x j * n27_Kint x 1 0 (1 / 2 + (j + 1) * x)
  set np := n18_X (n27_Q x) - 1 / 2 * n27_kapP x * n18_W (-n27_P x)
  set nm := n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)
  set U := T5.cUp (n27_Q x)
  set V := T5.cUm (n27_Q x)
  -- `np·Q = 𝒩₁V₂ − 𝒩₂V₁`
  have hnp : np * n27_Q x = n27_P0 x * (n27_b x * S0) * V.2 -
      n27_P0 x * n27_Qp x (1 / 2) * (n27_b x * S1) * V.1 := by
    rw [h1, h2, ← hdet]; ring
  have hnp' : np = n27_P0 x * n27_b x * (V.2 / n27_Q x * S0 - n27_Qp x (-(1 / 2)) * V.1 * S1) := by
    apply mul_right_cancel₀ hQ0
    rw [hnp, ← hQh]; field_simp
  have hW : n18_W (-n27_P x) = 2 / n27_kapP x * (n18_X (n27_Q x) - np) := by
    simp only [np]; field_simp; ring
  rw [hW, hnp']
  field_simp
  ring

end MockTheta.N73
