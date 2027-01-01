module

public import MockTheta.N77AL1Cas
public import MockTheta.N27BMu
import Mathlib.Tactic

/-!
# Lemma P419 of v293: the alternating sum of Mordell integrals

For `Im x < 0`, `c ∈ ℂ`, `u = −e^{−2πic}` and `M(c) = Σ_{j≥0} (−1)ʲe_j·μ(c + jx)`,
`e_j = Q^{j²/2}/(Q; Q)_j` (`N27.n27_c`), `μ` Mordell's integral (`N27.n27_mu`):

* (a) `M(c) = N(u)·μ(c) + iQ^{3/8}e^{−πic}·s(u)` (`n77_al1_lemmaP419a`), by (M2) iterated;
* (c) `M(c + 2x) = Q^{1/2}·M(c + x) + Q·u·M(c)` (`n77_al1_lemmaP419c`), from (a), (M2) and the
  two recursions of `QSeries.Analytic.ConeCasoratian` (not by the contour shift of the text).

The integral representation (b) is not formalised here.
-/

@[expose] public section

open Complex Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N27 QSeries.Analytic

variable {x : ℂ}

/-- `M(c) = Σ_j (−1)ʲe_j·μ(c + jx)`. -/
def n77_al1_M (x c : ℂ) : ℂ := ∑' j : ℕ, (-1) ^ j * n27_c x j * n27_mu x (c + j * x)

lemma n77_al1_Qp_exp (x : ℂ) {j m : ℕ} (hm : m < j) :
    n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      n27_Qp x (1 / 2) ^ (2 * j * m + j - m ^ 2 - m - 1) := by
  have h := coneExp_le hm
  obtain ⟨k, hk⟩ : ∃ k, 2 * j * m + j = k + (m ^ 2 + m + 1) :=
    ⟨2 * j * m + j - (m ^ 2 + m + 1), by omega⟩
  have e1 : 2 * j * m + j - m ^ 2 - m - 1 = k := by omega
  have e2 : (2 * (j : ℂ) * m + j - 1 - m - m ^ 2) = (k : ℂ) := by
    have := congrArg (fun n : ℕ ↦ (n : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [e1, e2, n77_al1_Qp_nat]

lemma n77_al1_c_eq (x : ℂ) (j : ℕ) :
    (-1) ^ j * n27_c x j = coneCoef (n27_Qp x (1 / 2)) j := by
  rw [n27_c, coneCoef, ← n77_al1_Q_eq, show ((j : ℂ) ^ 2 / 2) = ((j ^ 2 : ℕ) : ℂ) / 2 by
    push_cast; ring, n77_al1_Qp_nat]
  ring

/-- The terms of `M(c)`. -/
lemma n77_al1_M_term (hx : x.im < 0) (c : ℂ) (j : ℕ) :
    (-1) ^ j * n27_c x j * n27_mu x (c + j * x) =
      n27_Qp x (1 / 2) ^ (2 * j ^ 2) * (-cexp (-(2 * π * I * c))) ^ j /
          (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j * n27_mu x c +
        I * n27_Qp x (3 / 8) * cexp (-(π * I * c)) * (coneCoef (n27_Qp x (1 / 2)) j *
          conePoly (n27_Qp x (1 / 2)) (-cexp (-(2 * π * I * c))) j) := by
  rw [n27_mu_add_nat_mul_x hx, rrSq_term_eq, n77_al1_c_eq, conePoly, neg_neg]
  have h1 : n27_Qp x ((j : ℂ) ^ 2 / 2) = n27_Qp x (1 / 2) ^ (j ^ 2) := by
    rw [show ((j : ℂ) ^ 2 / 2) = ((j ^ 2 : ℕ) : ℂ) / 2 by push_cast; ring, n77_al1_Qp_nat]
  have h2 : cexp (-(2 * π * I * j * c)) = cexp (-(2 * π * I * c)) ^ j := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have h3 : ∑ m ∈ range j, cexp (-(2 * π * I * m * c)) *
      n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      ∑ m ∈ range j, cexp (-(2 * π * I * c)) ^ m *
        n27_Qp x (1 / 2) ^ (2 * j * m + j - m ^ 2 - m - 1) := by
    refine sum_congr rfl fun m hm ↦ ?_
    rw [n77_al1_Qp_exp x (mem_range.1 hm), ← Complex.exp_nat_mul]; ring_nf
  rw [h1, h2, h3]
  ring

lemma n77_al1_t_ne_zero (x : ℂ) : n27_Qp x (1 / 2) ≠ 0 := Complex.exp_ne_zero _

/-- **Lemma P419 (a)** (v293): `M(c) = N(u)·μ(c) + i·Q^{3/8}e^{−πic}·s(u)`, `u = −e^{−2πic}`.

Scope: the statement of the text (`Im x < 0`, every `c`); `N = N27.n27_NQ`, `s = n77_al1_s`.
[formalises: v293 Lemma P419 (a)] -/
theorem n77_al1_lemmaP419a (hx : x.im < 0) (c : ℂ) :
    n77_al1_M x c = n27_NQ x (-cexp (-(2 * π * I * c))) * n27_mu x c +
      I * n27_Qp x (3 / 8) * cexp (-(π * I * c)) * n77_al1_s x (-cexp (-(2 * π * I * c))) := by
  have ht0 := n77_al1_t_ne_zero x
  have ht := n77_al1_norm_t hx
  have h := ((hasSum_rrSq ht0 ht (-cexp (-(2 * π * I * c)))).mul_right (n27_mu x c)).add
    ((hasSum_coneSum ht0 ht (-cexp (-(2 * π * I * c)))).mul_left
      (I * n27_Qp x (3 / 8) * cexp (-(π * I * c))))
  rw [n77_al1_NQ_eq, n77_al1_s_eq, n77_al1_M, ← h.tsum_eq]
  exact tsum_congr fun j ↦ n77_al1_M_term hx c j

/-- **Lemma P419 (c)** (v293): `M(c + 2x) = Q^{1/2}·M(c + x) + Q·u·M(c)`, `u = −e^{−2πic}`.

Scope: the statement of the text (`Im x < 0`, every `c`); the proof is by (a), (M2) and the
recursions `QSeries.Analytic.rrSq_shift`, `QSeries.Analytic.coneSum_shift`, not by the shift of
the line of integration in the text.
[formalises: v293 Lemma P419 (c)] -/
theorem n77_al1_lemmaP419c (hx : x.im < 0) (c : ℂ) :
    n77_al1_M x (c + 2 * x) = n27_Qp x (1 / 2) * n77_al1_M x (c + x) +
      n27_Q x * (-cexp (-(2 * π * I * c))) * n77_al1_M x c := by
  have ht0 := n77_al1_t_ne_zero x
  have ht := n77_al1_norm_t hx
  set t := n27_Qp x (1 / 2) with htdef
  set u := -cexp (-(2 * π * I * c))
  have f1 : -cexp (-(2 * π * I * (c + x))) = t ^ 2 * u := by
    rw [n77_al1_exp_shift, n77_al1_Q_eq]; ring
  have f2 : -cexp (-(2 * π * I * (c + 2 * x))) = t ^ 2 * (t ^ 2 * u) := by
    rw [show c + 2 * x = (c + x) + x by ring, n77_al1_exp_shift, n77_al1_exp_shift, n77_al1_Q_eq]
    ring
  have f3 : cexp (-(π * I * (c + x))) = t * cexp (-(π * I * c)) := n77_al1_exp_shift_half x c
  have f4 : cexp (-(π * I * (c + 2 * x))) = t * (t * cexp (-(π * I * c))) := by
    rw [show c + 2 * x = (c + x) + x by ring, n77_al1_exp_shift_half, n77_al1_exp_shift_half]
  have m1 := n27_mu_add_x hx c
  have m2 : n27_mu x (c + 2 * x) = t * cexp (-(2 * π * I * (c + x))) * n27_mu x (c + x) +
      I * n27_Qp x (3 / 8) * cexp (-(π * I * (c + x))) := by
    rw [show c + 2 * x = (c + x) + x by ring, n27_mu_add_x hx]
  rw [n77_al1_lemmaP419a hx, n77_al1_lemmaP419a hx, n77_al1_lemmaP419a hx, f1, f2, f4, m2, f3,
    m1]
  have e1 : cexp (-(2 * π * I * (c + x))) = -(t ^ 2 * u) := by rw [← f1]; ring
  have e0 : cexp (-(2 * π * I * c)) = -u := by simp [u]
  rw [e1, e0]
  simp only [n77_al1_NQ_eq, n77_al1_s_eq, n77_al1_Q_eq, ← htdef, neg_neg]
  have s1 := rrSq_shift ht0 ht u
  have s2 := coneSum_shift ht0 ht u
  linear_combination (-(t ^ 2 * u * n27_mu x c)) * s1 +
    (t * (I * n27_Qp x (3 / 8) * cexp (-(π * I * c)))) * s2

end MockTheta.N77
