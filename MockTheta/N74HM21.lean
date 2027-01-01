module

public import MockTheta.V113P94
public import QSeries.Identities.FalseThetaFine
import Mathlib.Tactic

/-!
# v113 Observation M21: the formula for `ℱ(−1)` and `α₋(p) = α₊(−p)`

Formal setting of `MockTheta/V113P94.lean`: `p = X` (`pp`) in `K⸨X⸩`,
`ℱ(y) = Σ_r y^r p^{r²+r}/(p³; p²)_r` (`V113.ve_F`),
`α_ε = Σ_l ε^l p^{l²+2l}(−εp; p²)_l/(p²; p²)_{2l}` (`V113.ve_α`).

* `n74_h_F_neg_one`: `ℱ(−1) = (1 − p)·Σ_{j≥0} (−1)ʲ p^{j(3j+2)}(1 + p^{2j+1})`, from the Rogers–Fine
  identity at `a → ∞` (`QSeries.Identities.hasSum_falseThetaFine`) with base `q = p²`, `b = p`,
  `c = 1`: there `∏_{i<n}(p − p^{2i+2}) = pⁿ(p; p²)_n` and `(p; p²)_n/(p³; p²)_n =
  (1 − p)/(1 − p^{2n+1})`.
* `n74_h_alpha_neg`: the terms of `α₋` are those of `α₊` with `p` replaced by `−p`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities MockTheta.V113

variable {K : Type*} [Field K]

lemma n74_h_vp2 : Valued.v ((pp : K⸨X⸩) ^ 2) < 1 := by
  rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num

lemma n74_h_ch2 (m : ℕ) : 2 * (m + 1).choose 2 = m ^ 2 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]
    nlinarith

lemma n74_h_vp_le : Valued.v (pp : K⸨X⸩) ≤ 1 := by
  simpa using (v_pp_pow (K := K) 1).le.trans (by rw [← exp_zero, exp_le_exp]; norm_num)

lemma n74_h_P_eq (n : ℕ) :
    falseThetaFineP ((pp : K⸨X⸩) ^ 2) pp 1 n = pp ^ n * ((pp : K⸨X⸩); pp ^ 2)_n := by
  induction n with
  | zero => simp [falseThetaFineP, qPochhammer_zero]
  | succ n ih =>
    rw [ftf_P_succ, ih, qPochhammer_succ']
    ring

lemma n74_h_poch_odd (n : ℕ) :
    ((pp : K⸨X⸩); pp ^ 2)_n * (1 - pp ^ (2 * n + 1)) = (1 - pp) * ((pp ^ 3; pp ^ 2)_n) := by
  have e1 := qPochhammer_succ' (a := (pp : K⸨X⸩)) (q := pp ^ 2) (n := n)
  have e2 := qPochhammer_succ (a := (pp : K⸨X⸩)) (q := pp ^ 2) (n := n)
  rw [show (pp : K⸨X⸩) * pp ^ 2 = pp ^ 3 by ring] at e2
  rw [show (pp : K⸨X⸩) ^ (2 * n + 1) = pp * (pp ^ 2) ^ n by ring, ← e1, e2]

/-- `ℱ(−1) = (1 − p)·Σ_{j≥0} (−1)ʲ p^{j(3j+2)}(1 + p^{2j+1})`, the series converging. -/
theorem n74_h_F_neg_one :
    Summable (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1))) ∧
      ve_F (-1 : K⸨X⸩) =
        (1 - pp) * ∑' j : ℕ, (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1)) := by
  have hp := pp_ne_zero (K := K)
  have h1p : (1 : K⸨X⸩) - pp ≠ 0 := by
    intro h; have := ve_v_one_sub' (K := K); rw [h, map_zero] at this; exact zero_ne_one this
  obtain ⟨hT, hR⟩ := hasSum_falseThetaFine (q := (pp : K⸨X⸩) ^ 2) (b := pp) (c := 1)
    n74_h_vp2 n74_h_vp_le (by simp)
  have eT : falseThetaFineT ((pp : K⸨X⸩) ^ 2) pp 1 = ve_Ft (-1) := by
    funext m
    rw [falseThetaFineT, ve_Ft, ← pow_mul, show (pp : K⸨X⸩) * pp ^ 2 = pp ^ 3 by ring,
      n74_h_ch2]
  set S : ℕ → K⸨X⸩ := fun j ↦ (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1))
  have eR : falseThetaFineR ((pp : K⸨X⸩) ^ 2) pp 1 = fun j ↦ (1 - pp) * S j := by
    funext n
    have hc := ve_c3_ne (K := K) n
    have hodd := n74_h_poch_odd (K := K) n
    rw [falseThetaFineR, falseThetaFineU, n74_h_P_eq, show (pp : K⸨X⸩) * pp ^ 2 = pp ^ 3 by ring]
    simp only [S]
    have e1 : ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2 + n ^ 2) * pp ^ n = pp ^ (n * (3 * n + 2)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := n74_h_ch2 n
      nlinarith
    have e2 : (1 : K⸨X⸩) - 1 * (pp ^ 2) ^ (2 * n + 1) =
        (1 - pp ^ (2 * n + 1)) * (1 + pp ^ (2 * n + 1)) := by ring
    rw [e2]
    calc (-1 : K⸨X⸩) ^ n * (pp ^ 2) ^ ((n + 1).choose 2 + n ^ 2) *
          (pp ^ n * (pp; pp ^ 2)_n) / (pp ^ 3; pp ^ 2)_n *
            ((1 - pp ^ (2 * n + 1)) * (1 + pp ^ (2 * n + 1)))
        = (-1) ^ n * ((pp ^ 2) ^ ((n + 1).choose 2 + n ^ 2) * pp ^ n) *
            (((pp; pp ^ 2)_n * (1 - pp ^ (2 * n + 1)))) / (pp ^ 3; pp ^ 2)_n *
              (1 + pp ^ (2 * n + 1)) := by ring
      _ = _ := by rw [e1, hodd]; field_simp
  rw [eT] at hT
  rw [eR] at hR hT
  have hS : Summable S := (hR.summable.mul_left (1 - pp)⁻¹).congr fun j ↦ by field_simp
  refine ⟨hS, ?_⟩
  rw [ve_F, hT.tsum_eq, tsum_mul_left]

/-- The terms `x^{l²+2l}(−x; x²)_l/(x²; x²)_{2l}` of `α₊` as a function of `x = p`. -/
noncomputable def n74_h_alphaTerm (x : K⸨X⸩) (l : ℕ) : K⸨X⸩ :=
  x ^ (l ^ 2 + 2 * l) * (-x; x ^ 2)_l / ((x ^ 2; x ^ 2)_(2 * l))

/-- `α₋(p) = α₊(−p)` termwise: the `l`-th term of `α₊` is `n74_h_alphaTerm p l`, that of `α₋` is
`n74_h_alphaTerm (−p) l`. -/
theorem n74_h_alpha_neg (l : ℕ) :
    ve_αt (1 : K⸨X⸩) l = n74_h_alphaTerm pp l ∧ ve_αt (-1 : K⸨X⸩) l = n74_h_alphaTerm (-pp) l := by
  refine ⟨by simp [ve_αt, n74_h_alphaTerm], ?_⟩
  have h : (-(pp : K⸨X⸩)) ^ (l ^ 2 + 2 * l) = (-1) ^ l * pp ^ (l ^ 2 + 2 * l) := by
    rw [neg_pow, show l ^ 2 + 2 * l = l * (l + 1) + l by ring, pow_add (-1 : K⸨X⸩),
      Even.neg_one_pow (Nat.even_mul_succ_self l), one_mul]
  simp only [ve_αt, n74_h_alphaTerm, h, neg_sq, neg_neg, one_mul]

/-- Observation M21 (v113), the formula for `ℱ(−1)` and `α₋(p) = α₊(−p)`:
`ℱ(−1) = (1 − p)·Σ_{j≥0} (−1)ʲ p^{j(3j+2)}(1 + p^{2j+1})` (the series converging), and the terms
of `α₋` are those of `α₊` with `p` replaced by `−p`.

Scope: formal, in `K⸨X⸩` over any field `K` with `p = X` (the addendum: `|p| < 1`; the analytic
statement follows by absolute convergence, not formalised). The formula for `ℱ(−1)` is proved
(the text only verified it to `p²⁴⁰`), from the Rogers–Fine identity at `a → ∞`
(`QSeries.Identities.hasSum_falseThetaFine`). Not formalised: the product formulas for `α₊`,
`β₊` and the false theta formula for `β₋`.
[formalises: v113 Observation M21 (ℱ(−1) formula and α₋(p) = α₊(−p))] -/
theorem n74_h_obsM21_part :
    (Summable (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1))) ∧
      ve_F (-1 : K⸨X⸩) =
        (1 - pp) * ∑' j : ℕ, (-1 : K⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1)))
    ∧ ∀ l : ℕ, ve_αt (1 : K⸨X⸩) l = n74_h_alphaTerm pp l ∧
      ve_αt (-1 : K⸨X⸩) l = n74_h_alphaTerm (-pp) l :=
  ⟨n74_h_F_neg_one, n74_h_alpha_neg⟩

end MockTheta.N74
