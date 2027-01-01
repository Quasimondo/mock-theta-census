module

public import MockTheta.N77W1P395
public import MockTheta.N77V1C152
import Mathlib.Tactic

/-!
# v283 Theorem 326 and Corollary 152 (1) without the transformation laws

* `n77_w1_t326_direct` (tagged): Theorem 326 on `−180° < arg t < 90°` from the direct Lemma
  P395 (2) (`n77_w1_p395_two_direct`) and `n77_w1_t326_of`;
* `n77_w1_Mk_eq`: the kernel integrals are the Mordell integrals on `Im x > 0` (the statement of
  `N21.n21_Mk_eq`), from the direct Theorem 326;
* `n77_w1_c152_one_direct` (tagged): Corollary 152 (1) with `n77_w1_Mk_eq` in place of
  `N21.n21_Mk_eq`.

Independence: a transitive dependency scan over the constants used in the types and values of
`n77_w1_t326_direct` finds none of `N21.n21_thm17`, `N21.n21_Mk_eq`, `N21.n21_M_eq`,
`N19.n19_thm16`, `N19.n19_hyp1617f`, `N19.n19_hyp1617`, `N21.n21_p306`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic MockTheta.N6 MockTheta.N16
  MockTheta.N21
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

variable {x : ℂ}

/-- **v283 Theorem 326 on `−180° < arg t < 90°`, without the transformation laws**:
`M₀(t) = B₀(t)` and `M₁(t) = B₁(t)` for all `x` with `Re x > 0` or `Im x > 0` (`t = −2πix`).

Scope: the statement of `n77_v2_t326`, proved by the text's route: Lemma P395 (2) by
Euler–Maclaurin (`n77_w1_p395_two_direct`), `μ_{j,m} = 2^m b_{j,m}`, Watson's uniqueness on `S_D`
and the identity theorem (`n77_w1_t326_of`). A transitive dependency scan certifies that neither
v24 Theorem 17 (`N21.n21_thm17`, `N21.n21_Mk_eq`, `N21.n21_M_eq`) nor Zwegers' fifth-order laws
(`N19.n19_thm16`, `N19.n19_hyp1617f`, `N19.n19_hyp1617`, `N21.n21_p306`) are used.
[formalises: v283 Theorem 326 (direct proof without transformation laws)] -/
theorem n77_w1_t326_direct {x : ℂ} (hx : 0 < x.re ∨ 0 < x.im) :
    n77_v3_M0 x = n77_v2_Bc 0 (n16_t x) ∧ n77_v3_M1 x = n77_v2_Bc 1 (n16_t x) :=
  n77_w1_t326_of n77_w1_p395_two_direct hx

/-- The kernel integrals are the Mordell integrals on `Im x > 0` (the statement of
`N21.n21_Mk_eq`), from `n77_w1_t326_direct`. -/
theorem n77_w1_Mk_eq (hx : 0 < x.im) : n21_M x (n21_delta x) = n16_M x := by
  obtain ⟨hδ, hδ'⟩ := n21_delta_spec hx
  obtain ⟨u1, u0⟩ := n77_v3_M_upper hx hδ hδ'
  obtain ⟨t0, t1⟩ := n77_w1_t326_direct (Or.inr hx)
  have ht : 0 < (n16_t x).re := by
    have : (n16_t x).re = 2 * π * x.im := by simp [n16_t]
    rw [this]; have := Real.pi_pos; positivity
  rw [n77_v2_Bc_eq_B 0 ht] at t0
  rw [n77_v2_Bc_eq_B 1 ht] at t1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [← u1, t1]; simp [n77_v2_B, n77_v2_r, n16_M]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [← u0, t0]; simp [n77_v2_B, n77_v2_r, n16_M]

/-- **v283 Corollary 152 (1), from the direct Theorem 326**: the statement of `n77_v1_c152_one`.

Scope: as in `n77_v1_c152_one`, with Theorem 326 on `Re t > 0` taken from `n77_w1_t326_direct`
(`n77_w1_Mk_eq`) instead of `N21.n21_Mk_eq` (v24 Theorem 17).
[formalises: v283 Corollary 152 (1, from the direct Theorem 326)] -/
theorem n77_w1_c152_one_direct (hx : 0 < x.im) :
    (qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
      2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (11 * x / 60) * n6_c101_psi1 (qOf x)) = -n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) +
      2 * n16_cM x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) ∧
    qOf (-x / 60) * n6_c101_f0 (qOf x) = n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
      2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (-x / 60) * n6_c101_psi0 (qOf x)) = -n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) -
      2 * n16_cP x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2)))) ∧
    qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2) =
      -n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) -
      n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) -
      (135 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) ∧
    qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x)) =
      -n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) +
      n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) -
      (135 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := by
  obtain ⟨hδ, hδ'⟩ := n21_delta_spec hx
  have h16 := n21_thm16 hx hδ hδ'
  have hM : n21_M x (n21_delta x) = n16_M x := n77_w1_Mk_eq hx
  rw [hM] at h16
  obtain ⟨c0, c1⟩ := n77_v1_chi_law hx
  have hMk : n21_Mk x = n16_M x := hM
  rw [hMk] at c0 c1
  have hr := n77_v1_root135 hx
  have m0 : n16_M x 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := rfl
  have m1 : n16_M x 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) := rfl
  refine ⟨h16, ?_, ?_⟩
  · rw [c0, m1, ← hr]; ring
  · rw [c1, m0, ← hr]; ring

end MockTheta.N77
