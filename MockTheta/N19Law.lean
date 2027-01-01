module

public import MockTheta.N19Core
public import MockTheta.N19Indef
public import MockTheta.N19Hecke
public import MockTheta.N19Cone
import Mathlib.Tactic

/-!
# The transformation laws of the fifth-order mock theta functions `f₀`, `f₁`

`n19_hyp1617f`: for `x` in the upper half-plane, `q = e(x)`, `p = e(−1/(2x))`, `t = −2πix`,

  `q^{11/60}f₁(q) = M₁ + 2c₊p^{−1/120}(F₀(p) − 1) − 2c₋p^{71/120}F₁(p)`,
  `q^{−1/60}f₀(q) = M₀ + 2c₋p^{−1/120}(F₀(p) − 1) + 2c₊p^{71/120}F₁(p)`,

with the Mordell integrals `M₁ = (60t/π)^{1/2}L(2/5, 10t)`, `M₀ = (60t/π)^{1/2}L(1/5, 10t)`
(`N16.n16_Hyp1617f`: the first and the third law of Theorem 16 of v24 with the integrals in the
form of Theorem 17). The proof is Zwegers' (*Mock theta functions*, thesis, Utrecht 2002,
Chapters 2 and 4), specialised to the form `5a² − 2b²`:

* the `S`-law `Θ = P + P⁻ + S` of the indefinite theta series (`n19_indef_S`) at
  `u = (x/2, ½)`, resp. `(3x/2, ½)`, with `(m₁, m₂) = (2, −3)`;
* `Θ = (q; q)_∞·f₀(q)`, resp. `(q; q)_∞·f₁(q)` (`n19_Theta_f0`, `n19_Theta_f1`): the cone sum
  is Andrews' Hecke-type series (`n19_cone_theta0`, `n19_hecke_f0`);
* the Mordell part is `(q; q)_∞·q^{1/60}M₀`, resp. `(q; q)_∞·q^{−11/60}M₁` (`n19_P_f0`,
  `n19_P_f1`);
* the dual sum `S` is a combination of `(p²; p²)_∞(F₀(p) − 1)` and `(p²; p²)_∞F₁(p)`
  (`n19_S_f0`, `n19_S_f1`: `n19_cone_dual0`, `n19_hecke_F0`, `n19_hecke_F1`);
* division by `(q; q)_∞` with the transformation of `η` (`n19_core`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N19

open N6 N16 QSeries.Analytic QSeries.Modular QSeries.AppellLerch

/-- The law of `f₀`, from the two evaluations of the specialised `S`-law. -/
lemma n19_f0_of {x : ℂ} (hx : 0 < x.im)
    (hT : n19_Theta x (x / 2) (1 / 2) = (qOf x; qOf x)_∞ * n6_c101_f0 (qOf x))
    (hS : n19_S x (x / 2) (1 / 2) 2 (-3) = 1 / (√10 * x) *
      (2 * I * cexp (2 * π * I * (-x / 40)) * cexp (2 * π * I * (1 / (16 * x))) *
        (2 * Real.sin (π / 5) * cexp (2 * π * I * (-1 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F0 (qOf (-1 / x / 2)) -
              (qOf (-1 / x); qOf (-1 / x))_∞) +
          2 * Real.sin (2 * π / 5) * cexp (2 * π * I * (-4 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F1 (qOf (-1 / x / 2)))))) :
    qOf (-x / 60) * n6_c101_f0 (qOf x) = n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
      2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have h := n19_indef_S hx (x / 2) (1 / 2) 2 (-3)
  rw [hT, hS, n19_P_f0 hx] at h
  have c := n19_core hx (y₁ := x / 60) (y₂ := -x / 40) (by ring) h
  obtain ⟨hM, hP⟩ := n19_consts hx
  have e1 : qOf (-x / 60) = cexp (2 * π * I * (-(x / 60))) := by
    rw [qOf]; congr 1; ring
  have e2 : qOf (-(-1 / x) / 240) = cexp (2 * π * I * (1 / (240 * x))) := by
    rw [qOf]; congr 1; field_simp
  have e3 : qOf (71 * (-1 / x) / 240) = cexp (2 * π * I * (-71 / (240 * x))) := by
    rw [qOf]; congr 1; field_simp
  rw [hM, hP, e1, e2, e3]
  linear_combination c

/-- The law of `f₁`, from the two evaluations of the specialised `S`-law. -/
lemma n19_f1_of {x : ℂ} (hx : 0 < x.im)
    (hT : n19_Theta x (3 * x / 2) (1 / 2) = (qOf x; qOf x)_∞ * n6_c101_f1 (qOf x))
    (hS : n19_S x (3 * x / 2) (1 / 2) 2 (-3) = 1 / (√10 * x) *
      (2 * I * cexp (2 * π * I * (-9 * x / 40)) * cexp (2 * π * I * (1 / (16 * x))) *
        (2 * Real.sin (2 * π / 5) * cexp (2 * π * I * (-1 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F0 (qOf (-1 / x / 2)) -
              (qOf (-1 / x); qOf (-1 / x))_∞) -
          2 * Real.sin (π / 5) * cexp (2 * π * I * (-4 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F1 (qOf (-1 / x / 2)))))) :
    qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
      2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have h := n19_indef_S hx (3 * x / 2) (1 / 2) 2 (-3)
  rw [hT, hS, n19_P_f1 hx, sub_eq_add_neg, ← neg_mul, ← neg_mul] at h
  have c := n19_core hx (y₁ := -11 * x / 60) (y₂ := -9 * x / 40) (by ring) h
  obtain ⟨hM, hP⟩ := n19_consts hx
  have e1 : qOf (11 * x / 60) = cexp (2 * π * I * (-(-11 * x / 60))) := by
    rw [qOf]; congr 1; ring
  have e2 : qOf (-(-1 / x) / 240) = cexp (2 * π * I * (1 / (240 * x))) := by
    rw [qOf]; congr 1; field_simp
  have e3 : qOf (71 * (-1 / x) / 240) = cexp (2 * π * I * (-71 / (240 * x))) := by
    rw [qOf]; congr 1; field_simp
  rw [hM, hP, e1, e2, e3]
  linear_combination c

/-! ### The two sides of the specialised `S`-law -/

lemma n19_Theta_f0 {x : ℂ} (hx : 0 < x.im) :
    n19_Theta x (x / 2) (1 / 2) = (qOf x; qOf x)_∞ * n6_c101_f0 (qOf x) := by
  rw [n19_hecke_f0 (qOf_ne_zero x) (norm_qOf_lt_one hx)]
  exact n19_cone_theta0 (sg := n19_sg) (fun _ ↦ rfl) (qOf x) rfl (n19_Theta_summable hx _ _)

lemma n19_Theta_f1 {x : ℂ} (hx : 0 < x.im) :
    n19_Theta x (3 * x / 2) (1 / 2) = (qOf x; qOf x)_∞ * n6_c101_f1 (qOf x) := by
  rw [n19_hecke_f1 (qOf_ne_zero x) (norm_qOf_lt_one hx)]
  exact n19_cone_theta1 (sg := n19_sg) (fun _ ↦ rfl) (qOf x) rfl (n19_Theta_summable hx _ _)

lemma n19_p_norm {x : ℂ} (hx : 0 < x.im) : ‖qOf (-1 / x / 2)‖ < 1 := by
  refine norm_qOf_lt_one ?_
  have := mordell_inv_im hx
  rw [Complex.div_im]
  simpa using this

lemma n19_p_sq (x : ℂ) : qOf (-1 / x) = qOf (-1 / x / 2) ^ 2 := by
  rw [qOf_pow]; congr 1; push_cast; ring

lemma n19_S_f0 {x : ℂ} (hx : 0 < x.im) :
    n19_S x (x / 2) (1 / 2) 2 (-3) = 1 / (√10 * x) *
      (2 * I * cexp (2 * π * I * (-x / 40)) * cexp (2 * π * I * (1 / (16 * x))) *
        (2 * Real.sin (π / 5) * cexp (2 * π * I * (-1 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F0 (qOf (-1 / x / 2)) -
              (qOf (-1 / x); qOf (-1 / x))_∞) +
          2 * Real.sin (2 * π / 5) * cexp (2 * π * I * (-4 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F1 (qOf (-1 / x / 2))))) := by
  rw [n19_S, n19_cone_dual0 (sg := n19_sg) (p := qOf (-1 / x / 2)) (fun _ ↦ rfl) hx rfl
    (n19_S_summable hx _ _ 2 (-3)), ← n19_hecke_F0 (qOf_ne_zero _) (n19_p_norm hx),
    ← n19_hecke_F1 (qOf_ne_zero _) (n19_p_norm hx), n19_p_sq]

lemma n19_S_f1 {x : ℂ} (hx : 0 < x.im) :
    n19_S x (3 * x / 2) (1 / 2) 2 (-3) = 1 / (√10 * x) *
      (2 * I * cexp (2 * π * I * (-9 * x / 40)) * cexp (2 * π * I * (1 / (16 * x))) *
        (2 * Real.sin (2 * π / 5) * cexp (2 * π * I * (-1 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F0 (qOf (-1 / x / 2)) -
              (qOf (-1 / x); qOf (-1 / x))_∞) -
          2 * Real.sin (π / 5) * cexp (2 * π * I * (-4 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * n6_c101_F1 (qOf (-1 / x / 2))))) := by
  rw [n19_S, n19_cone_dual1 (sg := n19_sg) (p := qOf (-1 / x / 2)) (fun _ ↦ rfl) hx rfl
    (n19_S_summable hx _ _ 2 (-3)), ← n19_hecke_F0 (qOf_ne_zero _) (n19_p_norm hx),
    ← n19_hecke_F1 (qOf_ne_zero _) (n19_p_norm hx), n19_p_sq]

/-- The laws of `f₁`, `f₀` of Theorem 16 of v24 with the Mordell integrals of Theorem 17
(`N16.n16_Hyp1617f`), without hypotheses. -/
theorem n19_hyp1617f : n16_Hyp1617f := fun _ hx ↦
  ⟨n19_f1_of hx (n19_Theta_f1 hx) (n19_S_f1 hx), n19_f0_of hx (n19_Theta_f0 hx) (n19_S_f0 hx)⟩

end MockTheta.N19
