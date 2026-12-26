module

public import MockTheta.N77VCor141
public import MockTheta.N77J8Null
import Mathlib.Tactic

/-!
# v274 Corollary 141: indefinite theta series of any depth and with null boundary vectors

`N77VCor141.n77_vv_corollary141` proves the clause "in particular" of v274 Corollary 141 for
theta series over positive cones (`n77_vv_coneThetaK`), which covers Zwegers' series of signature
`(n − 1, 1)` with negative boundary vectors. Here the class is widened to theta series whose
exponent grows only linearly on the support (`n77_j8_linTheta`, `N77J8Cone`) and finite sums of
quotients of such series by weakly holomorphic modular forms (`n77_j8_QuotLin`). It contains:

* the depth-`d` series with the kernels `∏_{k<d} ½(sgn B(c_k, ·) − sgn B(c′_k, ·))` of
  Alexandrov–Banerjee–Manschot–Pioline under their convergence condition (`Q > 0` on the closed
  kernel cone), for every `d` and every signature (`n77_j8_abmp_quot`);
* Zwegers' series of signature `(n − 1, 1)` with null boundary vectors, when the shifted lattice
  avoids the null hyperplanes (for rational data: `B(c, ν + a) ≠ 0` for all `ν`)
  (`n77_j8_zwegers_null_quot`);
* all quotients of `n77_vv_QuotTheta` (`n77_j8_quotLin_of_quotTheta`).

None of the functions of Corollary 141 is in `n77_j8_QuotLin` (`n77_j8_cor141_lin`): the
quotients have modular growth at the cusps `0` and `½`, the functions do not.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189
open QSeries.Modular MockTheta.N58 MockTheta.N6 MockTheta.N47 MockTheta.N62

/-- `F` is a finite sum `Σᵢ Θᵢ/fᵢ` on the upper half-plane of theta series with linear support
bound `Θᵢ` (`n77_j8_linTheta nᵢ`) divided by weakly holomorphic modular forms `fᵢ ≢ 0`. -/
def n77_j8_QuotLin (F : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (H f : Fin m → ℂ → ℂ), (∀ i, n77_j8_linTheta (n i) (H i)) ∧
    (∀ i, n77_nn_WHF (f i)) ∧ (∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) ∧
    ∀ X : ℂ, 0 < X.im → F X = ∑ i, H i X / f i X

lemma n77_j8_quotLin_of_quotTheta {F : ℂ → ℂ} (h : n77_vv_QuotTheta F) : n77_j8_QuotLin F := by
  obtain ⟨m, n, H, f, hH, hf, hne, hF⟩ := h
  exact ⟨m, n, H, f, fun i ↦ n77_j8_linTheta_of_coneK (hH i), hf, hne, hF⟩

lemma n77_j8_quotLin_mg {F : ℂ → ℂ} (h : n77_j8_QuotLin F) : n74_d_modGrowth F := by
  obtain ⟨m, n, H, f, hH, hf, hne, hF⟩ := h
  exact n77_vv_mg_congr (n77_vv_mg_quot_zero (fun i ↦ n77_j8_linTheta_poly (hH i)) hf hne) hF

theorem n77_j8_not_quotLin_half {G : ℂ → ℂ} (h : ¬ n74_d_modGrowth fun x ↦ G (n74_d_p x)) :
    ¬ n77_j8_QuotLin fun X ↦ G (cexp (2 * π * I * X)) := by
  rintro ⟨m, n, H, f, hH, hf, hne, hG⟩
  exact n77_vv_not_quot_half h (fun i ↦ n77_j8_linTheta_poly (hH i)) hf hne hG

/-- Finite sums of the depth-`d` theta series `n77_j8_abmp` (any signature, the convergence
condition `Q > 0` on the closed kernel cone) divided by weakly holomorphic modular forms `≢ 0`
are in `n77_j8_QuotLin`. -/
theorem n77_j8_abmp_quot {m : ℕ} (n d : Fin m → ℕ) (A : ∀ i, Fin (n i) → Fin (n i) → ℝ)
    (c c' : ∀ i, Fin (d i) → Fin (n i) → ℝ) (a b : ∀ i, Fin (n i) → ℝ)
    (hpos : ∀ i, ∀ y ∈ n77_j8_kcone (A i) (c i) (c' i), y ≠ 0 → 0 < n77_vv_Q (A i) y)
    {f : Fin m → ℂ → ℂ} (hf : ∀ i, n77_nn_WHF (f i))
    (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    n77_j8_QuotLin fun X ↦ ∑ i, n77_j8_abmp (A i) (c i) (c' i) (a i) (b i) X / f i X :=
  ⟨m, n, fun i ↦ n77_j8_abmp (A i) (c i) (c' i) (a i) (b i), f,
    fun i ↦ n77_j8_linTheta_of_coneK (n77_j8_abmp_coneK (A i) (c i) (c' i) (hpos i) (a i) (b i)),
    hf, hne, fun _ _ ↦ rfl⟩

/-- Finite sums of Zwegers' series of signature `(nᵢ − 1, 1)` whose boundary vectors are
negative or null (with the shifted lattice away from the null hyperplanes), divided by weakly
holomorphic modular forms `≢ 0`, are in `n77_j8_QuotLin`. -/
theorem n77_j8_zwegers_null_quot {m : ℕ} (n : Fin m → ℕ) (A : ∀ i, Fin (n i) → Fin (n i) → ℝ)
    (a b c₁ c₂ : ∀ i, Fin (n i) → ℝ) (δ : Fin m → ℝ) (hA : ∀ i, n77_vv_lorentz (A i))
    (hδ : ∀ i, 0 < δ i) (h₁ : ∀ i, n77_j8_bdry (A i) (a i) (c₁ i) (δ i))
    (h₂ : ∀ i, n77_j8_bdry (A i) (a i) (c₂ i) (δ i))
    (h₁₂ : ∀ i, n77_vv_B (A i) (c₁ i) (c₂ i) < 0) {f : Fin m → ℂ → ℂ}
    (hf : ∀ i, n77_nn_WHF (f i)) (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    n77_j8_QuotLin fun X ↦ ∑ i, n77_vv_zwegers (A i) (a i) (b i) (c₁ i) (c₂ i) X / f i X :=
  ⟨m, n, fun i ↦ n77_vv_zwegers (A i) (a i) (b i) (c₁ i) (c₂ i), f,
    fun i ↦ n77_j8_zwegers_null (hA i) (hδ i) (h₁ i) (h₂ i) (h₁₂ i), hf, hne,
    fun _ _ ↦ rfl⟩

/-- The clause "in particular" of v274 Corollary 141 for theta series with linear support
bound (all depths, null boundary vectors). -/
theorem n77_j8_cor141_lin :
    (¬ n77_j8_QuotLin (fun x ↦ n21_F (qOf x) (-1)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ n21_Fc (qOf x) (-1)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ n58_r_R 0 (qOf x)) ∧
      ¬ n77_j8_QuotLin (fun x ↦ n58_r_R 1 (qOf x))) ∧
    (¬ n77_j8_QuotLin (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_j8_QuotLin (fun X ↦ -n74_d_G (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_j8_QuotLin (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_j8_QuotLin (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) ∧
    (∀ n : ℤ,
      ¬ n77_j8_QuotLin (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1))) ∧
      ¬ n77_j8_QuotLin
        (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1))))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n77_vv_thm19c74
  obtain ⟨r1, r0⟩ := n77_vv_theta4R_74
  obtain ⟨⟨g1, -⟩, ⟨g2, -⟩, ⟨g3, -⟩, ⟨g4, -⟩⟩ := n77_tt_cor14
  obtain ⟨-, -, w⟩ := n77_tt_cor13
  refine ⟨⟨fun h ↦ h1 (n77_j8_quotLin_mg h), fun h ↦ h2 (n77_j8_quotLin_mg h),
    fun h ↦ h3 (n77_j8_quotLin_mg h), fun h ↦ h4 (n77_j8_quotLin_mg h),
    fun h ↦ r1 (n77_j8_quotLin_mg h), fun h ↦ r0 (n77_j8_quotLin_mg h),
    fun h ↦ r0 (n77_vv_mg_mul n77_vv_theta4_mg (n77_j8_quotLin_mg h)),
    fun h ↦ r1 (n77_vv_mg_mul n77_vv_theta4_mg (n77_j8_quotLin_mg h))⟩,
    ⟨n77_j8_not_quotLin_half (G := fun p ↦ n74_d_G 1 p) g1,
      n77_j8_not_quotLin_half (G := fun p ↦ -n74_d_G (-1) p) g2,
      n77_j8_not_quotLin_half (G := fun p ↦ n74_d_Gp 1 p) g3,
      n77_j8_not_quotLin_half (G := fun p ↦ n74_d_Gp (-1) p) g4⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · exact n77_j8_not_quotLin_half (G := fun p ↦ cω p (p ^ (n + 1))) (w n).1.1
  · exact n77_j8_not_quotLin_half (G := fun p ↦ cω p (-(p ^ (n + 1)))) (w n).2.1

/-- **v274 Corollary 141**, for the classes of Theorem 305, with the clause "in particular" for
indefinite theta series of every depth `d` (over positive cones) and for depth `1` also with
null boundary vectors. (A) none of the functions of (i)–(iii) is in the class `n77_pp_ClassDW`
of Theorem 305 (`n77_pp_corollary141W`); (B) none is a finite sum `Σᵢ Θᵢ/fᵢ` of theta series
with linear support bound `Θᵢ` divided by weakly holomorphic modular forms `fᵢ ≢ 0`
(`n77_j8_cor141_lin`); (C) this class contains the quotients of the depth-`d` series of
Alexandrov–Banerjee–Manschot–Pioline (`n77_j8_abmp`, any `d`, any signature), of Zwegers' series
of signature `(n − 1, 1)` with negative or null boundary vectors (`n77_j8_zwegers_null`), and all
quotients of `n77_vv_QuotTheta`.

Scope: as in `n77_vv_corollary141` for (A). Indefinite theta series are taken in the
absolutely convergent form: bounded coefficients (sign kernels, characters, shifts of the
lattice; real data allowed) supported where the exponent is `≥ ε·Σ|νᵢ| − K`. For the depth-`d`
kernels the convergence condition is taken in the form "`Q > 0` on the closed kernel cone
`B(c_k, y)·B(c′_k, y) ≤ 0`"; the Gram-matrix conditions of the literature are not derived. For
null boundary vectors (depth `1`) the shifted lattice must avoid the null hyperplanes
(`n77_j8_bdry`; for rational data this is `B(c, ν + a) ≠ 0`, `n77_j8_delta_of_rat`). Not
formalised: depth `d ≥ 2` with null boundary vectors, and series that converge only after a
regularisation along null hyperplanes.
[formalises: v274 Corollary 141 (except null cones of depth at least 2)] -/
theorem n77_j8_corollary141 :
    type_of% n77_pp_corollary141W ∧ type_of% n77_j8_cor141_lin ∧
    (∀ {F : ℂ → ℂ}, n77_vv_QuotTheta F → n77_j8_QuotLin F) ∧
    type_of% @n77_j8_abmp_quot ∧ type_of% @n77_j8_zwegers_null_quot ∧
    type_of% @n77_j8_delta_of_rat :=
  ⟨n77_pp_corollary141W, n77_j8_cor141_lin, n77_j8_quotLin_of_quotTheta, @n77_j8_abmp_quot,
    @n77_j8_zwegers_null_quot, @n77_j8_delta_of_rat⟩

end MockTheta.N77

end
