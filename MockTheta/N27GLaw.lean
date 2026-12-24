module

public import MockTheta.N27GBridge
public import MockTheta.N27GConst
import Mathlib.Tactic

/-!
# The continued law of the pair below the axis (helper G of N27)

Conditional theorems: from Theorem 40 of v59 (`n27_T40`), Theorem 49 of v65 (third form) and the
two eigen-relations `M·V_±(P) = ρ_±·V_±(R)` (Proposition T of v39, Proposition T′ of v59), all
taken as hypotheses, to

* `n27_g_T45`: from Theorem 40 alone, `N = n₊·V₊(R) + n₋·V₋(R)` with
  `n₊ = R^{1/6}𝔣(u)^{−2}·μ(½; τ) + ½Δ(R) − ½ρ₊Δ(P)`, `n₋ = ½[𝔱(R) − ρ₋𝔱(P)]` (Theorem 45 (i), (ii)
  of v61);
* `n27_g_nplus`: from Theorem 49 and Theorem 47 of v64, that `n₊` is `½[W(R) − ρ₊W(P)]`;
* `n27_g_components`: `N = ½[W(R) − ρ₊W(P)]·V₊(R) + ½[𝔱(R) − ρ₋𝔱(P)]·V₋(R)`;
* `n27_g_coord_unique`, `n27_g_coord`: `V₊(t)`, `V₋(t)` are a basis of `ℂ²`;
* `n27_g_law`: `N = G(R) − M·G(P)`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic QSeries.Modular MockTheta.N14
  MockTheta.N18 MockTheta.N20

/-- Theorem 40 of v59 with (P), (I1), (I2), (I3) and the laws of `𝔣` and `η`: the components of
`N` in the basis `V₊(R)`, `V₋(R)` are `n₊ = R^{1/6}𝔣(u)^{−2}·μ(½; τ) + ½Δ(R) − ½ρ₊Δ(P)` and
`n₋ = ½[𝔱(R) − ρ₋𝔱(P)]` (`u = −τ`, `R^{1/6} = e^{−πiτ/6}`). -/
theorem n27_g_T45 {τ : ℂ} (hτ : τ.im < 0) (h40 : n27_N τ = n27_T40 τ) :
    n27_N τ = (cexp (-(π * I * τ / 6)) / weberF (-τ) ^ 2 * n27_mu τ (1 / 2) +
        1 / 2 * n18_Delta (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_Delta (-n27_P τ)) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) := by
  have h0 := n27_g_ne_zero hτ
  have hR0 := n27_g_R_ne τ
  have hR := n27_g_norm_R hτ
  have hP0 := n27_g_P_ne τ
  have hP := n27_g_norm_P hτ
  have hc := n27_g_cc_ne hτ
  have hK1 := n27_g_weber_eq hτ
  have hK2 := n27_g_eta_eq hτ
  have hφ := n18_phi_eq_prod hR0 hR
  have hPiR := n18_Pi_ne_zero hR
  have hJR := QSeries.Analytic.qPochhammerInf_self_ne_zero (n18_norm_sq_lt hR)
  have hρP : n27_rhoP τ = I * n27_cc τ * cexp (-(π * I * (τ + 1 / τ) / 6)) := rfl
  have hρM : n27_rhoM τ = n27_cc τ * cexp (-(π * I * (τ + 1 / τ) / 6)) := rfl
  rw [h40, n27_T40, n27_g_nvec hR0 hR, n27_g_q0vec, n20_I2 hR0 hR, n27_g_q1vec hR0 hR, n27_Lam,
    n27_CP, n27_g_S_one hP0 hP, n27_g_S_th, n27_g_nu_b hτ, hφ, hρP, hρM, n18_Delta, n18_Delta,
    neg_sq, neg_sq, n27_g_weberF]
  rw [n27_g_e2, n27_g_e3 hτ, n27_g_e4 hτ, n27_g_e7, hK1]
  rw [n27_g_e5, n27_g_e6 hτ] at hK2
  rw [hK2]
  have ha0 : cexp (π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hd0 : cexp (π * I / (24 * τ)) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * τ / 24) = a at *
  generalize cexp (π * I / (24 * τ)) = d at *
  generalize (-n27_R τ; n27_R τ ^ 2)_∞ = PiR at *
  generalize (n27_R τ ^ 2; n27_R τ ^ 2)_∞ = JR at *
  generalize n27_cc τ = c at *
  generalize n20_Vp (n27_R τ) = v
  generalize n20_Vm (n27_R τ) = w
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- Theorem 49 (third form) with Theorem 47 at `R` and `P` and the laws of `𝔣` and `η`:
`R^{1/6}𝔣(u)^{−2}·μ(½; τ) + ½Δ(R) − ½ρ₊Δ(P) = ½[W(R) − ρ₊W(P)]`. -/
theorem n27_g_nplus {τ : ℂ} (hτ : τ.im < 0)
    (h49 : n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3)) :
    cexp (-(π * I * τ / 6)) / weberF (-τ) ^ 2 * n27_mu τ (1 / 2) +
        1 / 2 * n18_Delta (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_Delta (-n27_P τ) =
      1 / 2 * (n18_W (n27_R τ) - n27_rhoP τ * n18_W (n27_P τ)) := by
  have hR0 := n27_g_R_ne τ
  have hR := n27_g_norm_R hτ
  have hP0 := n27_g_P_ne τ
  have hP := n27_g_norm_P hτ
  have hc := n27_g_cc_ne hτ
  have hK1 := n27_g_weber_eq hτ
  have hK2 := n27_g_eta_eq hτ
  have hWR := n18_W_sub_Delta hR0 hR
  have hWP := n18_W_sub_Delta hP0 hP
  have hφ := n18_phi_eq_prod hR0 hR
  have hPiR := n18_Pi_ne_zero hR
  have hJR := QSeries.Analytic.qPochhammerInf_self_ne_zero (n18_norm_sq_lt hR)
  have hρP : n27_rhoP τ = I * n27_cc τ * cexp (-(π * I * (τ + 1 / τ) / 6)) := rfl
  rw [n18_Delta, neg_sq] at hWR hWP
  rw [h49, hφ, hρP, n18_Delta, n18_Delta, neg_sq, neg_sq, n27_g_weberF, n27_g_e1, n27_g_e3 hτ,
    n27_g_e4 hτ, n27_g_e7]
  rw [n27_g_e5, n27_g_e6 hτ] at hK2
  have ha0 : cexp (π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hd0 : cexp (π * I / (24 * τ)) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * τ / 24) = a at *
  generalize cexp (π * I / (24 * τ)) = d at *
  generalize (-n27_P τ; n27_P τ ^ 2)_∞ = PiP at *
  generalize (n27_P τ ^ 2; n27_P τ ^ 2)_∞ = JP at *
  generalize (-n27_R τ; n27_R τ ^ 2)_∞ = PiR at *
  generalize (n27_R τ ^ 2; n27_R τ ^ 2)_∞ = JR at *
  generalize n27_cc τ = c at *
  generalize n18_W (n27_R τ) = W at *
  generalize n18_W (n27_P τ) = W' at *
  generalize n18_Stheta (-n27_R τ) = S at *
  generalize n18_Stheta (-n27_P τ) = S' at *
  generalize n14_frakm (n27_R τ ^ 2) = m at *
  generalize n14_frakm (n27_P τ ^ 2) = m' at *
  subst hK1 hK2
  obtain rfl : W = S / (PiR * JR) + (2 * m / PiR ^ 2 - PiR ^ 6 * JR / 4) := by
    linear_combination hWR
  obtain rfl : W' = S' / (a * d * PiR * (I * (a ^ 2)⁻¹ * (d ^ 2)⁻¹ * JR / c)) +
      (2 * m' / (a * d * PiR) ^ 2 -
        (a * d * PiR) ^ 6 * (I * (a ^ 2)⁻¹ * (d ^ 2)⁻¹ * JR / c) / 4) := by
    linear_combination hWP
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **Theorem 41 of v59 / Theorem 50 of v65, the components** (conditional theorem). For
`Im τ < 0`: `N = n₊·V₊(R) + n₋·V₋(R)` with `n₊ = ½[W(R) − ρ₊W(P)]`, `n₋ = ½[𝔱(R) − ρ₋𝔱(P)]`.

Scope: `τ ∈ ℂ`, `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`; `N` is `n27_N` (the kernel integrals
of v39 §1 below the axis, on the line `η = −¼`), `ρ_±` are `n27_rhoP`, `n27_rhoM`, `𝔱`, `V_±`
are `n20_frt`, `n20_Vp`, `n20_Vm`, and `W = s₀ + (−t; t²)∞·𝔪(−t)` is `n18_W` (the `W` of
Theorem 50 of v65; the `W` of v59, with `¼μ(−t) − A(t)` in place of `𝔪(−t)`, is the same by
Theorem 48 (1) of v64, see `n27_g_theorem41`). The coordinates are unique
(`n27_g_coord_unique`). Clauses covered: both formulas of Theorem 41 of v59 (with the `W` of
v65), the formula for `n₊` of Theorem 50 of v65 and (i) of Theorem 45 of v61. Hypotheses, at
the point `τ`: Theorem 40 of v59 (`h40`) and Theorem 49 of v65 in its third form (`h49`). The
proof is that of Theorem 50 of v65: Theorem 45 (i), (ii) of v61 (`n27_g_T45`: Theorem 40 with
(P), (I1), (I2), (I3), Weber's `𝔣(−1/u) = 𝔣(u)` and the eta law, all proved), then Theorem 49
with Theorem 47 of v64 at `R` and at `P` (`n27_g_nplus`); not the route of v59 (Lemma P13,
(I4), (L1), (L3)). -/
theorem n27_g_components {τ : ℂ} (hτ : τ.im < 0) (h40 : n27_N τ = n27_T40 τ)
    (h49 : n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3)) :
    n27_N τ = (1 / 2 * (n18_W (n27_R τ) - n27_rhoP τ * n18_W (n27_P τ))) • n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) := by
  rw [n27_g_T45 hτ h40, n27_g_nplus hτ h49]

/-! ### The basis `V₊(t)`, `V₋(t)` -/

/-- The coordinates in the basis `V₊(t)`, `V₋(t)` are unique (`A₁B₀ + A₀B₁ = 2`). -/
theorem n27_g_coord_unique {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {a b a' b' : ℂ}
    (h : a • n20_Vp t + b • n20_Vm t = a' • n20_Vp t + b' • n20_Vm t) : a = a' ∧ b = b' := by
  have hw := n20_wronskian ht0 ht
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [n20_Vp, n20_Vm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h1 h2
  have h2' : (a - a') * n20_A0 t - (b - b') * n20_B0 t = 0 := by
    apply mul_left_cancel₀ ht0
    linear_combination h2
  constructor
  · have : (a - a') * 2 = 0 := by
      linear_combination n20_B0 t * h1 + n20_B1 t * h2' - (a - a') * hw
    linear_combination this / 2
  · have : (b - b') * 2 = 0 := by
      linear_combination n20_A0 t * h1 - n20_A1 t * h2' - (b - b') * hw
    linear_combination this / 2

/-- The coordinates of a vector `z` in the basis `V₊(t)`, `V₋(t)`. -/
theorem n27_g_coord {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (z : ℂ × ℂ) :
    z = ((n20_B0 t * z.1 + n20_B1 t * z.2 / t) / 2) • n20_Vp t +
      ((n20_A0 t * z.1 - n20_A1 t * z.2 / t) / 2) • n20_Vm t := by
  have hw := n20_wronskian ht0 ht
  ext
  · simp only [n20_Vp, n20_Vm, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination (-(z.1 * t)) * hw
  · simp only [n20_Vp, n20_Vm, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination (-z.2) * hw

/-- `M·(x·V₋(P) + y·V₊(P)) = x·ρ₋·V₋(R) + y·ρ₊·V₊(R)`, given the two eigen-relations. -/
theorem n27_g_M_apply {τ : ℂ}
    (hT : n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ)) (x y : ℂ) :
    n27_M τ (x • n20_Vm (n27_P τ) + y • n20_Vp (n27_P τ)) =
      (x * n27_rhoM τ) • n20_Vm (n27_R τ) + (y * n27_rhoP τ) • n20_Vp (n27_R τ) := by
  rw [map_add, map_smul, map_smul, hT, hT2, smul_smul, smul_smul]

/-- **The continued law of the pair** below the axis (conditional theorem; Theorem 50 of v65,
Corollary of Theorem 41 of v59): `N = G(R) − M·G(P)`, `G = ½𝔱·V₋ + ½W·V₊`.

Scope: `τ ∈ ℂ`, `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`; `N`, `M` are `n27_N`, `n27_M` (v39
§1 below the axis), `G` is `n20_G` (with `W = s₀ + (−t; t²)∞·𝔪(−t)`, `n18_W`), `ρ_±` are
`n27_rhoP`, `n27_rhoM`. Clauses covered: `N = G(R) − M·G(P)` of Theorem 50 of v65 (and of the
Corollary of Theorem 41 of v59, with the `W` of v65). Hypotheses, at the point `τ`: Theorem 40
of v59 (`h40`), Theorem 49 of v65, third form (`h49`), Proposition T (i) of v39
(`hT`: `M·V₊(P) = ρ₊·V₊(R)`) and Proposition T′ of v59 (`hT2`: `M·V₋(P) = ρ₋·V₋(R)`). Proof:
`n27_g_components` and the two eigen-relations. -/
theorem n27_g_law {τ : ℂ} (hτ : τ.im < 0) (h40 : n27_N τ = n27_T40 τ)
    (h49 : n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3))
    (hT : n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ))
    (hT2 : n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ)) :
    n27_N τ = n20_G (n27_R τ) - n27_M τ (n20_G (n27_P τ)) := by
  rw [n27_g_components hτ h40 h49, n20_G, n20_G, n27_g_M_apply hT hT2]
  module

end MockTheta.N27
