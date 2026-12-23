module

public import MockTheta.N27Pair
public import MockTheta.N26T84
public import MockTheta.N26T48c
import Mathlib.Tactic

/-!
# Theorem 84 of v84 and Theorem 48 of v64, with the kernel integrals

* `n27_theorem84`: for `Im u > 0`, the continued law of the pair for the Borel sums,
  `N = 𝐠_ν(R) − M·𝐠_ν̃(R̃)`, with `N = N(−u)`, `M = M(−u)` the kernel integrals and the matrix of
  state integrals of v39 §1 at `τ = −u` (`n27_N`, `n27_M`); Theorem 50 of v65 and the law of
  `V₊` are proved (`MockTheta.N27Pair`), so `MockTheta.N26.n26_theorem84` applies without
  hypotheses.
* `n27_theorem48`: Theorem 48 of v64 with the last clause of part 4,
  `N(τ) = G(R) − M(τ)·G(R̃)`.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26

/-- `R(−u) = e^{πiu}`. -/
lemma n27_R_neg (u : ℂ) : n27_R (-u) = cexp (π * I * u) := by
  rw [n27_R]; congr 1; ring

/-- `P(−u) = e^{−πi/u}`. -/
lemma n27_P_neg (u : ℂ) : n27_P (-u) = cexp (-(π * I) / u) := by
  rw [n27_P]; congr 1; rw [div_neg, neg_div]

/-- `(−u)^{−1/2} = (−iu)^{−1/2}·e^{πi/4}` for `Im u > 0` (principal powers). -/
lemma n27_cpow_neg_half {u : ℂ} (hu : 0 < u.im) :
    (-u) ^ (-(1 / 2) : ℂ) = (-I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I / 4) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hz0 : -I * u ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hu0
  have hre : 0 < (-I * u).re := by simpa using hu
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hargI : (-I).arg = -(π / 2) := Complex.arg_neg_I
  have hmul : -u = -I * u * -I := by
    have := I_mul_I
    linear_combination -u * this
  have hlog : Complex.log (-I * u * -I) = Complex.log (-I * u) + Complex.log (-I) := by
    apply (Complex.log_mul_eq_add_log_iff hz0 (neg_ne_zero.2 I_ne_zero)).2
    rw [hargI]
    rw [abs_lt] at harg
    constructor <;> linarith [Real.pi_pos]
  have hlogI : Complex.log (-I) = -(π / 2) * I := Complex.log_neg_I
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 hu0), Complex.cpow_def_of_ne_zero hz0,
    ← Complex.exp_add, hmul, hlog, hlogI]
  congr 1
  ring

/-- `ρ₊(τ)` at `τ = −u` is the `ρ₊` of v84 (`MockTheta.N26.n26_t84_rho`). -/
theorem n27_rhoP_neg {u : ℂ} (hu : 0 < u.im) : n27_rhoP (-u) = n26_t84_rho u := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have h4 : cexp (π * I / 4) * cexp (π * I / 4) = I := by
    rw [← Complex.exp_add, show π * I / 4 + π * I / 4 = π / 2 * I by ring, Complex.exp_mul_I]
    simp
  have he : -(π * I * (-u + 1 / -u) / 6) = π * I * (u + 1 / u) / 6 := by
    field_simp
    ring
  rw [n27_rhoP, n26_t84_rho, n27_cpow_neg_half hu, he]
  linear_combination (I * (-I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I * (u + 1 / u) / 6)) * h4 +
    ((-I * u) ^ (-(1 / 2) : ℂ) * cexp (π * I * (u + 1 / u) / 6)) * I_mul_I

/-- Theorem 50 of v65 at `τ = −u`: `N(−u) = G(R) − M(−u)·G(R̃)`, `R = e^{πiu}`, `R̃ = e^{−πi/u}`. -/
theorem n27_law_neg {u : ℂ} (hu : 0 < u.im) :
    n27_N (-u) = n20_G (cexp (π * I * u)) - n27_M (-u) (n20_G (cexp (-(π * I) / u))) := by
  have h := n27_pair_law (τ := -u) (by simpa using hu)
  rwa [n27_R_neg, n27_P_neg] at h

/-- The law of `V₊` at `τ = −u`: `M(−u)·V₊(R̃) = ρ₊·V₊(R)`. -/
theorem n27_Vp_neg {u : ℂ} (hu : 0 < u.im) :
    n27_M (-u) (n20_Vp (cexp (-(π * I) / u))) = n26_t84_rho u • n20_Vp (cexp (π * I * u)) := by
  have h := n27_propT_i (τ := -u) (by simpa using hu)
  rwa [n27_R_neg, n27_P_neg, n27_rhoP_neg hu] at h

/-- **Theorem 84** (v84): let `Im u > 0`, `R = e^{πiu}`, `R̃ = e^{−πi/u}`, `β ∉ ℤ + uℤ`,
`ν = e^{2πiβ}`, `ν̃ = e^{−2πiβ/u}`, `𝐠_ν(R) = (g_ν(−1), g_ν(−1/R²))` for the pair at the nome `R`
and `𝐠_ν̃(R̃)` the same at the nome `R̃`. Then the continued law of the pair holds for them:
`N = 𝐠_ν(R) − M·𝐠_ν̃(R̃)`, that is `n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)]`.

Scope: the whole theorem, without hypotheses (Theorem 50 of v65 is `n27_theorem50`, the law
of `V₊` is `n27_propT_i`, Theorem 80 of v82 is `MockTheta.N20.n20_theorem80`). `u, β ∈ ℂ`,
`Im u > 0`, `β ≠ m + ku` for all integers `m`, `k`. `N`, `M` are `n27_N (−u)`, `n27_M (−u)`: the
kernel integrals and the matrix of state integrals of v39 §1 at `τ = −u` below the axis, taken
along the lines of v55, v56 with `Φ_b` by its product at the modulus `1/τ` (Lemma P58 of v88,
which identifies them with the continuations from above the axis, is not formalised).
`𝐠_ν(R)` is `n26_t84_gvec`, `W_{[β]} = W + 2ε(ν)` is `n26_t84_Wdir`, `ε` is `n18_eps`, `ρ₊` is
`n26_t84_rho` (equal to `n27_rhoP (−u)`, `n27_rhoP_neg`). The second form is stated as the
decomposition `N = n₊·V₊(R) + n₋·V₋(R)` with `n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)]`,
`n₋ = ½[𝔱(R) − ρ₋·𝔱(R̃)]` (`V₊(R)`, `V₋(R)` are a basis, `n27_g_coord_unique`); the third
conjunct is the equivalent law `ε[β](u) = ρ₊·ε[−β/u](−1/u)` of the proof.
[formalises: v84 Theorem 84] -/
theorem n27_theorem84 {u β : ℂ} (hu : 0 < u.im) (hβ : ∀ m k : ℤ, β ≠ m + k * u) :
    n27_N (-u) = n26_t84_gvec (cexp (π * I * u)) (cexp (2 * π * I * β)) -
        n27_M (-u) (n26_t84_gvec (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u))) ∧
    n27_N (-u) =
      (1 / 2 * (n26_t84_Wdir (cexp (π * I * u)) (cexp (2 * π * I * β)) -
        n26_t84_rho u * n26_t84_Wdir (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)))) •
          n20_Vp (cexp (π * I * u)) +
      (1 / 2 * (n20_frt (cexp (π * I * u)) - n27_rhoM (-u) * n20_frt (cexp (-(π * I) / u)))) •
          n20_Vm (cexp (π * I * u)) ∧
    n18_eps (cexp (π * I * u)) (cexp (2 * π * I * β)) =
      n26_t84_rho u * n18_eps (cexp (-(π * I) / u)) (cexp (-(2 * π * I * β) / u)) := by
  have hτ : (-u).im < 0 := by simpa using hu
  obtain ⟨h1, h2, h3⟩ := n26_theorem84 hu hβ (n27_M (-u)) (n27_N (-u)) (n27_law_neg hu)
    (n27_Vp_neg hu)
  refine ⟨h1, ?_, h3⟩
  have hc := n27_g_components hτ (n27_theorem40 hτ) (n27_pair_h49 _ hτ)
  rw [n27_R_neg, n27_P_neg, n27_rhoP_neg hu] at hc
  rw [← h2 _ rfl]
  exact hc

/-- **Theorem 48** (v64), all four parts: (1) `𝔪(q) = ½μ(q) − (q; q)∞⁵/(4(q²; q²)∞⁴)
= ¼μ(q) − A(−q)`; (2) (I4′) of v62; (3) (I4) of v59, `W − Δ = Ω₀`, that is `W = W*`;
(4) `G = G*`, and `N(τ) = G(R) − M(τ)·G(R̃)` with `G = ½𝔱·V₋ + ½W·V₊` (Observation S2 of v57 in
the form of v58).

Scope: the whole theorem, without hypotheses. The first conjunct is the statement of
`MockTheta.N26.n26_theorem48` (parts 1 to 3 and `G = G*`, with its scope: `q, t ∈ ℂ` of modulus
in `(0, 1)`, `t = r²`; (AL), Andrews' relation and (K5) are proved in Lean). The second
conjunct is the last clause of part 4: for `Im τ < 0`, `R = e^{−πiτ}`, `R̃ = e^{πi/τ}`,
`N(τ) = G(R) − M(τ)·G(R̃)` with `N`, `M` the kernel integrals and the matrix of state integrals
of v39 §1 below the axis (`n27_N`, `n27_M`: the integrals along the lines of v55, v56 with
`Φ_b` by its product at the modulus `1/τ`; Lemma P58 of v88, which identifies them with the
continuations, is not formalised) and `G` = `n20_G`. The text's "given Theorems 20, 37, 38 and
(L1), (L3)" is not assumed: Theorems 37, 38 are `n27_theorem37`, `n27_theorem38`, the
eigen-relations are proved from Theorem C of v12, and Theorem 49 of v65 (`n27_theorem49`)
replaces (L1), (L3), as in Theorem 50 of v65.
[formalises: v64 Theorem 48] -/
theorem n27_theorem48 :
    type_of% n26_theorem48 ∧
    ∀ τ : ℂ, τ.im < 0 → n27_N τ = n20_G (n27_R τ) - n27_M τ (n20_G (n27_P τ)) :=
  ⟨n26_theorem48, fun _ hτ ↦ n27_pair_law hτ⟩

end MockTheta.N27
