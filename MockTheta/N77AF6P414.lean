module

public import MockTheta.N77AF6C1
public import MockTheta.N77AF6C2
public import MockTheta.N77AF6C3
public import MockTheta.N77AF6C4
import Mathlib.Tactic

/-!
# v290 Lemma P414 (1), (2), and Theorem 338 without hypotheses

`n77_af6_P414_one`, `n77_af6_P414_two`: the patch inequalities of Lemma P414 (1), (2) on all rows
of Tables 1 and 2 (`n77_af5_P414one`, `n77_af5_P414two`), each row from its two endpoint
directions (`MockTheta.N77AF6C1`–`C4`) by the reduction `n77_af6_rowm` / `n77_af6_rowp`.
Consequences: Theorem 338 (all parts) without hypotheses, Corollary 159 given only Theorem 339 (2),
the Stokes jump given only Theorem 339 (1), (2), and the Gevrey-1 bounds for `I₊` on
`𝒮(0.2°, 235.5°; 1/2)` without hypotheses.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- **Lemma P414 (1)** of v290: on each row `(θ, [φ₁, φ₂], κ)` of Table 1,
`h_{−,θ,φ}(λ) ≥ κ·min(λ², |λ|)` for all real `λ` and all `φ ∈ [φ₁, φ₂]` (angles in degrees).

Scope: `h₋ = n77_af5_hm` with `Ψ` continued by `n69_f_L`; the conditions `cos(φ − θ) > 0` (and
`cos(2θ − φ) > 0`) on the rows are `n77_af5_row`; the certificate is not the text's Arb run but
our own coarser one (near `0`: `h″ ≥ 2κ`; chord bounds `min(h(a), h(b)) − M(b − a)²/8` with `M ≥ h″`
on chains of intervals; for `|λ| ≥ λ_T` the explicit quadratic part of `h` with `|Li₂| ≤ π²/6`),
checked by `decide +kernel`; nothing of the statement is left out.

[formalises: v290 Lemma P414 (1)] -/
theorem n77_af6_P414_one : n77_af5_P414one := by
  have r1 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm1a
    n77_af6_Dm1b
  have r2 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm2a
    n77_af6_Dm2b
  have r3 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm3a
    n77_af6_Dm3b
  have r4 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm4a
    n77_af6_Dm4b
  have r5 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm5a
    n77_af6_Dm5b
  have r6 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm6a
    n77_af6_Dm6b
  have r7 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm7a
    n77_af6_Dm7b
  have r8 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm8a
    n77_af6_Dm8b
  have r9 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm9a
    n77_af6_Dm9b
  have r10 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm10a
    n77_af6_Dm10b
  have r11 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm11a
    n77_af6_Dm11b
  have r12 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm12a
    n77_af6_Dm12b
  have r13 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm13a
    n77_af6_Dm13b
  have r14 := n77_af6_rowm (by norm_num) (by norm_num) (by norm_num) n77_af6_Dm14a
    n77_af6_Dm14b
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩

/-- **Lemma P414 (2)** of v290: on each row `(θ, [φ₁, φ₂], κ)` of Table 2,
`h_{+,θ,φ}(λ) ≥ κ·min(λ², |λ|)` for all real `λ` and all `φ ∈ [φ₁, φ₂]` (angles in degrees).

Scope: `h₊ = n77_af5_hp`; as in `n77_af6_P414_one` (conditions `cos(φ − θ) > 0` in
`n77_af5_row`, our own kernel-checked certificate); nothing of the statement is left out.

[formalises: v290 Lemma P414 (2)] -/
theorem n77_af6_P414_two : n77_af5_P414two := by
  have r1 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp1a
    n77_af6_Dp1b
  have r2 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp2a
    n77_af6_Dp2b
  have r3 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp3a
    n77_af6_Dp3b
  have r4 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp4a
    n77_af6_Dp4b
  have r5 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp5a
    n77_af6_Dp5b
  have r6 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp6a
    n77_af6_Dp6b
  have r7 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp7a
    n77_af6_Dp7b
  have r8 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp8a
    n77_af6_Dp8b
  have r9 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp9a
    n77_af6_Dp9b
  have r10 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp10a
    n77_af6_Dp10b
  have r11 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp11a
    n77_af6_Dp11b
  have r12 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp12a
    n77_af6_Dp12b
  have r13 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp13a
    n77_af6_Dp13b
  have r14 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp14a
    n77_af6_Dp14b
  have r15 := n77_af6_rowp (by norm_num) (by norm_num) (by norm_num) n77_af6_Dp15a
    n77_af6_Dp15b
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩

/-- **Theorem 338 (1)** of v290: `I₋/((2/√3)^{1/2}e^{−iV/(2τ)})` satisfies uniform Gevrey-1
bounds with the coefficients `conj β_j` on `𝒮(−88°, 268°; 1/2)`.

Scope: as in `n77_af5_T338one`, whose hypothesis (Lemma P414 (1)) is discharged by
`n77_af6_P414_one`. Supersedes `n77_af5_T338one`.

[formalises: v290 Theorem 338 (1)] -/
theorem n77_af6_T338one : n77_af3_T338one := n77_af5_T338one n77_af6_P414_one

/-- **Theorem 338** of v290: (1) is `n77_af6_T338one`; (2), (3) are the conclusions of
`n77_af3_T338` (Borel summability of `K₋` in the directions `ψ ∈ (2°, 178°)` and of `J₁` in the
directions `ψ ∈ (−178°, −2°)`).

Scope: as in `n77_af5_T338one` and `n77_af3_T338`; no hypotheses. Supersedes `n77_af5_T338`.

[formalises: v290 Theorem 338] -/
theorem n77_af6_T338 : n77_af3_T338one ∧ type_of% (n77_af3_T338 n77_af6_T338one) :=
  ⟨n77_af6_T338one, n77_af3_T338 n77_af6_T338one⟩

/-- **Corollary 159** of v290, given Theorem 339 (2): `n77_af3_C159` with its hypothesis
Theorem 338 (1) discharged.

Scope: as in `n77_af3_C159`; the only hypothesis left is Theorem 339 (2) (`n77_af3_T339two`).
Supersedes `n77_af5_C159`.

[formalises: v290 Corollary 159 (given Theorem 339 part 2)] -/
theorem n77_af6_C159 : type_of% (@n77_af3_C159 n77_af6_T338one) :=
  @n77_af3_C159 n77_af6_T338one

/-- **The Stokes jump of Theorem 339 (3)** of v290, given Theorem 339 (1), (2): `n77_af3_stokes`
with its hypothesis Theorem 338 (1) discharged.

Scope: as in `n77_af3_stokes`; hypotheses the conclusions of Theorem 339 (1), (2) in the two
directions. Supersedes `n77_af5_stokes`.

[formalises: v290 Theorem 339 (3 jump, given Theorem 339 parts 1 and 2)] -/
theorem n77_af6_stokes : type_of% (@n77_af3_stokes n77_af6_T338one) :=
  @n77_af3_stokes n77_af6_T338one

/-- Uniform Gevrey-1 bounds for `I₊/((2/√3)^{1/2}e^{iV/(2τ)})` with the coefficients `β_j` on
`𝒮(0.2°, 235.5°; 1/2)` (`n77_af5_GevIp_02` with Lemma P414 (2) discharged). -/
theorem n77_af6_GevIp_02 :
    n77_af3_Gev (n77_af3_deg 0.2) (n77_af3_deg 235.5) n77_af3_Fp V190.bP :=
  n77_af5_GevIp_02 n77_af6_P414_two

end MockTheta.N77
