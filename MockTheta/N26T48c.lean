module

public import MockTheta.N26T48K5
import Mathlib.Tactic

/-!
# Theorem 48 (v64): `𝔪(q) = ½μ(q) − (q; q)∞⁵/(4(q²; q²)∞⁴)`, (I4′), `W = W*`, `G = G*`

The theorems with the tags. The three formulas of the literature that the text assumes are
proved in Lean, so they are not hypotheses here:

* (AL), the Lambert series of `μ`: `n26_t48_AL_holds` (`MockTheta.N26T48AL`);
* Andrews' relation `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴`: `n26_t48_Andrews_holds`
  (`MockTheta.N26T48And`);
* (K5) of v63, `μ(r⁴) + 2r·B(r) = e₂e₄³e₈/(e₁²e₁₆²)`: `n26_t48_K5_holds` (`MockTheta.N26T48K5`).

`n26_theorem48_1`, `n26_theorem48_2`, `n26_theorem48_3` are parts 1, 2, 3; `n26_theorem48_4` is
the clause `G = G*` of part 4 (the kernel integrals `N(τ)`, `M(τ)` of v57 are not defined in
Lean); `n26_theorem48` combines them.
-/

@[expose] public section

namespace MockTheta.N26

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18
  MockTheta.N20

variable {q t r : ℂ}

/-- **Theorem 48** (v64), part 1: `𝔪(q) = ½μ(q) − (q; q)∞⁵/(4(q²; q²)∞⁴) = ¼μ(q) − A(−q)`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; `𝔪(q) = m(1, q, −1)` is `n14_frakm` (Appell–Lerch, with its
Lambert series `n14_frakm_eq`); `μ`, `A` are McIntosh's series `n26_t48_mu`, `n26_t48_A` (values
of `tsum`; the series converge, `n26_t48_hasSum_mu`, `n26_t48_hasSum_A`). No hypothesis from the
literature: (AL) and Andrews' relation, which the text assumes, are proved (`n26_t48_AL_holds`,
`n26_t48_Andrews_holds`; Bailey pairs and the `₁φ₁` sum), and so is (G) (`n26_t48_G`).
[formalises: v64 Theorem 48 (1)] -/
theorem n26_theorem48_1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n14_frakm q = n26_t48_mu q / 2 -
        qPochhammerInf q q ^ 5 / (4 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 4) ∧
    n14_frakm q = n26_t48_mu q / 4 - n26_t48_A (-q) := by
  have h := n26_t48_part1_of_AL hq0 hq (n26_t48_AL_holds hq0 hq)
  exact ⟨h.1, h.2 (n26_t48_Andrews_holds hq0 hq)⟩

/-- The Corollary of v64 §5, without hypotheses: the function of v58 is an Appell–Lerch sum,
`¼μ(−t) − A(t) = 𝔪(−t)`, and `W = s₀ + Π·𝔪(−t)` (`n18_W`). -/
theorem n26_t48_W_eq_holds (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n26_t48_mu (-t) / 4 - n26_t48_A t = n14_frakm (-t) ∧ n26_t48_W t = n18_W t := by
  have hmt : ‖-t‖ < 1 := by rwa [norm_neg]
  have h := (n26_theorem48_1 (neg_ne_zero.mpr ht0) hmt).2
  rw [neg_neg] at h
  exact ⟨h.symm, n26_t48_W_eq ht0 ht (n26_t48_AL_holds (neg_ne_zero.mpr ht0) hmt)
    (n26_t48_Andrews_holds (neg_ne_zero.mpr ht0) hmt)⟩

/-- **Theorem 48** (v64), part 2: (I4′) of v62,
`s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²; t⁴)∞⁵(t⁴; t⁴)∞/Π²`.

Scope: `t ∈ ℂ`, `0 < |t| < 1`, `Π = (−t; t²)∞`; `s₀`, `Δ` are the series of v64 in the base
`p = −t` (`n18_s0 (-t)`, `n18_Delta (-t)`, as in `n18_theorem47`); `μ` is `n26_t48_mu`. No
hypothesis from the literature: (AL), which the text assumes, is proved (`n26_t48_AL_holds`).
Proof as in the text: part 1 at `q = −t` and `q = t²` in Theorem 47.
[formalises: v64 Theorem 48 (2)] -/
theorem n26_theorem48_2 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n18_s0 (-t) - n18_Delta (-t) =
      n26_t48_mu (t ^ 2) / qPochhammerInf (-t) (t ^ 2) ^ 2 -
        qPochhammerInf (-t) (t ^ 2) * n26_t48_mu (-t) / 2 -
          qPochhammerInf (t ^ 2) (t ^ 4) ^ 5 * qPochhammerInf (t ^ 4) (t ^ 4) /
            (2 * qPochhammerInf (-t) (t ^ 2) ^ 2) :=
  n26_t48_part2_of_AL ht0 ht (n26_t48_AL_holds (neg_ne_zero.mpr ht0) (by rwa [norm_neg]))
    (n26_t48_AL_holds (pow_ne_zero 2 ht0) (n18_norm_sq_lt ht))

/-- **Theorem 48** (v64), part 3: (I4) of v59, `W − Δ = Ω₀`, that is `W = W*`.

Scope: `r ∈ ℂ`, `0 < |r| < 1`, `t = r²` (every `t` with `0 < |t| < 1` is such a square);
`W = s₀ + Π·(¼μ(−t) − A(t))` (`n26_t48_W`), `Δ = S[θ]/(Π(t²; t²)∞)` (`n18_Delta (-t)`),
`Ω₀ = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4Π²)` (`n26_t48_Omega0`) with
`B_o(t) = (B(r) − B(−r))/(2r)` (`n26_t48_Bo`; `B(x) = B_e(x²) + x·B_o(x²)`), `W* = Ω₀ + Δ`
(`n26_t48_Wstar`); `μ`, `A`, `B` are McIntosh's series. No hypothesis from the literature: (AL),
Andrews' relation and (K5) of v63, which the text assumes, are proved (`n26_t48_AL_holds`,
`n26_t48_Andrews_holds`, `n26_t48_K5_holds`); Corollary B.3 of v63 is re-proved over `ℂ` on the
way (`n26_t48_propB`).
[formalises: v64 Theorem 48 (3)] -/
theorem n26_theorem48_3 (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    n26_t48_W (r ^ 2) - n18_Delta (-r ^ 2) = n26_t48_Omega0 r ∧
    n26_t48_W (r ^ 2) = n26_t48_Wstar r := by
  have ht0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have ht := n18_norm_sq_lt hr
  have hmt : ‖-r ^ 2‖ < 1 := by rwa [norm_neg]
  exact n26_t48_part3_of hr0 hr (n26_t48_AL_holds (neg_ne_zero.mpr ht0) hmt)
    (n26_t48_AL_holds (pow_ne_zero 2 ht0) (n18_norm_sq_lt ht))
    (n26_t48_Andrews_holds (neg_ne_zero.mpr ht0) hmt)
    (n26_t48_Andrews_holds (pow_ne_zero 2 ht0) (n18_norm_sq_lt ht))
    (n26_t48_K5_holds hr0 hr) (n26_t48_K5_holds (neg_ne_zero.mpr hr0) (by rwa [norm_neg]))

/-- **Theorem 48** (v64), part 4, the clause `G = G*`.

Scope: `r ∈ ℂ`, `0 < |r| < 1`, `t = r²`; `G = ½𝔱·V₋ + ½W·V₊` with `W` of v58 (`n26_t48_W`;
`𝔱`, `V_±` are `n20_frt`, `n20_Vp`, `n20_Vm`), `G* = ½𝔱·V₋ + ½W*·V₊` (`n26_t48_Gstar`), pairs
are elements of `ℂ × ℂ`; the second clause says that `G` is the vector `n20_G` of Theorem 80
(written there with `W = s₀ + Π·𝔪(−t)`). No hypothesis from the literature (see
`n26_theorem48_3`). Not covered: `N(τ) = G(R) − M(τ)·G(R̃)` (Observation S2 of v57); the kernel
integrals `N`, `M` of v39, v57 and Theorem 46 of v61 (with Theorems 20, 37, 38, (L1), (L3)) are
not formalised.
[formalises: v64 Theorem 48 (4, G = G* only)] -/
theorem n26_theorem48_4 (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    (1 / 2 * n20_frt (r ^ 2)) • n20_Vm (r ^ 2) + (1 / 2 * n26_t48_W (r ^ 2)) • n20_Vp (r ^ 2) =
      n26_t48_Gstar r ∧
    n20_G (r ^ 2) = n26_t48_Gstar r := by
  have ht0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have ht := n18_norm_sq_lt hr
  have hmt : ‖-r ^ 2‖ < 1 := by rwa [norm_neg]
  exact n26_t48_part4_of hr0 hr (n26_t48_AL_holds (neg_ne_zero.mpr ht0) hmt)
    (n26_t48_AL_holds (pow_ne_zero 2 ht0) (n18_norm_sq_lt ht))
    (n26_t48_Andrews_holds (neg_ne_zero.mpr ht0) hmt)
    (n26_t48_Andrews_holds (pow_ne_zero 2 ht0) (n18_norm_sq_lt ht))
    (n26_t48_K5_holds hr0 hr) (n26_t48_K5_holds (neg_ne_zero.mpr hr0) (by rwa [norm_neg]))

/-- **Theorem 48** (v64), parts 1, 2, 3 and the clause `G = G*` of part 4:
1. `𝔪(q) = ½μ(q) − (q; q)∞⁵/(4(q²; q²)∞⁴) = ¼μ(q) − A(−q)`;
2. `s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²; t⁴)∞⁵(t⁴; t⁴)∞/Π²`;
3. `W − Δ = Ω₀`, that is `W = W*`;
4. `G = G*`.

Scope: part 1 for every `q ∈ ℂ` with `0 < |q| < 1`, part 2 for every `t ∈ ℂ` with `0 < |t| < 1`,
parts 3 and 4 for `t = r²`, `0 < |r| < 1`; the objects are those of `n26_theorem48_1`,
`n26_theorem48_2`, `n26_theorem48_3`, `n26_theorem48_4`. No hypothesis from the literature: (AL),
Andrews' relation and (K5) are proved. Of part 4 the clause `N(τ) = G(R) − M(τ)·G(R̃)` is not
covered (`N`, `M` are not defined in Lean).
[formalises: v64 Theorem 48 (1 to 3 and G = G* of 4)] -/
theorem n26_theorem48 :
    (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      n14_frakm q = n26_t48_mu q / 2 -
          qPochhammerInf q q ^ 5 / (4 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 4) ∧
        n14_frakm q = n26_t48_mu q / 4 - n26_t48_A (-q)) ∧
    (∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
      n18_s0 (-t) - n18_Delta (-t) =
        n26_t48_mu (t ^ 2) / qPochhammerInf (-t) (t ^ 2) ^ 2 -
          qPochhammerInf (-t) (t ^ 2) * n26_t48_mu (-t) / 2 -
            qPochhammerInf (t ^ 2) (t ^ 4) ^ 5 * qPochhammerInf (t ^ 4) (t ^ 4) /
              (2 * qPochhammerInf (-t) (t ^ 2) ^ 2)) ∧
    ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 →
      (n26_t48_W (r ^ 2) - n18_Delta (-r ^ 2) = n26_t48_Omega0 r ∧
        n26_t48_W (r ^ 2) = n26_t48_Wstar r) ∧
      (1 / 2 * n20_frt (r ^ 2)) • n20_Vm (r ^ 2) +
          (1 / 2 * n26_t48_W (r ^ 2)) • n20_Vp (r ^ 2) = n26_t48_Gstar r ∧
      n20_G (r ^ 2) = n26_t48_Gstar r :=
  ⟨fun _ hq0 hq ↦ n26_theorem48_1 hq0 hq, fun _ ht0 ht ↦ n26_theorem48_2 ht0 ht,
    fun _ hr0 hr ↦ ⟨n26_theorem48_3 hr0 hr, n26_theorem48_4 hr0 hr⟩⟩

end MockTheta.N26
