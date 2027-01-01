module

public import MockTheta.N77TCensusCounts
public import MockTheta.N77HC43
public import MockTheta.N77HC47
public import MockTheta.N75SCor
public import MockTheta.N74BT170
import Mathlib.Tactic

/-!
# v178–v182 Corollaries 43–48 with the census table

Each corollary is stated as its analytic part (the tagged theorems `N77.n77_hh_cor43`,
`N75.n75_s_cor44`, `N75.n75_s_cor45`, `N75.n75_s_cor46`, `N77.n77_hh_cor47`,
`N75.n75_s_cor48`, quoted by `type_of%`) together with the census counts of `N77TCensusCounts`
(over the table `n77_tt_census`, by `decide +kernel`), which include that the parameters of every
census function of the class satisfy the hypotheses of the analytic part (the forms of
`n75_p_forms7`, `n75_s_formsA`, the 19 forms, `α ∈ {1, 3}` with the allowed `b`, the parities).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75

/-- The two lists have the same elements. -/
def n77_tt_sameSet (u v : List (ℤ × ℤ × ℤ × ℤ × ℤ)) : Bool :=
  u.all (fun k ↦ v.contains k) && v.all (fun k ↦ u.contains k)

lemma n77_tt_forms7_eq : n77_tt_forms7.toFinset = n75_p_forms7 := by decide

lemma n77_tt_formsA_eq : n77_tt_formsA.toFinset = n75_s_formsA := by decide

/-- **v178 Corollary 43, with the census table.** (A) the analytic part `n77_hh_cor43`
(Theorem 182 for `α = 1`, `|b| ≤ 1`, and for `α = 3`, `b = −1, 1, 2`; Theorem 176 at `q = 1`)
and Lemma P173 (`n75_s_lemmaP173`: `S ≤ 0.359` for `b = −1`, `S ≤ 0.171` for `b = 1, 2`);
(B) the census counts `n77_tt_counts43`: 15 classes, 144 functions, all of R type, 186 cells at
roots of even order, all `1/60`; six classes with `α = 1` (36 functions), nine with `α = 3`
(108 functions), every class with `α = 1` has `b = ±1` and every class with `α = 3` has
`b ∈ {−1, 1, 2}`, the linear coefficient of the `α` variable is odd; the six classes with
`α = 1` are `(1, ±1, 2; ±, +)` and `(2, ±1, 1; −, +)`; (C) for (iii): in the family of
Theorem 176, 166 functions of the class "neither" and 28 of R type (`n77_tt_counts41`).

Scope: as in `n77_hh_cor43` for the functions; the census is the table `n77_tt_census`. With the
counts, the case `α = 3` of (i) needs no hypothesis for the census classes (all have
`b ∈ {−1, 1, 2}`, the case of `n75_s_cor45`). Not formalised: the names "classes A and B of v166"
(the identification with Theorems 157, 160 and Corollary 35 is a remark), the grid values
`S = 0.35`, `0.16` of the script.
[formalises: v178 Corollary 43 (given the census table)] -/
theorem n77_tt_cor43 :
    type_of% n77_hh_cor43 ∧ type_of% n75_s_lemmaP173 ∧ type_of% n77_tt_counts43 ∧
    n77_tt_sameSet ((n77_tt_census.filter fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 1).map
      n77_tt_key5) [(1, -1, 2, -1, 1), (1, -1, 2, 1, 1), (1, 1, 2, -1, 1), (1, 1, 2, 1, 1),
       (2, -1, 1, -1, 1), (2, 1, 1, -1, 1)] = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_f176 x && x.cls == 1) = 166 ∧
    n77_tt_cnt (fun x ↦ n77_tt_f176 x && x.cls == 0) = 28 := by
  refine ⟨n77_hh_cor43, n75_s_lemmaP173, n77_tt_counts43, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **v179 Corollary 44, with the census table.** (A) the analytic part `n75_s_cor44`
(Theorem 184 at the roots of even order, Theorem 156 at the roots of odd order, for the seven
forms of Lemma P173 (a)); (B) the census counts `n77_tt_counts44`: 12 classes, 126 functions,
all with forms of Lemma P173 (a) and odd linear coefficients, 2,436 cells, all with the measured
exponent `0`; 30 functions with both coefficients even and 144 with one odd, 300 in all;
(C) the other 174 functions with two factors `1/(−q)` and no coupling factor: Theorem 170
(`n74_b_theorem170`, both coefficients even) and Theorem 182 (`n77_hh_cor43`, one odd).

Scope: as in `n75_s_cor44`, `n74_b_theorem170`, `n77_hh_cor43`; the census is the table
`n77_tt_census`. Not formalised: "up to the vanishing of the constants" is the hypothesis
`≠ 0` of those theorems.
[formalises: v179 Corollary 44 (given the census table)] -/
theorem n77_tt_cor44 :
    type_of% n75_s_cor44 ∧ type_of% n77_tt_counts44 ∧ type_of% @n74_b_theorem170 ∧
    type_of% n77_hh_cor43 ∧
    n77_tt_sameSet ((n77_tt_census.filter n77_tt_f44).map n77_tt_key5)
      [(1, -1, 3, -1, 1), (1, -1, 3, 1, 1), (1, 1, 3, -1, 1), (1, 1, 3, 1, 1), (3, -1, 1, -1, 1),
       (3, -1, 3, -1, 1), (3, -1, 3, 1, 1), (3, 1, 1, -1, 1), (3, 1, 3, -1, 1), (3, 1, 3, 1, 1),
       (3, 2, 3, -1, 1), (3, 2, 3, 1, 1)] = true := by
  refine ⟨n75_s_cor44, n77_tt_counts44, @n74_b_theorem170, n77_hh_cor43, ?_⟩
  decide +kernel

/-- **v179 Corollary 45, with the census table.** Theorem 182 of v178 applies to the nine
classes with `α = 3` (108 functions): (A) `n75_s_cor45` (for `α = 3`, `b = −1, 1, 2`, `δ` odd,
without hypotheses); (B) the census: the classes with two factors `1/(−q)`, one quadratic
coefficient `3` and the other `2` are nine, with 108 functions, `b ∈ {−1, 1, 2}` and odd `δ`.

Scope: as in `n75_s_cor45`; the census is the table `n77_tt_census`.
[formalises: v179 Corollary 45 (given the census table)] -/
theorem n77_tt_cor45 :
    type_of% @n75_s_cor45 ∧
    n77_tt_cnt (fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 3) = 108 ∧
    ((n77_tt_census.filter fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 3).map
      n77_tt_key5).dedup.length = 9 ∧
    n77_tt_census.all (fun x ↦ !(n77_tt_f43 x && n77_tt_alpha x == 3) ||
      ((x.b == -1 || x.b == 1 || x.b == 2) &&
        (if x.a % 2 == 1 then x.d % 2 == 1 else x.e % 2 == 1))) = true := by
  refine ⟨@n75_s_cor45, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **v180 Corollary 46, with the census table.** (A) the analytic part `n75_s_cor46` (case A
for the forms of `n75_s_formsA`, case B, case C with `α = 2`); (B) the census counts
`n77_tt_counts46`: 62 classes, 616 functions with a factor `(−q)`; case A 272 (forms in
`n75_s_formsA`, `δ` odd; the census probed 128 at roots of even order, 1,536 cells, all `0`), B
200 (not probed), C 144 (`α = 2`, `1 ≤ a_g`, `−1 ≤ b`, `b² < 2a_g`; 78 without and 66 with a sign
on the growing variable; 66 probed, 126 cells, all `1/60`); 916 = 598 + 288 + 30; (C) with
Corollary 44 (`n75_s_cor44`, 126 functions), Theorem 182 (`n77_hh_cor43`, 144) and Theorem 170
(`n74_b_theorem170`, 30) every census function has a leading behaviour at every root of even
order.

Scope: as in `n75_s_cor46`; the census is the table `n77_tt_census`. Not formalised: that the
limits `f^♮(ζ)`, `f(ζ)` lie in `ℤ[ζ]` (they are finite sums of the given form), and the
vanishing of the constants is the hypothesis `≠ 0` of the theorems.
[formalises: v180 Corollary 46 (given the census table)] -/
theorem n77_tt_cor46 :
    type_of% @n75_s_cor46 ∧ type_of% n77_tt_counts46 ∧ type_of% n75_s_cor44 ∧
    type_of% n77_hh_cor43 ∧ type_of% @n74_b_theorem170 ∧
    n77_tt_cnt (fun x ↦ n77_tt_fF x && n77_tt_case x == 2 && (n77_tt_roles x).2.2.2.2.2 == 1)
      = 78 :=
  ⟨@n75_s_cor46, n77_tt_counts46, n75_s_cor44, n77_hh_cor43, @n74_b_theorem170,
    by decide +kernel⟩

/-- **v181 Corollary 47, with the census table.** (A) the analytic part `n77_hh_cor47`
(Theorem 188 for the 19 forms, Theorem 189 for `(2, −1, 2; +, +)`); (B) the census counts
`n77_tt_counts47`: Theorem 188 applies to 222 = 194 + 28 functions, whose forms (with `m` the
variable with `1/(−q)`) are the 19 forms, Theorem 189 to six; 422 = 194 + 228 grow at the roots
of odd order and 494 are bounded there; the census has these 228 functions at `q = 1` only (each
has exactly one cell, at `e(0/1)`); (C) Theorem 180 for the 194 functions `((−q), (−q); −, +)`
and Theorems 156, 179 for the 494 bounded ones (`n77_tt_cor42`).

Scope: as in `n77_hh_cor47`; the census is the table `n77_tt_census`.
[formalises: v181 Corollary 47 (given the census table)] -/
theorem n77_tt_cor47 :
    type_of% n77_hh_cor47 ∧ type_of% n77_tt_counts47 ∧
    n77_tt_census.all (fun x ↦ !(n77_tt_f169 x || n77_tt_f168 x || n77_tt_f189 x) ||
      x.cells.map (fun z ↦ (z.1, z.2.1)) == [(0, 1)]) = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_f169 x || n77_tt_f168 x || n77_tt_f189 x) = 228 := by
  refine ⟨n77_hh_cor47, n77_tt_counts47, ?_, ?_⟩ <;> decide +kernel

/-- **v182 Corollary 48, with the census table.** (A) the analytic part `n75_s_cor48`
(Theorems 190 (a), (b), 191 and the double mirrors of the class `(3, −1, 3; +, +)`); (B) the
census counts `n77_tt_counts48`: 528 variables with `1/(−q)` and the coefficient `3`, 144 of
their mirrors in the census (72 / 48 / 24 by the other factor), 60 not positive definite, 324
outside; 131 functions with a mirror and 136 images; 19 double mirrors; d3926, d3844, d3757,
d3821, d3734, d3711 are the double mirrors of d1152, d1177, d1202, d1244, d1269, d1329.

Scope: as in `n75_s_cor48`; the census is the table `n77_tt_census`, the keys compared through
an injective code (all entries in `(−16, 16)`, checked). Not formalised: the powers of `q` and
the factor `4` in "d3926 ≈ 4q^{−1}·d1152" etc. for each pair separately (they are the factor
`4q^{2−(δ+ε)/2}` of the analytic part at the parameters of the pair).
[formalises: v182 Corollary 48 (given the census table)] -/
theorem n77_tt_cor48 : type_of% @n75_s_cor48 ∧ type_of% n77_tt_counts48 :=
  ⟨@n75_s_cor48, n77_tt_counts48⟩

end MockTheta.N77
