module

public import MockTheta.N77TCensusData
public import Mathlib.Data.List.Defs
import Mathlib.Tactic

/-!
# The census counts of v176–v182, certified

The counts of Corollaries 41–48 (v176–v182) over the census table `n77_tt_census`
(`N77TCensusData`), each by `decide +kernel`: the families, classes and cases, the forms that
occur, the parities, the classes of the census report, the measured cells, and the mirrors of
v182.

Families by `(F₁, F₂; s₁, s₂)` (`true` is `(−q)`):
`n77_tt_f176` `((−q), (−q); −, +)`, `n77_tt_f177` `((−q), 1/(−q); −, +)`,
`n77_tt_f169` `(1/(−q), (−q); −, +)`, `n77_tt_f168` `((−q), 1/(−q); +, +)`,
`n77_tt_f189` `((−q), (−q); +, +)`, `n77_tt_inv2` two factors `1/(−q)`.
-/

@[expose] public section

namespace MockTheta.N77

/-- The family `(F₁, F₂; s₁, s₂)`. -/
def n77_tt_pat (f1 f2 : Bool) (s1 s2 : ℤ) (x : n77_tt_Cen) : Bool :=
  x.f₁ == f1 && x.f₂ == f2 && x.s₁ == s1 && x.s₂ == s2

def n77_tt_f176 : n77_tt_Cen → Bool := n77_tt_pat true true (-1) 1
def n77_tt_f177 : n77_tt_Cen → Bool := n77_tt_pat true false (-1) 1
def n77_tt_f169 : n77_tt_Cen → Bool := n77_tt_pat false true (-1) 1
def n77_tt_f168 : n77_tt_Cen → Bool := n77_tt_pat true false 1 1
def n77_tt_f189 : n77_tt_Cen → Bool := n77_tt_pat true true 1 1

/-- Two factors `1/(−q)`. -/
def n77_tt_inv2 (x : n77_tt_Cen) : Bool := !x.f₁ && !x.f₂

/-- The number of census functions with property `p`. -/
def n77_tt_cnt (p : n77_tt_Cen → Bool) : ℕ := (n77_tt_census.filter p).length

/-- The cells (with property `q`) of the census functions with property `p`. -/
def n77_tt_cells (p : n77_tt_Cen → Bool) (q : ℕ × ℕ × ℕ × ℕ → Bool) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  (n77_tt_census.filter p).flatMap fun x ↦ x.cells.filter q

/-- The number of functions with property `p` with at least one cell with property `q`. -/
def n77_tt_probed (p : n77_tt_Cen → Bool) (q : ℕ × ℕ × ℕ × ℕ → Bool) : ℕ :=
  n77_tt_cnt fun x ↦ p x && x.cells.any q

def n77_tt_oddc (z : ℕ × ℕ × ℕ × ℕ) : Bool := z.2.1 % 2 == 1
def n77_tt_evenc (z : ℕ × ℕ × ℕ × ℕ) : Bool := z.2.1 % 2 == 0

/-- The measured exponent of the cell is `n/d`. -/
def n77_tt_kap (n d : ℕ) (z : ℕ × ℕ × ℕ × ℕ) : Bool := z.2.2.1 == n && z.2.2.2 == d

/-- The form `(a, b, c)`. -/
def n77_tt_form (x : n77_tt_Cen) : ℤ × ℤ × ℤ := (x.a, x.b, x.c)

/-- The 19 forms of v176 (the same list as `N75.n75_d_forms`). -/
def n77_tt_forms19 : List (ℤ × ℤ × ℤ) :=
  [(2, -1, 1), (3, -1, 1), (2, 1, 1), (3, 1, 1),
   (1, -1, 2), (2, -1, 2), (3, -1, 2), (1, 1, 2), (2, 1, 2), (3, 1, 2), (3, 2, 2),
   (1, -1, 3), (2, -1, 3), (3, -1, 3), (1, 1, 3), (2, 1, 3), (3, 1, 3), (2, 2, 3), (3, 2, 3)]

/-- `a ≡ d`, `c ≡ e (mod 2)` (the exponent is an integer). -/
def n77_tt_par (x : n77_tt_Cen) : Bool := (x.a - x.d) % 2 == 0 && (x.c - x.e) % 2 == 0

/-- `a, c > 0` and `b² < ac` (positive definite). -/
def n77_tt_pd (x : n77_tt_Cen) : Bool := 0 < x.a && 0 < x.c && x.b ^ 2 < x.a * x.c

/-! ### v176 Corollary 41 -/

/-- **The census counts of v176 Corollary 41.** 916 = 300 + 228 + 194 + 194 with
228 = 194 + 28 + 6; the families of Theorems 176, 177, 169 use exactly the 19 forms; the six
functions `((−q), (−q); +, +)` have the form `(2, −1, 2)`; every function has `a ≡ d`, `c ≡ e`
and a positive definite form; in the family of Theorem 176 the class "neither" is `c = 2, 3`
(166 functions) and the rest (28) is of R type; 361 functions of the class "neither":
181 = 166 + 15 (Theorem 169 and two factors `1/(−q)`), 166 (Theorem 176), 14
(`((−q), 1/(−q); +, +)`, Theorem 168). -/
theorem n77_tt_counts41 :
    n77_tt_census.length = 916 ∧ n77_tt_cnt n77_tt_inv2 = 300 ∧
    n77_tt_cnt n77_tt_f176 = 194 ∧ n77_tt_cnt n77_tt_f177 = 194 ∧
    n77_tt_cnt n77_tt_f169 = 194 ∧ n77_tt_cnt n77_tt_f168 = 28 ∧ n77_tt_cnt n77_tt_f189 = 6 ∧
    n77_tt_census.all (fun x ↦ n77_tt_inv2 x || n77_tt_f176 x || n77_tt_f177 x ||
      n77_tt_f169 x || n77_tt_f168 x || n77_tt_f189 x) = true ∧
    n77_tt_census.all (fun x ↦ !(n77_tt_f176 x || n77_tt_f177 x || n77_tt_f169 x) ||
      n77_tt_forms19.contains (n77_tt_form x)) = true ∧
    n77_tt_forms19.all (fun f ↦ n77_tt_census.any (fun x ↦ n77_tt_f176 x && n77_tt_form x == f)
      && n77_tt_census.any (fun x ↦ n77_tt_f177 x && n77_tt_form x == f)
      && n77_tt_census.any (fun x ↦ n77_tt_f169 x && n77_tt_form x == f)) = true ∧
    n77_tt_census.all (fun x ↦ !n77_tt_f189 x || n77_tt_form x == (2, -1, 2)) = true ∧
    n77_tt_census.all (fun x ↦ n77_tt_par x && n77_tt_pd x) = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_f176 x && 2 ≤ x.c) = 166 ∧
    n77_tt_census.all (fun x ↦ !n77_tt_f176 x || ((x.cls == 1) == decide (2 ≤ x.c))) = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_f176 x && x.cls == 0) = 28 ∧
    n77_tt_cnt (fun x ↦ x.cls == 1) = 361 ∧
    n77_tt_cnt (fun x ↦ (n77_tt_f169 x || n77_tt_inv2 x) && x.cls == 1) = 181 ∧
    n77_tt_cnt (fun x ↦ n77_tt_f176 x && x.cls == 1) = 166 ∧
    n77_tt_cnt (fun x ↦ n77_tt_f168 x && x.cls == 1) = 14 := by
  decide +kernel

/-! ### v177 Corollary 42 -/

/-- **The census counts of v177 Corollary 42.** The family of Theorem 179 (`n77_tt_f177`) has
1,115 cells at roots of odd order, all with the measured exponent `0`, at the orders
`1, 3, …, 13`; 494 = 300 + 194 functions are bounded at the roots of odd order. -/
theorem n77_tt_counts42 :
    (n77_tt_cells n77_tt_f177 n77_tt_oddc).length = 1115 ∧
    (n77_tt_cells n77_tt_f177 n77_tt_oddc).all (n77_tt_kap 0 1) = true ∧
    (n77_tt_cells n77_tt_f177 n77_tt_oddc).all (fun z ↦ z.2.1 ≤ 13) = true ∧
    [1, 3, 5, 7, 9, 11, 13].all (fun m ↦
      (n77_tt_cells n77_tt_f177 n77_tt_oddc).any fun z ↦ z.2.1 == m) = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_inv2 x || n77_tt_f177 x) = 494 := by
  decide +kernel

/-! ### v178 Corollary 43, v179 Corollaries 44, 45 -/

/-- The class key `(a, b, c, s₁, s₂)`. -/
def n77_tt_key5 (x : n77_tt_Cen) : ℤ × ℤ × ℤ × ℤ × ℤ := (x.a, x.b, x.c, x.s₁, x.s₂)

/-- Two factors `1/(−q)`, one quadratic coefficient odd and the other `2` (v178). -/
def n77_tt_f43 (x : n77_tt_Cen) : Bool :=
  n77_tt_inv2 x && ((x.a % 2 == 1 && x.c == 2) || (x.a == 2 && x.c % 2 == 1))

/-- The odd quadratic coefficient `α` of a function of `n77_tt_f43`. -/
def n77_tt_alpha (x : n77_tt_Cen) : ℤ := if x.a % 2 == 1 then x.a else x.c

/-- Two factors `1/(−q)`, both quadratic coefficients odd (v179). -/
def n77_tt_f44 (x : n77_tt_Cen) : Bool := n77_tt_inv2 x && x.a % 2 == 1 && x.c % 2 == 1

/-- The seven forms of Lemma P173 (a) (the elements of `N75.n75_p_forms7`). -/
def n77_tt_forms7 : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 3), (1, -1, 3), (3, 1, 1), (3, -1, 1), (3, -1, 3), (3, 1, 3), (3, 2, 3)]

/-- **The census counts of v178 Corollary 43 and v179 Corollary 45.** 15 classes, 144 functions,
all of R type, 186 cells at roots of even order, all with `1/60`; six classes with `α = 1`
(36 functions, `b = ±1`) and nine with `α = 3` (108 functions, `b = −1, 1, 2`); the
linear coefficient of the `α` variable is odd. -/
theorem n77_tt_counts43 :
    n77_tt_cnt n77_tt_f43 = 144 ∧
    ((n77_tt_census.filter n77_tt_f43).map n77_tt_key5).dedup.length = 15 ∧
    n77_tt_census.all (fun x ↦ !n77_tt_f43 x || x.cls == 0) = true ∧
    (n77_tt_cells n77_tt_f43 n77_tt_evenc).length = 186 ∧
    (n77_tt_cells n77_tt_f43 n77_tt_evenc).all (n77_tt_kap 1 60) = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 1) = 36 ∧
    ((n77_tt_census.filter fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 1).map
      n77_tt_key5).dedup.length = 6 ∧
    n77_tt_cnt (fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 3) = 108 ∧
    ((n77_tt_census.filter fun x ↦ n77_tt_f43 x && n77_tt_alpha x == 3).map
      n77_tt_key5).dedup.length = 9 ∧
    n77_tt_census.all (fun x ↦ !n77_tt_f43 x ||
      ((n77_tt_alpha x == 1 && (x.b == 1 || x.b == -1)) ||
       (n77_tt_alpha x == 3 && (x.b == -1 || x.b == 1 || x.b == 2)))) = true ∧
    n77_tt_census.all (fun x ↦ !n77_tt_f43 x ||
      (if x.a % 2 == 1 then x.d % 2 == 1 else x.e % 2 == 1)) = true := by
  decide +kernel

/-- **The census counts of v179 Corollary 44.** 12 classes, 126 functions, all with the forms of
Lemma P173 (a) and odd linear coefficients; 2,436 cells, all with the measured exponent `0`;
30 functions with both quadratic coefficients even; 300 = 126 + 144 + 30. -/
theorem n77_tt_counts44 :
    n77_tt_cnt n77_tt_f44 = 126 ∧
    ((n77_tt_census.filter n77_tt_f44).map n77_tt_key5).dedup.length = 12 ∧
    n77_tt_census.all (fun x ↦ !n77_tt_f44 x ||
      (n77_tt_forms7.contains (n77_tt_form x) && x.d % 2 == 1 && x.e % 2 == 1)) = true ∧
    (n77_tt_cells n77_tt_f44 fun _ ↦ true).length = 2436 ∧
    (n77_tt_cells n77_tt_f44 fun _ ↦ true).all (n77_tt_kap 0 1) = true ∧
    n77_tt_cnt (fun x ↦ n77_tt_inv2 x && x.a % 2 == 0 && x.c % 2 == 0) = 30 ∧
    n77_tt_cnt n77_tt_inv2 = n77_tt_cnt n77_tt_f44 + n77_tt_cnt n77_tt_f43 + 30 := by
  decide +kernel

/-! ### v180 Corollary 46 -/

/-- A factor `(−q)`. -/
def n77_tt_fF (x : n77_tt_Cen) : Bool := x.f₁ || x.f₂

/-- The case of v180: `0` case A (the other variable has `1/(−q)` and an odd coefficient),
`1` case B (two factors `(−q)`), `2` case C (`1/(−q)` with an even coefficient). -/
def n77_tt_case (x : n77_tt_Cen) : ℕ :=
  if x.f₁ && x.f₂ then 1 else
    if (if x.f₁ then x.c else x.a) % 2 == 1 then 0 else 2

/-- The roles of v180: `(a_g, d_g, s_g, α, δ, σ)`, `g` the variable with `(−q)`. -/
def n77_tt_roles (x : n77_tt_Cen) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  if x.f₁ then (x.a, x.d, x.s₁, x.c, x.e, x.s₂) else (x.c, x.e, x.s₂, x.a, x.d, x.s₁)

/-- The twelve forms `(a_g, b, α)` of case A (the elements of `N75.n75_s_formsA`). -/
def n77_tt_formsA : List (ℤ × ℤ × ℤ) :=
  [(1, -1, 3), (1, 1, 3), (2, -1, 1), (2, -1, 3), (2, 1, 1), (2, 1, 3), (2, 2, 3), (3, -1, 1),
    (3, -1, 3), (3, 1, 1), (3, 1, 3), (3, 2, 3)]

/-- The class key `(a, b, c, s₁, s₂, F₁, F₂)`. -/
def n77_tt_key7 (x : n77_tt_Cen) : (ℤ × ℤ × ℤ) × (ℤ × ℤ) × (Bool × Bool) :=
  ((x.a, x.b, x.c), (x.s₁, x.s₂), (x.f₁, x.f₂))

/-- **The census counts of v180 Corollary 46.** 62 classes, 616 functions with a factor `(−q)`;
case A 272 (the forms `(a_g, b, α)` of `formsA`, `δ` odd), B 200, C 144 (`α = 2`,
`1 ≤ a_g`, `−1 ≤ b`, `b² < 2a_g`), 66 of them with the sign `σ = −1`; at roots of even order the
census probed 128 functions of case A (1,536 cells, all `0`), 66 of case C (126 cells, all
`1/60`) and none of case B; 916 = 598 + 288 + 30 with 598 = 126 + 272 + 200 and
288 = 144 + 144. -/
theorem n77_tt_counts46 :
    n77_tt_cnt n77_tt_fF = 616 ∧
    ((n77_tt_census.filter n77_tt_fF).map n77_tt_key7).dedup.length = 62 ∧
    n77_tt_cnt (fun x ↦ n77_tt_fF x && n77_tt_case x == 0) = 272 ∧
    n77_tt_cnt (fun x ↦ n77_tt_fF x && n77_tt_case x == 1) = 200 ∧
    n77_tt_cnt (fun x ↦ n77_tt_fF x && n77_tt_case x == 2) = 144 ∧
    n77_tt_cnt (fun x ↦ n77_tt_fF x && n77_tt_case x == 2 && (n77_tt_roles x).2.2.2.2.2 == -1)
      = 66 ∧
    n77_tt_census.all (fun x ↦ !(n77_tt_fF x && n77_tt_case x == 0) ||
      (n77_tt_formsA.contains ((n77_tt_roles x).1, x.b, (n77_tt_roles x).2.2.2.1) &&
        (n77_tt_roles x).2.2.2.2.1 % 2 == 1)) = true ∧
    n77_tt_census.all (fun x ↦ !(n77_tt_fF x && n77_tt_case x == 2) ||
      ((n77_tt_roles x).2.2.2.1 == 2 && 1 ≤ (n77_tt_roles x).1 && -1 ≤ x.b &&
        x.b ^ 2 < 2 * (n77_tt_roles x).1)) = true ∧
    n77_tt_probed (fun x ↦ n77_tt_fF x && n77_tt_case x == 0) n77_tt_evenc = 128 ∧
    (n77_tt_cells (fun x ↦ n77_tt_fF x && n77_tt_case x == 0) n77_tt_evenc).length = 1536 ∧
    (n77_tt_cells (fun x ↦ n77_tt_fF x && n77_tt_case x == 0) n77_tt_evenc).all
      (n77_tt_kap 0 1) = true ∧
    n77_tt_probed (fun x ↦ n77_tt_fF x && n77_tt_case x == 2) n77_tt_evenc = 66 ∧
    (n77_tt_cells (fun x ↦ n77_tt_fF x && n77_tt_case x == 2) n77_tt_evenc).length = 126 ∧
    (n77_tt_cells (fun x ↦ n77_tt_fF x && n77_tt_case x == 2) n77_tt_evenc).all
      (n77_tt_kap 1 60) = true ∧
    (n77_tt_cells (fun x ↦ n77_tt_fF x && n77_tt_case x == 1) n77_tt_evenc).length = 0 ∧
    n77_tt_census.length = (126 + 272 + 200) + (144 + 144) + 30 := by
  decide +kernel

/-! ### v181 Corollary 47 -/

/-- The form `(a, b, c)` of Theorem 188 with `m` the variable with `1/(−q)`. -/
def n77_tt_form188 (x : n77_tt_Cen) : ℤ × ℤ × ℤ :=
  if x.f₁ then (x.c, x.b, x.a) else (x.a, x.b, x.c)

/-- **The census counts of v181 Corollary 47.** Theorem 188 applies to 222 = 194 + 28 functions,
whose forms (with `m` the variable with `1/(−q)`) are the 19 forms; Theorem 189 to the six
functions `(2, −1, 2; +, +)`; 422 = 194 + 228 functions grow at the roots of odd order and
494 = 300 + 194 are bounded there. -/
theorem n77_tt_counts47 :
    n77_tt_cnt (fun x ↦ n77_tt_f169 x || n77_tt_f168 x) = 222 ∧
    n77_tt_census.all (fun x ↦ !(n77_tt_f169 x || n77_tt_f168 x) ||
      n77_tt_forms19.contains (n77_tt_form188 x)) = true ∧
    ((n77_tt_census.filter fun x ↦ n77_tt_f169 x || n77_tt_f168 x).map
      n77_tt_form188).dedup.length = 19 ∧
    n77_tt_cnt n77_tt_f189 = 6 ∧
    n77_tt_cnt (fun x ↦ n77_tt_f176 x || n77_tt_f169 x || n77_tt_f168 x || n77_tt_f189 x)
      = 422 ∧
    n77_tt_cnt (fun x ↦ n77_tt_inv2 x || n77_tt_f177 x) = 494 := by
  decide +kernel

/-! ### v182 Corollary 48: the mirrors -/

/-- The key `(a, b, c, d, e, s₁, s₂, F₁, F₂)` of a function. -/
abbrev n77_tt_K := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × Bool × Bool

def n77_tt_key (x : n77_tt_Cen) : n77_tt_K :=
  (x.a, x.b, x.c, x.d, x.e, x.s₁, x.s₂, x.f₁, x.f₂)

/-- The exchange of the two variables. -/
def n77_tt_swap (k : n77_tt_K) : n77_tt_K :=
  match k with
  | (a, b, c, d, e, s₁, s₂, f₁, f₂) => (c, b, a, e, d, s₂, s₁, f₂, f₁)

/-- The mirror `𝔪` in the first variable (v182 (M)): `1/(−q)_m` with `a` becomes `(−q)_m` with
`a − 1`, `d ↦ 2a − 1 − d`, `b ↦ −b`, `e ↦ e − 2b`. -/
def n77_tt_mir1 (k : n77_tt_K) : n77_tt_K :=
  match k with
  | (a, b, c, d, e, s₁, s₂, _, f₂) => (a - 1, -b, c, 2 * a - 1 - d, e - 2 * b, s₁, s₂, true, f₂)

/-- The mirror in the second variable. -/
def n77_tt_mir2 (k : n77_tt_K) : n77_tt_K := n77_tt_swap (n77_tt_mir1 (n77_tt_swap k))

/-- A digit in base `32` for an integer in `(−16, 16)`. -/
def n77_tt_dig (z : ℤ) : ℕ := (z + 16).toNat

/-- The code of a key, its base-`32` digits; injective on keys with all entries in `(−16, 16)`
(`n77_tt_inrange`, checked for the census and the mirror keys below). -/
def n77_tt_code (k : n77_tt_K) : ℕ :=
  match k with
  | (a, b, c, d, e, s₁, s₂, f₁, f₂) =>
    n77_tt_dig a + 32 * (n77_tt_dig b + 32 * (n77_tt_dig c + 32 * (n77_tt_dig d +
      32 * (n77_tt_dig e + 32 * (n77_tt_dig s₁ + 32 * (n77_tt_dig s₂ +
      32 * ((if f₁ then 1 else 0) + 2 * (if f₂ then 1 else 0))))))))

/-- All integer entries of the key lie in `(−16, 16)`. -/
def n77_tt_inrange (k : n77_tt_K) : Bool :=
  match k with
  | (a, b, c, d, e, s₁, s₂, _, _) =>
    [a, b, c, d, e, s₁, s₂].all fun z ↦ -16 < z && z < 16

/-- The codes of the census functions and of their exchanged keys, with the ids. -/
def n77_tt_codes : List (ℕ × ℕ × ℕ) :=
  n77_tt_census.map fun x ↦
    (n77_tt_code (n77_tt_key x), n77_tt_code (n77_tt_swap (n77_tt_key x)), x.id)

/-- The census function with key `k` (up to the exchange of the variables), through the codes. -/
def n77_tt_find (k : n77_tt_K) : Option ℕ :=
  let c := n77_tt_code k
  (n77_tt_codes.find? fun z ↦ z.1 == c || z.2.1 == c).map fun z ↦ z.2.2

/-- The variables with `1/(−q)` and the coefficient `3`, with their mirror keys and the other
factor and coefficient: `(id, mirror key, other factor, other coefficient)`. -/
def n77_tt_vars : List (ℕ × n77_tt_K × Bool × ℤ) :=
  n77_tt_census.flatMap fun x ↦
    (if !x.f₁ && x.a == 3 then [(x.id, n77_tt_mir1 (n77_tt_key x), x.f₂, x.c)] else []) ++
    (if !x.f₂ && x.c == 3 then [(x.id, n77_tt_mir2 (n77_tt_key x), x.f₁, x.a)] else [])

/-- The form of a key is positive definite. -/
def n77_tt_kpd (k : n77_tt_K) : Bool := k.2.1 ^ 2 < k.1 * k.2.2.1

/-- The mirrors in the census: `(id of f, id of 𝔪f, other factor, other coefficient)`. -/
def n77_tt_pairs : List (ℕ × ℕ × Bool × ℤ) :=
  n77_tt_vars.filterMap fun v ↦
    if n77_tt_kpd v.2.1 then (n77_tt_find v.2.1).map fun j ↦ (v.1, j, v.2.2) else none

/-- The double mirrors of the functions with two factors `1/(−q)` and `a = c = 3`. -/
def n77_tt_dbl : List ℕ :=
  (n77_tt_census.filter fun x ↦ n77_tt_inv2 x && x.a == 3 && x.c == 3).filterMap fun x ↦
    let k := n77_tt_mir2 (n77_tt_mir1 (n77_tt_key x))
    if n77_tt_kpd k then n77_tt_find k else none

/-- The census function with id `i`. -/
def n77_tt_byId (i : ℕ) : Option n77_tt_Cen := n77_tt_census.find? fun x ↦ x.id == i

/-- **The census counts of v182 Corollary 48.** 528 variables with `1/(−q)` and the coefficient
`3`; their mirrors: 60 not positive definite, 324 outside the census, 144 in the census (72 with
the other factor `(−q)`, 48 with `1/(−q)` and an odd coefficient, 24 with `1/(−q)` and the
coefficient `2`); 131 functions have a mirror in the census and 136 are one; the two mirrors
commute, and 19 double mirrors are in the census, among them those of d3926, d3844, d3757,
d3821, d3734, d3711, which are d1152, d1177, d1202, d1244, d1269, d1329. -/
theorem n77_tt_counts48 :
    n77_tt_census.all (fun x ↦ n77_tt_inrange (n77_tt_key x)) = true ∧
    n77_tt_vars.all (fun v ↦ n77_tt_inrange v.2.1) = true ∧
    n77_tt_vars.length = 528 ∧
    (n77_tt_vars.filter fun v ↦ !n77_tt_kpd v.2.1).length = 60 ∧
    (n77_tt_vars.filter fun v ↦ n77_tt_kpd v.2.1 && (n77_tt_find v.2.1).isNone).length = 324 ∧
    n77_tt_pairs.length = 144 ∧
    (n77_tt_pairs.filter fun p ↦ p.2.2.1).length = 72 ∧
    (n77_tt_pairs.filter fun p ↦ !p.2.2.1 && p.2.2.2 % 2 == 1).length = 48 ∧
    (n77_tt_pairs.filter fun p ↦ !p.2.2.1 && p.2.2.2 == 2).length = 24 ∧
    (n77_tt_pairs.map fun p ↦ p.1).dedup.length = 131 ∧
    (n77_tt_pairs.map fun p ↦ p.2.1).dedup.length = 136 ∧
    (n77_tt_census.filter fun x ↦ n77_tt_inv2 x && x.a == 3 && x.c == 3).all
      (fun x ↦ n77_tt_inrange (n77_tt_mir2 (n77_tt_mir1 (n77_tt_key x))) &&
        n77_tt_code (n77_tt_mir2 (n77_tt_mir1 (n77_tt_key x))) ==
        n77_tt_code (n77_tt_mir1 (n77_tt_mir2 (n77_tt_key x)))) = true ∧
    n77_tt_dbl.length = 19 ∧
    ([(3926, 1152), (3844, 1177), (3757, 1202), (3821, 1244), (3734, 1269),
      (3711, 1329)] : List (ℕ × ℕ)).all (fun p ↦
        ((n77_tt_byId p.1).bind fun x ↦
          n77_tt_find (n77_tt_mir2 (n77_tt_mir1 (n77_tt_key x)))) == some p.2) = true := by
  decide +kernel

end MockTheta.N77
