module

public import QSeries.Modular.CycloCheck

/-!
# v108 Theorem 119: the data and the identities in `ℚ(ζ₁₄₀)`

The matrix `m(z)` of v108 §0 item 1 is `C·ϑ/η` with a `6 × 2 × 17` array `C` of integers
(`m5_cAt i j c` is the coefficient of `ϑ_c/η`, `c` odd, in the entry `(i, j)`); the rows
`a = (α, β)` are `(5,3), (5,1), (3,3), (3,1), (1,3), (1,1)` and the columns `(3,1), (1,1)`. From
the tables of Theorems 116, 117 (v106) with the signs `ε_a` and the fractional powers of `Q`
cancelled (`m(z)_{a,j} = −ε_a·(sign)·ϑ_c/η` for each term `±Q^k f(c)` of the table):

| `a` | column `(3,1)` | column `(1,1)` |
|---|---|---|
| `(5,3)` | `ϑ₁ + ϑ₂₉` | `−ϑ₁₅` |
| `(5,1)` | `−ϑ₁₅` | `ϑ₁₃ − ϑ₂₇` |
| `(3,3)` | `−ϑ₉ − ϑ₁₉` | `ϑ₅` |
| `(3,1)` | `ϑ₅` | `−ϑ₂₃ − ϑ₃₃` |
| `(1,3)` | `ϑ₁₁ − ϑ₃₁` | `−ϑ₂₅` |
| `(1,1)` | `−ϑ₂₅` | `ϑ₃ − ϑ₁₇` |

For each row `i`, column `j` and odd `k ≤ 33` the identity
`Σ_{j′} C[i,j′,k] W₁[j′,j] = Σ_{i′,b} W₂[i,i′] C[i′,j,b] S[b,k]` (`S[b,k] = (2/√35)cos(πbk/70)`)
is, after multiplying by `35√5`, `35·√5·L = 5·R` with `L = Σ_{j′} C[i,j′,k]·2cos(7πα_{j′}α_j/70)`
and `R = Σ_{i′} 2cos(5πα_iα_{i′}/70)·2cos(7πβ_iβ_{i′}/70)·Σ_b C[i′,j,b]·2cos(πbk/70)`, an
identity in `ℤ[ζ₁₄₀]` (`m5_poly`), checked by `m5_check` (polynomial arithmetic modulo `Φ₁₄₀`).
-/

@[expose] public section

namespace MockTheta.M5

open QSeries.Modular

/-- The rows `a = (α, β)` of `k = 2`. -/
def m5_rows : List (ℤ × ℤ) := [(5, 3), (5, 1), (3, 3), (3, 1), (1, 3), (1, 1)]

/-- The `α` of the columns `(3, 1)`, `(1, 1)` of `k = 1` (`β = 1` for both). -/
def m5_cols : List ℤ := [3, 1]

/-- The entries of `m` as lists `(coefficient, c)` of terms `±ϑ_c/η`. -/
def m5_C : ℕ → ℕ → List (ℤ × ℤ)
  | 0, 0 => [(1, 1), (1, 29)]
  | 0, 1 => [(-1, 15)]
  | 1, 0 => [(-1, 15)]
  | 1, 1 => [(1, 13), (-1, 27)]
  | 2, 0 => [(-1, 9), (-1, 19)]
  | 2, 1 => [(1, 5)]
  | 3, 0 => [(1, 5)]
  | 3, 1 => [(-1, 23), (-1, 33)]
  | 4, 0 => [(1, 11), (-1, 31)]
  | 4, 1 => [(-1, 25)]
  | 5, 0 => [(-1, 25)]
  | 5, 1 => [(1, 3), (-1, 17)]
  | _, _ => []

/-- `C[i, j, c]`, the coefficient of `ϑ_c/η` in `m_{ij}`. -/
def m5_cAt (i j : ℕ) (c : ℤ) : ℤ :=
  ((m5_C i j).filter (·.2 == c)).foldl (fun s p ↦ s + p.1) 0

/-- `α` of row `i`. -/
def m5_al (i : ℕ) : ℤ := (m5_rows.getD i (0, 0)).1

/-- `β` of row `i`. -/
def m5_be (i : ℕ) : ℤ := (m5_rows.getD i (0, 0)).2

/-- `α` of column `j`. -/
def m5_alc (j : ℕ) : ℤ := m5_cols.getD j 0

/-- `L = Σ_{j′} C[i,j′,k]·2cos(7πα_{j′}α_j/70)` as a monomial list in `ζ₁₄₀`. -/
def m5_L (i j : ℕ) (k : ℤ) : List (ℤ × ℤ) :=
  (List.range 2).flatMap fun j' ↦ cyScale (m5_cAt i j' k) (cyCos140 (7 * m5_alc j' * m5_alc j))

/-- `Σ_b C[i′,j,b]·2cos(πbk/70)` (`b = 2b′ + 1`, zero coefficients skipped). -/
def m5_Sb (i' j : ℕ) (k : ℤ) : List (ℤ × ℤ) :=
  (List.range 17).flatMap fun b : ℕ ↦
    if m5_cAt i' j (2 * (b : ℤ) + 1) = 0 then [] else
      cyScale (m5_cAt i' j (2 * (b : ℤ) + 1)) (cyCos140 ((2 * (b : ℤ) + 1) * k))

/-- `R = Σ_{i′} 2cos(5πα_iα_{i′}/70)·2cos(7πβ_iβ_{i′}/70)·Σ_b C[i′,j,b]·2cos(πbk/70)`. -/
def m5_R (i j : ℕ) (k : ℤ) : List (ℤ × ℤ) :=
  (List.range 6).flatMap fun i' ↦
    cyMul 140 (cyMul 140 (cyCos140 (5 * m5_al i * m5_al i')) (cyCos140 (7 * m5_be i * m5_be i')))
      (m5_Sb i' j k)

/-- `35·√5·L − 5·R`. -/
def m5_poly (i j : ℕ) (k : ℤ) : List (ℤ × ℤ) :=
  cyScale 35 (cyMul 140 cySqrt5 (m5_L i j k)) ++ cyScale (-5) (m5_R i j k)

/-- The check of the identity `(i, j, k)` modulo `Φ₁₄₀`. -/
def m5_check (i j : ℕ) (k : ℤ) : Bool := cyCheck cyPhi140 (cyDense 140 (m5_poly i j k))

/-- The `17` identities of row `i`, column `j`. -/
def m5_checkRow (i j : ℕ) : Bool :=
  (List.range 17).all fun k : ℕ ↦ m5_check i j (2 * (k : ℤ) + 1)

end MockTheta.M5
