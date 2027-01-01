module

public import MockTheta.K131T126
public import MockTheta.Bailey135T130
public import MockTheta.N3M26dFinal
import Mathlib.Tactic

/-!
# v125 Observation M26 (b), (c) and the whole observation

Part (b) is Theorem 127 (iii) of v132 (the three `Z_ℓ`) and Theorem 129 (iv) of v134 (the three
`ζ_ℓ`), written with the theta series of M26 (b) in place of the abbreviations `A`, `B`, `C`,
`Θ_a` of those theorems. Part (c) is Theorem 130 of v135, which is stated as the table of M26 (c).
Parts (a) and (d) are `MockTheta.K131.observationM26_a` and `MockTheta.N3.n3_m26d`.
-/

@[expose] public section

open scoped QTheory LaurentSeries

namespace MockTheta.N5

open MockTheta.Bailey13 MockTheta.Theorem31 MockTheta.V73 MockTheta.V152 MockTheta.PropN
  MockTheta.V107

variable {K : Type*} [Field K]

lemma n5_theta_eq (a : ℤ) (f : ℤ → ℤ) (hf : ∀ n, 7 * n ^ 2 + a * n + 0 = f n) :
    ∑' n : ℤ, bp_s n * bp_P (pp : K⸨X⸩) 7 a 0 n =
      ∑' n : ℤ, (-1 : K⸨X⸩) ^ (n / 2) * (pp : K⸨X⸩) ^ (f n / 2) := by
  refine tsum_congr fun n ↦ ?_
  rw [bp_s, bp_P, hf]

/-- **Observation M26 (b)** (v125): with `r = Q^{1/2}`,
`(Q)∞Z₁(r) = Σ_{n∈ℤ} (−1)^{⌊n/2⌋}r^{n(7n−1)/2}`, `(Q)∞Z₂(r) = r·Σ_n (−1)^{⌊n/2⌋}r^{n(7n−5)/2}`,
`(Q)∞Z₃(r) = r·Σ_n (−1)^{⌊n/2⌋}r^{n(7n+3)/2}`; `(Q)∞ζ₁ = Σ_n (−1)ⁿQ^{7n²+3n}`,
`(Q)∞ζ₂ = Σ_n (−1)ⁿQ^{7n²+n}`, `(Q)∞ζ₃ = Q·Σ_n (−1)ⁿQ^{7n²+5n}`.

Scope: formal Laurent series over any field `K`, sums as `tsum`s in the `X`-adic topology. The
three `Z_ℓ` (`bp_Z₁`, `bp_Z₂`, `bp_Z₃`, the series of v125 §0 in `r`) are taken with `r = X`,
`Q = X²`; the three `ζ_ℓ` (`bp_ζ₁`, `bp_ζ₂`, `bp_ζ₃`, series in `Q` only) with `Q = X`, as in
part (a) (`MockTheta.K131.observationM26_a`); `⌊n/2⌋` is `n / 2` in `ℤ`. Proved as Theorem 127
(iii) of v132 (`theorem127_iii`, with Theorem 128 of v133) and Theorem 129 (iv) of v134
(`theorem129_iv`). The infinite products of Remark 1 are `theorem127_iv`, `theorem129_iv`.

[formalises: v125 Observation M26 (b)] -/
theorem n5_m26b :
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₁ =
      ∑' n : ℤ, (-1 : K⸨X⸩) ^ (n / 2) * (pp : K⸨X⸩) ^ (n * (7 * n - 1) / 2) ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₂ =
      pp * ∑' n : ℤ, (-1 : K⸨X⸩) ^ (n / 2) * (pp : K⸨X⸩) ^ (n * (7 * n - 5) / 2) ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₃ =
      pp * ∑' n : ℤ, (-1 : K⸨X⸩) ^ (n / 2) * (pp : K⸨X⸩) ^ (n * (7 * n + 3) / 2) ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₁ =
      ∑' n : ℤ, (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (7 * n ^ 2 + 3 * n) ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₂ =
      ∑' n : ℤ, (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (7 * n ^ 2 + n) ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₃ =
      pp * ∑' n : ℤ, (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (7 * n ^ 2 + 5 * n) := by
  obtain ⟨z1, z2, z3⟩ := theorem127_iii (K := K)
  obtain ⟨t2, -, t3, -, t1, -⟩ := theorem129_iv (K := K)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z1, bp_A, n5_theta_eq (-1) (fun n ↦ n * (7 * n - 1)) fun n ↦ by ring]
  · rw [z2, bp_Bθ, n5_theta_eq (-5) (fun n ↦ n * (7 * n - 5)) fun n ↦ by ring]
  · rw [z3, bp_C, n5_theta_eq 3 (fun n ↦ n * (7 * n + 3)) fun n ↦ by ring]
  · rw [t1, bp_Θ]
  · rw [t2, bp_Θ]; simp only [one_mul]
  · rw [t3, bp_Θ]

/-- **Observation M26 (c)** (v125): with `N(ρ, σ) = Σ_{n∈ℤ}(r^{45n²+(9ρ−5σ)n} −
r^{45n²+(9ρ+5σ)n+ρσ})` and `x_κ = a_κ` or `b_κ` in place of `u_{−κ}`,
`𝔘[a] = Π_r·N(1,1)`, `𝔘[b] = Π_r·r·N(3,1)`, `𝔘°[a] = Π_Q·Q³·N(4,1)`, `𝔘°[b] = Π_Q·N(2,1)`,
`𝔙[a] = Π_r·r³·N(4,4)`, `𝔙[b] = Π_r·N(2,4)`, `𝔙°[a] = Π_Q·N(1,4)`, `𝔙°[b] = Π_Q·Q⁻¹·N(3,4)`,
`Π_r = (−r; Q)∞/(Q)∞`, `Π_Q = (−Q; Q)∞/(Q)∞`.

Scope: as Theorem 130 of v135 (`theorem130`), of which this is the statement: formal Laurent
series over any field `K`, `r = X`, `Q = X²`; `𝔘`, `𝔘°`, `𝔙`, `𝔙°` are `bp_U`, `bp_Uo`, `bp_Vs`,
`bp_Vo` (the lattice sums of v125 §0 with `x_κ` for `u_{−κ}`; the sum of `𝔙°` written from
`i = m + 1`), `a_κ = Q^κe_κ`, `b_κ = Q^{κ−1}D_κ` are `aSeq`, `bSeq` at `q = Q` (Lemma P82 of
v104), `N(ρ, σ)` is `bp_N`, `Π_r`, `Π_Q` are `bp_Pr`, `bp_PQ`. The reading of `N(ρ, σ)/(r; r)∞`
as a character of `M(5, 9)` is a remark, not formalised.

[formalises: v125 Observation M26 (c)] -/
theorem n5_m26c :
    bp_U (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * bp_N 1 1 ∧
    bp_U (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * pp * bp_N 3 1 ∧
    bp_Uo (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ 2) ^ 3 * bp_N 4 1 ∧
    bp_Uo (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * bp_N 2 1 ∧
    bp_Vs (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * pp ^ 3 * bp_N 4 4 ∧
    bp_Vs (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * bp_N 2 4 ∧
    bp_Vo (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * bp_N 1 4 ∧
    bp_Vo (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ 2)⁻¹ * bp_N 3 4 :=
  theorem130

/-- **Observation M26** (v125), whole: (a) `det 𝐙 = −1`, (b) the six theta series, (c) the eight
pairings, (d) the numerical ranks.

Scope: the conjunction of the four parts, each as stated and scoped there:
`MockTheta.K131.observationM26_a`, `n5_m26b`, `n5_m26c`, `MockTheta.N3.n3_m26d`, quantified over
all their arguments.

[formalises: v125 Observation M26] -/
theorem n5_m26 :
    type_of% @MockTheta.K131.observationM26_a ∧ type_of% @n5_m26b ∧ type_of% @n5_m26c ∧
      type_of% @MockTheta.N3.n3_m26d :=
  ⟨@MockTheta.K131.observationM26_a, @n5_m26b, @n5_m26c, @MockTheta.N3.n3_m26d⟩

end MockTheta.N5
