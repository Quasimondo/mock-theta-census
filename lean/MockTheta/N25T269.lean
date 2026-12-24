module

public import MockTheta.N25Cert
public import MockTheta.N25C110
import Mathlib.Tactic

/-!
# v247 Theorem 269, given the valence formula step

`docs/addendum-v247.md` §1: in `ℤ[[q]]`,
`θ₄(0, q)φ₁₀,even(q) = Σ_{x² − 10y² = 10m + 1, x > 0, |10y| < 3x} (−1)^y χ₁₀*(x) q^m` and
`θ₄(0, q)ψ₁₀,even(q) = Σ_{x² − 10y² = 10m − 1, x > 0, |10y| < 3x} (−1)^y χ̃₁₀*(x) q^m`
(`n25_HypT269` of `MockTheta.N25C110`).

The text shows that the differences `Δ_φ`, `Δ_ψ` of the two sides (times
`q^{±1/10}θ₄`) are holomorphic modular forms of weight `3/2` on
`Γ′ = Γ₀(80) ∩ {d ≡ ±1 (mod 5)}`, so that by the valence formula they vanish as soon as the
coefficients of `q^m`, `m ≤ 36`, agree, and checks these coefficients numerically. Here:

* `n25_HypVal269`: the modular step as a named hypothesis (agreement for `m ≤ 36` implies
  agreement for all `m`);
* `n25_hcone10L X Y T χ`: the cone sum over the box `1 ≤ x ≤ X`, `|y| ≤ Y` as a list sum,
  `n25_hcone10L_eq`: it is the cone sum over `n25_cone10Set T` if `10T ≤ (X + 1)²` and
  `3X ≤ 10Y + 10`;
* `n25_hcheck269φ`, `n25_hcheck269ψ`: the `2 × 37` coefficient checks, by a kernel computation
  on the list model of `MockTheta.N25Cert` (`decide +kernel`); `n25_hfin269φ`, `n25_hfin269ψ`:
  the two identities for `m ≤ 36`, without hypothesis;
* `n25_theorem269`: Theorem 269 from `n25_HypVal269`.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-- **The modular step of v247 Theorem 269** as a hypothesis: each of the two identities
`a_φ(m) = n25_cone10φ m`, `a_ψ(m) = n25_cone10ψ m` holds for all `m` as soon as it holds for
`m ≤ 36`. (`docs/addendum-v247.md` §1, Steps 1–3 of the proof of Theorem 269: with the series
`S_φ`, `S_ψ` of the cone sums, `Δ_φ = q^{1/10}θ₄(τ)(θ₄φ₁₀,even − S_φ)` and
`Δ_ψ = q^{−1/10}θ₄(τ)(θ₄ψ₁₀,even − S_ψ)` are holomorphic modular forms of weight `3/2` on
`Γ′ = Γ₀(80) ∩ {d ≡ ±1 (mod 5)}`, holomorphic at the cusps, by v245 Lemma P332, Zwegers's
indefinite theta functions (S. Zwegers, *Mock theta functions*, thesis, Utrecht 2002,
Theorem 2.6 and Corollary 2.9) and Shimura's transformation laws for theta series (*Ann. of
Math.* 97 (1973), Prop. 2.1); `Γ′` has index `288` in `PSL₂(ℤ)` and cusp width `1` at `∞`, so by
the valence formula `ord_∞ Δ ≤ (3/2)·288/12 = 36` unless `Δ = 0`. Not formalised.) -/
def n25_HypVal269 : Prop :=
  ((∀ m ≤ 36, n25_faφ m = n25_cone10φ m) → ∀ m, n25_faφ m = n25_cone10φ m) ∧
  ((∀ m ≤ 36, n25_faψ m = n25_cone10ψ m) → ∀ m, n25_faψ m = n25_cone10ψ m)

/-! ## The cone sums as list sums -/

/-- The cone sum `Σ (−1)^y χ(x)` over the points `x² − 10y² = T`, `|10y| < 3x` of the box
`1 ≤ x ≤ X`, `|y| ≤ Y`, as a list sum. -/
def n25_hcone10L (X Y : ℕ) (T : ℤ) (χ : ℤ → ℤ) : ℤ :=
  ((List.range X).map fun i : ℕ ↦ ((List.range (2 * Y + 1)).map fun j : ℕ ↦
    if (1 + (i : ℤ)) ^ 2 - 10 * (-(Y : ℤ) + j) ^ 2 = T ∧
        |10 * (-(Y : ℤ) + j)| < 3 * (1 + (i : ℤ)) then
      (-1) ^ (-(Y : ℤ) + j).natAbs * χ (1 + (i : ℤ))
    else 0).sum).sum

/-- The box `1 ≤ x ≤ X`, `|y| ≤ Y` contains all points of `n25_cone10Set T` if
`10T ≤ (X + 1)²` and `3X ≤ 10Y + 10`. -/
theorem n25_hcone10L_eq {X Y : ℕ} {T : ℤ} (hX : 10 * T ≤ ((X : ℤ) + 1) ^ 2)
    (hY : 3 * (X : ℤ) ≤ 10 * Y + 10) (χ : ℤ → ℤ) :
    ∑ p ∈ n25_cone10Set T, (-1) ^ p.2.natAbs * χ p.1 = n25_hcone10L X Y T χ := by
  have hset : n25_cone10Set T =
      ((Icc (1 : ℤ) (1 + X - 1)) ×ˢ (Icc (-(Y : ℤ)) (-(Y : ℤ) + (2 * Y + 1 : ℕ) - 1))).filter
        fun p : ℤ × ℤ ↦ p.1 ^ 2 - 10 * p.2 ^ 2 = T ∧ |10 * p.2| < 3 * p.1 := by
    ext p
    rw [n25_fmem_cone10Set, mem_filter, mem_product, mem_Icc, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := abs_lt.mp h3
      have h5 : p.1 ^ 2 < ((X : ℤ) + 1) ^ 2 := by nlinarith
      have h6 : p.1 < (X : ℤ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h5
      push_cast
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h3⟩
    · rintro ⟨⟨⟨hx, -⟩, -⟩, h1, h3⟩
      exact ⟨h1, by omega, h3⟩
  rw [hset, sum_filter, sum_product, n25_hsum_Icc]
  simp only [n25_hsum_Icc]
  rfl

/-! ## The finite checks -/

/-- The list of the `c(φ₁₀; 2k)`, `k < 37`. -/
def n25_hφevenL : List ℤ := (List.range 37).map fun k ↦ (n25_hphiL 73 11).getD (2 * k) 0

/-- The list of the `c(ψ₁₀; 2k)`, `k < 37`. -/
def n25_hψevenL : List ℤ := (List.range 37).map fun k ↦ (n25_hpsiL 73 10).getD (2 * k) 0

/-- The kernel computation for `θ₄φ₁₀,even`: the coefficients of `q^m`, `m ≤ 36`. -/
theorem n25_hcheck269φ :
    (n25_hmul (n25_hθ4L 37) n25_hφevenL).take 37 =
      ((List.range 37).map fun m : ℕ ↦ n25_hcone10L 60 17 (10 * m + 1) n25_fχφ).take 37 := by
  decide +kernel

/-- The kernel computation for `θ₄ψ₁₀,even`: the coefficients of `q^m`, `m ≤ 36`. -/
theorem n25_hcheck269ψ :
    (n25_hmul (n25_hθ4L 37) n25_hψevenL).take 37 =
      ((List.range 37).map fun m : ℕ ↦ n25_hcone10L 60 17 (10 * m - 1) n25_fχψ).take 37 := by
  decide +kernel

theorem n25_hfin269φ : ∀ m ≤ 36, n25_faφ m = n25_cone10φ m := by
  have h1 : n25_hEqTo 37 (PowerSeries.mk fun k ↦ n25_cφ (2 * k)) (n25_hPS n25_hφevenL) :=
    n25_hEqTo_mk fun k hk ↦ n25_hcφ_eq (N := 73) (J := 11) (by norm_num) (by omega)
  have h2 : n25_hEqTo 37 (PowerSeries.mk n25_cone10φ) (n25_hPS
      ((List.range 37).map fun m : ℕ ↦ n25_hcone10L 60 17 (10 * m + 1) n25_fχφ)) :=
    n25_hEqTo_mk fun m hm ↦ n25_hcone10L_eq (by push_cast; omega) (by norm_num) _
  have h3 := n25_hEqTo_mul (n25_hθ4L_spec 37) h1
  rw [← n25_hPS_hmul] at h3
  intro m hm
  have h4 := n25_hEqTo_check h3 h2 n25_hcheck269φ m (by omega)
  rw [coeff_mk, ← n25_hconv_eq] at h4
  exact h4

theorem n25_hfin269ψ : ∀ m ≤ 36, n25_faψ m = n25_cone10ψ m := by
  have h1 : n25_hEqTo 37 (PowerSeries.mk fun k ↦ n25_cψ (2 * k)) (n25_hPS n25_hψevenL) :=
    n25_hEqTo_mk fun k hk ↦ n25_hcψ_eq (N := 73) (J := 10) (by norm_num) (by omega)
  have h2 : n25_hEqTo 37 (PowerSeries.mk n25_cone10ψ) (n25_hPS
      ((List.range 37).map fun m : ℕ ↦ n25_hcone10L 60 17 (10 * m - 1) n25_fχψ)) :=
    n25_hEqTo_mk fun m hm ↦ n25_hcone10L_eq (by push_cast; omega) (by norm_num) _
  have h3 := n25_hEqTo_mul (n25_hθ4L_spec 37) h1
  rw [← n25_hPS_hmul] at h3
  intro m hm
  have h4 := n25_hEqTo_check h3 h2 n25_hcheck269ψ m (by omega)
  rw [coeff_mk, ← n25_hconv_eq] at h4
  exact h4

/-- **v247 Theorem 269**, given the modular step: for all `m`,
`(θ₄(0, q)φ₁₀,even(q))[m] = Σ_{x² − 10y² = 10m + 1, x > 0, |10y| < 3x} (−1)^y χ₁₀*(x)` and
`(θ₄(0, q)ψ₁₀,even(q))[m] = Σ_{x² − 10y² = 10m − 1, x > 0, |10y| < 3x} (−1)^y χ̃₁₀*(x)`.

Scope: the two identities of the text, coefficient by coefficient, in the form `n25_HypT269` of
`MockTheta.N25C110`: `n25_faφ m`, `n25_faψ m` are the Cauchy products of `θ₄[i]` (`n25_θ4c`)
with `c(φ₁₀; 2j)`, `c(ψ₁₀; 2j)`, and `n25_cone10φ m`, `n25_cone10ψ m` are the cone sums as
finite sums over a box that contains all the points (`n25_fmem_cone10Set`). The modular part of
the proof (Steps 1–3 of the text: Zwegers's completions, the cancellation of the shadows, the
multipliers and the valence formula on `Γ′`, bound `36`) is the hypothesis `n25_HypVal269`,
"agreement for `m ≤ 36` implies agreement for all `m`"; it is not formalised. The check of the
coefficients for `m ≤ 36`, which the text does numerically (to `q^1000`), is proved here: the
`c(φ₁₀; n)`, `c(ψ₁₀; n)`, `n ≤ 72`, are computed from the definition of `n25_phi10`,
`n25_psi10` and both sides are compared in the kernel (`n25_hcheck269φ`, `n25_hcheck269ψ`).

[formalises: v247 Theorem 269 (given the valence formula step)] -/
theorem n25_theorem269 (h : n25_HypVal269) : n25_HypT269 :=
  ⟨h.1 n25_hfin269φ, h.2 n25_hfin269ψ⟩

end MockTheta.N25
