module

public import MockTheta.N25GFifth
public import MockTheta.N25GProd
import Mathlib.Tactic

/-!
# v235 Lemma P311 (a): the modular halves of `ψ₀`, `ψ₁`, `f₀`, `f₁` modulo `4`

`docs/addendum-v235.md` §1. With the integer power series `n25_gpsi0`, `n25_gpsi1`, `n25_gf0`,
`n25_gf1` (`MockTheta/N25GFifth.lean`), the products `n25_gEuler = (q; q)_∞`,
`n25_gJ 10 a = J_{a,10}(q)` (`MockTheta/N25GProd.lean`) and `θ₄(0, q) = Σ_n n25_θ4c n · qⁿ`:

* `n25_gkey0`, `n25_gkey1`, `n25_gP311_exact`: the exact identities in `ℤ⟦X⟧`
  `θ₄(0, q) Σ_m c(ψ₀; 2m + 1) q^m = (q; q)_∞ J_{2,10}(q)`,
  `θ₄(0, q) Σ_m c(ψ₁; 2m) q^m = (q; q)_∞ J_{4,10}(q)`;
* `n25_lemmaP311_a`: Lemma P311 (a): `c(f₀; 2m + 1) = c(ψ₀; 2m + 1)`, `c(f₁; 2m) = c(ψ₁; 2m)`,
  and the two congruences modulo `4`.

## Proof

As in the text, from the analytic identities for `|q| < 1` that are proved in this code base:
Watson's `f₀(q) = φ₀(−q²) − ψ₀(−q)`, `f₁(q) = ψ₁(−q) − φ₁(−q²)/q` (`MockTheta/N12Watson.lean`), the
dissections `ψ₀(q) − ψ₀(−q) = 2qψ(q²)H(q⁴)`, `ψ₁(q) + ψ₁(−q) = 2ψ(q²)G(q⁴)`
(`MockTheta/N11Lost.lean`) and the Rogers–Ramanujan identities
(`n25_gRR1`, `n25_gRR2`). The integer power series converge for `|q| < 1` to these functions
(`n25_gpsi0_ev`, …, `n25_gθ_ev`), and two power series with the same values on the circle
`|z| = 1/4` are equal (`n25_gEv_ext`). With `θ₄(0, Q)ψ(Q) = (Q; Q)_∞(Q²; Q²)_∞`
(`n25_gθ4_psi`) and `(Q²; Q²)_∞ H(Q²) = j(Q²; Q¹⁰)`, `(Q²; Q²)_∞ G(Q²) = j(Q⁴; Q¹⁰)` this gives the
exact identities; `θ₄(0, q)² ≡ 1 (mod 4)` gives the congruences (`n25_gmod4`).
-/

@[expose] public section

open Finset PowerSeries QSeries.Analytic QSeries.AppellLerch
open scoped QTheory

namespace MockTheta.N25

open MockTheta.N6 MockTheta.N11 QSeries.Modular

/-! ## The exact identities with theta series -/

/-- `θ₄(0, q) Σ_m c(ψ₀; 2m + 1) q^m = (q; q)_∞ J_{2,10}(q)`, with theta series. -/
theorem n25_gkey0 : n25_gθ 2 1 * n25_godd n25_gpsi0 = n25_gθ 3 1 * n25_gθ 10 2 := by
  refine n25_gEv_ext (r := 1 / 4) (by norm_num) fun z hz ↦ ?_
  obtain ⟨q, rfl, hq0, hq⟩ := n25_gsqrt hz
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have hz0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hz1 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hθ := n25_gθ_ev (a := 2) (c := 1) one_pos one_lt_two hz0 hz1
  have hO := n25_gEv_odd hq0 (n25_gpsi0_ev hq) (n25_gpsi0_ev hq')
  have hE := n25_gθ_ev (a := 3) (c := 1) one_pos (by norm_num) hz0 hz1
  have hJ := n25_gθ_ev (a := 10) (c := 2) (by norm_num) (by norm_num) hz0 hz1
  refine ⟨_, hθ.mul hO, (hE.mul hJ).congr ?_⟩
  have hR := n25_gRR2 (pow_ne_zero 2 hz0) (norm_sq_lt_one hz1)
  have hP := n25_gθ4_psi hz0 hz1
  rw [show ((q ^ 2) ^ 2) ^ 5 = (q ^ 2) ^ 10 by ring] at hR
  rw [pow_one, jTheta_cube_self hz0 hz1, n11_psi0_odd hq, show q ^ 4 = (q ^ 2) ^ 2 by ring, ← hR,
    show 2 * q * ramPsi (q ^ 2) * n6_c101_H ((q ^ 2) ^ 2) / (2 * q) =
      ramPsi (q ^ 2) * n6_c101_H ((q ^ 2) ^ 2) by field_simp]
  linear_combination (-(n6_c101_H ((q ^ 2) ^ 2))) * hP

/-- `θ₄(0, q) Σ_m c(ψ₁; 2m) q^m = (q; q)_∞ J_{4,10}(q)`, with theta series. -/
theorem n25_gkey1 : n25_gθ 2 1 * n25_geven n25_gpsi1 = n25_gθ 3 1 * n25_gθ 10 4 := by
  refine n25_gEv_ext (r := 1 / 4) (by norm_num) fun z hz ↦ ?_
  obtain ⟨q, rfl, hq0, hq⟩ := n25_gsqrt hz
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have hz0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hz1 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hθ := n25_gθ_ev (a := 2) (c := 1) one_pos one_lt_two hz0 hz1
  have hO := n25_gEv_even (n25_gpsi1_ev hq) (n25_gpsi1_ev hq')
  have hE := n25_gθ_ev (a := 3) (c := 1) one_pos (by norm_num) hz0 hz1
  have hJ := n25_gθ_ev (a := 10) (c := 4) (by norm_num) (by norm_num) hz0 hz1
  refine ⟨_, hθ.mul hO, (hE.mul hJ).congr ?_⟩
  have hR := n25_gRR1 (pow_ne_zero 2 hz0) (norm_sq_lt_one hz1)
  have hP := n25_gθ4_psi hz0 hz1
  rw [show ((q ^ 2) ^ 2) ^ 5 = (q ^ 2) ^ 10 by ring,
    show ((q ^ 2) ^ 2) ^ 2 = (q ^ 2) ^ 4 by ring] at hR
  rw [pow_one, jTheta_cube_self hz0 hz1, n11_psi1_even hq, show q ^ 4 = (q ^ 2) ^ 2 by ring, ← hR,
    show 2 * ramPsi (q ^ 2) * n6_c101_G ((q ^ 2) ^ 2) / 2 =
      ramPsi (q ^ 2) * n6_c101_G ((q ^ 2) ^ 2) by ring]
  linear_combination (-(n6_c101_G ((q ^ 2) ^ 2))) * hP

/-- **The modular halves, exactly**: in `ℤ⟦X⟧`,
`θ₄(0, q) Σ_m c(ψ₀; 2m + 1) q^m = (q; q)_∞ J_{2,10}(q)` and
`θ₄(0, q) Σ_m c(ψ₁; 2m) q^m = (q; q)_∞ J_{4,10}(q)` (equivalently
`Σ_m c(ψ₀; 2m + 1) q^m = (−q; q)_∞ J_{2,10}(q)`, `Σ_m c(ψ₁; 2m) q^m = (−q; q)_∞ J_{4,10}(q)`, as in
the proof of Lemma P311 (a) of `docs/addendum-v235.md`). -/
theorem n25_gP311_exact :
    PowerSeries.mk n25_θ4c * n25_godd n25_gpsi0 = n25_gEuler * n25_gJ 10 2 ∧
    PowerSeries.mk n25_θ4c * n25_geven n25_gpsi1 = n25_gEuler * n25_gJ 10 4 := by
  rw [← n25_gθ_two_one, n25_gEuler_eq, n25_gJ_eq (by norm_num) (by norm_num),
    n25_gJ_eq (by norm_num) (by norm_num)]
  exact ⟨n25_gkey0, n25_gkey1⟩

/-! ## Modulo `4` -/

/-- `θ₄(0, q)² ≡ 1 (mod 4)`: if `θ₄·O = R` in `ℤ⟦X⟧`, then `O ≡ R·θ₄ (mod 4)` coefficientwise. -/
lemma n25_gmod4 {O R : ℤ⟦X⟧} (h : PowerSeries.mk n25_θ4c * O = R) (m : ℕ) :
    coeff m O ≡ coeff m (R * PowerSeries.mk n25_θ4c) [ZMOD 4] := by
  set S : ℤ⟦X⟧ := PowerSeries.mk fun n ↦
    if n = 0 then 0 else if IsSquare n then (-1) ^ n.sqrt else 0 with hS
  have hθ : PowerSeries.mk n25_θ4c = 1 + (S + S) := by
    ext n
    simp only [hS, map_add, coeff_mk, coeff_one, n25_θ4c]
    split_ifs <;> ring
  set W : ℤ⟦X⟧ := O * (S + S * S) with hW
  have e : R * PowerSeries.mk n25_θ4c = O + (W + W + W + W) := by
    rw [← h, hθ, hW]
    ring
  rw [Int.modEq_iff_dvd, e]
  exact ⟨coeff m W, by simp only [map_add]; ring⟩

/-! ## Lemma P311 (a) -/

/-- **v235 Lemma P311 (a)**: for all `m ≥ 0`, `c(f₀; 2m + 1) = c(ψ₀; 2m + 1)` and
`c(f₁; 2m) = c(ψ₁; 2m)` in `ℤ`, and
`Σ_m c(ψ₀; 2m + 1) q^m ≡ (q; q)_∞ J_{2,10}(q) θ₄(0, q) (mod 4)`,
`Σ_m c(ψ₁; 2m) q^m ≡ (q; q)_∞ J_{4,10}(q) θ₄(0, q) (mod 4)`.

Scope: everything is in `ℤ⟦X⟧`, `q = X`. `ψ₀, ψ₁, f₀, f₁` are the integer power series
`n25_gpsi0`, `n25_gpsi1`, `n25_gf0`, `n25_gf1` of `MockTheta/N25GFifth.lean` (the literal
`q`-series of the text, `1/(1 + q^k) = Σ_j (−1)^j q^{kj}`; the coefficient of `q^m` is the finite
sum over the terms `n ≤ m`). The right sides are products in `ℤ⟦X⟧` of the infinite products
`n25_gEuler = (q; q)_∞ = ∏_{i≥1} (1 − q^i)`, `n25_gJ 10 a = J_{a,10}(q) =
∏_{i≥0} (1 − q^{10i+a})(1 − q^{10i+10−a})(1 − q^{10i+10})` (`MockTheta/N25GProd.lean`: the
coefficient of `q^m` is that of the product of the factors with index `< m`, and of every longer
finite product, `n25_gEuler_stable`, `n25_gJ_stable`) and of
`θ₄(0, q) = Σ_n n25_θ4c n · qⁿ` (`MockTheta/N25Defs.lean`). The congruences are coefficientwise
(`Int.ModEq 4`). Nothing is omitted and there is no hypothesis: Watson's relations, the two
dissections of `docs/addendum-v30.md` and the Rogers–Ramanujan identities, which the text
quotes, are proved in this code base for `|q| < 1` and are transferred to `ℤ⟦X⟧` here. The exact
identities behind the congruences are `n25_gP311_exact`.

[formalises: v235 Lemma P311 (a)] -/
theorem n25_lemmaP311_a :
    (∀ m : ℕ, coeff (2 * m + 1) n25_gf0 = coeff (2 * m + 1) n25_gpsi0) ∧
    (∀ m : ℕ, coeff (2 * m) n25_gf1 = coeff (2 * m) n25_gpsi1) ∧
    (∀ m : ℕ, coeff (2 * m + 1) n25_gpsi0 ≡
      coeff m (n25_gEuler * n25_gJ 10 2 * PowerSeries.mk n25_θ4c) [ZMOD 4]) ∧
    ∀ m : ℕ, coeff (2 * m) n25_gpsi1 ≡
      coeff m (n25_gEuler * n25_gJ 10 4 * PowerSeries.mk n25_θ4c) [ZMOD 4] := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · have h := congrArg (coeff m) n25_gf0_odd
    rwa [n25_godd, n25_godd, coeff_mk, coeff_mk] at h
  · have h := congrArg (coeff m) n25_gf1_even
    rwa [n25_geven, n25_geven, coeff_mk, coeff_mk] at h
  · have h := n25_gmod4 n25_gP311_exact.1 m
    rwa [n25_godd, coeff_mk] at h
  · have h := n25_gmod4 n25_gP311_exact.2 m
    rwa [n25_geven, coeff_mk] at h

end MockTheta.N25
