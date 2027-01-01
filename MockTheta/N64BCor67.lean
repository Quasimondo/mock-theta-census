module

public import MockTheta.N64ALemmaP225
public import MockTheta.Theorem214
import Mathlib.Tactic

/-!
# v204 Corollary 67: the negative halves of the components `u_{α,β}`

The negative half of `u_{α,β}` (Lemma P225 (ii)) is the generating series of the coefficients
`w(r)(−1)^{n+ν}` of the terms with `Q(r) < 0` of its `K₀`-series. As a formal series in `𝔔` with
the factor `𝔔^{−Q(a)}` taken out (`n64_negHalf`) it is the negative cone sum `𝒩⁻_{(α,β)}(𝔔²)` of
v196 (`NminusS`, in the variable `s = 𝔔`), term by term (`n64_negHalf_eq`). With Corollary 63 of
v200 (`corollary63_whole`) and Theorem 214 of v202 (`theorem214_whole`) this gives the table of
Corollary 67 for the negative halves.
-/

@[expose] public section

open Complex PowerSeries
open scoped Real LaurentSeries PowerSeries.DiscreteTopology

noncomputable section
namespace MockTheta.N64
open MockTheta.ZwegersS MockTheta.V209 MockTheta.V152 MockTheta.RS MockTheta.ZS

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ ℂ

variable {k : ℕ}

/-- The negative half of `u_{α,β}` as a formal series in `𝔔`, with `𝔔^{−Q(a)}` taken out:
`Σ_{Q(r)<0} w(r)(−1)^{n+ν}·𝔔^{|Q(r)|+Q(a)}`, where `|Q(r)| + Q(a) = −2e` (Lemma P225 (ii)). -/
def n64_negHalf (k : ℕ) (α β : ℤ) : ℂ⟦X⟧ :=
  ∑' n : ℤ × ℤ, if QQ k (pt (ev k α β) n) < 0 then
    C (((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2)) *
      X ^ (-2 * n64_E k α β n).toNat else 0

lemma n64_negOnePow (m : ℤ) : C ((-1 : ℂ) ^ m) = ((m.negOnePow : ℤˣ) : ℂ⟦X⟧) := by
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, Int.negOnePow_even m h, map_one]; simp
  · rw [h.neg_one_zpow, Int.negOnePow_odd m h, map_neg, map_one]; simp

/-- The negative half is the cone sum `𝒩⁻_{(α,β)}` of v196 (`NminusS`), term by term. -/
lemma n64_negHalf_eq {α β : ℤ} (hα : Even α) (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k + 1) :
    n64_negHalf k α β = NminusS k α β := by
  rw [n64_negHalf, NminusS, ← (Equiv.prodComm ℤ ℤ).tsum_eq (coneTs k α β)]
  refine tsum_congr fun n ↦ ?_
  have hX : 2 * (2 * (k : ℤ) + 2) * n.1 + α = n64_X k α n := by rw [n64_X]; ring
  have hY : 2 * (2 * (k : ℤ) + 1) * n.2 + β = n64_Y k β n := by rw [n64_Y]; ring
  have hE : coneEs k α β n.2 n.1 = -2 * n64_E k α β n := by
    rw [coneEs]; linear_combination (n64_two_E (k := k) hα hβ n)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, coneTs, hX, hY, hE]
  rw [n64_rhoA hβ h0 h1, n64_rhoP hα hβ]
  by_cases hc : |n64_X k α n| < |n64_Y k β n|
  · have hn : ¬ (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n| :=
      fun h ↦ absurd (n64_cone_absX h) (not_lt.2 hc.le)
    rw [ite_eq_left (n64_QQ_neg hc), ite_eq_left hc.le, ite_eq_left hc, ite_eq_left hc,
      ite_eq_right hn, add_comm n.2 n.1, ← n64_negOnePow]
    push_cast; ring_nf
  · have hle : ¬ |n64_X k α n| ≤ |n64_Y k β n| :=
      fun h ↦ hc (lt_of_le_of_ne h (n64_absX_ne_absY hα hβ n))
    rw [ite_eq_right hle, ite_eq_right hc]
    split_ifs with hq hp
    · exact absurd hq (not_lt.2 (n64_QQ_pos hp).le)
    · simp
    · rfl

lemma n64_two_C : (2 : ℂ⸨X⸩) * 𝓛 (C (2⁻¹ : ℂ)) = 1 := by
  rw [← map_ofNat 𝓛 2, ← map_mul, two_mul_C_inv two_ne_zero, map_one]

/-- **Corollary 67** (v204) for the negative halves: `Φ_{a,b} = e(B(a, b))·u_{α,β}` for the pairs
`a = a_{α,β}`; the negative half of `u_{(2k,β)}` is `−2·rule(F₂(k, ℓ))`, that of `u_{(0,β)}` is
`rule(F₄(k, ℓ))`, and for `2 ≤ r ≤ k` the function `u_{(2k+2−2r,β)}` has `Φ̂ = Φ` and negative
half `−2·[rule(B²_r(k, ℓ)) − γ̃_{r−ℓ}]`; `1 ≤ ℓ ≤ k`, `β = 2k + 1 − 2ℓ`.

Scope: the negative half is the formal series `n64_negHalf` of the coefficients of the terms with
`Q(r) < 0` of the `K₀`-series of Lemma P225 (ii), in `𝔔` with `𝔔^{−Q(a)}` taken out, in `ℂ((s))`
with `s = 𝔔` (the text's variable `𝔔²` of the cone sums is `Q = s²`); the rules are those of
`corollary63_whole` (`k = 1`: `V₀`, `−2Q⁻¹V₋₁`; `k ≥ 2`: `ruleF2`, `ruleF4`) and `theorem214_whole`
(`ruleB2`). Not formalised: the positive halves `2q^{Q(a)}F₂(k, ℓ; q²)`, `−q^{Q(a)}F₄(k, ℓ; q²)`
(Proposition 3.2 of the paper, literature; Lemma P225 (ii) gives them as `q^{Q(a)}𝒩⁺(q²)`) and that
the Maass forms of the paper are these `Φ_{a,b}` (the proof of its Theorem 1.1, literature).
[formalises: v204 Corollary 67 (negative halves)] -/
theorem n64_corollary67 :
    (∀ (k : ℕ) (α β : ℤ), Odd β → ∀ τ : ℂ, Phi k (ev k α β) (b0 k) τ =
      cexp (2 * π * I * BB k (ev k α β) (b0 k)) * Uk k (ev k α β) τ) ∧
    (𝓛 (n64_negHalf 1 2 1) = -2 * 𝓛 (uV 0) ∧
      𝓛 (n64_negHalf 1 0 1) = -2 * ((sL : ℂ⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1)) ∧
    ∀ K' ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      𝓛 (n64_negHalf (K' + 2) (2 * (K' + 2 : ℕ)) (2 * (K' + 2 : ℕ) + 1 - 2 * ℓ)) =
        -2 * ruleF2 K' ℓ ∧
      𝓛 (n64_negHalf (K' + 2) 0 (2 * (K' + 2 : ℕ) + 1 - 2 * ℓ)) = ruleF4 K' ℓ ∧
      ∀ r : ℕ, 2 ≤ r → r ≤ K' + 2 →
        (∀ τ : ℂ, 0 < τ.im →
          Ph (hypPath (K' + 2)) (ev (K' + 2) (2 * (K' + 2 : ℕ) + 2 - 2 * r)
            (2 * (K' + 2 : ℕ) + 1 - 2 * ℓ)) (b0 (K' + 2)) τ =
          Phi (K' + 2) (ev (K' + 2) (2 * (K' + 2 : ℕ) + 2 - 2 * r)
            (2 * (K' + 2 : ℕ) + 1 - 2 * ℓ)) (b0 (K' + 2)) τ) ∧
        𝓛 (n64_negHalf (K' + 2) (2 * (K' + 2 : ℕ) + 2 - 2 * r) (2 * (K' + 2 : ℕ) + 1 - 2 * ℓ)) =
          -2 * (ruleB2 K' ℓ r - 𝓛 (γt (r - ℓ))) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hC := n64_two_C
  refine ⟨fun k α β hβ τ ↦ ?_, ?_, fun K' ℓ hℓ1 hℓ ↦ ?_⟩
  · rw [← n64_Phi hβ τ, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
  · obtain ⟨c1, c2⟩ := corollary63_one (K := ℂ) h2
    rw [n64_negHalf_eq (by decide) (by decide) (by norm_num) (by norm_num),
      n64_negHalf_eq (by decide) (by decide) (by norm_num) (by norm_num), c2, c1, map_mul]
    exact ⟨by linear_combination (-𝓛 (NminusS 1 2 1)) * hC, rfl⟩
  have hβo : Odd (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ) :=
    ⟨(K' + 2 : ℕ) - ℓ, by ring⟩
  have hβ1 : 1 ≤ 2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ := by push_cast; omega
  have hβ2 : 2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ ≤ 2 * ((K' + 2 : ℕ) : ℤ) + 1 := by omega
  obtain ⟨-, hF, -⟩ := corollary63_whole (K := ℂ) h2
  obtain ⟨hF2, hF4⟩ := hF K' ℓ hℓ1 hℓ
  refine ⟨?_, ?_, fun r hr2 hr ↦ ⟨fun τ hτ ↦ n64_Phihat hβo hτ, ?_⟩⟩
  · rw [n64_negHalf_eq ⟨(K' + 2 : ℕ), by ring⟩ hβo (by omega) (by omega), hF2, map_mul]
    linear_combination (-𝓛 (NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ))
      (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) * hC
  · rw [n64_negHalf_eq (by decide) hβo le_rfl (by omega), hF4]
  · have hT := (theorem214_whole (K := ℂ) h2).2 K' ℓ r hℓ1 hℓ (by omega) (by omega)
    rw [n64_negHalf_eq ⟨(K' + 2 : ℕ) + 1 - r, by omega⟩ hβo (by omega) (by omega), hT, map_mul]
    linear_combination (-𝓛 (NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 2 - 2 * r)
      (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) * hC

end MockTheta.N64
