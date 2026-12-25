module

public import MockTheta.P240.Assembly
import Mathlib.Tactic

/-!
# v210, Lemma P240

The data of `P240Data` for the polynomials `V`, `U` of `LemmaP240Data`, on the circle
`|𝗌| = R = 12043/16384`, with `ε = 1/100`, `κ = 1/2`, `η = 1/200`, `m = 0.018`, `a = 0.79`,
`b = 1.2`: the conditions on the circle and the bound near `u = 0` come from the certificates
(`MockTheta/P240`), the rest is arithmetic. Hence `Hyp240` holds for `u = uP V U`.
-/

@[expose] public section

open Complex Metric Real

namespace MockTheta.V210

open Ball Ball.P240

local notation "conj" => starRingEnd ℂ

lemma good_circle : ∀ s ∈ sphere (0 : ℂ) Rr, Good s := fun _ hs ↦
  circle_good L0_ok L1_ok L2_ok L3_ok hs

lemma altB_Vc : altB true Vc = true := by decide +kernel
lemma altB_Uc : altB true Uc = true := by decide +kernel

lemma Vf_zero : Vf 0 = ((13715081703137661861 : ℤ) : ℝ) / S := by
  obtain ⟨cs, h⟩ : ∃ cs, Vc = ⟨13715081703137661861, 0, 0⟩ :: cs := ⟨_, rfl⟩
  rw [Vf, h, List.map_cons, polyC_cons, mul_zero, add_zero]
  apply Complex.ext <;> simp [B.c]

lemma RG_lt_Rr : RG < Rr := by
  rw [RG, Real.sqrt_lt' (by norm_num [Rr])]; norm_num [Rr]

theorem p240Data : P240Data Vf Uf Rr εR κR ηR mR aR bR where
  dV := differentiable_polyC _
  dU := differentiable_polyC _
  R0 := Rr_pos
  κ0 := by norm_num [κR]
  κ1 := by norm_num [κR]
  η0 := by norm_num [ηR]
  ηε := by norm_num [ηR, κR, εR]
  mε := by norm_num [Rr, εR, mR]
  im := fun s hs ↦ (good_circle s hs).1
  start := fun s hs ↦ (good_circle s hs).2.2.2.1
  contr := fun s hs ↦ (good_circle s hs).2.2.2.2
  RG_lt := RG_lt_Rr
  reB := fun s hs ↦ (good_circle s hs).2.1
  imB := fun s hs ↦ (good_circle s hs).2.2.1
  ga := by norm_num [aR, Rr, ηR, κR]
  gb := by norm_num [bR, Rr, ηR, κR]
  gm := by norm_num [mR, Rr, ηR, κR]
  symV := fun s ↦ by simpa [Vf] using polyC_neg_conj Vc true altB_Vc s
  symU := fun s ↦ by simpa [Uf] using polyC_neg_conj Uc true altB_Uc s
  V0im := by rw [Vf_zero]; simp
  V0re := by rw [Vf_zero]; norm_num [ηR, κR, S]
  box := fun _ hw hn ↦ boxAll_spec rows_ok hw hn

/-- **Lemma P240 (b), (c)** of v210: the inverse `u(𝗌)` (`Hyp240`), certified in ball arithmetic.

[formalises: v210 Lemma P240 (b)]
[formalises: v210 Lemma P240 (c)]

Scope: there is a function `u` on the disc `|𝗌| < (2ρ_G)^{1/2}`, `ρ_G = 0.27`, that is analytic,
maps into `G = {|Re u| < 0.8, 0.005 < Im u < 1.3}`, satisfies `Φ(u(𝗌)) = A₀ − 𝗌²/2`,
`u(0) = u₀ = i·log φ`, `u′(0) > 0` and `u(−𝗌₁) = −\overline{u(𝗌₁)}`, and for every `𝗌` with
`|𝗌|²/2 ≤ ρ = 0.26`: `|𝗌|²/2 + π|u(𝗌)| > ρ` (the fields of `Hyp240`, which is what Lemma P242
uses). The proof is not that of the addendum: `u` is constructed directly as the limit of a
contraction (`LemmaP240`), whose conditions are certified in ball arithmetic on a circle
`|𝗌| = R > (2ρ_G)^{1/2}` and on the box near `u = 0` of (c). The clauses not here (the function
`𝗌` on `G` and its injectivity on a subdomain, the symmetry on the whole disc and the sign of
`Re u(𝗌)` for real `𝗌` in (b); the second sentence of (c)) are in `Z6.lemmaP240bc`
(`MockTheta/Z6P240bc.lean`); (a) is `Z6.lemmaP240a` (`MockTheta/Z6P240a.lean`); the whole lemma
is `Z6.lemmaP240_whole`. -/
theorem lemmaP240 : ∃ u : ℂ → ℂ, Hyp240 u := ⟨_, hyp240_of p240Data⟩

end MockTheta.V210
