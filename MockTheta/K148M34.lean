module

public import MockTheta.K145Misc
public import MockTheta.K154Cor29
import Mathlib.Tactic

/-!
# Observation M34 of v148: (b) and the whole observation

(a) is Theorem 144 of v149 (`observationM34_a`), (b) is Corollary 29 (a) of v154.
-/

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.KM

variable {K : Type*} [Field K]

/-- **Observation M34 (b)** (v148): `Π(z) = E(z)·(S(z) + L(sz) + L(s/z))`, where
`Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ`.

Scope: as `corollary29_a` (v154): in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`;
`Q^{−κ/2}π_κ` is `km_πs κ`, `S` is `km_S`, `L(sz)`, `L(s/z)` are `Lsz`, `Lszi`; `Π` is the value
of the `HasSum`. The form "coefficient of `z^r` in `S − Π/E` is `g_r`" is this identity divided
by `E`; the closed form of `g_r` is `kf_M34_b_coeff`; all of (b) is `kf_M34_b`. -/
theorem observationM34_b (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) :=
  corollary29_a h2

/-- `g(z) = −(L(sz) + L(s/z))` of Observation M34. -/
noncomputable def kf_g : ZR K := -(Lsz + Lszi)

/-- `g_r = −s^{|r|}γ_{|r|}`, the coefficient of `z^r` in `g`. -/
noncomputable def kf_gC (N : ℤ) : K⟦X⟧ := -(X ^ N.natAbs * γ N.natAbs)

lemma kf_hasSum_g : HasSum (fun N ↦ ι (kf_gC N) * z N) (kf_g : ZR K) := by
  change HasSum _ (-(Lsz + Lszi))
  have h1 : HasSum (fun N : ℤ ↦ ι (if 0 ≤ N then X ^ N.natAbs * γ N.natAbs else 0) * z N)
      (Lsz : ZR K) := by
    refine (Nat.cast_injective.hasSum_iff fun N hN ↦ ?_).mp ?_
    · have : ¬ 0 ≤ N := fun h ↦ hN ⟨N.toNat, show ((N.toNat : ℕ) : ℤ) = N by omega⟩
      simp [this]
    · convert hasSum_Lsz (K := K) using 1
      funext n
      simp only [Function.comp_apply, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, map_mul,
        map_pow, ι_X]
      ring
  have h2 : HasSum (fun N : ℤ ↦ ι (if N < 0 then X ^ N.natAbs * γ N.natAbs else 0) * z N)
      (Lszi : ZR K) := by
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) := fun a b h ↦ by simpa using h
    refine (hinj.hasSum_iff fun N hN ↦ ?_).mp ?_
    · by_cases h : N < 0
      · exact absurd ⟨N.natAbs, show -((N.natAbs : ℕ) : ℤ) = N by omega⟩ hN
      · simp [h]
    · convert hasSum_Lszi (K := K) using 1
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [V152.γ_zero]
      · simp only [Function.comp_apply, Left.neg_neg_iff, Nat.cast_pos, hn, ↓reduceIte,
          Int.natAbs_neg, Int.natAbs_natCast, map_mul, map_pow, ι_X]
        ring
  convert (h1.add h2).neg using 1
  funext N
  rw [← add_mul, ← map_add, ← neg_mul, ← map_neg]
  congr 2
  rcases lt_trichotomy N 0 with h | rfl | h
  · simp [kf_gC, show ¬ 0 ≤ N by omega, h]
  · simp [kf_gC, V152.γ_zero]
  · simp [kf_gC, show 0 ≤ N by omega, show ¬ N < 0 by omega]

/-- **Observation M34 (a)**, both forms: `u_{−κ} = −½·Q^{κ/2}·CT[ΘEH_κL(sz)]
= ¼·Q^{κ/2}·CT[ΘEH_κg]` with `g = −(L(sz) + L(s/z))`; the two are equal since `Θ, E, H_κ` are
symmetric under `z ↦ 1/z`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`, every `κ ≥ 0` (the text verifies
`κ ≤ 60`); `u_{−κ}` is `uK κ`, `L(sz)`, `L(s/z)` are `Lsz`, `Lszi`, `g` is `kf_g`. The first
form is Theorem 144 of v149.

[formalises: v148 Observation M34 (a)] -/
theorem kf_M34_a (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * Lsz))))) ∧
    (uK κ : K⟦X⟧) = C (4⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * kf_g)))) := by
  refine ⟨observationM34_a h2 κ, ?_⟩
  have hf : CT (Θ * (E * (H κ * Lszi)) : ZR K) = CT (Θ * (E * (H κ * Lsz))) := by
    rw [← km_CT_flip]
    simp only [map_mul, km_flip_Θ, km_flip_E, km_flip_H, km_flip_Lszi]
  have e : CT (Θ * (E * (H κ * kf_g)) : ZR K) = -2 * CT (Θ * (E * (H κ * Lsz))) := by
    rw [kf_g, show (Θ * (E * (H κ * -(Lsz + Lszi))) : ZR K) =
      -(Θ * (E * (H κ * Lsz)) + Θ * (E * (H κ * Lszi))) by ring, map_neg, map_add, hf]
    ring
  have h4 : (C (4⁻¹ : K) : K⟦X⟧) * 2 = C (2⁻¹ : K) := by
    rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul]
    congr 1
    rw [show (4 : K) = 2 * 2 by norm_num, mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  rw [observationM34_a h2 κ, e]
  linear_combination (X ^ κ * CT (Θ * (E * (H κ * Lsz))) : K⟦X⟧) * h4

/-- **Observation M34 (b)**, the coefficients: the coefficient of `z^r` and of `z^{−r}` in `g` is
`g_r = −s^rγ_r = −Σ_{j=0}^{r−1} s^{r+2j(r−1−j)}` for `r ≥ 1`, and `g₀ = 0`; `g₁ = −s`,
`g₂ = −2s²`, `g₃ = −2s³ − s⁵`, `g₄ = −2s⁴ − 2s⁸`, `g₅ = −2s⁵ − 2s¹¹ − s¹³`.

Scope: in `K[z, z⁻¹][[s]]`, `K` any field; "the coefficient of `z^N`" is `CT(g·z^{−N})`, `g_r` is
`kf_gC r`, for every `r` (the text verifies `|r| ≤ 12`). Part of (b); the identity for `Π` is
`observationM34_b`. -/
theorem kf_M34_b_coeff :
    (∀ N : ℤ, CT ((kf_g : ZR K) * z (-N)) = kf_gC N) ∧
    (∀ r : ℕ, kf_gC (K := K) r = -∑ j ∈ range r, X ^ (r + 2 * (j * (r - 1 - j))) ∧
      kf_gC (K := K) (-(r : ℤ)) = kf_gC r) ∧
    kf_gC (K := K) 0 = 0 ∧ kf_gC (K := K) 1 = -X ∧ kf_gC (K := K) 2 = -(2 * X ^ 2) ∧
    kf_gC (K := K) 3 = -(2 * X ^ 3 + X ^ 5) ∧ kf_gC (K := K) 4 = -(2 * X ^ 4 + 2 * X ^ 8) ∧
    kf_gC (K := K) 5 = -(2 * X ^ 5 + 2 * X ^ 11 + X ^ 13) := by
  refine ⟨CT_of_hasSum kf_hasSum_g, fun r ↦ ⟨?_, by simp [kf_gC]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kf_gC, Int.natAbs_natCast, γ, mul_sum, ← pow_add]
  all_goals simp [kf_gC, γ, sum_range_succ]
  all_goals ring

/-- **Observation M34 (b)** (v148): `Π(z) = E(z)·(S(z) + L(sz) + L(s/z)) = E(z)·(S(z) − g(z))`
(so the coefficient of `z^r` in `S − Π/E` is that of `g`), and the coefficients `g_r` of `g`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, every `r` (the text verifies
`|r| ≤ 12`); `Q^{−κ/2}π_κ` is `km_πs κ`, `S` is `km_S`, `g` is `kf_g`, `g_r` is `kf_gC r`, "the
coefficient of `z^N`" is `CT(·z^{−N})`; `Π` is the value of the `HasSum`. From Corollary 29 (a)
of v154.

[formalises: v148 Observation M34 (b)] -/
theorem kf_M34_b (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) ∧
    (E * (km_S + Lsz + Lszi) : ZR K) = E * (km_S - kf_g) ∧
    type_of% (kf_M34_b_coeff (K := K)) :=
  ⟨observationM34_b h2, by rw [kf_g]; ring, kf_M34_b_coeff⟩

/-- **Observation M34** (v148), (a) and (b): (a) both forms of `u_{−κ}`, with `L(sz)` and with
`g = −(L(sz) + L(s/z))`; (b) `Π(z) = E(z)·(S(z) + L(sz) + L(s/z)) = E(z)·(S(z) − g(z))`, and the
coefficients `g_r` of `g`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; (a) for every `κ` (the text
verifies `κ ≤ 60`), (b) for every `r` (the text verifies `|r| ≤ 12`); `g` is `kf_g`, `g_r` is
`kf_gC r`, "the coefficient of `z^r`" is `CT(g·z^{−r})`; `Q^{−κ/2}π_κ` is `km_πs κ`, `S` is `km_S`.

[formalises: v148 Observation M34] -/
theorem observationM34 (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * Lsz))))) ∧
      (uK κ : K⟦X⟧) = C (4⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * kf_g))))) ∧
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) ∧
    (E * (km_S + Lsz + Lszi) : ZR K) = E * (km_S - kf_g) ∧
    type_of% (kf_M34_b_coeff (K := K)) :=
  ⟨kf_M34_a h2, kf_M34_b h2⟩

end MockTheta.V152
