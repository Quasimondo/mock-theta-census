module

public import MockTheta.N77FM106G
import Mathlib.Tactic

/-!
# v261 Observation M106: the models `𝔽_ℓ[s]/(s² − n)` and `𝔽_ℓ[s]/(s³ − m₁s − m₀)`

Elements are pairs (triples) of integers reduced modulo `ℓ`; `ev` sends them to `a + bs (+ cs²)`
in any commutative ring with `ℓ = 0` and `s² = n` (`s³ = m₀ + m₁s`). With a field of
characteristic `ℓ` containing such an `s` (a quotient of `AdjoinRoot` by a maximal ideal) the
check of `N77FM106G` refutes `n1_Cert r ℓ` (`n77_f106_notCert2`, `n77_f106_notCert3`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace MockTheta.N77

open MockTheta.N1

/-- `𝔽_ℓ[s]/(s² − n)`. -/
def n77_f106_M2 (ℓ : ℕ) (n : ℤ) : N77F106Ops (ℤ × ℤ) where
  add a b := ((a.1 + b.1) % ℓ, (a.2 + b.2) % ℓ)
  sub a b := ((a.1 - b.1) % ℓ, (a.2 - b.2) % ℓ)
  mul a b := ((a.1 * b.1 + n * (a.2 * b.2)) % ℓ, (a.1 * b.2 + a.2 * b.1) % ℓ)
  one := (1, 0)
  zero := (0, 0)

/-- `𝔽_ℓ[s]/(s³ − m₁s − m₀)`. -/
def n77_f106_M3 (ℓ : ℕ) (m0 m1 : ℤ) : N77F106Ops (ℤ × ℤ × ℤ) where
  add a b := ((a.1 + b.1) % ℓ, (a.2.1 + b.2.1) % ℓ, (a.2.2 + b.2.2) % ℓ)
  sub a b := ((a.1 - b.1) % ℓ, (a.2.1 - b.2.1) % ℓ, (a.2.2 - b.2.2) % ℓ)
  mul a b :=
    let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
    let c4 := a.2.2 * b.2.2
    ((a.1 * b.1 + m0 * c3) % ℓ, (a.1 * b.2.1 + a.2.1 * b.1 + m1 * c3 + m0 * c4) % ℓ,
      (a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 + m1 * c4) % ℓ)
  one := (1, 0, 0)
  zero := (0, 0, 0)

section Sound

variable {R : Type} [CommRing R] {ℓ : ℕ}

lemma n77_f106_cast_mod (hℓ : (ℓ : R) = 0) (z : ℤ) : (((z % ℓ : ℤ)) : R) = z := by
  rw [Int.emod_def]; push_cast; rw [hℓ]; ring

lemma n77_f106_M2_sound (hℓ : (ℓ : R) = 0) {n : ℤ} {s : R} (hs : s ^ 2 = n) :
    N77F106Sound (n77_f106_M2 ℓ n) (fun a : ℤ × ℤ ↦ (a.1 : R) + a.2 * s) where
  add a b := by simp only [n77_f106_M2, n77_f106_cast_mod hℓ]; push_cast; ring
  sub a b := by simp only [n77_f106_M2, n77_f106_cast_mod hℓ]; push_cast; ring
  mul a b := by
    simp only [n77_f106_M2, n77_f106_cast_mod hℓ]; push_cast
    linear_combination (-(a.2 : R) * b.2) * hs
  one := by simp [n77_f106_M2]
  zero := by simp [n77_f106_M2]

lemma n77_f106_M3_sound (hℓ : (ℓ : R) = 0) {m0 m1 : ℤ} {s : R} (hs : s ^ 3 = m0 + m1 * s) :
    N77F106Sound (n77_f106_M3 ℓ m0 m1)
      (fun a : ℤ × ℤ × ℤ ↦ (a.1 : R) + a.2.1 * s + a.2.2 * s ^ 2) where
  add a b := by simp only [n77_f106_M3, n77_f106_cast_mod hℓ]; push_cast; ring
  sub a b := by simp only [n77_f106_M3, n77_f106_cast_mod hℓ]; push_cast; ring
  mul a b := by
    simp only [n77_f106_M3, n77_f106_cast_mod hℓ]; push_cast
    linear_combination (-((a.2.1 : R) * b.2.2 + a.2.2 * b.2.1) - (a.2.2 : R) * b.2.2 * s) * hs
  one := by simp [n77_f106_M3]
  zero := by simp [n77_f106_M3]

end Sound

/-- A field of characteristic `ℓ` with a root of a monic polynomial `g` of positive degree. -/
lemma n77_f106_field {ℓ : ℕ} (hℓ : ℓ.Prime) (g : (ZMod ℓ)[X]) (hg : g.degree ≠ 0) :
    ∃ (K : Type) (_ : Field K) (f : ZMod ℓ →+* K) (s : K), g.eval₂ f s = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g hg
  obtain ⟨𝔫, h𝔫⟩ := Ideal.exists_maximal (AdjoinRoot g)
  let : Field (AdjoinRoot g ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  refine ⟨AdjoinRoot g ⧸ 𝔫, inferInstance, (Ideal.Quotient.mk 𝔫).comp (AdjoinRoot.of g),
    Ideal.Quotient.mk 𝔫 (AdjoinRoot.root g), ?_⟩
  rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

/-- Refutation with the model `𝔽_ℓ[s]/(s² − n)`. -/
theorem n77_f106_notCert2 {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : 0 < r) {n : ℤ} {x u t : ℤ × ℤ}
    {ws : List (ℕ × (ℤ × ℤ))} (hws : ∀ q, q.Prime → q ∣ r → q ∈ ws.map Prod.fst)
    (hc : n77_f106_chk (n77_f106_M2 ℓ n) r x u t ws = true) : ¬ n1_Cert r ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hdeg : (X ^ 2 - C (n : ZMod ℓ)).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num)]; norm_num
  obtain ⟨K, _, f, s, hs⟩ := n77_f106_field hℓ _ hdeg
  have hℓ0 : (ℓ : K) = 0 := by rw [← map_natCast f, ZMod.natCast_self, map_zero]
  have hs2 : s ^ 2 = n := by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at hs
    simp only [map_intCast] at hs
    exact sub_eq_zero.1 hs
  exact n77_f106_notCert_of_field hℓ0 hr (n77_f106_M2_sound hℓ0 hs2) hws hc

/-- Refutation with the model `𝔽_ℓ[s]/(s³ − m₁s − m₀)`. -/
theorem n77_f106_notCert3 {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : 0 < r) {m0 m1 : ℤ} {x u t : ℤ × ℤ × ℤ}
    {ws : List (ℕ × (ℤ × ℤ × ℤ))} (hws : ∀ q, q.Prime → q ∣ r → q ∈ ws.map Prod.fst)
    (hc : n77_f106_chk (n77_f106_M3 ℓ m0 m1) r x u t ws = true) : ¬ n1_Cert r ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hdeg : (X ^ 3 - C (m1 : ZMod ℓ) * X - C (m0 : ZMod ℓ)).degree ≠ 0 := by
    have : (X ^ 3 - C (m1 : ZMod ℓ) * X - C (m0 : ZMod ℓ)).natDegree = 3 := by
      compute_degree!
    intro h
    rw [natDegree_eq_of_degree_eq_some h] at this
    exact absurd this (by norm_num)
  obtain ⟨K, _, f, s, hs⟩ := n77_f106_field hℓ _ hdeg
  have hℓ0 : (ℓ : K) = 0 := by rw [← map_natCast f, ZMod.natCast_self, map_zero]
  have hs3 : s ^ 3 = m0 + m1 * s := by
    simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C] at hs
    simp only [map_intCast] at hs
    linear_combination hs
  exact n77_f106_notCert_of_field hℓ0 hr (n77_f106_M3_sound hℓ0 hs3) hws hc

end MockTheta.N77
