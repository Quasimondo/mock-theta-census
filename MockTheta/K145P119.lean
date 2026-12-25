module

public import MockTheta.K145P119b
public import MockTheta.K147M33
import Mathlib.Tactic

/-!
# v145 Lemma P119 as a whole

(a) with "power series in `Q`" (only even powers of `s`), and (b).
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.BlrRadial

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- `f ∈ K[[s]]` is a power series in `Q = s²`. -/
def kf_IsE (f : K⟦X⟧) : Prop := ∃ g : K⟦X⟧, expand 2 two_ne_zero g = f

lemma kf_IsE_add {f g : K⟦X⟧} (hf : kf_IsE f) (hg : kf_IsE g) : kf_IsE (f + g) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, map_add _ _ _⟩

lemma kf_IsE_mul {f g : K⟦X⟧} (hf : kf_IsE f) (hg : kf_IsE g) : kf_IsE (f * g) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a * b, map_mul _ _ _⟩

lemma kf_IsE_neg {f : K⟦X⟧} (hf : kf_IsE f) : kf_IsE (-f) := by
  obtain ⟨a, rfl⟩ := hf; exact ⟨-a, map_neg _ _⟩

lemma kf_IsE_C (c : K) : kf_IsE (C c : K⟦X⟧) := ⟨C c, by simp [expand_C]⟩

lemma kf_IsE_X2 (n : ℕ) : kf_IsE ((X : K⟦X⟧) ^ (2 * n)) :=
  ⟨X ^ n, by rw [map_pow, expand_X, ← pow_mul]⟩

lemma kf_IsE_of_IsZ {f : K⟦X⟧} (hf : kf_IsZ f) : kf_IsE f := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨map (Int.castRingHom K) g, by rw [kf_ψ_apply, map_expand]⟩

lemma kf_IsE_uK (h2 : (2 : K) ≠ 0) (κ : ℕ) : kf_IsE (uK κ : K⟦X⟧) := by
  have h := kf_IsE_mul (kf_IsE_C (2⁻¹ : K)) (kf_IsE_of_IsZ (kf_IsZ_two_uK h2 κ))
  rwa [← mul_assoc, mul_comm (C _), two_mul_C_inv h2, one_mul] at h

lemma kf_IsE_N11 (h2 : (2 : K) ≠ 0) : kf_IsE (Nminus 1 1 : K⟦X⟧) := by
  have hS := kf_IsE_of_IsZ (kf_IsZ_Sf (K := K) 1)
  have e : (Nminus 1 1 : K⟦X⟧) = C (2⁻¹ : K) * (1 + -bld_Sf K 1) := by
    have b1 := (corollary58_b (K := K) h2).2
    have hC := two_mul_C_inv (K := K) h2
    linear_combination C (2⁻¹ : K) * b1 - Nminus 1 1 * hC
  rw [e]
  exact kf_IsE_mul (kf_IsE_C _) (kf_IsE_add (by simpa using kf_IsE_C (1 : K)) (kf_IsE_neg hS))

/-- The values `uN n` are power series in `Q`. -/
lemma kf_IsE_uN (h2 : (2 : K) ≠ 0) (n : ℕ) : ∃ f : K⟦X⟧, kf_IsE f ∧ uN n = 𝓛 f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨_, kf_IsE_uK h2 1, rfl⟩
    | 1 => exact ⟨_, kf_IsE_uK h2 0, rfl⟩
    | 2 =>
      refine ⟨1 - uK 0 - Nminus 1 1, ?_, ?_⟩
      · simpa only [sub_eq_add_neg] using kf_IsE_add (kf_IsE_add (by simpa using kf_IsE_C (1 : K))
          (kf_IsE_neg (kf_IsE_uK h2 0))) (kf_IsE_neg (kf_IsE_N11 h2))
      · have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
        simp only [uN, uK, pow_zero, one_mul, Nat.cast_zero, zero_sub]
        rw [show ((sL : K⸨X⸩) ^ 2) ^ (-1 : ℤ) = (sL ^ 2)⁻¹ by rw [zpow_neg_one],
          show (𝓛 (-(X ^ 2 * Nminus 1 1)) : K⸨X⸩) = -(sL ^ 2 * 𝓛 (Nminus 1 1)) by
            rw [map_neg, map_mul, map_pow]; rfl]
        simp only [map_sub, map_one]
        field_simp
        ring
    | m + 3 =>
      obtain ⟨f, hfE, hf⟩ := ih (m + 2) (by omega)
      obtain ⟨g, hgE, hg⟩ := ih (m + 1) (by omega)
      refine ⟨1 - X ^ (2 * (m + 1)) * f + X ^ (2 * m) * g, ?_, ?_⟩
      · simpa only [sub_eq_add_neg] using kf_IsE_add (kf_IsE_add
          (by simpa using kf_IsE_C (1 : K)) (kf_IsE_neg (kf_IsE_mul (kf_IsE_X2 (m + 1)) hfE)))
          (kf_IsE_mul (kf_IsE_X2 m) hgE)
      · rw [uN, hf, hg, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, zpow_natCast]
        simp only [map_add, map_sub, map_one, map_mul, map_pow]
        rw [show (𝓛 X : K⸨X⸩) = sL from rfl]
        ring

/-- **Lemma P119 (a)** (v145), with "power series in `Q`": `ord u_{−κ} ≥ κ` and `u_{−κ} ∈ K[[Q]]`
for every `κ ≥ 0`, and `u_j ∈ K[[Q]]` for every `j`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0` (for the parity, through Corollary 58 (b)
of v197); `u_{−κ}` is `uK κ`, `u_j` is `uZ j`; "`ord ≥ κ`" is divisibility by `s^{2κ}`, "a power
series in `Q`" is the image of a series under `Q ↦ s²` (`kf_IsE`, `PowerSeries.expand 2`). The
text has `ℚ[[Q]]`; over `ℤ` see Observation M33 (`kf_IsZ_two_uK`, for `2u_{−κ}`).

[formalises: v145 Lemma P119 (a)] -/
theorem kf_lemmaP119_a (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, (X : K⟦X⟧) ^ (2 * κ) ∣ uK κ ∧ kf_IsE (uK κ : K⟦X⟧)) ∧
    ∀ j : ℤ, ∃ f : K⟦X⟧, kf_IsE f ∧ uZ j = 𝓛 f := by
  refine ⟨fun κ ↦ ⟨lemmaP119_a.1 κ, kf_IsE_uK h2 κ⟩, fun j ↦ ?_⟩
  by_cases hj : j ≤ 0
  · exact ⟨uK (-j).toNat, kf_IsE_uK h2 _, by simp only [uZ, hj, ↓reduceIte]⟩
  · simp only [uZ, hj, ↓reduceIte]; exact kf_IsE_uN h2 _

/-- **Lemma P119** (v145), (a) and (b).

Scope: as the parts `kf_lemmaP119_a` (`K` a field with `2 ≠ 0`) and `lemmaP119_b`, in `K((s))`,
`Q = s²`.

[formalises: v145 Lemma P119] -/
theorem lemmaP119 (h2 : (2 : K) ≠ 0) (k : ℕ) :
    type_of% (kf_lemmaP119_a (K := K) h2) ∧ ∀ L : ℕ, type_of% (lemmaP119_b (K := K) k L) :=
  ⟨kf_lemmaP119_a h2, fun L ↦ lemmaP119_b k L⟩

end MockTheta.V152
