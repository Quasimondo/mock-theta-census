module

public import MockTheta.N75NKernel1
public import MockTheta.N75LCor67
import Mathlib.Tactic

/-!
# BLR Lemma 3.1 (3.1)–(3.2): the Bailey pair relative to `1`

Over a field `F` with `q ≠ 0` not a root of unity (`Lovejoy.Gen q`), for `1 ≤ ℓ ≤ k`:
`(α_n, H_n(k, ℓ; 1; q)χ_{n≠0})` is a Bailey pair relative to `1`,
`α_n = −q^{(k+1)n²−n}(1 − q^{2n})Σ_{−n≤ν<n}(−1)^ν q^{−e_ν}` (`n75_n_pair1`); hence the
hypothesis `n75_l_lemma31one k ℓ` of `N75LCor67` holds (`n75_n_lemma31one`).

Proof (Hikami–Lovejoy, *Torus knots and quantum modular forms*, Propositions 3.1, 5.2): the pair
`P₁` = Lovejoy's pair (`lovejoy_i` with one chain relative to `q`), moved to relative `1` by the
step of Agarwal–Andrews–Bressoud (`aab`), then `k − 1` chains relative to `1`; the pair `P₂` = the
dual of the stage-`(r − 1)` pair (`stageR`, `dual`), then `r − 1` chains, `r = k − ℓ`. Their
difference has `β = H_n(k, ℓ; 1; q)` for `n ≥ 1` (`n75_n_beta`) and the `α` above
(`n75_n_alpha_eq`).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N75

open MockTheta.Lovejoy MockTheta.N6

variable {F : Type*} [Field F]

/-- `α_n = −q^{(k+1)n²−n}(1 − q^{2n})Σ_{−n≤ν<n}(−1)^ν q^{−e_ν}` over a field (`n75_l_alpha1`). -/
def n75_n_alpha1 (q : F) (k ℓ n : ℕ) : F :=
  -(q ^ ((k + 1) * n ^ 2 - n)) * (1 - q ^ (2 * n)) *
    ∑ ν ∈ Ico (-(n : ℤ)) n, (-1 : F) ^ ν * q ^ (-V105.eν k ℓ ν)

lemma n75_n_gP (q : F) (k ℓ : ℕ) (hℓ : ℓ ≤ k) (ν : ℤ) :
    gP q (PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ)) (-(2 * ((k - ℓ : ℕ) : ℤ) + 1))) ν =
      (-1 : F) ^ ν * q ^ (-V105.eν k ℓ ν) := by
  rw [gP]
  congr 2
  have h1 := V105.two_eν k ℓ ν
  have h2 := two_PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * ℓ)) (-(2 * ((k - ℓ : ℕ) : ℤ) + 1)) ν
    ⟨-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + ℓ), by ring⟩
  push_cast [hℓ] at h2 ⊢
  linarith

lemma n75_n_pw {q : F} (hq0 : q ≠ 0) (a : ℕ) (b c : ℤ) (h : (a : ℤ) + b = c) :
    q ^ a * q ^ b = q ^ c := by
  rw [← zpow_natCast, ← zpow_add₀ hq0, h]

lemma n75_n_negsign (x : ℕ) : (-1 : F) ^ (-(x : ℤ)) = (-1) ^ (x : ℤ) := by
  rw [zpow_neg, ← inv_zpow, inv_neg_one]

/-- The two-term part of `α`: the dual of the stage-`(r − 1)` pair after `r − 1` chains. -/
lemma n75_n_two {q : F} (hq0 : q ≠ 0) (k ℓ : ℕ) (hℓ : ℓ ≤ k) (m : ℕ) :
    (1 ^ (m + 1) * q ^ (m + 1) ^ 2) ^ (k - ℓ - 1) * (q ^ (m + 1) ^ 2 *
      αsym (gP q⁻¹ (PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1))) (m + 1)) =
    q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m)) * (q ^ (2 * (m + 1)) *
      ((-1 : F) ^ ((m + 1 : ℕ) : ℤ) * q ^ (-V105.eν k ℓ ((m + 1 : ℕ) : ℤ))) +
      (-1 : F) ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (-V105.eν k ℓ (-((m + 1 : ℕ) : ℤ)))) := by
  have hP := fun ν ↦ two_PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) ν
    ⟨2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1, by ring⟩
  have he := V105.two_eν k ℓ
  simp only [αsym, Nat.add_one_ne_zero, ite_false, gP, one_pow, one_mul,
    n75_n_negsign, inv_zpow']
  have hA : (q ^ (m + 1) ^ 2) ^ (k - ℓ - 1) * q ^ (m + 1) ^ 2 =
      q ^ ((k - ℓ - 1 + 1) * (m + 1) ^ 2) := by ring
  have hB : q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m)) * q ^ (2 * (m + 1)) =
      q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m) + 2 * (m + 1)) := by ring
  have hP1 := hP ((m + 1 : ℕ) : ℤ)
  have hP2 := hP (-((m + 1 : ℕ) : ℤ))
  have he1 := he ((m + 1 : ℕ) : ℤ)
  have he2 := he (-((m + 1 : ℕ) : ℤ))
  push_cast at hP1 hP2 he1 he2
  rcases Nat.eq_zero_or_pos (k - ℓ) with h0 | h0
  · have hc : ((k - ℓ - 1 : ℕ) : ℤ) = 0 := by omega
    have hk : (k : ℤ) - ℓ = 0 := by omega
    rw [hc] at hP1 hP2
    rw [hk] at he1 he2
    simp only [mul_zero, zero_add, one_mul] at hP1 hP2 he1 he2
    have e1 : q ^ ((k - ℓ - 1 + 1) * (m + 1) ^ 2) *
        q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1)
          ((m + 1 : ℕ) : ℤ)) =
        q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m)) * q ^ (-V105.eν k ℓ (-((m + 1 : ℕ) : ℤ))) := by
      rw [n75_n_pw hq0 _ _ _ rfl, n75_n_pw hq0 _ _ _ rfl]
      congr 1
      rw [show k - ℓ - 1 + 1 = 1 by omega, hc]
      push_cast
      linarith
    have e2 : q ^ ((k - ℓ - 1 + 1) * (m + 1) ^ 2) *
        q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1)
          (-((m + 1 : ℕ) : ℤ))) =
        q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m) + 2 * (m + 1)) *
          q ^ (-V105.eν k ℓ ((m + 1 : ℕ) : ℤ)) := by
      rw [n75_n_pw hq0 _ _ _ rfl, n75_n_pw hq0 _ _ _ rfl]
      congr 1
      rw [show k - ℓ - 1 + 1 = 1 by omega, hc]
      push_cast
      linarith
    linear_combination (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * e1 + (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * e2 +
      (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * (q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1)
        (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) ((m + 1 : ℕ) : ℤ)) + q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ)
          + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)))) * hA -
      (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * q ^ (-V105.eν k ℓ ((m + 1 : ℕ) : ℤ)) * hB
  · have hc : ((k - ℓ - 1 : ℕ) : ℤ) = k - ℓ - 1 := by omega
    rw [hc] at hP1 hP2
    have e1 : q ^ ((k - ℓ - 1 + 1) * (m + 1) ^ 2) *
        q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1)
          ((m + 1 : ℕ) : ℤ)) =
        q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m) + 2 * (m + 1)) *
          q ^ (-V105.eν k ℓ ((m + 1 : ℕ) : ℤ)) := by
      rw [n75_n_pw hq0 _ _ _ rfl, n75_n_pw hq0 _ _ _ rfl]
      congr 1
      rw [hc]
      push_cast
      rw [hc]
      linarith
    have e2 : q ^ ((k - ℓ - 1 + 1) * (m + 1) ^ 2) *
        q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1)
          (-((m + 1 : ℕ) : ℤ))) =
        q ^ (k * (m + 1) ^ 2 + (m ^ 2 + m)) * q ^ (-V105.eν k ℓ (-((m + 1 : ℕ) : ℤ))) := by
      rw [n75_n_pw hq0 _ _ _ rfl, n75_n_pw hq0 _ _ _ rfl]
      congr 1
      rw [hc]
      push_cast
      rw [hc]
      linarith
    linear_combination (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * e1 + (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * e2 +
      (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * (q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1)
        (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) ((m + 1 : ℕ) : ℤ)) + q ^ (-PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ)
          + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ)))) * hA -
      (-1 : F) ^ ((m + 1 : ℕ) : ℤ) * q ^ (-V105.eν k ℓ ((m + 1 : ℕ) : ℤ)) * hB

lemma n75_n_alpha_eq {q : F} (hq : Gen q) (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℕ) :
    (1 ^ r * q ^ r ^ 2) ^ (k - 1) * aabα q (fun n ↦ (q ^ n * q ^ n ^ 2) ^ 1 *
      (q ^ n ^ 2 * (1 - q ^ (2 * n + 1)) / (1 - q) *
        ∑ ν ∈ Icc (-(n : ℤ)) n, gP q (PQ (-(2 * ((k - ℓ : ℕ) : ℤ) + 1 + 2 * (ℓ : ℤ)))
          (-(2 * ((k - ℓ : ℕ) : ℤ) + 1))) ν)) r -
    (1 ^ r * q ^ r ^ 2) ^ (k - ℓ - 1) * (q ^ r ^ 2 *
      αsym (gP q⁻¹ (PQ (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1) (2 * ((k - ℓ - 1 : ℕ) : ℤ) + 1))) r) =
    n75_n_alpha1 q k ℓ r := by
  have hq0 := hq.ne_zero
  have hq1 : (1 : F) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hq.2 1 le_rfl).symm)
  have hne : ∀ j : ℕ, (1 : F) - q ^ (j + 1) ≠ 0 := fun j ↦
    sub_ne_zero.mpr (hq.2 _ (by omega)).symm
  simp_rw [n75_n_gP q k ℓ hℓ]
  rcases r with _ | m
  · simp [aabα, αsym, gP, PQ_zero, n75_n_alpha1, div_self hq1, V105.eν]
  · rw [n75_n_two hq0 k ℓ hℓ m]
    simp only [aabα]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set g : ℤ → F := fun ν ↦ (-1 : F) ^ ν * q ^ (-V105.eν (k' + 1) ℓ ν) with hg
    have hS1 : ∑ ν ∈ Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), g ν =
        ∑ ν ∈ Ico (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), g ν + g ((m + 1 : ℕ) : ℤ) := by
      rw [← Finset.insert_right_Ico (by omega), sum_insert (by simp), add_comm]
    have hS0 : ∑ ν ∈ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ), g ν =
        ∑ ν ∈ Ico (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), g ν - g (-((m + 1 : ℕ) : ℤ)) := by
      have : Ico (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)) := by
        ext x; simp only [mem_Ico, mem_insert, mem_Icc]; push_cast; omega
      rw [this, sum_insert (by simp)]
      ring
    rw [hS1, hS0, n75_n_alpha1, show (k' + 1 + 1) * (m + 1) ^ 2 - (m + 1) =
      (k' + 1) * (m + 1) ^ 2 + (m ^ 2 + m) from Nat.sub_eq_of_eq_add (by ring),
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show k' + 1 - 1 = k' by omega]
    generalize ∑ ν ∈ Ico (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), g ν = T
    have h3 := hne (2 * m + 2)
    have h4 := hne (2 * m)
    rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring] at h3
    field_simp
    ring

/-- **Lemma 3.1 (3.1)–(3.2) of Bringmann–Lovejoy–Rolen**: for `1 ≤ ℓ ≤ k` and `n ≥ 1`,
`H_n(k, ℓ; 1; q) = Σ_{r≤n} α_r/((q)_{n−r}(q)_{n+r})`, `α` as in `n75_n_alpha1`, over any field in
which `q ≠ 0` is not a root of unity (with `β₀ = 0`, `α₀ = 0` this is a Bailey pair relative to
`1`). -/
theorem n75_n_pair1 {q : F} (hq : Gen q) (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (n : ℕ)
    (hn : 1 ≤ n) :
    n6_t278_H q k ℓ 1 n =
      ∑ r ∈ range (n + 1), n75_n_alpha1 q k ℓ r / ((q; q)_(n - r) * (q; q)_(n + r)) := by
  have hP1 := chain_iter hq (one_mul_poch_ne hq) _ _ (aab hq _ _ (lovejoy_i hq (k - ℓ) ℓ 1))
    (k - 1)
  have hP2 := chain_iter hq (one_mul_poch_ne hq) _ _ (dual hq _ _ (stageR hq.inv (k - ℓ - 1)))
    (k - ℓ - 1)
  rw [isBaileyPair_iff hq (one_mul_poch_ne hq)] at hP1 hP2
  rw [n75_n_beta hq k ℓ h1 h2 n hn, hP1 n, hP2 n, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sub_div, one_mul, n75_n_alpha_eq hq k ℓ h1 h2 r]

/-- **Lemma 3.1 (3.1)–(3.2) of Bringmann–Lovejoy–Rolen for `0 < |q| < 1`**: the hypothesis
`n75_l_lemma31one k ℓ` of `N75LCor67` holds for `1 ≤ ℓ ≤ k`. -/
theorem n75_n_lemma31one (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : n75_l_lemma31one k ℓ := by
  intro q hq0 hq n hn
  have hg : Gen q := ⟨hq0, fun j hj h ↦ by
    have h' := congrArg norm h
    rw [norm_pow, norm_one] at h'
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne h'⟩
  exact n75_n_pair1 hg k ℓ h1 h2 n hn

end MockTheta.N75
