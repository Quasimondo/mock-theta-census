module

public import MockTheta.Theorem103
import Mathlib.Tactic

/-!
# Corollary 56 (v195) and Corollary 64 (v201)

`H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1`, and with Theorem 103 `H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭`. Here `G`, `H` are
the Rogers–Ramanujan series and `𝔭 = Σ_κ Q^κp_κ`. The limits `g_κ → G`, `h_κ → H` of the text
(Schur's polynomials) are replaced by congruences: with `G_m = G(Q^m) = Σ_n Q^{mn+n²}/(Q)_n`,
`G_m = G_{m+1} + Q^{m+1}G_{m+2}` gives `G = g_{κ+1}G_κ + Q^κg_κG_{κ+1}`, so `G ≡ g_{κ+1}` modulo
`Q^κ`, and likewise `H ≡ h_{κ+2}` modulo `Q^{κ+1}`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- `G(Q^m) = Σ_n Q^{mn+n²}/(Q)_n`; `G = G_0`, `H = G_1` are the Rogers–Ramanujan series. -/
noncomputable def Gm (m : ℕ) : K⟦X⟧ := ∑' n : ℕ, X ^ (2 * (m * n + n ^ 2)) * Pinv n

lemma hasSum_Gm (m : ℕ) :
    HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * (m * n + n ^ 2)) * Pinv n) (Gm m) :=
  (summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _).hasSum

/-- `G(x) = G(xQ) + xQ·G(xQ²)` at `x = Q^m`. -/
lemma Gm_rec (m : ℕ) : (Gm m : K⟦X⟧) = Gm (m + 1) + X ^ (2 * (m + 1)) * Gm (m + 2) := by
  have h := (hasSum_Gm (K := K) m).sub (hasSum_Gm (m + 1))
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, mul_zero, zero_add, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero, sub_self, sub_zero] at h
  have h3 := (hasSum_Gm (K := K) (m + 2)).mul_left ((X : K⟦X⟧) ^ (2 * (m + 1)))
  have e := h.unique (by
    convert h3 using 1
    funext k
    have hp := Pinv_succ_ps (K := K) k
    have e1 : (X : K⟦X⟧) ^ (2 * ((m + 1) * (k + 1) + (k + 1) ^ 2)) =
        X ^ (2 * (m * (k + 1) + (k + 1) ^ 2)) * X ^ (2 * (k + 1)) := by
      rw [← pow_add]; congr 1; ring
    have e2 : (X : K⟦X⟧) ^ (2 * (m * (k + 1) + (k + 1) ^ 2)) =
        X ^ (2 * (m + 1)) * X ^ (2 * ((m + 2) * k + k ^ 2)) := by
      rw [← pow_add]; congr 1; ring
    rw [e1, ← hp]
    linear_combination (Pinv (k + 1) * (1 - X ^ (2 * (k + 1)))) * e2)
  linear_combination e

lemma Gm_cong (m : ℕ) : (X : K⟦X⟧) ^ (2 * (m + 1)) ∣ Gm m - 1 := by
  have h := hasSum_Gm (K := K) m
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, pow_zero, Pinv_zero, one_mul] at h
  exact X_pow_dvd_of_hasSum h fun k ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _

/-- `x_{κ+2} = x_{κ+1} + Q^κx_κ` with `(g₀, g₁) = (0, 1)`. -/
noncomputable def gS : ℕ → K⟦X⟧
  | 0 => 0
  | 1 => 1
  | k + 2 => gS (k + 1) + X ^ (2 * k) * gS k

/-- The same recurrence with `(h₀, h₁) = (1, 0)`. -/
noncomputable def hS : ℕ → K⟦X⟧
  | 0 => 1
  | 1 => 0
  | k + 2 => hS (k + 1) + X ^ (2 * k) * hS k

/-- `p_{κ+2} = p_{κ+1} + Q^κp_κ + 1`, `p₀ = p₁ = 0`. -/
noncomputable def pS : ℕ → K⟦X⟧
  | 0 => 0
  | 1 => 0
  | k + 2 => pS (k + 1) + X ^ (2 * k) * pS k + 1

lemma G_eq (κ : ℕ) : (Gm 0 : K⟦X⟧) = gS (κ + 1) * Gm κ + X ^ (2 * κ) * gS κ * Gm (κ + 1) := by
  induction κ with
  | zero => simp [gS]
  | succ κ ih =>
    rw [ih, Gm_rec κ, show gS (κ + 1 + 1) = gS (κ + 1) + X ^ (2 * κ) * gS κ from rfl]
    ring

lemma H_eq (κ : ℕ) : (Gm 1 : K⟦X⟧) =
    hS (κ + 2) * Gm (κ + 1) + X ^ (2 * (κ + 1)) * hS (κ + 1) * Gm (κ + 2) := by
  induction κ with
  | zero => simp [hS]
  | succ κ ih =>
    rw [ih, Gm_rec (κ + 1),
      show hS (κ + 1 + 2) = hS (κ + 2) + X ^ (2 * (κ + 1)) * hS (κ + 1) from rfl]
    ring

lemma G_cong (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ Gm 0 - gS (κ + 1) := by
  obtain ⟨u, hu⟩ := Gm_cong (K := K) κ
  refine ⟨gS (κ + 1) * X ^ 2 * u + gS κ * Gm (κ + 1), ?_⟩
  rw [G_eq κ]
  have : (X : K⟦X⟧) ^ (2 * (κ + 1)) = X ^ (2 * κ) * X ^ 2 := by rw [← pow_add]; ring_nf
  linear_combination gS (κ + 1) * hu + gS (κ + 1) * u * this

lemma H_cong (κ : ℕ) : (X : K⟦X⟧) ^ (2 * (κ + 1)) ∣ Gm 1 - hS (κ + 2) := by
  obtain ⟨u, hu⟩ := Gm_cong (K := K) (κ + 1)
  refine ⟨hS (κ + 2) * X ^ 2 * u + hS (κ + 1) * Gm (κ + 2), ?_⟩
  rw [H_eq κ]
  have : (X : K⟦X⟧) ^ (2 * (κ + 1 + 1)) = X ^ (2 * (κ + 1)) * X ^ 2 := by
    rw [← pow_add]; ring_nf
  linear_combination hS (κ + 2) * hu + hS (κ + 2) * u * this

/-- `A′_{−κ} = g_κA′₋₁ + h_κA′₀ − 2p_κ`, from Lemma P207 (ii). -/
lemma Ap_gh (κ : ℕ) : (Ap (-(κ : ℤ)) : K⟦X⟧) = gS κ * Ap (-1) + hS κ * Ap 0 - 2 * pS κ := by
  have key : ∀ κ : ℕ, (Ap (-(κ : ℤ)) : K⟦X⟧) = gS κ * Ap (-1) + hS κ * Ap 0 - 2 * pS κ ∧
      (Ap (-((κ + 1 : ℕ) : ℤ)) : K⟦X⟧) =
        gS (κ + 1) * Ap (-1) + hS (κ + 1) * Ap 0 - 2 * pS (κ + 1) := fun κ ↦ by
    induction κ with
    | zero => exact ⟨by simp [gS, hS, pS], by simp [gS, hS, pS]⟩
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      have h := lemmaP207_ii (K := K) κ
      rw [show -(κ : ℤ) - 2 = -((κ + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show -(κ : ℤ) - 1 = -((κ + 1 : ℕ) : ℤ) by push_cast; ring, ih.2, ih.1] at h
      rw [h, show gS (κ + 1 + 1) = gS (κ + 1) + X ^ (2 * κ) * gS κ from rfl,
        show hS (κ + 1 + 1) = hS (κ + 1) + X ^ (2 * κ) * hS κ from rfl,
        show (pS (κ + 1 + 1) : K⟦X⟧) = pS (κ + 1) + X ^ (2 * κ) * pS κ + 1 by rw [pS]]
      ring
  exact (key κ).1

/-- `𝔭 = Σ_κ Q^κp_κ = Q² + 2Q³ + 3Q⁴ + …`. -/
noncomputable def frakp : K⟦X⟧ := ∑' κ : ℕ, X ^ (2 * κ) * pS κ

lemma hasSum_frakp : HasSum (fun κ : ℕ ↦ (X : K⟦X⟧) ^ (2 * κ) * pS κ) frakp :=
  (summable_of_dvd fun κ ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).hasSum

lemma pS_partial (k : ℕ) :
    (pS (k + 1) : K⟦X⟧) - k = ∑ κ ∈ range k, X ^ (2 * κ) * pS κ := by
  induction k with
  | zero => simp [pS]
  | succ k ih =>
    rw [sum_range_succ, ← ih,
      show (pS (k + 1 + 1) : K⟦X⟧) = pS (k + 1) + X ^ (2 * k) * pS k + 1 by rw [pS]]
    push_cast; ring

lemma frakp_cong (k : ℕ) : (X : K⟦X⟧) ^ (2 * k) ∣ frakp - (pS (k + 1) - (k : K⟦X⟧)) := by
  have h := (hasSum_frakp (K := K))
  rw [← hasSum_nat_add_iff' k, ← pS_partial] at h
  exact X_pow_dvd_of_hasSum h fun j ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

lemma X_pow_dvd_all {f : K⟦X⟧} (h : ∀ k : ℕ, 1 ≤ k → (X : K⟦X⟧) ^ (2 * k) ∣ f) : f = 0 := by
  ext d
  have := (PowerSeries.X_pow_dvd_iff.mp (h (d + 1) (by omega))) d (by omega)
  simpa using this

/-- **Corollary 56** (v195): `H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `G = Σ Q^{n²}/(Q)_n` (`Gm 0`), `H = Σ Q^{n²+n}/(Q)_n`
(`Gm 1`), `A′_j` as `Ap`, `𝔇 = frakD`, `𝔭 = Σ_κ Q^κp_κ` (`frakp`, `pS`). The limits of the text
(`g_κ → G`, `h_κ → H` through Schur's polynomials, and `a_κ + κ → ½ + 𝔇`) are replaced by
congruences modulo `Q^k` for every `k`: `G_m = G_{m+1} + Q^{m+1}G_{m+2}` (`Gm_rec`) instead of
Schur's polynomials, and Lemma P207 (iii) in the form with an explicit error.

[formalises: v195 Corollary 56] -/
theorem corollary56 :
    (Gm 1 * Ap 0 + Gm 0 * Ap (-1) : K⟦X⟧) = 2 * frakD + 2 * frakp - 1 := by
  rw [← sub_eq_zero]
  refine X_pow_dvd_all fun k hk ↦ ?_
  obtain ⟨u, hu⟩ := G_cong (K := K) k
  obtain ⟨v, hv⟩ := H_cong (K := K) (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show 2 * (k - 1 + 1) = 2 * k by omega] at hv
  obtain ⟨c, hc⟩ := lemmaP207_iii (K := K) k
  obtain ⟨t, ht⟩ := frakp_cong (K := K) k
  have ha := Ap_gh (K := K) (k + 1)
  refine ⟨v * Ap 0 + u * Ap (-1) - c - 2 * t, ?_⟩
  push_cast at hc ha ⊢
  linear_combination Ap 0 * hv + Ap (-1) * hu - ha - hc - 2 * ht

/-- **Corollary 64** (v201): `H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, stated times `2`; `P₁ = 𝒩⁻_{(3,1)}`,
`P₃ = 𝒩⁻_{(1,1)}` the cone sums (`Nminus`), `G`, `H`, `𝔇`, `𝔭` as in `corollary56`. From
Corollary 56 of v195 and Theorem 213 (through `theorem103`), as in v201.

[formalises: v201 Corollary 64] -/
theorem corollary64 (h2 : (2 : K) ≠ 0) :
    2 * (Gm 1 * Nminus 3 1 + Gm 0 * Nminus 1 1 : K⟦X⟧) = 1 - 2 * frakD - 2 * frakp := by
  have h1 : 2 * (Nminus 3 1 : K⟦X⟧) = -Ap 0 := by
    rw [← (lemmaP130_α (K := K) h2).2, theorem213 h2 0]; simp
  have h3 := (theorem103 (K := K) h2).2
  linear_combination Gm 1 * h1 + Gm 0 * h3 - corollary56 (K := K)

end MockTheta.ZS
