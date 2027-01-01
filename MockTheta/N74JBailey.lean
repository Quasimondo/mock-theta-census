module

public import MockTheta.N74IM19X
public import QSeries.Identities.QGauss
import Mathlib.Tactic

/-!
# Bailey's lemma in the base `Q = p²` with `ρ₁ = −p` (`a = 1`) and `ρ₁ = −Q` (`a = Q`)

In `K⸨X⸩` (`K` any field) with `p = X` (`pp`) and `Q = p²`, `ρ₂ → ∞`:

* `n74_j_transferA`: if `β_n = Σ_{r≤n} α_r/((Q; Q)_{n−r}(Q; Q)_{n+r})` (a pair relative to `1`)
  and `v(α_r) ≤ 1`, then `Σ_n (−p; Q)_n p^{n²}β_n = ((−p; Q)_∞/(Q; Q)_∞)Σ_r p^{r²}α_r`;
* `n74_j_transferP`: if `β_n = Σ_{r≤n} α_r/((Q; Q)_{n−r}(Q²; Q)_{n+r})` (relative to `Q`) and
  `v(α_r) ≤ 1`, then
  `Σ_n (−Q; Q)_n Q^{n(n+1)/2}β_n = (1 − Q)((−Q; Q)_∞/(Q; Q)_∞)Σ_r Q^{r(r+1)/2}α_r`.

Both from the interchange `V105.transfer` and the `q`-Gauss sum at `b → ∞`
(`QSeries.Identities.hasSum_qGauss_limit`) with `A = B = −pQ^r`, resp. `A = B = −Q^{r+1}`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

lemma n74_j_vQ1 : Valued.v ((pp : K⸨X⸩) ^ 2) ≤ 1 := n74_i_vQ.le

lemma n74_j_tn {a : K⸨X⸩} (ha : Valued.v a < 1) : IsTopologicallyNilpotent a :=
  isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one ha)

lemma n74_j_inf_ne {a : K⸨X⸩} (ha : Valued.v a < 1) : (a; (pp : K⸨X⸩) ^ 2)_∞ ≠ 0 :=
  (isUnit_qPochhammerInf (n74_j_tn ha) (n74_j_tn n74_i_vQ)).ne_zero

lemma n74_j_v_lt {a : K⸨X⸩} (k : ℕ) (hk : 1 ≤ k) (ha : Valued.v a ≤ 1) :
    Valued.v (-(a * (pp : K⸨X⸩) ^ k)) < 1 := by
  rw [Valuation.map_neg, map_mul, v_pp_pow]
  calc Valued.v a * exp (-(k : ℤ)) ≤ 1 * exp (-(k : ℤ)) := by gcongr
    _ < 1 := by rw [one_mul, ← exp_zero, exp_lt_exp]; omega

lemma n74_j_two_choose (s : ℕ) : 2 * s.choose 2 + s = s ^ 2 := by
  rcases s with _ | t
  · simp
  · have := n74_i_ch2 t
    nlinarith

lemma n74_j_vpow (k : ℕ) : Valued.v ((pp : K⸨X⸩) ^ k) ≤ 1 := by
  rw [v_pp_pow, ← exp_zero, exp_le_exp]; omega

/-- The `γ`-identity for `a = 1`, `ρ₁ = −p`: `Σ_s (−p; Q)_{r+s}p^{(r+s)²}/((Q; Q)_s(Q; Q)_{2r+s})
= p^{r²}(−p; Q)_∞/(Q; Q)_∞`. -/
lemma n74_j_gammaA (r : ℕ) :
    HasSum (fun s ↦ (-(pp : K⸨X⸩); pp ^ 2)_(r + s) * (pp : K⸨X⸩) ^ ((r + s) ^ 2) *
        (1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_s) * (1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * r + s)))
      ((pp : K⸨X⸩) ^ (r ^ 2) * ((-(pp : K⸨X⸩); pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞)) := by
  have hA1 : (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ r = pp ^ (2 * r + 1) := by ring
  have hvA : Valued.v (-((pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ r)) ≤ 1 := by
    rw [Valuation.map_neg, hA1]; exact n74_j_vpow _
  have hAA : -((pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ r) * -((pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ r) =
      (pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ (2 * r) := by ring
  have hvAA : Valued.v (-((pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ r) *
      -((pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ r)) < 1 := by
    rw [hAA, ← pow_mul, ← pow_add, v_pp_pow, ← exp_zero, exp_lt_exp]; omega
  have hG := (hasSum_qGauss_limit n74_i_vQ hvA hvA hvAA).mul_left
    ((pp : K⸨X⸩) ^ (r ^ 2) * (-(pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_r /
      ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * r))
  rw [hAA] at hG hvAA
  have hQr : ∀ k, (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_k) ≠ 0 := n74_i_PQ_ne
  have hne := n74_j_inf_ne hvAA
  set Q : K⸨X⸩ := (pp : K⸨X⸩) ^ 2 with hQ
  set A : K⸨X⸩ := -((pp : K⸨X⸩) * Q ^ r) with hA
  have h1 : (-(pp : K⸨X⸩); Q)_∞ = (-(pp : K⸨X⸩); Q)_r * (A; Q)_∞ := by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf r (n74_j_tn n74_i_vQ), hA, neg_mul]
  have h2 : (Q; Q)_∞ = (Q; Q)_(2 * r) * (Q * Q ^ (2 * r); Q)_∞ :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf _ (n74_j_tn n74_i_vQ)
  convert hG using 1
  · funext s
    have e1 : (-(pp : K⸨X⸩); Q)_(r + s) = (-(pp : K⸨X⸩); Q)_r * (A; Q)_s := by
      rw [qPochhammer_add', hA, neg_mul]
    have e2 : (Q; Q)_(2 * r + s) = (Q; Q)_(2 * r) * (Q * Q ^ (2 * r); Q)_s := qPochhammer_add' _ _
    have e3 : (pp : K⸨X⸩) ^ ((r + s) ^ 2) =
        (pp : K⸨X⸩) ^ (r ^ 2) * (Q ^ s.choose 2 * ((pp : K⸨X⸩) * Q ^ r) ^ s) := by
      rw [hQ, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := n74_j_two_choose s
      nlinarith
    have e4 : (-1 : K⸨X⸩) ^ s * A ^ s = ((pp : K⸨X⸩) * Q ^ r) ^ s := by
      rw [hA, neg_pow ((pp : K⸨X⸩) * Q ^ r), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
    have h3 := hQr s
    have h4 : (Q * Q ^ (2 * r); Q)_s ≠ 0 := fun h ↦ hQr (2 * r + s) (by rw [e2, h, mul_zero])
    rw [e1, e2, e3, show (A; Q)_s * (-1) ^ s * Q ^ s.choose 2 * A ^ s =
      (A; Q)_s * Q ^ s.choose 2 * ((-1) ^ s * A ^ s) by ring, e4]
    have := hQr (2 * r)
    field_simp
  · rw [h1, h2]
    have := hQr (2 * r)
    field_simp

/-- The `γ`-identity for `a = Q`, `ρ₁ = −Q`: `Σ_s (−Q; Q)_{r+s}Q^{C(r+s+1,2)}(1 − Q)/((Q; Q)_s
(Q; Q)_{2r+s+1}) = (1 − Q)Q^{C(r+1,2)}(−Q; Q)_∞/(Q; Q)_∞`. -/
lemma n74_j_gammaP (r : ℕ) :
    HasSum (fun s ↦ (-(pp : K⸨X⸩) ^ 2; pp ^ 2)_(r + s) *
        ((pp : K⸨X⸩) ^ 2) ^ ((r + s + 1).choose 2) * (1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_s) *
          ((1 - (pp : K⸨X⸩) ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * r + s + 1)))
      ((1 - (pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
        ((-(pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞)) := by
  have hA1 : (pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ r = pp ^ (2 * r + 2) := by ring
  have hvA : Valued.v (-((pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ r)) ≤ 1 := by
    rw [Valuation.map_neg, hA1]; exact n74_j_vpow _
  have hAA : -((pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ r) *
      -((pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ r) =
      (pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ (2 * r + 1) := by ring
  have hvAA : Valued.v (-((pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ r) *
      -((pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ r)) < 1 := by
    rw [hAA, ← pow_mul, ← pow_add, v_pp_pow, ← exp_zero, exp_lt_exp]; omega
  have hG := (hasSum_qGauss_limit n74_i_vQ hvA hvA hvAA).mul_left
    ((1 - (pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
      (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_r / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * r + 1))
  rw [hAA] at hG hvAA
  have hQr : ∀ k, (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_k) ≠ 0 := n74_i_PQ_ne
  have hne := n74_j_inf_ne hvAA
  set Q : K⸨X⸩ := (pp : K⸨X⸩) ^ 2 with hQ
  set A : K⸨X⸩ := -(Q * Q ^ r) with hA
  have h1 : (-Q; Q)_∞ = (-Q; Q)_r * (A; Q)_∞ := by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf r (n74_j_tn n74_i_vQ), hA, neg_mul]
  have h2 : (Q; Q)_∞ = (Q; Q)_(2 * r + 1) * (Q * Q ^ (2 * r + 1); Q)_∞ :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf _ (n74_j_tn n74_i_vQ)
  convert hG using 1
  · funext s
    have e1 : (-Q; Q)_(r + s) = (-Q; Q)_r * (A; Q)_s := by rw [qPochhammer_add', hA, neg_mul]
    have e2 : (Q; Q)_(2 * r + s + 1) = (Q; Q)_(2 * r + 1) * (Q * Q ^ (2 * r + 1); Q)_s := by
      rw [show 2 * r + s + 1 = 2 * r + 1 + s by ring]; exact qPochhammer_add' _ _
    have e3 : Q ^ ((r + s + 1).choose 2) = Q ^ ((r + 1).choose 2) * (Q ^ s.choose 2 *
        (Q * Q ^ r) ^ s) := by
      rw [show r + s + 1 = (r + 1) + s by ring, QSeries.Identities.choose_two_add, pow_add,
        pow_add, ← pow_succ', ← pow_mul]
      ring
    have e4 : (-1 : K⸨X⸩) ^ s * A ^ s = (Q * Q ^ r) ^ s := by
      rw [hA, neg_pow (Q * Q ^ r), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_mul]
    have h3 := hQr s
    have h4 : (Q * Q ^ (2 * r + 1); Q)_s ≠ 0 := fun h ↦
      hQr (2 * r + s + 1) (by rw [e2, h, mul_zero])
    rw [e1, e2, e3, show (A; Q)_s * (-1) ^ s * Q ^ s.choose 2 * A ^ s =
      (A; Q)_s * Q ^ s.choose 2 * ((-1) ^ s * A ^ s) by ring, e4]
    have := hQr (2 * r + 1)
    field_simp
  · rw [h1, h2]
    have := hQr (2 * r + 1)
    field_simp

/-- **Bailey's lemma relative to `a = 1` in the base `Q = p²`, `ρ₁ = −p`, `ρ₂ → ∞`.** -/
theorem n74_j_transferA {α β : ℕ → K⸨X⸩}
    (hβ : ∀ n, ∑ r ∈ range (n + 1), α r * (1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(n - r)) *
      (1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(n + r)) = β n)
    (hα : ∀ r, Valued.v (α r) ≤ 1) :
    ∃ S, HasSum (fun n ↦ (-(pp : K⸨X⸩); pp ^ 2)_n * (pp : K⸨X⸩) ^ (n ^ 2) * β n) S ∧
      HasSum (fun r ↦ α r * ((pp : K⸨X⸩) ^ (r ^ 2) *
        ((-(pp : K⸨X⸩); pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞))) S := by
  have hδ : ∀ n : ℕ, Valued.v ((-(pp : K⸨X⸩); pp ^ 2)_n * (pp : K⸨X⸩) ^ (n ^ 2)) ≤
      exp (-((n ^ 2 : ℕ) : ℤ)) := fun n ↦ by
    rw [map_mul, v_pp_pow]
    calc _ ≤ 1 * exp (-((n ^ 2 : ℕ) : ℤ)) := by
          gcongr
          exact valuation_qPochhammer_le (by
            rw [Valuation.map_neg]; simpa using n74_j_vpow (K := K) 1) n74_j_vQ1 n
      _ = _ := one_mul _
  obtain ⟨S, h1, h2⟩ := V105.transfer (α := α)
    (δ := fun n ↦ (-(pp : K⸨X⸩); pp ^ 2)_n * (pp : K⸨X⸩) ^ (n ^ 2))
    (u := fun s ↦ 1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_s)
    (w := fun m ↦ 1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m)
    (γ := fun r ↦ (pp : K⸨X⸩) ^ (r ^ 2) *
      ((-(pp : K⸨X⸩); pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞))
    (fun s ↦ by rw [map_div₀, map_one, n74_i_vPQ, div_one])
    (fun m ↦ by rw [map_div₀, map_one, n74_i_vPQ, div_one])
    0 0 (fun n ↦ ((n ^ 2 : ℕ) : ℤ)) (fun r ↦ by simpa using hα r) hδ
    (fun n ↦ by push_cast; nlinarith)
    (fun r _ ↦ by
      convert n74_j_gammaA (K := K) r using 1)
  exact ⟨S, h1.congr_fun fun n ↦ by rw [← hβ n], h2⟩

/-- **Bailey's lemma relative to `a = Q` in the base `Q = p²`, `ρ₁ = −Q`, `ρ₂ → ∞`.** -/
theorem n74_j_transferP {α β : ℕ → K⸨X⸩}
    (hβ : ∀ n, ∑ r ∈ range (n + 1), α r * (1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(n - r)) *
      ((1 - (pp : K⸨X⸩) ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(n + r + 1)) = β n)
    (hα : ∀ r, Valued.v (α r) ≤ 1) :
    ∃ S, HasSum (fun n ↦ (-(pp : K⸨X⸩) ^ 2; pp ^ 2)_n *
        ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2) * β n) S ∧
      HasSum (fun r ↦ α r * ((1 - (pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
        ((-(pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞))) S := by
  have hδ : ∀ n : ℕ, Valued.v ((-(pp : K⸨X⸩) ^ 2; pp ^ 2)_n *
      ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2)) ≤ exp (-(n : ℤ)) := fun n ↦ by
    rw [map_mul, ← pow_mul, v_pp_pow]
    have hc := n74_i_ch2 n
    calc _ ≤ 1 * exp (-((2 * (n + 1).choose 2 : ℕ) : ℤ)) := by
          gcongr
          exact valuation_qPochhammer_le (by rw [Valuation.map_neg]; exact n74_j_vQ1) n74_j_vQ1 n
      _ ≤ _ := by
          rw [one_mul, exp_le_exp, hc]; push_cast; nlinarith
  obtain ⟨S, h1, h2⟩ := V105.transfer (α := α)
    (δ := fun n ↦ (-(pp : K⸨X⸩) ^ 2; pp ^ 2)_n * ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2))
    (u := fun s ↦ 1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_s)
    (w := fun m ↦ (1 - (pp : K⸨X⸩) ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(m + 1))
    (γ := fun r ↦ (1 - (pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
        ((-(pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞))
    (fun s ↦ by rw [map_div₀, map_one, n74_i_vPQ, div_one])
    (fun m ↦ by rw [map_div₀, n74_i_v1Q, n74_i_vPQ, div_one])
    0 0 (fun n ↦ (n : ℤ)) (fun r ↦ by simpa using hα r) hδ (fun n ↦ by simp)
    (fun r _ ↦ by
      convert n74_j_gammaP (K := K) r using 1)
  exact ⟨S, h1.congr_fun fun n ↦ by rw [← hβ n], h2⟩

end MockTheta.N74
