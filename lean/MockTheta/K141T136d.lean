module

public import MockTheta.K141T136
import Mathlib.Tactic

/-!
# Theorem 136 (d) of v141: the two minors

`Λ_{1,1}Λ_{2,2} − Λ_{1,2}Λ_{2,1} = 1 + O(Q)` and `Λ_{1,3}Λ_{2,4} − Λ_{1,4}Λ_{2,3} = −1 + O(Q)`.
Proved from Theorem 138 (`(Q)∞Λ_{ℓ,j} = η_{ℓ,j}N(ρ_j, 2ℓ)`), `N(ρ, σ) ≡ 1` and `(Q)∞ ≡ 1` mod `Q`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

open MockTheta.V73 MockTheta.V152 MockTheta.PropN MockTheta.Paths MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K] {q : K⸨X⸩} {e : ℤ}

/-- `(q; q)∞ ≡ 1 mod q`. -/
lemma kf_v_poch_sub_one (hB : IsBase q e) : Valued.v ((q; q)_∞ - 1) ≤ exp (-e) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_qPochhammerInf q hB.isTopNil)
  have h0 : ∑ i ∈ range 1, qPochhammerInfInner (-q) q i = 1 := by
    simp [qPochhammerInfInner]
  rw [h0] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun k ↦ ?_
  rw [qPochhammerInfInner, bInv_eq_inv (hB.poch_ne_zero _), map_mul, map_inv₀, hB.v_poch,
    inv_one, one_mul, map_mul, map_pow, Valuation.map_neg, ← map_pow]
  rw [hB.v_pow]
  refine mul_le_of_le_one_right' (hB.v_pow_le_one _) |>.trans (exp_le_exp.2 ?_)
  push_cast; nlinarith [hB.1]

lemma kf_N_term (hB : IsBase q e) (ρ σ : ℤ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ 4) (h3 : 1 ≤ σ) (h4 : σ ≤ 8)
    (n : ℤ) : Valued.v (q ^ (n * (45 * n + 9 * ρ - 5 * σ)) - q ^ ((5 * n + ρ) * (9 * n + σ)) -
      if n = 0 then 1 else 0) ≤ exp (-e) := by
  have he := hB.1
  have hb : 1 ≤ (5 * n + ρ) * (9 * n + σ) := by
    rcases le_or_gt 0 n with hn | hn
    · nlinarith
    · nlinarith
  have hvb : Valued.v (q ^ ((5 * n + ρ) * (9 * n + σ))) ≤ exp (-e) := by
    rw [hB.v_zpow, exp_le_exp]; nlinarith
  split_ifs with hn
  · subst hn
    rw [zero_mul, zpow_zero, sub_sub_cancel_left, Valuation.map_neg]
    exact hvb
  · have ha : 1 ≤ n * (45 * n + 9 * ρ - 5 * σ) := by
      rcases lt_or_gt_of_ne hn with hn | hn
      · nlinarith
      · nlinarith
    rw [sub_zero]
    refine Valuation.map_sub_le _ ?_ hvb
    rw [hB.v_zpow, exp_le_exp]; nlinarith

/-- `N(ρ, σ) ≡ 1 mod q` for `1 ≤ ρ ≤ 4`, `1 ≤ σ ≤ 8`. -/
lemma kf_v_N_sub_one (hB : IsBase q e) (ρ σ : ℤ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ 4) (h3 : 1 ≤ σ)
    (h4 : σ ≤ 8) : Valued.v (kf_N q ρ σ - 1) ≤ exp (-e) := by
  have h := (kf_N_hasSum hB ρ σ).sub (hasSum_ite_eq (0 : ℤ) (1 : K⸨X⸩))
  have h' := (Equiv.intEquivNat.symm.hasSum_iff).2 h
  exact LaurentSeries.valuation_le_of_hasSum h' _ fun n ↦ kf_N_term hB ρ σ h1 h2 h3 h4 _

lemma kf_v_le_one_of (hB : IsBase q e) {x : K⸨X⸩} (h : Valued.v (x - 1) ≤ exp (-e)) :
    Valued.v x ≤ 1 := by
  rw [show x = (x - 1) + 1 by ring]
  exact Valuation.map_add_le _ (h.trans (by rw [← exp_zero, exp_le_exp]; linarith [hB.1]))
    (map_one _).le

lemma kf_v_eq_one_of (hB : IsBase q e) {x : K⸨X⸩} (h : Valued.v (x - 1) ≤ exp (-e)) :
    Valued.v x = 1 := by
  have h1 : Valued.v (x - 1) < Valued.v (1 : K⸨X⸩) := by
    rw [map_one]; exact h.trans_lt (by rw [← exp_zero, exp_lt_exp]; linarith [hB.1])
  rw [Valuation.map_eq_of_sub_lt _ h1, map_one]

/-- `x·y ≡ 1` if `x ≡ 1` and `y ≡ 1`. -/
lemma kf_v_mul_sub_one (hB : IsBase q e) {x y : K⸨X⸩} (hx : Valued.v (x - 1) ≤ exp (-e))
    (hy : Valued.v (y - 1) ≤ exp (-e)) : Valued.v (x * y - 1) ≤ exp (-e) := by
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  refine Valuation.map_add_le _ ?_ hy
  rw [map_mul]; exact mul_le_of_le_one_right' (kf_v_le_one_of hB hy) |>.trans hx

lemma kf_v_q2_mul (hB : IsBase q e) {x y : K⸨X⸩} (hx : Valued.v (x - 1) ≤ exp (-e))
    (hy : Valued.v (y - 1) ≤ exp (-e)) : Valued.v (q ^ 2 * x * y) ≤ exp (-e) := by
  rw [mul_assoc, map_mul, map_mul]
  refine (mul_le_of_le_one_right' (mul_le_one' (kf_v_le_one_of hB hx)
    (kf_v_le_one_of hB hy))).trans ?_
  rw [hB.v_pow, exp_le_exp]; push_cast; nlinarith [hB.1]

/-- **Theorem 136 (d)** (v141), for every base `q`: the two minors are `1 + O(q)` and
`−1 + O(q)`, so in particular nonzero. -/
theorem kf_thm136d_base (hB : IsBase q e) :
    Valued.v (kf_Lam q 1 1 * kf_Lam q 2 2 - kf_Lam q 1 2 * kf_Lam q 2 1 - 1) ≤ exp (-e) ∧
    Valued.v (kf_Lam q 1 3 * kf_Lam q 2 4 - kf_Lam q 1 4 * kf_Lam q 2 3 + 1) ≤ exp (-e) := by
  have hP := kf_v_poch_sub_one hB
  have hP1 := kf_v_eq_one_of hB hP
  have hPne : (q; q)_∞ ≠ 0 := fun h ↦ by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hL : ∀ ℓ j, 1 ≤ ℓ → ℓ ≤ 4 → 1 ≤ j → j ≤ 4 →
      kf_Lam q ℓ j = kf_eta q ℓ j * kf_N q (kf_rho j) (2 * ℓ) / (q; q)_∞ := fun ℓ j a b c d ↦ by
    rw [← kf_theorem138 hB ℓ j a b c d]; field_simp
  have hN : ∀ ρ σ : ℤ, 1 ≤ ρ → ρ ≤ 4 → 1 ≤ σ → σ ≤ 8 → Valued.v (kf_N q ρ σ - 1) ≤ exp (-e) :=
    fun ρ σ a b c d ↦ kf_v_N_sub_one hB ρ σ a b c d
  have hP2 := kf_v_mul_sub_one hB hP hP
  have hPP : Valued.v ((q; q)_∞ * (q; q)_∞) = 1 := by rw [map_mul, hP1, one_mul]
  rw [hL 1 1 le_rfl (by norm_num) le_rfl (by norm_num), hL 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), hL 1 2 le_rfl (by norm_num) (by norm_num) (by norm_num),
    hL 2 1 (by norm_num) (by norm_num) le_rfl (by norm_num), hL 1 3 le_rfl (by norm_num)
    (by norm_num) (by norm_num), hL 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hL 1 4 le_rfl (by norm_num) (by norm_num) (by norm_num), hL 2 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  simp only [kf_eta, kf_rho]
  norm_num
  constructor
  · rw [show kf_N q 1 2 / (q; q)_∞ * (kf_N q 3 4 / (q; q)_∞) -
        -(q * kf_N q 3 2) / (q; q)_∞ * (-(q * kf_N q 1 4) / (q; q)_∞) - 1 =
        ((kf_N q 1 2 * kf_N q 3 4 - 1) - q ^ 2 * kf_N q 3 2 * kf_N q 1 4 -
          ((q; q)_∞ * (q; q)_∞ - 1)) / ((q; q)_∞ * (q; q)_∞) by field_simp; ring,
      map_div₀, hPP, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _
      (kf_v_mul_sub_one hB (hN 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (hN 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      (kf_v_q2_mul hB (hN 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (hN 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))) hP2
  · rw [show -kf_N q 2 2 / (q; q)_∞ * (kf_N q 4 4 / (q; q)_∞) -
        -(q ^ 2 * kf_N q 4 2) / (q; q)_∞ * (kf_N q 2 4 / (q; q)_∞) + 1 =
        (-(kf_N q 2 2 * kf_N q 4 4 - 1) + q ^ 2 * kf_N q 4 2 * kf_N q 2 4 +
          ((q; q)_∞ * (q; q)_∞ - 1)) / ((q; q)_∞ * (q; q)_∞) by field_simp; ring,
      map_div₀, hPP, div_one]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_
      (kf_v_q2_mul hB (hN 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (hN 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))) hP2
    rw [Valuation.map_neg]
    exact kf_v_mul_sub_one hB (hN 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (hN 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

local notation "𝐐" => ((sL : K⸨X⸩) ^ 2)

/-- **Theorem 136 (d)** (v141): `Λ_{1,1}Λ_{2,2} − Λ_{1,2}Λ_{2,1} = 1 + O(Q)` and
`Λ_{1,3}Λ_{2,4} − Λ_{1,4}Λ_{2,3} = −1 + O(Q)`; in particular both minors are nonzero.

Scope: in `K⸨X⸩` with `Q = s²`, `Λ_{ℓ,j}` the sums `kf_Lam` of Theorem 136 (c); `O(Q)` is
`v ≤ exp(−2)` (order at least `1` in `Q`). Proved through Theorem 138 (`kf_theorem138`), not by
the computation of the addendum's script. The consequence "dimension exactly 2" is stated as the
nonvanishing of the minors.

[formalises: v141 Theorem 136 (d)] -/
theorem kf_thm136d :
    Valued.v (kf_Lam 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 - 1) ≤ exp (-2) ∧
    Valued.v (kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 + 1) ≤ exp (-2) ∧
    kf_Lam (K := K) 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 ≠ 0 ∧
    kf_Lam (K := K) 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 ≠ 0 := by
  have hB := kf_isBase (K := K)
  obtain ⟨h1, h2⟩ := kf_thm136d_base hB
  refine ⟨h1, h2, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := kf_v_eq_one_of hB h1
    rw [h, map_zero] at this; exact zero_ne_one this
  · have := kf_v_eq_one_of hB (x := -(kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3))
      (by rw [show -(kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3) - 1 =
        -(kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 + 1) by ring,
        Valuation.map_neg]; exact h2)
    rw [h, neg_zero, map_zero] at this; exact zero_ne_one this

/-- **Theorem 136** (v141), all four parts, for `k = 4` and `ℓ = 1, …, 4`: (a) summability and
grouping of the rule; (b) the coefficients `T_ℓ[s, κ]` as functions of `s` (the table `kf_gab`);
(c) the collapse `R_{4,ℓ} = Σ_j Λ_{ℓ,j}𝔏_j`; (d) the two minors are `±1 + O(Q)`.

Scope: in `K⸨X⸩` with `Q = s²`; as in the parts `kf_thm136a`, `kf_thm136b`, `kf_thm136c`,
`kf_thm136d` (`R_{4,ℓ} = ruleB 2 ℓ 1`, `T_ℓ[s, κ] = kf_T`, `Λ_{ℓ,j} = kf_Lam`, `𝔏_j = kf_frakL`).

[formalises: v141 Theorem 136] -/
theorem kf_thm136 :
    (∀ ℓ : ℕ, (∀ (e : ℕ → ℕ) (j : ℤ), j ≤ cN ℓ 0 e 2 → expo ℓ 0 2 e j ≤ 0) ∧
      Summable (ruleBt (K := K) (K' := 2) ℓ 1) ∧
      HasSum (fun p : ℕ × ℕ ↦ kf_T (K := K) ℓ p.1 p.2 * uZ (-(p.2 : ℤ))) (ruleB 2 ℓ 1)) ∧
    (∀ ℓ s i : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      (kf_T ℓ s (2 * i) = if (s + ℓ) % 2 = 1 then
        (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
          (𝐐 ^ ((i : ℤ) ^ 2 - i) * ((kf_gab 𝐐 ℓ s).2.1 * kf_K 𝐐 i 0 +
            (kf_gab 𝐐 ℓ s).2.2 * kf_Jm 𝐐 i 0) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i))
      else 0) ∧
      (kf_T ℓ s (2 * i + 1) = if (s + ℓ) % 2 = 0 then
        (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
          (𝐐 ^ ((i : ℤ) ^ 2) * ((kf_gab 𝐐 ℓ s).2.1 * kf_Ko 𝐐 i 0 +
            (kf_gab 𝐐 ℓ s).2.2 * kf_Ko 𝐐 i 1) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1))
      else 0)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      HasSum (fun s : ℕ ↦ kf_Lt (𝐐 : K⸨X⸩) ℓ j s / ((𝐐 : K⸨X⸩); 𝐐)_s) (kf_Lam 𝐐 ℓ j) ∧
      HasSum (kf_Lx (K := K) j) (kf_frakL j)) ∧
      ruleB 2 ℓ 1 = kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2 +
        kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL 4) ∧
    (Valued.v (kf_Lam 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 - 1) ≤ exp (-2) ∧
      Valued.v (kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 + 1) ≤ exp (-2) ∧
      kf_Lam (K := K) 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 ≠ 0 ∧
      kf_Lam (K := K) 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 ≠ 0) :=
  ⟨kf_thm136a, fun ℓ s i h1 h2 ↦ kf_thm136b ℓ s i h1 h2, kf_thm136c, kf_thm136d⟩

end MockTheta.K4
