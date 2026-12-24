module

public import MockTheta.N74IM19
public import MockTheta.N74IM19Fin
public import QSeries.Identities.Expand
import Mathlib.Tactic

/-!
# v111 Observation M19: the false theta formulas for `X₁` and `χ₁`

In `K⸨X⸩` (`K` any field) at `q = X` (`pp`), with `X₁`, `χ₁` as in `MockTheta/V111P93.lean`
(`V111.ve_tX1`, `V111.ve_tχ1`):

  `X₁(q) = Σ_{n≥0} q^{n(5n+1)/2} − Σ_{n≥1} q^{n(5n−1)/2}`   (`n74_i_X1`),
  `χ₁(q) = Σ_{n≥0} q^{n(5n+3)/2} − Σ_{n≥1} q^{n(5n−3)/2}`   (`n74_i_chi1`).

Proof. Put `Q = q²`. Two Bailey pairs relative to `a = Q` in the base `Q`:

  `β_n = 1/((Q; Q)_n(−q; q)_{2n})`,   `(1 − Q)α_r = (−1)^r q^{r(3r−1)/2}(1 − q^{4r+2})`,
  `β_n = 1/((Q; Q)_n(−q²; q)_{2n})`,  `(1 − Q)α_r = (1 + q)(−1)^r q^{r(3r+1)/2}(1 − q^{2r+1})`.

Multiplied by `(Q; Q)_{2n+1}` the Bailey relations are the finite identities
`T(2n+1, n+1) = (q; q²)_{n+1}(1 + q^{2n+1})` and `T(2n+1, n) = (q; q²)_{n+1}` of
`MockTheta/N74IM19Fin.lean`, together with
`(Q; Q)_{2n+1} = (q; q²)_{n+1}(1 + q^{2n+1})(Q; Q)_n(−q; q)_{2n}`. Bailey's lemma relative to `Q`
with `ρ₁ = Q`, `ρ₂ → ∞` (`n74_i_transferQ`; the `γ`-identity is `V105.gamma2'` with `X ↦ X²`)
gives `Σ_n (−1)ⁿQ^{n(n+1)/2}(Q; Q)_nβ_n = (1 − Q)Σ_r (−1)^r Q^{r(r+1)/2}α_r`, and
`(−q; q)_{2n+1} = (1 + q)(−q²; q)_{2n}`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-! ### Bailey's lemma relative to `Q = q²` -/

lemma n74_i_zchoose (n : ℕ) : (pp : K⸨X⸩) ^ ((n.choose 2 : ℤ) + n - ((0 : ℕ) : ℤ) * n) =
    pp ^ ((n + 1).choose 2) := by
  rw [← zpow_natCast]
  congr 1
  rw [Nat.choose_succ_succ' n, Nat.choose_one_right]
  push_cast
  ring

lemma n74_i_gamma_pp (r : ℕ) :
    HasSum (fun s ↦ (-1) ^ (r + s) * (pp : K⸨X⸩) ^ ((r + s + 1).choose 2) * (pp; pp)_(r + s) *
        (1 / (pp; pp)_s) * ((1 - pp) / (pp; pp)_(2 * r + s + 1)))
      ((1 - pp) * (-1) ^ r * (pp : K⸨X⸩) ^ ((r + 1).choose 2)) := by
  have h := V105.gamma2' (K := K) 0 r
  convert h using 1
  · funext s
    simp only [V105.δ2, n74_i_zchoose, add_zero]
  · simp only [n74_i_zchoose, mul_zero, qPochhammer_zero, mul_one]
    ring

lemma n74_i_expand_pp : expandL 2 (pp : K⸨X⸩) = pp ^ 2 := expandL_X

lemma n74_i_gamma_Q (r : ℕ) :
    HasSum (fun s ↦ (-1) ^ (r + s) * ((pp : K⸨X⸩) ^ 2) ^ ((r + s + 1).choose 2) *
        (pp ^ 2; pp ^ 2)_(r + s) * (1 / (pp ^ 2; pp ^ 2)_s) *
          ((1 - pp ^ 2) / (pp ^ 2; pp ^ 2)_(2 * r + s + 1)))
      ((1 - pp ^ 2) * (-1) ^ r * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2)) := by
  have h := hasSum_expandL (N := 2) (n74_i_gamma_pp (K := K) r)
  simpa only [map_mul, map_div₀, map_sub, map_one, map_pow, map_neg, map_qPochhammer,
    n74_i_expand_pp] using h

lemma n74_i_vQ : Valued.v ((pp : K⸨X⸩) ^ 2) < 1 := by
  rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num

lemma n74_i_vPQ (m : ℕ) : Valued.v (((pp : K⸨X⸩) ^ 2; pp ^ 2)_m) = 1 :=
  valuation_qPochhammer n74_i_vQ n74_i_vQ.le m

lemma n74_i_PQ_ne (m : ℕ) : (((pp : K⸨X⸩) ^ 2; pp ^ 2)_m) ≠ 0 := by
  intro h
  have := n74_i_vPQ (K := K) m
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma n74_i_v1Q : Valued.v (1 - (pp : K⸨X⸩) ^ 2) = 1 := Valuation.map_one_sub_of_lt _ n74_i_vQ

/-- **Bailey's lemma relative to `a = Q = q²` with `ρ₁ = Q`, `ρ₂ → ∞`**: if
`β_n = Σ_{r≤n} α_r/((Q; Q)_{n−r}(Q²; Q)_{n+r})` and `v(α_r) ≤ 1`, then
`Σ_n (−1)ⁿQ^{n(n+1)/2}(Q; Q)_nβ_n = (1 − Q)Σ_r (−1)^r Q^{r(r+1)/2}α_r` (same sum `S`). -/
theorem n74_i_transferQ {α β : ℕ → K⸨X⸩}
    (hβ : ∀ n, ∑ r ∈ range (n + 1), α r * (1 / (pp ^ 2; pp ^ 2)_(n - r)) *
      ((1 - pp ^ 2) / (pp ^ 2; pp ^ 2)_(n + r + 1)) = β n)
    (hα : ∀ r, Valued.v (α r) ≤ 1) :
    ∃ S, HasSum (fun n ↦ (-1) ^ n * ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2) *
        (pp ^ 2; pp ^ 2)_n * β n) S ∧
      HasSum (fun r ↦ (1 - pp ^ 2) * (-1) ^ r * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
        α r) S := by
  have hδ : ∀ n : ℕ, Valued.v ((-1) ^ n * ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2) *
      (pp ^ 2; pp ^ 2)_n) ≤ exp (-(n : ℤ)) := fun n ↦ by
    rw [map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, n74_i_vPQ,
      mul_one, ← pow_mul, v_pp_pow, exp_le_exp]
    have := n74_i_ch2 n
    have h2 : (n : ℤ) ≤ ((2 * (n + 1).choose 2 : ℕ) : ℤ) := by
      rw [this]; push_cast; nlinarith
    linarith
  obtain ⟨S, h1, h2⟩ := V105.transfer (α := α)
    (δ := fun n ↦ (-1) ^ n * ((pp : K⸨X⸩) ^ 2) ^ ((n + 1).choose 2) * (pp ^ 2; pp ^ 2)_n)
    (u := fun s ↦ 1 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_s)
    (w := fun m ↦ (1 - pp ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(m + 1))
    (γ := fun r ↦ (1 - pp ^ 2) * (-1) ^ r * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2))
    (fun s ↦ by rw [map_div₀, map_one, n74_i_vPQ, div_one])
    (fun m ↦ by rw [map_div₀, n74_i_v1Q, n74_i_vPQ, div_one])
    0 0 (fun n ↦ (n : ℤ)) (fun r ↦ by simpa using hα r) hδ (fun n ↦ by simp)
    (fun r _ ↦ n74_i_gamma_Q r)
  exact ⟨S, h1.congr_fun fun n ↦ by rw [← hβ n], h2.congr_fun fun r ↦ by ring⟩

/-! ### The two Bailey pairs -/

/-- `(1 − Q)α_r` for `X₁`: `(−1)^r q^{e(−r)} + (−1)^{−1−r} q^{e(1+r)}`, `e(k) = k(3k+1)/2`. -/
noncomputable def n74_i_AX (r : ℕ) : K⸨X⸩ :=
  (-1) ^ (r : ℤ) * (pp : K⸨X⸩) ^ n74_i_e (-(r : ℤ)) +
    (-1) ^ (-1 - (r : ℤ)) * (pp : K⸨X⸩) ^ n74_i_e (-(-1 - (r : ℤ)))

/-- `(1 − Q)α_r` for `χ₁`: `(1 + q)((−1)^r q^{e(r)} + (−1)^{−1−r} q^{e(−1−r)})`. -/
noncomputable def n74_i_AC (r : ℕ) : K⸨X⸩ :=
  (1 + pp) * ((-1) ^ (r : ℤ) * (pp : K⸨X⸩) ^ n74_i_e (r : ℤ) +
    (-1) ^ (-1 - (r : ℤ)) * (pp : K⸨X⸩) ^ n74_i_e (-1 - (r : ℤ)))

lemma n74_i_G_nat (n r : ℕ) (hr : r ≤ n) :
    N25.n25_aG ((pp : K⸨X⸩) ^ 2) (2 * n + 1) ((n : ℤ) - r) =
      qChoose ((pp : K⸨X⸩) ^ 2) (2 * n + 1) (n - r) := by
  rw [show (n : ℤ) - r = ((n - r : ℕ) : ℤ) by push_cast [hr]; ring, N25.n25_aG_nat]

lemma n74_i_G_fold (n r : ℕ) (hr : r ≤ n) :
    N25.n25_aG ((pp : K⸨X⸩) ^ 2) (2 * n + 1) ((n : ℤ) - (-1 - r)) =
      qChoose ((pp : K⸨X⸩) ^ 2) (2 * n + 1) (n - r) := by
  rw [show (n : ℤ) - (-1 - r) = (n : ℤ) + 1 + r by ring, N25.n25_aG_fold _ hr]

/-- `Σ_{r≤n} (1 − Q)α_r [2n+1; n−r]_Q = T(2n+1, n+1)` for `X₁`. -/
lemma n74_i_sum_AX (n : ℕ) :
    ∑ r ∈ range (n + 1), n74_i_AX (K := K) r * qChoose ((pp : K⸨X⸩) ^ 2) (2 * n + 1) (n - r) =
      n74_i_T (pp : K⸨X⸩) (2 * n + 1) ((n : ℤ) + 1) := by
  set f : ℤ → K⸨X⸩ := fun k ↦ (-1) ^ k * (pp : K⸨X⸩) ^ n74_i_e (-k) *
    N25.n25_aG ((pp : K⸨X⸩) ^ 2) (2 * n + 1) ((n : ℤ) - k) with hf
  have h1 : n74_i_T (pp : K⸨X⸩) (2 * n + 1) ((n : ℤ) + 1) = ∑ᶠ k, f k := by
    rw [n74_i_T, ← N25.n25_a_finsum_neg]
    refine finsum_congr fun k ↦ ?_
    have hG : N25.n25_aG ((pp : K⸨X⸩) ^ 2) (2 * n + 1) ((n : ℤ) + 1 - -k) =
        N25.n25_aG ((pp : K⸨X⸩) ^ 2) (2 * n + 1) ((n : ℤ) - k) := by
      rw [← N25.n25_aG_symm]
      congr 1
      push_cast
      ring
    simp only [n74_i_t, hf, hG, N25.n25_a_neg_one_zpow_neg]
  rw [h1, N25.n25_a_fold _ (n + 1) fun s hs ↦ ?_]
  · refine sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    simp only [hf, n74_i_G_nat n r hr', n74_i_G_fold n r hr', n74_i_AX]
    ring
  · have := N25.n25_aG_supp (right_ne_zero_of_mul hs)
    push_cast at this ⊢
    omega

/-- `Σ_{r≤n} (1 − Q)α_r [2n+1; n−r]_Q = (1 + q)T(2n+1, n)` for `χ₁`. -/
lemma n74_i_sum_AC (n : ℕ) :
    ∑ r ∈ range (n + 1), n74_i_AC (K := K) r * qChoose ((pp : K⸨X⸩) ^ 2) (2 * n + 1) (n - r) =
      (1 + pp) * n74_i_T (pp : K⸨X⸩) (2 * n + 1) n := by
  rw [n74_i_T, N25.n25_a_fold _ (n + 1) fun s hs ↦ ?_, mul_sum]
  · refine sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    simp only [n74_i_t, n74_i_G_nat n r hr', n74_i_G_fold n r hr', n74_i_AC]
    ring
  · have := n74_i_t_supp hs
    push_cast at this ⊢
    omega

lemma n74_i_poch_X (n : ℕ) :
    ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * n + 1) =
      (pp; pp ^ 2)_(n + 1) * (1 + pp ^ (2 * n + 1)) * (pp ^ 2; pp ^ 2)_n * (-pp; pp)_(2 * n) := by
  induction n with
  | zero => simp [qPochhammer_succ', qPochhammer_zero]; ring
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring,
      qPochhammer_succ' (a := (pp : K⸨X⸩) ^ 2) (n := 2 * n + 1 + 1),
      qPochhammer_succ' (a := (pp : K⸨X⸩) ^ 2) (n := 2 * n + 1), ih,
      qPochhammer_succ' (a := (pp : K⸨X⸩)) (q := pp ^ 2) (n := n + 1),
      qPochhammer_succ' (a := (pp : K⸨X⸩) ^ 2) (q := pp ^ 2) (n := n),
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      qPochhammer_succ' (a := -(pp : K⸨X⸩)) (q := pp) (n := 2 * n + 1),
      qPochhammer_succ' (a := -(pp : K⸨X⸩)) (q := pp) (n := 2 * n)]
    ring

lemma n74_i_poch_C (n : ℕ) :
    ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * n + 1) =
      (1 + pp) * (pp; pp ^ 2)_(n + 1) * (pp ^ 2; pp ^ 2)_n * (-pp * pp; pp)_(2 * n) := by
  have h1 := qPochhammer_succ' (a := -(pp : K⸨X⸩)) (q := pp) (n := 2 * n)
  have h2 := qPochhammer_succ (a := -(pp : K⸨X⸩)) (q := pp) (n := 2 * n)
  rw [n74_i_poch_X]
  have e : (-(pp : K⸨X⸩); pp)_(2 * n) * (1 + pp ^ (2 * n + 1)) =
      (1 + pp) * (-pp * pp; pp)_(2 * n) := by
    rw [show (1 : K⸨X⸩) + pp ^ (2 * n + 1) = 1 - -pp * pp ^ (2 * n) by ring, ← h1, h2]
    ring
  linear_combination ((pp : K⸨X⸩); pp ^ 2)_(n + 1) * (pp ^ 2; pp ^ 2)_n * e

lemma n74_i_pp_ne : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero

/-- The pair for `X₁`. -/
lemma n74_i_pair_X (n : ℕ) :
    ∑ r ∈ range (n + 1), n74_i_AX (K := K) r / (1 - pp ^ 2) * (1 / (pp ^ 2; pp ^ 2)_(n - r)) *
      ((1 - pp ^ 2) / (pp ^ 2; pp ^ 2)_(n + r + 1)) =
        1 / ((pp ^ 2; pp ^ 2)_n * (-pp; pp)_(2 * n)) := by
  rw [sum_congr rfl fun r hr ↦ N25.n25_a_pair_term n74_i_PQ_ne _
    (Nat.lt_succ_iff.1 (mem_range.1 hr)), ← sum_div, n74_i_sum_AX,
    n74_i_T_odd_up n74_i_pp_ne, n74_i_poch_X]
  have h1 := n74_i_PQ_ne (K := K) n
  have h2 := n74_i_PQ_ne (K := K) (2 * n + 1)
  rw [n74_i_poch_X] at h2
  have h3 : (1 + (pp : K⸨X⸩) ^ (2 * n + 1)) ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
  have h4 : ((pp : K⸨X⸩); pp ^ 2)_(n + 1) ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
  have h5 : (-(pp : K⸨X⸩); pp)_(2 * n) ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
  field_simp

/-- The pair for `χ₁`. -/
lemma n74_i_pair_C (n : ℕ) :
    ∑ r ∈ range (n + 1), n74_i_AC (K := K) r / (1 - pp ^ 2) * (1 / (pp ^ 2; pp ^ 2)_(n - r)) *
      ((1 - pp ^ 2) / (pp ^ 2; pp ^ 2)_(n + r + 1)) =
        1 / ((pp ^ 2; pp ^ 2)_n * (-pp * pp; pp)_(2 * n)) := by
  rw [sum_congr rfl fun r hr ↦ N25.n25_a_pair_term n74_i_PQ_ne _
    (Nat.lt_succ_iff.1 (mem_range.1 hr)), ← sum_div, n74_i_sum_AC,
    (n74_i_T_main n74_i_pp_ne n).2, n74_i_poch_C]
  have h2 := n74_i_PQ_ne (K := K) (2 * n + 1)
  rw [n74_i_poch_C] at h2
  have h3 : (1 + (pp : K⸨X⸩)) ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
  have h4 : ((pp : K⸨X⸩); pp ^ 2)_(n + 1) ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
  have h5 : (-(pp : K⸨X⸩) * pp; pp)_(2 * n) ≠ 0 := fun h ↦ h2 (by rw [h]; ring)
  have h1 := n74_i_PQ_ne (K := K) n
  field_simp

/-! ### Valuations and the right sides -/

lemma n74_i_v_term (z : ℤ) (e : ℤ) (he : 0 ≤ e) :
    Valued.v ((-1 : K⸨X⸩) ^ z * (pp : K⸨X⸩) ^ e) ≤ 1 := by
  rw [map_mul, V105.v_neg_one_zpow, one_mul, V61.v_pp_zpow, ← exp_zero, exp_le_exp]
  omega

lemma n74_i_v_AX (r : ℕ) : Valued.v (n74_i_AX (K := K) r / (1 - pp ^ 2)) ≤ 1 := by
  rw [map_div₀, n74_i_v1Q, div_one, n74_i_AX]
  exact Valuation.map_add_le _ (n74_i_v_term _ _ (n74_i_e_nonneg _))
    (n74_i_v_term _ _ (n74_i_e_nonneg _))

lemma n74_i_v_AC (r : ℕ) : Valued.v (n74_i_AC (K := K) r / (1 - pp ^ 2)) ≤ 1 := by
  rw [map_div₀, n74_i_v1Q, div_one, n74_i_AC, map_mul]
  refine mul_le_one' (Valuation.map_add_le _ (by rw [map_one]) ?_) (Valuation.map_add_le _
    (n74_i_v_term _ _ (n74_i_e_nonneg _)) (n74_i_v_term _ _ (n74_i_e_nonneg _)))
  rw [v_pp, ← exp_zero, exp_le_exp]; norm_num

/-- `((a/2 : ℕ) : ℤ)` for `a = 2b`. -/
lemma n74_i_half {a : ℕ} {b : ℤ} (h : (a : ℤ) = 2 * b) : ((a / 2 : ℕ) : ℤ) = b := by
  have h2 : a = 2 * b.toNat := by omega
  rw [h2, Nat.mul_div_cancel_left _ two_pos]
  omega

lemma n74_i_sign_pow (r : ℕ) : (-1 : K⸨X⸩) ^ r * (-1) ^ r = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The right-side terms for `X₁`. -/
lemma n74_i_rhs_X (r : ℕ) :
    (1 - pp ^ 2) * (-1) ^ r * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
        (n74_i_AX r / (1 - pp ^ 2)) =
      (pp : K⸨X⸩) ^ (r * (5 * r + 1) / 2) - pp ^ ((r + 1) * (5 * r + 4) / 2) := by
  have h1 := n74_i_one_sub_ne (K := K)
  have h1Q : (1 : K⸨X⸩) - pp ^ 2 ≠ 0 := fun h ↦ by
    have := n74_i_v1Q (K := K); rw [h, map_zero] at this; exact zero_ne_one this
  have hc := n74_i_ch2 r
  have ea := n74_i_two_e (-(r : ℤ))
  have eb := n74_i_two_e (-(-1 - (r : ℤ)))
  have hA : ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (-(r : ℤ)) =
      pp ^ (r * (5 * r + 1) / 2) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
    congr 1
    have hh : ((r * (5 * r + 1) : ℕ) : ℤ) =
        2 * ((2 * (r + 1).choose 2 : ℕ) + n74_i_e (-(r : ℤ))) := by
      rw [show ((2 * (r + 1).choose 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 + r by exact_mod_cast hc]
      push_cast
      linarith
    rw [n74_i_half hh]
  have hB : ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (-(-1 - (r : ℤ))) =
      pp ^ ((r + 1) * (5 * r + 4) / 2) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
    congr 1
    have hh : (((r + 1) * (5 * r + 4) : ℕ) : ℤ) =
        2 * ((2 * (r + 1).choose 2 : ℕ) + n74_i_e (-(-1 - (r : ℤ)))) := by
      rw [show ((2 * (r + 1).choose 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 + r by exact_mod_cast hc]
      push_cast
      linarith
    rw [n74_i_half hh]
  rw [← hA, ← hB, n74_i_AX, N25.n25_a_neg_one_zpow_nat, zpow_natCast]
  field_simp
  linear_combination (((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (-(r : ℤ)) -
    ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (-(-1 - (r : ℤ)))) *
      n74_i_sign_pow (K := K) r

/-- The right-side terms for `χ₁`. -/
lemma n74_i_rhs_C (r : ℕ) :
    (1 - pp ^ 2) * (-1) ^ r * ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
        (n74_i_AC r / (1 - pp ^ 2)) =
      (1 + pp) * ((pp : K⸨X⸩) ^ (r * (5 * r + 3) / 2) - pp ^ ((r + 1) * (5 * r + 2) / 2)) := by
  have h1Q : (1 : K⸨X⸩) - pp ^ 2 ≠ 0 := fun h ↦ by
    have := n74_i_v1Q (K := K); rw [h, map_zero] at this; exact zero_ne_one this
  have hc := n74_i_ch2 r
  have ea := n74_i_two_e (r : ℤ)
  have eb := n74_i_two_e (-1 - (r : ℤ))
  have hA : ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (r : ℤ) =
      pp ^ (r * (5 * r + 3) / 2) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
    congr 1
    have hh : ((r * (5 * r + 3) : ℕ) : ℤ) =
        2 * ((2 * (r + 1).choose 2 : ℕ) + n74_i_e (r : ℤ)) := by
      rw [show ((2 * (r + 1).choose 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 + r by exact_mod_cast hc]
      push_cast
      linarith
    rw [n74_i_half hh]
  have hB : ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (-1 - (r : ℤ)) =
      pp ^ ((r + 1) * (5 * r + 2) / 2) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
    congr 1
    have hh : (((r + 1) * (5 * r + 2) : ℕ) : ℤ) =
        2 * ((2 * (r + 1).choose 2 : ℕ) + n74_i_e (-1 - (r : ℤ))) := by
      rw [show ((2 * (r + 1).choose 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 + r by exact_mod_cast hc]
      push_cast
      linarith
    rw [n74_i_half hh]
  rw [← hA, ← hB, n74_i_AC, N25.n25_a_neg_one_zpow_nat, zpow_natCast]
  field_simp
  linear_combination (1 + (pp : K⸨X⸩)) * (((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) *
    pp ^ n74_i_e (r : ℤ) - ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * pp ^ n74_i_e (-1 - (r : ℤ))) *
      n74_i_sign_pow (K := K) r

/-- Summability of `Σ q^{e(n)}` for exponents `e(n) ≥ n`. -/
lemma n74_i_summable_pow {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ e n) :=
  LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
    rw [v_pp_pow, add_zero, exp_le_exp]
    have := he n
    omega

lemma n74_i_div_ge {a n : ℕ} (h : 2 * n ≤ a) : n ≤ a / 2 := by omega

lemma n74_i_le_mul (n b : ℕ) (hb : 2 ≤ b) : 2 * n ≤ n * b := by
  rw [mul_comm 2 n]; exact Nat.mul_le_mul_left n hb

/-! ### `X₁` and `χ₁` -/

/-- `X₁(q) = Σ_{n≥0} q^{n(5n+1)/2} − Σ_{n≥1} q^{n(5n−1)/2}` at `q = X` in `K⸨X⸩`, the second sum
written with `n ↦ n + 1` as `Σ_{n≥0} q^{(n+1)(5n+4)/2}`; both series converge. -/
theorem n74_i_X1 :
    Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n * (5 * n + 1) / 2)) ∧
    Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 4) / 2)) ∧
    V111.ve_tX1 (pp : K⸨X⸩) = ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (5 * n + 1) / 2) -
      ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 4) / 2) := by
  have sa := n74_i_summable_pow (K := K) (e := fun n ↦ n * (5 * n + 1) / 2)
    fun n ↦ n74_i_div_ge (by
      rcases n with _ | n
      · simp
      · exact n74_i_le_mul _ _ (by omega))
  have sb := n74_i_summable_pow (K := K) (e := fun n ↦ (n + 1) * (5 * n + 4) / 2)
    fun n ↦ n74_i_div_ge (by nlinarith)
  refine ⟨sa, sb, ?_⟩
  obtain ⟨S, h1, h2⟩ := n74_i_transferQ (K := K) (α := fun r ↦ n74_i_AX r / (1 - pp ^ 2))
    n74_i_pair_X n74_i_v_AX
  rw [funext n74_i_rhs_X] at h2
  have hS := h2.unique (sa.hasSum.sub sb.hasSum)
  rw [← hS]
  refine h1.tsum_eq ▸ (tsum_congr fun n ↦ ?_)
  have h4 := n74_i_PQ_ne (K := K) n
  have h5 : (-(pp : K⸨X⸩); pp)_(2 * n) ≠ 0 := N74.n74_i_ne_neg (2 * n)
  rw [← pow_mul, show 2 * (n + 1).choose 2 = n ^ 2 + n from n74_i_ch2 n]
  field_simp

/-- `χ₁(q) = Σ_{n≥0} q^{n(5n+3)/2} − Σ_{n≥1} q^{n(5n−3)/2}` at `q = X` in `K⸨X⸩`, the second sum
written with `n ↦ n + 1` as `Σ_{n≥0} q^{(n+1)(5n+2)/2}`; both series converge. -/
theorem n74_i_chi1 :
    Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n * (5 * n + 3) / 2)) ∧
    Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 2) / 2)) ∧
    V111.ve_tχ1 (pp : K⸨X⸩) = ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (5 * n + 3) / 2) -
      ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 2) / 2) := by
  have sa := n74_i_summable_pow (K := K) (e := fun n ↦ n * (5 * n + 3) / 2)
    fun n ↦ n74_i_div_ge (n74_i_le_mul _ _ (by omega))
  have sb := n74_i_summable_pow (K := K) (e := fun n ↦ (n + 1) * (5 * n + 2) / 2)
    fun n ↦ n74_i_div_ge (by nlinarith)
  refine ⟨sa, sb, ?_⟩
  obtain ⟨S, h1, h2⟩ := n74_i_transferQ (K := K) (α := fun r ↦ n74_i_AC r / (1 - pp ^ 2))
    n74_i_pair_C n74_i_v_AC
  rw [funext n74_i_rhs_C] at h2
  have hp : (1 + (pp : K⸨X⸩)) ≠ 0 := by
    intro h
    have : (pp : K⸨X⸩) = -1 := by linear_combination h
    have hv := v_pp (K := K)
    rw [this, Valuation.map_neg, map_one] at hv
    have hlt : exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by rw [← exp_zero, exp_lt_exp]; norm_num
    rw [← hv] at hlt
    exact lt_irrefl _ hlt
  have hS := h2.unique ((sa.hasSum.sub sb.hasSum).mul_left (1 + pp))
  have h1' := h1.mul_left (1 + (pp : K⸨X⸩))⁻¹
  rw [hS, ← mul_assoc, inv_mul_cancel₀ hp, one_mul] at h1'
  rw [← h1'.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h4 := n74_i_PQ_ne (K := K) n
  have h5 : (-(pp : K⸨X⸩) * pp; pp)_(2 * n) ≠ 0 := fun h ↦ by
    have := n74_i_PQ_ne (K := K) (2 * n + 1)
    rw [n74_i_poch_C, h] at this
    exact this (by ring)
  rw [← pow_mul, show 2 * (n + 1).choose 2 = n ^ 2 + n from n74_i_ch2 n,
    qPochhammer_succ (a := -(pp : K⸨X⸩)) (q := pp) (n := 2 * n), sub_neg_eq_add]
  field_simp

/-- **Observation M19** (v111): the four companions are false theta functions,

  `X₁(q) = Σ_{n≥0} q^{n(5n+1)/2} − Σ_{n≥1} q^{n(5n−1)/2}`,
  `χ₁(q) = Σ_{n≥0} q^{n(5n+3)/2} − Σ_{n≥1} q^{n(5n−3)/2}`,
  `ψ^♭(q) = Σ_{n≥1} (−1)ⁿ(q^{5n²−6n+2} + q^{5n²−4n+1})`,
  `φ^♭(q) = Σ_{n≥0} (−1)^{n+1}(q^{5n²+2n} + q^{5n²+8n+3})`,

the sums over `n ≥ 1` written with `n ↦ n + 1`.

Scope: formal, in `K⸨X⸩` over any field `K` at `q = X` (the text: `|q| < 1`, verified to `q³⁰⁰`;
the analytic statement and the values at the nomes `p`, `p²` of Lemma P93 follow by absolute
convergence and substitution, not formalised). Proved by Bailey pairs: the Bailey chain from the
pairs of `MockTheta/N25JPairs.lean` for `φ^♭`, `ψ^♭`, and two pairs relative to `q²` in the base
`q²` for `X₁`, `χ₁`, whose relations are the finite pentagonal sums of
`MockTheta/N74IM19Fin.lean`; then Bailey's lemma with `ρ₁ = a`, `ρ₂ → ∞`.
[formalises: v111 Observation M19] -/
theorem n74_i_obsM19 :
    (Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n * (5 * n + 1) / 2)) ∧
      Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 4) / 2)) ∧
      V111.ve_tX1 (pp : K⸨X⸩) = ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (5 * n + 1) / 2) -
        ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 4) / 2)) ∧
    (Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n * (5 * n + 3) / 2)) ∧
      Summable (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 2) / 2)) ∧
      V111.ve_tχ1 (pp : K⸨X⸩) = ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (5 * n + 3) / 2) -
        ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) * (5 * n + 2) / 2)) ∧
    (Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2))) ∧
      V111.ve_tψb (pp : K⸨X⸩) = ∑' n : ℕ, (-1 : K⸨X⸩) ^ (n + 1) *
        ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2))) ∧
    (Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3))) ∧
      V111.ve_tφb (pp : K⸨X⸩) = ∑' n : ℕ, (-1 : K⸨X⸩) ^ (n + 1) *
        ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3))) :=
  ⟨n74_i_X1, n74_i_chi1, n74_i_psib, n74_i_phib⟩

end MockTheta.N74
