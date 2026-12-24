module

public import MockTheta.N25GEval
public import MockTheta.N25Defs
public import MockTheta.N11Lost
public import QSeries.AppellLerch.ThetaCube
import Mathlib.Tactic

/-!
# v235 Lemma P311 (a): theta series in `ℤ⟦X⟧` and the Rogers–Ramanujan functions (helpers)

* `n25_gθ a c = Σ_{k∈ℤ} (−1)^k q^{a·k(k−1)/2 + c·k} ∈ ℤ⟦X⟧` (for `0 < c < a`): the theta series
  of `j(q^c; q^a) = (q^c; q^a)_∞ (q^{a−c}; q^a)_∞ (q^a; q^a)_∞` (Jacobi's triple product).
  `n25_gθ 2 1 = θ₄(0, q)` (`n25_gθ_two_one`: the coefficients are `n25_θ4c`),
  `n25_gθ 3 1 = (q; q)_∞` (Euler), `n25_gθ 10 2 = J_{2,10}`, `n25_gθ 10 4 = J_{4,10}`;
* `n25_gθ_ev`: for `0 < |Q| < 1` it evaluates to `QSeries.AppellLerch.jTheta (Q^a) (Q^c)`;
* `n25_gRR1`, `n25_gRR2`: the Rogers–Ramanujan identities
  `(Q; Q)_∞ G(Q) = j(Q²; Q⁵)`, `(Q; Q)_∞ H(Q) = j(Q; Q⁵)` for the sums
  `G(Q) = Σ_n Q^{n²}/(Q; Q)_n`, `H(Q) = Σ_n Q^{n²+n}/(Q; Q)_n`, from the Bailey form
  `QSeries.Analytic.hasSum_rr_first_bailey`, `hasSum_rr_second_bailey`;
* `n25_gθ4_psi`: `θ₄(0, Q) ψ(Q) = (Q; Q)_∞ (Q²; Q²)_∞`.
-/

@[expose] public section

open Finset PowerSeries QSeries.Analytic QSeries.Identities QSeries.AppellLerch
open scoped LaurentSeries QTheory

namespace MockTheta.N25

open MockTheta.N6 MockTheta.N11 MockTheta.N12 QSeries.Modular RogersRamanujan

/-! ## The exponents -/

/-- The exponent `a·k(k−1)/2 + c·k`. -/
def n25_ge (a c : ℕ) (k : ℤ) : ℤ := a * (k * (k - 1) / 2) + c * k

/-- `Σ_{k∈ℤ} (−1)^k q^{a·k(k−1)/2 + c·k}` (for `0 < c < a`; the `k` with exponent `n` satisfy
`|k| ≤ n`). -/
def n25_gθ (a c : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦
  ∑ k ∈ Icc (-(n : ℤ)) n, if n25_ge a c k = n then (-1) ^ k.natAbs else 0

lemma n25_ge_two_mul (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self k))

lemma n25_ge_abs {a c : ℕ} (hc : 0 < c) (hca : c < a) (k : ℤ) : |k| ≤ n25_ge a c k := by
  rw [n25_ge]
  have h2 := n25_ge_two_mul k
  set T := k * (k - 1) / 2
  have ha : (c : ℤ) + 1 ≤ a := by exact_mod_cast hca
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases abs_cases k with ⟨hk, hk0⟩ | ⟨hk, hk0⟩ <;> rw [hk]
  · have hT : 0 ≤ T := by
      rcases hk0.eq_or_lt with h | h
      · rw [← h] at h2; omega
      · nlinarith
    nlinarith
  · have hT : -k ≤ T := by nlinarith
    nlinarith

lemma n25_ge_nat (a c r : ℕ) : (n25_ge a c r).toNat = a * r.choose 2 + c * r := by
  have h := n12_two_mul_choose r
  have h' : (2 * (r.choose 2 : ℤ) + r : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast h
  have e : (r : ℤ) * (r - 1) / 2 = r.choose 2 :=
    Int.ediv_eq_of_eq_mul_right two_ne_zero (by linear_combination -h')
  have e2 : n25_ge a c r = ((a * r.choose 2 + c * r : ℕ) : ℤ) := by
    rw [n25_ge, e]
    push_cast
    ring
  rw [e2, Int.toNat_natCast]

lemma n25_ge_neg {a c : ℕ} (hca : c ≤ a) (r : ℕ) :
    (n25_ge a c (-r)).toNat = a * r.choose 2 + (a - c) * r := by
  have h := n12_two_mul_choose r
  have h' : (2 * (r.choose 2 : ℤ) + r : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast h
  have e : -(r : ℤ) * (-r - 1) / 2 = r.choose 2 + r :=
    Int.ediv_eq_of_eq_mul_right two_ne_zero (by linear_combination -h')
  have e2 : n25_ge a c (-r) = ((a * r.choose 2 + (a - c) * r : ℕ) : ℤ) := by
    rw [n25_ge, e]
    push_cast [Nat.cast_sub hca]
    ring
  rw [e2, Int.toNat_natCast]

/-! ## Evaluation of the theta series -/

variable {Q : ℂ}

lemma n25_glev_sign (Q : ℂ) (m e : ℕ) :
    LEv (n25_gL (C ((-1) ^ m) * X ^ e)) Q ((-1) ^ m * Q ^ e) (‖Q‖ ^ e) := by
  have hX : LEv (n25_gL (X ^ e)) Q (Q ^ e) (‖Q‖ ^ e) := by
    rw [map_pow, n25_gL_X]
    exact LEv.X_pow Q e
  rcases neg_one_pow_eq_or ℤ m with h | h
  · have h' : (-1 : ℂ) ^ m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h
    rw [h, h', map_one, one_mul, one_mul]
    exact hX
  · have h' : (-1 : ℂ) ^ m = -1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h
    rw [h, h', map_neg, map_one, neg_one_mul, neg_one_mul, map_neg]
    exact hX.neg

/-- Jacobi's triple product with natural exponents:
`Σ_{k∈ℤ} (−1)^k Q^{a·k(k−1)/2 + c·k} = j(Q^c; Q^a)` for `0 < |Q| < 1`, `0 < c < a`. -/
theorem n25_gθ_hasSum {a c : ℕ} (hc : 0 < c) (hca : c < a) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k.natAbs * Q ^ (n25_ge a c k).toNat)
      (jTheta (Q ^ a) (Q ^ c)) := by
  have hJ := hasSum_jTheta (pow_ne_zero a hQ0)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)) (pow_ne_zero c hQ0)
  refine hJ.congr_fun fun k ↦ ?_
  have e1 : (-1 : ℂ) ^ k = (-1) ^ k.natAbs := by
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, Int.natAbs_natCast]
    · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, inv_neg_one]
  have e2 : ((n25_ge a c k).toNat : ℤ) = a * zChoose2 k + c * k := by
    rw [Int.toNat_of_nonneg ((abs_nonneg k).trans (n25_ge_abs hc hca k))]
    rfl
  rw [e1, mul_assoc, ← zpow_natCast Q a, ← zpow_mul, ← zpow_natCast Q c, ← zpow_mul,
    ← zpow_add₀ hQ0, ← e2, zpow_natCast]

/-- `Σ_{k∈ℤ} (−1)^k q^{a·k(k−1)/2 + c·k} ∈ ℤ⟦X⟧` evaluates to `j(Q^c; Q^a)` for
`0 < |Q| < 1`. -/
theorem n25_gθ_ev {a c : ℕ} (hc : 0 < c) (hca : c < a) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    n25_gEv (n25_gθ a c) Q (jTheta (Q ^ a) (Q ^ c)) := by
  have hge := n25_ge_abs hc hca
  have hρ0 := norm_nonneg Q
  refine (n25_gEv_sum (F := n25_gθ a c) (Q := Q)
    (t := fun k : ℤ ↦ C ((-1) ^ k.natAbs) * X ^ (n25_ge a c k).toNat)
    (v := fun k ↦ (-1) ^ k.natAbs * Q ^ (n25_ge a c k).toNat)
    (B := fun k ↦ ‖Q‖ ^ (n25_ge a c k).toNat)
    (fun n ↦ ?_) (fun k ↦ n25_glev_sign Q _ _) ?_).congr (n25_gθ_hasSum hc hca hQ0 hQ).tsum_eq
  · rw [n25_gθ, coeff_mk]
    have hk : ∀ k : ℤ, coeff n (C ((-1) ^ k.natAbs) * X ^ (n25_ge a c k).toNat) =
        if n25_ge a c k = n then (-1) ^ k.natAbs else 0 := fun k ↦ by
      have h0 := (abs_nonneg k).trans (hge k)
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hn : n25_ge a c k = n
      · rw [ite_eq_left hn, ite_eq_left (by omega), mul_one]
      · rw [ite_eq_right hn, ite_eq_right (by omega), mul_zero]
    simp only [hk]
    refine hasSum_sum_of_ne_finset_zero fun k hk' ↦ ite_eq_right fun h ↦ hk' ?_
    rw [mem_Icc]
    exact abs_le.1 ((hge k).trans h.le)
  · have hs : Summable fun k : ℤ ↦ ‖Q‖ ^ k.natAbs := by
      refine Summable.of_nat_of_neg ?_ ?_ <;>
        simpa using summable_geometric_of_lt_one hρ0 hQ
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hρ0 _) (fun k ↦ ?_) hs
    refine pow_le_pow_of_le_one hρ0 hQ.le ?_
    have h1 := hge k
    rw [← Int.natCast_natAbs] at h1
    omega

/-! ## `θ₄` -/

/-- The coefficients of `n25_gθ 2 1 = Σ_k (−1)^k q^{k²}` are those of `θ₄(0, q)`. -/
lemma n25_gθ_two_one : n25_gθ 2 1 = PowerSeries.mk n25_θ4c := by
  ext n
  rw [n25_gθ, coeff_mk, coeff_mk]
  have hge : ∀ k : ℤ, n25_ge 2 1 k = k ^ 2 := fun k ↦ by
    rw [n25_ge]
    push_cast
    linear_combination n25_ge_two_mul k
  simp only [hge]
  rw [n25_θ4c]
  split_ifs with h0 hsq
  · subst h0
    simp
  · obtain ⟨s, rfl⟩ := hsq
    have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ h0 (by rw [h])
    rw [Nat.sqrt_eq, ← sum_filter]
    have hf : (Icc (-((s * s : ℕ) : ℤ)) (s * s : ℕ)).filter (fun k : ℤ ↦ k ^ 2 = ((s * s : ℕ) : ℤ))
        = {(s : ℤ), -(s : ℤ)} := by
      ext k
      simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, hk⟩
        refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
        rw [hk, Nat.cast_mul, sq]
      · have h1 : (s : ℤ) ≤ ((s * s : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_mul_self s
        have h2 : (0 : ℤ) < s := by exact_mod_cast hs
        rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, ?_⟩ <;> push_cast <;> ring
    rw [hf, sum_pair (by omega), Int.natAbs_neg, Int.natAbs_natCast]
    ring
  · refine sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hsq ⟨k.natAbs, ?_⟩
    have h1 : ((k.natAbs * k.natAbs : ℕ) : ℤ) = k * k := by
      rw [Nat.cast_mul]
      exact Int.natAbs_mul_self' k
    have h2 : ((n : ℕ) : ℤ) = ((k.natAbs * k.natAbs : ℕ) : ℤ) := by rw [h1, ← h]; ring
    exact_mod_cast h2

/-! ## The Rogers–Ramanujan identities and `θ₄ψ` -/

/-- **The first Rogers–Ramanujan identity**: `(Q; Q)_∞ Σ_n Q^{n²}/(Q; Q)_n = j(Q²; Q⁵)`. -/
theorem n25_gRR1 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    (Q; Q)_∞ * n6_c101_G Q = jTheta (Q ^ 5) (Q ^ 2) := by
  have hne := QSeries.Analytic.qPochhammerInf_self_ne_zero hQ
  rw [n6_c101_G, (hasSum_rr_first_bailey hQ).1.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hne,
    one_mul]
  have hJ := n25_gθ_hasSum (a := 5) (c := 2) (by norm_num) (by norm_num) hQ0 hQ
  have h2 := hJ.nat_add_neg.sub
    (hasSum_ite_eq (0 : ℕ) ((-1 : ℂ) ^ (0 : ℤ).natAbs * Q ^ (n25_ge 5 2 0).toNat))
  rw [add_sub_cancel_right] at h2
  refine (h2.congr_fun fun r ↦ ?_).tsum_eq
  rcases r with _ | r
  · simp [αt₁, α₁, n25_ge]
  · have hr := n12_two_mul_choose (r + 1)
    rw [n25_ge_nat, n25_ge_neg (by norm_num), ite_eq_right (Nat.succ_ne_zero r), sub_zero,
      Int.natAbs_neg, Int.natAbs_natCast, αt₁, α₁, ite_eq_right (Nat.succ_ne_zero r), ← hr]
    ring

/-- **The second Rogers–Ramanujan identity**: `(Q; Q)_∞ Σ_n Q^{n²+n}/(Q; Q)_n = j(Q; Q⁵)`. -/
theorem n25_gRR2 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    (Q; Q)_∞ * n6_c101_H Q = jTheta (Q ^ 5) Q := by
  have hne := QSeries.Analytic.qPochhammerInf_self_ne_zero hQ
  have h1Q : 1 - Q ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.1 h, norm_one] at hQ
    exact lt_irrefl _ hQ
  have hJ := n25_gθ_hasSum (a := 5) (c := 1) (by norm_num) (by norm_num) hQ0 hQ
  rw [pow_one] at hJ
  have h2 := ((Equiv.neg ℤ).hasSum_iff.2 hJ).nat_add_neg_add_one
  have h3 : HasSum (fun r : ℕ ↦ Q ^ r * Q ^ r ^ 2 * αt₂ Q r) ((1 - Q)⁻¹ * jTheta (Q ^ 5) Q) := by
    refine (h2.mul_left (1 - Q)⁻¹).congr_fun fun r ↦ ?_
    have hr := n12_two_mul_choose r
    have hq : (1 - Q) * qInt Q (2 * r + 1) = 1 - Q ^ (2 * r + 1) := one_sub_mul_qInt
    have hc2 : (r + 1).choose 2 = r.choose 2 + r := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    simp only [Function.comp, Equiv.neg_apply, neg_neg]
    rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, n25_ge_nat,
      n25_ge_neg (by norm_num), Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast,
      hc2, αt₂, ← hr]
    field_simp
    linear_combination (Q ^ r * Q ^ (2 * r.choose 2 + r) *
      ((-1) ^ r * Q ^ (2 * r.choose 2 + r + r + r.choose 2))) * hq
  rw [n6_c101_H, (hasSum_rr_second_bailey hQ).1.tsum_eq, h3.tsum_eq]
  field_simp

/-- `θ₄(0, Q)ψ(Q) = (Q; Q)_∞ (Q²; Q²)_∞`, with `θ₄(0, Q) = j(Q; Q²)` and
`ψ(Q) = (Q²; Q²)_∞/(Q; Q²)_∞`. -/
lemma n25_gθ4_psi (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    jTheta (Q ^ 2) Q * ramPsi Q = (Q; Q)_∞ * (Q ^ 2; Q ^ 2)_∞ := by
  have h5 := n11_poch_odd_ne_zero hQ
  have h2 := qPochhammerInf_split_sq Q hQ
  rw [← pow_two] at h2
  rw [jTheta, ramPsi, h2, show Q ^ 2 / Q = Q by field_simp]
  field_simp

end MockTheta.N25
