module

public import MockTheta.N77U4Core
public import QSeries.Analytic.QPochhammerInfSplit
import Mathlib.Tactic

/-!
# v282 Theorem 324: the unary-theta closed forms of `B₀(1; q)` and `B₀(q; q)`

For `0 < |q| < 1`:
`Σ_{k∈ℤ} q^{k²}/(−q; q)_k = (q²; q²)_∞/(q; q)_∞³ · Σ_{n∈ℤ} (10n + 1)q^{n(5n+1)/2}` and
`Σ_{k∈ℤ} q^{k²+k}/(−q; q)_k = (q²; q²)_∞/(q; q)_∞³ · Σ_{n∈ℤ} (10n + 3)q^{n(5n+3)/2}`
(`n77_u4_thm324`), with the Bajpai bridge identities of `MockTheta/N77U3Bridge.lean`.

The proof is modular-free (the text's uses Lemma P393 and Sturm's bound). The three theta-series
identities `E1`–`E3` of `MockTheta/N77U4Core.lean` become, by Jacobi's triple product and
Jacobi's identity `J = (q; q)_∞³`, with `a = G(q⁴)`, `b = H(q⁴)`, `A = G(−q)`, `B = H(−q)`,
`g = G(q)`, `h = H(q)`:
`(q;q)³ϑ₄(q²) = (q⁴;q⁴)(aR₁ − qbR₃)`, `2(q;q)³C = (−q;−q)(AR₃ − BR₁)` and
`ψ(q)ϑ₄(q²) = (q⁴;q⁴)(q;q)(ag + qbh)`; with the bridges (`aA − qbB = (q; q²)_∞²`) and Watson's
two-term forms (Theorem 323 (2)) they give `R₁`, `R₃`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Identities

variable {q : ℂ}

/-! ### Jacobi's identity over `ℤ` -/

lemma n77_u4_choose_cast (n : ℕ) : (n : ℤ) * ((n : ℤ) + 1) / 2 = (((n + 1).choose 2 : ℕ) : ℤ) := by
  have hN : (n + 1).choose 2 * 2 = (n + 1) * n := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (by
      have := Nat.even_mul_succ_self n; rw [mul_comm]; exact this.two_dvd)
  have hZ := n77_u4_half (Int.even_mul_succ_self (n : ℤ))
  have hN' : (((n + 1).choose 2 : ℕ) : ℤ) * 2 = ((n : ℤ) + 1) * n := by exact_mod_cast hN
  ring_nf at hZ hN' ⊢
  omega

/-- **Jacobi's identity**: `J = Σ_{n∈ℤ} (−1)ⁿ(n + 1)q^{n(n+1)/2} = (q; q)_∞³`. -/
lemma n77_u4_J_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_u4_J q = (q; q)_∞ ^ 3 := by
  set f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * ((n + 1 : ℤ) : ℂ) * q ^ (n * (n + 1) / 2)
  have hs : Summable f := (n77_u4_summ_J hq0 hq).of_norm
  have hs1 : Summable fun n : ℕ ↦ f n := hs.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ ↦ f (-(n + 1)) :=
    hs.comp_injective fun a b h ↦ by simpa using h
  have hterm : ∀ n : ℕ, f n + f (-(n + 1)) = (-1) ^ n * (2 * n + 1) * q ^ (n + 1).choose 2 := by
    intro n
    simp only [f]
    rw [show (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) by ring,
      n77_u4_choose_cast, zpow_natCast,
      n77_u4_negpow (m := -((n : ℤ) + 1)) (m' := (n : ℤ) + 1) (by omega),
      zpow_add_one₀ (by norm_num), zpow_natCast]
    push_cast
    simp only [zpow_natCast]
    ring
  have h1 := (hs1.hasSum.add hs2.hasSum).unique
    ((hasSum_jacobi_cube hq).congr_fun fun n ↦ hterm n)
  have h2 := HasSum.of_nat_of_neg_add_one hs1.hasSum hs2.hasSum
  rw [h1] at h2
  exact h2.tsum_eq

/-! ### Theta constants as products -/

lemma n77_u4_pz (a : ℕ) (m : ℤ) : (q ^ a) ^ m = q ^ ((a : ℤ) * m) := by
  rw [← zpow_natCast, ← zpow_mul]

lemma n77_u4_jtp {q₀ t : ℂ} (hq₀ : q₀ ≠ 0) (h : ‖q₀‖ < 1) (ht : t ≠ 0) (f : ℤ → ℂ)
    (hf : ∀ n : ℤ, (-1) ^ n * q₀ ^ zChoose2 n * t ^ n = f n) :
    ∑' n, f n = (q₀; q₀)_∞ * (t; q₀)_∞ * (q₀ / t; q₀)_∞ := by
  rw [← (hasSum_jacobi_triple hq₀ h ht).tsum_eq]
  exact tsum_congr fun n ↦ (hf n).symm

lemma n77_u4_norm_pow_lt (hq : ‖q‖ < 1) (a : ℕ) (ha : a ≠ 0) : ‖q ^ a‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha

lemma n77_u4_negq_zpow (n : ℤ) : (-q) ^ n = (-1) ^ n * q ^ n := by
  rw [neg_eq_neg_one_mul, mul_zpow]

lemma n77_u4_negpow_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

/-- `ϑ₄(q²) = (q⁴; q⁴)_∞(q²; q⁴)_∞²`. -/
lemma n77_u4_th4b_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_th4b q = (q ^ 4; q ^ 4)_∞ * (q ^ 2; q ^ 4)_∞ ^ 2 := by
  rw [n77_u4_th4b, n77_u4_jtp (pow_ne_zero 4 hq0) (n77_u4_norm_pow_lt hq 4 (by norm_num))
    (pow_ne_zero 2 hq0), show q ^ 4 / q ^ 2 = q ^ 2 by field_simp]
  · ring
  · intro n
    rw [n77_u4_pz, n77_u4_pz, mul_assoc, ← zpow_add₀ hq0]
    congr 2
    have := zChoose2_mul_two n
    push_cast
    linear_combination 2 * this

/-- `C = Σ(−1)ˢq^{2s²+s} = (q⁴; q⁴)_∞(q; q²)_∞`. -/
lemma n77_u4_C_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_C q = (q ^ 4; q ^ 4)_∞ * (q; q ^ 2)_∞ := by
  have hs := qPochhammerInf_split_an q (n77_u4_norm_pow_lt hq 2 (by norm_num))
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q * q ^ 2 = q ^ 3 by ring] at hs
  rw [n77_u4_C, n77_u4_jtp (pow_ne_zero 4 hq0) (n77_u4_norm_pow_lt hq 4 (by norm_num))
    (pow_ne_zero 3 hq0), show q ^ 4 / q ^ 3 = q by field_simp, hs]
  · ring
  · intro n
    rw [n77_u4_pz, n77_u4_pz, mul_assoc, ← zpow_add₀ hq0]
    congr 2
    have := zChoose2_mul_two n
    push_cast
    linear_combination 2 * this

/-- `Σ_n q^{n(n+1)/2} = 2(q; q)_∞(−q; q)_∞²`. -/
lemma n77_u4_T1_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_T1 q = 2 * (q; q)_∞ * (-q; q)_∞ ^ 2 := by
  have h1 := qPochhammerInf_eq_one_sub_mul (-1 : ℂ) hq
  rw [neg_one_mul] at h1
  rw [n77_u4_T1, n77_u4_jtp hq0 hq (neg_ne_zero.2 hq0), show q / -q = -1 by field_simp, h1]
  · ring
  · intro n
    rw [n77_u4_negq_zpow (q := q), mul_assoc, mul_left_comm (q ^ zChoose2 n), ← mul_assoc,
      n77_u4_negpow_sq, one_mul, ← zpow_add₀ hq0]
    congr 1
    have := zChoose2_mul_two n
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
    ring_nf at this hm ⊢
    omega

/-- `ϑ₃(q) = (q²; q²)_∞(−q; q²)_∞²`. -/
lemma n77_u4_th3_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_th3 q = (q ^ 2; q ^ 2)_∞ * (-q; q ^ 2)_∞ ^ 2 := by
  rw [n77_u1_th3, n77_u4_jtp (pow_ne_zero 2 hq0) (n77_u4_norm_pow_lt hq 2 (by norm_num))
    (neg_ne_zero.2 hq0), show q ^ 2 / -q = -q by field_simp]
  · ring
  · intro n
    rw [n77_u4_negq_zpow (q := q), n77_u4_pz, mul_assoc, mul_left_comm (q ^ _), ← mul_assoc,
      n77_u4_negpow_sq, one_mul, ← zpow_add₀ hq0]
    congr 1
    have := zChoose2_mul_two n
    push_cast
    linear_combination this

/-- `2ψ(q²) = 2(q²; q²)_∞(−q²; q²)_∞²`. -/
lemma n77_u4_psi_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_psi (q ^ 2) = (q ^ 2; q ^ 2)_∞ * (-q ^ 2; q ^ 2)_∞ ^ 2 := by
  have h2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  have h1 := qPochhammerInf_eq_one_sub_mul (-1 : ℂ) h2
  rw [neg_one_mul] at h1
  have hT := n77_u1_th1_one hq
  rw [n77_u1_Th1, n77_u4_jtp (pow_ne_zero 2 hq0) h2 (neg_ne_zero.2 (pow_ne_zero 2 hq0)),
    show q ^ 2 / -q ^ 2 = -1 by field_simp, h1] at hT
  · linear_combination -hT / 2
  · intro n
    rw [n77_u4_negq_zpow (q := q ^ 2), n77_u4_pz, n77_u4_pz, mul_assoc,
      mul_left_comm (q ^ _), ← mul_assoc, n77_u4_negpow_sq, one_mul, one_zpow, one_mul,
      ← zpow_add₀ hq0]
    congr 1
    have := zChoose2_mul_two n
    push_cast
    linear_combination this

/-- `Σ(−1)ⁿQ^{n(5n+1)/2} = (Q; Q)_∞G(Q)`. -/
lemma n77_u4_AG (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (5 * n + 1) / 2) = (Q; Q)_∞ * n77_u1_G Q := by
  have h5 := norm_pow_five_lt_one hQ
  have n1 := qPochhammerInf_ne_zero_of_norm_lt hQ h5
  have n4 := qPochhammerInf_ne_zero_of_norm_lt (n77_u4_norm_pow_lt hQ 4 (by norm_num)) h5
  rw [(hasSum_rr_theta_one hQ0 hQ).tsum_eq, qPochhammerInf_split_five Q hQ, n77_u1_G]
  rw [show Q * Q = Q ^ 2 by ring, show Q * Q ^ 2 = Q ^ 3 by ring,
    show Q * Q ^ 3 = Q ^ 4 by ring, show Q * Q ^ 4 = Q ^ 5 by ring]
  field_simp

/-- `Σ(−1)ⁿQ^{n(5n+3)/2} = (Q; Q)_∞H(Q)`. -/
lemma n77_u4_AH (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (5 * n + 3) / 2) = (Q; Q)_∞ * n77_u1_H Q := by
  have h5 := norm_pow_five_lt_one hQ
  have n2 := qPochhammerInf_ne_zero_of_norm_lt (n77_u4_norm_pow_lt hQ 2 (by norm_num)) h5
  have n3 := qPochhammerInf_ne_zero_of_norm_lt (n77_u4_norm_pow_lt hQ 3 (by norm_num)) h5
  rw [(hasSum_rr_theta_two hQ0 hQ).tsum_eq, qPochhammerInf_split_five Q hQ, n77_u1_H]
  rw [show Q * Q = Q ^ 2 by ring, show Q * Q ^ 2 = Q ^ 3 by ring,
    show Q * Q ^ 3 = Q ^ 4 by ring, show Q * Q ^ 4 = Q ^ 5 by ring]
  field_simp

/-! ### The coefficient series as products -/

/-- `T(0, 2) = (q⁴; q⁴)_∞G(q⁴)`. -/
lemma n77_u4_S0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_T q 0 2 = (q ^ 4; q ^ 4)_∞ * n77_u1_G (q ^ 4) := by
  rw [← n77_u4_AG (q ^ 4) (pow_ne_zero 4 hq0) (n77_u4_norm_pow_lt hq 4 (by norm_num)), n77_u4_T]
  refine tsum_congr fun n ↦ ?_
  rw [n77_u4_pz]
  congr 2
  obtain ⟨m, hm⟩ := n77_u4_even_five n 1
  push_cast
  ring_nf at hm ⊢
  omega

/-- `T(1, −6) = q(q⁴; q⁴)_∞H(q⁴)`. -/
lemma n77_u4_S2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_T q 1 (-6) = q * ((q ^ 4; q ^ 4)_∞ * n77_u1_H (q ^ 4)) := by
  have h1 := n77_u4_T_shift hq0 (q := q) 0 (-6) 1
  have h2 := n77_u4_T_refl (q := q) 0 0 (-6)
  norm_num at h1 h2
  rw [h1, h2, ← n77_u4_AH (q ^ 4) (pow_ne_zero 4 hq0) (n77_u4_norm_pow_lt hq 4 (by norm_num)),
    n77_u4_T]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [n77_u4_pz]
  congr 2
  obtain ⟨m, hm⟩ := n77_u4_even_five n 2
  push_cast
  ring_nf at hm ⊢
  omega

lemma n77_u4_W1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_u4_W q 1 = (q; q)_∞ * n77_u1_G q := by
  rw [← n77_u4_AG q hq0 hq, n77_u4_W]
  refine tsum_congr fun n ↦ ?_
  ring_nf

lemma n77_u4_W2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_u4_W q 2 = (q; q)_∞ * n77_u1_H q := by
  rw [← n77_u4_AH q hq0 hq, n77_u4_W]
  refine tsum_congr fun n ↦ ?_
  ring_nf

/-- The bijection `ℤ ⊕ ℤ ≃ ℤ`, `t ↦ 2t`, `t ↦ 2t + 1`. -/
def n77_u4_eo : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun t ↦ 2 * t) (fun t ↦ 2 * t + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with t | t
    · change (if 2 * t % 2 = 0 then Sum.inl (2 * t / 2) else Sum.inr (2 * t / 2)) = Sum.inl t
      simp only [show 2 * t % 2 = 0 by omega, ↓reduceIte, Sum.inl.injEq]
      omega
    · change (if (2 * t + 1) % 2 = 0 then Sum.inl ((2 * t + 1) / 2)
        else Sum.inr ((2 * t + 1) / 2)) = Sum.inr t
      simp only [show ¬((2 * t + 1) % 2 = 0) by omega, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv n := by
    dsimp only
    split_ifs with h
    · simp only [Sum.elim_inl]; omega
    · simp only [Sum.elim_inr]; omega

lemma n77_u4_tsum_eo {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' t, f (2 * t) + ∑' t, f (2 * t + 1) := by
  have hs := hf.comp_injective n77_u4_eo.injective
  have h1 : Summable fun t : ℤ ↦ f (2 * t) := hs.comp_injective Sum.inl_injective
  have h2 : Summable fun t : ℤ ↦ f (2 * t + 1) := hs.comp_injective Sum.inr_injective
  have h := HasSum.sum (f := f ∘ n77_u4_eo) h1.hasSum h2.hasSum
  exact ((n77_u4_eo.hasSum_iff.1 h).tsum_eq)

lemma n77_u4_summ_negq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℤ) (hr : 0 ≤ r ∧ r ≤ 4) :
    Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * (-q) ^ (k * (5 * k + 2 * r - 1) / 2) :=
  (n77_u4_summ_W (q := -q) (neg_ne_zero.2 hq0) (by rwa [norm_neg]) r hr).of_norm

/-- `T(1, 7) − T(7, 17) = (−q; −q)_∞H(−q)`. -/
lemma n77_u4_c0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_T q 1 7 - n77_u4_T q 7 17 = (-q; -q)_∞ * n77_u1_H (-q) := by
  have hn0 : -q ≠ 0 := neg_ne_zero.2 hq0
  have hn : ‖-q‖ < 1 := by rwa [norm_neg]
  have hs := n77_u4_summ_negq hq0 hq 2 (by norm_num)
  rw [← n77_u4_AH (-q) hn0 hn]
  rw [show (fun n : ℤ ↦ (-1 : ℂ) ^ n * (-q) ^ (n * (5 * n + 3) / 2)) =
    fun n : ℤ ↦ (-1 : ℂ) ^ n * (-q) ^ (n * (5 * n + 2 * 2 - 1) / 2) by funext n; ring_nf]
  rw [n77_u4_tsum_eo hs]
  have r1 := n77_u4_T_refl (q := q) (-1) 0 3
  have r2 := n77_u4_T_refl (q := q) (-1) 4 13
  norm_num at r1 r2
  have e1 : ∑' t : ℤ, (-1 : ℂ) ^ (2 * t) * (-q) ^ (2 * t * (5 * (2 * t) + 2 * 2 - 1) / 2) =
      n77_u4_T q 0 3 := by
    rw [n77_u4_T]
    refine tsum_congr fun t ↦ ?_
    obtain ⟨m, hm⟩ := n77_u4_even_five (2 * t) 2
    have e : 2 * t * (5 * (2 * t) + 2 * 2 - 1) / 2 = 10 * t ^ 2 + 3 * t + 0 := by
      ring_nf at hm ⊢; omega
    rw [e, n77_u4_negq_zpow (q := q), ← mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 1
    exact n77_u4_negpow (by ring_nf; omega)
  have e2 : ∑' t : ℤ, (-1 : ℂ) ^ (2 * t + 1) *
      (-q) ^ ((2 * t + 1) * (5 * (2 * t + 1) + 2 * 2 - 1) / 2) = -n77_u4_T q 4 13 := by
    rw [n77_u4_T, ← tsum_neg]
    refine tsum_congr fun t ↦ ?_
    obtain ⟨m, hm⟩ := n77_u4_even_five (2 * t + 1) 2
    have e : (2 * t + 1) * (5 * (2 * t + 1) + 2 * 2 - 1) / 2 = 10 * t ^ 2 + 13 * t + 4 := by
      ring_nf at hm ⊢; omega
    rw [e, n77_u4_negq_zpow (q := q), ← mul_assoc, ← zpow_add₀ (by norm_num),
      n77_u4_negpow (m := 2 * t + 1 + (10 * t ^ 2 + 13 * t + 4)) (m' := t + 1)
        (by ring_nf; omega), zpow_add_one₀ (by norm_num)]
    ring
  rw [e1, e2, r1, r2]
  ring

/-- `T(0, −1) − T(2, 9) = (−q; −q)_∞G(−q)`. -/
lemma n77_u4_c2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_T q 0 (-1) - n77_u4_T q 2 9 = (-q; -q)_∞ * n77_u1_G (-q) := by
  have hn0 : -q ≠ 0 := neg_ne_zero.2 hq0
  have hn : ‖-q‖ < 1 := by rwa [norm_neg]
  have hs := n77_u4_summ_negq hq0 hq 1 (by norm_num)
  rw [← n77_u4_AG (-q) hn0 hn]
  rw [show (fun n : ℤ ↦ (-1 : ℂ) ^ n * (-q) ^ (n * (5 * n + 1) / 2)) =
    fun n : ℤ ↦ (-1 : ℂ) ^ n * (-q) ^ (n * (5 * n + 2 * 1 - 1) / 2) by funext n; ring_nf]
  rw [n77_u4_tsum_eo hs]
  have r1 := n77_u4_T_refl (q := q) 0 0 (-1)
  have r2 := n77_u4_T_refl (q := q) (-1) 3 11
  norm_num at r1 r2
  have e1 : ∑' t : ℤ, (-1 : ℂ) ^ (2 * t) * (-q) ^ (2 * t * (5 * (2 * t) + 2 * 1 - 1) / 2) =
      n77_u4_T q 0 1 := by
    rw [n77_u4_T]
    refine tsum_congr fun t ↦ ?_
    obtain ⟨m, hm⟩ := n77_u4_even_five (2 * t) 1
    have e : 2 * t * (5 * (2 * t) + 2 * 1 - 1) / 2 = 10 * t ^ 2 + 1 * t + 0 := by
      ring_nf at hm ⊢; omega
    rw [e, n77_u4_negq_zpow (q := q), ← mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 1
    exact n77_u4_negpow (by ring_nf; omega)
  have e2 : ∑' t : ℤ, (-1 : ℂ) ^ (2 * t + 1) *
      (-q) ^ ((2 * t + 1) * (5 * (2 * t + 1) + 2 * 1 - 1) / 2) = n77_u4_T q 3 11 := by
    rw [n77_u4_T]
    refine tsum_congr fun t ↦ ?_
    obtain ⟨m, hm⟩ := n77_u4_even_five (2 * t + 1) 1
    have e : (2 * t + 1) * (5 * (2 * t + 1) + 2 * 1 - 1) / 2 = 10 * t ^ 2 + 11 * t + 3 := by
      ring_nf at hm ⊢; omega
    rw [e, n77_u4_negq_zpow (q := q), ← mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 1
    exact n77_u4_negpow (by ring_nf; omega)
  rw [e1, e2, r1, r2]
  ring

/-! ### Theorem 324 -/

/-- The `q`-Pochhammer relations used in the final elimination. -/
lemma n77_u4_poch_rel (hq : ‖q‖ < 1) :
    (q; q)_∞ = (q; q ^ 2)_∞ * (q ^ 2; q ^ 2)_∞ ∧
    (q ^ 2; q ^ 2)_∞ = (q ^ 2; q ^ 4)_∞ * (q ^ 4; q ^ 4)_∞ ∧
    (q; q ^ 2)_∞ * (-q; q)_∞ = 1 ∧
    (q; q ^ 2)_∞ * (-q; q ^ 2)_∞ = (q ^ 2; q ^ 4)_∞ ∧
    (-q; -q)_∞ = (-q; q ^ 2)_∞ * (q ^ 2; q ^ 2)_∞ ∧
    (q ^ 2; q ^ 4)_∞ * (-q ^ 2; q ^ 2)_∞ = 1 := by
  have h2 := n77_u4_norm_pow_lt hq 2 (by norm_num)
  refine ⟨?_, ?_, n77_u1_odd_poch hq, ?_, ?_, ?_⟩
  · rw [qPochhammerInf_split_an q hq, show q * q = q ^ 2 by ring]
  · rw [qPochhammerInf_split_an (q ^ 2) h2, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show q ^ 2 * q ^ 2 = q ^ 4 by ring]
  · rw [qPochhammerInf_mul_neg_an q h2, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  · rw [qPochhammerInf_split_an (-q) (by rwa [norm_neg]), show (-q) ^ 2 = q ^ 2 by ring,
      show -q * -q = q ^ 2 by ring]
  · have := n77_u1_odd_poch (q := q ^ 2) h2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at this

/-- The final elimination, as pure algebra in the atoms `P = (q; q)_∞`, `P₂ = (q²; q²)_∞`,
`P₋ = (−q; q)_∞`, `m₂ = (−q²; q²)_∞`, `y = (−q; q²)_∞`, `K = (−q; −q)_∞`, `u = (q; q²)_∞`,
`v = (q²; q⁴)_∞`, `w = (q⁴; q⁴)_∞` and
`a, b, A, B, g, h = G(q⁴), H(q⁴), G(−q), H(−q), G(q), H(q)`. -/
lemma n77_u4_alg {P P2 Pm m2 y K u v w q a b A B g h R1 R3 B1 Bq : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hP : P = u * P2) (hP2 : P2 = v * w) (hum : u * Pm = 1) (huy : u * y = v) (hK : K = y * P2)
    (hvm : v * m2 = 1)
    (E1 : P ^ 3 * (w * v ^ 2) = w * a * R1 - q * (w * b) * R3)
    (E2 : 2 * P ^ 3 * (w * u) = K * A * R3 - K * B * R1)
    (E3 : 2 * P * Pm ^ 2 * (w * v ^ 2) = 2 * (w * a) * (P * g) + 2 * (q * (w * b)) * (P * h))
    (br1 : P2 * y ^ 2 * A - P / Pm * g = 2 * q * (P2 * m2 ^ 2) * b)
    (br2 : P2 * y ^ 2 * B + P / Pm * h = 2 * (P2 * m2 ^ 2) * a)
    (b1 : B1 = P2 * y ^ 2 * A + 2 * q * (P2 * m2 ^ 2) * b)
    (b2 : Bq = P2 * y ^ 2 * B + 2 * (P2 * m2 ^ 2) * a) :
    B1 = P2 / P ^ 3 * R1 ∧ Bq = P2 / P ^ 3 * R3 := by
  have ePm : Pm = u⁻¹ := eq_inv_of_mul_eq_one_right hum
  have em2 : m2 = v⁻¹ := eq_inv_of_mul_eq_one_right hvm
  have ey : y = v / u := by rw [← huy]; field_simp
  subst ePm em2 ey hP2
  subst hP hK
  have hE3 : a * g + q * b * h = v ^ 2 / u ^ 2 := by
    field_simp at E3
    rw [eq_div_iff (pow_ne_zero 2 hu)]
    linear_combination -E3
  have hdet : v * w * (v / u) ^ 2 * (a * A - q * b * B) =
      u * (v * w) / u⁻¹ * (a * g + q * b * h) := by
    linear_combination a * br1 - q * b * br2
  rw [hE3] at hdet
  have hD : a * A - q * b * B = u ^ 2 := by
    field_simp at hdet
    linear_combination hdet
  set K := v / u * (v * w) with hKdef
  have hK0 : K ≠ 0 := by simp [hKdef, hu, hv, hw]
  have hR1 : K * w * u ^ 2 * R1 = K * A * ((u * (v * w)) ^ 3 * w * v ^ 2) +
      q * w * b * (2 * (u * (v * w)) ^ 3 * w * u) := by
    linear_combination (-(K * A)) * E1 - q * w * b * E2 - K * w * R1 * hD
  have hR3 : K * w * u ^ 2 * R3 = K * B * ((u * (v * w)) ^ 3 * w * v ^ 2) +
      w * a * (2 * (u * (v * w)) ^ 3 * w * u) := by
    linear_combination (-(K * B)) * E1 - w * a * E2 - K * w * R3 * hD
  have e1 : R1 = (K * A * ((u * (v * w)) ^ 3 * w * v ^ 2) +
      q * w * b * (2 * (u * (v * w)) ^ 3 * w * u)) / (K * w * u ^ 2) := by
    rw [← hR1]; field_simp
  have e3 : R3 = (K * B * ((u * (v * w)) ^ 3 * w * v ^ 2) +
      w * a * (2 * (u * (v * w)) ^ 3 * w * u)) / (K * w * u ^ 2) := by
    rw [← hR3]; field_simp
  rw [b1, b2, e1, e3, hKdef]
  constructor <;> field_simp

/-- **v282 Theorem 324** (unary-theta closed forms). For `0 < |q| < 1`:
`Σ_{k∈ℤ} q^{k²}/(−q; q)_k = f₀(q) + 2ψ₀(q) = (q²; q²)_∞/(q; q)_∞³·Σ_{n∈ℤ} (10n + 1)q^{n(5n+1)/2}`,
`Σ_{k∈ℤ} q^{k²+k}/(−q; q)_k = f₁(q) + 2ψ₁(q) = (q²; q²)_∞/(q; q)_∞³·Σ_{n∈ℤ} (10n + 3)q^{n(5n+3)/2}`,
and the Bajpai bridge identities `ϑ₃(0, q)G(−q) − ϑ₄(0, q)G(q) = 2qψ(q²)H(q⁴)`,
`ϑ₃(0, q)H(−q) + ϑ₄(0, q)H(q) = 2ψ(q²)G(q⁴)`.

Scope: complex `q` with `0 < |q| < 1`; `Σ_{k∈ℤ} q^{k²}/(−q; q)_k = n77_u1_B0 1 q`,
`Σ_{k∈ℤ} q^{k²+k}/(−q; q)_k = n77_u1_B0 q q`, `f₀ = f(1; q)`, `ψ₀ = qF(q; q)`, `f₁ = f(q; q)`,
`ψ₁ = F(1; q)` as in Theorem 323, `G`, `H` as products. The proof is modular-free (theta-series
regrouping, Jacobi's triple product and identity, Theorem 323 (2) and the bridge identities), so
Lemma P393 and Sturm's bound are not used; the reading as formal power series in `q` is not
stated separately.
[formalises: v282 Theorem 324] -/
theorem n77_u4_thm324 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_B0 1 q = n77_u1_f 1 q + 2 * (q * n21_F q q) ∧
    n77_u1_B0 1 q = (q ^ 2; q ^ 2)_∞ / (q; q)_∞ ^ 3 *
      ∑' n : ℤ, ((10 * n + 1 : ℤ) : ℂ) * q ^ (n * (5 * n + 1) / 2) ∧
    n77_u1_B0 q q = n77_u1_f q q + 2 * n21_F q 1 ∧
    n77_u1_B0 q q = (q ^ 2; q ^ 2)_∞ / (q; q)_∞ ^ 3 *
      ∑' n : ℤ, ((10 * n + 3 : ℤ) : ℂ) * q ^ (n * (5 * n + 3) / 2) ∧
    n77_u1_th3 q * n77_u1_G (-q) - n77_u3_th4 q * n77_u1_G q =
      2 * q * n77_u1_psi (q ^ 2) * n77_u1_H (q ^ 4) ∧
    n77_u1_th3 q * n77_u1_H (-q) + n77_u3_th4 q * n77_u1_H q =
      2 * n77_u1_psi (q ^ 2) * n77_u1_G (q ^ 4) := by
  obtain ⟨b1, b1', b2, b2'⟩ := n77_u1_thm323_2 hq0 hq
  obtain ⟨br1, br2⟩ := n77_u3_bridges hq0 hq
  refine ⟨b1, ?_, b2, ?_, br1, br2⟩ <;> clear b1 b2
  all_goals
    have E1 := n77_u4_E1 hq0 hq
    have E2 := n77_u4_E2 hq0 hq
    have E3 := n77_u4_E3 hq0 hq
    rw [n77_u4_J_eq hq0 hq, n77_u4_th4b_eq hq0 hq, n77_u4_S0 hq0 hq, n77_u4_S2 hq0 hq] at E1
    rw [n77_u4_J_eq hq0 hq, n77_u4_C_eq hq0 hq, n77_u4_c0 hq0 hq, n77_u4_c2 hq0 hq] at E2
    rw [n77_u4_T1_eq hq0 hq, n77_u4_th4b_eq hq0 hq, n77_u4_S0 hq0 hq, n77_u4_S2 hq0 hq,
      n77_u4_W1 hq0 hq, n77_u4_W2 hq0 hq] at E3
    rw [n77_u4_th3_eq hq0 hq, n77_u3_th4_eq hq, n77_u4_psi_eq hq0 hq] at br1 br2
    rw [n77_u4_th3_eq hq0 hq, n77_u4_psi_eq hq0 hq] at b1' b2'
    obtain ⟨hP, hP2, hum, huy, hK, hvm⟩ := n77_u4_poch_rel hq
    have hw : (q ^ 4; q ^ 4)_∞ ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt (n77_u4_norm_pow_lt hq 4 (by norm_num))
        (n77_u4_norm_pow_lt hq 4 (by norm_num))
    have := n77_u4_alg (left_ne_zero_of_mul_eq_one hum) (left_ne_zero_of_mul_eq_one hvm) hw
      hP hP2 hum huy hK hvm E1 E2 E3 br1 br2 b1' b2'
    first | exact this.1 | exact this.2

end MockTheta.N77
