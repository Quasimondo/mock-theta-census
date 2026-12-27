module

public import MockTheta.N77AD1Thm335
import Mathlib.Tactic

/-!
# v288 Theorem 336: the convergent-both-sides series `H⋆`, `𝒞₁⋆`, `𝒞₂⋆`

`H⋆(x; q) = H(x; q) + (H⁽²⁾(x; q) − H(x; q))(−x⁻¹ + (1 + x)x⁻²g₃,₃(−x⁻¹; q))` for `|x| = 1`,
`x ≠ ±1`. Inside, `H⋆ = H` (Lemma P408 (1)). Outside, BFR Theorem 3.2 `(3.3)` is
`n77_ac2_lemmaP405_b` (`g₃,₃(w⁻¹; 1/q) = ψ₁(w; q)`, formalised), BFR Theorem 4.1 is not needed
(Lemma P408 (1) is proved directly), the Remark `ψ₄(x) = x⁻¹ − x⁻² + x⁻³ψ₁(−x)` is proved
termwise (`n77_ad1_psi4_psi1`), and BFR Theorem 4.2 `(4.6)` remains a hypothesis
(`n77_ad1_BFR46`, through Theorem 335 (1)).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

/-- `H⋆(x; p) = H(x; p) + (H⁽²⁾(x; p) − H(x; p))(−x⁻¹ + (1 + x)/x²·g₃,₃(−x⁻¹; p))`. -/
def n77_ad1_Hstar (x p : ℂ) : ℂ :=
  n77_ad1_H x p + (n77_ad1_H2 x p - n77_ad1_H x p) *
    (-x⁻¹ + (1 + x) / x ^ 2 * n77_ac1_g33 (-x⁻¹) p)

lemma n77_ad1_choose_two_succ (n : ℕ) : (n + 1).choose 2 * 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ', Nat.choose_one_right, add_mul, ih]; ring

lemma n77_ad1_pent_eq (n : ℕ) : n77_ad1_pent (n + 1) = 3 * (n + 1).choose 2 + (n + 1) := by
  rw [n77_ad1_pent]
  apply Nat.div_eq_of_eq_mul_left two_pos
  have h2 := n77_ad1_choose_two_succ n
  rw [show (n + 1) ^ 2 = (n + 1) * n + (n + 1) by ring]
  generalize (n + 1) * n = Y at h2 ⊢
  omega

/-- The Remark after BFR Theorem 4.2: `ψ₄(x; q) = x⁻¹ − x⁻² + x⁻³ψ₁(−x; q)`. -/
lemma n77_ad1_psi4_psi1 {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℕ, -x * q ^ k ≠ 1) :
    n77_ad1_psi4 x q = x⁻¹ - x⁻¹ ^ 2 + x⁻¹ ^ 3 * n77_ac2_psi1 (-x) q := by
  obtain ⟨-, -, h3, -⟩ := n77_ac2_lemmaP405_b hq0 hq (neg_ne_zero.mpr hx0) hx
  rw [neg_neg] at h3
  have e : n77_ac2_psi1 (-x) q = x * ∑' n : ℕ, n77_ac2_psi1t (-x) q n := by
    rw [h3.tsum_eq]; field_simp
  rw [e, h3.summable.tsum_eq_zero_add, n77_ad1_psi4]
  have ht : ∀ n : ℕ, n77_ac2_psi1t (-x) q (n + 1) =
      x ^ 2 * (x ^ (3 * n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - x * q ^ (n + 1))) := by
    intro n
    rw [n77_ac2_psi1t, n77_ad1_pent_eq, show (-x) ^ (3 * (n + 1)) = (-1) ^ (n + 1) * x ^ (3 * n + 3)
      by rw [neg_pow, show 3 * (n + 1) = 2 * (n + 1) + (n + 1) by ring, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]; ring_nf]
    have h1 : ((-1 : ℂ)) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (x ^ (3 * n + 3) * q ^ (3 * (n + 1).choose 2 + (n + 1)) *
      (1 - x * q ^ (n + 1))) * h1
  simp only [ht, tsum_mul_left]
  simp only [n77_ac2_psi1t, pow_zero, Nat.choose_zero_succ, mul_zero, zero_add, one_mul]
  field_simp
  ring

lemma n77_ad1_unit_notin {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx1 : ‖x‖ = 1) (hxp : x ≠ 1) :
    ∀ k : ℤ, x ≠ q ^ k := by
  intro k h
  have hn' : ‖q ^ k‖ = 1 := by rw [← h, hx1]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [norm_zpow] at hn'
    have : 1 < ‖q‖ ^ k := one_lt_zpow_of_neg₀ (norm_pos_iff.mpr hq0) hq hk
    linarith
  · rw [zpow_zero] at h; exact hxp h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [zpow_natCast, norm_pow] at hn'
    have : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith

lemma n77_ad1_unit_neg_ne {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx1 : ‖x‖ = 1) (hxm : x ≠ -1) :
    ∀ k : ℕ, -x * q ^ k ≠ 1 := by
  intro k h
  have h' : -x = (q ^ (k : ℤ))⁻¹ := by
    rw [zpow_natCast]; exact eq_inv_of_mul_eq_one_left h
  rw [← zpow_neg] at h'
  have := n77_ad1_unit_notin hq0 hq (by rw [norm_neg, hx1]) (fun h ↦ hxm (by
    linear_combination -h)) (-k)
  exact this h'

/-- **v288 Theorem 336 (1)**: for `|x| = 1`, `x ≠ ±1`, `0 < |q| < 1`: `H⋆(x; q) = H(x; q)`; the
series of `g₃,₃(−x⁻¹; 1/q)` converges; and, given BFR (4.6) at `x`,
`H⋆(x; 1/q) = (1 − x⁻¹) + (1 − x⁻²)ψ₃(x; q)`.
Scope: BFR Theorem 4.2 `(4.6)` at `x` is a hypothesis; BFR Theorems 3.2 and 4.1 are not needed
as inputs (both are formalised: `n77_ac2_lemmaP405_b`, `n77_ad1_g21_eq_g22`). The absolute
convergence of the `g₃,₃(−x⁻¹; q)` series inside the disc is not formalised (not used).
[formalises: v288 Theorem 336 (1, given BFR Theorem 4.2)] -/
theorem n77_ad1_thm336_one {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx1 : ‖x‖ = 1) (hxp : x ≠ 1)
    (hxm : x ≠ -1) :
    n77_ad1_Hstar x q = n77_ad1_H x q ∧
      HasSum (n77_ac2_g33it (-x) q) (n77_ac1_g33 (-x⁻¹) q⁻¹) ∧
      (n77_ad1_BFR46 x q →
        n77_ad1_Hstar x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx1
  have hx := n77_ad1_unit_notin hq0 hq hx1 hxp
  have hnx := n77_ad1_unit_neg_ne hq0 hq hx1 hxm
  obtain ⟨hg1, -, -, hg⟩ := n77_ac2_lemmaP405_b hq0 hq (neg_ne_zero.mpr hx0) hnx
  rw [inv_neg] at hg
  refine ⟨?_, hg ▸ hg1, fun h46 ↦ ?_⟩
  · rw [n77_ad1_Hstar, (n77_ad1_lemmaP408_one hq0 hq hx0 hx).1, sub_self, zero_mul, add_zero]
  obtain ⟨-, -, -, -, -, -, -, d, -⟩ := n77_ad1_lemmaP408_two hq0 hq hx0 hx
  rw [n77_ad1_Hstar, d, hg, n77_ad1_thm335_one hq0 hq hx0 hx h46,
    n77_ad1_psi4_psi1 hq0 hq hx0 hnx]
  field_simp
  ring

/-! ### Theorem 336 (2) -/

/-- `𝒞₁⋆(q) = 𝒞₁(q) + (𝒞₁⁽²⁾(q) − 𝒞₁(q))(−1/2 + (ω − ω²)/2·(g₃,₃(ω²; q) − g₃,₃(ω; q)))`
(for `ω = e^{2πi/3}`, `ω − ω² = i√3`). -/
def n77_ad1_C1star (ω q : ℂ) : ℂ := n77_ad1_C1 q + (n77_ad1_C1two q - n77_ad1_C1 q) *
  (-1 / 2 + (ω - ω ^ 2) / 2 * (n77_ac1_g33 (ω ^ 2) q - n77_ac1_g33 ω q))

/-- `𝒞₂⋆(q) = 𝒞₂(q) + (𝒞₂⁽²⁾(q) − 𝒞₂(q))(1/2 − (g₃,₃(−ω²; q) + g₃,₃(−ω; q))/2)`. -/
def n77_ad1_C2star (ω q : ℂ) : ℂ := n77_ad1_C2 q + (n77_ad1_C2two q - n77_ad1_C2 q) *
  (1 / 2 - (n77_ac1_g33 (-ω ^ 2) q + n77_ac1_g33 (-ω) q) / 2)

lemma n77_ad1_inv_poch_nes {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ n, (q⁻¹; q⁻¹)_n ≠ 0) ∧ ∀ n, (-q⁻¹; q⁻¹)_n ≠ 0 := by
  refine ⟨fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n, ?_⟩
  · have h' := congrArg norm h
    rw [norm_mul, norm_pow, norm_inv, ← pow_succ', norm_one] at h'
    have h1 := (pow_eq_one_iff_of_nonneg (inv_nonneg.mpr (norm_nonneg q)) (by omega)).mp h'
    rw [inv_eq_one] at h1
    linarith
  · obtain ⟨-, -, -, h, -, -, -⟩ := n77_ad1_poch_nes hq0 (by norm_num : (-1 : ℂ) ≠ 0)
      (n77_ad1_neg_one_notin hq0 hq)
    intro n; have := h n; rwa [neg_one_mul] at this

/-- The census series at `1/q`: `𝒞₁(1/q) = H(−ω; 1/q)`, `𝒞₂(1/q) = H(ω; 1/q)`. -/
lemma n77_ad1_C_inv {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad1_C1 q⁻¹ = n77_ad1_H (-ω) q⁻¹ ∧ n77_ad1_C2 q⁻¹ = n77_ad1_H ω q⁻¹ := by
  obtain ⟨hω0, -, hωi, -⟩ := n77_ad1_omega_facts hω
  obtain ⟨-, -, -, hpos, -, hneg, -⟩ := n77_ad1_omega_sq_facts hq0 hq hω
  obtain ⟨hqi, hqmi⟩ := n77_ad1_inv_poch_nes hq0 hq
  obtain ⟨-, -, -, p4, p5, -, -⟩ := n77_ad1_poch_nes hq0 hω0 hpos
  obtain ⟨-, -, -, n4, n5, -, -⟩ := n77_ad1_poch_nes hq0 (neg_ne_zero.mpr hω0) hneg
  have ep : q⁻¹ / ω = ω ^ 2 * q⁻¹ := by rw [div_eq_mul_inv, hωi]; ring
  have en : q⁻¹ / -ω = -ω ^ 2 * q⁻¹ := by rw [div_neg, ep]; ring
  rw [ep] at p5
  rw [en] at n5
  rw [n77_ad1_C1, n77_ad1_C2, n77_ad1_H, n77_ad1_H]
  generalize q⁻¹ = p at *
  refine ⟨tsum_congr fun n ↦ ?_, tsum_congr fun n ↦ ?_⟩
  · have hc := n77_ad1_poch_cube_neg hω p p n
    have := n4 n; have := n5 n; have := hqmi n
    rw [n77_ad1_Ht, en, ← hc]
    field_simp
  · have hc := n77_ad1_poch_cube hω p p n
    have hm := qPochhammer_mul_neg p p n
    have := p4 n; have := p5 n; have := hqi n
    rw [n77_ad1_Ht, ep, ← hc, ← hm]
    field_simp

lemma n77_ad1_psi3_avg {q ω : ℂ} (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    (1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 ω q + (1 - ω ^ 2) * n77_ad1_psi3 (ω ^ 2) q =
      -3 * n77_ad1_F q ∧
    (1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 (-ω) q + (1 - ω ^ 2) * n77_ad1_psi3 (-ω ^ 2) q =
      3 * n77_ad1_F q := by
  obtain ⟨-, -, -, hn⟩ := n77_ad1_omega_facts hω
  have hn2 : ‖ω ^ 2‖ = 1 := by rw [norm_pow, hn, one_pow]
  have hnω : ‖-ω‖ = 1 := by rw [norm_neg, hn]
  have hnω2 : ‖-ω ^ 2‖ = 1 := by rw [norm_neg, hn2]
  constructor
  · have s1 := (n77_ad1_summable_psi3 hn hq).hasSum.mul_left (1 - (ω ^ 2) ^ 2)
    have s2 := (n77_ad1_summable_psi3 hn2 hq).hasSum.mul_left (1 - ω ^ 2)
    have hF' : HasSum (fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * q ^ (n ^ 2))
        (-(((1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 ω q +
          (1 - ω ^ 2) * n77_ad1_psi3 (ω ^ 2) q) / 3)) := by
      refine (((s1.add s2).div_const 3).neg).congr_fun fun n ↦ ?_
      have c := n77_ad1_core3 hω n
      have e : ((-1 : ℂ)) ^ (n + 1) = -(-1) ^ n := by rw [pow_succ]; ring
      linear_combination (q ^ (n ^ 2) * ((1 - (ω ^ 2) ^ 2) * ω ^ (2 * n + 1) +
        (1 - ω ^ 2) * (ω ^ 2) ^ (2 * n + 1)) / 3) * e + (-(-1) ^ n * q ^ (n ^ 2) / 3) * c
    rw [n77_ad1_F, hF'.tsum_eq]; ring
  · have s1 := (n77_ad1_summable_psi3 hnω hq).hasSum.mul_left (1 - (ω ^ 2) ^ 2)
    have s2 := (n77_ad1_summable_psi3 hnω2 hq).hasSum.mul_left (1 - ω ^ 2)
    have hF' : HasSum (fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * q ^ (n ^ 2))
        (((1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 (-ω) q +
          (1 - ω ^ 2) * n77_ad1_psi3 (-ω ^ 2) q) / 3) := by
      refine ((s1.add s2).div_const 3).congr_fun fun n ↦ ?_
      have c := n77_ad1_core3 hω n
      have e : ((-1 : ℂ)) ^ (n + 1) = -(-1) ^ n := by rw [pow_succ]; ring
      have o : Odd (2 * n + 1) := ⟨n, by ring⟩
      rw [o.neg_pow, o.neg_pow]
      linear_combination (q ^ (n ^ 2) * ((1 - (ω ^ 2) ^ 2) * ω ^ (2 * n + 1) +
        (1 - ω ^ 2) * (ω ^ 2) ^ (2 * n + 1)) / 3) * e + (-(-1) ^ n * q ^ (n ^ 2) / 3) * c
    rw [n77_ad1_F, hF'.tsum_eq]; ring

/-- **v288 Theorem 336 (2)**: for `0 < |q| < 1` and `ω² + ω + 1 = 0`: `𝒞₁⋆(q) = 𝒞₁(q)`,
`𝒞₂⋆(q) = 𝒞₂(q)`, and, given BFR (4.6) at `−ω, −ω²` (resp. `ω, ω²`),
`𝒞₁⋆(1/q) = 1/2 + (3/2)F(q)`, `𝒞₂⋆(1/q) = 3/2 − (3/2)F(q)`.
Scope: BFR Theorem 4.2 `(4.6)` is a hypothesis at the four points. `ω` is any root of
`ω² + ω + 1 = 0` (for `ω = e^{2πi/3}` the factor `ω − ω²` is the text's `i√3`). The
identification with the "canonical continuations" of Lemma P409 (3) is not formalised; the
right-hand sides are the false-theta formulas themselves.
[formalises: v288 Theorem 336 (2, given BFR Theorem 4.2)] -/
theorem n77_ad1_thm336_two {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad1_C1star ω q = n77_ad1_C1 q ∧ n77_ad1_C2star ω q = n77_ad1_C2 q ∧
      (n77_ad1_BFR46 (-ω) q → n77_ad1_BFR46 (-ω ^ 2) q →
        n77_ad1_C1star ω q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q) ∧
      (n77_ad1_BFR46 ω q → n77_ad1_BFR46 (ω ^ 2) q →
        n77_ad1_C2star ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q) := by
  obtain ⟨hω0, hω3, hωi, hn⟩ := n77_ad1_omega_facts hω
  obtain ⟨hω2, hω2i, hn2, hpos, hpos2, hneg, hneg2⟩ := n77_ad1_omega_sq_facts hq0 hq hω
  obtain ⟨c1, c2, c3, c4⟩ := n77_ad1_thm335_companions hq0 hq hω
  obtain ⟨hPv, hPv'⟩ := n77_ad1_Pr_omega hq hω
  obtain ⟨eI1, eI2⟩ := n77_ad1_C_inv hq0 hq hω
  obtain ⟨hψa, hψb⟩ := n77_ad1_psi3_avg hq hω
  have hnω : ‖-ω‖ = 1 := by rw [norm_neg, hn]
  have hnω2 : ‖-ω ^ 2‖ = 1 := by rw [norm_neg, hn2]
  have ne1 : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → z ≠ 1 ∧ z ≠ -1 ∧ -z ≠ 1 ∧ -z ≠ -1 := by
    intro z hz
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hz; norm_num at hz
    · rw [h] at hz; norm_num at hz
    · rw [show z = -1 by linear_combination -h] at hz; norm_num at hz
    · rw [show z = 1 by linear_combination -h] at hz; norm_num at hz
  obtain ⟨a1, a2, a3, a4⟩ := ne1 ω hω
  obtain ⟨b1, b2, b3, b4⟩ := ne1 (ω ^ 2) hω2
  have hm0 : -ω ≠ 0 := neg_ne_zero.mpr hω0
  have hm20 : -ω ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hω0)
  have i1 : (-ω)⁻¹ = -ω ^ 2 := by rw [inv_neg, hωi]
  have i2 : (-ω ^ 2)⁻¹ = -ω := by rw [inv_neg, hω2i]
  refine ⟨by rw [n77_ad1_C1star, c1, sub_self, zero_mul, add_zero],
    by rw [n77_ad1_C2star, c2, sub_self, zero_mul, add_zero], fun h3 h4 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · have S1 := (n77_ad1_thm336_one hq0 hq hnω a3 a4).2.2 h3
    have S2 := (n77_ad1_thm336_one hq0 hq hnω2 b3 b4).2.2 h4
    obtain ⟨-, -, -, -, -, -, -, d1, -⟩ := n77_ad1_lemmaP408_two hq0 hq hm0 hneg
    obtain ⟨-, -, -, -, -, -, -, d2, -⟩ := n77_ad1_lemmaP408_two hq0 hq hm20 hneg2
    have hH : n77_ad1_H (-ω ^ 2) q⁻¹ = n77_ad1_H (-ω) q⁻¹ := by
      rw [← i1]; exact n77_ad1_H_inv (-ω) q⁻¹ (inv_ne_zero hq0) hm0
    have en : q / -ω = -ω ^ 2 * q := by rw [div_eq_mul_inv, i1]; ring
    have hPr : n77_ad1_Pr (-ω ^ 2) q = n77_ad1_Pr (-ω) q := by
      rw [n77_ad1_Pr, n77_ad1_Pr, show q / -ω ^ 2 = -ω * q by rw [div_eq_mul_inv, i2]; ring, en]
      ring
    rw [n77_ad1_Hstar, d1, i1, neg_neg, neg_sq] at S1
    rw [n77_ad1_Hstar, d2, i2, neg_neg, neg_sq, hH, hPr] at S2
    have f1 : (1 + -ω) / ω ^ 2 = ω - ω ^ 2 := by
      rw [div_eq_iff (pow_ne_zero 2 hω0)]; linear_combination (ω - 1) * hω3
    have f2 : (1 + -ω ^ 2) / (ω ^ 2) ^ 2 = ω ^ 2 - ω := by
      rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hω0))]
      linear_combination (ω ^ 2 - ω ^ 3 - 1) * hω3
    rw [f1] at S1
    rw [f2] at S2
    rw [n77_ad1_C1star, eI1, c3, ← hPv']
    linear_combination (S1 + S2 + hψb + (1 - n77_ad1_Pr (-ω) q) * hω) / 2
  · have S1 := (n77_ad1_thm336_one hq0 hq hn a1 a2).2.2 h1
    have S2 := (n77_ad1_thm336_one hq0 hq hn2 b1 b2).2.2 h2
    obtain ⟨-, -, -, -, -, -, -, d1, -⟩ := n77_ad1_lemmaP408_two hq0 hq hω0 hpos
    obtain ⟨-, -, -, -, -, -, -, d2, -⟩ := n77_ad1_lemmaP408_two hq0 hq (pow_ne_zero 2 hω0) hpos2
    have hH : n77_ad1_H (ω ^ 2) q⁻¹ = n77_ad1_H ω q⁻¹ := by
      rw [← hωi]; exact n77_ad1_H_inv ω q⁻¹ (inv_ne_zero hq0) hω0
    have ep : q / ω = ω ^ 2 * q := by rw [div_eq_mul_inv, hωi]; ring
    have hPr : n77_ad1_Pr (ω ^ 2) q = n77_ad1_Pr ω q := by
      rw [n77_ad1_Pr, n77_ad1_Pr, show q / ω ^ 2 = ω * q by rw [div_eq_mul_inv, hω2i]; ring, ep]
      ring
    rw [n77_ad1_Hstar, d1, hωi] at S1
    rw [n77_ad1_Hstar, d2, hω2i, hH, hPr] at S2
    have f3 : (1 + ω) / ω ^ 2 = -1 := by
      rw [div_eq_iff (pow_ne_zero 2 hω0)]; linear_combination hω
    have f4 : (1 + ω ^ 2) / (ω ^ 2) ^ 2 = -1 := by
      rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hω0))]; linear_combination hω + ω * hω3
    rw [f3] at S1
    rw [f4] at S2
    rw [n77_ad1_C2star, eI2, c4, ← hPv]
    linear_combination (S1 + S2 + hψa + (n77_ad1_Pr ω q - 1) * hω) / 2

/-- **v288 Theorem 336** (whole): parts (1) and (2), given BFR Theorem 4.2 `(4.6)` at the points
used (BFR Theorems 3.2 `(3.3)` and 4.1 are formalised and need not be assumed).
[formalises: v288 Theorem 336 (given BFR Theorem 4.2)] -/
theorem n77_ad1_thm336 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ x : ℂ, ‖x‖ = 1 → x ≠ 1 → x ≠ -1 →
      n77_ad1_Hstar x q = n77_ad1_H x q ∧
        HasSum (n77_ac2_g33it (-x) q) (n77_ac1_g33 (-x⁻¹) q⁻¹) ∧
        (n77_ad1_BFR46 x q →
          n77_ad1_Hstar x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q)) ∧
    ∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 →
      n77_ad1_C1star ω q = n77_ad1_C1 q ∧ n77_ad1_C2star ω q = n77_ad1_C2 q ∧
      (n77_ad1_BFR46 (-ω) q → n77_ad1_BFR46 (-ω ^ 2) q →
        n77_ad1_C1star ω q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q) ∧
      (n77_ad1_BFR46 ω q → n77_ad1_BFR46 (ω ^ 2) q →
        n77_ad1_C2star ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q) :=
  ⟨fun _ hx1 hxp hxm ↦ n77_ad1_thm336_one hq0 hq hx1 hxp hxm,
    fun _ hω ↦ n77_ad1_thm336_two hq0 hq hω⟩

end MockTheta.N77
