module

public import MockTheta.N77AC1P404
public import MockTheta.N26P4
public import QSeries.Analytic.BaileyRhoQ
public import QSeries.Analytic.RogersFineZero
import Mathlib.Tactic

/-!
# v286 Lemma P404 (2) and Theorem 330 (a): `χ₀(1/q) = 2 − A(q)`, `χ₁(1/q) = −qB(q)`

Over `ℂ`, `0 < ‖q‖ < 1`:

* `n77_ac1_lemmaP404_two`: **Lemma P404 (2)** (the limiting Bailey lemma at `ρ₁ = q`,
  `ρ₂ → ∞`, `a ∈ {1, q}`), from `QSeries.Analytic.BaileyRhoQ`;
* `n77_ac1_chi0_inv`, `n77_ac1_chi1_inv`: **Theorem 330 (a)**: the defining series
  `χ₀(Q) = Σ Qⁿ/(Q^{n+1}; Q)_n` and `χ₁(Q) = Σ Qⁿ/(Q^{n+1}; Q)_{n+1}` converge at `Q = 1/q` to
  `2 − A(q)` and `−qB(q)`, `A(q) = Σ_{m>0} χ_A(m)q^{(m²−1)/120}`,
  `B(q) = Σ_{m>0} χ_B(m)q^{(m²−49)/120}` (`χ_A`, `χ_B` of `MockTheta.N26`).

The proof is the text's: the Bailey pairs of `MockTheta.N77AC1P404` in Lemma P404 (2); the
resulting sums over `r` are compared with `A`, `B` in blocks of six values of `r` and sixty
values of `m` (the cancellations of the text happen inside the blocks).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Identities.PentagonalQBinomial MockTheta.N26 QSeries.Analytic.BaileyRhoQ
  QSeries.Analytic.BaileyAvg

/-- **v286 Lemma P404 (2)**. For `0 < ‖q‖ < 1` and a Bailey pair relative to `a = 1` with
`Σ‖α_r‖‖q‖^{r(r−1)/2} < ∞`: `Σ_n (−1)ⁿq^{n(n−1)/2}(q; q)_nβ_n = Σ_r (−1)^r q^{r(r−1)/2}(1 − q^r)α_r`
(the term `r = 0` vanishes); relative to `a = q` with `Σ‖α_r‖‖q‖^{r(r+1)/2} < ∞`:
`Σ_n (−1)ⁿq^{n(n+1)/2}(q; q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r`.
Scope: `q ≠ 0` is assumed (at `q = 0` both sides are finite sums).
[formalises: v286 Lemma P404 (2)] -/
theorem n77_ac1_lemmaP404_two {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ α β : ℕ → ℂ, Bailey.IsBaileyPair 1 q α β →
      Summable (fun r ↦ ‖α r‖ * ‖q‖ ^ r.choose 2) →
      HasSum (fun n ↦ (-1) ^ n * q ^ (n.choose 2) * (q; q)_n * β n)
        (∑' r, (-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * α r)) ∧
    (∀ α β : ℕ → ℂ, Bailey.IsBaileyPair q q α β →
      Summable (fun r ↦ ‖α r‖ * ‖q‖ ^ (r + 1).choose 2) →
      HasSum (fun n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * β n)
        ((1 - q) * ∑' r, (-1) ^ r * q ^ ((r + 1).choose 2) * α r)) := by
  refine ⟨fun α β h hα ↦ ?_, fun α β h hα ↦ ?_⟩
  · simpa [← beta0_of_isBaileyPair hq h] using hasSum_one_q hq0 hq α hα
  · simpa [← beta_of_isBaileyPair hq h] using hasSum_q_q hq0 hq α hα

/-- **v286 Lemma P404**: (1) for every commutative ring and (2) over `ℂ` (`q ≠ 0`).
[formalises: v286 Lemma P404] -/
theorem n77_ac1_lemmaP404 :
    (∀ (R : Type) [CommRing R] (q : R) (N : ℕ),
      n77_ac1_A q N = q ^ (N ^ 2) ∧ n77_ac1_B q N = q ^ (N ^ 2 + N)) ∧
    (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      (∀ α β : ℕ → ℂ, Bailey.IsBaileyPair 1 q α β →
        Summable (fun r ↦ ‖α r‖ * ‖q‖ ^ r.choose 2) →
        HasSum (fun n ↦ (-1) ^ n * q ^ (n.choose 2) * (q; q)_n * β n)
          (∑' r, (-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * α r)) ∧
      (∀ α β : ℕ → ℂ, Bailey.IsBaileyPair q q α β →
        Summable (fun r ↦ ‖α r‖ * ‖q‖ ^ (r + 1).choose 2) →
        HasSum (fun n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * β n)
          ((1 - q) * ∑' r, (-1) ^ r * q ^ ((r + 1).choose 2) * α r))) :=
  ⟨fun _ _ q N ↦ n77_ac1_A_B_eq q N, fun _ hq0 hq ↦ n77_ac1_lemmaP404_two hq0 hq⟩

/-! ### Definitions -/

/-- Ramanujan's fifth-order `χ₀(Q) = Σ_{n≥0} Qⁿ/(Q^{n+1}; Q)_n` (the defining series). -/
def n77_ac1_chi0 (Q : ℂ) : ℂ := ∑' n : ℕ, Q ^ n / (Q ^ (n + 1); Q)_n

/-- Ramanujan's fifth-order `χ₁(Q) = Σ_{n≥0} Qⁿ/(Q^{n+1}; Q)_{n+1}` (the defining series). -/
def n77_ac1_chi1 (Q : ℂ) : ℂ := ∑' n : ℕ, Q ^ n / (Q ^ (n + 1); Q)_(n + 1)

/-- The terms `χ_A(m)q^{(m²−1)/120}` of `A(q)`. -/
def n77_ac1_aA (q : ℂ) (m : ℕ) : ℂ := (n26_p4_chiA m : ℂ) * q ^ ((m ^ 2 - 1) / 120)

/-- The terms `χ_B(m)q^{(m²−49)/120}` of `B(q)`. -/
def n77_ac1_aB (q : ℂ) (m : ℕ) : ℂ := (n26_p4_chiB m : ℂ) * q ^ ((m ^ 2 - 49) / 120)

/-- The Poincaré-sphere false theta function `A(q) = Σ_{m>0} χ_A(m)q^{(m²−1)/120}`. -/
def n77_ac1_FA (q : ℂ) : ℂ := ∑' m : ℕ, n77_ac1_aA q m

/-- The Poincaré-sphere false theta function `B(q) = Σ_{m>0} χ_B(m)q^{(m²−49)/120}`. -/
def n77_ac1_FB (q : ℂ) : ℂ := ∑' m : ℕ, n77_ac1_aB q m

/-! ### Generic helpers -/

/-- A convergent series summed in consecutive blocks of `k` terms. -/
lemma n77_ac1_hasSum_blocks {f : ℕ → ℂ} {a : ℂ} (hf : HasSum f a) (k : ℕ) [NeZero k] :
    HasSum (fun j ↦ ∑ c ∈ range k, f (k * j + c)) a := by
  have h1 : HasSum (fun p : ℕ × Fin k ↦ f ((Nat.divModEquiv k).symm p)) a :=
    (Nat.divModEquiv k).symm.hasSum_iff.mpr hf
  have h2 := h1.prod_fiberwise fun j ↦ hasSum_fintype _
  refine h2.congr_fun fun j ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun c ↦ f (k * j + c)) k]
  simp [Nat.divModEquiv, mul_comm]

/-- `(a⁻¹; q⁻¹)_n·aⁿ·q^{n(n−1)/2} = (−1)ⁿ(a; q)_n`. -/
lemma n77_ac1_poch_inv {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    (a⁻¹; q⁻¹)_n * a ^ n * q ^ n.choose 2 = (-1) ^ n * (a; q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    have key : (1 - a⁻¹ * q⁻¹ ^ n) * a * q ^ n = -(1 - a * q ^ n) := by
      rw [inv_pow]; field_simp; ring
    rw [qPochhammer_succ', qPochhammer_succ', hc]
    calc _ = ((a⁻¹; q⁻¹)_n * a ^ n * q ^ n.choose 2) * ((1 - a⁻¹ * q⁻¹ ^ n) * a * q ^ n) := by
          ring
      _ = _ := by rw [ih, key]; ring

lemma n77_ac1_norm_pz_le {q : ℂ} (hq : ‖q‖ ≤ 1) (e : ℤ) : ‖n77_ac1_pz q e‖ ≤ 1 := by
  rw [n77_ac1_pz, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq

lemma n77_ac1_norm_at_le {q : ℂ} (hq : ‖q‖ ≤ 1) (t : ℤ) : ‖n77_ac1_at q t‖ ≤ 1 := by
  unfold n77_ac1_at
  split_ifs
  · exact n77_ac1_norm_pz_le hq _
  · rw [norm_neg]; exact n77_ac1_norm_pz_le hq _
  · simp

lemma n77_ac1_norm_ps_le {q : ℂ} (hq : ‖q‖ ≤ 1) (t : ℤ) : ‖n77_ac1_ps q t‖ ≤ 1 := by
  unfold n77_ac1_ps
  split_ifs
  · exact n77_ac1_norm_pz_le hq _
  · rw [norm_neg]; exact n77_ac1_norm_pz_le hq _
  · simp

lemma n77_ac1_norm_al0_le {q : ℂ} (hq : ‖q‖ ≤ 1) (r : ℕ) : ‖n77_ac1_al0 q r‖ ≤ 2 := by
  unfold n77_ac1_al0
  split_ifs
  · linarith [n77_ac1_norm_at_le hq 0]
  · linarith [norm_add_le (n77_ac1_at q r) (n77_ac1_at q (-(r : ℤ))), n77_ac1_norm_at_le hq r,
      n77_ac1_norm_at_le hq (-(r : ℤ))]

lemma n77_ac1_norm_al1_le {q : ℂ} (hq : ‖q‖ ≤ 1) (r : ℕ) : ‖n77_ac1_al1 q r‖ ≤ 2 := by
  unfold n77_ac1_al1
  linarith [norm_add_le (n77_ac1_ps q r) (n77_ac1_ps q (-(r : ℤ) - 1)), n77_ac1_norm_ps_le hq r,
    n77_ac1_norm_ps_le hq (-(r : ℤ) - 1)]

/-! ### Closed forms of the `α` -/

section closed

variable (q : ℂ)

lemma n77_ac1_al0_zero : n77_ac1_al0 q 0 = 1 := by
  simp [n77_ac1_al0, n77_ac1_at, n77_ac1_pz]

lemma n77_ac1_al0_one : n77_ac1_al0 q 1 = -1 := by
  simp [n77_ac1_al0, n77_ac1_at, n77_ac1_pz]

lemma n77_ac1_al0_b2 (j : ℕ) : n77_ac1_al0 q (3 * j + 2) = -q ^ (3 * j ^ 2 + 5 * j + 2) := by
  have e1 : ((3 * j + 2 : ℕ) : ℤ) = 3 * (j : ℤ) + 2 := by push_cast; ring
  have e2 : -(3 * (j : ℤ) + 2) = 3 * (-(j : ℤ) - 1) + 1 := by ring
  simp only [n77_ac1_al0, show 3 * j + 2 ≠ 0 by omega, ↓reduceIte]
  rw [e1, e2, (n77_ac1_at_three q _).2.2,
    (n77_ac1_at_three q _).2.1, n77_ac1_pz_eq q (n := 3 * j ^ 2 + 5 * j + 2) (by push_cast; ring)]
  ring

lemma n77_ac1_al0_b3 (j : ℕ) : n77_ac1_al0 q (3 * j + 3) =
    q ^ (3 * j ^ 2 + 5 * j + 2) + q ^ (3 * j ^ 2 + 7 * j + 4) := by
  have e1 : ((3 * j + 3 : ℕ) : ℤ) = 3 * ((j : ℤ) + 1) := by push_cast; ring
  have e2 : -(3 * ((j : ℤ) + 1)) = 3 * (-(j : ℤ) - 1) := by ring
  simp only [n77_ac1_al0, show 3 * j + 3 ≠ 0 by omega, ↓reduceIte]
  rw [e1, e2, (n77_ac1_at_three q _).1,
    (n77_ac1_at_three q _).1, n77_ac1_pz_eq q (n := 3 * j ^ 2 + 5 * j + 2) (by push_cast; ring),
    n77_ac1_pz_eq q (n := 3 * j ^ 2 + 7 * j + 4) (by push_cast; ring)]

lemma n77_ac1_al0_b4 (j : ℕ) : n77_ac1_al0 q (3 * j + 4) = -q ^ (3 * j ^ 2 + 7 * j + 4) := by
  have e1 : ((3 * j + 4 : ℕ) : ℤ) = 3 * ((j : ℤ) + 1) + 1 := by push_cast; ring
  have e2 : -(3 * ((j : ℤ) + 1) + 1) = 3 * (-(j : ℤ) - 2) + 2 := by ring
  simp only [n77_ac1_al0, show 3 * j + 4 ≠ 0 by omega, ↓reduceIte]
  rw [e1, e2, (n77_ac1_at_three q _).2.1,
    (n77_ac1_at_three q _).2.2, n77_ac1_pz_eq q (n := 3 * j ^ 2 + 7 * j + 4) (by push_cast; ring)]
  ring

lemma n77_ac1_al1_b0 (m : ℕ) : n77_ac1_al1 q (3 * m) = q ^ (3 * m ^ 2 + 2 * m) := by
  have e1 : ((3 * m : ℕ) : ℤ) = 3 * (m : ℤ) := by push_cast; ring
  have e2 : -(3 * (m : ℤ)) - 1 = 3 * (-(m : ℤ) - 1) + 2 := by ring
  rw [n77_ac1_al1, e1, e2, (n77_ac1_ps_three q _).1, (n77_ac1_ps_three q _).2.2,
    n77_ac1_pz_eq q (n := 3 * m ^ 2 + 2 * m) (by push_cast; ring)]
  ring

lemma n77_ac1_al1_b1 (m : ℕ) : n77_ac1_al1 q (3 * m + 1) =
    -q ^ (3 * m ^ 2 + 2 * m) - q ^ (3 * m ^ 2 + 4 * m + 1) := by
  have e1 : ((3 * m + 1 : ℕ) : ℤ) = 3 * (m : ℤ) + 1 := by push_cast; ring
  have e2 : -(3 * (m : ℤ) + 1) - 1 = 3 * (-(m : ℤ) - 1) + 1 := by ring
  rw [n77_ac1_al1, e1, e2, (n77_ac1_ps_three q _).2.1, (n77_ac1_ps_three q _).2.1,
    n77_ac1_pz_eq q (n := 3 * m ^ 2 + 2 * m) (by push_cast; ring),
    n77_ac1_pz_eq q (n := 3 * m ^ 2 + 4 * m + 1) (by push_cast; ring)]
  ring

lemma n77_ac1_al1_b2 (m : ℕ) : n77_ac1_al1 q (3 * m + 2) = q ^ (3 * m ^ 2 + 4 * m + 1) := by
  have e1 : ((3 * m + 2 : ℕ) : ℤ) = 3 * (m : ℤ) + 2 := by push_cast; ring
  have e2 : -(3 * (m : ℤ) + 2) - 1 = 3 * (-(m : ℤ) - 1) := by ring
  rw [n77_ac1_al1, e1, e2, (n77_ac1_ps_three q _).2.2, (n77_ac1_ps_three q _).1,
    n77_ac1_pz_eq q (n := 3 * m ^ 2 + 4 * m + 1) (by push_cast; ring)]
  ring

end closed

/-! ### The false theta series in blocks -/

lemma n77_ac1_chiA_add (i n : ℕ) : n26_p4_chiA ((60 * i + n : ℕ) : ℤ) = n26_p4_chiA (n : ℤ) := by
  have h : ((60 * i + n : ℕ) : ℤ) % 60 = (n : ℤ) % 60 := by omega
  simp only [n26_p4_chiA, h]

lemma n77_ac1_chiB_add (i n : ℕ) : n26_p4_chiB ((60 * i + n : ℕ) : ℤ) = n26_p4_chiB (n : ℤ) := by
  have h : ((60 * i + n : ℕ) : ℤ) % 60 = (n : ℤ) % 60 := by omega
  simp only [n26_p4_chiB, h]

lemma n77_ac1_expA (i n c : ℕ) (hn : 1 ≤ n) (hc : n ^ 2 - 1 = 120 * c) :
    ((60 * i + n) ^ 2 - 1) / 120 = 30 * i ^ 2 + n * i + c := by
  have : (60 * i + n) ^ 2 - 1 = 120 * (30 * i ^ 2 + n * i + c) := by
    have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    have h2 : n ^ 2 = 120 * c + 1 := by omega
    have h3 : (60 * i + n) ^ 2 = 120 * (30 * i ^ 2 + n * i + c) + 1 := by rw [add_sq, h2]; ring
    omega
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

lemma n77_ac1_expB (i n c : ℕ) (hn : 7 ≤ n) (hc : n ^ 2 - 49 = 120 * c) :
    ((60 * i + n) ^ 2 - 49) / 120 = 30 * i ^ 2 + n * i + c := by
  have : (60 * i + n) ^ 2 - 49 = 120 * (30 * i ^ 2 + n * i + c) := by
    have h1 : 49 ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 = 120 * c + 49 := by omega
    have h3 : (60 * i + n) ^ 2 = 120 * (30 * i ^ 2 + n * i + c) + 49 := by rw [add_sq, h2]; ring
    omega
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

lemma n77_ac1_summable_aA {q : ℂ} (hq : ‖q‖ < 1) : Summable fun m ↦ ‖n77_ac1_aA q m‖ := by
  refine (summable_nat_add_iff 31).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [n77_ac1_aA, norm_mul, norm_pow]
  have hc : ‖(n26_p4_chiA ((m + 31 : ℕ) : ℤ) : ℂ)‖ ≤ 1 := by
    unfold n26_p4_chiA; split_ifs <;> simp
  have he : m ≤ ((m + 31) ^ 2 - 1) / 120 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ((m : ℤ) * 120 + 1 ≤ ((m : ℤ) + 31) ^ 2) := by nlinarith [sq_nonneg ((m : ℤ) - 29)]
    have : m * 120 + 1 ≤ (m + 31) ^ 2 := by exact_mod_cast this
    omega
  calc ‖(n26_p4_chiA ((m + 31 : ℕ) : ℤ) : ℂ)‖ * ‖q‖ ^ (((m + 31) ^ 2 - 1) / 120)
      ≤ 1 * ‖q‖ ^ m :=
        mul_le_mul hc (pow_le_pow_of_le_one (norm_nonneg q) hq.le he) (by positivity) zero_le_one
    _ = ‖q‖ ^ m := one_mul _

lemma n77_ac1_summable_aB {q : ℂ} (hq : ‖q‖ < 1) : Summable fun m ↦ ‖n77_ac1_aB q m‖ := by
  refine (summable_nat_add_iff 31).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [n77_ac1_aB, norm_mul, norm_pow]
  have hc : ‖(n26_p4_chiB ((m + 31 : ℕ) : ℤ) : ℂ)‖ ≤ 1 := by
    unfold n26_p4_chiB; split_ifs <;> simp
  have he : m ≤ ((m + 31) ^ 2 - 49) / 120 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ((m : ℤ) * 120 + 49 ≤ ((m : ℤ) + 31) ^ 2) := by nlinarith [sq_nonneg ((m : ℤ) - 29)]
    have : m * 120 + 49 ≤ (m + 31) ^ 2 := by exact_mod_cast this
    omega
  calc ‖(n26_p4_chiB ((m + 31 : ℕ) : ℤ) : ℂ)‖ * ‖q‖ ^ (((m + 31) ^ 2 - 49) / 120)
      ≤ 1 * ‖q‖ ^ m :=
        mul_le_mul hc (pow_le_pow_of_le_one (norm_nonneg q) hq.le he) (by positivity) zero_le_one
    _ = ‖q‖ ^ m := one_mul _

/-- A block of sixty terms of `A`, from `m = 60i + 12`. -/
lemma n77_ac1_blockA (q : ℂ) (i : ℕ) :
    ∑ c ∈ range 60, n77_ac1_aA q (60 * i + c + 12) =
      q ^ (30 * i ^ 2 + 19 * i + 3) + q ^ (30 * i ^ 2 + 29 * i + 7) -
      q ^ (30 * i ^ 2 + 31 * i + 8) - q ^ (30 * i ^ 2 + 41 * i + 14) -
      q ^ (30 * i ^ 2 + 49 * i + 20) - q ^ (30 * i ^ 2 + 59 * i + 29) +
      q ^ (30 * i ^ 2 + 61 * i + 31) + q ^ (30 * i ^ 2 + 71 * i + 42) := by
  have hc : ∀ c, n77_ac1_aA q (60 * i + c + 12) =
      (n26_p4_chiA ((c + 12 : ℕ) : ℤ) : ℂ) * q ^ (((60 * i + (c + 12)) ^ 2 - 1) / 120) := by
    intro c
    rw [n77_ac1_aA, show 60 * i + c + 12 = 60 * i + (c + 12) by ring, n77_ac1_chiA_add]
  simp only [hc]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [n26_p4_chiA]
  rw [n77_ac1_expA i 19 3 (by norm_num) (by norm_num), n77_ac1_expA i 29 7 (by norm_num)
    (by norm_num), n77_ac1_expA i 31 8 (by norm_num) (by norm_num), n77_ac1_expA i 41 14
    (by norm_num) (by norm_num), n77_ac1_expA i 49 20 (by norm_num) (by norm_num),
    n77_ac1_expA i 59 29 (by norm_num) (by norm_num), n77_ac1_expA i 61 31 (by norm_num)
    (by norm_num), n77_ac1_expA i 71 42 (by norm_num) (by norm_num)]
  ring

/-- A block of sixty terms of `B`, from `m = 60i`. -/
lemma n77_ac1_blockB (q : ℂ) (i : ℕ) :
    ∑ c ∈ range 60, n77_ac1_aB q (60 * i + c) =
      q ^ (30 * i ^ 2 + 7 * i) + q ^ (30 * i ^ 2 + 13 * i + 1) +
      q ^ (30 * i ^ 2 + 17 * i + 2) + q ^ (30 * i ^ 2 + 23 * i + 4) -
      q ^ (30 * i ^ 2 + 37 * i + 11) - q ^ (30 * i ^ 2 + 43 * i + 15) -
      q ^ (30 * i ^ 2 + 47 * i + 18) - q ^ (30 * i ^ 2 + 53 * i + 23) := by
  have hc : ∀ c, n77_ac1_aB q (60 * i + c) =
      (n26_p4_chiB (c : ℤ) : ℂ) * q ^ (((60 * i + c) ^ 2 - 49) / 120) := by
    intro c
    rw [n77_ac1_aB, n77_ac1_chiB_add]
  simp only [hc]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [n26_p4_chiB]
  rw [n77_ac1_expB i 7 0 (by norm_num) (by norm_num), n77_ac1_expB i 13 1 (by norm_num)
    (by norm_num), n77_ac1_expB i 17 2 (by norm_num) (by norm_num), n77_ac1_expB i 23 4
    (by norm_num) (by norm_num), n77_ac1_expB i 37 11 (by norm_num) (by norm_num),
    n77_ac1_expB i 43 15 (by norm_num) (by norm_num), n77_ac1_expB i 47 18 (by norm_num)
    (by norm_num), n77_ac1_expB i 53 23 (by norm_num) (by norm_num)]
  ring

/-! ### Theorem 330 (a) -/

lemma n77_ac1_choose_eq (n k : ℕ) (h : n * (n - 1) = 2 * k) : n.choose 2 = k := by
  rw [Nat.choose_two_right, h, Nat.mul_div_cancel_left _ (by norm_num)]

lemma n77_ac1_negpow (j k : ℕ) : (-1 : ℂ) ^ (6 * j + k) = (-1) ^ k := by
  rw [pow_add, pow_mul]; norm_num

lemma n77_ac1_chi0_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_n =
      (-1) ^ n * q ^ (n.choose 2) * (q; q)_n * (q ^ (n ^ 2) / (q; q)_(2 * n)) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have h := n77_ac1_poch_inv (a := q ^ (n + 1)) (q := q) (pow_ne_zero _ hq0) hq0 n
  have hsplit : (q; q)_(2 * n) = (q; q)_n * (q ^ (n + 1); q)_n := by
    rw [two_mul, qPochhammer_add']; congr 1; ring_nf
  have hY : (q ^ (n + 1); q)_n ≠ 0 := fun h0 ↦ hqp (2 * n) (by rw [hsplit, h0, mul_zero])
  have hX : (q ^ (n + 1)) ^ n * q ^ n.choose 2 ≠ 0 := by positivity
  have hP : (q⁻¹ ^ (n + 1); q⁻¹)_n = (-1) ^ n * (q ^ (n + 1); q)_n /
      ((q ^ (n + 1)) ^ n * q ^ n.choose 2) := by
    rw [eq_div_iff hX, inv_pow, ← mul_assoc, h]
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hq2 : (q ^ (n + 1)) ^ n = q ^ (n ^ 2) * q ^ n := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [hP, hsplit, hq2, inv_pow]
  have := hqp n
  field_simp
  linear_combination (-1 : ℂ) * hs

lemma n77_ac1_chi1_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1) = (-q / (1 - q)) *
      ((-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n *
        ((1 - q) * q ^ (n ^ 2 + n) / (q; q)_(2 * n + 1))) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have h := n77_ac1_poch_inv (a := q ^ (n + 1)) (q := q) (pow_ne_zero _ hq0) hq0 (n + 1)
  have hsplit : (q; q)_(2 * n + 1) = (q; q)_n * (q ^ (n + 1); q)_(n + 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, qPochhammer_add', ← pow_succ']
  have hY : (q ^ (n + 1); q)_(n + 1) ≠ 0 := fun h0 ↦
    hqp (2 * n + 1) (by rw [hsplit, h0, mul_zero])
  have hX : (q ^ (n + 1)) ^ (n + 1) * q ^ (n + 1).choose 2 ≠ 0 := by positivity
  have hP : (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1) = (-1) ^ (n + 1) * (q ^ (n + 1); q)_(n + 1) /
      ((q ^ (n + 1)) ^ (n + 1) * q ^ (n + 1).choose 2) := by
    rw [eq_div_iff hX, inv_pow, ← mul_assoc, h]
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hq2 : (q ^ (n + 1)) ^ (n + 1) = q ^ (n ^ 2 + n) * q ^ n * q := by
    rw [← pow_mul, ← pow_add, ← pow_succ]; ring_nf
  have h1q : (1 : ℂ) - q ≠ 0 := fun h0 ↦ by
    have : q = 1 := by linear_combination -h0
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  rw [hP, hsplit, hq2, inv_pow, pow_succ (-1 : ℂ) n]
  have := hqp n
  field_simp
  linear_combination hs

/-- The terms `(−1)^r q^{r(r−1)/2}(1 − q^r)α_r` of the `χ₀` sum. -/
def n77_ac1_g0 (q : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * n77_ac1_al0 q r

/-- The terms `(−1)^r q^{r(r+1)/2}α'_r` of the `χ₁` sum. -/
def n77_ac1_g1 (q : ℂ) (r : ℕ) : ℂ := (-1) ^ r * q ^ ((r + 1).choose 2) * n77_ac1_al1 q r

lemma n77_ac1_sum6 (F : ℕ → ℂ) (j a : ℕ) : ∑ c ∈ range 6, F (6 * j + c + a) =
    F (3 * (2 * j) + a) + F (3 * (2 * j) + a + 1) + F (3 * (2 * j) + a + 2) +
      F (3 * (2 * j + 1) + a) + F (3 * (2 * j + 1) + a + 1) + F (3 * (2 * j + 1) + a + 2) := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  ring_nf

lemma n77_ac1_negpowE (j k : ℕ) : (-1 : ℂ) ^ (3 * (2 * j) + k) = (-1) ^ k := by
  rw [show 3 * (2 * j) + k = 6 * j + k by ring, n77_ac1_negpow]

lemma n77_ac1_negpowO (j k : ℕ) : (-1 : ℂ) ^ (3 * (2 * j + 1) + k) = -(-1) ^ k := by
  rw [show 3 * (2 * j + 1) + k = 6 * j + (k + 3) by ring, n77_ac1_negpow, pow_add]; norm_num

/-- The block identity for `χ₀`: six terms of the `r`-sum against sixty terms of `A`. -/
lemma n77_ac1_blk0 (q : ℂ) (j : ℕ) :
    ∑ c ∈ range 6, n77_ac1_g0 q (6 * j + c + 2) =
      -∑ c ∈ range 60, n77_ac1_aA q (60 * j + c + 12) := by
  rw [n77_ac1_blockA, n77_ac1_sum6]
  simp only [n77_ac1_g0, add_assoc, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl]
  rw [n77_ac1_al0_b2, n77_ac1_al0_b3, n77_ac1_al0_b4, n77_ac1_al0_b2, n77_ac1_al0_b3,
    n77_ac1_al0_b4,
    n77_ac1_choose_eq (3 * (2 * j) + 2) (18 * j ^ 2 + 9 * j + 1)
      (by rw [show 3 * (2 * j) + 2 - 1 = 6 * j + 1 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j) + 3) (18 * j ^ 2 + 15 * j + 3)
      (by rw [show 3 * (2 * j) + 3 - 1 = 6 * j + 2 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j) + 4) (18 * j ^ 2 + 21 * j + 6)
      (by rw [show 3 * (2 * j) + 4 - 1 = 6 * j + 3 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 2) (18 * j ^ 2 + 27 * j + 10)
      (by rw [show 3 * (2 * j + 1) + 2 - 1 = 6 * j + 4 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 3) (18 * j ^ 2 + 33 * j + 15)
      (by rw [show 3 * (2 * j + 1) + 3 - 1 = 6 * j + 5 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 4) (18 * j ^ 2 + 39 * j + 21)
      (by rw [show 3 * (2 * j + 1) + 4 - 1 = 6 * j + 6 by omega]; ring),
    n77_ac1_negpowE, n77_ac1_negpowE, n77_ac1_negpowE, n77_ac1_negpowO, n77_ac1_negpowO,
    n77_ac1_negpowO]
  ring

/-- The block identity for `χ₁`: six terms of the `r`-sum against sixty terms of `B`. -/
lemma n77_ac1_blk1 (q : ℂ) (j : ℕ) :
    ∑ c ∈ range 6, n77_ac1_g1 q (6 * j + c + 0) = ∑ c ∈ range 60, n77_ac1_aB q (60 * j + c) := by
  rw [n77_ac1_blockB, n77_ac1_sum6]
  simp only [n77_ac1_g1, add_zero]
  rw [n77_ac1_al1_b0, n77_ac1_al1_b1, n77_ac1_al1_b2, n77_ac1_al1_b0, n77_ac1_al1_b1,
    n77_ac1_al1_b2,
    n77_ac1_choose_eq (3 * (2 * j) + 1) (18 * j ^ 2 + 3 * j)
      (by rw [show 3 * (2 * j) + 1 - 1 = 6 * j by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j) + 1 + 1) (18 * j ^ 2 + 9 * j + 1)
      (by rw [show 3 * (2 * j) + 1 + 1 - 1 = 6 * j + 1 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j) + 2 + 1) (18 * j ^ 2 + 15 * j + 3)
      (by rw [show 3 * (2 * j) + 2 + 1 - 1 = 6 * j + 2 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 1) (18 * j ^ 2 + 21 * j + 6)
      (by rw [show 3 * (2 * j + 1) + 1 - 1 = 6 * j + 3 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 1 + 1) (18 * j ^ 2 + 27 * j + 10)
      (by rw [show 3 * (2 * j + 1) + 1 + 1 - 1 = 6 * j + 4 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 2 + 1) (18 * j ^ 2 + 33 * j + 15)
      (by rw [show 3 * (2 * j + 1) + 2 + 1 - 1 = 6 * j + 5 by omega]; ring)]
  have e0 : (-1 : ℂ) ^ (3 * (2 * j)) = 1 := by
    rw [show 3 * (2 * j) = 6 * j + 0 by ring, n77_ac1_negpow]; norm_num
  have e1 : (-1 : ℂ) ^ (3 * (2 * j + 1)) = -1 := by
    rw [show 3 * (2 * j + 1) = 6 * j + 3 by ring, n77_ac1_negpow]; norm_num
  simp only [n77_ac1_negpowE, n77_ac1_negpowO, e0, e1]
  ring

/-- **v286 Theorem 330 (a), `χ₀`**: for `0 < ‖q‖ < 1` the defining series of `χ₀` converges at
`1/q` to `2 − A(q)`. -/
theorem n77_ac1_chi0_inv {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_n) (2 - n77_ac1_FA q) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hcs := summable_choose_two hq0 hq
  have hα : Summable fun r ↦ ‖n77_ac1_al0 q r‖ * ‖q‖ ^ r.choose 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ mul_le_mul_of_nonneg_right (n77_ac1_norm_al0_le hq.le r) (by positivity))
      (hcs.mul_left 2)
  have hB := (n77_ac1_lemmaP404_two hq0 hq).1 _ _ (n77_ac1_bp0 hqp) hα
  set g : ℕ → ℂ := n77_ac1_g0 q with hg
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (hcs.mul_left 4) fun r ↦ ?_
    have h1 : ‖(1 : ℂ) - q ^ r‖ ≤ 2 := by
      calc ‖(1 : ℂ) - q ^ r‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ r‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow]; gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ = 2 := by norm_num
    have h2 := n77_ac1_norm_al0_le hq.le r
    simp only [hg, n77_ac1_g0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖q‖ ^ r.choose 2 * ‖1 - q ^ r‖ * ‖n77_ac1_al0 q r‖ ≤ ‖q‖ ^ r.choose 2 * 2 * 2 := by
          gcongr
      _ = 4 * ‖q‖ ^ r.choose 2 := by ring
  have hval : ∑' r, g r = 2 - n77_ac1_FA q := by
    have h1 := n77_ac1_hasSum_blocks ((hasSum_nat_add_iff' 2).mpr hgs.hasSum) 6
    have h2 := n77_ac1_hasSum_blocks
      ((hasSum_nat_add_iff' 12).mpr (n77_ac1_summable_aA hq).of_norm.hasSum) 60
    have h3 := h2.neg.congr_fun fun j ↦ n77_ac1_blk0 q j
    have h4 := h1.unique h3
    have e1 : ∑ i ∈ range 2, g i = 1 - q := by
      simp [hg, n77_ac1_g0, sum_range_succ, n77_ac1_al0_zero, n77_ac1_al0_one]
    have e2 : ∑ i ∈ range 12, n77_ac1_aA q i = 1 + q := by
      simp [n77_ac1_aA, sum_range_succ, n26_p4_chiA]
    rw [e1, e2] at h4
    rw [n77_ac1_FA]
    linear_combination h4
  rw [show (∑' r : ℕ, (-1) ^ r * q ^ r.choose 2 * (1 - q ^ r) * n77_ac1_al0 q r) =
    2 - n77_ac1_FA q from hval] at hB
  refine hB.congr_fun fun n ↦ ?_
  rw [n77_ac1_chi0_term hq0 hq n]

/-- **v286 Theorem 330 (a), `χ₁`**: for `0 < ‖q‖ < 1` the defining series of `χ₁` converges at
`1/q` to `−qB(q)`. -/
theorem n77_ac1_chi1_inv {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1)) (-q * n77_ac1_FB q) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hcs : Summable fun r : ℕ ↦ ‖q‖ ^ (r + 1).choose 2 :=
    (summable_nat_add_iff 1).mpr (summable_choose_two hq0 hq)
  have hα : Summable fun r ↦ ‖n77_ac1_al1 q r‖ * ‖q‖ ^ (r + 1).choose 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ mul_le_mul_of_nonneg_right (n77_ac1_norm_al1_le hq.le r) (by positivity))
      (hcs.mul_left 2)
  have hB := (n77_ac1_lemmaP404_two hq0 hq).2 _ _ (n77_ac1_bp1 hqp) hα
  set g : ℕ → ℂ := n77_ac1_g1 q with hg
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (hcs.mul_left 2) fun r ↦ ?_
    have h2 := n77_ac1_norm_al1_le hq.le r
    simp only [hg, n77_ac1_g1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖q‖ ^ (r + 1).choose 2 * ‖n77_ac1_al1 q r‖ ≤ ‖q‖ ^ (r + 1).choose 2 * 2 := by gcongr
      _ = 2 * ‖q‖ ^ (r + 1).choose 2 := by ring
  have hval : ∑' r, g r = n77_ac1_FB q := by
    have h1 := n77_ac1_hasSum_blocks hgs.hasSum 6
    have h2 := n77_ac1_hasSum_blocks (n77_ac1_summable_aB hq).of_norm.hasSum 60
    have h3 := h2.congr_fun fun j ↦ n77_ac1_blk1 q j
    rw [n77_ac1_FB]
    exact h1.unique h3
  rw [show (∑' r : ℕ, (-1) ^ r * q ^ (r + 1).choose 2 * n77_ac1_al1 q r) =
    n77_ac1_FB q from hval] at hB
  have h1q : (1 : ℂ) - q ≠ 0 := fun h0 ↦ by
    have : q = 1 := by linear_combination -h0
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  have hB' := hB.mul_left (-q / (1 - q))
  rw [show -q / (1 - q) * ((1 - q) * n77_ac1_FB q) = -q * n77_ac1_FB q by field_simp] at hB'
  refine hB'.congr_fun fun n ↦ ?_
  rw [n77_ac1_chi1_term hq0 hq n]

/-- **v286 Theorem 330 (a)**: `χ₀(1/q) = 2 − A(q)` and `χ₁(1/q) = −qB(q)` for `0 < ‖q‖ < 1`, the
defining series converging at `1/q`.
Scope: `q ≠ 0` (needed for `1/q`); `A`, `B` are the series of the notation.
[formalises: v286 Theorem 330 (a)] -/
theorem n77_ac1_thm330_a {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_n) (2 - n77_ac1_FA q) ∧
      HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1)) (-q * n77_ac1_FB q) :=
  ⟨n77_ac1_chi0_inv hq0 hq, n77_ac1_chi1_inv hq0 hq⟩

/-! ### Theorem 330 (b) -/

/-- Ramanujan's third-order `f(q) = Σ_{n≥0} q^{n²}/(−q; q)_n²`. -/
def n77_ac1_f (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) / ((-q; q)_n) ^ 2

/-- `f⋆(q) = 1 + Σ_{n≥1} (−1)^{n+1}qⁿ/(−q; q)_n` (written with `n + 1` for `n`). -/
def n77_ac1_fstar (q : ℂ) : ℂ := 1 + ∑' n : ℕ, (-1) ^ n * q ^ (n + 1) / (-q; q)_(n + 1)

/-- **v286 Theorem 330 (b)**: for `‖q‖ < 1` the series of `f` converges to `f⋆(q)`, so
`f⋆(q) = f(q)`. The proof is the text's, through the Rogers–Fine identity at `α = 0`
(`QSeries.Analytic.RogersFineZero.hasSum_rf0`, proved for all `‖Q‖ < 1`, `‖τ‖ < 1`).
[formalises: v286 Theorem 330 (b)] -/
theorem n77_ac1_thm330_b {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2) / ((-q; q)_n) ^ 2) (n77_ac1_fstar q) ∧
      n77_ac1_fstar q = n77_ac1_f q := by
  open QSeries.Analytic.RogersFineZero in
  have hτ : ‖-q‖ < 1 := by rwa [norm_neg]
  have hneg : ∀ n, (-q; q)_n ≠ 0 := poch_tau_ne hq hτ
  have hsplit : ∀ n, (-q; q)_(n + 1) = (1 + q) * (-q * q; q)_n := fun n ↦ by
    rw [qPochhammer_succ]; ring
  have h1q : (1 : ℂ) + q ≠ 0 := by
    have := hneg 1; rwa [qPochhammer_one, sub_neg_eq_add] at this
  have hβ : ∀ n, (-q * q; q)_n ≠ 0 := fun n h ↦ hneg (n + 1) (by rw [hsplit, h, mul_zero])
  have hRF := hasSum_rf0 hq hτ hβ
  have hfs : n77_ac1_fstar q = 1 + q / (1 + q) * Fs q (-q * q) (-q) := by
    rw [n77_ac1_fstar, Fs, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [hsplit, neg_pow]
    have := hβ n
    field_simp
    ring
  have hterm : ∀ n, q ^ ((n + 1) ^ 2) / ((-q; q)_(n + 1)) ^ 2 =
      q / (1 + q) * T q (-q * q) (-q) n := by
    intro n
    have he : (n + 1) ^ 2 = n * (n - 1) + 3 * n + 1 := by
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have hs : (-q * q) ^ n * (-q) ^ n = q ^ (3 * n) := by
      rw [← mul_pow, show -q * q * -q = q ^ 3 by ring, ← pow_mul]
    rw [T, mul_assoc ((-q * q) ^ n) _ _, ← mul_assoc ((-q * q) ^ n), hs, he, sq, hsplit n]
    have := hβ n
    have := hneg (n + 1)
    rw [hsplit n] at this
    field_simp
    ring
  have hA : HasSum (fun n : ℕ ↦ q ^ ((n + 1) ^ 2) / ((-q; q)_(n + 1)) ^ 2)
      (q / (1 + q) * Fs q (-q * q) (-q)) := by
    simpa only [hterm] using hRF.mul_left (q / (1 + q))
  have hB : HasSum (fun n : ℕ ↦ q ^ (n ^ 2) / ((-q; q)_n) ^ 2) (n77_ac1_fstar q) := by
    rw [hfs]
    have hA' : HasSum (fun n : ℕ ↦ q ^ ((n + 1) ^ 2) / ((-q; q)_(n + 1)) ^ 2)
        ((1 + q / (1 + q) * Fs q (-q * q) (-q)) -
          ∑ i ∈ range 1, q ^ (i ^ 2) / ((-q; q)_i) ^ 2) := by
      simpa using hA
    exact (hasSum_nat_add_iff' (f := fun n : ℕ ↦ q ^ (n ^ 2) / ((-q; q)_n) ^ 2) 1).mp hA'
  exact ⟨hB, hB.tsum_eq.symm⟩

end MockTheta.N77
