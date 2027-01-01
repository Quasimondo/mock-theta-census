module

public import MockTheta.BlrRadialEst
import Mathlib.Tactic

/-!
# BLR `k = 1` paper, radial limits: the double sums `T_δ(x; Q)` and their three parts

`T_δ(x; Q) = Σ_{a,b ≥ 1} x^{a−1+δ} Q^{ab} (Q^{a+b+δ}; Q)_∞` (indices `a = i + 1`, `b = j + 1`),
split into the rows `a ≤ m`, the columns `b ≤ m < a` and the rest `a, b > m`, as in the proof of
Theorem 1.6 of the paper (v250 Theorem 275 (2), (3)).
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset

/-- The summand `Q^{ab} (Q^{a+b+δ}; Q)_∞` of `T_δ` at `a = i + 1`, `b = j + 1`. -/
noncomputable def bld_g (δ : ℕ) (Q : ℂ) (i j : ℕ) : ℂ :=
  Q ^ ((i + 1) * (j + 1)) * bld_pinf Q (i + j + 2 + δ)

/-- `T_δ(x; Q) = Σ_{a,b ≥ 1} x^{a−1+δ} Q^{ab} (Q^{a+b+δ}; Q)_∞`. For `x = 1`, `δ = 0, 1` these are
the double sums of the paper's Theorem 1.2: `P₁ = −T₀/2`, `P₃ = ((Q; Q)_∞ − T₁)/2` (paper (8.1)). -/
noncomputable def bld_T (δ : ℕ) (x Q : ℂ) : ℂ := ∑' p : ℕ × ℕ, x ^ (p.1 + δ) * bld_g δ Q p.1 p.2

variable {δ : ℕ} {Q x : ℂ}

lemma bld_g_symm (δ : ℕ) (Q : ℂ) (i j : ℕ) : bld_g δ Q i j = bld_g δ Q j i := by
  unfold bld_g; rw [mul_comm (i + 1), add_comm i j]

lemma bld_row_eq_tsum (δ : ℕ) (Q : ℂ) (i : ℕ) : bld_row δ Q i = ∑' j, bld_g δ Q i j := rfl

lemma bld_norm_g_le (hQ : ‖Q‖ < 1) (i j : ℕ) :
    ‖bld_g δ Q i j‖ ≤ Real.exp (1 / (1 - ‖Q‖)) * (‖Q‖ ^ i * ‖Q‖ ^ j) := by
  unfold bld_g
  rw [norm_mul, norm_pow, mul_comm, ← pow_add]
  exact mul_le_mul (bld_norm_pinf_le hQ _)
    (pow_le_pow_of_le_one (norm_nonneg _) hQ.le (by nlinarith)) (by positivity) (by positivity)

lemma bld_summable_T (hQ : ‖Q‖ < 1) (hx : ‖x‖ ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ x ^ (p.1 + δ) * bld_g δ Q p.1 p.2 := by
  have hg := summable_geometric_of_lt_one (norm_nonneg Q) hQ
  refine Summable.of_norm_bounded
    ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left
      (Real.exp (1 / (1 - ‖Q‖)))) fun p ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (bld_norm_g_le hQ _ _)

lemma bld_summable_g_col (hQ : ‖Q‖ < 1) (j : ℕ) : Summable fun i : ℕ ↦ bld_g δ Q i j := by
  simp_rw [bld_g_symm δ Q _ j]
  exact bld_summable_row hQ δ j

/-- **The three parts**: `T_δ = H + V + I`. -/
lemma bld_T_split (hQ : ‖Q‖ < 1) (hx : ‖x‖ ≤ 1) (m : ℕ) :
    bld_T δ x Q = ∑ i ∈ range m, x ^ (i + δ) * bld_row δ Q i +
      ∑' i : ℕ, x ^ (i + m + δ) * ∑ j ∈ range m, bld_g δ Q (i + m) j +
        ∑' p : ℕ × ℕ, x ^ (p.1 + m + δ) * bld_g δ Q (p.1 + m) (p.2 + m) := by
  set f : ℕ → ℕ → ℂ := fun i j ↦ x ^ (i + δ) * bld_g δ Q i j with hf
  have hS : Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := bld_summable_T hQ hx
  have hinj : Function.Injective fun p : ℕ × ℕ ↦ (p.1 + m, p.2 + m) := by
    intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega
  have hS' : Summable fun p : ℕ × ℕ ↦ f (p.1 + m) (p.2 + m) :=
    (hS.comp_injective hinj).congr fun p ↦ rfl
  have hG : Summable fun i : ℕ ↦ ∑' j, f i j := hS.prod
  have hG' : Summable fun i : ℕ ↦ ∑' j, f (i + m) j := (summable_nat_add_iff m).mpr hG
  have hB : Summable fun i : ℕ ↦ ∑' j, f (i + m) (j + m) := hS'.prod
  have e3 : ∀ i, ∑' j, f i j = x ^ (i + δ) * bld_row δ Q i := fun i ↦ by
    simp only [hf]; rw [tsum_mul_left]; rfl
  have e4 : ∀ i, ∑' j, f (i + m) j = x ^ (i + m + δ) * ∑ j ∈ range m, bld_g δ Q (i + m) j +
      ∑' j, f (i + m) (j + m) := fun i ↦ by
    have hs : Summable fun j ↦ f (i + m) j := (bld_summable_row hQ δ (i + m)).mul_left _
    rw [← hs.sum_add_tsum_nat_add m]
    simp only [hf, mul_sum]
  have hA : Summable fun i : ℕ ↦ x ^ (i + m + δ) * ∑ j ∈ range m, bld_g δ Q (i + m) j :=
    (hG'.sub hB).congr fun i ↦ by rw [e4]; ring
  calc bld_T δ x Q = ∑' p : ℕ × ℕ, f p.1 p.2 := rfl
    _ = ∑' i, ∑' j, f i j := hS.tsum_prod
    _ = ∑ i ∈ range m, ∑' j, f i j + ∑' i, ∑' j, f (i + m) j :=
        (hG.sum_add_tsum_nat_add m).symm
    _ = ∑ i ∈ range m, x ^ (i + δ) * bld_row δ Q i + (∑' i : ℕ, x ^ (i + m + δ) *
          ∑ j ∈ range m, bld_g δ Q (i + m) j + ∑' i, ∑' j, f (i + m) (j + m)) := by
        rw [sum_congr rfl fun i _ ↦ e3 i, tsum_congr e4, hA.tsum_add hB]
    _ = _ := by rw [← hS'.tsum_prod, add_assoc]

/-- The columns at `x = 1`: `V = Σ_{b ≤ m} ρ_b − Σ_{a, b ≤ m} Q^{ab} (Q^{a+b+δ}; Q)_∞`. -/
lemma bld_V_one (hQ : ‖Q‖ < 1) (m : ℕ) :
    ∑' i : ℕ, (1 : ℂ) ^ (i + m + δ) * ∑ j ∈ range m, bld_g δ Q (i + m) j =
      ∑ j ∈ range m, bld_row δ Q j - ∑ j ∈ range m, ∑ i ∈ range m, bld_g δ Q j i := by
  simp only [one_pow, one_mul]
  rw [Summable.tsum_finsetSum fun j _ ↦ (summable_nat_add_iff m).mpr (bld_summable_g_col hQ j),
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hs : Summable fun i ↦ bld_g δ Q j i := bld_summable_row hQ δ j
  rw [bld_row_eq_tsum, ← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]
  exact tsum_congr fun i ↦ bld_g_symm δ Q _ _

end MockTheta.BlrRadial
