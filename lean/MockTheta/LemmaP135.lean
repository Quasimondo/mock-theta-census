module

public import MockTheta.LemmaP134
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P135 (v151): the finitized characters against Θ

The moments `μ_{N,κ} = CT[Θ·z^N·H_κ]` for every integer `N`, the orthogonality of the q-Hermite
polynomials against `Θ`, and the expansion of `z^N + z^{−N}` in the `H_κ`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The moments -/

/-- `μ_{N,κ} = CT[Θ·z^N·H_κ]` (v151). -/
noncomputable def μ (N : ℤ) (κ : ℕ) : K⟦X⟧ := CT (Θ * (H κ * z N))

lemma μ_neg (N : ℤ) (κ : ℕ) : (μ (-N) κ : K⟦X⟧) = μ N κ := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, N = κ + 2 * k ∨ N = κ + 2 * k + 1 :=
    ⟨(N - κ) / 2, by omega⟩
  · rw [μ, μ, show -((κ : ℤ) + 2 * k) = κ + 2 * (-k - κ) by ring, CT_Θ_H_gen, CT_Θ_H_gen]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi := mem_range.mp hi
    rw [show κ + 1 - 1 - i = κ - i by omega, qChoose_symm (by omega), ← θc_neg]
    congr 1
    push_cast [show i ≤ κ by omega]
    ring
  · rw [μ, μ, show -((κ : ℤ) + 2 * k + 1) = κ + 2 * (-k - κ - 1) + 1 by ring, CT_Θ_H_odd,
      CT_Θ_H_odd]

lemma μ_small (N : ℤ) (κ : ℕ) (h : |N| < κ) : (μ N κ : K⟦X⟧) = 0 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, N = κ + 2 * k ∨ N = κ + 2 * k + 1 :=
    ⟨(N - κ) / 2, by omega⟩
  · rw [abs_lt] at h
    exact CT_Θ_H_neg κ k (by omega) (by omega)
  · exact CT_Θ_H_odd κ k

lemma μ_parity (N : ℤ) (κ : ℕ) (h : ¬ Even (N - κ)) : (μ N κ : K⟦X⟧) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, N = κ + 2 * k + 1 := ⟨(N - κ) / 2, by
    rw [Int.not_even_iff] at h; omega⟩
  rw [μ, hk]; exact CT_Θ_H_odd κ k

lemma μ_self (κ : ℕ) (hκ : 1 ≤ κ) : (μ κ κ : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_κ := by
  obtain ⟨m, rfl⟩ : ∃ m, κ = m + 1 := ⟨κ - 1, by omega⟩
  have := CT_Θ_H (K := K) (m + 1) 0
  simp only [CharP.cast_eq_zero, mul_zero, add_zero, pow_zero, Nat.choose_zero_succ,
    one_mul] at this
  rw [μ, this, lemmaP126_iii.2.1]

lemma μ_zero : (μ 0 0 : K⟦X⟧) = 2 := by
  have := CT_Θ_H (K := K) 0 0
  simp only [CharP.cast_eq_zero, mul_zero, add_zero, pow_zero, Nat.choose_zero_succ,
    one_mul] at this
  rw [μ, this, lemmaP126_iii.2.2]

lemma CT_Θ_H_ι_z (l : ℕ) (c : K⟦X⟧) (N : ℤ) :
    CT (Θ * (H l * (ι c * z N))) = c * μ N l := CT_Θ_H_ι l c N

/-- `CT[Θ·H_λ·H_κ] = Σ_m [κ; m]·μ_{κ−2m,λ}`. -/
lemma CT_Θ_H_H (l κ : ℕ) : CT (Θ * (H l * H κ)) =
    ∑ i ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ i * μ ((κ : ℤ) - 2 * i) l := by
  nth_rewrite 2 [MockTheta.ZS.H]
  rw [mul_sum, mul_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  exact CT_Θ_H_ι l _ _

/-- Orthogonality: `CT[Θ·H_λ·H_κ] = 0` for `κ < λ`. -/
lemma CT_Θ_H_H_lt (l κ : ℕ) (h : κ < l) : CT (Θ (K := K) * (H l * H κ)) = 0 := by
  rw [CT_Θ_H_H]
  refine sum_eq_zero fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [μ_small _ _ (by rw [abs_lt]; omega), mul_zero]

/-- `CT[Θ·H_κ²] = 2(Q)_κ` for `κ ≥ 1` and `2` for `κ = 0`. -/
lemma CT_Θ_H_sq (κ : ℕ) : CT (Θ (K := K) * (H κ * H κ)) =
    2 * ((X : K⟦X⟧) ^ 2; X ^ 2)_κ := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · have := μ_zero (K := K)
    rw [μ, H_zero, z_zero, one_mul] at this
    rw [H_zero, one_mul, this]
    simp
  rw [CT_Θ_H_H, sum_eq_add 0 κ (by omega)]
  · rw [qChoose_zero, Nat.cast_zero, mul_zero, sub_zero, μ_self κ hκ, qChoose_self,
      show (κ : ℤ) - 2 * κ = -κ by ring, μ_neg, μ_self κ hκ]
    ring
  · intro i hi hne
    have := mem_range.mp hi
    rw [μ_small _ _ (by rw [abs_lt]; omega), mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-! ## The expansion of `z^N + z^{−N}` in the q-Hermite polynomials -/

/-- `f` is a combination of `H₀, …, H_N` with coefficients in `K[[s]]`. -/
def InV (N : ℕ) (f : ZR K) : Prop :=
  ∃ a : ℕ → K⟦X⟧, f = ∑ κ ∈ range (N + 1), ι (a κ) * H κ

lemma InV_mono {N N' : ℕ} (h : N ≤ N') {f : ZR K} (hf : InV N f) : InV N' f := by
  obtain ⟨a, rfl⟩ := hf
  refine ⟨fun κ ↦ if κ ≤ N then a κ else 0, ?_⟩
  rw [← sum_subset (range_subset_range.2 (by omega : N + 1 ≤ N' + 1))]
  · exact sum_congr rfl fun κ hκ ↦ by
      simp only [show κ ≤ N by have := mem_range.1 hκ; omega, ↓reduceIte]
  · intro κ _ hκ
    simp only [show ¬ κ ≤ N by rw [mem_range] at hκ; omega, ↓reduceIte, map_zero, zero_mul]

lemma InV_add {N : ℕ} {f g : ZR K} (hf : InV N f) (hg : InV N g) : InV N (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by rw [← sum_add_distrib]; exact sum_congr rfl fun κ _ ↦ by simp [add_mul]⟩

lemma InV_smul {N : ℕ} (c : K⟦X⟧) {f : ZR K} (hf : InV N f) : InV N (ι c * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun κ ↦ c * a κ, by rw [mul_sum]; exact sum_congr rfl fun κ _ ↦ by rw [map_mul]; ring⟩

lemma InV_H {N κ : ℕ} (h : κ ≤ N) : InV N (H κ : ZR K) :=
  ⟨fun i ↦ if i = κ then 1 else 0, by
    rw [sum_eq_single κ (fun i _ hi ↦ by simp only [hi, ↓reduceIte, map_zero, zero_mul])
      (fun hκ ↦ absurd (mem_range.2 (by omega)) hκ)]
    simp only [↓reduceIte, map_one, one_mul]⟩

lemma InV_sum {N : ℕ} {ι' : Type*} (s : Finset ι') (f : ι' → ZR K) (h : ∀ i ∈ s, InV N (f i)) :
    InV N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact InV_add (h i (mem_insert_self _ _)) (ih fun j hj ↦ h j (mem_insert_of_mem hj))

lemma z_add_z_neg_abs (M : ℤ) : (z M + z (-M) : ZR K) = z |M| + z (-|M|) := by
  rcases abs_cases M with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  rw [neg_neg, add_comm]

lemma H_reflect (N : ℕ) : (H N : ZR K) =
    ∑ i ∈ range (N + 1), ι (qChoose (X ^ 2 : K⟦X⟧) N i) * z (-((N : ℤ) - 2 * i)) := by
  rw [H, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.1 hi
  rw [show N + 1 - 1 - i = N - i by omega, qChoose_symm (by omega)]
  congr 2
  push_cast [show i ≤ N by omega]
  ring

/-- `z^N + z^{−N}` is a combination of `H₀, …, H_N` (char `K ≠ 2`). -/
lemma InV_z (h2 : (2 : K) ≠ 0) (N : ℕ) : InV N (z N + z (-N) : ZR K) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ ↦ 2, ?_⟩
    simp only [zero_add, range_one, sum_singleton, H_zero, mul_one, Nat.cast_zero, neg_zero,
      z_zero, map_ofNat]
    norm_num
  -- `2(z^N + z^{−N}) = 2H_N − Σ_{0<i<N} [N; i](z^{N−2i} + z^{2i−N})`
  have key : (2 : ZR K) * (z N + z (-N)) = 2 * H N - ∑ i ∈ Ioo 0 N,
      ι (qChoose (X ^ 2 : K⟦X⟧) N i) * (z ((N : ℤ) - 2 * i) + z (-((N : ℤ) - 2 * i))) := by
    have e : (2 : ZR K) * H N = ∑ i ∈ range (N + 1), ι (qChoose (X ^ 2 : K⟦X⟧) N i) *
        (z ((N : ℤ) - 2 * i) + z (-((N : ℤ) - 2 * i))) := by
      rw [two_mul]
      nth_rewrite 2 [H_reflect]
      rw [H, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    have hsplit : range (N + 1) = insert 0 (insert N (Ioo 0 N)) := by
      ext i; simp only [mem_range, mem_insert, mem_Ioo]; omega
    rw [e, hsplit, sum_insert (by simp; omega), sum_insert (by simp)]
    simp only [qChoose_zero, qChoose_self, map_one, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    rw [show (N : ℤ) - 2 * N = -N by ring, neg_neg]
    ring
  have hmid : InV N (∑ i ∈ Ioo 0 N, ι (qChoose (X ^ 2 : K⟦X⟧) N i) *
      (z ((N : ℤ) - 2 * i) + z (-((N : ℤ) - 2 * i)))) := by
    refine InV_sum _ _ fun i hi ↦ InV_smul _ ?_
    rw [mem_Ioo] at hi
    rw [z_add_z_neg_abs]
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = |(N : ℤ) - 2 * i| := ⟨_, Int.toNat_of_nonneg (abs_nonneg _)⟩
    rw [← hM]
    have hlt : |(N : ℤ) - 2 * i| < N := abs_lt.2 ⟨by omega, by omega⟩
    have hMN : M < N := by omega
    exact InV_mono hMN.le (ih M hMN)
  have h2' : ι (C (2⁻¹ : K)) * (2 : ZR K) = 1 := by
    rw [show (2 : ZR K) = ι (C (2 : K)) by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul,
      inv_mul_cancel₀ h2,
      map_one, map_one]
  have : (z N + z (-N) : ZR K) = ι (C (2⁻¹ : K)) * (2 * H N - ∑ i ∈ Ioo 0 N,
      ι (qChoose (X ^ 2 : K⟦X⟧) N i) * (z ((N : ℤ) - 2 * i) + z (-((N : ℤ) - 2 * i)))) := by
    rw [← key, ← mul_assoc, h2', one_mul]
  rw [this]
  refine InV_smul _ ?_
  rw [sub_eq_add_neg, ← neg_one_mul, show (-1 : ZR K) = ι (-1) by simp]
  exact InV_add (by
      rw [show (2 : ZR K) = ι 2 from (map_ofNat ι 2).symm]; exact InV_smul _ (InV_H le_rfl))
    (InV_smul _ hmid)

lemma CT_Θ_H_ι_mul (l : ℕ) (c : K⟦X⟧) (f : ZR K) :
    CT (Θ * (H l * (ι c * f))) = c * CT (Θ * (H l * f)) := by
  rw [← CT_ι_mul]; congr 1; ring

/-- `z^N + z^{−N} = Σ_{κ≤N} μ_{N,κ}·H_κ(z)/(Q)_κ` (char `K ≠ 2`). -/
lemma expand_z (h2 : (2 : K) ≠ 0) (N : ℕ) : (z N + z (-N) : ZR K) =
    ∑ κ ∈ range (N + 1), ι (μ N κ * Pinv κ) * H κ := by
  obtain ⟨a, ha⟩ := InV_z h2 N
  rw [ha]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl := mem_range.1 hl
  have hpair := congrArg (fun f ↦ CT (Θ * (H l * f))) ha
  rw [mul_add, mul_add, map_add, ← μ, ← μ, μ_neg, mul_sum, mul_sum, map_sum] at hpair
  simp only [CT_Θ_H_ι_mul] at hpair
  rw [sum_eq_single l (fun κ _ hκ ↦ by
      rcases lt_or_gt_of_ne hκ with h | h
      · rw [CT_Θ_H_H_lt l κ h, mul_zero]
      · rw [mul_comm (H l), CT_Θ_H_H_lt κ l h, mul_zero])
    (fun h ↦ absurd (mem_range.2 (by omega)) h), CT_Θ_H_sq] at hpair
  have h2' : (2 : K⟦X⟧) ≠ 0 := by
    rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm]
    exact fun h ↦ h2 (C_injective (h.trans (map_zero C).symm))
  have e : 2 * (a l * ((X : K⟦X⟧) ^ 2; X ^ 2)_l) = 2 * μ N l := by
    rw [two_mul (μ _ _), hpair]; ring
  have e2 := mul_left_cancel₀ h2' e
  have : a l = μ N l * Pinv l := by
    rw [← e2, mul_assoc, poch_mul_Pinv, mul_one]
  rw [this]

/-- The Gaussian binomial `[κ; (κ + t)/2]` at `Q = s²`, `0` unless `κ ≡ t mod 2` and `|t| ≤ κ`. -/
noncomputable def gb (κ : ℕ) (t : ℤ) : K⟦X⟧ :=
  if ((κ : ℤ) + t) % 2 = 0 ∧ |t| ≤ κ then qChoose (X ^ 2 : K⟦X⟧) κ (((κ + t) / 2).toNat) else 0

lemma CT_z_mul_z (m t : ℤ) : CT (z m * z (-t) : ZR K) = if m = t then 1 else 0 := by
  rw [← z_add, ← one_mul (z _), ← map_one ι, CT_ι_mul_z]
  simp only [show m + -t = 0 ↔ m = t by omega]

/-- The coefficient of `z^t` in `H_κ` is `[κ; (κ + t)/2]`. -/
lemma CT_H_z (κ : ℕ) (t : ℤ) : CT (H κ * z (-t) : ZR K) = gb κ t := by
  rw [H_reflect, sum_mul, map_sum]
  have e : ∀ i ∈ range (κ + 1), CT (ι (qChoose (X ^ 2 : K⟦X⟧) κ i) * z (-((κ : ℤ) - 2 * i)) *
      z (-t) : ZR K) = if i = ((κ + t) / 2).toNat ∧ ((κ : ℤ) + t) % 2 = 0 ∧ |t| ≤ κ then
        qChoose (X ^ 2 : K⟦X⟧) κ i else 0 := by
    intro i hi
    have := mem_range.1 hi
    rw [mul_assoc, ← z_add, CT_ι_mul_z]
    congr 1
    apply propext
    rw [abs_le]
    omega
  rw [sum_congr rfl e, gb]
  split_ifs with hc
  · rw [sum_eq_single (((κ : ℤ) + t) / 2).toNat]
    · simp only [hc, and_self, ↓reduceIte]
    · intro i _ hi; simp only [hi, false_and, ↓reduceIte]
    · intro h; exfalso; apply h; rw [mem_range]; rw [abs_le] at hc; omega
  · exact sum_eq_zero fun i _ ↦ by simp only [hc, and_false, ↓reduceIte]

/-- **Lemma P135 (ii)** (v151), the sum: `Σ_κ [κ; (κ+t)/2]·μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}`
for `N ≥ 0`. -/
lemma sum_gb_μ_nat (h2 : (2 : K) ≠ 0) (N : ℕ) (t : ℤ) :
    ∑ κ ∈ range (N + 1), gb κ t * (μ N κ * Pinv κ : K⟦X⟧) =
      (if t = N then 1 else 0) + (if t = -N then 1 else 0) := by
  have := congrArg (fun f ↦ CT (f * z (-t))) (expand_z (K := K) h2 N)
  rw [add_mul, map_add, CT_z_mul_z, CT_z_mul_z, sum_mul, map_sum] at this
  simp only [eq_comm (a := (N : ℤ)), eq_comm (a := -(N : ℤ))] at this
  rw [this]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [mul_assoc, CT_ι_mul, CT_H_z, mul_comm]

/-- **Lemma P135 (ii)** (v151). The moments `μ_{N,κ} = CT[Θ·z^N·H_κ]` vanish unless
`N ≡ κ mod 2` and `|N| ≥ κ`, `μ_{±κ,κ} = (Q)_κ` for `κ ≥ 1`, `μ_{0,0} = 2`,
`μ_{−N,κ} = μ_{N,κ}`, and for all integers `N`, `t`
`Σ_κ [κ; (κ + t)/2]·μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field of characteristic `≠ 2` (needed only for the
sum; it is used to divide by `CT[Θ·H₀²] = 2`). The sum is written over `κ ≤ |N|`; the terms
with `κ > |N|` vanish by the first statement. `[κ; m]` is `gb`, `1/(Q)_κ` is `Pinv`.

[formalises: v151 Lemma P135 (ii)] -/
theorem lemmaP135_ii (h2 : (2 : K) ≠ 0) :
    (∀ (N : ℤ) (κ : ℕ), (¬ Even (N - κ) ∨ |N| < κ) → (μ N κ : K⟦X⟧) = 0) ∧
    (∀ κ : ℕ, 1 ≤ κ → (μ κ κ : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_κ ∧
      (μ (-κ) κ : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_κ) ∧
    (μ 0 0 : K⟦X⟧) = 2 ∧ (∀ (N : ℤ) (κ : ℕ), (μ (-N) κ : K⟦X⟧) = μ N κ) ∧
    ∀ N t : ℤ, ∑ κ ∈ range (N.natAbs + 1), gb κ t * (μ N κ * Pinv κ : K⟦X⟧) =
      (if t = N then 1 else 0) + (if t = -N then 1 else 0) := by
  refine ⟨fun N κ h ↦ h.elim (μ_parity N κ) (μ_small N κ), fun κ hκ ↦
    ⟨μ_self κ hκ, by rw [μ_neg, μ_self κ hκ]⟩, μ_zero, μ_neg, fun N t ↦ ?_⟩
  rcases le_or_gt 0 N with hN | hN
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n := ⟨N.toNat, by omega⟩
    rw [Int.natAbs_natCast, sum_gb_μ_nat h2]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = -n := ⟨N.natAbs, by omega⟩
    simp_rw [Int.natAbs_neg, Int.natAbs_natCast, μ_neg]
    rw [sum_gb_μ_nat h2, neg_neg, add_comm]

end MockTheta.RS
