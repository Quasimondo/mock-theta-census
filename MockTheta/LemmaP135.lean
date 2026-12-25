module

public import MockTheta.LemmaP134
import Mathlib.Tactic
import Mathlib.RingTheory.LaurentSeries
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
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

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

/-- The Gaussian binomial `[κ; (κ + t)/2]` in `q`, `0` unless `κ ≡ t mod 2` and `|t| ≤ κ`. -/
def gbq {R : Type*} [CommSemiring R] (q : R) (κ : ℕ) (t : ℤ) : R :=
  if ((κ : ℤ) + t) % 2 = 0 ∧ |t| ≤ κ then qChoose q κ (((κ + t) / 2).toNat) else 0

/-- The Gaussian binomial `[κ; (κ + t)/2]` at `Q = s²`. -/
noncomputable def gb (κ : ℕ) (t : ℤ) : K⟦X⟧ := gbq (X ^ 2) κ t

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
  rw [sum_congr rfl e, gb, gbq]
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

/-! ## Lemma P135 (iii): `ϑ_ρ`, `G_{r,ρ}` and `Y_κ(r, ρ)` -/

/-- The exponent of `Q` in `ϑ_ρ`: `(k+1)j² − ρj`. -/
def aE (k : ℕ) (ρ j : ℤ) : ℤ := (k + 1) * j ^ 2 - ρ * j

lemma aE_nonneg (k : ℕ) (ρ j : ℤ) (hρ : |ρ| ≤ k) : |j| ≤ aE k ρ j := by
  have h1 : ρ * j ≤ k * |j| := by
    calc ρ * j ≤ |ρ * j| := le_abs_self _
      _ = |ρ| * |j| := abs_mul _ _
      _ ≤ k * |j| := mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
  have h2 : |j| ≤ j ^ 2 := by have := Int.le_self_sq |j|; rwa [sq_abs] at this
  rw [aE]
  have : (k : ℤ) * |j| ≤ k * j ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- `ϑ_ρ(z) = Σ_j Q^{(k+1)j² − ρj}·z^{ρ − 2(k+1)j}` (v151). -/
noncomputable def ϑ (k : ℕ) (ρ : ℤ) : ZR K :=
  ∑' j : ℤ, ι (X ^ (2 * (aE k ρ j).toNat)) * z (ρ - 2 * (k + 1) * j)

/-- `G_{r,ρ}(z) = (z^{−r} − z^r)·(ϑ_ρ(z) − ϑ_{−ρ}(z))` (v151). -/
noncomputable def G (k : ℕ) (r ρ : ℤ) : ZR K := (z (-r) - z r) * (ϑ k ρ - ϑ k (-ρ))

lemma hasSum_ϑ (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) : HasSum
    (fun j : ℤ ↦ ι (X ^ (2 * (aE k ρ j).toNat)) * z (ρ - 2 * (k + 1) * j)) (ϑ (K := K) k ρ) := by
  refine Summable.hasSum ?_
  have ht : Tendsto (fun j : ℤ ↦ 2 * (aE k ρ j).toNat) cofinite atTop := by
    refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
    refine (Set.finite_Icc (-(b : ℤ)) b).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hj
    have := aE_nonneg k ρ j hρ
    rw [Set.mem_Icc, ← abs_le]; omega
  have := PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop ht
    (f := fun j : ℤ ↦ (z (ρ - 2 * (k + 1) * j) : ZR K)) (q := X)
  convert this using 2 with j
  rw [map_pow, ι_X, mul_comm]

/-- The coefficient of `z^M` in `ϑ_ρ`. -/
noncomputable def ϑc (k : ℕ) (ρ M : ℤ) (S : Finset ℤ) : K⟦X⟧ :=
  ∑ j ∈ S, if ρ - 2 * (k + 1) * j = M then X ^ (2 * (aE k ρ j).toNat) else 0

/-- The window of `j` needed for the coefficients of `z^M`, `|M| ≤ B`. -/
def win (B : ℕ) : Finset ℤ := Icc (-(B : ℤ)) B

lemma CT_ϑ (k : ℕ) (ρ M : ℤ) (hρ : |ρ| ≤ k) (B : ℕ) (hB : |M| + |ρ| ≤ B) :
    CT (ϑ (K := K) k ρ * z (-M)) = ϑc k ρ M (win B) := by
  have h := hasSum_CT ((hasSum_ϑ (K := K) k ρ hρ).mul_right (z (-M)))
  simp only [mul_assoc, ← z_add, CT_ι_mul_z] at h
  refine (h.unique (hasSum_sum_of_ne_finset_zero (s := win B) fun j hj ↦ ?_)).trans ?_
  · have hk : (0 : ℤ) ≤ k := by positivity
    simp only [ite_eq_right_iff]
    intro he
    exfalso
    apply hj
    rw [win, mem_Icc]
    have := neg_abs_le ρ; have := le_abs_self ρ; have := neg_abs_le M; have := le_abs_self M
    rcases le_or_gt 0 j with hj0 | hj0
    · constructor <;> nlinarith [mul_nonneg hk hj0]
    · constructor <;> nlinarith [mul_nonneg hk (le_of_lt (neg_pos.2 hj0))]
  · refine sum_congr rfl fun j _ ↦ ?_
    exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl

/-- `Y_κ(r, ρ) = Σ_j (Q^{(k+1)j² − ρj}[κ; (κ − r + ρ)/2 − (k+1)j] −
Q^{(k+1)j² + ρj}[κ; (κ − r − ρ)/2 − (k+1)j])` (v151), `[κ; (κ + t)/2]` as `gb κ t`. The sum is
written over `|j| ≤ κ + |r| + |ρ|`; the other terms vanish (`Y_win`). -/
noncomputable def Y (k κ : ℕ) (r ρ : ℤ) : K⟦X⟧ :=
  ∑ j ∈ win (κ + r.natAbs + ρ.natAbs), (X ^ (2 * (aE k ρ j).toNat) * gb κ (ρ - r - 2 * (k + 1) * j)
    - X ^ (2 * (aE k (-ρ) j).toNat) * gb κ (-ρ - r - 2 * (k + 1) * j))

lemma gb_out (κ : ℕ) (t : ℤ) (h : (κ : ℤ) < |t|) : (gb κ t : K⟦X⟧) = 0 := by
  rw [gb, gbq, ite_eq_right_iff]; exact fun h' ↦ absurd h'.2 (by linarith)

lemma win_far {B : ℕ} {j : ℤ} (h : j ∉ win B) : (B : ℤ) < |j| := by
  rw [win, mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h <;> [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega

lemma far_t (k κ : ℕ) (r ρ j : ℤ) (h : ((κ + r.natAbs + ρ.natAbs : ℕ) : ℤ) < |j|) (e : ℤ)
    (he : e = ρ ∨ e = -ρ) : (κ : ℤ) < |e - r - 2 * (k + 1) * j| := by
  have hk : (0 : ℤ) ≤ k := by positivity
  push_cast at h
  have := neg_abs_le ρ; have := le_abs_self ρ; have := neg_abs_le r; have := le_abs_self r
  rcases le_or_gt 0 j with hj0 | hj0
  · rw [abs_of_nonneg hj0] at h
    rw [lt_abs]; right
    rcases he with rfl | rfl <;> nlinarith [mul_nonneg hk hj0]
  · rw [abs_of_neg hj0] at h
    rw [lt_abs]; left
    rcases he with rfl | rfl <;> nlinarith [mul_nonneg hk (le_of_lt (neg_pos.2 hj0))]

lemma Y_win (k κ : ℕ) (r ρ : ℤ) (B : ℕ) (hB : κ + r.natAbs + ρ.natAbs ≤ B) :
    (Y k κ r ρ : K⟦X⟧) = ∑ j ∈ win B, (X ^ (2 * (aE k ρ j).toNat) *
      gb κ (ρ - r - 2 * (k + 1) * j) - X ^ (2 * (aE k (-ρ) j).toNat) *
        gb κ (-ρ - r - 2 * (k + 1) * j)) := by
  rw [Y]
  refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun j _ hj ↦ ?_
  have := win_far hj
  rw [gb_out _ _ (far_t k κ r ρ j this ρ (Or.inl rfl)),
    gb_out _ _ (far_t k κ r ρ j this (-ρ) (Or.inr rfl))]
  ring

lemma sum_win_neg (B : ℕ) (f : ℤ → K⟦X⟧) : ∑ j ∈ win B, f (-j) = ∑ j ∈ win B, f j := by
  refine sum_nbij' (fun j ↦ -j) (fun j ↦ -j) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j _ ↦ neg_neg j)
    (fun j _ ↦ neg_neg j) (fun j _ ↦ rfl)
  all_goals simp only [win, mem_Icc] at hj ⊢; omega

lemma aE_neg (k : ℕ) (ρ j : ℤ) : aE k (-ρ) (-j) = aE k ρ j := by rw [aE, aE]; ring

lemma aE_neg' (k : ℕ) (ρ j : ℤ) : aE k ρ (-j) = aE k (-ρ) j := by rw [aE, aE]; ring

lemma sum_ite_add (S : Finset ℤ) (c : ℤ → K⟦X⟧) (p q : ℤ → Prop) [DecidablePred p]
    [DecidablePred q] : ∑ j ∈ S, c j * ((if p j then 1 else 0) + (if q j then 1 else 0)) =
      ∑ j ∈ S, (if p j then c j else 0) + ∑ j ∈ S, (if q j then c j else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- **Lemma P135 (iii)** (v151). For every integer `N`, `Σ_κ Y_κ(r, ρ)·μ_{N,κ}/(Q)_κ` is the
coefficient of `z^N` in `G_{r,ρ}(z)`, and `G_{r,ρ}(1/z) = G_{r,ρ}(z)`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`, `k ≥ 1`, `r` an integer,
`1 ≤ ρ ≤ k`. The coefficient of `z^N` is `CT[G·z^{−N}]`; `G(1/z) = G(z)` is stated for the
coefficients. The sum over `κ` is written over `κ ≤ |N|` (the other terms vanish by (ii)).
`ϑ_ρ` is a sum in the topology of coefficientwise convergence (`hasSum_ϑ`).

[formalises: v151 Lemma P135 (iii)] -/
theorem lemmaP135_iii (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (N : ℤ) :
    ∑ κ ∈ range (N.natAbs + 1), Y k κ r ρ * (μ N κ * Pinv κ : K⟦X⟧) = CT (G k r ρ * z (-N)) ∧
      CT (G (K := K) k r ρ * z (-N)) = CT (G k r ρ * z N) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have hρa' : |-ρ| ≤ k := by rwa [abs_neg]
  have main : ∀ N : ℤ, ∑ κ ∈ range (N.natAbs + 1), Y k κ r ρ * (μ N κ * Pinv κ : K⟦X⟧) =
      CT (G k r ρ * z (-N)) := by
    intro N
    set B := N.natAbs + r.natAbs + ρ.natAbs with hB
    have hBM : ∀ M : ℤ, M = N + r ∨ M = N - r → |M| + |ρ| ≤ B := by
      intro M hM
      rw [hB]; push_cast
      rcases hM with rfl | rfl
      · linarith [abs_add_le N r]
      · linarith [abs_sub N r]
    -- the left side
    have hL : ∑ κ ∈ range (N.natAbs + 1), Y k κ r ρ * (μ N κ * Pinv κ : K⟦X⟧) =
        ∑ j ∈ win B, (X ^ (2 * (aE k ρ j).toNat) * ((if ρ - r - 2 * (k + 1) * j = N then 1 else 0)
          + (if ρ - r - 2 * (k + 1) * j = -N then 1 else 0)) - X ^ (2 * (aE k (-ρ) j).toNat) *
          ((if -ρ - r - 2 * (k + 1) * j = N then 1 else 0) +
            (if -ρ - r - 2 * (k + 1) * j = -N then 1 else 0))) := by
      rw [sum_congr rfl fun κ hκ ↦ by
        rw [Y_win k κ r ρ B (by have := mem_range.1 hκ; omega), sum_mul]]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← (lemmaP135_ii (K := K) h2).2.2.2.2 N, ← (lemmaP135_ii (K := K) h2).2.2.2.2 N,
        mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun κ _ ↦ by ring
    -- the right side
    have hG : G k r ρ * z (-N) = (ϑ k ρ * z (-(N + r)) - ϑ k (-ρ) * z (-(N + r))) -
        (ϑ k ρ * z (-(N - r)) - ϑ (K := K) k (-ρ) * z (-(N - r))) := by
      rw [G, show -(N + r) = -r + -N by ring, show -(N - r) = r + -N by ring, z_add, z_add]
      ring
    rw [hL, hG, map_sub, map_sub, map_sub, CT_ϑ k ρ _ hρa B (hBM _ (Or.inl rfl)),
      CT_ϑ k (-ρ) _ hρa' B (by rw [abs_neg]; exact hBM _ (Or.inl rfl)),
      CT_ϑ k ρ _ hρa B (hBM _ (Or.inr rfl)),
      CT_ϑ k (-ρ) _ hρa' B (by rw [abs_neg]; exact hBM _ (Or.inr rfl)), ϑc, ϑc, ϑc, ϑc]
    rw [sum_sub_distrib, sum_ite_add, sum_ite_add]
    rw [← sum_win_neg B (fun j ↦ if -ρ - 2 * (k + 1) * j = N - r then
      X ^ (2 * (aE k (-ρ) j).toNat) else (0 : K⟦X⟧)),
      ← sum_win_neg B (fun j ↦ if ρ - 2 * (k + 1) * j = N - r then
      X ^ (2 * (aE k ρ j).toNat) else (0 : K⟦X⟧))]
    simp only [aE_neg']
    have c : ∀ (e : ℤ) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q], (∀ j, p j ↔ q j) →
        ∑ j ∈ win B, (if p j then X ^ (2 * (aE k e j).toNat) else (0 : K⟦X⟧)) =
          ∑ j ∈ win B, if q j then X ^ (2 * (aE k e j).toNat) else 0 :=
      fun e p q _ _ h ↦ sum_congr rfl fun j _ ↦ if_congr (h j) rfl rfl
    rw [c ρ (fun j ↦ ρ - r - 2 * (k + 1) * j = N) (fun j ↦ ρ - 2 * (k + 1) * j = N + r)
        (fun j ↦ by constructor <;> intro h <;> linarith),
      c ρ (fun j ↦ ρ - r - 2 * (k + 1) * j = -N) (fun j ↦ -ρ - 2 * (k + 1) * -j = N - r)
        (fun j ↦ by constructor <;> intro h <;> linarith),
      c (-ρ) (fun j ↦ -ρ - r - 2 * (k + 1) * j = N) (fun j ↦ -ρ - 2 * (k + 1) * j = N + r)
        (fun j ↦ by constructor <;> intro h <;> linarith),
      c (-ρ) (fun j ↦ -ρ - r - 2 * (k + 1) * j = -N) (fun j ↦ ρ - 2 * (k + 1) * -j = N - r)
        (fun j ↦ by constructor <;> intro h <;> linarith)]
    ring
  refine ⟨main N, ?_⟩
  rw [← main, ← neg_neg N, ← main, neg_neg, Int.natAbs_neg]
  simp_rw [(lemmaP135_ii (K := K) h2).2.2.2.1 N]

/-! ## Lemma P135 (i): the finitized characters at `1/Q` -/

lemma qChoose_inv {F : Type*} [Field F] {q : F} (hq : q ≠ 0) :
    ∀ n m : ℕ, m ≤ n → qChoose q⁻¹ n m * q ^ (m * (n - m)) = qChoose q n m
  | _, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | n + 1, m + 1, h => by
    rw [qChoose_succ_succ, qChoose_succ_succ', add_mul]
    congr 1
    · rw [← qChoose_inv hq n m (by omega), show (m + 1) * (n + 1 - (m + 1)) = (n - m) + m * (n - m)
        by rw [Nat.add_sub_add_right, add_mul, one_mul, add_comm], pow_add]
      ring
    · rcases Nat.lt_or_ge m n with hmn | hmn
      · rw [← qChoose_inv hq n (m + 1) (by omega), inv_pow,
          show (m + 1) * (n + 1 - (m + 1)) = (m + 1) + (m + 1) * (n - (m + 1)) by
          rw [Nat.add_sub_add_right, show n - m = 1 + (n - (m + 1)) by omega, mul_add, mul_one],
          pow_add]
        field_simp
        ring
      · rw [qChoose_eq_zero_of_lt (by omega), qChoose_eq_zero_of_lt (by omega)]
        ring

/-- `[κ; (κ+t)/2]` at `1/q` is `q^{−m(κ−m)}[κ; (κ+t)/2]` with `m = (κ + t)/2`. -/
lemma gbq_inv {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (κ : ℕ) (t : ℤ) :
    gbq q⁻¹ κ t = q ^ (-(((κ + t) / 2) * (κ - (κ + t) / 2))) * gbq q κ t := by
  rw [gbq, gbq]
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, ((κ : ℤ) + t) / 2 = m := ⟨_, (Int.toNat_of_nonneg (by
      rw [abs_le] at h; omega)).symm⟩
    have hmk : m ≤ κ := by rw [abs_le] at h; omega
    rw [hm, Int.toNat_natCast, ← qChoose_inv hq κ m hmk, mul_comm, mul_assoc,
      show ((m : ℤ) * (κ - m)) = ((m * (κ - m) : ℕ) : ℤ) by push_cast [hmk]; ring,
      zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
  · rw [mul_zero]

/-- `Q = s²` in `K((s))`. -/
noncomputable def Qt : K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K (X ^ 2)

lemma Qt_ne_zero : (Qt : K⸨X⸩) ≠ 0 := by
  rw [Qt, Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  exact pow_ne_zero _ X_ne_zero

lemma gbq_out {R : Type*} [CommSemiring R] (q : R) (κ : ℕ) (t : ℤ) (h : (κ : ℤ) < |t|) :
    gbq q κ t = 0 := by
  rw [gbq, ite_eq_right_iff]; exact fun h' ↦ absurd h'.2 (by linarith)

/-- `X̃_κ(r, ρ)`: the finitized character `X_κ(r, ρ)` of `M(k, k+1)` at `1/Q` (v143, v151),
in `K((s))`. The sum is written over `|j| ≤ κ + |r| + |ρ|`; the other terms vanish
(`Xt_win`). -/
noncomputable def Xt (k κ : ℕ) (r ρ : ℤ) : K⸨X⸩ :=
  ∑ j ∈ win (κ + r.natAbs + ρ.natAbs),
    (Qt⁻¹ ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) * gbq Qt⁻¹ κ (ρ - r - 2 * (k + 1) * j)
      - Qt⁻¹ ^ ((k * j + r) * ((k + 1) * j + ρ)) * gbq Qt⁻¹ κ (-ρ - r - 2 * (k + 1) * j))

lemma Xt_win (k κ : ℕ) (r ρ : ℤ) (B : ℕ) (hB : κ + r.natAbs + ρ.natAbs ≤ B) :
    (Xt k κ r ρ : K⸨X⸩) = ∑ j ∈ win B,
      (Qt⁻¹ ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) * gbq Qt⁻¹ κ (ρ - r - 2 * (k + 1) * j)
        - Qt⁻¹ ^ ((k * j + r) * ((k + 1) * j + ρ)) * gbq Qt⁻¹ κ (-ρ - r - 2 * (k + 1) * j)) := by
  rw [Xt]
  refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun j _ hj ↦ ?_
  have := win_far hj
  rw [gbq_out _ _ _ (far_t k κ r ρ j this ρ (Or.inl rfl)),
    gbq_out _ _ _ (far_t k κ r ρ j this (-ρ) (Or.inr rfl))]
  ring

lemma map_gb (κ : ℕ) (t : ℤ) : HahnSeries.ofPowerSeries ℤ K (gb κ t) = gbq (Qt (K := K)) κ t := by
  rw [gb, gbq, gbq]
  split_ifs
  · rw [map_qChoose, Qt]
  · exact map_zero _

lemma term_inv (κ : ℕ) (t e E a : ℤ)
    (h : ∀ m : ℤ, ((κ : ℤ) + t) % 2 = 0 → 2 * m = κ + t → e - E - m * (κ - m) = a) :
    (Qt : K⸨X⸩) ^ e * (Qt⁻¹ ^ E * gbq Qt⁻¹ κ t) = Qt ^ a * gbq Qt κ t := by
  by_cases hp : ((κ : ℤ) + t) % 2 = 0
  · rw [gbq_inv Qt_ne_zero, inv_zpow', ← mul_assoc, ← mul_assoc, ← zpow_add₀ Qt_ne_zero,
      ← zpow_add₀ Qt_ne_zero, ← h ((κ + t) / 2) hp (by omega)]
    ring_nf
  · have h0 : ∀ q : K⸨X⸩, gbq q κ t = 0 := fun q ↦ by
      rw [gbq, ite_eq_right_iff]; exact fun h' ↦ absurd h'.1 hp
    rw [h0, h0]; ring

lemma map_X_pow_aE (k : ℕ) (ρ j : ℤ) (hρ : |ρ| ≤ k) :
    HahnSeries.ofPowerSeries ℤ K (X ^ (2 * (aE k ρ j).toNat)) = (Qt : K⸨X⸩) ^ aE k ρ j := by
  rw [pow_mul, map_pow, ← Qt, ← zpow_natCast, Int.toNat_of_nonneg
    ((abs_nonneg j).trans (aE_nonneg k ρ j hρ))]

/-- The Gaussian binomials and `Y_κ(r, ρ)` in a general `q`. -/
def Yq {R : Type*} [CommRing R] (q : R) (k κ : ℕ) (r ρ : ℤ) : R :=
  ∑ j ∈ win (κ + r.natAbs + ρ.natAbs), (q ^ (aE k ρ j).toNat * gbq q κ (ρ - r - 2 * (k + 1) * j)
    - q ^ (aE k (-ρ) j).toNat * gbq q κ (-ρ - r - 2 * (k + 1) * j))

lemma Y_eq_Yq (k κ : ℕ) (r ρ : ℤ) : (Y k κ r ρ : K⟦X⟧) = Yq (X ^ 2) k κ r ρ := by
  rw [Y, Yq]
  exact sum_congr rfl fun j _ ↦ by rw [pow_mul, pow_mul, gb, gb]

lemma map_gbq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (κ : ℕ) (t : ℤ) :
    f (gbq q κ t) = gbq (f q) κ t := by
  rw [gbq, gbq]; split_ifs
  · exact map_qChoose (f := f)
  · exact map_zero f

/-- **Lemma P135 (i)** (v151). `Q^{(κ² − (ρ−r)²)/4}·X̃_κ(r, ρ) = Y_κ(r, ρ)`, a polynomial in `Q`
with integer coefficients.

Scope: in `K((s))`, `Q = s²`, `K` any field, `k ≥ 1`, `r` an integer, `1 ≤ ρ ≤ k`, `κ ≥ 0`.
The identity is stated for `κ ≡ ρ − r mod 2` (where the exponent is an integer); for the other
parity both `X̃_κ(r, ρ)` and `Y_κ(r, ρ)` are `0`, which is stated too. `X_κ(r, ρ)` is the
finitized character of v143 (`Xt` at `1/Q`); "a polynomial with integer coefficients" is stated
as `Y_κ(r, ρ) = P(Q)` for a `P ∈ ℤ[q]`.

[formalises: v151 Lemma P135 (i)] -/
theorem lemmaP135_i (k κ : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    ((((κ : ℤ) + ρ - r) % 2 = 0 → (Qt : K⸨X⸩) ^ (((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4) * Xt k κ r ρ =
      HahnSeries.ofPowerSeries ℤ K (Y k κ r ρ)) ∧
    (((κ : ℤ) + ρ - r) % 2 ≠ 0 → (Xt k κ r ρ : K⸨X⸩) = 0 ∧ (Y k κ r ρ : K⟦X⟧) = 0)) ∧
    ∃ P : Polynomial ℤ, (Y k κ r ρ : K⟦X⟧) = P.eval₂ (Int.castRingHom K⟦X⟧) (X ^ 2) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have hρa' : |-ρ| ≤ k := by rwa [abs_neg]
  have hk : (0 : ℤ) ≤ k := by positivity
  refine ⟨⟨fun hp ↦ ?_, fun hp ↦ ?_⟩, ⟨Yq Polynomial.X k κ r ρ, ?_⟩⟩
  · obtain ⟨c, hc⟩ : ∃ c : ℤ, (κ : ℤ) = ρ - r + 2 * c := ⟨((κ : ℤ) - (ρ - r)) / 2, by omega⟩
    have he : ((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4 = c * (ρ - r + c) :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    rw [he, Xt, Y, mul_sum, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_mul, map_mul, map_X_pow_aE k ρ j hρa, map_X_pow_aE k (-ρ) j hρa', map_gb,
      map_gb, mul_sub]
    congr 1
    · refine term_inv κ _ _ _ _ fun m _ hm ↦ ?_
      have hm' : m = ρ - r + c - (k + 1) * j := by linarith
      subst hm'
      rw [aE, hc]; ring
    · refine term_inv κ _ _ _ _ fun m _ hm ↦ ?_
      have hm' : m = c - r - (k + 1) * j := by linarith
      subst hm'
      rw [aE, hc]; ring
  · have h0 : ∀ (q : K⸨X⸩) (j : ℤ), gbq q κ (ρ - r - 2 * (k + 1) * j) = 0 ∧
        gbq q κ (-ρ - r - 2 * (k + 1) * j) = 0 := fun q j ↦
      ⟨by rw [gbq, ite_eq_right_iff]; intro h; rw [mul_assoc] at h; omega,
        by rw [gbq, ite_eq_right_iff]; intro h; rw [mul_assoc] at h; omega⟩
    refine ⟨sum_eq_zero fun j _ ↦ by rw [(h0 _ j).1, (h0 _ j).2]; ring, ?_⟩
    have h1 : ∀ j : ℤ, (gb κ (ρ - r - 2 * (k + 1) * j) : K⟦X⟧) = 0 ∧
        (gb κ (-ρ - r - 2 * (k + 1) * j) : K⟦X⟧) = 0 := fun j ↦
      ⟨by rw [gb, gbq, ite_eq_right_iff]; intro h; rw [mul_assoc] at h; omega,
        by rw [gb, gbq, ite_eq_right_iff]; intro h; rw [mul_assoc] at h; omega⟩
    exact sum_eq_zero fun j _ ↦ by rw [(h1 j).1, (h1 j).2]; ring
  · rw [Y_eq_Yq, Yq, Yq, ← Polynomial.coe_eval₂RingHom, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_gbq, map_gbq, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]

end MockTheta.RS
