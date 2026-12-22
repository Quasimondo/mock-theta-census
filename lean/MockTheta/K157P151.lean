module

public import MockTheta.K157P152
public import MockTheta.SchurForms
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v157 Lemma P151: the homogeneous solutions as `q`-Hermite moments of two theta series

`𝒜 = Σ_j Q^{10j²+2j}(z^{−10j} − z^{−10j−2}) + s³Σ_j Q^{10j²+8j}(z^{−10j−3} − z^{−10j−5})` and
`s·ℬ = sΣ_j Q^{10j²+6j}(z^{−10j−2} − z^{−10j−4}) + Σ_j Q^{10j²+4j}(z^{−10j−1} − z^{−10j−3})`
(`ℬ` itself has the term `s⁻¹`), both in `K[z, z⁻¹][[s]]`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `Σ_j s^{e_j}(z^{−p−10j} − z^{−p'−10j})`. -/
noncomputable def km_W (e : ℤ → ℕ) (p p' : ℤ) : ZR K :=
  ∑' j, ι (X ^ e j) * (z (-p - 10 * j) - z (-p' - 10 * j))

lemma km_hasSum_W {e : ℤ → ℕ} (he : Tendsto e cofinite atTop) (p p' : ℤ) :
    HasSum (fun j ↦ ι (X ^ e j) * (z (-p - 10 * j) - z (-p' - 10 * j)) : ℤ → ZR K)
      (km_W e p p') :=
  (km_summable he fun j ↦ ⟨z (-p - 10 * j) - z (-p' - 10 * j), by rw [km_ι_X_pow]⟩).hasSum

/-- `CT[W·H_κ] = Σ_j s^{e_j}([κ; (κ+p+10j)/2] − [κ; (κ+p'+10j)/2])`, in `K((s))`. -/
lemma km_hasSum_CT_W {e : ℤ → ℕ} (he : Tendsto e cofinite atTop) (p p' : ℤ) (κ : ℕ) :
    HasSum (fun j ↦ (sL : K⸨X⸩) ^ (e j) * (gbq Qt κ (p + 10 * j) - gbq Qt κ (p' + 10 * j)))
      (km_Lp (CT (km_W e p p' * H κ : ZR K))) := by
  have h := hasSum_coe (hasSum_CT ((km_hasSum_W (K := K) he p p').mul_right (H κ)))
  refine h.congr_fun fun j ↦ ?_
  symm
  rw [show -p - 10 * j = -(p + 10 * j) by ring, show -p' - 10 * j = -(p' + 10 * j) by ring,
    mul_assoc, CT_ι_mul, sub_mul, map_sub, mul_comm (z _), mul_comm (z _), CT_H_z, CT_H_z,
    map_mul, map_sub, map_gb, map_gb, map_pow]
  rfl

lemma km_tendsto_e20 (b c : ℤ) (hc : ∀ j : ℤ, 0 ≤ 20 * j ^ 2 + b * j + c) :
    Tendsto (fun j : ℤ ↦ (20 * j ^ 2 + b * j + c).toNat) cofinite atTop := by
  have := km_tendsto_quad 20 b c (by norm_num)
  exact tendsto_atTop.2 fun B ↦ (tendsto_atTop.1 this B).mono fun j hj ↦ by
    have := hc j; omega

/-- `V107.gb q κ c = [κ; c]` is `gbq q κ t` when `2c = κ − t` (by the symmetry). -/
lemma km_gbS {F : Type*} [Field F] (q : F) (κ : ℕ) (c t : ℤ) (h : 2 * c = κ - t) :
    MockTheta.V107.gb q κ c = gbq q κ t := by
  rw [MockTheta.V107.gb_symm q κ c (κ - c) (by ring), MockTheta.V107.gb, gbq]
  split_ifs with h0 h1 h1
  · congr 1; omega
  · rw [abs_le] at h1
    rw [qChoose_eq_zero_of_lt]
    by_contra h2
    exact h1 ⟨by omega, by omega, by omega⟩
  · rw [abs_le] at h1; omega
  · rfl

lemma km_gbq_odd {F : Type*} [Field F] (q : F) (κ : ℕ) (t : ℤ) (h : ¬ 2 ∣ (κ : ℤ) + t) :
    gbq q κ t = 0 := by
  rw [gbq]
  split_ifs with h'
  · exact absurd (Int.dvd_of_emod_eq_zero h'.1) h
  · rfl

lemma km_hasSum_finsum (M : ℕ) {f : ℤ → K⸨X⸩} (hf : ∀ j, (M : ℤ) < |j| → f j = 0) :
    HasSum f (∑ᶠ j, f j) := by
  have hs : Function.support f ⊆ ↑(Finset.Icc (-(M : ℤ)) M) := fun j hj ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra h
    exact hj (hf j (by rw [lt_abs]; omega))
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    by_contra h
    exact hj (hs h)

/-- The exponents of `𝒜` and `s·ℬ` (in `s`). -/
def km_eA1 (j : ℤ) : ℕ := (20 * j ^ 2 + 4 * j + 0).toNat
def km_eA2 (j : ℤ) : ℕ := (20 * j ^ 2 + 16 * j + 3).toNat
def km_eB1 (j : ℤ) : ℕ := (20 * j ^ 2 + 12 * j + 1).toNat
def km_eB2 (j : ℤ) : ℕ := (20 * j ^ 2 + 8 * j + 0).toNat

lemma km_q_nonneg (b c : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 20) (hc : 0 ≤ c) (j : ℤ) :
    0 ≤ 20 * j ^ 2 + b * j + c := by
  rcases le_or_gt 0 j with h | h
  · positivity
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (show 20 * j + b ≤ 0 by omega)]

lemma km_tA1 : Tendsto km_eA1 cofinite atTop :=
  km_tendsto_e20 4 0 (km_q_nonneg 4 0 (by norm_num) (by norm_num) le_rfl)
lemma km_tA2 : Tendsto km_eA2 cofinite atTop :=
  km_tendsto_e20 16 3 (km_q_nonneg 16 3 (by norm_num) (by norm_num) (by norm_num))
lemma km_tB1 : Tendsto km_eB1 cofinite atTop :=
  km_tendsto_e20 12 1 (km_q_nonneg 12 1 (by norm_num) (by norm_num) (by norm_num))
lemma km_tB2 : Tendsto km_eB2 cofinite atTop :=
  km_tendsto_e20 8 0 (km_q_nonneg 8 0 (by norm_num) (by norm_num) le_rfl)

/-- `𝒜(z)`. -/
noncomputable def km_𝒜 : ZR K := km_W km_eA1 0 2 + km_W km_eA2 3 5

/-- `s·ℬ(z)`. -/
noncomputable def km_sℬ : ZR K := km_W km_eB1 2 4 + km_W km_eB2 1 3

lemma km_sL_pow (n : ℕ) (m : ℤ) (h : (n : ℤ) = m) : (sL : K⸨X⸩) ^ n = sL ^ m := by
  rw [← zpow_natCast, h]

lemma km_Qt_pow (n : ℕ) : (Qt : K⸨X⸩) ^ n = sL ^ (2 * (n : ℤ)) := by
  rw [← zpow_natCast, km_Qt_zpow]

lemma km_gb_far {F : Type*} [Field F] (q : F) (L : ℕ) (i : ℕ) (δ : ℤ) (j : ℤ)
    (hL : (L : ℤ) ≤ 2 * i + 1) (hδ : 0 ≤ δ ∧ δ ≤ 2) (hj : ((i + 1 : ℕ) : ℤ) < |j|) :
    MockTheta.V107.gb q L ((i : ℤ) - 5 * j - δ) = 0 := by
  refine MockTheta.V107.gb_of_lt q L ?_
  rw [lt_abs] at hj
  push_cast at hj
  omega

/-- The even and odd terms of `a`. -/
lemma km_P151_a (κ : ℕ) :
    MockTheta.V107.aSeq (Qt : K⸨X⸩) κ = sL ^ κ * km_Lp (CT (km_𝒜 * H κ : ZR K)) := by
  have hS := (km_hasSum_CT_W (K := K) km_tA1 0 2 κ).add (km_hasSum_CT_W km_tA2 3 5 κ)
  rw [← map_add, ← map_add (CT (K := K)), ← add_mul, ← km_𝒜] at hS
  have hS' := hS.mul_left ((sL : K⸨X⸩) ^ κ)
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' κ
  · rw [(MockTheta.V107.lemmaP82 _ Qt_ne_zero i).1]
    refine (hS'.unique ?_).symm
    have hf := (km_hasSum_finsum (i + 1) (f := fun j : ℤ ↦ (Qt : K⸨X⸩) ^ (10 * j ^ 2 + 2 * j) *
      (MockTheta.V107.gb Qt (2 * i) (i - 5 * j) - MockTheta.V107.gb Qt (2 * i) (i - 5 * j - 1)))
      fun j hj ↦ by
        have g0 := km_gb_far (Qt : K⸨X⸩) (2 * i) i 0 j (by push_cast; omega) (by norm_num) hj
        rw [sub_zero] at g0
        rw [g0, km_gb_far _ _ i 1 j (by push_cast; omega) (by norm_num) hj, sub_zero,
          mul_zero]).mul_left
      ((Qt : K⸨X⸩) ^ i)
    refine hf.congr_fun fun j ↦ ?_
    rw [km_gbS _ _ _ (0 + 10 * j) (by push_cast; ring),
      km_gbS _ _ _ (2 + 10 * j) (by push_cast; ring),
      km_gbq_odd _ _ (3 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega),
      km_gbq_odd _ _ (5 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega), sub_self,
      mul_zero, add_zero, km_Qt_pow, km_Qt_zpow, ← mul_assoc, ← mul_assoc,
      km_sL_pow (km_eA1 j) (20 * j ^ 2 + 4 * j + 0) (by
        simp only [km_eA1]
        exact Int.toNat_of_nonneg (km_q_nonneg 4 0 (by norm_num) (by norm_num) le_rfl j)),
      km_sL_pow (2 * i) (2 * (i : ℤ)) (by push_cast; ring), ← zpow_add₀ km_sL_ne,
      ← zpow_add₀ km_sL_ne]
    congr 2; ring
  · rw [(MockTheta.V107.lemmaP82 _ Qt_ne_zero i).2.2.1]
    refine (hS'.unique ?_).symm
    have hf := (km_hasSum_finsum (i + 1) (f := fun j : ℤ ↦ (Qt : K⸨X⸩) ^ (10 * j ^ 2 + 8 * j) *
      (MockTheta.V107.gb Qt (2 * i + 1) (i - 5 * j - 1) -
        MockTheta.V107.gb Qt (2 * i + 1) (i - 5 * j - 2)))
      fun j hj ↦ by
        rw [km_gb_far _ _ i 1 j (by push_cast; omega) (by norm_num) hj,
          km_gb_far _ _ i 2 j (by push_cast; omega) (by norm_num) hj, sub_zero,
          mul_zero]).mul_left ((Qt : K⸨X⸩) ^ (i + 2))
    refine hf.congr_fun fun j ↦ ?_
    rw [km_gbS _ _ _ (3 + 10 * j) (by push_cast; ring),
      km_gbS _ _ _ (5 + 10 * j) (by push_cast; ring),
      km_gbq_odd _ _ (0 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega),
      km_gbq_odd _ _ (2 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega), sub_self,
      mul_zero, zero_add, km_Qt_pow, km_Qt_zpow, ← mul_assoc, ← mul_assoc,
      km_sL_pow (km_eA2 j) (20 * j ^ 2 + 16 * j + 3) (by
        simp only [km_eA2]
        exact Int.toNat_of_nonneg (km_q_nonneg 16 3 (by norm_num) (by norm_num) (by norm_num) j)),
      km_sL_pow (2 * i + 1) (2 * (i : ℤ) + 1) (by push_cast; ring), ← zpow_add₀ km_sL_ne,
      ← zpow_add₀ km_sL_ne]
    congr 2; push_cast; ring

/-- The even and odd terms of `b`: `b_κ = s^{κ−1}·CT[(s·ℬ)·H_κ]`. -/
lemma km_P151_b (κ : ℕ) :
    MockTheta.V107.bSeq (Qt : K⸨X⸩) κ =
      sL ^ ((κ : ℤ) - 1) * km_Lp (CT (km_sℬ * H κ : ZR K)) := by
  have hS := (km_hasSum_CT_W (K := K) km_tB1 2 4 κ).add (km_hasSum_CT_W km_tB2 1 3 κ)
  rw [← map_add, ← map_add (CT (K := K)), ← add_mul, ← km_sℬ] at hS
  have hS' := hS.mul_left ((sL : K⸨X⸩) ^ ((κ : ℤ) - 1))
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' κ
  · rw [(MockTheta.V107.lemmaP82 _ Qt_ne_zero i).2.1]
    refine (hS'.unique ?_).symm
    have hf := (km_hasSum_finsum (i + 1) (f := fun j : ℤ ↦ (Qt : K⸨X⸩) ^ (10 * j ^ 2 + 6 * j) *
      (MockTheta.V107.gb Qt (2 * i) (i - 5 * j - 1) -
        MockTheta.V107.gb Qt (2 * i) (i - 5 * j - 2)))
      fun j hj ↦ by
        rw [km_gb_far _ _ i 1 j (by push_cast; omega) (by norm_num) hj,
          km_gb_far _ _ i 2 j (by push_cast; omega) (by norm_num) hj, sub_zero,
          mul_zero]).mul_left ((Qt : K⸨X⸩) ^ i)
    refine hf.congr_fun fun j ↦ ?_
    rw [km_gbS _ _ _ (2 + 10 * j) (by push_cast; ring),
      km_gbS _ _ _ (4 + 10 * j) (by push_cast; ring),
      km_gbq_odd _ _ (1 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega),
      km_gbq_odd _ _ (3 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega), sub_self,
      mul_zero, add_zero, km_Qt_pow, km_Qt_zpow, ← mul_assoc, ← mul_assoc,
      km_sL_pow (km_eB1 j) (20 * j ^ 2 + 12 * j + 1) (by
        simp only [km_eB1]
        exact Int.toNat_of_nonneg (km_q_nonneg 12 1 (by norm_num) (by norm_num) (by norm_num) j)),
      ← zpow_add₀ km_sL_ne, ← zpow_add₀ km_sL_ne]
    congr 2; push_cast; ring
  · rw [(MockTheta.V107.lemmaP82 _ Qt_ne_zero i).2.2.2]
    refine (hS'.unique ?_).symm
    have hf := (km_hasSum_finsum (i + 1) (f := fun j : ℤ ↦ (Qt : K⸨X⸩) ^ (10 * j ^ 2 + 4 * j) *
      (MockTheta.V107.gb Qt (2 * i + 1) (i - 5 * j) -
        MockTheta.V107.gb Qt (2 * i + 1) (i - 5 * j - 1)))
      fun j hj ↦ by
        have g0 := km_gb_far (Qt : K⸨X⸩) (2 * i + 1) i 0 j (by push_cast; omega) (by norm_num) hj
        rw [sub_zero] at g0
        rw [g0, km_gb_far _ _ i 1 j (by push_cast; omega) (by norm_num) hj, sub_zero,
          mul_zero]).mul_left ((Qt : K⸨X⸩) ^ i)
    refine hf.congr_fun fun j ↦ ?_
    rw [km_gbS _ _ _ (1 + 10 * j) (by push_cast; ring),
      km_gbS _ _ _ (3 + 10 * j) (by push_cast; ring),
      km_gbq_odd _ _ (2 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega),
      km_gbq_odd _ _ (4 + 10 * j) (by rintro ⟨c, hc⟩; push_cast at hc; omega), sub_self,
      mul_zero, zero_add, km_Qt_pow, km_Qt_zpow, ← mul_assoc, ← mul_assoc,
      km_sL_pow (km_eB2 j) (20 * j ^ 2 + 8 * j + 0) (by
        simp only [km_eB2]
        exact Int.toNat_of_nonneg (km_q_nonneg 8 0 (by norm_num) (by norm_num) le_rfl j)),
      ← zpow_add₀ km_sL_ne, ← zpow_add₀ km_sL_ne]
    congr 2; push_cast; ring

/-- **Lemma P151** (v157): for every `κ ≥ 0`, `a_κ = s^κ·CT[𝒜·H_κ]` and
`b_κ = s^κ·CT[ℬ·H_κ]`, with `ℬ = s⁻¹·(s·ℬ)`.

Scope: in `K((s))`, `K` any field, `Q = s²`; `a_κ`, `b_κ` are `aSeq`, `bSeq` of v104 at
`q = Q` (`Qt`), the solutions of `x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1}` with `(a₀, a₁) = (1, 0)`,
`(b₀, b₁) = (0, 1)`; `𝒜` is `km_𝒜` and `s·ℬ` is `km_sℬ` (both in `K[z, z⁻¹][[s]]`, since
`ℬ` has the term `s⁻¹`), so the second identity is stated as `b_κ = s^{κ−1}·CT[(s·ℬ)·H_κ]`.
From Lemma P82 of v104 (`MockTheta.V107.lemmaP82`).

[formalises: v157 Lemma P151] -/
theorem lemmaP151 (κ : ℕ) :
    MockTheta.V107.aSeq (Qt : K⸨X⸩) κ = sL ^ κ * km_Lp (CT (km_𝒜 * H κ : ZR K)) ∧
    MockTheta.V107.bSeq (Qt : K⸨X⸩) κ =
      sL ^ ((κ : ℤ) - 1) * km_Lp (CT (km_sℬ * H κ : ZR K)) :=
  ⟨km_P151_a κ, km_P151_b κ⟩

end MockTheta.KM
