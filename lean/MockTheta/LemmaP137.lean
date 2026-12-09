module

public import MockTheta.LemmaP136
public import MockTheta.LemmaP134
import MockTheta.ForMathlib.ValuedNonarchimedean
import Mathlib.Tactic
import Mathlib.RingTheory.LaurentSeries
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P137 and Theorem 146 (v151): the sums over the lattice values
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Expansion in powers of `z` -/

lemma coeff_CT_mul_z (F : ZR K) (N : ℤ) (n : ℕ) :
    coeff n (CT (F * z (-N))) = (coeff n F).coeff N := by
  rw [coeff_CT, z, coeff_mul_C,
    show (LaurentPolynomial.T (-N) : LaurentPolynomial K) = AddMonoidAlgebra.single (-N) 1 from rfl,
    AddMonoidAlgebra.coeff_mul_single_apply]
  simp

lemma coeff_ι_mul_z (c : K⟦X⟧) (N : ℤ) (n : ℕ) :
    coeff n (ι c * z N : ZR K) = AddMonoidAlgebra.single N (coeff n c) := by
  rw [z, coeff_mul_C, ι, coeff_map, ← LaurentPolynomial.single_eq_C_mul_T]

/-- Every element of `K[z, z⁻¹][[s]]` is the sum of its terms `f_N·z^N`. -/
lemma hasSum_fourier (F : ZR K) : HasSum (fun N : ℤ ↦ ι (CT (F * z (-N))) * z N) F := by
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const]
  intro n
  filter_upwards [eventually_ge_atTop (coeff n F).coeff.support] with s hs
  rw [map_sum]
  ext d
  simp only [coeff_ι_mul_z, coeff_CT_mul_z, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply', Finset.sum_eq_single d]
  · simp
  · intro b _ hb; simp [hb]
  · intro hd
    rw [Finsupp.single_eq_same]
    by_contra h
    exact hd (hs (Finsupp.mem_support_iff.2 h))

/-! ## Series whose `sⁿ`-coefficient involves only `z^N` with `|N| ≤ n` -/

/-- The coefficient of `sⁿ` involves only `z^N` with `|N| ≤ n`. -/
def IsCone (F : ZR K) : Prop := ∀ (n : ℕ) (N : ℤ), (n : ℤ) < |N| → (coeff n F).coeff N = 0

lemma IsCone.mul {F G : ZR K} (hF : IsCone F) (hG : IsCone G) : IsCone (F * G) := by
  intro n N hN
  rw [PowerSeries.coeff_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine sum_eq_zero fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  by_contra h
  have hm := AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 h)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hm
  rw [Finsupp.mem_support_iff] at ha hb
  have h1 : |a| ≤ p.1 := by by_contra h'; exact ha (hF _ _ (by omega))
  have h2 : |b| ≤ p.2 := by by_contra h'; exact hb (hG _ _ (by omega))
  have := abs_add_le a b
  omega

lemma IsCone.add {F G : ZR K} (hF : IsCone F) (hG : IsCone G) : IsCone (F + G) := by
  intro n N hN
  simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF n N hN, hG n N hN,
    add_zero]

lemma isCone_zero : IsCone (0 : ZR K) := by intro n N _; simp

lemma isCone_sum {α : Type*} (S : Finset α) {f : α → ZR K} (h : ∀ a ∈ S, IsCone (f a)) :
    IsCone (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isCone_zero
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb ↦ h b (mem_insert_of_mem hb))

lemma isCone_of_hasSum {α : Type*} {f : α → ZR K} {F : ZR K} (h : HasSum f F)
    (hf : ∀ a, IsCone (f a)) : IsCone F := by
  intro n N hN
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  obtain ⟨S, hS⟩ := (h n).exists
  rw [← hS]
  exact isCone_sum S (fun a _ ↦ hf a) n N hN

lemma isCone_ι_mul (c : K⟦X⟧) {F : ZR K} (hF : IsCone F) : IsCone (ι c * F) := by
  intro n N hN
  rw [PowerSeries.coeff_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine sum_eq_zero fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [ι, coeff_map, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, hF _ _ (by omega), mul_zero]

lemma isCone_z_X (N : ℤ) (m : ℕ) (h : |N| ≤ m) : IsCone (z N * X ^ m : ZR K) := by
  intro n N' hN'
  rw [z, coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [show (LaurentPolynomial.T N : LaurentPolynomial K) = AddMonoidAlgebra.single N 1 from rfl,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    intro e; subst e hn; linarith
  · rfl

/-! ## From `K[[s]]` to `K((s))` -/

/-- A sum in `K[[s]]` (coefficientwise) is a sum in `K((s))`. -/
lemma hasSum_coe {α : Type*} {f : α → K⟦X⟧} {a : K⟦X⟧} (h : HasSum f a) :
    HasSum (fun i ↦ HahnSeries.ofPowerSeries ℤ K (f i)) (HahnSeries.ofPowerSeries ℤ K a) := by
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  rw [HasSum, ← tendsto_sub_nhds_zero_iff]
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [(Filter.eventually_all_finset (range D.toNat)).2 fun m _ ↦ h m] with s hs
  rw [← map_sum, ← map_sub]
  have hv := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (∑ i ∈ s, f i - a)
    (d := D.toNat)).2 fun m hm ↦ by rw [map_sub, hs m (mem_range.2 hm), sub_self]
  refine hv.trans (WithZero.exp_le_exp.2 ?_)
  omega

lemma isCone_H_X (m : ℕ) : IsCone (H m * X ^ m : ZR K) := by
  rw [H, sum_mul]
  refine isCone_sum _ fun i hi ↦ ?_
  have := mem_range.1 hi
  rw [mul_assoc]
  exact isCone_ι_mul _ (isCone_z_X _ _ (by rw [abs_le]; constructor <;> omega))

lemma isCone_E : IsCone (E : ZR K) :=
  isCone_of_hasSum hasSum_E fun n ↦ by
    rw [mul_assoc, mul_comm (X ^ n)]; exact isCone_ι_mul _ (isCone_H_X n)

lemma isCone_Lsz : IsCone (Lsz : ZR K) :=
  isCone_of_hasSum hasSum_Lsz fun n ↦ by
    rw [mul_assoc]; exact isCone_ι_mul _ (isCone_z_X _ _ (by simp))

lemma dvd_of_isCone {F : ZR K} (hF : IsCone F) (N : ℤ) :
    (X : K⟦X⟧) ^ N.natAbs ∣ CT (F * z (-N)) := by
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [coeff_CT_mul_z, hF m N (by rw [Int.abs_eq_natAbs]; omega)]

/-- `ord u_{−κ} ≥ κ` in `Q` (Lemma P119 (a) of v145, for the values `uK`). -/
lemma dvd_uK (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ uK κ := by
  have key : ∀ κ, (X : K⟦X⟧) ^ (2 * κ) ∣ uK κ ∧ (X : K⟦X⟧) ^ (2 * (κ + 1)) ∣ uK (κ + 1) := by
    intro κ
    induction κ with
    | zero => exact ⟨by simp, ⟨-Nminus 1 1, by simp [uK]⟩⟩
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      rw [show κ + 1 + 1 = κ + 2 by ring, uK]
      refine dvd_add (dvd_mul_right _ _) ?_
      obtain ⟨c, hc⟩ := ih.2
      exact ⟨c, by rw [hc]; ring⟩
  exact (key κ).1

/-! ## The sum over `κ` -/

lemma tendsto_max_natAbs : Tendsto (fun p : ℕ × ℤ ↦ max p.1 p.2.natAbs) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine ((Set.finite_Iio b).prod (Set.finite_Icc (-(b : ℤ)) b)).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, max_lt_iff] at hp
  simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
  omega

/-- `Σ_κ Y_κ(r, ρ)·CT[Θ·H_κ·F]/(Q)_κ = CT[G_{r,ρ}·F]` for `F` with `ord f_N ≥ |N|`. -/
lemma hasSum_kappa (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) {F : ZR K}
    (hF : IsCone F) : HasSum (fun κ : ℕ ↦ Y k κ r ρ * Pinv κ * CT (Θ * (H κ * F)))
      (CT (G k r ρ * F)) := by
  set f : ℤ → K⟦X⟧ := fun N ↦ CT (F * z (-N)) with hf
  have hFs := hasSum_fourier F
  set h : ℕ × ℤ → K⟦X⟧ := fun p ↦ Y k p.1 r ρ * Pinv p.1 * (f p.2 * μ p.2 p.1) with hh
  have hκ : ∀ κ : ℕ, HasSum (fun N ↦ h (κ, N)) (Y k κ r ρ * Pinv κ * CT (Θ * (H κ * F))) := by
    intro κ
    have := (hasSum_CT ((hFs.mul_left (Θ * H κ)))).mul_left (Y k κ r ρ * Pinv κ)
    rw [show Θ * H κ * F = Θ * (H κ * F) by ring] at this
    refine this.congr_fun fun N ↦ ?_
    simp only [hh]
    rw [mul_assoc Θ, CT_Θ_H_ι, μ]
  have hN : ∀ N : ℤ, HasSum (fun κ ↦ h (κ, N)) (f N * CT (G k r ρ * z (-N))) := by
    intro N
    rw [← (lemmaP135_iii h2 k r ρ hρ1 hρ N).1, mul_sum]
    have H0 : HasSum (fun κ ↦ h (κ, N)) (∑ κ ∈ range (N.natAbs + 1), h (κ, N)) :=
      hasSum_sum_of_ne_finset_zero (fun κ hκ ↦ by
        simp only [hh]
        rw [μ_small N κ (by rw [mem_range] at hκ; rw [Int.abs_eq_natAbs]; omega), mul_zero,
          mul_zero])
    convert H0 using 1
    exact sum_congr rfl fun κ _ ↦ by simp only [hh]; ring
  have hsum : Summable h := by
    refine summable_of_dvd' tendsto_max_natAbs fun p ↦ ?_
    by_cases hp : p.1 ≤ p.2.natAbs
    · rw [max_eq_right hp]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_of_isCone hF p.2) _) _
    · simp only [hh]
      rw [μ_small p.2 p.1 (by rw [Int.abs_eq_natAbs]; omega), mul_zero, mul_zero]
      exact dvd_zero _
  have hS := hsum.hasSum
  have A := hS.prod_fiberwise hκ
  have B := ((Equiv.prodComm ℤ ℕ).hasSum_iff.2 hS).prod_fiberwise (fun N ↦ hN N)
  have C : HasSum (fun N ↦ f N * CT (G k r ρ * z (-N))) (CT (G k r ρ * F)) := by
    have := hasSum_CT (hFs.mul_left (G k r ρ))
    refine this.congr_fun fun N ↦ ?_
    rw [mul_left_comm, CT_ι_mul, (lemmaP135_iii h2 k r ρ hρ1 hρ N).2]
  rwa [B.unique C] at A

/-! ## The sums `𝔑_{r,ρ}` -/

/-- `s` in `K((s))`. -/
noncomputable def sL : K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K X

lemma sL_ne_zero : (sL : K⸨X⸩) ≠ 0 := by
  rw [sL, Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]; exact X_ne_zero

lemma Qt_eq : (Qt : K⸨X⸩) = sL ^ (2 : ℤ) := by rw [Qt, sL, map_pow]; norm_cast

/-- The terms of `𝔑_{r,ρ}`: `Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ`. -/
noncomputable def frakT (k : ℕ) (r ρ : ℤ) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ *
    HahnSeries.ofPowerSeries ℤ K (uK κ) * HahnSeries.ofPowerSeries ℤ K (Pinv κ)

/-- `𝔑_{r,ρ} = Σ_κ Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ` (v144, v151), in `K((s))`. -/
noncomputable def frakN (k : ℕ) (r ρ : ℤ) : K⸨X⸩ := ∑' κ : ℕ, frakT k r ρ κ

lemma frakT_eq (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (κ : ℕ) :
    (frakT k r ρ κ : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K
      (-C (2⁻¹ : K) * (Y k κ r ρ * Pinv κ * CT (Θ * (H κ * (E * Lsz))))) := by
  have hu := theorem144 (K := K) h2 κ
  rw [hu.2, show (Θ * (E * (H κ * Lsz)) : ZR K) = Θ * (H κ * (E * Lsz)) by ring] at hu
  have hi := lemmaP135_i (K := K) k κ r ρ hρ1 hρ
  rw [frakT, hu.1]
  by_cases hp : ((κ : ℤ) + ρ - r) % 2 = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℤ, (κ : ℤ) = ρ - r + 2 * c := ⟨((κ : ℤ) - (ρ - r)) / 2, by omega⟩
    have he : ((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2 = 2 * (c * (ρ - r + c)) + -κ :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have he4 : ((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4 = c * (ρ - r + c) :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have hY := hi.1.1 hp
    rw [he4, Qt_eq, ← zpow_mul] at hY
    rw [he, zpow_add₀ sL_ne_zero, mul_right_comm (sL ^ _) (sL ^ _), hY]
    simp only [map_mul, map_neg, map_pow]
    rw [show HahnSeries.ofPowerSeries ℤ K X = sL from rfl]
    have hk : (sL : K⸨X⸩) ^ (-(κ : ℤ)) * sL ^ κ = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ sL_ne_zero)]
    linear_combination (-(HahnSeries.ofPowerSeries ℤ K (C 2⁻¹)) *
      HahnSeries.ofPowerSeries ℤ K (Y k κ r ρ) * HahnSeries.ofPowerSeries ℤ K (Pinv κ) *
      HahnSeries.ofPowerSeries ℤ K (CT (Θ * (H κ * (E * Lsz))))) * hk
  · rw [(hi.1.2 hp).1, (hi.1.2 hp).2]
    simp

/-- **Lemma P137 (i)** (v151). `𝔑_{r,ρ}` converges in `K((s))`, and
`𝔑_{r,ρ} = −½·Σ_{n≥1} γ_n·sⁿ·CT[zⁿ·E(z)·G_{r,ρ}(z)]`.

Scope: `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `r` an integer, `1 ≤ ρ ≤ k`. `𝔑_{r,ρ}` is
`frakN` (a `tsum` in `K((s))`, with the lattice values `u_{−κ}` of `k = 1` as `uK` and `X̃` as
`Xt`); `L(sz) = Σ γ_n sⁿzⁿ` is `Lsz`, summed from `n = 0` (`γ₀ = 0`). The order bound
`ord u_{−κ} ≥ κ` (Lemma P119 (a)) is not needed: Theorem 144 gives `u_{−κ}` as `s^κ` times a
power series, and the double sum over `(κ, N)` converges because the coefficient of `z^N` in
`E·L(sz)` has order `≥ |N|` (`IsCone`). Convergence is that of the topology of `K((s))`.

[formalises: v151 Lemma P137 (i)] -/
theorem lemmaP137_i (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (frakT k r ρ) (frakN (K := K) k r ρ) ∧
    HasSum (fun n : ℕ ↦ γ n * X ^ n * CT (z n * E * G k r ρ)) (CT (E * G (K := K) k r ρ * Lsz)) ∧
    frakN (K := K) k r ρ =
      HahnSeries.ofPowerSeries ℤ K (-C (2⁻¹ : K) * CT (E * G k r ρ * Lsz)) := by
  have hK := hasSum_kappa h2 k r ρ hρ1 hρ ((isCone_E (K := K)).mul isCone_Lsz)
  rw [show (G k r ρ * (E * Lsz) : ZR K) = E * G k r ρ * Lsz by ring] at hK
  have hT : HasSum (frakT k r ρ)
      (HahnSeries.ofPowerSeries ℤ K (-C (2⁻¹ : K) * CT (E * G k r ρ * Lsz))) :=
    (hasSum_coe (hK.mul_left (-C (2⁻¹ : K)))).congr_fun fun κ ↦ by
      rw [frakT_eq h2 k r ρ hρ1 hρ κ]
  have hN : frakN (K := K) k r ρ = _ := hT.tsum_eq
  refine ⟨hN ▸ hT, ?_, hN⟩
  have := hasSum_CT ((hasSum_Lsz (K := K)).mul_left (E * G k r ρ))
  refine this.congr_fun fun n ↦ ?_
  rw [show E * G k r ρ * (ι (γ n) * z n * X ^ n) = ι (γ n * X ^ n) * (z n * E * G (K := K) k r ρ)
    by rw [map_mul, map_pow, ι_X]; ring, CT_ι_mul]

lemma CT_Bβ_z (k ℓ : ℕ) (w : ℤ) : CT (Bβ (K := K) k ℓ * z w) = bβ k ℓ w := by
  have h := hasSum_CT ((hasSum_Bβ (K := K) k ℓ).mul_right (z w))
  simp only [mul_assoc, ← z_add, CT_ι_mul_z] at h
  refine h.unique ?_
  convert hasSum_ite_eq w (bβ (K := K) k ℓ w) using 1
  funext m
  by_cases hm : m = w
  · subst hm; simp
  · simp only [hm, ↓reduceIte, ite_eq_right_iff]; intro h; omega

/-- **Lemma P137 (ii)** (v151). For every integer `n`:
`Σ_ρ C_{ℓ,ρ}·CT[zⁿ·E(z)·G_{r,ρ}(z)] = b_β(n + r − 1) − b_β(n − r − 1)`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` any field, `1 ≤ ℓ ≤ k`, `r` any integer; `C_{ℓ,ρ}`
is `Cm`, `b_β` is `bβ` of v150.

[formalises: v151 Lemma P137 (ii)] -/
theorem lemmaP137_ii (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r n : ℤ) :
    ∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (z n * E * G (K := K) k r ρ) =
      bβ k ℓ (n + r - 1) - bβ k ℓ (n - r - 1) := by
  have h := congrArg (fun f ↦ CT (z n * f)) ((lemmaP136 (K := K) k ℓ hℓ1 hℓ).2.2 r)
  rw [mul_sum, mul_sum, map_sum] at h
  rw [show z n * ((z (r - 1) - z (-r - 1)) * Bβ k ℓ) =
      Bβ (K := K) k ℓ * z (n + r - 1) - Bβ k ℓ * z (n - r - 1) by
    rw [show n + r - 1 = n + (r - 1) by ring, show n - r - 1 = n + (-r - 1) by ring, z_add, z_add]
    ring, map_sub, CT_Bβ_z, CT_Bβ_z] at h
  rw [← h]
  refine sum_congr rfl fun ρ _ ↦ ?_
  rw [show z n * (E * (ι (Cm k ℓ ρ) * G k r ρ)) = ι (Cm k ℓ ρ) * (z n * E * G (K := K) k r ρ) by
    ring, CT_ι_mul]

/-- The double-sum family `Q^{ab + n/2}·(b_β(n + r − 1) − b_β(n − r − 1))`, `n = a + b + 1`. -/
noncomputable def famR (k ℓ : ℕ) (r : ℤ) (q : ℕ × ℕ) : K⟦X⟧ :=
  X ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) *
    (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + r - 1) - bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - r - 1))

lemma summable_famR (k ℓ : ℕ) (r : ℤ) : Summable (famR (K := K) k ℓ r) :=
  summable_of_dvd' tendsto_add_cofinite fun q ↦
    Dvd.dvd.mul_right (pow_dvd_pow _ (by nlinarith)) _

/-- **Lemma P137 (iii)** (v151).
`Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −½·Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + r − 1) − b_β(n − r − 1))`.

Scope: `K` a field with `2 ≠ 0`, `Q = s²`, `1 ≤ ℓ ≤ k`, `r` an integer; in `K((s))`, the double
sum (`famR`) a sum in `K[[s]]`.

[formalises: v151 Lemma P137 (iii)] -/
theorem lemmaP137_iii (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) :
    HasSum (famR (K := K) k ℓ r) (∑' q, famR k ℓ r q) ∧
    ∑ ρ ∈ Icc 1 k, HahnSeries.ofPowerSeries ℤ K (Cm k ℓ ρ) * frakN k r ρ =
      HahnSeries.ofPowerSeries ℤ K (-C (2⁻¹ : K) * ∑' q, famR k ℓ r q) := by
  have hS := (summable_famR (K := K) k ℓ r).hasSum
  refine ⟨hS, ?_⟩
  set c : ℕ → K⟦X⟧ := fun n ↦ bβ k ℓ ((n : ℤ) + r - 1) - bβ k ℓ ((n : ℤ) - r - 1) with hc
  -- the sum over `n`
  have hn : HasSum (fun n : ℕ ↦ γ n * X ^ n * c n)
      (∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (E * G (K := K) k r ρ * Lsz)) := by
    have := hasSum_sum (s := Icc 1 k) fun ρ hρ ↦
      ((lemmaP137_i (K := K) h2 k r ρ (by rw [mem_Icc] at hρ; omega)
        (by rw [mem_Icc] at hρ; exact_mod_cast hρ.2)).2.1.mul_left (Cm k ℓ ρ))
    refine this.congr_fun fun n ↦ ?_
    simp only [hc]
    rw [← lemmaP137_ii k ℓ hℓ1 hℓ r n, mul_sum]
    exact sum_congr rfl fun ρ _ ↦ by ring
  -- the double sum, along antidiagonals
  have hd : HasSum (fun n : ℕ ↦ γ (n + 1) * X ^ (n + 1) * c (n + 1)) (∑' q, famR k ℓ r q) := by
    refine (hasSum_antidiag hS).congr_fun fun n ↦ ?_
    rw [γ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.1 hj
    simp only [famR, hc]
    rw [show 2 * j * (n - j) + (j + (n - j) + 1) = 2 * (j * (n + 1 - 1 - j)) + (n + 1) by
      rw [show n + 1 - 1 - j = n - j by omega]; ring_nf; omega, pow_add]
    push_cast [show j ≤ n by omega]
    ring_nf
  have hd' : HasSum (fun n : ℕ ↦ γ n * X ^ n * c n) (∑' q, famR k ℓ r q) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [γ] using hd
  rw [sum_congr rfl fun ρ hρ ↦ by
    rw [(lemmaP137_i (K := K) h2 k r ρ (by rw [mem_Icc] at hρ; omega)
      (by rw [mem_Icc] at hρ; exact_mod_cast hρ.2)).2.2]]
  simp_rw [← map_mul, ← map_sum]
  congr 1
  rw [← hn.unique hd', mul_sum]
  exact sum_congr rfl fun ρ _ ↦ by ring

/-- **Lemma P137** (v151), all three parts: (i) `lemmaP137_i`, (ii) `lemmaP137_ii`,
(iii) `lemmaP137_iii`.

Scope: as in the three parts; `K` a field with `2 ≠ 0`, `1 ≤ ρ ≤ k`, `1 ≤ ℓ ≤ k`, `r` an integer.

[formalises: v151 Lemma P137] -/
theorem lemmaP137 (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) :
    (∀ ρ : ℤ, 1 ≤ ρ → ρ ≤ k → HasSum (frakT k r ρ) (frakN (K := K) k r ρ) ∧
      frakN (K := K) k r ρ =
        HahnSeries.ofPowerSeries ℤ K (-C (2⁻¹ : K) * CT (E * G k r ρ * Lsz))) ∧
    (∀ n : ℤ, ∑ ρ ∈ Icc 1 k, Cm k ℓ ρ * CT (z n * E * G (K := K) k r ρ) =
      bβ k ℓ (n + r - 1) - bβ k ℓ (n - r - 1)) ∧
    ∑ ρ ∈ Icc 1 k, HahnSeries.ofPowerSeries ℤ K (Cm k ℓ ρ) * frakN k r ρ =
      HahnSeries.ofPowerSeries ℤ K (-C (2⁻¹ : K) * ∑' q, famR k ℓ r q) :=
  ⟨fun ρ hρ1 hρ ↦ ⟨(lemmaP137_i h2 k r ρ hρ1 hρ).1, (lemmaP137_i h2 k r ρ hρ1 hρ).2.2⟩,
    lemmaP137_ii k ℓ hℓ1 hℓ r, (lemmaP137_iii h2 k ℓ hℓ1 hℓ r).2⟩

/-- **Theorem 146** (v151). For every `k ≥ 1`, every row `1 ≤ r ≤ k + 1` and every `1 ≤ ℓ ≤ k`:
`Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)}`.

Scope: `K` a field with `2 ≠ 0`, `Q = s²`, in `K((s))`; `𝔑_{r,ρ}` is `frakN` (with the lattice
values of `k = 1` as `uK`, Theorem 144), `C_{ℓ,ρ}` is `Cm`, `𝒩⁻` with `p = 2k + 3`, `p′ = 2k + 1`
is `NminusG` of Lemma P134. From Lemma P137 (iii) and Lemma P134 (v150) with `j = r − 1`.

[formalises: v151 Theorem 146] -/
theorem theorem146 (h2 : (2 : K) ≠ 0) (k ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hr1 : 1 ≤ r)
    (hr : r ≤ k + 1) :
    ∑ ρ ∈ Icc 1 k, HahnSeries.ofPowerSeries ℤ K (Cm k ℓ ρ) * frakN k r ρ =
      -HahnSeries.ofPowerSeries ℤ K
        (X ^ (r - 1) * NminusG k (2 * k + 3 - 2 * r) (2 * k + 1 - 2 * ℓ)) := by
  have h3 := lemmaP137_iii h2 k ℓ hℓ1 hℓ r
  have h4 := lemmaP134 (K := K) k (r - 1) ℓ (by omega) hℓ1 hℓ h2
  have e : famR (K := K) k ℓ r = fun q : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) *
      (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + ((r - 1 : ℕ) : ℤ)) -
        bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - ((r - 1 : ℕ) : ℤ) - 2)) := by
    funext q
    rw [famR]
    push_cast [hr1]
    ring_nf
  rw [← e, show (2 * (k : ℤ) + 1 - 2 * ((r - 1 : ℕ) : ℤ)) = 2 * k + 3 - 2 * r by
    push_cast [hr1]; ring] at h4
  have hC : (C (2⁻¹ : K) : K⟦X⟧) * 2 = 1 := by
    rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul, inv_mul_cancel₀ h2,
      map_one]
  rw [h3.2, h4.tsum_eq]
  have hE : -C (2⁻¹ : K) * (2 * X ^ (r - 1) * NminusG k (2 * k + 3 - 2 * r) (2 * k + 1 - 2 * ℓ)) =
      -(X ^ (r - 1) * NminusG (K := K) k (2 * k + 3 - 2 * r) (2 * k + 1 - 2 * ℓ)) := by
    linear_combination (-(X : K⟦X⟧) ^ (r - 1) *
      NminusG (K := K) k (2 * k + 3 - 2 * r) (2 * k + 1 - 2 * ℓ)) * hC
  rw [hE, map_neg]

end MockTheta.RS
