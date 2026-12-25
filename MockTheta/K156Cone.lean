module

public import MockTheta.K156Coef
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156: the slope-one cone, series from coefficients, products coefficientwise

`km_C2 F`: the coefficient of `z^N` in `F` has `ord_Q ≥ |N|` (`ord_s ≥ 2|N|`). It is closed under
products, sums and limits. `km_mk a = Σ_d a_d z^d`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- The coefficient of `z^N` has `ord_s ≥ 2|N|`. -/
def km_C2 (F : ZR K) : Prop := ∀ (n : ℕ) (N : ℤ), (n : ℤ) < 2 * |N| → (coeff n F).coeff N = 0

lemma km_C2.mul {F G : ZR K} (hF : km_C2 F) (hG : km_C2 G) : km_C2 (F * G) := by
  intro n N hN
  rw [PowerSeries.coeff_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine sum_eq_zero fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  by_contra h
  have hm := AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 h)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hm
  rw [Finsupp.mem_support_iff] at ha hb
  have h1 : 2 * |a| ≤ p.1 := by by_contra h'; exact ha (hF _ _ (by omega))
  have h2 : 2 * |b| ≤ p.2 := by by_contra h'; exact hb (hG _ _ (by omega))
  have := abs_add_le a b
  omega

lemma km_C2.add {F G : ZR K} (hF : km_C2 F) (hG : km_C2 G) : km_C2 (F + G) := by
  intro n N hN
  simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF n N hN, hG n N hN,
    add_zero]

lemma km_C2.neg {F : ZR K} (hF : km_C2 F) : km_C2 (-F) := by
  intro n N hN
  simp only [map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hF n N hN, neg_zero]

lemma km_C2.sub {F G : ZR K} (hF : km_C2 F) (hG : km_C2 G) : km_C2 (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma km_C2_zero : km_C2 (0 : ZR K) := by intro n N _; simp

lemma km_C2_sum {α : Type*} (S : Finset α) {f : α → ZR K} (h : ∀ a ∈ S, km_C2 (f a)) :
    km_C2 (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using km_C2_zero
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb ↦ h b (mem_insert_of_mem hb))

lemma km_C2_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {f : α → ZR K} {F : ZR K}
    (h : Tendsto f l (𝓝 F)) (hf : ∀ a, km_C2 (f a)) : km_C2 F := by
  intro n N hN
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  obtain ⟨a, ha⟩ := (h n).exists
  rw [← ha]
  exact hf a n N hN

lemma km_C2_of_hasSum {α : Type*} {f : α → ZR K} {F : ZR K} (h : HasSum f F)
    (hf : ∀ a, km_C2 (f a)) : km_C2 F :=
  km_C2_of_tendsto h fun S ↦ km_C2_sum S fun a _ ↦ hf a

lemma km_C2_ι (c : K⟦X⟧) : km_C2 (ι c : ZR K) := by
  intro n N hN
  rw [ι, coeff_map, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have : (0 : ℤ) ≠ N := by intro h; subst h; simp at hN; omega
  simp [this]

lemma km_C2_one : km_C2 (1 : ZR K) := by simpa using km_C2_ι (K := K) 1

lemma km_C2_z_X (N : ℤ) (m : ℕ) (h : 2 * |N| ≤ m) : km_C2 (X ^ m * z N : ZR K) := by
  intro n N' hN'
  rw [mul_comm, z, coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [show (LaurentPolynomial.T N : LaurentPolynomial K) = AddMonoidAlgebra.single N 1 from rfl,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    intro e; subst e hn; linarith
  · rfl

lemma km_C2_iff (F : ZR K) : km_C2 F ↔ ∀ N, (X : K⟦X⟧) ^ (2 * N.natAbs) ∣ km_co F N := by
  constructor
  · intro h N
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
    rw [km_coeff_co]
    exact h m N (by rw [Int.abs_eq_natAbs]; omega)
  · intro h n N hN
    rw [← km_coeff_co]
    exact PowerSeries.X_pow_dvd_iff.1 (h N) n (by rw [Int.abs_eq_natAbs] at hN; omega)

/-! ## Coefficients of flipped series and of products -/

lemma km_co_flip (F : ZR K) (d : ℤ) : km_co (km_flip F) d = km_co F (-d) := by
  rw [km_co, km_co, ← km_CT_flip, map_mul, km_flip_flip, km_flip_z, neg_neg]

lemma km_hasSum_co_mul {α : Type*} {τ : α → K⟦X⟧} {σ : α → ℤ} {T : ZR K}
    (hT : HasSum (fun c ↦ ι (τ c) * z (σ c)) T) (F : ZR K) (D : ℤ) :
    HasSum (fun c ↦ τ c * km_co F (D - σ c)) (km_co (T * F) D) := by
  have h := hasSum_CT ((hT.mul_right F).mul_right (z (-D)))
  refine h.congr_fun fun c ↦ ?_
  rw [← km_co, mul_assoc, km_co_ι_mul, km_co_z_mul]

lemma km_hasSum_co (F : ZR K) : HasSum (fun e ↦ ι (km_co F e) * z e) F := hasSum_fourier F

/-- The product formula `(FG)_d = Σ_e F_e G_{d−e}`. -/
lemma km_hasSum_co_mul' (F G : ZR K) (D : ℤ) :
    HasSum (fun e ↦ km_co F e * km_co G (D - e)) (km_co (F * G) D) :=
  km_hasSum_co_mul (km_hasSum_co F) G D

/-! ## Series from coefficients -/

/-- `Σ_d a_d z^d`. -/
noncomputable def km_mk (a : ℤ → K⟦X⟧) : ZR K := ∑' d, ι (a d) * z d

lemma km_summable_mk {a : ℤ → K⟦X⟧} {n : ℤ → ℕ} (hn : Tendsto n cofinite atTop)
    (ha : ∀ d, (X : K⟦X⟧) ^ n d ∣ a d) : Summable (fun d ↦ (ι (a d) * z d : ZR K)) := by
  refine km_summable hn fun d ↦ ?_
  obtain ⟨g, hg⟩ := ha d
  exact ⟨ι g * z d, by rw [hg, map_mul, map_pow, ι_X]; ring⟩

lemma km_co_mk {a : ℤ → K⟦X⟧} {n : ℤ → ℕ} (hn : Tendsto n cofinite atTop)
    (ha : ∀ d, (X : K⟦X⟧) ^ n d ∣ a d) (e : ℤ) : km_co (km_mk a) e = a e := by
  have h := hasSum_CT (((km_summable_mk hn ha).hasSum).mul_right (z (-e)))
  rw [← km_mk, ← km_co] at h
  refine h.unique ?_
  have : (fun d ↦ CT (ι (a d) * z d * z (-e))) = fun d ↦ if d = e then a e else 0 := by
    funext d
    rw [mul_assoc, ← z_add, CT_ι_mul_z]
    by_cases hd : d = e
    · subst hd; simp
    · simp [hd, show d + -e ≠ 0 by omega]
  rw [this]
  exact hasSum_ite_eq e (a e)

/-! ## `K((s))` -/

/-- The image of `K[[s]]` in `K((s))`. -/
noncomputable abbrev km_Lp : K⟦X⟧ →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K


lemma km_Lp_X : km_Lp (X : K⟦X⟧) = sL := rfl

lemma km_Lp_injective : Function.Injective (km_Lp (K := K)) :=
  HahnSeries.ofPowerSeries_injective

lemma km_sL_ne : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero

lemma km_v_sL_zpow (n : ℤ) : Valued.v ((sL : K⸨X⸩) ^ n) = WithZero.exp (-n) := by
  have h : Valued.v (sL : K⸨X⸩) = WithZero.exp (-1) := by
    simpa [sL] using LaurentSeries.valuation_X_pow K 1
  rw [map_zpow₀, h, ← WithZero.exp_zsmul]; simp

lemma km_v_Lp_le_one (f : K⟦X⟧) : Valued.v (km_Lp f) ≤ 1 :=
  (LaurentSeries.val_le_one_iff_eq_coe K (km_Lp f)).2 ⟨f, rfl⟩

/-- `Σ_a sL^{n_a}·g_a` converges in `K((s))` if `n_a → ∞`. -/
lemma km_summableL {α : Type*} {n : α → ℤ} (hn : Tendsto n cofinite atTop) (g : α → K⟦X⟧) :
    Summable (fun a ↦ (sL : K⸨X⸩) ^ n a * km_Lp (g a)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [tendsto_atTop.1 hn D] with a ha
  rw [map_mul, km_v_sL_zpow]
  calc _ ≤ WithZero.exp (-n a) * 1 :=
        mul_le_mul' le_rfl (km_v_Lp_le_one (g a))
    _ ≤ _ := by rw [mul_one, WithZero.exp_le_exp]; omega

end MockTheta.KM
