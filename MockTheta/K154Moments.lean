module

public import MockTheta.LemmaP135
public import MockTheta.LemmaP137
public import MockTheta.LemmaP207iii
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v154: the moments of the single terms of `S` (Lemma P145)

Notation of v154. `𝓔_n(z) = E(z)/((sz; Q)_{n+1}(s/z; Q)_{n+1})` for `n ≥ −1`; here
`km_En m = 𝓔_{m−1}`, so `km_En 0 = E`. The moments `y^{(n)}_κ = Q^{κ/2}·CT[½Θ·𝓔_n·H_κ]` are taken
times `2` (`km_y m κ = 2y^{(m−1)}_κ`), which clears the factor `½` and needs no `2 ≠ 0`.
`H_m(1) = Σ_j [m; j]` is `km_Hn m`, `h_m = Σ_j [m; j]Qʲ` is `km_h m`, `η_κ = Q^κH_κ(1)` and
`ρ_n = (Q)∞/(Q)_n²`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-! ## The numbers `H_m(1)` and `h_m` -/

/-- `H_m(1) = Σ_j [m; j]` (v154). -/
noncomputable def km_Hn (m : ℕ) : K⟦X⟧ := ∑ j ∈ range (m + 1), qChoose (X ^ 2 : K⟦X⟧) m j

/-- `h_m = Σ_j [m; j]Qʲ` (v147). -/
noncomputable def km_h (m : ℕ) : K⟦X⟧ :=
  ∑ j ∈ range (m + 1), qChoose (X ^ 2 : K⟦X⟧) m j * X ^ (2 * j)

/-- (H2) `H_{m+1} − H_m = h_m`. -/
lemma km_Hn_succ (m : ℕ) : (km_Hn (m + 1) : K⟦X⟧) = km_Hn m + km_h m := by
  rw [km_Hn, sum_range_succ', km_Hn, km_h]
  simp_rw [qChoose_succ_succ]
  rw [sum_add_distrib, qChoose_zero, sum_range_succ (fun j ↦ (X ^ 2 : K⟦X⟧) ^ (j + 1) *
    qChoose (X ^ 2 : K⟦X⟧) m (j + 1)), qChoose_eq_zero_of_lt (by omega), mul_zero, add_zero,
    sum_range_succ' (fun j ↦ qChoose (X ^ 2 : K⟦X⟧) m j * X ^ (2 * j))]
  simp only [qChoose_zero, mul_zero, pow_zero, mul_one, ← pow_mul]
  rw [sum_congr rfl fun j _ ↦ mul_comm ((X : K⟦X⟧) ^ (2 * (j + 1))) _]
  ring

/-- (H3) `h_{m+1} − h_m = Q^{m+1}·H_m`. -/
lemma km_h_succ (m : ℕ) : (km_h (m + 1) : K⟦X⟧) = km_h m + X ^ (2 * (m + 1)) * km_Hn m := by
  rw [km_h, sum_range_succ', km_h, km_Hn]
  simp_rw [qChoose_succ_succ']
  simp only [add_mul, sum_add_distrib, qChoose_zero, mul_zero, pow_zero, mul_one]
  rw [sum_range_succ (fun j ↦ qChoose (X ^ 2 : K⟦X⟧) m (j + 1) * X ^ (2 * (j + 1))),
    qChoose_eq_zero_of_lt (by omega), zero_mul, add_zero,
    sum_range_succ' (fun j ↦ qChoose (X ^ 2 : K⟦X⟧) m j * X ^ (2 * j)), mul_sum]
  simp only [qChoose_zero, mul_zero, pow_zero, mul_one]
  have e : ∀ j ∈ range (m + 1), (X ^ 2 : K⟦X⟧) ^ (m - j) * qChoose (X ^ 2 : K⟦X⟧) m j *
      X ^ (2 * (j + 1)) = X ^ (2 * (m + 1)) * qChoose (X ^ 2 : K⟦X⟧) m j := fun j hj ↦ by
    have := mem_range.1 hj
    rw [← pow_mul, mul_comm, ← mul_assoc, ← pow_add, show 2 * (j + 1) + 2 * (m - j) =
      2 * (m + 1) by omega, mul_comm]
  rw [sum_congr rfl e]
  ring

/-- (H1) `H_{m+2} = 2H_{m+1} − (1 − Q^{m+1})H_m`. -/
lemma km_Hn_rec (m : ℕ) : (km_Hn (m + 2) : K⟦X⟧) =
    2 * km_Hn (m + 1) - (1 - X ^ (2 * (m + 1))) * km_Hn m := by
  have h1 := km_Hn_succ (K := K) (m + 1)
  have h2 := km_Hn_succ (K := K) m
  have h3 := km_h_succ (K := K) m
  rw [show m + 1 + 1 = m + 2 by ring] at h1
  linear_combination h1 + h3 - h2

lemma km_Hn_zero : (km_Hn 0 : K⟦X⟧) = 1 := by simp [km_Hn]

lemma km_Hn_one : (km_Hn 1 : K⟦X⟧) = 2 := by
  simp [km_Hn, sum_range_succ]; norm_num

lemma km_h_zero : (km_h 0 : K⟦X⟧) = 1 := by simp [km_h]

/-! ## Power series helpers -/

section helpers

variable {R : Type*} [CommRing R]

lemma km_dvd_of_hasSum {α : Type*} {f : α → R⟦X⟧} {a : R⟦X⟧} (h : HasSum f a) {N : ℕ}
    (hf : ∀ i, (X : R⟦X⟧) ^ N ∣ f i) : (X : R⟦X⟧) ^ N ∣ a := by
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  obtain ⟨S, hS⟩ := (h m).exists
  rw [← hS, map_sum]
  exact sum_eq_zero fun i _ ↦ PowerSeries.X_pow_dvd_iff.1 (hf i) m hm

lemma km_summable {α : Type*} {n : α → ℕ} (hn : Tendsto n cofinite atTop) {f : α → R⟦X⟧}
    (h : ∀ a, (X : R⟦X⟧) ^ n a ∣ f a) : Summable f := by
  choose g hg using h
  have : f = fun a ↦ g a * X ^ n a := funext fun a ↦ by rw [hg a, mul_comm]
  rw [this]
  exact PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop hn

lemma km_tendsto {g : ℕ → R⟦X⟧} {c : R⟦X⟧} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h : ∀ l, (X : R⟦X⟧) ^ n l ∣ g l - c) : Tendsto g atTop (𝓝 c) := by
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const]
  intro d
  filter_upwards [hn.eventually_gt_atTop d] with l hl
  have := PowerSeries.X_pow_dvd_iff.1 (h l) d hl
  rwa [map_sub, sub_eq_zero] at this

lemma km_eq_zero_of_dvd {f : R⟦X⟧} (h : ∀ N, (X : R⟦X⟧) ^ N ∣ f) : f = 0 := by
  ext d
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.1 (h (d + 1)) d (by omega)

end helpers

/-! ## The terms `𝓔_n` of `E·S` -/

lemma km_isUnit (a : ZR K) (ha : constantCoeff a = 0) (m : ℕ) : IsUnit ((a; Q)_m : ZR K) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_qPochhammer, ha]
  simp

lemma km_cc_Xz (n : ℤ) : constantCoeff (X * z n : ZR K) = 0 := by simp

/-- `1/((sz; Q)_m(s/z; Q)_m)`. -/
noncomputable def km_D (m : ℕ) : ZR K :=
  bInv ((X * z 1 : ZR K); Q)_m * bInv ((X * z (-1) : ZR K); Q)_m

/-- `𝓔_{m−1}(z) = E(z)/((sz; Q)_m(s/z; Q)_m)`; `km_En 0 = E`. -/
noncomputable def km_En (m : ℕ) : ZR K := E * km_D m

lemma km_bInv_succ (a : ZR K) (ha : constantCoeff a = 0) (m : ℕ) :
    bInv ((a; Q)_m : ZR K) = (1 - a * Q ^ m) * bInv ((a; Q)_(m + 1)) := by
  rw [(km_isUnit a ha m).bInv_eq_iff_mul_eq_one, ← mul_assoc, ← qPochhammer_succ',
    (km_isUnit a ha (m + 1)).mul_bInv_cancel]

lemma km_D_zero : (km_D 0 : ZR K) = 1 := by simp [km_D]

lemma km_En_zero : (km_En 0 : ZR K) = E := by simp [km_En, km_D_zero]

lemma km_D_succ (m : ℕ) : (km_D m : ZR K) =
    (ι (1 + X ^ (2 * (2 * m + 1))) - ι (X ^ (2 * m + 1)) * (z 1 + z (-1))) * km_D (m + 1) := by
  rw [km_D, km_D, km_bInv_succ _ (km_cc_Xz 1), km_bInv_succ _ (km_cc_Xz (-1))]
  have hz : (z 1 * z (-1) : ZR K) = 1 := by rw [← z_add]; simp [z_zero]
  simp only [map_add, map_one, map_pow, ι_X, Q]
  linear_combination (bInv ((X * z 1 : ZR K); X ^ 2)_(m + 1) *
    bInv ((X * z (-1) : ZR K); X ^ 2)_(m + 1) * X ^ (2 * (2 * m + 1))) * hz

lemma km_En_succ (m : ℕ) : (km_En m : ZR K) =
    ι (1 + X ^ (2 * (2 * m + 1))) * km_En (m + 1) -
      ι (X ^ (2 * m + 1)) * ((z 1 + z (-1)) * km_En (m + 1)) := by
  rw [km_En, km_En, km_D_succ]; ring

/-- `(z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}`, also for `κ = 0`. -/
lemma km_zH (κ : ℕ) : (z 1 + z (-1)) * H κ =
    (H (κ + 1) : ZR K) + ι (1 - X ^ (2 * κ)) * H (κ - 1) := by
  rcases κ with _ | n
  · simp [H_zero, H_one]
  · rw [H_rec, Nat.add_sub_cancel]

/-- The moment `Q^{κ/2}·CT[Θ·F·H_κ]` (twice the moment of v154, which has `½Θ`). -/
noncomputable def km_mom (F : ZR K) (κ : ℕ) : K⟦X⟧ := X ^ κ * CT (Θ * (H κ * F))

/-- `2y^{(m−1)}_κ = Q^{κ/2}·CT[Θ·𝓔_{m−1}·H_κ]`. -/
noncomputable def km_y (m κ : ℕ) : K⟦X⟧ := km_mom (km_En m) κ

lemma km_mom_ι (c : K⟦X⟧) (F : ZR K) (κ : ℕ) : km_mom (ι c * F) κ = c * km_mom F κ := by
  rw [km_mom, km_mom, CT_Θ_H_ι_mul]; ring

lemma km_mom_add (F G : ZR K) (κ : ℕ) : km_mom (F + G) κ = km_mom F κ + km_mom G κ := by
  rw [km_mom, km_mom, km_mom, mul_add, mul_add, map_add, mul_add]

lemma km_mom_sub (F G : ZR K) (κ : ℕ) : km_mom (F - G) κ = km_mom F κ - km_mom G κ := by
  rw [km_mom, km_mom, km_mom, mul_sub, mul_sub, map_sub, mul_sub]

/-- The moment of `(z + z⁻¹)F`. -/
lemma km_mom_z (F : ZR K) (κ : ℕ) : X * km_mom ((z 1 + z (-1)) * F) κ =
    km_mom F (κ + 1) + X ^ 2 * (1 - X ^ (2 * κ)) * km_mom F (κ - 1) := by
  have e : (H κ * ((z 1 + z (-1)) * F) : ZR K) = H (κ + 1) * F + H (κ - 1) *
      (ι (1 - X ^ (2 * κ)) * F) := by
    rw [← mul_assoc, mul_comm (H κ), km_zH]; ring
  rw [km_mom, km_mom, km_mom, e, mul_add, map_add, CT_Θ_H_ι_mul]
  rcases κ with _ | n
  · simp
  · rw [Nat.add_sub_cancel]; ring

/-- **Lemma P145 (i)** in the moments `km_y` (`= 2y`): `y^{(n−1)}_κ = (1 + Q^{2n+1})y^{(n)}_κ −
Q^{n+1}(1 − Q^κ)y^{(n)}_{κ−1} − Qⁿy^{(n)}_{κ+1}`. -/
lemma km_P145_i (n κ : ℕ) : (km_y n κ : K⟦X⟧) = (1 + X ^ (2 * (2 * n + 1))) * km_y (n + 1) κ -
    X ^ (2 * (n + 1)) * (1 - X ^ (2 * κ)) * km_y (n + 1) (κ - 1) -
      X ^ (2 * n) * km_y (n + 1) (κ + 1) := by
  have h := km_mom_z (km_En (n + 1) : ZR K) κ
  rw [km_y, km_En_succ, km_mom_sub, km_mom_ι, km_mom_ι, km_y, km_y, km_y]
  have e1 : (X : K⟦X⟧) ^ (2 * n + 1) = X ^ (2 * n) * X := by ring
  rw [e1, mul_assoc, h]
  ring

/-! ## (F2), (F3): the orders and the moments of `E` -/

lemma km_hasSum_geom {R : Type*} [CommRing R] (x : R⟦X⟧) (hx : constantCoeff x = 0) :
    HasSum (fun j : ℕ ↦ x ^ j) (bInv (1 - x)) := by
  have hs : Summable (fun j : ℕ ↦ x ^ j) := by
    simpa using PowerSeries.DiscreteTopology.summable_mul_pow (f := fun _ ↦ (1 : R⟦X⟧)) hx
  have hu : IsUnit (1 - x) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hx, map_one, sub_zero]; exact isUnit_one
  convert hs.hasSum using 1
  refine hu.bInv_eq_of_mul_eq_one ?_
  have e := hs.tsum_eq_zero_add
  have e2 : ∑' j : ℕ, x ^ (j + 1) = x * ∑' j : ℕ, x ^ j := by
    rw [← hs.tsum_mul_left]; simp [pow_succ']
  rw [e2, pow_zero] at e
  linear_combination e

lemma km_isCone_geom (c : ℕ) (hc : 1 ≤ c) (e : ℤ) (he : |e| ≤ 1) :
    IsCone (bInv (1 - X ^ c * z e) : ZR K) := by
  refine isCone_of_hasSum (km_hasSum_geom _ (by simp; omega)) fun j ↦ ?_
  rw [mul_pow, z_pow, ← pow_mul, mul_comm]
  refine isCone_z_X _ _ ?_
  rw [abs_mul, Nat.abs_cast]
  have : ((c * j : ℕ) : ℤ) = c * j := by push_cast; ring
  rw [this]
  nlinarith [abs_nonneg e]

lemma km_isCone_bInv_poch (e : ℤ) (he : |e| ≤ 1) (m : ℕ) :
    IsCone (bInv ((X * z e : ZR K); Q)_m) := by
  induction m with
  | zero =>
    rw [qPochhammer_zero, bInv_one]
    simpa [H_zero] using isCone_H_X (K := K) 0
  | succ m ih =>
    have h := km_bInv_succ (X * z e : ZR K) (km_cc_Xz e) m
    have hu : IsUnit (1 - (X * z e : ZR K) * Q ^ m) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    have e2 : bInv ((X * z e : ZR K); Q)_(m + 1) =
        bInv (1 - (X * z e : ZR K) * Q ^ m) * bInv ((X * z e : ZR K); Q)_m := by
      rw [h, hu.bInv_mul_cancel_assoc]
    rw [e2]
    refine IsCone.mul ?_ ih
    have e3 : (X * z e : ZR K) * Q ^ m = X ^ (2 * m + 1) * z e := by
      rw [Q, ← pow_mul]; ring
    rw [e3]
    exact km_isCone_geom _ (by omega) e he

lemma km_isCone_En (m : ℕ) : IsCone (km_En m : ZR K) :=
  isCone_E.mul ((km_isCone_bInv_poch 1 (by simp) m).mul (km_isCone_bInv_poch (-1) (by simp) m))

/-- (F2): `ord_s CT[Θ·F·H_κ] ≥ κ` for `F` with the cone property. -/
lemma km_dvd_CT {F : ZR K} (hF : IsCone F) (κ : ℕ) :
    (X : K⟦X⟧) ^ κ ∣ CT (Θ * (H κ * F)) := by
  have h := hasSum_fourier F
  have h2 : HasSum (fun N : ℤ ↦ CT (Θ * (H κ * (ι (CT (F * z (-N))) * z N))))
      (CT (Θ * (H κ * F))) := hasSum_CT ((h.mul_left (H κ)).mul_left Θ)
  refine km_dvd_of_hasSum h2 fun N ↦ ?_
  rw [CT_Θ_H_ι_z]
  by_cases hN : |N| < κ
  · rw [μ_small N κ hN, mul_zero]; exact dvd_zero _
  · refine dvd_mul_of_dvd_left ((pow_dvd_pow _ ?_).trans (dvd_of_isCone hF N)) _
    rw [Int.abs_eq_natAbs] at hN; omega

lemma km_dvd_mom {F : ZR K} (hF : IsCone F) (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ km_mom F κ := by
  rw [km_mom, two_mul, pow_add]; exact mul_dvd_mul_left _ (km_dvd_CT hF κ)

lemma km_dvd_y (m κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ km_y m κ := km_dvd_mom (km_isCone_En m) κ

/-- (F3): `2y^{(−1)}_κ = 2Q^κ`. -/
lemma km_y_zero (κ : ℕ) : (km_y 0 κ : K⟦X⟧) = 2 * X ^ (2 * κ) := by
  have h : HasSum (fun n : ℕ ↦ CT (Θ * (H κ * (ι (Pinv n * X ^ n) * H n))))
      (CT (Θ * (H κ * (E : ZR K)))) := by
    refine hasSum_CT ((hasSum_E.mul_left (H κ)).mul_left Θ) |>.congr_fun fun n ↦ ?_
    simp only [map_mul, map_pow, ι_X]
  have e : ∀ n, n ≠ κ → CT (Θ * (H κ * (ι (Pinv n * X ^ n) * H n))) = (0 : K⟦X⟧) := by
    intro n hn
    rw [CT_Θ_H_ι_mul]
    rcases lt_or_gt_of_ne hn with h' | h'
    · rw [CT_Θ_H_H_lt κ n h', mul_zero]
    · rw [mul_comm (H κ), CT_Θ_H_H_lt n κ h', mul_zero]
  have h1 := h.unique (hasSum_single κ e)
  rw [km_y, km_En_zero, km_mom, h1, CT_Θ_H_ι_mul, CT_Θ_H_sq]
  have := poch_mul_Pinv (K := K) κ
  linear_combination (2 * X ^ (2 * κ)) * this

/-! ## (H4): `h_m ≡ 1/(Q)∞` modulo `Q^{m+1}` -/

lemma km_poch_sub_one (r j : ℕ) :
    (X : K⟦X⟧) ^ (2 * r) ∣ (((X : K⟦X⟧) ^ 2) ^ r; X ^ 2)_j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [qPochhammer_succ']
    have e : (((X : K⟦X⟧) ^ 2) ^ r; X ^ 2)_j * (1 - (X ^ 2) ^ r * (X ^ 2) ^ j) - 1 =
        ((((X : K⟦X⟧) ^ 2) ^ r; X ^ 2)_j - 1) * (1 - (X ^ 2) ^ r * (X ^ 2) ^ j) -
          (X ^ 2) ^ r * (X ^ 2) ^ j := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left (by rw [← pow_mul]) _)

lemma km_isUnit_poch_X (j : ℕ) : IsUnit (((X : K⟦X⟧) ^ 2); X ^ 2)_j :=
  ⟨Units.mkOfMulEqOne _ _ (poch_mul_Pinv j), rfl⟩

/-- `[m; j] ≡ 1/(Q)_j` modulo `Q^{m−j+1}`. -/
lemma km_qChoose_sub (m j : ℕ) (hj : j ≤ m) :
    (X : K⟦X⟧) ^ (2 * (m - j + 1)) ∣ qChoose (X ^ 2 : K⟦X⟧) m j - Pinv j := by
  rw [qChoose_eq_bInv_qPochhammer_mul_qPochhammer hj (km_isUnit_poch_X j)
    (km_isUnit_poch_X (m - j)), bInv_poch_X]
  have e : Pinv j * (((X : K⟦X⟧) ^ 2) ^ (m - j + 1); X ^ 2)_j - Pinv j =
      Pinv j * ((((X : K⟦X⟧) ^ 2) ^ (m - j + 1); X ^ 2)_j - 1) := by ring
  rw [e]
  exact dvd_mul_of_dvd_right (km_poch_sub_one _ _) _

/-- (H4) `h_m ≡ 1/(Q)∞` modulo `Q^{m+1}`. -/
lemma km_H4 (m : ℕ) : (X : K⟦X⟧) ^ (2 * (m + 1)) ∣ km_h m - bInv PQ := by
  have e : (km_h m : K⟦X⟧) - bInv PQ = ∑ j ∈ range (m + 1),
      (qChoose (X ^ 2 : K⟦X⟧) m j - Pinv j) * X ^ (2 * j) - (bInv PQ - Pinv m) := by
    rw [km_h, ← sum_Pinv_pow m]
    simp only [sub_mul, sum_sub_distrib]; ring
  rw [e]
  refine dvd_sub (dvd_sum fun j hj ↦ ?_) (X_pow_dvd_bInv_sub_Pinv m)
  have := mem_range.1 hj
  have h := mul_dvd_mul (km_qChoose_sub m j (by omega)) (dvd_refl ((X : K⟦X⟧) ^ (2 * j)))
  rwa [← pow_add, show 2 * (m - j + 1) + 2 * j = 2 * (m + 1) by omega] at h

/-! ## Lemma P145 (ii) -/

/-- `x^{(n)}_κ = Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ`, times `2`. -/
noncomputable def km_x (n κ : ℕ) : K⟦X⟧ := X ^ (2 * n) * km_y (n + 1) (κ + 1) - km_y (n + 1) κ

/-- `η_κ = Q^κ·H_κ(1)`. -/
noncomputable def km_η (κ : ℕ) : K⟦X⟧ := X ^ (2 * κ) * km_Hn κ

/-- `ρ_n = (Q)∞/(Q)_n²`. -/
noncomputable def km_ρ (n : ℕ) : K⟦X⟧ := PQ * Pinv n ^ 2

/-- The relation (R2) of v154 Step A, times `Q`, also for `n = 0`. -/
lemma km_R2 (n κ : ℕ) : X ^ (2 * n) * km_x n (κ + 1) = X ^ 2 * (1 + X ^ (4 * n)) * km_x n κ -
    X ^ (2 * n + 4) * (1 - X ^ (2 * κ)) * km_x n (κ - 1) -
      (X ^ (2 * n) * km_y n (κ + 1) - X ^ 2 * (km_y n κ : K⟦X⟧)) := by
  have h1 := km_P145_i (K := K) n (κ + 1)
  have h0 := km_P145_i (K := K) n κ
  rw [Nat.add_sub_cancel] at h1
  rcases κ with _ | k
  · simp only [km_x, Nat.zero_sub, mul_zero, pow_zero, sub_self, mul_zero, zero_mul] at h0 h1 ⊢
    linear_combination X ^ (2 * n) * h1 - X ^ 2 * h0
  · simp only [km_x, Nat.add_sub_cancel] at h0 h1 ⊢
    linear_combination X ^ (2 * n) * h1 - X ^ 2 * h0

lemma km_η_rec (κ : ℕ) : (km_η (κ + 1) : K⟦X⟧) =
    2 * X ^ 2 * km_η κ - X ^ 4 * (1 - X ^ (2 * κ)) * km_η (κ - 1) := by
  rcases κ with _ | k
  · simp [km_η, km_Hn_one, km_Hn_zero]; ring
  · rw [km_η, km_η, km_η, km_Hn_rec, Nat.add_sub_cancel]; ring

/-- The order argument of Step C: a solution of the homogeneous (R2) with `ord d_κ ≥ κ` is `0`
for `n ≥ 1`. -/
lemma km_vanish (n : ℕ) (hn : 1 ≤ n) (d : ℕ → K⟦X⟧)
    (hrec : ∀ κ, X ^ (2 * n) * d (κ + 1) = X ^ 2 * (1 + X ^ (4 * n)) * d κ -
      X ^ (2 * n + 4) * (1 - X ^ (2 * κ)) * d (κ - 1))
    (hd : ∀ κ, (X : K⟦X⟧) ^ (2 * κ) ∣ d κ) (κ : ℕ) : d κ = 0 := by
  have hrec' : ∀ κ, d κ - X ^ (2 * (n - 1)) * d (κ + 1) =
      -(X ^ (4 * n) * d κ) + X ^ (2 * n + 2) * (1 - X ^ (2 * κ)) * d (κ - 1) := by
    intro κ
    refine mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K))) ?_
    have e : (X : K⟦X⟧) ^ 2 * X ^ (2 * (n - 1)) = X ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    linear_combination (-1 : K⟦X⟧) * hrec κ - d (κ + 1) * e
  have step : ∀ N, (∀ κ, (X : K⟦X⟧) ^ N ∣ d κ) → ∀ κ, (X : K⟦X⟧) ^ (N + 1) ∣ d κ := by
    intro N hN
    have h1 : ∀ κ, (X : K⟦X⟧) ^ (N + 1) ∣ d κ - X ^ (2 * (n - 1)) * d (κ + 1) := by
      intro κ
      rw [hrec', pow_succ']
      refine dvd_add (dvd_neg.2 (mul_dvd_mul (dvd_pow_self _ (by omega)) (hN κ))) ?_
      rw [mul_assoc]
      exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_mul_of_dvd_right (hN _) _)
    have h2 : ∀ j κ, (X : K⟦X⟧) ^ (N + 1) ∣ d κ - X ^ (2 * (n - 1) * j) * d (κ + j) := by
      intro j
      induction j with
      | zero => intro κ; simp
      | succ j ih =>
        intro κ
        have e : d κ - X ^ (2 * (n - 1) * (j + 1)) * d (κ + (j + 1)) =
            (d κ - X ^ (2 * (n - 1) * j) * d (κ + j)) + X ^ (2 * (n - 1) * j) *
              (d (κ + j) - X ^ (2 * (n - 1)) * d (κ + j + 1)) := by
          rw [show κ + (j + 1) = κ + j + 1 by ring, mul_add, pow_add]; ring
        rw [e]
        exact dvd_add (ih κ) (dvd_mul_of_dvd_right (h1 _) _)
    intro κ
    have h3 := h2 (N + 1) κ
    have h4 : (X : K⟦X⟧) ^ (N + 1) ∣ X ^ (2 * (n - 1) * (N + 1)) * d (κ + (N + 1)) :=
      dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (hd _)) _
    have := dvd_add h3 h4
    rwa [sub_add_cancel] at this
  have hall : ∀ N κ, (X : K⟦X⟧) ^ N ∣ d κ := by
    intro N
    induction N with
    | zero => intro κ; simp
    | succ N ih => exact step N ih
  exact km_eq_zero_of_dvd fun N ↦ hall N κ

lemma km_hasSum_telescope {R : Type*} [CommRing R] (a b : ℕ → R⟦X⟧)
    (h : ∀ j, a j - a (j + 1) = b j) (hb : Summable b) (ha : Tendsto a atTop (𝓝 0)) :
    HasSum b (a 0) := by
  rw [hb.hasSum_iff_tendsto_nat]
  have e : (fun L ↦ ∑ j ∈ range L, b j) = fun L ↦ a 0 - a L := by
    funext L; rw [← sum_range_sub' a L]; exact sum_congr rfl fun j _ ↦ (h j).symm
  rw [e]
  simpa using (tendsto_const_nhds (x := a 0)).sub ha

lemma km_x_dvd (n κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ km_x n κ :=
  dvd_sub (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (km_dvd_y _ _)) _)
    (km_dvd_y _ _)

lemma km_η_dvd (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ km_η κ := dvd_mul_right _ _

lemma km_ρ_succ (k : ℕ) : (km_ρ k : K⟦X⟧) = km_ρ (k + 1) * (1 - X ^ (2 * (k + 1))) ^ 2 := by
  rw [km_ρ, km_ρ, ← Pinv_succ k]; ring

/-- The case `n = 0`: `x^{(0)}_κ = x^{(0)}_0·η_κ` and `2 = −x^{(0)}_0·h_κ + Q·y^{(0)}_κ`
(doubled). -/
lemma km_case0 : (∀ κ, (km_x 0 κ : K⟦X⟧) = km_x 0 0 * km_η κ) ∧
    ∀ m, (2 : K⟦X⟧) + km_x 0 0 * km_h m = X ^ 2 * km_y 1 m := by
  have hR : ∀ κ, (km_x 0 (κ + 1) : K⟦X⟧) = 2 * X ^ 2 * km_x 0 κ -
      X ^ 4 * (1 - X ^ (2 * κ)) * km_x 0 (κ - 1) := by
    intro κ
    have h := km_R2 (K := K) 0 κ
    rw [km_y_zero, km_y_zero] at h
    simp only [mul_zero, pow_zero, one_mul, zero_add] at h
    linear_combination h
  have hx : ∀ κ, (km_x 0 κ : K⟦X⟧) = km_x 0 0 * km_η κ ∧
      (km_x 0 (κ + 1) : K⟦X⟧) = km_x 0 0 * km_η (κ + 1) := by
    intro κ
    induction κ with
    | zero =>
      refine ⟨by simp [km_η, km_Hn_zero], ?_⟩
      rw [hR 0, km_η_rec 0]
      simp [km_η, km_Hn_zero]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hR (k + 1), km_η_rec (k + 1), Nat.add_sub_cancel, ih.1, ih.2]; ring
  refine ⟨fun κ ↦ (hx κ).1, fun m ↦ ?_⟩
  have hi := km_P145_i (K := K) 0 (m + 1)
  rw [Nat.add_sub_cancel, km_y_zero] at hi
  obtain ⟨e1, e2⟩ := hx m
  generalize (km_x 0 0 : K⟦X⟧) = c at e1 e2 ⊢
  simp only [km_x, km_η, mul_zero, pow_zero, one_mul] at e1 e2
  have hH := km_Hn_succ (K := K) m
  have key : (X : K⟦X⟧) ^ (2 * (m + 1)) * (2 + c * km_h m) =
      X ^ (2 * (m + 1)) * (X ^ 2 * km_y 1 m) := by
    linear_combination hi + X ^ 2 * e1 - e2 - c * X ^ (2 * (m + 1)) * hH
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) key

/-- The constant of the case `n = 0`: `x^{(0)}_0 = −(Q)∞` (doubled). -/
lemma km_c0 : (km_x 0 0 : K⟦X⟧) = -2 * PQ := by
  set c := (km_x 0 0 : K⟦X⟧)
  have h0 : (2 : K⟦X⟧) + c * bInv PQ = 0 := by
    refine km_eq_zero_of_dvd fun N ↦ ?_
    have e : (2 : K⟦X⟧) + c * bInv PQ = X ^ 2 * km_y 1 N - c * (km_h N - bInv PQ) := by
      rw [← km_case0.2 N]; ring
    rw [e]
    refine (pow_dvd_pow _ (by omega : N ≤ 2 * N)).trans (dvd_sub ?_ ?_)
    · exact dvd_mul_of_dvd_right (km_dvd_y 1 N) _
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (km_H4 N)) _
  linear_combination PQ * h0 - c * PQ_mul_bInv (K := K)

/-- **Lemma P145 (ii)**, doubled: `Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ = −ρ_n·η_κ`. -/
lemma km_P145_ii (n κ : ℕ) : (km_x n κ : K⟦X⟧) = -2 * km_ρ n * km_η κ := by
  induction n generalizing κ with
  | zero =>
    rw [km_case0.1, km_c0, km_ρ]; simp [Pinv_zero]
  | succ k ih =>
    set d : ℕ → K⟦X⟧ := fun κ ↦ km_x (k + 1) κ + 2 * km_ρ (k + 1) * km_η κ with hd
    have hsrc : ∀ κ, X ^ (2 * (k + 1)) * km_y (k + 1) (κ + 1) - X ^ 2 * km_y (k + 1) κ =
        X ^ 2 * (-2 * km_ρ k * km_η κ : K⟦X⟧) := by
      intro κ; rw [← ih κ, km_x]; ring
    have hρ := km_ρ_succ (K := K) k
    have hrec : ∀ κ, X ^ (2 * (k + 1)) * d (κ + 1) = X ^ 2 * (1 + X ^ (4 * (k + 1))) * d κ -
        X ^ (2 * (k + 1) + 4) * (1 - X ^ (2 * κ)) * d (κ - 1) := by
      intro κ
      have hR := km_R2 (K := K) (k + 1) κ
      have hη := km_η_rec (K := K) κ
      simp only [hd]
      linear_combination hR - hsrc κ + 2 * km_ρ (k + 1) * X ^ (2 * (k + 1)) * hη -
        (-2) * X ^ 2 * km_η κ * hρ
    have hdv : ∀ κ, (X : K⟦X⟧) ^ (2 * κ) ∣ d κ := fun κ ↦
      dvd_add (km_x_dvd _ _) (dvd_mul_of_dvd_right (km_η_dvd κ) _)
    have := km_vanish (k + 1) (by omega) d hrec hdv κ
    simp only [hd] at this
    linear_combination this

/-- **Lemma P145 (iii)**, doubled: `y^{(n)}_κ = ρ_n·Q^κ·Σ_{l≥0} Q^{(n+1)l}·H_{κ+l}(1)`. -/
lemma km_P145_iii (n κ : ℕ) : HasSum (fun l : ℕ ↦ 2 * km_ρ n * X ^ (2 * κ) *
    (X ^ (2 * (n + 1) * l) * km_Hn (κ + l))) (km_y (n + 1) κ : K⟦X⟧) := by
  set a : ℕ → K⟦X⟧ := fun j ↦ X ^ (2 * n * (κ + j)) * km_y (n + 1) (κ + j) with ha
  set b : ℕ → K⟦X⟧ := fun j ↦ 2 * km_ρ n * X ^ (2 * (n + 1) * (κ + j)) * km_Hn (κ + j) with hb
  have hab : ∀ j, a j - a (j + 1) = b j := by
    intro j
    have h := km_P145_ii (K := K) n (κ + j)
    simp only [ha, hb, km_x, km_η] at h ⊢
    rw [show κ + (j + 1) = κ + j + 1 by ring]
    have e1 : (X : K⟦X⟧) ^ (2 * n * (κ + j + 1)) = X ^ (2 * n * (κ + j)) * X ^ (2 * n) := by
      ring
    have e2 : (X : K⟦X⟧) ^ (2 * (n + 1) * (κ + j)) =
        X ^ (2 * n * (κ + j)) * X ^ (2 * (κ + j)) := by ring
    rw [e1, e2]
    linear_combination (-(X : K⟦X⟧) ^ (2 * n * (κ + j))) * h
  have hbs : Summable b := km_summable (n := fun j ↦ j)
    (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
    (fun j ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _)
  have hat : Tendsto a atTop (𝓝 0) := by
    refine km_tendsto (n := fun l ↦ 2 * (κ + l)) ?_ fun l ↦ ?_
    · exact tendsto_atTop_mono (fun l ↦ by dsimp; omega) tendsto_id
    · rw [sub_zero]; exact dvd_mul_of_dvd_right (km_dvd_y _ _) _
  have h1 := km_hasSum_telescope a b hab hbs hat
  have hfs : Summable (fun l : ℕ ↦ 2 * km_ρ n * X ^ (2 * κ) *
      (X ^ (2 * (n + 1) * l) * km_Hn (κ + l)) : ℕ → K⟦X⟧) :=
    km_summable (n := fun j ↦ j) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
      (fun j ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _)
  obtain ⟨S, hS⟩ := hfs
  have h2 := hS.mul_left ((X : K⟦X⟧) ^ (2 * n * κ))
  have e : (fun l ↦ (X : K⟦X⟧) ^ (2 * n * κ) * (2 * km_ρ n * X ^ (2 * κ) *
      (X ^ (2 * (n + 1) * l) * km_Hn (κ + l)))) = b := by
    funext l
    simp only [hb]
    rw [show 2 * (n + 1) * (κ + l) = 2 * n * κ + 2 * κ + 2 * (n + 1) * l by ring, pow_add,
      pow_add]
    ring
  rw [e] at h2
  have h3 := h2.unique h1
  simp only [ha, add_zero] at h3
  rw [mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h3] at hS
  exact hS

/-- **Lemma P145** (v154): the moments of the single terms of `S`. For `n ≥ 0`, `κ ≥ 0`:
(i) `y^{(n−1)}_κ = (1 + Q^{2n+1})y^{(n)}_κ − Q^{n+1}(1 − Q^κ)y^{(n)}_{κ−1} − Qⁿy^{(n)}_{κ+1}`;
(ii) `Qⁿy^{(n)}_{κ+1} − y^{(n)}_κ = −ρ_n·Q^κ·H_κ(1)`, `ρ_n = (Q)∞/(Q)_n²`;
(iii) `y^{(n)}_κ = ρ_n·Q^κ·Σ_{l≥0} Q^{(n+1)l}·H_{κ+l}(1)`;
and for `n = 0`: `y^{(0)}_κ = Q⁻¹(1 − (Q)∞·h_κ)`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`; `y^{(n)}_κ = Q^{κ/2}·CT[½Θ·𝓔_n·H_κ]` is
stated times `2` as `km_y (n + 1) κ = Q^{κ/2}·CT[Θ·H_κ·𝓔_n]` (so `y^{(n−1)}` is `km_y n`), with
`𝓔_n = E/((sz; Q)_{n+1}(s/z; Q)_{n+1})` (`km_En`); `H_κ(1)` is `km_Hn κ`, `h_κ` is `km_h κ`,
`(Q)∞` is `PQ`, `ρ_n` is `km_ρ n`; in (i) the term with `κ − 1` carries the factor `1 − Q^κ`,
which is `0` at `κ = 0` (the paper leaves the term out there); the sum of (iii) is a `HasSum` in
the coefficientwise topology; the case `n = 0` is stated times `Q`. The proof is that of v154
§1–§2: (R2), Step B, and the order argument of Step C (`km_vanish`), with the constant of `n = 0`
from (H4) (`km_H4`).

[formalises: v154 Lemma P145] -/
theorem lemmaP145 :
    (∀ n κ : ℕ, (km_y n κ : K⟦X⟧) = (1 + X ^ (2 * (2 * n + 1))) * km_y (n + 1) κ -
      X ^ (2 * (n + 1)) * (1 - X ^ (2 * κ)) * km_y (n + 1) (κ - 1) -
        X ^ (2 * n) * km_y (n + 1) (κ + 1)) ∧
    (∀ n κ : ℕ, X ^ (2 * n) * km_y (n + 1) (κ + 1) - km_y (n + 1) κ =
      -2 * km_ρ n * (X ^ (2 * κ) * km_Hn κ : K⟦X⟧)) ∧
    (∀ n κ : ℕ, HasSum (fun l : ℕ ↦ 2 * km_ρ n * X ^ (2 * κ) *
      (X ^ (2 * (n + 1) * l) * km_Hn (κ + l))) (km_y (n + 1) κ : K⟦X⟧)) ∧
    (∀ κ : ℕ, X ^ 2 * km_y 1 κ = 2 * (1 - PQ * km_h κ : K⟦X⟧)) :=
  ⟨km_P145_i, km_P145_ii, km_P145_iii, fun κ ↦ by
    rw [← km_case0.2 κ, km_c0]; ring⟩

end MockTheta.KM
