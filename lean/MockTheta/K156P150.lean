module

public import MockTheta.K156N
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156: the factorisation of `Θ″` and the growth of the kernel (Lemma P150)

`Θ″ = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)·L` with the unit `L = (Q)∞(Q²z⁻²; Q)∞(Q²z²; Q)∞`, and
with `N₂ = L·𝒳_{1,ρ}`, `A₃ = (1 − Qz²)N₂`, `A₁ = (1 − Qz⁻²)A₃` one has `(1 − z⁻²)A₁ = N`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-! ## The factorisation of `Θ″` -/

/-- `L = (Q)∞ (Q²z⁻²; Q)∞ (Q²z²; Q)∞`. -/
noncomputable def km_Lam : ZR K := (Q; Q)_∞ * (z (-2) * Q ^ 2; Q)_∞ * (z 2 * Q ^ 2; Q)_∞

lemma km_Θ₀_fact : (Θ₀ : ZR K) =
    (1 - z (-2)) * ((1 - z (-2) * Q) * ((1 - z 2 * Q) * km_Lam)) := by
  rw [Θ₀, km_Lam, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 2 isTopNil_Q (a := z (-2)),
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 isTopNil_Q (a := z 2 * Q)]
  simp only [qPochhammer, prod_range_succ, range_zero, prod_empty, pow_zero, pow_one, mul_one,
    one_mul]
  ring

lemma km_C2_poch (a : ZR K) (c : ℕ) (e : ℤ) (ha : a = X ^ c * z e) (hc : 2 * |e| ≤ c) (n : ℕ) :
    km_C2 ((a; Q)_n) := by
  induction n with
  | zero => simpa [qPochhammer] using km_C2_one
  | succ n ih =>
    rw [qPochhammer, prod_range_succ, ← qPochhammer]
    refine ih.mul (km_C2_one.sub ?_)
    rw [show a * Q ^ n = X ^ (c + 2 * n) * z e by rw [ha, Q, ← pow_mul]; ring]
    exact km_C2_z_X e _ (by push_cast; omega)

lemma km_C2_pochInf (a : ZR K) (c : ℕ) (e : ℤ) (ha : a = X ^ c * z e) (hc : 2 * |e| ≤ c) :
    km_C2 ((a; Q)_∞) :=
  km_C2_of_tendsto (tendsto_qPochhammer_qPochhammerInf isTopNil_Q) (km_C2_poch a c e ha hc)

lemma km_cc_pochInf (a : ZR K) (ha : constantCoeff a = 0) : constantCoeff ((a; Q)_∞) = 1 := by
  have h := tendsto_qPochhammer_qPochhammerInf (a := a) (isTopNil_Q (K := K))
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  obtain ⟨n, hn⟩ := (h 0).exists
  rw [← coeff_zero_eq_constantCoeff_apply, ← hn, coeff_zero_eq_constantCoeff_apply]
  simp [qPochhammer, map_prod, ha]

lemma km_cc_Lam : constantCoeff (km_Lam : ZR K) = 1 := by
  rw [km_Lam, map_mul, map_mul, km_cc_pochInf _ (by simp [Q]), km_cc_pochInf _ (by simp [Q]),
    km_cc_pochInf _ (by simp [Q])]
  simp

lemma km_isUnit_Lam : IsUnit (km_Lam : ZR K) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, km_cc_Lam]; exact isUnit_one

lemma km_C2_Lam : km_C2 (km_Lam : ZR K) := by
  refine ((km_C2_pochInf _ 2 0 (by simp [Q, z_zero]) (by simp)).mul
    (km_C2_pochInf _ 4 (-2) (by rw [Q, ← pow_mul]; ring) (by simp))).mul
    (km_C2_pochInf _ 4 2 (by rw [Q, ← pow_mul]; ring) (by simp))

/-- `Λ₂ = 1/L`. -/
noncomputable def km_Λ₂ : ZR K := bInv (km_Lam : ZR K)

/-- The coefficient of `z^N` in `Λ₂` has `ord_Q ≥ |N|`. -/
lemma km_C2_Λ₂ : km_C2 (km_Λ₂ : ZR K) := by
  have h := km_hasSum_geom (1 - km_Lam : ZR K) (by simp [km_cc_Lam])
  rw [sub_sub_cancel] at h
  refine km_C2_of_hasSum h fun j ↦ ?_
  induction j with
  | zero => simpa using km_C2_one
  | succ j ih => rw [pow_succ]; exact ih.mul (km_C2_one.sub km_C2_Lam)

lemma km_flip_Lam : km_flip (km_Lam : ZR K) = km_Lam := by
  rw [km_Lam, map_mul, map_mul,
    map_qPochhammerInf km_flip km_continuous_flip _ isTopNil_Q,
    map_qPochhammerInf km_flip km_continuous_flip _ isTopNil_Q,
    map_qPochhammerInf km_flip km_continuous_flip _ isTopNil_Q, map_mul, map_mul, map_pow,
    km_flip_Q, km_flip_z, km_flip_z, neg_neg]
  ring

lemma km_flip_Xk (k : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) :
    km_flip (km_Xk k r ρ : ZR K) = km_Xk k r ρ :=
  km_flip_of_hasSum (km_hasSum_Xk k r ρ hρ) fun κ ↦ by rw [map_mul, km_flip_ι, km_flip_H]

/-! ## The chain `N₂ = L·𝒳`, `A₃ = (1 − Qz²)N₂`, `A₁ = (1 − Qz⁻²)A₃`, `N = (1 − z⁻²)A₁` -/

noncomputable def km_N2 (k : ℕ) (ρ : ℤ) : ZR K := km_Lam * km_Xk k 1 ρ

noncomputable def km_A3 (k : ℕ) (ρ : ℤ) : ZR K := (1 - ι (X ^ 2) * z 2) * km_N2 k ρ

noncomputable def km_A1 (k : ℕ) (ρ : ℤ) : ZR K := (1 - ι (X ^ 2) * z (-2)) * km_A3 k ρ

lemma km_A1_eq (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (1 - ι 1 * z (-2)) * km_A1 k ρ = (km_Nn k ρ : ZR K) := by
  rw [km_Nn, ← km_Θ₀_Xk h2 k ρ hρ1 hρ, km_Θ₀_fact, km_A1, km_A3, km_N2, map_one, km_ι_X_pow,
    show (Q : ZR K) = X ^ 2 from rfl]
  ring

lemma km_co_one_sub (c : K⟦X⟧) (e : ℤ) (F : ZR K) (d : ℤ) :
    km_co ((1 - ι c * z e) * F) d = km_co F d - c * km_co F (d - e) := by
  rw [sub_mul, one_mul, km_co_sub, mul_assoc, km_co_ι_mul, km_co_z_mul]

lemma km_PB_dvd' {F : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) (e : ℤ) :
    (X : K⟦X⟧) ^ (2 * (e - C).toNat) ∣ F e := by
  rcases le_or_gt (C : ℤ) e with h | h
  · exact km_PB_dvd hF h
  · rw [show (e - C).toNat = 0 by omega, mul_zero, pow_zero]; exact one_dvd _

lemma km_tendsto_co_lin (F : ZR K) (d e : ℤ) (he : e ≠ 0) :
    Tendsto (fun M : ℕ ↦ km_co F (d - e * M)) atTop (𝓝 0) := by
  have hinj : Function.Injective (fun M : ℕ ↦ d - e * M) := by
    intro a b h; simp only [sub_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] at h; tauto
  have : Tendsto (fun M : ℕ ↦ d - e * M) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  exact (km_co_tendsto F).comp this

lemma km_tendsto_toNat (a b : ℤ) (hb : 1 ≤ b) :
    Tendsto (fun n : ℕ ↦ (a + b * n).toNat) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_atTop_atTop.2 fun B ↦ ⟨B + a.natAbs, fun n hn ↦ ?_⟩
  have : (n : ℤ) ≤ b * n := le_mul_of_one_le_left (by positivity) hb
  omega

/-- The bound `ord_Q N_e ≥ e − 4k − 4` for `e ≥ 0`. -/
lemma km_PB_N (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) :
    km_PB (km_co (km_Nn k ρ : ZR K)) (4 * k + 4) := by
  intro e he
  have h2 : |-ρ| ≤ k := by rwa [abs_neg]
  rw [km_co_Nn, mul_sub]
  refine dvd_sub ((pow_dvd_pow _ ?_).trans (km_co_ϑ_dvd k ρ hρ _))
    ((pow_dvd_pow _ ?_).trans (km_co_ϑ_dvd k (-ρ) h2 _)) <;> omega

/-- `A₁_d = Σ_{n ≥ 0} N_{d+2n}`, and the bound for `A₁`. -/
lemma km_PB_A1 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    km_PB (km_co (km_A1 k ρ : ZR K)) (4 * k + 4) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have hN := km_PB_N (K := K) k ρ hρa
  have hrel : ∀ d, km_co (km_A1 k ρ : ZR K) d - 1 * km_co (km_A1 k ρ) (d - -2) =
      km_co (km_Nn k ρ) d := fun d ↦ by
    rw [← km_A1_eq h2 k ρ hρ1 hρ, km_co_one_sub]
  intro e he
  have hs := km_fwd 1 (-2) hrel e (by simpa using km_tendsto_co_lin (km_A1 k ρ) e (-2) (by simp))
    (km_summable (km_tendsto_toNat (2 * (e - (4 * k + 4))) 4 (by norm_num)) fun n ↦ ?_)
  · refine km_dvd_of_hasSum (hs.mul_left (X ^ (2 * (4 * k + 4)))) fun n ↦ ?_
    rw [one_pow, one_mul, show e - -2 * (n : ℤ) = e + 2 * n by ring]
    exact (pow_dvd_pow _ (by omega)).trans (hN (e + 2 * n) (by omega))
  · rw [one_pow, one_mul, show e - -2 * (n : ℤ) = e + 2 * n by ring,
      show (2 * (e - (4 * k + 4)) + 4 * (n : ℤ)).toNat =
        2 * (e + 2 * n - ((4 * k + 4 : ℕ) : ℤ)).toNat by push_cast; omega]
    exact km_PB_dvd' hN _

/-- `A₃_d = Σ_{n ≥ 0} Qⁿ A₁_{d+2n}`, and the bound for `A₃`. -/
lemma km_PB_A3 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    km_PB (km_co (km_A3 k ρ : ZR K)) (4 * k + 4) := by
  have hA := km_PB_A1 (K := K) h2 k ρ hρ1 hρ
  have hrel : ∀ d, km_co (km_A3 k ρ : ZR K) d - X ^ 2 * km_co (km_A3 k ρ) (d - -2) =
      km_co (km_A1 k ρ) d := fun d ↦ by rw [km_A1, km_co_one_sub]
  intro e he
  have hs := km_fwd (X ^ 2) (-2) hrel e
    (km_tendsto_mul_left _ (km_tendsto_co_lin (km_A3 k ρ) e (-2) (by simp)))
    (km_summable (n := fun n : ℕ ↦ 2 * n) (by
      rw [Nat.cofinite_eq_atTop]; exact tendsto_id.const_mul_atTop' (by norm_num)) fun n ↦
      by rw [← pow_mul]; exact dvd_mul_right _ _)
  refine km_dvd_of_hasSum (hs.mul_left (X ^ (2 * (4 * k + 4)))) fun n ↦ ?_
  rw [show e - -2 * (n : ℤ) = e + 2 * n by ring, ← pow_mul, mul_left_comm]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (hA (e + 2 * n) (by omega))) _

lemma km_X2_ne : (1 - X ^ 2 : K⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; simp at this

lemma km_X4_ne : (1 - X ^ 2 * X ^ 2 : K⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; simp at this

lemma km_Lp_Ep {F : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) {d : ℤ} (hd : (C : ℤ) ≤ d) (i : ℤ) :
    km_Lp (km_Ep F d i) = (sL : K⸨X⸩) ^ (-2 * i) * km_Lp (F (d + 2 * i)) := by
  have h := congrArg km_Lp (km_Ep_spec hF hd i)
  rw [map_mul, map_mul, map_pow, map_pow, km_Lp_X] at h
  refine mul_left_cancel₀ (pow_ne_zero (2 * i.toNat) km_sL_ne) ?_
  rw [h, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ km_sL_ne]
  congr 2
  push_cast; omega

/-- The vanishing `E_d(N) = 0` (from Lemma P149 (ii) at `m = −1`). -/
lemma km_EN_zero (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) {d : ℤ} (hd : ((4 * k + 4 : ℕ) : ℤ) ≤ d) :
    ∑' i, km_Ep (km_co (km_Nn k ρ : ZR K)) d i = 0 := by
  have hN := km_PB_N (K := K) k ρ hρ
  apply km_Lp_injective
  rw [map_zero]
  refine (hasSum_coe (km_summable_Ep hN hd).hasSum).unique ?_
  have hL : ∀ i, HahnSeries.ofPowerSeries ℤ K (km_Ep (km_co (km_Nn k ρ : ZR K)) d i) =
      (sL : K⸨X⸩) ^ d * ((sL : K⸨X⸩) ^ (-1 * (d + 2 * i)) *
        km_Lp (km_χ 0 (d + 2 * i) * km_co (km_Nn k ρ) (d + 2 * i))) := fun i ↦ by
    rw [km_Lp_Ep hN hd, km_χ, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul,
      ← mul_assoc, ← zpow_add₀ km_sL_ne]
    congr 2; ring
  simp_rw [hL]
  rw [← mul_zero ((sL : K⸨X⸩) ^ d)]
  refine HasSum.mul_left _ ?_
  by_cases hpar : 2 ∣ d - (ρ - 1)
  · have hinj : Function.Injective (fun i : ℤ ↦ d + 2 * i) := fun a b h ↦ by
      simp only at h; omega
    have h0 := lemmaP149_ii (K := K) k ρ hρ (-1) 0
    rw [← hinj.hasSum_iff] at h0
    · exact h0
    · intro e he
      rw [km_co_Nn_parity k ρ hρ (d := e) fun h ↦ he ?_, mul_zero, map_zero, mul_zero]
      obtain ⟨a, ha⟩ := hpar
      obtain ⟨c, hc⟩ := h
      exact ⟨c - a, by simp only; omega⟩
  · convert (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : K⸨X⸩)) 0) using 1
    funext i
    rw [km_co_Nn_parity k ρ hρ (d := d + 2 * i) fun h ↦ hpar ?_, mul_zero, map_zero, mul_zero]
    obtain ⟨c, hc⟩ := h
    exact ⟨c - i, by omega⟩

lemma km_EA3_zero (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) {d : ℤ}
    (hd : ((4 * k + 4 : ℕ) : ℤ) ≤ d) : ∑' i, km_Ep (km_co (km_A3 k ρ : ZR K)) d i = 0 := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have hN := km_PB_N (K := K) k ρ hρa
  have hA1 := km_PB_A1 (K := K) h2 k ρ hρ1 hρ
  have hA3 := km_PB_A3 (K := K) h2 k ρ hρ1 hρ
  have e1 := km_Ep_rel hA1 hN 1 (fun e ↦ by
    rw [← km_A1_eq h2 k ρ hρ1 hρ, km_co_one_sub, sub_neg_eq_add]) hd
  have e2 := km_Ep_rel hA3 hA1 (X ^ 2) (fun e ↦ by
    rw [km_A1, km_co_one_sub, sub_neg_eq_add]) hd
  rw [km_EN_zero k ρ hρa hd, one_mul, eq_comm, mul_eq_zero] at e1
  rw [e1.resolve_left km_X2_ne, eq_comm, mul_eq_zero] at e2
  exact e2.resolve_left km_X4_ne

/-- The bound for `N₂` on the positive side: `ord_Q (N₂)_d ≥ d − 4k − 4`. -/
lemma km_PB_N2 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    km_PB (km_co (km_N2 k ρ : ZR K)) (4 * k + 4) := by
  have hA3 := km_PB_A3 (K := K) h2 k ρ hρ1 hρ
  have hrel : ∀ d, km_co (km_N2 k ρ : ZR K) d - X ^ 2 * km_co (km_N2 k ρ) (d - 2) =
      km_co (km_A3 k ρ) d := fun d ↦ by rw [km_A3, km_co_one_sub]
  intro e he
  rcases lt_or_ge e ((4 * k + 4 : ℕ) : ℤ) with hlt | hge
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  -- the forward sum: `(N₂)_e = Σ_{n ≥ 0} Qⁿ (A₃)_{e−2n}`, the terms `i ≤ 0` of `E_e(A₃)`
  have hf := km_fwd (X ^ 2) 2 hrel e
    (km_tendsto_mul_left _ (km_tendsto_co_lin (km_N2 k ρ) e 2 (by simp)))
    (km_summable (n := fun n : ℕ ↦ 2 * n) (by
      rw [Nat.cofinite_eq_atTop]; exact tendsto_id.const_mul_atTop' (by norm_num)) fun n ↦
      by rw [← pow_mul]; exact dvd_mul_right _ _)
  have hf' : HasSum (fun n : ℕ ↦ km_Ep (km_co (km_A3 k ρ : ZR K)) e (-(n : ℤ)))
      (km_co (km_N2 k ρ) e) := hf.congr_fun fun n ↦ by
    rw [km_Ep, show (-(n : ℤ)).toNat = 0 by omega, show (-(-(n : ℤ))).toNat = n by omega,
      mul_zero, km_dn_zero, ← pow_mul, show e + 2 * -(n : ℤ) = e - 2 * n by ring]
  -- the terms `i ≥ 1`
  have hdv : ∀ n : ℕ, (X : K⟦X⟧) ^ (2 * (e - (4 * k + 4 : ℕ)).toNat) ∣
      km_Ep (km_co (km_A3 k ρ : ZR K)) e ((n : ℤ) + 1) := fun n ↦ by
    have hs := km_Ep_spec hA3 hge ((n : ℤ) + 1)
    rw [show (-((n : ℤ) + 1)).toNat = 0 by omega, mul_zero, pow_zero, one_mul] at hs
    have hd := km_PB_dvd hA3 (e := e + 2 * ((n : ℤ) + 1)) (by omega)
    rw [← hs, show 2 * (e + 2 * ((n : ℤ) + 1) - (4 * k + 4 : ℕ)).toNat =
      2 * ((n : ℤ) + 1).toNat + 2 * (e - (4 * k + 4 : ℕ)).toNat + 2 * ((n : ℤ) + 1).toNat by
        omega, pow_add, pow_add] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).1 (dvd_of_mul_right_dvd hd)
  have hsum : Summable (fun n : ℕ ↦ km_Ep (km_co (km_A3 k ρ : ZR K)) e ((n : ℤ) + 1)) :=
    km_summable (n := fun n : ℕ ↦ 2 * n) (by
      rw [Nat.cofinite_eq_atTop]; exact tendsto_id.const_mul_atTop' (by norm_num)) fun n ↦
      (pow_dvd_pow _ (by omega)).trans (km_Ep_dvd hA3 hge ((n : ℤ) + 1))
  have hall := HasSum.of_nat_of_neg_add_one (f := fun i : ℤ ↦
    km_Ep (km_co (km_A3 k ρ : ZR K)) e (-i)) hf' (by simpa using hsum.hasSum)
  have hz : HasSum (fun i : ℤ ↦ km_Ep (km_co (km_A3 k ρ : ZR K)) e (-i)) 0 := by
    have := (km_summable_Ep hA3 hge).hasSum
    rw [km_EA3_zero h2 k ρ hρ1 hρ hge] at this
    exact (Equiv.neg ℤ).hasSum_iff.2 this
  have heq := hall.unique hz
  rw [add_eq_zero_iff_eq_neg] at heq
  rw [heq, mul_neg, dvd_neg,
    show 2 * e.toNat = 2 * (4 * k + 4) + 2 * (e - (4 * k + 4 : ℕ)).toNat by omega, pow_add]
  exact mul_dvd_mul_left _ (km_dvd_of_hasSum hsum.hasSum hdv)

lemma km_flip_N2 (k : ℕ) (ρ : ℤ) (hρ : |ρ| ≤ k) : km_flip (km_N2 k ρ : ZR K) = km_N2 k ρ := by
  rw [km_N2, map_mul, km_flip_Lam, km_flip_Xk k 1 ρ hρ]

lemma km_C2_N2 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    km_C2 (ι (X ^ (2 * (4 * k + 4))) * km_N2 k ρ : ZR K) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have hP := km_PB_N2 (K := K) h2 k ρ hρ1 hρ
  have hs : ∀ d, km_co (km_N2 k ρ : ZR K) (-d) = km_co (km_N2 k ρ) d := fun d ↦ by
    conv_rhs => rw [← km_flip_N2 k ρ hρa]
    rw [km_co_flip]
  rw [km_C2_iff]
  intro N
  rw [km_co_ι_mul]
  rcases le_or_gt 0 N with h | h
  · have := hP N h; rwa [show N.natAbs = N.toNat by omega]
  · have := hP (-N) (by omega)
    rwa [hs, show (-N).toNat = N.natAbs by omega] at this

/-- **Lemma P150** (v156): `Θ″·𝒳_{1,ρ} = N`; `Θ″ = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)·L` with
`L = (Q)∞(Q²z⁻²; Q)∞(Q²z²; Q)∞`; `Λ₂ = 1/L` has coefficients of `ord_Q ≥ |N|` at `z^N`;
`𝒳_{1,ρ} = Λ₂·N₂` with `N₂ = L·𝒳_{1,ρ}`, `N = (1 − z⁻²)(1 − Qz⁻²)(1 − Qz²)·N₂`; and
`ord_Q ξ_d ≥ |d| − C` with the explicit constant `C = 4k + 4` (as `s^{2|d|} ∣ s^{2C}·ξ_d`).

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `1 ≤ ρ ≤ k`;
`𝒳_{1,ρ}` is `km_Xk k 1 ρ`, `ξ_d` its coefficient `km_co _ d`. The proof replaces the Gaussian
bounds of Lemma P149 (i), (iii) by slope-one bounds: forward sums for the divisions by
`1 − z⁻²` and `1 − Qz⁻²`, and for the division by `1 − Qz²` the vanishing of
`Σ_i Q^{−i}(A₃)_{d+2i}` from Lemma P149 (ii) at `m = −1`; then the symmetry of `N₂`. The
expansion of `Λ₂` as a double `q`-binomial series is not formalised (only `Λ₂ = 1/L` and the
orders of its coefficients).

[formalises: v156 Lemma P150 (without the expansion of Λ₂)] -/
theorem lemmaP150 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Θ₀ * km_Xk (K := K) k 1 ρ = km_Nn k ρ ∧
    (Θ₀ : ZR K) = (1 - z (-2)) * ((1 - z (-2) * Q) * ((1 - z 2 * Q) * km_Lam)) ∧
    km_Λ₂ * (km_Lam : ZR K) = 1 ∧ km_C2 (km_Λ₂ : ZR K) ∧
    (km_Xk k 1 ρ : ZR K) = km_Λ₂ * km_N2 k ρ ∧
    (km_Nn k ρ : ZR K) = (1 - z (-2)) * ((1 - z (-2) * Q) * ((1 - z 2 * Q) * km_N2 k ρ)) ∧
    ∀ d : ℤ, (X : K⟦X⟧) ^ (2 * d.natAbs) ∣
      X ^ (2 * (4 * k + 4)) * km_co (km_Xk k 1 ρ : ZR K) d := by
  have hX : (km_Xk k 1 ρ : ZR K) = km_Λ₂ * km_N2 k ρ := by
    rw [km_N2, km_Λ₂, km_isUnit_Lam.bInv_mul_cancel_assoc]
  refine ⟨km_Θ₀_Xk h2 k ρ hρ1 hρ, km_Θ₀_fact, km_isUnit_Lam.bInv_mul_cancel, km_C2_Λ₂, hX, ?_,
    ?_⟩
  · rw [km_Nn, ← km_Θ₀_Xk h2 k ρ hρ1 hρ, km_Θ₀_fact, km_N2]; ring
  · have h := km_C2_Λ₂.mul (km_C2_N2 (K := K) h2 k ρ hρ1 hρ)
    rw [← mul_assoc, mul_comm km_Λ₂, mul_assoc, ← hX, km_C2_iff] at h
    intro d
    have := h d
    rwa [km_co_ι_mul] at this

end MockTheta.KM
