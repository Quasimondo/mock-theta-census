module

public import MockTheta.K154Moments
public import MockTheta.BlrRadialCone
public import MockTheta.LemmaP80
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v154: the moments of `½Θ·E·S` (Lemmas P146, P147, Theorem 149, Corollary 29 (b))

`S(z) = Σ_{n≥0} (Q)_n·Q^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1})` (`km_S`), the moments
`u′_{−κ} = Q^{κ/2}·CT[½Θ·E·S·H_κ]`, here doubled as `km_U κ`, and
`v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1)` (`km_v κ`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-! ## `S` and its moments -/

/-- The terms `(Q)_n·Q^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1})` of `S`. -/
noncomputable def km_St (n : ℕ) : ZR K :=
  ι (((X : K⟦X⟧) ^ 2; X ^ 2)_n) * km_D (n + 1) * X ^ (2 * (n + 1))

lemma km_summable_St : Summable (km_St (K := K)) :=
  km_summable (n := fun n ↦ 2 * (n + 1))
    (by rw [Nat.cofinite_eq_atTop]; exact tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
    fun n ↦ dvd_mul_left _ _

/-- `S(z) = Σ_{n≥0} (Q)_n·Q^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1})` (v147). -/
noncomputable def km_S : ZR K := ∑' n, km_St n

lemma km_hasSum_S : HasSum (km_St (K := K)) km_S := km_summable_St.hasSum

lemma km_hasSum_mom {α : Type*} {f : α → ZR K} {F : ZR K} (h : HasSum f F) (κ : ℕ) :
    HasSum (fun a ↦ km_mom (f a) κ) (km_mom F κ) :=
  (hasSum_CT ((h.mul_left (H κ)).mul_left Θ)).mul_left _

/-- `2u′_{−κ} = Q^{κ/2}·CT[Θ·E·S·H_κ]`. -/
noncomputable def km_U (κ : ℕ) : K⟦X⟧ := km_mom (E * km_S) κ

/-- (F4): `u′_{−κ} = Σ_n (Q)_n·Q^{n+1}·y^{(n)}_κ` (doubled). -/
lemma km_hasSum_U (κ : ℕ) : HasSum (fun n : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_n * X ^ (2 * (n + 1)) *
    km_y (n + 1) κ) (km_U κ) := by
  refine (km_hasSum_mom (km_hasSum_S.mul_left E) κ).congr_fun fun n ↦ ?_
  have e : (E * km_St n : ZR K) = ι (((X : K⟦X⟧) ^ 2; X ^ 2)_n * X ^ (2 * (n + 1))) *
      km_En (n + 1) := by
    rw [km_St, km_En, map_mul, map_pow, ι_X]; ring
  rw [e, km_mom_ι, km_y]

/-! ## Lemma P146 -/

lemma km_summable_v (κ : ℕ) : Summable (fun l : ℕ ↦
    ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (κ + l)) :=
  km_summable (n := fun l ↦ l) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
    fun l ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

/-- `Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1)`. -/
noncomputable def km_w (κ : ℕ) : K⟦X⟧ :=
  ∑' l, ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (κ + l)

/-- `v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1)` (v154). -/
noncomputable def km_v (κ : ℕ) : K⟦X⟧ := X ^ (2 * κ) * km_w κ

lemma km_hasSum_w (κ : ℕ) : HasSum (fun l : ℕ ↦
    ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (κ + l)) (km_w κ) :=
  (km_summable_v κ).hasSum

/-- The double family `(Q)_n·Q^{n+1}·ρ_n·Q^κ·Q^{(n+1)l}·H_{κ+l}(1)` (doubled). -/
noncomputable def km_F146 (κ : ℕ) (p : ℕ × ℕ) : K⟦X⟧ :=
  ((X : K⟦X⟧) ^ 2; X ^ 2)_p.1 * X ^ (2 * (p.1 + 1)) *
    (2 * km_ρ p.1 * X ^ (2 * κ) * (X ^ (2 * (p.1 + 1) * p.2) * km_Hn (κ + p.2)))

lemma km_summable_F146 (κ : ℕ) : Summable (km_F146 (K := K) κ) := by
  refine km_summable (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite fun p ↦ ?_
  have h : (X : K⟦X⟧) ^ (p.1 + p.2) ∣ X ^ (2 * (p.1 + 1)) * X ^ (2 * (p.1 + 1) * p.2) := by
    rw [← pow_add]; exact pow_dvd_pow _ (by nlinarith)
  obtain ⟨c, hc⟩ := h
  refine ⟨((X : K⟦X⟧) ^ 2; X ^ 2)_p.1 * 2 * km_ρ p.1 * X ^ (2 * κ) * km_Hn (κ + p.2) * c, ?_⟩
  rw [km_F146]
  linear_combination (((X : K⟦X⟧) ^ 2; X ^ 2)_p.1 * 2 * km_ρ p.1 * X ^ (2 * κ) *
    km_Hn (κ + p.2)) * hc

lemma km_F146_swap (κ n l : ℕ) : km_F146 (K := K) κ (n, l) =
    2 * X ^ (2 * κ) * X ^ (2 * (l + 1)) * km_Hn (κ + l) *
      (PQ * (Pinv n * X ^ (2 * (l + 1) * n))) := by
  have hP := poch_mul_Pinv (K := K) n
  rw [km_F146, km_ρ]
  linear_combination (2 * X ^ (2 * κ) * km_Hn (κ + l) * PQ * Pinv n *
    (X : K⟦X⟧) ^ (2 * (n + 1)) * X ^ (2 * (n + 1) * l)) * hP

/-- **Lemma P146 (i)**, doubled: `u′_{−κ} = v_κ`. -/
lemma km_P146_i (κ : ℕ) : (km_U κ : K⟦X⟧) = 2 * km_v κ := by
  obtain ⟨T, hT⟩ := km_summable_F146 (K := K) κ
  have hrow : ∀ n, HasSum (fun l ↦ km_F146 (K := K) κ (n, l))
      (((X : K⟦X⟧) ^ 2; X ^ 2)_n * X ^ (2 * (n + 1)) * km_y (n + 1) κ) := fun n ↦
    ((km_P145_iii (K := K) n κ).mul_left
      (((X : K⟦X⟧) ^ 2; X ^ 2)_n * X ^ (2 * (n + 1)))).congr_fun fun l ↦ rfl
  have hA : HasSum (fun n : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_n * X ^ (2 * (n + 1)) *
      km_y (n + 1) κ) T := hT.prod_fiberwise hrow
  have h1 := hA.unique (km_hasSum_U (K := K) κ)
  have hB : HasSum (fun l : ℕ ↦ 2 * X ^ (2 * κ) * X ^ (2 * (l + 1)) * km_Hn (κ + l) *
      ((X : K⟦X⟧) ^ 2; X ^ 2)_l) T := by
    have hT' := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hT
    refine hT'.prod_fiberwise fun l ↦ ?_
    have hp := (hasSum_poch_expand (K := K) l).mul_left (2 * X ^ (2 * κ) * X ^ (2 * (l + 1)) *
      km_Hn (κ + l))
    refine hp.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact km_F146_swap (K := K) κ n l
  have h2 := hB.unique ((km_hasSum_w (K := K) κ).mul_left (2 * X ^ (2 * κ)) |>.congr_fun
    fun l ↦ by ring)
  rw [← h1, h2, km_v]; ring

lemma km_tendsto_f (κ : ℕ) : Tendsto (fun l : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_l * km_h (κ + l) - 1)
    atTop (𝓝 0) := by
  refine km_tendsto (n := fun l ↦ 2 * (l + 1))
    (tendsto_atTop_mono (fun l ↦ by dsimp; omega) tendsto_id) fun l ↦ ?_
  have hP := poch_mul_Pinv (K := K) l
  have e : ((X : K⟦X⟧) ^ 2; X ^ 2)_l * km_h (κ + l) - 1 - 0 =
      ((X : K⟦X⟧) ^ 2; X ^ 2)_l * (km_h (κ + l) - bInv PQ) +
        ((X : K⟦X⟧) ^ 2; X ^ 2)_l * (bInv PQ - Pinv l) := by
    linear_combination hP
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (km_H4 _)) _)
    (dvd_mul_of_dvd_right (X_pow_dvd_bInv_sub_Pinv l) _)

lemma km_w_rel (κ : ℕ) :
    (km_w (κ + 2) : K⟦X⟧) - km_w (κ + 1) - X ^ (2 * κ) * km_w κ = km_h κ - 1 := by
  have hs := ((km_hasSum_w (K := K) (κ + 2)).sub (km_hasSum_w (K := K) (κ + 1))).sub
    ((km_hasSum_w (K := K) κ).mul_left (X ^ (2 * κ)))
  have ht := km_hasSum_telescope (fun l : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_l * km_h (κ + l) - 1) _
    (fun l ↦ ?_) hs.summable (km_tendsto_f κ)
  · rw [hs.unique ht]; simp
  · have h1 := km_Hn_succ (K := K) (κ + l + 1)
    have h2 := km_Hn_succ (K := K) (κ + l)
    have h3 := km_h_succ (K := K) (κ + l)
    have hq : ((X : K⟦X⟧) ^ 2; X ^ 2)_(l + 1) = ((X : K⟦X⟧) ^ 2; X ^ 2)_l *
        (1 - X ^ (2 * (l + 1))) := by
      rw [qPochhammer_succ']; ring
    rw [show κ + 2 + l = κ + l + 1 + 1 by ring, show κ + 1 + l = κ + l + 1 by ring,
      show κ + (l + 1) = κ + l + 1 by ring, hq, h1, h3]
    have e : (X : K⟦X⟧) ^ (2 * κ) * X ^ (2 * (l + 1)) = X ^ (2 * (κ + l + 1)) := by ring
    linear_combination (((X : K⟦X⟧) ^ 2; X ^ 2)_l) * km_Hn (κ + l) * e

/-- **Lemma P146 (ii)**: `v_{κ+2} = Q^{κ+2}·(v_κ + h_κ − 1) + Q·v_{κ+1}`. -/
lemma km_P146_ii (κ : ℕ) : (km_v (κ + 2) : K⟦X⟧) =
    X ^ (2 * (κ + 2)) * (km_v κ + km_h κ - 1) + X ^ 2 * km_v (κ + 1) := by
  rw [km_v, km_v, km_v]
  linear_combination X ^ (2 * (κ + 2)) * km_w_rel (K := K) κ

/-! ## Lemma P147 -/

lemma km_one_sub_mul (m : ℕ) : (1 - (X : K⟦X⟧) ^ (2 * (m + 1))) * ((X : K⟦X⟧) ^ 2; X ^ 2)_m =
    ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) := by
  rw [qPochhammer_succ']; ring

/-- The q-binomial series `Σ_i [i + j; i]·xⁱ = 1/(x; Q)_{j+1}` at `x = Q^{m+1}`:
`(Q)_m/(Q)_{m+j+1}`. -/
lemma km_qbin (j m : ℕ) : HasSum (fun i : ℕ ↦ qChoose (X ^ 2 : K⟦X⟧) (i + j) i *
    X ^ (2 * (m + 1) * i)) (((X : K⟦X⟧) ^ 2; X ^ 2)_m * Pinv (m + j + 1)) := by
  induction j generalizing m with
  | zero =>
    have hg := km_hasSum_geom ((X : K⟦X⟧) ^ (2 * (m + 1))) (by simp)
    have hu : IsUnit (1 - (X : K⟦X⟧) ^ (2 * (m + 1))) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    rw [hu.bInv_eq_of_mul_eq_one (y := ((X : K⟦X⟧) ^ 2; X ^ 2)_m * Pinv (m + 1))
      (by rw [← mul_assoc, km_one_sub_mul, poch_mul_Pinv])] at hg
    refine hg.congr_fun fun i ↦ ?_
    rw [add_zero, qChoose_self, one_mul, pow_mul]
  | succ j ih =>
    have hts : Summable (fun i : ℕ ↦ qChoose (X ^ 2 : K⟦X⟧) (i + (j + 1)) i *
        X ^ (2 * (m + 1) * i)) :=
      km_summable (n := fun i ↦ i) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
        fun i ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _
    obtain ⟨T, hT⟩ := hts
    have h1 := (hasSum_nat_add_iff' 1).2 hT
    have hs1 := (hasSum_nat_add_iff' 1).2 (ih (m + 1))
    have h2 := (hT.mul_left ((X : K⟦X⟧) ^ (2 * (m + 1)))).add hs1
    have e : ∀ i : ℕ, qChoose (X ^ 2 : K⟦X⟧) (i + 1 + (j + 1)) (i + 1) *
        X ^ (2 * (m + 1) * (i + 1)) = X ^ (2 * (m + 1)) * (qChoose (X ^ 2 : K⟦X⟧) (i + (j + 1)) i *
          X ^ (2 * (m + 1) * i)) + qChoose (X ^ 2 : K⟦X⟧) (i + 1 + j) (i + 1) *
            X ^ (2 * (m + 1 + 1) * (i + 1)) := by
      intro i
      rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, qChoose_succ_succ,
        show i + (j + 1) = i + j + 1 by ring, show i + 1 + j = i + j + 1 by ring]
      ring
    have h3 := h1.unique (h2.congr_fun e)
    simp only [sum_range_one, zero_add, qChoose_zero, mul_zero, pow_zero, mul_one] at h3
    have hT' : (1 - (X : K⟦X⟧) ^ (2 * (m + 1))) * T =
        (1 - (X : K⟦X⟧) ^ (2 * (m + 1))) *
          (((X : K⟦X⟧) ^ 2; X ^ 2)_m * Pinv (m + (j + 1) + 1)) := by
      rw [← mul_assoc, km_one_sub_mul, show m + (j + 1) + 1 = m + 1 + j + 1 by ring]
      linear_combination h3
    rw [mul_left_cancel₀ (one_sub_X_pow_ne (by omega)) hT'] at hT
    exact hT

lemma km_tendsto3 : Tendsto (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 + p.1.2 + p.2) cofinite atTop :=
  tendsto_atTop.2 fun b ↦ eventually_cofinite.2
    ((((Set.finite_Iic b).prod (Set.finite_Iic b)).prod (Set.finite_Iic b)).subset fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic] at hp ⊢; omega)

/-- `((m, j), i) ↦ ((i, j), m)`. -/
def km_e3 : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ where
  toFun p := ((p.2, p.1.2), p.1.1)
  invFun p := ((p.2, p.1.2), p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma km_Hn_antidiag (l : ℕ) : (km_Hn l : K⟦X⟧) =
    ∑ p ∈ antidiagonal l, qChoose (X ^ 2 : K⟦X⟧) (p.1 + p.2) p.1 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, km_Hn]
  refine sum_congr rfl fun k hk ↦ ?_
  have := mem_range.1 hk
  rw [show k + (l - k) = l by omega]

/-- The triple family of the proof of Lemma P147 at `κ = 0`. -/
noncomputable def km_G0 (p : (ℕ × ℕ) × ℕ) : K⟦X⟧ :=
  PQ * Pinv p.1.1 * X ^ (2 * (p.2 + p.1.2 + 1) * (p.1.1 + 1)) *
    qChoose (X ^ 2 : K⟦X⟧) (p.2 + p.1.2) p.2

lemma km_summable_G0 : Summable (km_G0 (K := K)) :=
  km_summable km_tendsto3 fun p ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _

/-- **Lemma P147**, first half: `v₀ = A′₀ = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}`. -/
lemma km_v0 : (km_v 0 : K⟦X⟧) = Ap 0 := by
  obtain ⟨T, hT⟩ := km_summable_G0 (K := K)
  -- the sum over `i` first
  have hB : HasSum (fun q : ℕ × ℕ ↦ PQ * (X ^ (2 * ((q.1 + 1) * (q.2 + 1))) *
      Pinv (q.1 + q.2 + 1))) T := by
    refine hT.prod_fiberwise fun q ↦ ?_
    have h := (km_qbin (K := K) q.2 q.1).mul_left (PQ * Pinv q.1 * X ^ (2 * (q.2 + 1) * (q.1 + 1)))
    have hP := poch_mul_Pinv (K := K) q.1
    convert h using 1
    · funext i; rw [km_G0]; ring
    · linear_combination (-(PQ * X ^ (2 * (q.2 + 1) * (q.1 + 1)) * Pinv (q.1 + q.2 + 1))) * hP
  have h1 := hB.unique ((hasSum_double (K := K)).mul_left PQ)
  -- the sum over `m` first
  have hA : HasSum (fun q : ℕ × ℕ ↦ qChoose (X ^ 2 : K⟦X⟧) (q.1 + q.2) q.1 *
      X ^ (2 * (q.1 + q.2 + 1)) * ((X : K⟦X⟧) ^ 2; X ^ 2)_(q.1 + q.2)) T := by
    refine (km_e3.hasSum_iff.2 hT).prod_fiberwise fun q ↦ ?_
    have h := (hasSum_poch_expand (K := K) (q.1 + q.2)).mul_left
      (qChoose (X ^ 2 : K⟦X⟧) (q.1 + q.2) q.1 * X ^ (2 * (q.1 + q.2 + 1)))
    refine h.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, km_e3, Equiv.coe_fn_mk, km_G0]
    ring
  have hA' := hasSum_antidiag hA
  have e : ∀ l : ℕ, ∑ q ∈ antidiagonal l, qChoose (X ^ 2 : K⟦X⟧) (q.1 + q.2) q.1 *
      X ^ (2 * (q.1 + q.2 + 1)) * ((X : K⟦X⟧) ^ 2; X ^ 2)_(q.1 + q.2) =
      ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (0 + l) := by
    intro l
    rw [zero_add, km_Hn_antidiag, mul_sum]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [mem_antidiagonal.1 hq]; ring
  have h2 := (hA'.congr_fun fun l ↦ (e l).symm).unique (km_hasSum_w (K := K) 0)
  rw [km_v, mul_zero, pow_zero, one_mul, ← h2, h1, Ap]

/-- The triple family of the proof of Lemma P147 at `κ = 1` (the pair `i = j = 0` left out). -/
noncomputable def km_G1 (p : (ℕ × ℕ) × ℕ) : K⟦X⟧ :=
  if p.2 + p.1.2 = 0 then 0 else
    PQ * Pinv p.1.1 * X ^ (2 * (p.2 + p.1.2) * (p.1.1 + 1)) *
      qChoose (X ^ 2 : K⟦X⟧) (p.2 + p.1.2) p.2

lemma km_summable_G1 : Summable (km_G1 (K := K)) := by
  refine km_summable km_tendsto3 fun p ↦ ?_
  rw [km_G1]
  split_ifs with h
  · exact dvd_zero _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
      rcases Nat.eq_zero_or_pos (p.2 + p.1.2) with h' | h'
      · omega
      · nlinarith)) _) _

lemma km_tendsto_two : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id

lemma km_cofinite_two : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]; exact km_tendsto_two

/-- `Σ_m (Q)∞·(1/(Q)_{m+1} − 1/(Q)_m) = 1 − (Q)∞`. -/
lemma km_hasSum_Pinv_diff : HasSum (fun m : ℕ ↦ PQ * (Pinv (m + 1) - Pinv m) : ℕ → K⟦X⟧)
    (1 - PQ) := by
  have hs : Summable (fun m : ℕ ↦ PQ * (Pinv (m + 1) - Pinv m) : ℕ → K⟦X⟧) :=
    km_summable km_cofinite_two fun m ↦
      ⟨PQ * Pinv (m + 1), by linear_combination PQ * Pinv_succ (K := K) m⟩
  have ht : Tendsto (fun m : ℕ ↦ PQ * (bInv PQ - Pinv m) : ℕ → K⟦X⟧) atTop (𝓝 0) :=
    km_tendsto km_tendsto_two fun m ↦ by
      rw [sub_zero]; exact dvd_mul_of_dvd_right (X_pow_dvd_bInv_sub_Pinv m) _
  have h := km_hasSum_telescope (fun m : ℕ ↦ PQ * (bInv PQ - Pinv m) : ℕ → K⟦X⟧) _
    (fun m ↦ by ring) hs ht
  convert h using 1
  rw [Pinv_zero]; linear_combination -(PQ_mul_bInv (K := K))

/-- **Lemma P147**, second half: `v₁ = Q·(A′₋₁ + 1)`. -/
lemma km_v1 : (km_v 1 : K⟦X⟧) = X ^ 2 * (Ap (-1) + 1) := by
  obtain ⟨T, hT⟩ := km_summable_G1 (K := K)
  -- the sum over `i` first
  set c : ℕ × ℕ → K⟦X⟧ := fun q ↦ if q.2 = 0 then PQ * (Pinv (q.1 + 1) - Pinv q.1) else
    PQ * (X ^ (2 * q.2 * (q.1 + 1)) * Pinv (q.1 + q.2 + 1)) with hc
  have hB : HasSum c T := by
    refine hT.prod_fiberwise fun q ↦ ?_
    have hP := poch_mul_Pinv (K := K) q.1
    rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
    · have h := ((km_qbin (K := K) 0 q.1).sub (hasSum_ite_eq 0 1)).mul_left (PQ * Pinv q.1)
      simp only [hc, h0, ↓reduceIte]
      convert h using 1
      · funext i
        rw [km_G1, h0]
        rcases Nat.eq_zero_or_pos i with hi | hi
        · simp [hi]
        · simp only [add_zero, show i ≠ 0 by omega, ↓reduceIte, qChoose_self, sub_zero]
          ring
      · linear_combination (-(PQ * Pinv (q.1 + 1))) * hP
    · have h := (km_qbin (K := K) q.2 q.1).mul_left (PQ * Pinv q.1 * X ^ (2 * q.2 * (q.1 + 1)))
      simp only [hc, show q.2 ≠ 0 by omega, ↓reduceIte]
      convert h using 1
      · funext i
        rw [km_G1]
        simp only [show i + q.2 ≠ 0 by omega, ↓reduceIte]
        ring
      · linear_combination (-(PQ * X ^ (2 * q.2 * (q.1 + 1)) * Pinv (q.1 + q.2 + 1))) * hP
  -- then over `m`, then over `j`
  have hR : ∀ B : ℕ, Summable (fun m : ℕ ↦ PQ * (X ^ (2 * (B + 1) * (m + 1)) *
      Pinv (m + (B + 1) + 1)) : ℕ → K⟦X⟧) := fun B ↦
    km_summable (n := fun m ↦ m) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
      fun m ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _
  set r : ℕ → K⟦X⟧ := fun j ↦ if j = 0 then 1 - PQ else
      ∑' m : ℕ, PQ * (X ^ (2 * j * (m + 1)) * Pinv (m + j + 1)) with hr
  have hJ : HasSum r T := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hB).prod_fiberwise fun j ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · simp only [hr, h0, ↓reduceIte]
      refine km_hasSum_Pinv_diff.congr_fun fun m ↦ ?_
      simp [hc]
    · obtain ⟨B, rfl⟩ : ∃ B, j = B + 1 := ⟨j - 1, by omega⟩
      simp only [hr, show B + 1 ≠ 0 by omega, ↓reduceIte]
      refine (hR B).hasSum.congr_fun fun m ↦ ?_
      simp [hc]
  have hJ1 := (hasSum_nat_add_iff' 1).2 hJ
  have hD : HasSum (fun B : ℕ ↦ r (B + 1))
      (PQ * ((∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + -1)) + 1)) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2
      ((MockTheta.BlrRadial.bld_hasSum_double1 (K := K)).mul_left PQ)).prod_fiberwise fun B ↦ ?_
    simp only [hr, show B + 1 ≠ 0 by omega, ↓reduceIte]
    refine (hR B).hasSum.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [show m + (B + 1) + 1 = m + B + 2 by ring]
    ring
  have hT1 := hJ1.unique hD
  simp only [sum_range_one, hr, ↓reduceIte] at hT1
  -- the sum over `m` first
  set g : ℕ × ℕ → K⟦X⟧ := fun q ↦ if q.1 + q.2 = 0 then 0 else
    qChoose (X ^ 2 : K⟦X⟧) (q.1 + q.2) q.1 * X ^ (2 * (q.1 + q.2)) *
      ((X : K⟦X⟧) ^ 2; X ^ 2)_(q.1 + q.2 - 1) with hg
  have hA : HasSum g T := by
    refine (km_e3.hasSum_iff.2 hT).prod_fiberwise fun q ↦ ?_
    rcases Nat.eq_zero_or_pos (q.1 + q.2) with h0 | hpos
    · simp only [hg, h0, ↓reduceIte]
      convert hasSum_zero with m
      simp [km_e3, km_G1, h0]
    · have h := (hasSum_poch_expand (K := K) (q.1 + q.2 - 1)).mul_left
        (qChoose (X ^ 2 : K⟦X⟧) (q.1 + q.2) q.1 * X ^ (2 * (q.1 + q.2)))
      simp only [hg, show q.1 + q.2 ≠ 0 by omega, ↓reduceIte]
      refine h.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, km_e3, Equiv.coe_fn_mk, km_G1,
        show q.1 + q.2 ≠ 0 by omega, ↓reduceIte]
      rw [show q.1 + q.2 - 1 + 1 = q.1 + q.2 by omega]
      ring
  have hA' := (hasSum_nat_add_iff' 1).2 (hasSum_antidiag hA)
  have e : ∀ l : ℕ, ∑ q ∈ antidiagonal (l + 1), g q =
      ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (1 + l) := by
    intro l
    rw [add_comm 1 l, km_Hn_antidiag, mul_sum]
    refine sum_congr rfl fun q hq ↦ ?_
    have hq' := mem_antidiagonal.1 hq
    simp only [hg, hq', show l + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have h2 := (hA'.congr_fun fun l ↦ (e l).symm).unique (km_hasSum_w (K := K) 1)
  simp only [sum_range_one, Finset.Nat.antidiagonal_zero, sum_singleton, hg, add_zero, ↓reduceIte,
    sub_zero] at h2
  rw [km_v, mul_one, ← h2, Ap]
  linear_combination X ^ 2 * hT1

lemma km_two_uK0 (h2 : (2 : K) ≠ 0) : 2 * (uK 0 : K⟦X⟧) = Ap 0 := by
  have h := (theorem103_v96 (K := K) h2).1
  rw [uK, PQ_G0] at *
  linear_combination -h

lemma km_two_uK1 (h2 : (2 : K) ≠ 0) : 2 * (uK 1 : K⟦X⟧) = X ^ 2 * Ap (-1) := by
  have h := (theorem103 (K := K) h2).2
  rw [uK]
  linear_combination -(X ^ 2 : K⟦X⟧) * h

/-- **Lemma P147** (v154): `v₀ = 2u₀` and `v₁ = 2u₋₁ + Q`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`; `v_κ` is `km_v κ`, the lattice values
`u₀ = −P₁`, `u₋₁ = −Q·P₃` are `uK 0`, `uK 1` (from the cone sums `Nminus`). The proof is that of
v154 §3 (Euler, the q-binomial series `km_qbin`, the reindexing), giving `v₀ = A′₀` and
`v₁ = Q·(A′₋₁ + 1)` (`km_v0`, `km_v1`); Lemma P80 of v102 enters as Theorem 103 in the form
`2P₁ = −A′₀`, `2P₃ = −A′₋₁` (`theorem103`, `theorem103_v96`, `PQ_G0`).

[formalises: v154 Lemma P147] -/
theorem lemmaP147 (h2 : (2 : K) ≠ 0) :
    (km_v 0 : K⟦X⟧) = 2 * uK 0 ∧ (km_v 1 : K⟦X⟧) = 2 * uK 1 + X ^ 2 := by
  refine ⟨by rw [km_v0, km_two_uK0 h2], ?_⟩
  rw [km_v1, km_two_uK1 h2]; ring

/-- **Lemma P146** (v154): (i) `u′_{−κ} = v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1)`;
(ii) `v_{κ+2} = Q^{κ+2}·(v_κ + h_κ − 1) + Q·v_{κ+1}`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`; `u′_{−κ} = Q^{κ/2}·CT[½Θ·E·S·H_κ]` is
stated times `2` (`km_U κ = Q^{κ/2}·CT[Θ·E·S·H_κ]`, `S` as `km_S`); `v_κ` is `km_v κ`, with the sum
a `HasSum` in the coefficientwise topology (`km_hasSum_w`); `H_m(1)` is `km_Hn`, `h_κ` is `km_h`.
The proof is that of v154 §3: (F4), Lemma P145 (iii), Euler, and the summation by parts as a
telescoping sum.

[formalises: v154 Lemma P146] -/
theorem lemmaP146 :
    (∀ κ : ℕ, X ^ κ * CT (Θ * (H κ * (E * km_S))) = 2 * (km_v κ : K⟦X⟧) ∧
      HasSum (fun l : ℕ ↦ X ^ (2 * κ) * (((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) *
        km_Hn (κ + l))) (km_v κ)) ∧
    ∀ κ : ℕ, (km_v (κ + 2) : K⟦X⟧) =
      X ^ (2 * (κ + 2)) * (km_v κ + km_h κ - 1) + X ^ 2 * km_v (κ + 1) :=
  ⟨fun κ ↦ ⟨km_P146_i (K := K) κ, (km_hasSum_w (K := K) κ).mul_left _⟩, km_P146_ii⟩

/-- The polynomials `π_κ`: `π₀ = 0`, `π₁ = Q`,
`π_{κ+2} = Q^{κ+2}π_κ + Q·π_{κ+1} + Q^{κ+2}(1 + h_κ)` (v147). -/
noncomputable def km_π : ℕ → K⟦X⟧
  | 0 => 0
  | 1 => X ^ 2
  | κ + 2 => X ^ (2 * (κ + 2)) * km_π κ + X ^ 2 * km_π (κ + 1) + X ^ (2 * (κ + 2)) * (1 + km_h κ)

lemma km_v_eq (h2 : (2 : K) ≠ 0) (κ : ℕ) : (km_v κ : K⟦X⟧) = 2 * uK κ + km_π κ := by
  induction κ using Nat.twoStepInduction with
  | zero => rw [(lemmaP147 h2).1, km_π]; ring
  | one => rw [(lemmaP147 h2).2, km_π]
  | more κ ih0 ih1 =>
    rw [km_P146_ii, ih0, ih1, uK, km_π]; ring

/-- **Theorem 149** (v154): for every `κ ≥ 0`,
`u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)] = 2u_{−κ} + π_κ`.

Scope: in `K[z, z⁻¹][[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`; `½` is `C 2⁻¹`, `S` is `km_S`,
`u_{−κ}` is `uK κ` (the lattice values of `k = 1`: `u₀ = −P₁`, `u₋₁ = −Q·P₃` from the cone sums and
the three-term relation), `π_κ` is `km_π κ`. From Lemma P146 and Lemma P147, as in v154 §4.

[formalises: v154 Theorem 149] -/
theorem theorem149 (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    C (2⁻¹ : K) * (X ^ κ * CT (Θ * (H κ * (E * km_S)))) = 2 * uK κ + (km_π κ : K⟦X⟧) := by
  have h := km_P146_i (K := K) κ
  rw [km_U, km_mom] at h
  rw [h, ← km_v_eq h2, ← mul_assoc, mul_comm (C _), two_mul_C_inv h2, one_mul]

/-- **Corollary 29 (b)** (v154): `2u_{−κ} = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1) − π_κ`; in
particular `−2P₁ = Σ_{i,j≥0} (Q)_{i+j}²·Q^{i+j+1}/((Q)_i(Q)_j)` and
`1 − 2P₃ = Σ_{l≥0} (Q)_l·Q^{l+1}·H_{l+1}(1)`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`; `u_{−κ}` is `uK κ`, `π_κ` is `km_π κ`,
`P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` (`Nminus`); the sums are `HasSum`s in the coefficientwise
topology. From Theorem 149 with Lemma P146 (i).

[formalises: v154 Corollary 29 (b)] -/
theorem corollary29_b (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, HasSum (fun l : ℕ ↦ X ^ (2 * κ) * (((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) *
      km_Hn (κ + l))) (2 * uK κ + km_π κ)) ∧
    HasSum (fun p : ℕ × ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_(p.1 + p.2) ^ 2 * X ^ (2 * (p.1 + p.2 + 1)) *
      (Pinv p.1 * Pinv p.2)) (-2 * Nminus 3 1) ∧
    HasSum (fun l : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (l + 1))
      (1 - 2 * Nminus 1 1) := by
  refine ⟨fun κ ↦ ?_, ?_, ?_⟩
  · rw [← km_v_eq h2]; exact (km_hasSum_w (K := K) κ).mul_left _
  · have hs : Summable (fun p : ℕ × ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_(p.1 + p.2) ^ 2 *
        X ^ (2 * (p.1 + p.2 + 1)) * (Pinv p.1 * Pinv p.2)) :=
      km_summable tendsto_add_cofinite fun p ↦
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
    obtain ⟨S, hS⟩ := hs
    have hA := hasSum_antidiag hS
    have e : ∀ l : ℕ, ∑ p ∈ antidiagonal l, ((X : K⟦X⟧) ^ 2; X ^ 2)_(p.1 + p.2) ^ 2 *
        X ^ (2 * (p.1 + p.2 + 1)) * (Pinv p.1 * Pinv p.2) =
        ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (0 + l) := by
      intro l
      rw [zero_add, km_Hn_antidiag, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      have hp' := mem_antidiagonal.1 hp
      have hq := Pinv_mul_Pinv (K := K) l p.1 (by omega)
      have hP := poch_mul_Pinv (K := K) l
      rw [show l - p.1 = p.2 by omega] at hq
      rw [hp']
      linear_combination ((X : K⟦X⟧) ^ 2; X ^ 2)_l ^ 2 * X ^ (2 * (l + 1)) * hq +
        ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * qChoose (X ^ 2 : K⟦X⟧) l p.1 * hP
    have h0 := (hA.congr_fun fun l ↦ (e l).symm).unique (km_hasSum_w (K := K) 0)
    have h3 := km_v_eq (K := K) h2 0
    rw [km_v, mul_zero, pow_zero, one_mul] at h3
    convert hS using 1
    rw [h0, h3]
    simp only [uK, km_π]
    ring
  · have h := km_hasSum_w (K := K) 1
    have e := km_v_eq h2 1
    rw [km_v, uK, km_π] at e
    have e2 : km_w 1 = (1 - 2 * Nminus 1 1 : K⟦X⟧) :=
      mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (by linear_combination e)
    rw [← e2]
    exact h.congr_fun fun l ↦ by rw [add_comm 1 l]

end MockTheta.KM
