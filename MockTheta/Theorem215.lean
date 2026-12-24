module

public import MockTheta.LatticeA
public import MockTheta.LemmaP135
public import MockTheta.LemmaP136
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# Theorem 215 of v205: the homogeneous solutions in closed form

`h_κ = s^κ·CT[Θ·E·H_κ·ϑ]` with `ϑ(z) = Σ_n Q^{n²/2}zⁿ`, and
`h_κ = 2(Q²; Q²)∞·Q^κ·(−1; Q)_κ·(−Q^{κ+1}; Q²)∞`.

Lemma P226 is used at `t = s` and `β = −Q^j` only (`lemmaP226`): with
`c_{j,κ} = Σ_k Q^{jk + k(k−1)/2 + k}(−Q^j; Q)_{κ+k}/(Q)_k` (`cj`), the sums
`g′_j = Σ_κ c_{j,κ}s^κH_κ/(Q)_κ` satisfy `g′_j = (1 + Q^j sz)(1 + Q^j s/z)·g′_{j+1}` (the five-term
identity of v205 at `β = −Q^j`, `Tc_step`), as do the products
`g_j = (−Q^j sz; Q)∞(−Q^j s/z; Q)∞·E`; both tend to `E` (`≡ E mod s^{2j}`), so `g_0 = g′_0`. This
replaces the q-difference equation in a formal `β`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The sums `c_{j,κ}` -/

/-- `(−Q^j; Q)_n`. -/
noncomputable def pj (j n : ℕ) : K⟦X⟧ := ((-(X ^ (2 * j)) : K⟦X⟧); X ^ 2)_n

lemma pj_zero (j : ℕ) : (pj j 0 : K⟦X⟧) = 1 := by simp [pj]

lemma pj_succ_left (j n : ℕ) : (pj j (n + 1) : K⟦X⟧) = (1 + X ^ (2 * j)) * pj (j + 1) n := by
  rw [pj, pj, qPochhammer_succ, sub_neg_eq_add, neg_mul, ← pow_add,
    show 2 * j + 2 = 2 * (j + 1) by ring]

lemma pj_succ_right (j n : ℕ) :
    (pj j (n + 1) : K⟦X⟧) = pj j n * (1 + X ^ (2 * (j + n))) := by
  rw [pj, pj, qPochhammer_succ', neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
  ring_nf

/-- `Q^{jk + k(k−1)/2 + k}·(−Q^j; Q)_{κ+k}/(Q)_k`. -/
noncomputable def Tc (j κ k : ℕ) : K⟦X⟧ :=
  X ^ (2 * j * k) * X ^ (2 * k.choose 2) * X ^ (2 * k) * pj j (κ + k) * Pinv k

lemma X_pow_dvd_Tc (j κ k : ℕ) : (X : K⟦X⟧) ^ k ∣ Tc j κ k :=
  ⟨X ^ (2 * j * k) * X ^ (2 * k.choose 2) * X ^ k * pj j (κ + k) * Pinv k, by
    rw [Tc, show 2 * k = k + k by ring, pow_add]; ring⟩

lemma summable_Tc (j κ : ℕ) : Summable (Tc (K := K) j κ) := summable_of_dvd (X_pow_dvd_Tc j κ)

/-- `c_{j,κ} = Σ_k Q^{jk + k(k−1)/2 + k}(−Q^j; Q)_{κ+k}/(Q)_k`, the value of `s^{−κ}c_κ(β)` of
v205 at `β = −Q^j`, `t = s`. -/
noncomputable def cj (j κ : ℕ) : K⟦X⟧ := ∑' k, Tc j κ k

lemma Tc_zero (j κ : ℕ) : (Tc j κ 0 : K⟦X⟧) = pj j κ := by simp [Tc, Pinv]

/-- The five-term identity of v205 at `β = −Q^j`, for `k = 0`. -/
lemma Tc_zero_step (j κ : ℕ) : (Tc j κ 0 : K⟦X⟧) =
    Tc (j + 1) κ 0 + X ^ (2 * j) * (1 - X ^ (2 * κ)) * Tc (j + 1) (κ - 1) 0 := by
  rw [Tc_zero, Tc_zero, Tc_zero]
  rcases κ with _ | m
  · simp [pj_zero]
  · rw [pj_succ_left, pj_succ_right, Nat.add_sub_cancel]
    ring

/-- The five-term identity of v205 at `β = −Q^j`, for `k + 1`. -/
lemma Tc_step (j κ k : ℕ) : (Tc j κ (k + 1) : K⟦X⟧) = Tc (j + 1) κ (k + 1) +
    X ^ (4 * j + 2) * Tc (j + 1) κ k +
    X ^ (2 * j) * (1 - X ^ (2 * κ)) * Tc (j + 1) (κ - 1) (k + 1) +
    X ^ (2 * j + 2) * Tc (j + 1) (κ + 1) k := by
  have hP := Pinv_succ (K := K) k
  simp only [Tc, Nat.choose_succ_succ', Nat.choose_one_right]
  rcases κ with _ | m
  · rw [show 0 + (k + 1) = k + 1 by ring, show 0 + 1 + k = k + 1 by ring, pj_succ_left,
      pj_succ_right (j + 1) k, zero_add]
    rw [← hP]
    ring
  · rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by ring, show m + 1 - 1 + (k + 1) = m + 1 + k by
      omega, show m + 1 + 1 + k = (m + 1 + k) + 1 by ring, pj_succ_left,
      pj_succ_right (j + 1) (m + 1 + k)]
    rw [← hP]
    ring

lemma hasSum_Tc_succ (j κ : ℕ) :
    HasSum (fun k ↦ (Tc j κ (k + 1) : K⟦X⟧)) (cj j κ - Tc j κ 0) := by
  have h := (summable_Tc (K := K) j κ).hasSum
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [cj] using h

/-- `c_{j,κ} = (1 + Q^{2j+1})c_{j+1,κ} + Q^j(1 − Q^κ)c_{j+1,κ−1} + Q^{j+1}c_{j+1,κ+1}`. -/
lemma cj_rec (j κ : ℕ) : (cj j κ : K⟦X⟧) = (1 + X ^ (4 * j + 2)) * cj (j + 1) κ +
    X ^ (2 * j) * (1 - X ^ (2 * κ)) * cj (j + 1) (κ - 1) +
    X ^ (2 * j + 2) * cj (j + 1) (κ + 1) := by
  have h := (((hasSum_Tc_succ (K := K) (j + 1) κ).add
    ((summable_Tc (K := K) (j + 1) κ).hasSum.mul_left (X ^ (4 * j + 2)))).add
    ((hasSum_Tc_succ (K := K) (j + 1) (κ - 1)).mul_left (X ^ (2 * j) * (1 - X ^ (2 * κ))))).add
    ((summable_Tc (K := K) (j + 1) (κ + 1)).hasSum.mul_left (X ^ (2 * j + 2)))
  have h' : HasSum (fun k ↦ (Tc j κ (k + 1) : K⟦X⟧)) ((cj (j + 1) κ - Tc (j + 1) κ 0) +
      X ^ (4 * j + 2) * cj (j + 1) κ + X ^ (2 * j) * (1 - X ^ (2 * κ)) *
      (cj (j + 1) (κ - 1) - Tc (j + 1) (κ - 1) 0) + X ^ (2 * j + 2) * cj (j + 1) (κ + 1)) := by
    convert h using 1
    · funext k
      rw [Tc_step]
    · rfl
  have e := (hasSum_Tc_succ (K := K) j κ).unique h'
  have e0 := Tc_zero_step (K := K) j κ
  linear_combination e + e0

/-- `c_{j,κ} ≡ 1 mod Q^j`. -/
lemma X_pow_dvd_cj_sub (j κ : ℕ) : (X : K⟦X⟧) ^ (2 * j) ∣ cj j κ - 1 := by
  have hp : ∀ n, (X : K⟦X⟧) ^ (2 * j) ∣ pj j n - 1 := by
    intro n
    induction n with
    | zero => simp [pj_zero]
    | succ n ih =>
      rw [pj_succ_right]
      obtain ⟨c, hc⟩ := ih
      exact ⟨c * (1 + X ^ (2 * (j + n))) + X ^ (2 * n), by
        rw [show pj j n = 1 + X ^ (2 * j) * c by rw [← hc]; ring,
          show 2 * (j + n) = 2 * j + 2 * n by ring, pow_add]; ring⟩
  have hs : (X : K⟦X⟧) ^ (2 * j) ∣ cj j κ - Tc j κ 0 :=
    X_pow_dvd_of_hasSum (hasSum_Tc_succ j κ) fun k ↦
      (((((pow_dvd_pow (X : K⟦X⟧) (show 2 * j ≤ 2 * j * (k + 1) by nlinarith)).mul_right
        _).mul_right _).mul_right _).mul_right _)
  rw [show (cj j κ : K⟦X⟧) - 1 = (cj j κ - Tc j κ 0) + (Tc j κ 0 - 1) by ring]
  rw [Tc_zero] at hs ⊢
  exact dvd_add hs (hp κ)

/-! ## The series `g′_j = Σ_κ c_{j,κ}s^κH_κ/(Q)_κ` -/

lemma X_pow_dvd_of_hasSum_ZR {ι' : Type*} {f : ι' → ZR K} {S : ZR K} {m : ℕ} (hf : HasSum f S)
    (h : ∀ i, (X : ZR K) ^ m ∣ f i) : (X : ZR K) ^ m ∣ S := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  obtain ⟨t, ht⟩ :=
    ((PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ S).mp hf d).exists
  rw [← ht, map_sum]
  exact sum_eq_zero fun i _ ↦ (X_pow_dvd_iff.mp (h i)) d hd

lemma eq_zero_of_X_pow_dvd_ZR {f : ZR K} (h : ∀ n, (X : ZR K) ^ n ∣ f) : f = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_zero]
  exact (PowerSeries.X_pow_dvd_iff.mp (h (n + 1))) n (by omega)

/-- `c_{j,κ}s^κH_κ/(Q)_κ`. -/
noncomputable def gTm (j κ : ℕ) : ZR K := ι (Pinv κ * cj j κ * X ^ κ) * H κ

lemma summable_gTm (j : ℕ) : Summable (gTm (K := K) j) := by
  have := PowerSeries.DiscreteTopology.summable_mul_pow
    (f := fun κ ↦ (ι (Pinv κ * cj j κ) * H κ : ZR K)) (q := X)
  convert this using 1
  funext κ
  rw [gTm, map_mul, map_pow, ι_X]; ring

/-- `g′_j`; `g′_0` is the right side of Lemma P226 at `β = −1`, `t = s`. -/
noncomputable def gp (j : ℕ) : ZR K := ∑' κ, gTm j κ

/-- `c_{j,κ}s^κH_{κ+1}/(Q)_κ`. -/
noncomputable def aS (j κ : ℕ) : ZR K := ι (Pinv κ * cj (j + 1) κ * X ^ κ) * H (κ + 1)

/-- `c_{j+1,κ+1}s^{κ+1}H_κ/(Q)_κ`. -/
noncomputable def bT (j κ : ℕ) : ZR K := ι (Pinv κ * cj (j + 1) (κ + 1) * X ^ (κ + 1)) * H κ

lemma summable_aS (j : ℕ) : Summable (aS (K := K) j) := by
  have := PowerSeries.DiscreteTopology.summable_mul_pow
    (f := fun κ ↦ (ι (Pinv κ * cj (j + 1) κ) * H (κ + 1) : ZR K)) (q := X)
  convert this using 1
  funext κ
  rw [aS, map_mul, map_pow, ι_X]; ring

lemma zeta_gTm (j κ : ℕ) : (z 1 + z (-1) : ZR K) * gTm (j + 1) κ =
    aS j κ + (if κ = 0 then 0 else bT j (κ - 1)) := by
  rcases κ with _ | m
  · simp only [gTm, aS, ↓reduceIte, add_zero, H_zero, zero_add, H_one]; ring
  · rw [show (if m + 1 = 0 then (0 : ZR K) else bT j (m + 1 - 1)) = bT j m by simp, gTm, aS, bT,
      mul_left_comm, H_rec, mul_add,
      ← mul_assoc (ι _) (ι _), ← map_mul, ← Pinv_succ m]
    ring_nf

lemma gTm_step (j κ : ℕ) : (gTm j κ : ZR K) = ι (1 + X ^ (4 * j + 2)) * gTm (j + 1) κ +
    ι (X ^ (2 * j + 1)) * (if κ = 0 then 0 else aS j (κ - 1)) + ι (X ^ (2 * j + 1)) * bT j κ := by
  rcases κ with _ | m
  · have key : (Pinv 0 * cj j 0 * X ^ 0 : K⟦X⟧) = (1 + X ^ (4 * j + 2)) *
        (Pinv 0 * cj (j + 1) 0 * X ^ 0) + X ^ (2 * j + 1) * (Pinv 0 * cj (j + 1) 1 * X ^ 1) := by
      rw [cj_rec j 0]; ring
    rw [gTm, gTm, bT, key, show (if 0 = 0 then (0 : ZR K) else aS j (0 - 1)) = 0 by simp]
    simp only [map_add, map_mul, mul_zero, add_zero]
    ring
  · have key : (Pinv (m + 1) * cj j (m + 1) * X ^ (m + 1) : K⟦X⟧) = (1 + X ^ (4 * j + 2)) *
        (Pinv (m + 1) * cj (j + 1) (m + 1) * X ^ (m + 1)) +
        X ^ (2 * j + 1) * (Pinv m * cj (j + 1) m * X ^ m) +
        X ^ (2 * j + 1) * (Pinv (m + 1) * cj (j + 1) (m + 1 + 1) * X ^ (m + 1 + 1)) := by
      rw [cj_rec j (m + 1), Nat.add_sub_cancel, ← Pinv_succ m]; ring
    rw [gTm, gTm, bT, key, show (if m + 1 = 0 then (0 : ZR K) else aS j (m + 1 - 1)) = aS j m by
      simp, aS]
    simp only [map_add, map_mul]
    ring

/-- `g′_j = (1 + Q^j sz)(1 + Q^j s/z)·g′_{j+1}`. -/
lemma gp_rec (j : ℕ) : (gp j : ZR K) =
    (1 + ι (X ^ (2 * j + 1)) * (z 1 + z (-1)) + ι (X ^ (4 * j + 2))) * gp (j + 1) := by
  set ζ : ZR K := z 1 + z (-1)
  have hw : HasSum (gTm (K := K) (j + 1)) (gp (j + 1)) := (summable_gTm (j + 1)).hasSum
  have ha : HasSum (aS (K := K) j) (∑' κ, aS j κ) := (summable_aS j).hasSum
  have hbS : HasSum (fun κ ↦ if κ = 0 then (0 : ZR K) else bT j (κ - 1))
      (ζ * gp (j + 1) - ∑' κ, aS j κ) := by
    convert (hw.mul_left ζ).sub ha using 1
    funext κ
    rw [zeta_gTm]; ring
  have hb : HasSum (bT (K := K) j) (ζ * gp (j + 1) - ∑' κ, aS j κ) := by
    rw [← hasSum_nat_add_iff' 1] at hbS
    simpa using hbS
  have haT : HasSum (fun κ ↦ if κ = 0 then (0 : ZR K) else aS j (κ - 1)) (∑' κ, aS j κ) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using ha
  have h := ((hw.mul_left (ι (1 + X ^ (4 * j + 2)))).add
    (haT.mul_left (ι (X ^ (2 * j + 1))))).add (hb.mul_left (ι (X ^ (2 * j + 1))))
  have h' : HasSum (gTm (K := K) j) (ι (1 + X ^ (4 * j + 2)) * gp (j + 1) +
      ι (X ^ (2 * j + 1)) * ∑' κ, aS j κ +
      ι (X ^ (2 * j + 1)) * (ζ * gp (j + 1) - ∑' κ, aS j κ)) := by
    convert h using 1
    funext κ
    rw [gTm_step]
  change ∑' κ, gTm j κ = _
  rw [h'.tsum_eq, map_add, map_one]
  ring

/-- `g′_j ≡ E mod s^{2j}`. -/
lemma X_pow_dvd_gp_sub (j : ℕ) : (X : ZR K) ^ (2 * j) ∣ gp j - E := by
  have h := (summable_gTm (K := K) j).hasSum.sub hasSum_E
  refine X_pow_dvd_of_hasSum_ZR h fun κ ↦ ?_
  obtain ⟨c, hc⟩ := X_pow_dvd_cj_sub (K := K) j κ
  refine ⟨ι (Pinv κ * c * X ^ κ) * H κ, ?_⟩
  rw [gTm, show (Pinv κ * cj j κ * X ^ κ : K⟦X⟧) = Pinv κ * X ^ κ + Pinv κ * (cj j κ - 1) * X ^ κ
    by ring, hc]
  simp only [map_add, map_mul, map_pow, ι_X]
  ring

/-! ## The products `g_j` and Lemma P226 at `β = −Q^j` -/

/-- `g_j = (−Q^j sz; Q)∞(−Q^j s/z; Q)∞·E(z)`. -/
noncomputable def gq (j : ℕ) : ZR K :=
  ((-(X ^ (2 * j) * X * z 1) : ZR K); Q)_∞ * ((-(X ^ (2 * j) * X * z (-1)) : ZR K); Q)_∞ * E

lemma gq_rec (j : ℕ) : (gq j : ZR K) =
    (1 + ι (X ^ (2 * j + 1)) * (z 1 + z (-1)) + ι (X ^ (4 * j + 2))) * gq (j + 1) := by
  have e : ∀ e : ℤ, ((-(X ^ (2 * j) * X * z e) : ZR K); Q)_∞ =
      (1 + X ^ (2 * j + 1) * z e) * ((-(X ^ (2 * (j + 1)) * X * z e) : ZR K); Q)_∞ := fun e ↦ by
    rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf isTopNil_Q, Q]
    congr 1
    · ring
    · congr 1; ring
  have hz : (z 1 * z (-1) : ZR K) = 1 := by rw [← z_add]; simp [z_zero]
  rw [gq, gq, e 1, e (-1)]
  simp only [map_pow, ι_X]
  linear_combination (X ^ (4 * j + 2) * ((-(X ^ (2 * (j + 1)) * X * z 1) : ZR K); Q)_∞ *
    ((-(X ^ (2 * (j + 1)) * X * z (-1)) : ZR K); Q)_∞ * E) * hz

lemma X_pow_dvd_poch_sub (m : ℕ) (c : ZR K) :
    (X : ZR K) ^ m ∣ (((-(X ^ m * c)) : ZR K); Q)_∞ - 1 := by
  have h := hasSum_qPochhammerInf (-(X ^ m * c) : ZR K) isTopNil_Q
  rw [← hasSum_nat_add_iff' 1, sum_range_one, neg_neg] at h
  have h0 : qPochhammerInfInner (X ^ m * c : ZR K) Q 0 = 1 := by simp [qPochhammerInfInner]
  rw [h0] at h
  refine X_pow_dvd_of_hasSum_ZR h fun k ↦ ⟨bInv ((Q : ZR K); Q)_(k + 1) *
    ((X ^ m * c) ^ k * c * Q ^ (k + 1).choose 2), ?_⟩
  rw [qPochhammerInfInner]; ring

/-- `g_j ≡ E mod s^{2j}`. -/
lemma X_pow_dvd_gq_sub (j : ℕ) : (X : ZR K) ^ (2 * j) ∣ gq j - E := by
  obtain ⟨a, ha⟩ := X_pow_dvd_poch_sub (2 * j) (X * z 1 : ZR K)
  obtain ⟨b, hb⟩ := X_pow_dvd_poch_sub (2 * j) (X * z (-1) : ZR K)
  rw [gq, show (X ^ (2 * j) * X * z 1 : ZR K) = X ^ (2 * j) * (X * z 1) by ring,
    show (X ^ (2 * j) * X * z (-1) : ZR K) = X ^ (2 * j) * (X * z (-1)) by ring,
    show (((-(X ^ (2 * j) * (X * z 1))) : ZR K); Q)_∞ = 1 + X ^ (2 * j) * a by rw [← ha]; ring,
    show (((-(X ^ (2 * j) * (X * z (-1)))) : ZR K); Q)_∞ = 1 + X ^ (2 * j) * b by rw [← hb]; ring]
  exact ⟨(a * (1 + X ^ (2 * j) * b) + b) * E, by ring⟩

/-- **Lemma P226** (v205) at `t = s`, `β = −Q^j`:
`(−Q^j sz; Q)∞(−Q^j s/z; Q)∞·E(z) = Σ_κ c_{j,κ}s^κH_κ(z)/(Q)_κ`,
`c_{j,κ} = Σ_k Q^{jk + k(k−1)/2 + k}(−Q^j; Q)_{κ+k}/(Q)_k`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` any field; only `t = s` and `β = −Q^j`, `j ≥ 0` (the case
`β = −1` is `j = 0`, the one Theorem 215 uses), not formal `β` and `t`. The proof is not the
q-difference equation in `β`: both sides satisfy `g_j = (1 + Q^j sz)(1 + Q^j s/z)·g_{j+1}`
(for the right side by the five-term identity of v205 at `β = −Q^j`, `Tc_step`, and the
recurrence of `H_κ`) and both are `≡ E mod s^{2j}`, so they agree.

[formalises: v205 Lemma P226 (β = −Q^j, t = s)] -/
theorem lemmaP226 (j : ℕ) : HasSum (gTm (K := K) j)
    (((-(X ^ (2 * j) * X * z 1) : ZR K); Q)_∞ * ((-(X ^ (2 * j) * X * z (-1)) : ZR K); Q)_∞ *
      E) := by
  set D : ℕ → ZR K := fun j ↦ gq j - gp j with hD
  have hrec : ∀ j, D j =
      (1 + ι (X ^ (2 * j + 1)) * (z 1 + z (-1)) + ι (X ^ (4 * j + 2))) * D (j + 1) := fun j ↦ by
    simp only [hD]; rw [gq_rec, gp_rec]; ring
  have hdvd : ∀ j, (X : ZR K) ^ (2 * j) ∣ D j := fun j ↦ by
    have := dvd_sub (X_pow_dvd_gq_sub (K := K) j) (X_pow_dvd_gp_sub j)
    simp only [hD]
    convert this using 1
    ring
  have hU : ∀ m, ∃ U, D j = U * D (j + m) := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨U, hU⟩ := ih
      exact ⟨U * (1 + ι (X ^ (2 * (j + m) + 1)) * (z 1 + z (-1)) + ι (X ^ (4 * (j + m) + 2))),
        by rw [hU, hrec (j + m), ← add_assoc]; ring⟩
  have h0 : D j = 0 := eq_zero_of_X_pow_dvd_ZR fun n ↦ by
    obtain ⟨U, hU⟩ := hU n
    rw [hU]
    exact (pow_dvd_pow X (by omega : n ≤ 2 * (j + n))).trans ((hdvd (j + n)).mul_left U)
  have h := (summable_gTm (K := K) j).hasSum
  rwa [← gp, ← sub_eq_zero.mp h0] at h

/-! ## Lebesgue's identity -/

lemma isTN2 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 2).mpr (by norm_num)

lemma isTN4 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 4) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 4).mpr (by norm_num)

lemma bInv_poch_X4 (n : ℕ) : bInv ((X ^ 4 : K⟦X⟧); X ^ 4)_n = P2 n :=
  bInv_eq_of_mul_eq_one (poch_mul_P2 n)

lemma poch_mul_negP (a q : K⟦X⟧) (n : ℕ) : (a; q)_n * (-a; q)_n = (a ^ 2; q ^ 2)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ← ih]; ring

lemma pochInf_mul_neg (a : K⟦X⟧) :
    (a; X ^ 2)_∞ * (-a; X ^ 2)_∞ = (a ^ 2; X ^ 4)_∞ := by
  refine tendsto_nhds_unique ((tendsto_qPochhammer_qPochhammerInf isTN2).mul
    (tendsto_qPochhammer_qPochhammerInf isTN2)) ?_
  simp_rw [poch_mul_negP, ← pow_mul]
  exact tendsto_qPochhammer_qPochhammerInf isTN4

/-- `Pinv i·(−Q^{i+1}; Q)∞ = (−Q; Q)∞/(Q²; Q²)_i`. -/
lemma Pinv_mul_negPoch (i : ℕ) : (Pinv i * ((-(X ^ 2 * X ^ (2 * i)) : K⟦X⟧); X ^ 2)_∞ : K⟦X⟧) =
    P2 i * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ := by
  have hsplit := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (-(X ^ 2) : K⟦X⟧))
    i isTN2
  have hfin : ((X ^ 2 : K⟦X⟧); X ^ 2)_i * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_i =
      ((X ^ 4 : K⟦X⟧); X ^ 4)_i := by
    rw [poch_mul_negP, ← pow_mul]
  have a := poch_mul_Pinv (K := K) i
  have b := poch_mul_P2 (K := K) i
  rw [hsplit, show (-(X ^ 2) * (X ^ 2) ^ i : K⟦X⟧) = -(X ^ 2 * X ^ (2 * i)) by ring]
  linear_combination (-(Pinv i * ((-(X ^ 2 * X ^ (2 * i)) : K⟦X⟧); X ^ 2)_∞)) * b -
    (P2 i * Pinv i * ((-(X ^ 2 * X ^ (2 * i)) : K⟦X⟧); X ^ 2)_∞) * hfin +
    (P2 i * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_i * ((-(X ^ 2 * X ^ (2 * i)) : K⟦X⟧); X ^ 2)_∞) * a

/-- Lebesgue's identity `Σ_k Q^{k(k+1)/2}(a; Q)_k/(Q)_k = (aQ; Q²)∞(−Q; Q)∞`, with
`Q^{k(k+1)/2} = s^{2·C(k, 2) + 2k}`. -/
theorem hasSum_lebesgue (a : K⟦X⟧) : HasSum (fun k : ℕ ↦
    X ^ (2 * k.choose 2) * X ^ (2 * k) * (a; X ^ 2)_k * Pinv k)
    ((a * X ^ 2; X ^ 4)_∞ * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞) := by
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ (2 * (p.1 + p.2).choose 2) * X ^ (2 * (p.1 + p.2)) *
    ((-a) ^ p.1 * X ^ (2 * p.1.choose 2)) * Pinv p.1 * Pinv p.2 with hF
  have hsum : Summable F := summable_of_dvd' tendsto_add_cofinite fun p ↦
    ((((pow_dvd_pow (X : K⟦X⟧) (by omega : p.1 + p.2 ≤ 2 * (p.1 + p.2))).mul_left _).mul_right
      _).mul_right _).mul_right _
  -- the fibres over `i`: Euler with `x = Q^{i+1}`
  have hfib : ∀ i : ℕ, HasSum (fun m ↦ F (i, m)) ((-a) ^ i * X ^ (2 * i + 4 * i.choose 2) *
      (P2 i * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞)) := by
    intro i
    have h := (hasSum_qPochhammerInf (-(X ^ 2 * X ^ (2 * i)) : K⟦X⟧) isTN2).mul_left
      ((-a) ^ i * X ^ (2 * i + 4 * i.choose 2) * Pinv i)
    rw [mul_assoc _ (Pinv i), Pinv_mul_negPoch] at h
    convert h using 1
    funext m
    rw [hF, qPochhammerInfInner, bInv_poch_X, neg_neg]
    simp only
    rw [choose_two_add]
    ring
  -- the sum over `i`: Euler in base `Q²` with `x = aQ`
  have hout : HasSum (fun i : ℕ ↦ (-a) ^ i * X ^ (2 * i + 4 * i.choose 2) *
      (P2 i * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞))
      ((a * X ^ 2; X ^ 4)_∞ * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞) := by
    have h := (hasSum_qPochhammerInf (a * X ^ 2 : K⟦X⟧) isTN4).mul_right
      (((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞)
    convert h using 1
    funext i
    rw [qPochhammerInfInner, bInv_poch_X4]
    ring
  have htot := (hsum.hasSum.prod_fiberwise hfib).unique hout
  have h := hasSum_antidiag (htot ▸ hsum.hasSum)
  convert h using 1
  funext k
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i m ↦ F (i, m)), qPochhammer_eq_sum_qChoose,
    mul_sum, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := by simp at hi; omega
  rw [hF]
  simp only
  simp only [Nat.add_sub_cancel' hik]
  linear_combination (-(X ^ (2 * k.choose 2) * X ^ (2 * k) * ((-a) ^ i * X ^ (2 * i.choose 2)))) *
    Pinv_mul_Pinv (K := K) k i hik

/-! ## Theorem 215 -/

/-- `ϑ(z) = Σ_{n∈ℤ} Q^{n²/2}zⁿ`. -/
noncomputable def thU : ZR K := ∑' n : ℤ, ι (X ^ (n.natAbs ^ 2)) * z n

/-- The Jacobi triple product `ϑ(z) = (Q)∞(−sz; Q)∞(−s/z; Q)∞`. -/
theorem hasSum_thU : HasSum (fun n : ℤ ↦ (ι (X ^ (n.natAbs ^ 2)) * z n : ZR K))
    ((Q; Q)_∞ * ((-(X * z 1) : ZR K); Q)_∞ * ((-(X * z (-1)) : ZR K); Q)_∞) := by
  have hab : (X * z 1 : ZR K) * (X * z (-1)) = Q := by
    rw [Q, mul_mul_mul_comm, ← z_add, show (1 : ℤ) + -1 = 0 by norm_num, z_zero, mul_one, sq]
  have h := jacobi_triple_product_hasSum isTopNil_Q hab
  convert h using 1
  funext n
  have key : ∀ (m : ℕ) (e : ℤ), (X * z e : ZR K) ^ m * Q ^ m.choose 2 =
      X ^ (m ^ 2) * z (m * e) := by
    intro m e
    rw [mul_pow, z_pow, Q, ← pow_mul, ← MockTheta.RS.add_two_choose m, pow_add]
    ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [abPow_nat, Int.natAbs_natCast, key, mul_one, map_pow, ι_X]
  · rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, key, map_pow, ι_X]
    congr 2; ring

/-- `h_κ = s^κ·CT[Θ·E·H_κ·ϑ]` (v203, v205). -/
noncomputable def hh (κ : ℕ) : K⟦X⟧ := X ^ κ * CT (Θ * (E * (H κ * thU)))

lemma ι_PQ : ι (PQ : K⟦X⟧) = ((Q : ZR K); Q)_∞ := by
  rw [PQ, map_qPochhammerInf (ι (K := K)) PowerSeries.DiscreteTopology.continuous_map _ isTN2,
    map_pow, ι_X, ← Q]

/-- Orthogonality (O) applied to the terms of `g′_0`. -/
lemma CT_Θ_H_gTm (κ m : ℕ) :
    CT (Θ * (H κ * gTm 0 m)) = if m = κ then 2 * X ^ κ * cj 0 κ else (0 : K⟦X⟧) := by
  rw [gTm, MockTheta.RS.CT_Θ_H_ι_mul]
  split_ifs with h
  · subst h
    have := poch_mul_Pinv (K := K) m
    rw [MockTheta.RS.CT_Θ_H_sq]
    linear_combination (2 * X ^ m * cj 0 m) * this
  · rcases lt_or_gt_of_ne h with h | h
    · rw [MockTheta.RS.CT_Θ_H_H_lt κ m h, mul_zero]
    · rw [mul_comm (H κ), MockTheta.RS.CT_Θ_H_H_lt m κ h, mul_zero]

lemma hh_eq_cj (κ : ℕ) : (hh κ : K⟦X⟧) = 2 * X ^ (2 * κ) * PQ * cj 0 κ := by
  have hF := lemmaP226 (K := K) 0
  simp only [mul_zero, pow_zero, one_mul] at hF
  have h := hasSum_CT ((hF.mul_left (H κ)).mul_left Θ)
  have hs : HasSum (fun m ↦ CT (Θ * (H κ * gTm 0 m))) (2 * X ^ κ * cj 0 κ : K⟦X⟧) := by
    convert hasSum_ite_eq κ (2 * X ^ κ * cj 0 κ : K⟦X⟧) using 1
    funext m
    exact CT_Θ_H_gTm κ m
  have e := h.unique hs
  rw [hh, thU, hasSum_thU.tsum_eq, ← ι_PQ,
    show (Θ * (E * (H κ * (ι PQ * ((-(X * z 1) : ZR K); Q)_∞ * ((-(X * z (-1)) : ZR K); Q)_∞)))) =
      ι (PQ : K⟦X⟧) * (Θ * (H κ * (((-(X * z 1) : ZR K); Q)_∞ * ((-(X * z (-1)) : ZR K); Q)_∞ *
        E))) by ring, CT_ι_mul, e]
  ring

/-- `c_{0,κ} = (−1; Q)_κ·(−Q^{κ+1}; Q²)∞·(−Q; Q)∞` (Lebesgue with `a = −Q^κ`). -/
lemma cj_zero_eq (κ : ℕ) : (cj 0 κ : K⟦X⟧) = ((-1 : K⟦X⟧); X ^ 2)_κ *
    ((-(X ^ (2 * κ + 2)) : K⟦X⟧); X ^ 4)_∞ * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ := by
  have h := (hasSum_lebesgue (K := K) (-(X ^ (2 * κ)))).mul_left (((-1 : K⟦X⟧); X ^ 2)_κ)
  have h' : HasSum (Tc (K := K) 0 κ) (((-1 : K⟦X⟧); X ^ 2)_κ *
      ((-(X ^ (2 * κ)) * X ^ 2 : K⟦X⟧); X ^ 4)_∞ * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞) := by
    convert h using 1
    · funext k
      rw [Tc, pj, qPochhammer_add', mul_zero, pow_zero, neg_one_mul, ← pow_mul]
      ring
    · ring
  rw [cj, h'.tsum_eq, show (-(X ^ (2 * κ)) * X ^ 2 : K⟦X⟧) = -(X ^ (2 * κ + 2)) by ring]

/-- **Theorem 215** (v205): `h_κ = 2·(Q²; Q²)∞·Q^κ·(−1; Q)_κ·(−Q^{κ+1}; Q²)∞` for every `κ ≥ 0`.

Scope: in `K[[s]]`, `Q = s²`, `K` a field; `h_κ = s^κ·CT[Θ·E·H_κ·ϑ]` (`hh`, the constant term in
`K[z, z⁻¹][[s]]`), `ϑ = Σ_n s^{n²}zⁿ` (`thU`). The proof of v205 with Lemma P226 at `β = −1`,
`t = s` (`lemmaP226`, proved by its values at `β = −Q^j`), the orthogonality (O)
(`CT_Θ_H_H_lt`, `CT_Θ_H_sq`, Lemma P135 (ii) of v151) and Lebesgue's identity
(`hasSum_lebesgue`, the proof of v205). Unlike Lemma P135 (ii), no `2 ≠ 0` is needed.

[formalises: v205 Theorem 215 (closed form)] -/
theorem theorem215 (κ : ℕ) : (hh κ : K⟦X⟧) = 2 * ((X ^ 4 : K⟦X⟧); X ^ 4)_∞ * X ^ (2 * κ) *
    ((-1 : K⟦X⟧); X ^ 2)_κ * ((-(X ^ (2 * κ + 2)) : K⟦X⟧); X ^ 4)_∞ := by
  have hP := pochInf_mul_neg (K := K) (X ^ 2)
  rw [← pow_mul] at hP
  rw [hh_eq_cj, cj_zero_eq, PQ, ← hP]
  ring

/-- **Observation M81** (v203), from Theorem 215: `h_{κ+2} = (Q² + Q^{κ+2})·h_κ`.

Scope: as Theorem 215.

[formalises: v203 Observation M81] -/
theorem observationM81 (κ : ℕ) : (hh (κ + 2) : K⟦X⟧) = (X ^ 4 + X ^ (2 * κ + 4)) * hh κ := by
  rw [theorem215, theorem215, qPochhammer_succ', qPochhammer_succ',
    qPochhammerInf_eq_one_sub_mul_qPochhammerInf (a := (-(X ^ (2 * κ + 2)) : K⟦X⟧)) isTN4,
    show (-(X ^ (2 * κ + 2)) * X ^ 4 : K⟦X⟧) = -(X ^ (2 * (κ + 2) + 2)) by ring]
  ring

/-! ## The special forms -/

lemma isTN8 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 8) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 8).mpr (by norm_num)

lemma pochInf_mul_neg4 (a : K⟦X⟧) :
    (a; X ^ 4)_∞ * (-a; X ^ 4)_∞ = (a ^ 2; X ^ 8)_∞ := by
  refine tendsto_nhds_unique ((tendsto_qPochhammer_qPochhammerInf isTN4).mul
    (tendsto_qPochhammer_qPochhammerInf isTN4)) ?_
  simp_rw [poch_mul_negP, ← pow_mul]
  exact tendsto_qPochhammer_qPochhammerInf isTN8

/-- `(Q²; Q²)∞(−Q; Q²)∞ = (−Q; −Q)∞`. -/
lemma negPoch_split : ((X ^ 4 : K⟦X⟧); X ^ 4)_∞ * ((-(X ^ 2) : K⟦X⟧); X ^ 4)_∞ =
    ((-(X ^ 2) : K⟦X⟧); -(X ^ 2))_∞ := by
  have hq : IsTopologicallyNilpotent (-(X ^ 2) : K⟦X⟧) := IsTopologicallyNilpotent.neg isTN2
  rw [qPochhammerInf_eq_prod_range (m := 2) (by norm_num) hq]
  simp only [prod_range_succ, prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  rw [show (-(X ^ 2) : K⟦X⟧) ^ 2 = X ^ 4 by ring, show (-(X ^ 2) * -(X ^ 2) : K⟦X⟧) = X ^ 4 by ring]
  ring

/-- `(−1; Q)_{2n+2} = 2(−Q²; Q²)_n·(−Q; Q²)_{n+1}`. -/
lemma negOne_poch_even (n : ℕ) : ((-1 : K⟦X⟧); X ^ 2)_(2 * (n + 1)) =
    2 * ((-(X ^ 4) : K⟦X⟧); X ^ 4)_n * ((-(X ^ 2) : K⟦X⟧); X ^ 4)_(n + 1) := by
  rw [qPochhammer_mul_eq_prod_range]
  simp only [prod_range_succ, prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  rw [qPochhammer_succ, ← pow_mul, show 2 * 2 = 4 by norm_num]
  ring_nf

/-- `(−1; Q)_{2m+1} = 2(−Q; Q²)_m·(−Q²; Q²)_m`. -/
lemma negOne_poch_odd (m : ℕ) : ((-1 : K⟦X⟧); X ^ 2)_(2 * m + 1) =
    2 * ((-(X ^ 2) : K⟦X⟧); X ^ 4)_m * ((-(X ^ 4) : K⟦X⟧); X ^ 4)_m := by
  rw [qPochhammer_succ, qPochhammer_mul_eq_prod_range]
  simp only [prod_range_succ, prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  rw [← pow_mul, show 2 * 2 = 4 by norm_num]
  ring_nf

/-- **Theorem 215** (v205), the special forms: `h₀ = 2(−Q; −Q)∞`,
`h_{2m} = 4Q^{2m}(−Q²; Q²)_{m−1}(−Q; −Q)∞` for `m ≥ 1` and
`h_{2m+1} = 4Q^{2m+1}(−Q; Q²)_m(Q⁴; Q⁴)∞` (so `h₁ = 4Q(Q⁴; Q⁴)∞`).

Scope: as `theorem215`; `m ≥ 1` is written `m = n + 1`.

[formalises: v205 Theorem 215 (special forms)] -/
theorem theorem215_special :
    (hh 0 : K⟦X⟧) = 2 * ((-(X ^ 2) : K⟦X⟧); -(X ^ 2))_∞ ∧
    (∀ n : ℕ, (hh (2 * (n + 1)) : K⟦X⟧) = 4 * X ^ (4 * (n + 1)) *
      ((-(X ^ 4) : K⟦X⟧); X ^ 4)_n * ((-(X ^ 2) : K⟦X⟧); -(X ^ 2))_∞) ∧
    ∀ m : ℕ, (hh (2 * m + 1) : K⟦X⟧) = 4 * X ^ (4 * m + 2) *
      ((-(X ^ 2) : K⟦X⟧); X ^ 4)_m * ((X ^ 8 : K⟦X⟧); X ^ 8)_∞ := by
  refine ⟨?_, fun n ↦ ?_, fun m ↦ ?_⟩
  · rw [theorem215, ← negPoch_split]
    simp
    ring
  · rw [theorem215, negOne_poch_even, ← negPoch_split,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (n + 1) isTN4 (a := (-(X ^ 2) : K⟦X⟧)),
      show (-(X ^ 2) * (X ^ 4) ^ (n + 1) : K⟦X⟧) = -(X ^ (2 * (2 * (n + 1)) + 2)) by ring]
    ring
  · have h8 := pochInf_mul_neg4 (K := K) (X ^ 4)
    rw [← pow_mul] at h8
    rw [theorem215, negOne_poch_odd, ← h8,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf m isTN4 (a := (-(X ^ 4) : K⟦X⟧)),
      show (-(X ^ 4) * (X ^ 4) ^ m : K⟦X⟧) = -(X ^ (2 * (2 * m + 1) + 2)) by ring]
    ring

/-- **Theorem 215** (v205), whole: the closed form (`theorem215`), the recurrence
`h_{κ+2} = (Q² + Q^{κ+2})·h_κ` (`observationM81`) and the special forms (`theorem215_special`).

Scope: as `theorem215`.

[formalises: v205 Theorem 215] -/
theorem theorem215_whole :
    (∀ κ : ℕ, (hh κ : K⟦X⟧) = 2 * ((X ^ 4 : K⟦X⟧); X ^ 4)_∞ * X ^ (2 * κ) *
      ((-1 : K⟦X⟧); X ^ 2)_κ * ((-(X ^ (2 * κ + 2)) : K⟦X⟧); X ^ 4)_∞) ∧
    (∀ κ : ℕ, (hh (κ + 2) : K⟦X⟧) = (X ^ 4 + X ^ (2 * κ + 4)) * hh κ) ∧
    (hh 0 : K⟦X⟧) = 2 * ((-(X ^ 2) : K⟦X⟧); -(X ^ 2))_∞ ∧
    (∀ n : ℕ, (hh (2 * (n + 1)) : K⟦X⟧) = 4 * X ^ (4 * (n + 1)) *
      ((-(X ^ 4) : K⟦X⟧); X ^ 4)_n * ((-(X ^ 2) : K⟦X⟧); -(X ^ 2))_∞) ∧
    ∀ m : ℕ, (hh (2 * m + 1) : K⟦X⟧) = 4 * X ^ (4 * m + 2) *
      ((-(X ^ 2) : K⟦X⟧); X ^ 4)_m * ((X ^ 8 : K⟦X⟧); X ^ 8)_∞ :=
  ⟨theorem215, observationM81, theorem215_special⟩

end MockTheta.ZS
