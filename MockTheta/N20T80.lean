module

public import MockTheta.N20I2a
public import MockTheta.N20I2b
public import MockTheta.V60P14C
import Mathlib.Tactic

/-!
# Theorem 80 (v82) and Observation D1 (v81): the pair

For `0 < |t| < 1` (the text's `R`), `B = t²`, `s = t` and `ν ∉ B^ℤ`:

`(g_ν(−1), g_ν(−1/t²)) = G + ε(ν)·V₊`,  `G = ½𝔱·V₋ + ½W·V₊`.

* `n20_hh`, `n20_hh_feq`, `n20_hh_wronskian`: `h(z) = Σ_m zᵐp^{m(m+1)/2}/(p²; p²)_m` (v60),
  `h(z) − h(zp²) = zp·h(zp)` and `h(z)h(−zp) + h(−z)h(zp) = 2` (Lemma W of v30 in the base `p`);
* `n20_wronskian`: `A₁B₀ + A₀B₁ = 2`, that is `det(V₊, V₋) = −2t` (v59);
* `n20_I2`: the identity (I2) of v59 over `ℂ` (Corollary of Theorem 44 of v61),
  `𝐪₀ = ½[S[θ]/J]·V₊ + ½𝔱·Π·V₋`, from (P), (I1), (I3) (`MockTheta.N20I2a`) and Theorem 44
  (`MockTheta.N20I2b`);
* `n20_g_pair`: `(g_ν(−1), g_ν(−1/t²)) = 𝐪₀/Π + m(1, t², ν)·V₊/Π²` (Theorem 79 (a));
* `n20_theorem80`, `n20_observationD1`.
-/

@[expose] public section

namespace MockTheta.N20

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14
  MockTheta.N18

variable {t p : ℂ}

/-! ### The series `h` and its Wronskian -/

/-- `h(z) = Σ_m zᵐp^{m(m+1)/2}/(p²; p²)_m` (v60). -/
noncomputable def n20_hh (p z : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ m * p ^ (m + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) m

theorem n20_summable_hh (hp : ‖p‖ < 1) (z : ℂ) :
    Summable fun m : ℕ ↦ z ^ m * p ^ (m + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) m :=
  (MockTheta.V60C.lemmaP14 hp (fun m ↦ z ^ m) (C := 1) (R := ‖z‖) fun m ↦ by simp).1

/-- `h(z) − h(zp²) = zp·h(zp)`. -/
theorem n20_hh_feq (hp : ‖p‖ < 1) (z : ℂ) :
    n20_hh p z - n20_hh p (z * p ^ 2) = z * p * n20_hh p (z * p) := by
  have hQ := qPochhammer_self_ne_zero (n18_norm_sq_lt hp)
  have h12 := (n20_summable_hh hp z).hasSum.sub (n20_summable_hh hp (z * p ^ 2)).hasSum
  have h3 := (n20_summable_hh hp (z * p)).hasSum.mul_left (z * p)
  have h4 := (hasSum_nat_add_iff' 1).mpr h12
  rw [range_one, sum_singleton] at h4
  simp only [pow_zero, one_mul, sub_self, sub_zero] at h4
  refine h4.unique (h3.congr_fun fun m ↦ ?_)
  have h1 := hQ m
  have h2 := hQ (m + 1)
  rw [qPochhammer_succ'] at h2 ⊢
  have h5 : 1 - p ^ 2 * (p ^ 2) ^ m ≠ 0 := right_ne_zero_of_mul h2
  rw [choose_two_succ' (m + 1), pow_add]
  field_simp
  ring

/-- `h` is continuous. -/
theorem n20_continuous_hh (hp : ‖p‖ < 1) : Continuous (n20_hh p) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs := (n20_summable_hh hp ((‖x‖ + 1 : ℝ) : ℂ)).norm
  have hc : ContinuousOn (n20_hh p) (Metric.closedBall 0 (‖x‖ + 1)) := by
    refine continuousOn_tsum (fun m ↦ by fun_prop) hs fun m u hu ↦ ?_
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    have hu' : ‖u‖ ≤ ‖x‖ + 1 := by simpa using hu
    gcongr
  exact hc.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

theorem n20_hh_zero (p : ℂ) : n20_hh p 0 = 1 := by
  rw [n20_hh, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
  simp

/-- **Lemma W** (v30) in the base `p`: `h(z)·h(−zp) + h(−z)·h(zp) = 2`. -/
theorem n20_hh_wronskian (hp : ‖p‖ < 1) (z : ℂ) :
    n20_hh p z * n20_hh p (-z * p) + n20_hh p (-z) * n20_hh p (z * p) = 2 := by
  set W : ℂ → ℂ := fun z ↦ n20_hh p z * n20_hh p (-z * p) + n20_hh p (-z) * n20_hh p (z * p)
    with hW
  have hstep : ∀ z, W (z * p) = W z := fun z ↦ by
    have e1 := n20_hh_feq hp z
    have e2 := n20_hh_feq hp (-z)
    simp only [hW]
    rw [show -(z * p) * p = -z * p ^ 2 by ring, show z * p * p = z * p ^ 2 by ring,
      show -(z * p) = -z * p by ring]
    linear_combination (-n20_hh p (z * p)) * e2 - n20_hh p (-z * p) * e1
  have hiter : ∀ n : ℕ, W (z * p ^ n) = W z := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, hstep, ih]
  have hc := n20_continuous_hh hp
  have hWc : Continuous W := by fun_prop
  have h0 : Tendsto (fun n : ℕ ↦ z * p ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).const_mul z
  have h1 := (hWc.tendsto 0).comp h0
  have h2 : W 0 = 2 := by
    simp only [hW, neg_zero, zero_mul, n20_hh_zero]
    norm_num
  rw [h2] at h1
  have h3 : Tendsto (fun n : ℕ ↦ W (z * p ^ n)) atTop (𝓝 (W z)) := by
    simp only [hiter]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h3 h1

/-! ### The signs of period 4 -/

theorem n20_neg_one_pow_two_mul (m : ℕ) : (-1 : ℂ) ^ (m * 2) = 1 := by
  rw [mul_comm, pow_mul]; simp

theorem n20_eps_eq (m : ℕ) :
    n20_eps m = (-1) ^ m.choose 2 ∧ n20_epsp m = (-1) ^ (m + 1).choose 2 := by
  have key : ∀ m : ℕ, (n20_eps m = (-1) ^ m.choose 2 ∧ n20_epsp m = (-1) ^ (m + 1).choose 2) ∧
      (n20_eps (m + 1) = (-1) ^ (m + 1).choose 2 ∧
        n20_epsp (m + 1) = (-1) ^ (m + 1 + 1).choose 2) := by
    intro m
    induction m with
    | zero => simp [n20_eps, n20_epsp]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : n20_eps (m + 1 + 1) = -n20_eps m := by
        unfold n20_eps; split_ifs <;> first | omega | simp
      have e2 : n20_epsp (m + 1 + 1) = -n20_epsp m := by
        unfold n20_epsp; split_ifs <;> first | omega | simp
      have e3 := n20_neg_one_pow_two_mul m
      rw [e1, e2, ih.1.1, ih.1.2, choose_two_succ' (m + 1 + 1), choose_two_succ' (m + 1),
        choose_two_succ' m, pow_add, pow_add, pow_add, pow_add, pow_succ, pow_succ, pow_succ]
      constructor
      · linear_combination ((-1 : ℂ) ^ m.choose 2) * e3
      · linear_combination ((-1 : ℂ) ^ m.choose 2 * (-1) ^ m) * e3
  exact (key m).1

/-- `A₁ = h(−1)` in the base `p = −t`. -/
theorem n20_A1_eq_hh (t : ℂ) : n20_A1 t = n20_hh (-t) (-1) := by
  rw [n20_A1, n20_hh, neg_sq]
  refine tsum_congr fun m ↦ ?_
  rw [(n20_eps_eq m).1, neg_pow t, choose_two_succ' m, pow_add (-1 : ℂ)]
  linear_combination (-((-1 : ℂ) ^ m.choose 2 * t ^ (m.choose 2 + m) /
    qPochhammer (t ^ 2) (t ^ 2) m)) * n20_neg_one_pow_two_mul m

/-- `B₁ = h(1)` in the base `p = −t`. -/
theorem n20_B1_eq_hh (t : ℂ) : n20_B1 t = n20_hh (-t) 1 := by
  rw [n20_B1, n20_hh, neg_sq]
  refine tsum_congr fun m ↦ ?_
  rw [(n20_eps_eq m).2, neg_pow t, one_pow, one_mul]

/-- `A₀ = h(−1/p)` in the base `p = −t`. -/
theorem n20_A0_eq_hh (ht0 : t ≠ 0) : n20_A0 t = n20_hh (-t) (1 / t) := by
  rw [n20_A0, n20_hh, neg_sq]
  refine tsum_congr fun m ↦ ?_
  rw [(n20_eps_eq m).2, neg_pow t, choose_two_succ' m, pow_add t, one_div, inv_pow]
  field_simp

/-- `B₀ = h(1/p)` in the base `p = −t`. -/
theorem n20_B0_eq_hh (ht0 : t ≠ 0) : n20_B0 t = n20_hh (-t) (-1 / t) := by
  rw [n20_B0, n20_hh, neg_sq]
  refine tsum_congr fun m ↦ ?_
  have hq : t ^ m / t ^ m = 1 := div_self (pow_ne_zero m ht0)
  rw [(n20_eps_eq m).1, neg_pow t, choose_two_succ' m, pow_add t, pow_add (-1 : ℂ), div_pow]
  linear_combination (-((-1 : ℂ) ^ m.choose 2 * t ^ m.choose 2 / qPochhammer (t ^ 2) (t ^ 2) m *
    (t ^ m / t ^ m))) * n20_neg_one_pow_two_mul m -
    ((-1 : ℂ) ^ m.choose 2 * t ^ m.choose 2 / qPochhammer (t ^ 2) (t ^ 2) m) * hq

/-- `A₁B₀ + A₀B₁ = 2`, that is `det(V₊, V₋) = −2t` (v59, by Lemma W of v30). -/
theorem n20_wronskian (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_A1 t * n20_B0 t + n20_A0 t * n20_B1 t = 2 := by
  have h := n20_hh_wronskian (p := -t) (by rwa [norm_neg]) (-1 / t)
  rw [show -(-1 / t) * -t = -1 by field_simp, show -(-1 / t) = 1 / t by ring,
    show -1 / t * -t = 1 by field_simp] at h
  rw [n20_A1_eq_hh, n20_B1_eq_hh, n20_A0_eq_hh ht0, n20_B0_eq_hh ht0]
  linear_combination h

/-! ### The identity (I2) -/

/-- **The identity (I2)** of v59 over `ℂ` (Corollary of Theorem 44 of v61):
`𝐪₀ = ½[S[θ]/J]·V₊ + ½𝔱·Π·V₋`, with `Π = (−t; t²)∞`, `J = (t²; t²)∞`. -/
theorem n20_I2 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_q0 t = (1 / 2 * (n18_Stheta (-t) / qPochhammerInf (t ^ 2) (t ^ 2))) • n20_Vp t +
      (1 / 2 * n20_frt t * qPochhammerInf (-t) (t ^ 2)) • n20_Vm t := by
  have hJ := qPochhammerInf_self_ne_zero (n18_norm_sq_lt ht)
  have hPi := n18_Pi_ne_zero ht
  have hA1 := n20_P_A1 ht0 ht
  have hA0 := n20_P_A0 ht0 ht
  have hfrt := n20_frt_eq ht0 ht
  have hN0 := n20_N0_eq ht0 ht
  have hN1 := n20_N1_eq ht0 ht
  have hm := n20_I2_minus ht0 ht
  have hp := n20_I2_plus ht0 ht
  have hw := n20_wronskian ht0 ht
  rw [n18_phi_eq_prod ht0 ht] at hN0 hN1
  rw [hA1, hA0] at hw
  rw [n20_q0, n20_Vp, n20_Vm, hA1, hA0, hfrt]
  generalize qPochhammerInf (-t) (t ^ 2) = P at *
  generalize qPochhammerInf (t ^ 2) (t ^ 2) = J at *
  generalize n20_nu (t ^ 2) t 0 = n0 at *
  generalize n20_nu (t ^ 2) t 1 = n1 at *
  generalize n20_Psi (t ^ 2) t 0 = Ψ0 at *
  generalize n20_Psi (t ^ 2) t 1 = Ψ1 at *
  generalize n18_Stheta (-t) = S at *
  generalize n20_N0 t = N0 at *
  generalize n20_N1 t = N1 at *
  generalize n20_D t = D at *
  generalize n20_B1 t = B1 at *
  generalize n20_B0 t = B0 at *
  have hS : S = t * (N0 * Ψ1 - N1 * Ψ0) / P := eq_div_of_mul_eq hPi (by linear_combination -hp)
  have hD : D = (n0 * Ψ1 - n1 * Ψ0) / P := eq_div_of_mul_eq hPi (by linear_combination -hm)
  have hN0' : N0 = P * J * B1 := mul_right_cancel₀ hPi (by linear_combination hN0)
  have hN1' : N1 = P * J * B0 / t := by
    rw [eq_div_iff ht0]
    exact mul_right_cancel₀ hPi (by linear_combination hN1)
  rw [hS, hD, hN0', hN1']
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination Ψ0 * hw
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination (-Ψ1) * hw

/-! ### Theorem 80 -/

theorem n20_one_add_ne_zero (ht : ‖t‖ < 1) (n : ℕ) : 1 + t * (t ^ 2) ^ n ≠ 0 := fun h ↦ by
  have h1 := n18_norm_mul_pow_lt ht n
  rw [show t * (t ^ 2) ^ n = -1 by linear_combination h, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

/-- `(g_ν(−1), g_ν(−1/t²)) = 𝐪₀/Π + m(1, t², ν)·V₊/Π²` (v82, by Theorem 79 (a) at `n = 0, 1`). -/
theorem n20_g_pair (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {ν : ℂ} (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ (t ^ 2) ^ k) :
    (n20_g (t ^ 2) t ν (-1), n20_g (t ^ 2) t ν (-1 / t ^ 2)) =
      (1 / qPochhammerInf (-t) (t ^ 2)) • n20_q0 t +
        (n14_m 1 (t ^ 2) ν / qPochhammerInf (-t) (t ^ 2) ^ 2) • n20_Vp t := by
  have hB0 := n18_sq_ne_zero ht0
  have hB := n18_norm_sq_lt ht
  have hPi := n18_Pi_ne_zero ht
  have h0 := (n20_g_lattice hB0 hB hPi hν0 hν 0).2
  have h1 := (n20_g_lattice hB0 hB hPi hν0 hν 1).2
  have z0 : zTri 0 = 0 := by decide
  have z1 : zTri 1 = 1 := by decide
  rw [neg_zero, zpow_zero, z0, zpow_zero] at h0
  rw [z1, zpow_one, zpow_neg, zpow_one, show -(t ^ 2)⁻¹ = -1 / t ^ 2 by ring] at h1
  rw [h0, h1, n20_q0, n20_Vp, n20_P_A1 ht0 ht, n20_P_A0 ht0 ht]
  generalize qPochhammerInf (-t) (t ^ 2) = P at *
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring

/-- `(g_ν(−1), g_ν(−1/t²)) = G + ε(ν)·V₊`. -/
theorem n20_g_pair_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {ν : ℂ} (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ (t ^ 2) ^ k) :
    (n20_g (t ^ 2) t ν (-1), n20_g (t ^ 2) t ν (-1 / t ^ 2)) =
      n20_G t + n18_eps t ν • n20_Vp t := by
  rw [n20_g_pair ht0 ht hν0 hν, n20_G]
  exact n18_pair_eq ht0 ht ν (n20_frt t) (n20_Vp t) (n20_Vm t) (n20_q0 t) (n20_I2 ht0 ht)

/-- **Theorem 80** (v82; Observation D1 of v81; no integrals). For the pair,
`(g_ν(−1), g_ν(−1/R²)) = G + ε(ν)·V₊` with
`ε(ν) = [m(1, R², ν) − 𝔪(R²)]/Π² + ⅛Π⁶J = ⅛Π⁶J − c_B·T_B(−ν)²/Π²`. So `ε(−1) = ⅛Π⁶J = −ε(R)`
and `ε(−R) = −s^h(R)/8`: `G = ½(g₋₁ + g_R)`, and `g_{−R}` is the solution `W − ¼s^h`.

Scope: `t ∈ ℂ`, `0 < |t| < 1` (the text's `R`), `B = t²`, `s = t`, `ν ≠ 0`, `ν ∉ B^ℤ`;
`g_ν` is `n20_g (t ^ 2) t ν` (v81), pairs are elements of `ℂ × ℂ`; `G = ½𝔱·V₋ + ½W·V₊` is
`n20_G` with `V₊ = (A₁, t·A₀)`, `V₋ = (B₁, −t·B₀)`, `𝔱` of v57 (`n20_Vp`, `n20_Vm`, `n20_frt`;
the tail series `𝔱` summed over `m` first) and `W = s₀ + Π·𝔪(−t)` (`n18_W`);
`Π = (−t; t²)∞`, `J = (t²; t²)∞`; `ε` is `n18_eps` (the first form is its definition),
`c_B = J³/(4ψ(B)²)` with `n14_psi`, `T_B` is `n14_T`, `s^h` is `n18_sh` (the product formula of
v67). "`g_{−R}` is the solution `W − ¼s^h`" is the last clause: its pair is
`½𝔱·V₋ + ½(W − ¼s^h)·V₊`. The identity (I2) of v59 is proved over `ℂ` (`n20_I2`).
[formalises: v82 Theorem 80] -/
theorem n20_theorem80 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    (∀ ν : ℂ, ν ≠ 0 → (∀ k : ℤ, ν ≠ (t ^ 2) ^ k) →
      (n20_g (t ^ 2) t ν (-1), n20_g (t ^ 2) t ν (-1 / t ^ 2)) =
        n20_G t + n18_eps t ν • n20_Vp t ∧
      n18_eps t ν = qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8 -
        qPochhammerInf (t ^ 2) (t ^ 2) ^ 3 / (4 * n14_psi (t ^ 2) ^ 2) *
          n14_T (t ^ 2) (-ν) ^ 2 / qPochhammerInf (-t) (t ^ 2) ^ 2) ∧
    (n18_eps t (-1) = qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8 ∧
      n18_eps t t = -(qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8) ∧
      n18_eps t (-t) = -(n18_sh t / 8)) ∧
    n20_G t = (1 / 2 : ℂ) • ((n20_g (t ^ 2) t (-1) (-1), n20_g (t ^ 2) t (-1) (-1 / t ^ 2)) +
      (n20_g (t ^ 2) t t (-1), n20_g (t ^ 2) t t (-1 / t ^ 2))) ∧
    (n20_g (t ^ 2) t (-t) (-1), n20_g (t ^ 2) t (-t) (-1 / t ^ 2)) =
      (1 / 2 * n20_frt t) • n20_Vm t + (1 / 2 * (n18_W t - n18_sh t / 4)) • n20_Vp t := by
  have hε := n18_theorem80_eps ht0 ht
  have hQ := n18_norm_sq_lt ht
  have h1 := n20_g_pair_eq ht0 ht (neg_ne_zero.mpr one_ne_zero) (neg_one_ne_zpow two_ne_zero hQ)
  have h2 := n20_g_pair_eq ht0 ht ht0 (n18_ne_sq_zpow ht0 ht)
  have h3 := n20_g_pair_eq ht0 ht (neg_ne_zero.mpr ht0) fun k ↦ by
    have := n18_ne_sq_zpow (neg_ne_zero.mpr ht0) (by rwa [norm_neg]) k
    rwa [neg_sq] at this
  refine ⟨fun ν hν0 hν ↦ ⟨n20_g_pair_eq ht0 ht hν0 hν, hε.2.1 ν hν0 hν⟩, hε.2.2.1, ?_, ?_⟩
  · rw [h1, h2, hε.2.2.1.1, hε.2.2.1.2.1]
    module
  · rw [h3, hε.2.2.1.2.2, n20_G]
    module

/-- **Observation D1** (v81; the pair). On the lattice,
`(g_ν(−1), g_ν(−1/R²)) = G + ε(ν)·V₊(R)`: the rigid component is that of `G` for every `ν`. And
`ε(−1) + ε(R) = 0`, so `G = ½(g₋₁ + g_R)`; `ε(−R) = −s^h(R)/8`, so `g_{−R}` is the solution
`W − ¼s^h`.

Scope: as in `n20_theorem80` (`t` is the text's `R`, `0 < |t| < 1`, `ν ≠ 0`, `ν ∉ (t²)^ℤ`), with
`ε(ν) = [m(1, t², ν) − 𝔪(t²)]/Π² + ⅛Π⁶J` (`n18_eps`, the constant of Theorem 80 of v82); "the
rigid component is that of `G`" is the statement that the difference is a multiple of `V₊`; the
reference to Theorem 53 (`E ≡ −¼`) is not part of the statement.
[formalises: v81 Observation D1] -/
theorem n20_observationD1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    (∀ ν : ℂ, ν ≠ 0 → (∀ k : ℤ, ν ≠ (t ^ 2) ^ k) →
      (n20_g (t ^ 2) t ν (-1), n20_g (t ^ 2) t ν (-1 / t ^ 2)) =
        n20_G t + n18_eps t ν • n20_Vp t) ∧
    n18_eps t (-1) + n18_eps t t = 0 ∧
    n20_G t = (1 / 2 : ℂ) • ((n20_g (t ^ 2) t (-1) (-1), n20_g (t ^ 2) t (-1) (-1 / t ^ 2)) +
      (n20_g (t ^ 2) t t (-1), n20_g (t ^ 2) t t (-1 / t ^ 2))) ∧
    n18_eps t (-t) = -(n18_sh t / 8) ∧
    (n20_g (t ^ 2) t (-t) (-1), n20_g (t ^ 2) t (-t) (-1 / t ^ 2)) =
      (1 / 2 * n20_frt t) • n20_Vm t + (1 / 2 * (n18_W t - n18_sh t / 4)) • n20_Vp t := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩ := n20_theorem80 ht0 ht
  exact ⟨fun ν hν0 hν ↦ (h1 ν hν0 hν).1, by rw [h2, h3]; ring, h5, h4, h6⟩

end MockTheta.N20
