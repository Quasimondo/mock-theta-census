module

public import MockTheta.N75C1P257
public import MockTheta.N52P260
public import MockTheta.N71AP267
import Mathlib.Tactic

/-!
# v217 Lemma P267 (a), the consequence: Lemmas P257 of v215 and P260 of v216 in `𝒮_Λ`

Lemma P267 (a) of v217 says that Lemma P185 (b) of v189 and Lemma P191 of v190 hold in every
sector `𝒮_Λ` (`N71.n71_a_P185b`, `N71.n71_a_P191`), "hence so do Lemma P257 of v215 and Lemma
P260 of v216". Here the two consequences: the proofs of `n75_c1_P257` and `N52.n52_p260_whole`
with the `𝒮_Λ` versions of P185 (b), P191 in place of the `𝒮 = 𝒮_{√15}` versions (`2τ, Nτ ∈ 𝒮_Λ`),
and the whole Lemma P267.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V190 MockTheta.N48 MockTheta.N52 MockTheta.N71

variable {Λ : ℝ}

/-! ### Lemma P257 of v215 in `𝒮_Λ` -/

lemma n75_i_two_mem {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) : 2 * τ ∈ n71_Sec Λ := by
  simpa using n71_a_Sec_smul hτ (c := 2) two_pos

lemma n75_i_nat_mem {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    (N : ℂ) * τ ∈ n71_Sec Λ := by
  simpa using n71_a_Sec_smul hτ (c := (N : ℝ)) (by exact_mod_cast hN)

lemma n75_i_norm_Rrem_two {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (-(τ.re / 2))) : ‖Rrem z (2 * τ)‖ ≤ 2 * (1 + Λ ^ 2) / 3 := by
  have h2τ := n75_i_two_mem hτ
  set t := τ.re
  have ht : 0 < t := hτ.1
  set q := Real.exp (-(t / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hz1 : ‖z‖ < 1 := hz.trans_lt hq1
  have hM := n71_a_M_pos (Λ := Λ)
  have hg : HasSum (fun m : ℕ ↦ n71_a_M Λ * ‖2 * τ‖ / 6 * q ^ (m + 1))
      (n71_a_M Λ * ‖2 * τ‖ / 6 * (q / (1 - q))) := by
    have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    rw [← div_eq_mul_inv] at this
    exact (this.congr_fun fun m ↦ by ring).mul_left _ |>.congr_fun fun m ↦ rfl
  have hle := (n71_a_hasSum_Rrem h2τ hz1).norm_le_of_bounded hg fun m ↦ by
    rw [norm_mul, norm_pow, mul_comm]
    have hzq : ‖z‖ ^ (m + 1) ≤ q ^ (m + 1) := by gcongr
    exact mul_le_mul (n71_a_norm_aR_le h2τ m) hzq (by positivity) (by positivity)
  have hE : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hqE : q * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
  have hfrac : q / (1 - q) ≤ 2 / t := by
    rw [div_le_div_iff₀ (by linarith) ht]
    nlinarith
  have h4 := n71_a_norm_le_M_re hτ
  have h2n : ‖2 * τ‖ = 2 * ‖τ‖ := by rw [norm_mul, Complex.norm_two]
  calc ‖Rrem z (2 * τ)‖ ≤ n71_a_M Λ * ‖2 * τ‖ / 6 * (q / (1 - q)) := hle
    _ ≤ n71_a_M Λ * (2 * (n71_a_M Λ * t)) / 6 * (2 / t) := by
        rw [h2n]; gcongr
    _ = 2 * n71_a_M Λ ^ 2 / 3 := by field_simp; ring
    _ = 2 * (1 + Λ ^ 2) / 3 := by rw [n71_a_M_sq]

/-- **Lemma P257 (b)** of v215 in `𝒮_Λ` (Lemma P267 (a) of v217): for `τ ∈ 𝒮_Λ`, `Q = e^{−2τ}`,
`|w| ≤ 1`, `w ≠ ±1`: `log 1/(w; −Q)_∞ = Li₂(w²)/(8τ) − ½log(1 − w) + R⁽⁴⁾(w, τ)`, with
`|R⁽⁴⁾| ≤ 5(1 + Λ²)/3` for `|w| ≤ e^{−t/2}` and `|R⁽⁴⁾| ≤ (1 + Λ²)|τ|(1/|1 − w| + 1/|1 + w|)`.
For `Λ = √15` these are the constants `80/3`, `16` of `n75_c1_P257_b`. -/
theorem n75_i_P257_b {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → w ≠ -1 → HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k)
      (cexp (-(V210.Li2 (w ^ 2) / (8 * τ) - log (1 - w) / 2 + n75_c1_R4 w τ)))) ∧
    (∀ w : ℂ, ‖w‖ ≤ Real.exp (-(τ.re / 2)) → ‖n75_c1_R4 w τ‖ ≤ 5 * (1 + Λ ^ 2) / 3) ∧
    (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → w ≠ -1 →
      ‖n75_c1_R4 w τ‖ ≤ (1 + Λ ^ 2) * ‖τ‖ * (1 / ‖1 - w‖ + 1 / ‖1 + w‖)) := by
  have h2τ := n75_i_two_mem hτ
  refine ⟨fun w hw hw1 hwm ↦ ?_, fun w hw ↦ ?_, fun w hw hw1 hwm ↦ ?_⟩
  · have hnw : ‖-w‖ ≤ 1 := by rwa [norm_neg]
    have hnw1 : -w ≠ 1 := fun h ↦ hwm (by rw [← h, neg_neg])
    have e2 : cexp (-2 * (2 * τ)) = cexp (-2 * τ) ^ 2 := by
      rw [← Complex.exp_nat_mul]; ring_nf
    have P1 := ((n71_a_P185b h2τ).2.1 w hw hw1).2
    have P2 := ((n71_a_P185b hτ).2.1 (-w) hnw hnw1).2
    have P3 := ((n71_a_P185b h2τ).2.1 (-w) hnw hnw1).2
    rw [e2] at P1 P3
    set Q := cexp (-2 * τ)
    have hQ : ‖Q‖ < 1 := norm_Q_lt hτ.1
    have hQ2 : ‖Q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m, HasProd (fun k : ℕ ↦ 1 - (-w * Q) * (Q ^ 2) ^ k) m :=
      ⟨_, (n75_c1_multipliable (-w * Q) hQ2).hasProd⟩
    have hA := n75_c1_even_odd w (-Q) (P1.congr_fun fun k ↦ by rw [neg_sq])
      (hm.congr_fun fun k ↦ by rw [neg_sq]; ring)
    have hD := n75_c1_even_odd (-w) Q P3 hm
    have hm2 := hD.unique P2
    set L1 := V210.Li2 w / (2 * (2 * τ)) - log (1 - w) / 2 + Rrem w (2 * τ)
    set L2 := V210.Li2 (-w) / (2 * τ) - log (1 - -w) / 2 + Rrem (-w) τ
    set L3 := V210.Li2 (-w) / (2 * (2 * τ)) - log (1 - -w) / 2 + Rrem (-w) (2 * τ)
    have hmv : m = cexp (-L2 + L3) := by
      rw [Complex.exp_add, ← hm2, mul_right_comm, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
    rw [hmv, ← Complex.exp_add] at hA
    convert hA using 2
    simp only [L1, L2, L3, n75_c1_R4]
    have hLi : V210.Li2 (w ^ 2) = 2 * (V210.Li2 w + V210.Li2 (-w)) := by
      rw [n75_c1_Li2_dup hw]; ring
    rw [hLi]
    field_simp
    ring
  · have h1 := n75_i_norm_Rrem_two hτ hw
    have h2 := (n71_a_P185b hτ).2.2.1 (-w) (by rwa [norm_neg])
    have h3 := n75_i_norm_Rrem_two hτ (z := -w) (by rwa [norm_neg])
    rw [n75_c1_R4]
    calc ‖Rrem w (2 * τ) + Rrem (-w) τ - Rrem (-w) (2 * τ)‖
        ≤ ‖Rrem w (2 * τ)‖ + ‖Rrem (-w) τ‖ + ‖Rrem (-w) (2 * τ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 2 * (1 + Λ ^ 2) / 3 + (1 + Λ ^ 2) / 3 + 2 * (1 + Λ ^ 2) / 3 := by gcongr
      _ = 5 * (1 + Λ ^ 2) / 3 := by ring
  · have hnw : ‖-w‖ ≤ 1 := by rwa [norm_neg]
    have hnw1 : -w ≠ 1 := fun h ↦ hwm (by rw [← h, neg_neg])
    have e1 : ‖1 - -w‖ = ‖1 + w‖ := by rw [sub_neg_eq_add]
    have p1 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
    have p2 : 0 < ‖1 + w‖ := by
      rw [← e1]; exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hnw1))
    have h1 := (n71_a_P185b h2τ).2.2.2 w hw hw1
    have h2 := (n71_a_P185b hτ).2.2.2 (-w) hnw hnw1
    have h3 := (n71_a_P185b h2τ).2.2.2 (-w) hnw hnw1
    rw [e1] at h2 h3
    have h2n : ‖2 * τ‖ = 2 * ‖τ‖ := by rw [norm_mul, Complex.norm_two]
    rw [h2n] at h1 h3
    rw [n75_c1_R4]
    have hτn := norm_nonneg τ
    set A := (1 + Λ ^ 2) / 3
    have hA : 0 ≤ A := by positivity
    have q1 : 0 ≤ ‖τ‖ * (1 / ‖1 - w‖) := mul_nonneg hτn (one_div_nonneg.2 p1.le)
    have q2 : 0 ≤ ‖τ‖ * (1 / ‖1 + w‖) := mul_nonneg hτn (one_div_nonneg.2 p2.le)
    calc ‖Rrem w (2 * τ) + Rrem (-w) τ - Rrem (-w) (2 * τ)‖
        ≤ ‖Rrem w (2 * τ)‖ + ‖Rrem (-w) τ‖ + ‖Rrem (-w) (2 * τ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ A * (2 * ‖τ‖) / ‖1 - w‖ + A * ‖τ‖ / ‖1 + w‖ + A * (2 * ‖τ‖) / ‖1 + w‖ := by
          gcongr
      _ = 2 * A * (‖τ‖ * (1 / ‖1 - w‖)) + 3 * A * (‖τ‖ * (1 / ‖1 + w‖)) := by
          field_simp; ring
      _ ≤ (1 + Λ ^ 2) * ‖τ‖ * (1 / ‖1 - w‖ + 1 / ‖1 + w‖) := by
          simp only [A]; nlinarith [mul_nonneg hA q1]

/-- The constant of (c) in `𝒮_Λ`. -/
def n75_i_C257 (Λ : ℝ) (K : ℕ) : ℝ := n71_a_CP191 Λ K * (2 * 2 ^ (2 * K - 1) + 1)

/-- **Lemma P257 (c)** of v215 in `𝒮_Λ`: as `n75_c1_P257_c`, with the constant
`n75_i_C257 Λ K` (from the constant `n71_a_CP191 Λ K` of Lemma P191 in `𝒮_Λ`). -/
theorem n75_i_P257_c {K : ℕ} (hK : 1 ≤ K) {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {δ₀ : ℝ} (hδ : 0 < δ₀) (h1 : δ₀ ≤ ‖1 - w‖) (h2 : δ₀ ≤ ‖1 + w‖) :
    n75_c1_R4 w τ = ∑ j ∈ Finset.range (K - 1), bc (j + 1) *
        ((4 * τ) ^ (2 * j + 1) * Lneg (2 * j) w -
        (4 ^ (2 * j + 1) - 2 ^ (2 * j + 1)) * τ ^ (2 * j + 1) * Lneg (2 * j) (-w)) +
      n75_c1_R4K K w τ ∧
    ‖n75_c1_R4K K w τ‖ ≤ n75_i_C257 Λ K * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1) := by
  have h2τ := n75_i_two_mem hτ
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1; linarith
  have hnw : ‖-w‖ ≤ 1 := by rwa [norm_neg]
  have hnw1 : -w ≠ 1 := fun h ↦ by
    rw [show w = -1 by rw [← h, neg_neg], add_neg_cancel, norm_zero] at h2; linarith
  refine ⟨?_, ?_⟩
  · simp only [n75_c1_R4, n75_c1_R4K, RK, mul_sub, Finset.sum_sub_distrib]
    have e : ∀ j : ℕ, bc (j + 1) * ((4 ^ (2 * j + 1) - 2 ^ (2 * j + 1)) * τ ^ (2 * j + 1) *
        Lneg (2 * j) (-w)) = bc (j + 1) * (2 * (2 * τ)) ^ (2 * j + 1) * Lneg (2 * j) (-w) -
        bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (-w) := fun j ↦ by
      rw [mul_pow, mul_pow, show (4 : ℂ) ^ (2 * j + 1) = 2 ^ (2 * j + 1) * 2 ^ (2 * j + 1) by
        rw [← mul_pow]; norm_num]
      ring
    have e' : ∀ j : ℕ, bc (j + 1) * ((4 * τ) ^ (2 * j + 1) * Lneg (2 * j) w) =
        bc (j + 1) * (2 * (2 * τ)) ^ (2 * j + 1) * Lneg (2 * j) w := fun j ↦ by
      rw [show (2 : ℂ) * (2 * τ) = 4 * τ by ring]; ring
    simp only [e, e', Finset.sum_sub_distrib]
    ring
  · have hR1 := (n71_a_P191 hK h2τ).2.2.1 w hw hw1
    have hR2 := (n71_a_P191 hK hτ).2.2.1 (-w) hnw hnw1
    have hR3 := (n71_a_P191 hK h2τ).2.2.1 (-w) hnw hnw1
    have e1 : ‖1 - -w‖ = ‖1 + w‖ := by rw [sub_neg_eq_add]
    rw [e1] at hR2 hR3
    have h2n : ‖2 * τ‖ ^ (2 * K - 1) = 2 ^ (2 * K - 1) * ‖τ‖ ^ (2 * K - 1) := by
      rw [norm_mul, Complex.norm_two, mul_pow]
    rw [h2n] at hR1 hR3
    set n := 2 * K - 1
    have i1 := n75_c1_inv_pow_le hδ h1 n
    have i2 := n75_c1_inv_pow_le hδ h2 n
    have hC : 0 ≤ n71_a_CP191 Λ K := by
      have := (norm_nonneg _).trans hR2
      have hp : 0 < ‖1 + w‖ ^ n := pow_pos (hδ.trans_le h2) n
      have : 0 ≤ n71_a_CP191 Λ K * ‖τ‖ ^ n := by
        rw [div_eq_mul_one_div] at this
        exact nonneg_of_mul_nonneg_left this (by positivity)
      exact nonneg_of_mul_nonneg_left this (pow_pos (norm_pos_iff.2 (n71_a_Sec_ne hτ)) n)
    set A := n71_a_CP191 Λ K * ‖τ‖ ^ n
    have hA : 0 ≤ A := by positivity
    have b1 : ‖RK K w (2 * τ)‖ ≤ 2 ^ n * A * (1 / δ₀ ^ n) := by
      refine hR1.trans ?_
      rw [show n71_a_CP191 Λ K * (2 ^ n * ‖τ‖ ^ n) / ‖1 - w‖ ^ n =
        2 ^ n * A * (1 / ‖1 - w‖ ^ n) by simp only [A]; ring]
      gcongr
    have b2 : ‖RK K (-w) τ‖ ≤ A * (1 / δ₀ ^ n) := by
      refine hR2.trans ?_
      rw [show n71_a_CP191 Λ K * ‖τ‖ ^ n / ‖1 + w‖ ^ n = A * (1 / ‖1 + w‖ ^ n) by
        simp only [A]; ring]
      gcongr
    have b3 : ‖RK K (-w) (2 * τ)‖ ≤ 2 ^ n * A * (1 / δ₀ ^ n) := by
      refine hR3.trans ?_
      rw [show n71_a_CP191 Λ K * (2 ^ n * ‖τ‖ ^ n) / ‖1 + w‖ ^ n =
        2 ^ n * A * (1 / ‖1 + w‖ ^ n) by simp only [A]; ring]
      gcongr
    rw [n75_c1_R4K]
    calc ‖RK K w (2 * τ) + RK K (-w) τ - RK K (-w) (2 * τ)‖
        ≤ ‖RK K w (2 * τ)‖ + ‖RK K (-w) τ‖ + ‖RK K (-w) (2 * τ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 2 ^ n * A * (1 / δ₀ ^ n) + A * (1 / δ₀ ^ n) + 2 ^ n * A * (1 / δ₀ ^ n) := by gcongr
      _ = n75_i_C257 Λ K * ‖τ‖ ^ n / δ₀ ^ n := by simp only [A, n75_i_C257, n]; ring

/-! ### Lemma P260 of v216 in `𝒮_Λ` -/

/-- Lemma P260 (a), (b) of v216 in `𝒮_Λ`: the product formula of `N48.n48_hasProd`. -/
theorem n75_i_hasProd {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ n71_Sec Λ)
    (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    HasProd (fun k : ℕ ↦ 1 - w * n48_q ξ τ ^ k) (cexp (-n48_LP N ξ w τ)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hSN := n75_i_nat_mem hN hτ
  have hqN : n48_q ξ τ ^ N = cexp (-2 * ((N : ℂ) * τ)) := by
    rw [n48_q, mul_pow, hξ, one_mul, ← Complex.exp_nat_mul]; ring_nf
  set g : Fin N → ℕ → ℂ := fun r j ↦ 1 - n48_z ξ w τ r * cexp (-2 * ((N : ℂ) * τ)) ^ j
  set b : Fin N → ℂ := fun r ↦ cexp (-(V210.Li2 (n48_z ξ w τ r) / (2 * ((N : ℂ) * τ)) -
    Complex.log (1 - n48_z ξ w τ r) / 2 + Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)))
  have hg : ∀ r : Fin N, HasProd (g r) (b r) := fun r ↦
    ((n71_a_P185b hSN).2.1 _ (n48_norm_z_le hξn.le hτ.1 hw r)
      (n48_z_ne_one hξn.le hτ.1 hw hw1 r)).2
  set F : Fin N → ℕ × Fin N → ℂ := fun r p ↦ if p.2 = r then g r p.1 else 1
  have hF : ∀ r, HasProd (F r) (b r) := fun r ↦ by
    have hinj : Function.Injective (fun j : ℕ ↦ (j, r)) := fun a b h ↦ by simpa using h
    refine (hinj.hasProd_iff (fun p hp ↦ ?_)).1 ?_
    · simp only [F]
      rw [ite_eq_right]
      rintro h
      exact hp ⟨p.1, by rw [← h]⟩
    · convert hg r using 1
      funext j; simp [F]
  have hP := hasProd_prod (s := Finset.univ) fun r _ ↦ hF r
  have hP' : HasProd (fun p : ℕ × Fin N ↦ g p.2 p.1) (∏ r, b r) := by
    convert hP using 1
    funext p
    simp only [F]
    rw [Finset.prod_ite_eq]
    simp
  have he := (Nat.divModEquiv N).symm.hasProd_iff (f := fun k : ℕ ↦ 1 - w * n48_q ξ τ ^ k)
    (a := ∏ r, b r)
  have hcomp : (fun k : ℕ ↦ 1 - w * n48_q ξ τ ^ k) ∘ (Nat.divModEquiv N).symm =
      fun p : ℕ × Fin N ↦ g p.2 p.1 := by
    funext p
    simp only [Function.comp, Nat.divModEquiv, Equiv.coe_fn_symm_mk, g, n48_z]
    rw [← hqN, ← pow_mul, pow_add, mul_comm (N : ℕ) p.1]
    ring
  rw [hcomp] at he
  have hb : ∏ r, b r = cexp (-n48_LP N ξ w τ) := by
    simp only [b]
    rw [← Complex.exp_sum, n48_LP, ← Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun r ↦ -(V210.Li2 (n48_z ξ w τ r) / (2 * ((N : ℂ) * τ)) -
        Complex.log (1 - n48_z ξ w τ r) / 2 + Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)))]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring_nf
  rw [← hb]
  exact he.1 hP'

/-- Lemma P260 (b) of v216 in `𝒮_Λ`: `|R(z_r, Nτ)| ≤ 4N(1 + Λ²)^{3/2}/3` for `|w| ≤ e^{−t/2}`,
`t = Re τ ≤ 2` (for `Λ = √15` this is `256N/3`, as in `N52.n52_p260_Rbound`). -/
theorem n75_i_P260_Rbound {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1)
    (hτ : τ ∈ n71_Sec Λ) (ht2 : τ.re ≤ 2) (hw : ‖w‖ ≤ Real.exp (-(τ.re / 2))) (r : ℕ) :
    ‖Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤ 4 * N * (1 + Λ ^ 2) * n71_a_M Λ / 3 := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  set t := τ.re with htdef
  have ht : 0 < t := hτ.1
  set z := n48_z ξ w τ r with hzdef
  have hz : ‖z‖ ≤ Real.exp (-(t / 2)) := by
    simp only [z, n48_z, norm_mul, norm_pow]
    have hq : ‖n48_q ξ τ‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) (n48_norm_q_lt hξn.le ht).le
    calc ‖w‖ * ‖n48_q ξ τ‖ ^ r ≤ Real.exp (-(t / 2)) * 1 := by gcongr
      _ = _ := mul_one _
  have h1z : t / 4 ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    have := one_sub_exp_neg_ge (L := t / 2) (by linarith) (by linarith)
    linarith
  have h1z0 : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) h1z
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1z0; exact lt_irrefl _ h1z0
  have hR := (n71_a_P185b (n75_i_nat_mem hN hτ)).2.2.2 z (hz.trans
    (Real.exp_le_one_iff.2 (by linarith))) hz1
  have hM := n71_a_M_pos (Λ := Λ)
  have hNt : ‖(N : ℂ) * τ‖ ≤ N * (n71_a_M Λ * t) := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (n71_a_norm_le_M_re hτ) (Nat.cast_nonneg _)
  calc ‖Rrem z ((N : ℂ) * τ)‖ ≤ (1 + Λ ^ 2) / 3 * ‖(N : ℂ) * τ‖ / ‖1 - z‖ := hR
    _ ≤ (1 + Λ ^ 2) / 3 * (N * (n71_a_M Λ * t)) / (t / 4) := by gcongr
    _ = 4 * N * (1 + Λ ^ 2) * n71_a_M Λ / 3 := by field_simp

/-- Lemma P260 (c) of v216 in `𝒮_Λ`, with `C = n71_a_CP191 Λ K·N^{2K−1}`. -/
theorem n75_i_P260_c {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ n71_Sec Λ)
    {K : ℕ} (hK : 1 ≤ K) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hw : ‖w‖ ≤ 1) {r : ℕ}
    (hr : δ₀ ≤ ‖1 - n48_z ξ w τ r‖) :
    Rrem (n48_z ξ w τ r) ((N : ℂ) * τ) =
        ∑ j ∈ range (K - 1), bc (j + 1) * (2 * ((N : ℂ) * τ)) ^ (2 * j + 1) *
          Lneg (2 * j) (n48_z ξ w τ r) + RK K (n48_z ξ w τ r) ((N : ℂ) * τ) ∧
      ‖RK K (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤
        n71_a_CP191 Λ K * (N : ℝ) ^ (2 * K - 1) * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1) := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  refine ⟨by rw [RK]; ring, ?_⟩
  have h := (n71_a_P191 hK (n75_i_nat_mem hN hτ)).2.2.2 δ₀ hδ₀ _
    (n48_norm_z_le hξn.le hτ.1 hw r) hr
  rw [norm_mul, Complex.norm_natCast, mul_pow] at h
  calc _ ≤ _ := h
    _ = _ := by ring


/-- Lemma P260 (d) in `𝒮_Λ`, main term: `Σ_r Li₂(z_r)/(2Nτ) = Li₂(w^N)/(2N²τ) +
Σ_r (r/N)·log(1 − wξ^r) + O(|τ|)` for a primitive `ξ`, `τ ∈ 𝒮_Λ`, `|τ| ≤ δ₀/(8N)`, `|w| ≤ 1`,
`|1 − wξ^r| ≥ 2δ₀`. -/
theorem n75_i_P260_main {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∃ C : ℝ, ∀ τ ∈ n71_Sec Λ, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) →
      ‖∑ r ∈ range N, V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
          ∑ r ∈ range N, (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))‖ ≤ C * ‖τ‖ := by
  obtain ⟨C, hC⟩ := n52_p260_d hN hξ hδ₀ hδ₁ 0 2
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨C / 2, fun τ hτ hτs w hw hδw ↦ ?_⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hx1 : ∀ r < N, ‖w * ξ ^ r‖ ≤ 1 := fun r _ ↦ by
    rw [norm_mul, norm_pow, hξn, one_pow, mul_one]; exact hw
  have hxne : ∀ r < N, w * ξ ^ r ≠ 1 := fun r hr h ↦ by
    have := hδw r hr; rw [h, sub_self, norm_zero] at this; linarith
  have hdist := n48_Li2_dist hN hP hξ hw
  -- each term
  have hterm : ∀ r ∈ range N,
      ‖V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w * ξ ^ r) / (2 * N * τ) + (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))‖ ≤
        C * ‖τ‖ ^ 2 / (2 * N * ‖τ‖) := fun r hr ↦ by
    have hr' := mem_range.1 hr
    obtain ⟨h1, h2⟩ := hC τ hτs w hw hδw r hr'
    have hz1 : n48_z ξ w τ r ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at h1; linarith
    have hzn := n48_norm_z_le hξn.le hτ.1 hw r
    rw [n48_aF, Li2c_eq_Li2 hzn hz1] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
    rw [n48_aF, Li2c_eq_Li2 (hx1 r hr') (hxne r hr'), n48_aF_succ, n48_Lc] at h2
    have e : V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w * ξ ^ r) / (2 * N * τ) + (r / N : ℂ) * Complex.log (1 - w * ξ ^ r)) =
        (V210.Li2 (n48_z ξ w τ r) -
          (V210.Li2 (w * ξ ^ r) * (-(2 * r * τ)) ^ 0 / (Nat.factorial 0 : ℕ) +
            -Complex.log (1 - w * ξ ^ r) * (-(2 * r * τ)) ^ 1 / (Nat.factorial 1 : ℕ))) /
          (2 * N * τ) := by
      field_simp; ring
    rw [e, norm_div]
    have hden : ‖(2 : ℂ) * N * τ‖ = 2 * N * ‖τ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    rw [hden]
    gcongr
  have hsum : ∑ r ∈ range N, V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
      (V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
        ∑ r ∈ range N, (r / N : ℂ) * Complex.log (1 - w * ξ ^ r)) =
      ∑ r ∈ range N, (V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w * ξ ^ r) / (2 * N * τ) + (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))) := by
    have hd : ∑ r ∈ range N, V210.Li2 (w * ξ ^ r) / (2 * N * τ) =
        V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) := by
      rw [← Finset.sum_div, hdist]; field_simp
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hd]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp

/-- Lemma P260 (a) of v216 in `𝒮_Λ`: `(w; ξQ)_∞ = Π_{r<N} (z_r; Q^N)_∞`. -/
theorem n75_i_P260_a {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ n71_Sec Λ)
    (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    ∏' k : ℕ, (1 - w * n48_q ξ τ ^ k) =
      ∏ r ∈ range N, ∏' j : ℕ, (1 - n48_z ξ w τ r * cexp (-2 * ((N : ℂ) * τ)) ^ j) := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hSN := n75_i_nat_mem hN hτ
  rw [(n75_i_hasProd hN hξ hτ hw hw1).tprod_eq, n48_LP, ← Finset.sum_neg_distrib,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [((n71_a_P185b hSN).2.1 _ (n48_norm_z_le hξn.le hτ.1 hw r)
    (n48_z_ne_one hξn.le hτ.1 hw hw1 r)).2.tprod_eq]
  congr 1
  ring

/-- **Lemma P257** of v215 in `𝒮_Λ` (the consequence in Lemma P267 (a) of v217).

Scope: for every real `Λ`: (a) and (d) are the sector-free `n75_c1_P257_a`, `n75_c1_P257_d`;
(b), (c) are `n75_i_P257_b` (constants `5(1 + Λ²)/3` and `1 + Λ²`) and `n75_i_P257_c` (constant
`n75_i_C257 Λ K`) for `τ ∈ 𝒮_Λ = n71_Sec Λ`, with the conventions of `n75_c1_P257`. -/
theorem n75_i_P257 (Λ : ℝ) :
    (∀ (w Q : ℂ) (hQ : ‖Q‖ < 1), type_of% (n75_c1_P257_a w Q hQ)) ∧
    (∀ (τ : ℂ) (hτ : τ ∈ n71_Sec Λ), type_of% (n75_i_P257_b hτ)) ∧
    (∀ (K : ℕ) (hK : 1 ≤ K) (τ : ℂ) (hτ : τ ∈ n71_Sec Λ) (w : ℂ) (hw : ‖w‖ ≤ 1) (δ₀ : ℝ)
      (hδ : 0 < δ₀) (h1 : δ₀ ≤ ‖1 - w‖) (h2 : δ₀ ≤ ‖1 + w‖),
      type_of% (n75_i_P257_c hK hτ hw hδ h1 h2)) ∧
    (∀ (τ : ℂ) (hτ : 0 < τ.re) (w : ℂ) (hw : ‖w‖ = Real.exp (-(τ.re / 2))),
      type_of% (n75_c1_P257_d hτ hw)) :=
  ⟨fun w Q hQ ↦ n75_c1_P257_a w Q hQ, fun _ hτ ↦ n75_i_P257_b hτ,
    fun _ hK _ hτ _ hw _ hδ h1 h2 ↦ n75_i_P257_c hK hτ hw hδ h1 h2,
    fun _ hτ _ hw ↦ n75_c1_P257_d hτ hw⟩

/-- **Lemma P260** of v216 in `𝒮_Λ` (the consequence in Lemma P267 (a) of v217).

Scope: for every real `Λ` and a primitive `N`-th root of unity `ξ`, the statement of
`N52.n52_p260_whole` with `τ ∈ 𝒮_Λ = n71_Sec Λ` in place of `τ ∈ 𝒮`, the bound of (b) with
`C = 4N(1 + Λ²)^{3/2}/3` (for `t ≤ 2`) and (c) with `C = n71_a_CP191 Λ K·N^{2K−1}`; the Taylor
part of (d) is sector-free (`N52.n52_p260_d`). -/
theorem n75_i_P260 (Λ : ℝ) {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1) :
    (∀ τ ∈ n71_Sec Λ, ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 →
      ∏' k : ℕ, (1 - w * n48_q ξ τ ^ k) =
        ∏ r ∈ range N, ∏' j : ℕ, (1 - n48_z ξ w τ r * cexp (-2 * ((N : ℂ) * τ)) ^ j)) ∧
    (∀ τ ∈ n71_Sec Λ, (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 →
        (∏' k : ℕ, (1 - w * n48_q ξ τ ^ k))⁻¹ = cexp (∑ r ∈ range N,
          (V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) - Complex.log (1 - n48_z ξ w τ r) / 2 +
            Rrem (n48_z ξ w τ r) (N * τ)))) ∧
      (τ.re ≤ 2 → ∀ w : ℂ, ‖w‖ ≤ Real.exp (-(τ.re / 2)) → ∀ r : ℕ,
        ‖Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤ 4 * N * (1 + Λ ^ 2) * n71_a_M Λ / 3)) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ δ₀ : ℝ, 0 < δ₀ → ∀ τ ∈ n71_Sec Λ, ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ r : ℕ,
      δ₀ ≤ ‖1 - n48_z ξ w τ r‖ →
      Rrem (n48_z ξ w τ r) ((N : ℂ) * τ) =
          ∑ j ∈ range (K - 1), bc (j + 1) * (2 * ((N : ℂ) * τ)) ^ (2 * j + 1) *
            Lneg (2 * j) (n48_z ξ w τ r) + RK K (n48_z ξ w τ r) ((N : ℂ) * τ) ∧
        ‖RK K (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤
          n71_a_CP191 Λ K * (N : ℝ) ^ (2 * K - 1) * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1)) ∧
    (∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ 1 →
      (∀ m J : ℕ, ∃ C : ℝ, ∀ τ : ℂ, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
        (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) → ∀ r < N,
          δ₀ ≤ ‖1 - n48_z ξ w τ r‖ ∧
          ‖n48_aF m (n48_z ξ w τ r) - ∑ j ∈ range J,
            n48_aF (m + j) (w * ξ ^ r) * (-(2 * r * τ)) ^ j / j.factorial‖ ≤
            C * ‖τ‖ ^ J) ∧
      ∃ C : ℝ, ∀ τ ∈ n71_Sec Λ, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
        (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) →
        ‖∑ r ∈ range N, V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
          (V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
            ∑ r ∈ range N, (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))‖ ≤ C * ‖τ‖) :=
  ⟨fun _ hτ _ hw hw1 ↦ n75_i_P260_a hN hξ hτ hw hw1,
    fun _ hτ ↦ ⟨fun _ hw hw1 ↦ by
        rw [(n75_i_hasProd hN hξ hτ hw hw1).tprod_eq, ← Complex.exp_neg, neg_neg, n48_LP],
      fun ht2 _ hw r ↦ n75_i_P260_Rbound hN hξ hτ ht2 hw r⟩,
    fun _ hK _ hδ₀ _ hτ _ hw _ hr ↦ n75_i_P260_c hN hξ hτ hK hδ₀ hw hr,
    fun _ hδ₀ hδ₁ ↦ ⟨fun m J ↦ n52_p260_d hN hξ hδ₀ hδ₁ m J,
      n75_i_P260_main hN hP hξ hδ₀ hδ₁⟩⟩

/-- **Lemma P267 (a)** of v217, whole: Lemma P185 (b) of v189 and Lemma P191 of v190 in `𝒮_Λ`
(`N71.n71_a_P267a`), hence Lemma P257 of v215 (`n75_i_P257`) and Lemma P260 of v216
(`n75_i_P260`, for every primitive root of unity `ξ`) in `𝒮_Λ`.

Scope: every real `Λ` (the text: `Λ ≥ √15`), `𝒮_Λ = n71_Sec Λ`; constants explicit in `Λ`.
[formalises: v217 Lemma P267 (a)] -/
theorem n75_i_P267a (Λ : ℝ) :
    type_of% (n71_a_P267a Λ) ∧ type_of% (n75_i_P257 Λ) ∧
    (∀ (N : ℕ) (hN : 0 < N) (ξ : ℂ) (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1),
      type_of% (n75_i_P260 Λ hN hP hξ)) :=
  ⟨n71_a_P267a Λ, n75_i_P257 Λ, fun _ hN _ hP hξ ↦ n75_i_P260 Λ hN hP hξ⟩

/-- **Lemma P267** of v217, whole: the conjunction of (a) (`n75_i_P267a`), (b)
(`N71.n71_a_P267b`, for every `J`) and (c) (`N71.n71_a2_P267c`).

Scope: every real `Λ`; (b), (c) with the explicit `t₀` and the power `t^{−2}` in place of `t^{−C}`
as in `n71_a_P267b`, `n71_a2_P267c`; see the scope lines there.
[formalises: v217 Lemma P267] -/
theorem n75_i_P267 (Λ : ℝ) :
    type_of% (n75_i_P267a Λ) ∧ (∀ J : ℕ, type_of% (n71_a_P267b Λ J)) ∧
      type_of% (n71_a2_P267c Λ) :=
  ⟨n75_i_P267a Λ, fun J ↦ n71_a_P267b Λ J, n71_a2_P267c Λ⟩

end MockTheta.N75
