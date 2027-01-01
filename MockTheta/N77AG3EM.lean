module

public import MockTheta.N77AG3Line
public import MockTheta.RecipeR
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1), step 2: Euler–Maclaurin for `(−e^{iz}; e^{−2τ})_∞` below the real axis

For `|Re z| ≤ π/2`, `Im z ≥ −L` (`L = log φ`), `τ = t(1 + iσ)`, `|σ| ≤ 1`: the path
`iz − 2τy`, `y ≥ 0`, satisfies the hypothesis of `n77_ab2_em` (as in `N77AB2P402`), and the
Euler–Maclaurin lemma with offset `a = 1` applied to the factors `k ≥ 1` gives
`(−e^{iz}; Q)_∞ = (1 + e^{iz})·exp(−Li₂(w)/(2τ) + S + ρ)`,
`S = Σ_{k<K} B_{k+1}(1)(−2τ)^k Li_{1−k}(w)/(k+1)!`, `w = −e^{iz}`, `|ρ| ≤ C|τ|^{K−1}`.
Since `B_{k+1}(1) = B_{k+1}` for `k ≥ 1` (zero for even
`k ≥ 2`) and `Li_{1−k} = Li_{−(k−1)}` (`n69_a_Li (n + 1) = Lneg n`), the exponent is that of the
logarithm of the product in `V189` (`τ/8 + Σ_k B_{2k}(2τ)^{2k−1}Li_{2−2k}(w)/(2k)!`, `qf`, `QK`).
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69 MockTheta.V190

/-! ### `Li_{1−(n+1)} = Li_{−n}` -/

lemma n77_ag3_hasDerivAt_Lneg (n : ℕ) {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt (Lneg n) (pN' n (z / (1 - z)) / (1 - z) ^ 2) z := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hy : HasDerivAt (fun w : ℂ ↦ w / (1 - w)) (1 / (1 - z) ^ 2) z := by
    have := (hasDerivAt_id z).div ((hasDerivAt_id z).const_sub 1) h1
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  have e : Lneg n = fun w ↦ pN n (w / (1 - w)) := funext (Lneg_eq_pN n)
  rw [e]
  have := (hasDerivAt_pN n (z / (1 - z))).comp z hy
  refine this.congr_deriv ?_
  ring

lemma n77_ag3_Li_Lneg (n : ℕ) : ∀ z : ℂ, z ∈ Uslit → n69_a_Li (n + 1) z = Lneg n z := by
  induction n with
  | zero =>
    intro z hz
    have hs : 1 - z ∈ slitPlane := hz
    have h1 : (1 : ℂ) - z ≠ 0 := slitPlane_ne_zero hs
    have hd : HasDerivAt (fun z ↦ -Complex.log (1 - z)) ((1 - z)⁻¹) z := by
      have := (((hasDerivAt_id z).const_sub 1).clog hs).neg
      refine this.congr_deriv ?_
      simp [div_eq_mul_inv]
    have h0 : n69_a_Li 0 = fun z ↦ -Complex.log (1 - z) := rfl
    rw [n69_a_Li_succ, h0, hd.deriv, Lneg_eq_pN, pN]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, dN_zero_right, one_mul, pow_one]
    field_simp
  | succ n ih =>
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ by
      have hs : 1 - z ∈ slitPlane := hz
      rw [h, sub_self] at hs; exact slitPlane_ne_zero hs rfl
    have hev : n69_a_Li (n + 1) =ᶠ[𝓝 z] Lneg n :=
      Filter.eventually_of_mem (isOpen_Ud.mem_nhds hz) fun w hw ↦ ih w hw
    have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
    rw [n69_a_Li_succ, hev.deriv_eq, (n77_ag3_hasDerivAt_Lneg n hz1).deriv, Lneg_eq_pN,
      pN_succ]
    field_simp
    ring

/-! ### The hypothesis of the Euler–Maclaurin lemma -/

/-- The region `|Re z| ≤ π/2`, `Im z ≥ −L`. -/
def n77_ag3_D : Set ℂ := {z | |z.re| ≤ π / 2 ∧ -n77_ab2_L ≤ z.im}

lemma n77_ag3_hyp {z : ℂ} (hz : z ∈ n77_ag3_D) {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ 1) :
    n77_ab2_hyp (1 / 5) n77_ab2_L (2 * ((t : ℂ) * (1 + σ * I))) (I * z) := by
  intro y hy
  have e : I * z - 2 * ((t : ℂ) * (1 + σ * I)) * (y : ℂ) =
      I * z - ((2 * t * y : ℝ) : ℂ) * (1 + σ * I) := by push_cast; ring
  rw [e]
  set s : ℝ := 2 * t * y
  have hs : 0 ≤ s := by positivity
  obtain ⟨hre, him⟩ := n77_ab2_path_reim z s σ
  obtain ⟨h1, h2⟩ := hz
  have hL := n77_ab2_L_lt
  have hp := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hc : (I * z - (s : ℂ) * (1 + σ * I)).re < -(1 / 5) ∨
      |(I * z - (s : ℂ) * (1 + σ * I)).im| ≤ 2.3 := by
    rcases lt_or_ge (n77_ab2_L + 1 / 5) s with h | h
    · left; rw [hre]; linarith
    · right
      rw [him]
      have : |s * σ| ≤ s := by
        rw [abs_mul, abs_of_nonneg hs]; nlinarith [abs_nonneg σ]
      calc |z.re - s * σ| ≤ |z.re| + |s * σ| := abs_sub _ _
        _ ≤ 2.3 := by linarith
  refine ⟨fun m ↦ n77_ab2_dist hc m, by rw [hre]; linarith, n77_ab2_slit ?_⟩
  rcases hc with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

lemma n77_ag3_slit {z : ℂ} (hz : z ∈ n77_ag3_D) : 1 + cexp (I * z) ∈ slitPlane := by
  have h := (n77_ag3_hyp hz (t := 1) (σ := 0) one_pos (by simp) 0 le_rfl).2.2
  simpa using h

lemma n77_ag3_Uslit {z : ℂ} (hz : z ∈ n77_ag3_D) : -cexp (I * z) ∈ Uslit := by
  change 1 - -cexp (I * z) ∈ slitPlane
  rw [sub_neg_eq_add]; exact n77_ag3_slit hz

/-! ### Euler–Maclaurin with offset `1` -/

/-- **Euler–Maclaurin for `(−e^{iz}; Q)_∞`** on `n77_ag3_D` with `K` terms. -/
theorem n77_ag3_em {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ n77_ag3_D, ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 →
      ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖(t : ℂ) * (1 + σ * I)‖ ^ (K - 1) ∧
        n77_ag3_P ((t : ℂ) * (1 + σ * I)) z = (1 + cexp (I * z)) *
          cexp (-(Li2c (-cexp (I * z)) / (2 * ((t : ℂ) * (1 + σ * I)))) +
            ∑ k ∈ range K, ((bernoulliFun (k + 1) 1 : ℝ) : ℂ) *
              (-(2 * ((t : ℂ) * (1 + σ * I)))) ^ k * n69_a_Li k (-cexp (I * z)) /
                ((k + 1).factorial : ℂ) + ρ) := by
  obtain ⟨C, hC0, hC⟩ := n77_ab2_em (K := K) hK (η := 1 / 5) (by norm_num) n77_ab2_L
  refine ⟨C * 2 ^ (K - 1) * 2, by positivity, fun z hz t σ ht hσ ↦ ?_⟩
  obtain ⟨hre, hcos, hn2, -⟩ := n77_ab2_tau_facts ht hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hyp := n77_ag3_hyp hz ht hσ
  obtain ⟨ρ, hρ, hT⟩ := hC (2 * τ) (I * z) 1 hre ⟨by norm_num, le_rfl⟩ hyp
  have hP := n77_ab2_prod_eq hre (a := 1) (by norm_num) hyp hT
  refine ⟨ρ, ?_, ?_⟩
  · refine hρ.trans ?_
    rw [hn2, div_le_iff₀ (by linarith), mul_pow]
    have : 0 ≤ C * (2 ^ (K - 1) * ‖τ‖ ^ (K - 1)) := by positivity
    nlinarith
  · have hτ : 0 < τ.re := by simp [τ, ht]
    rw [n77_ag3_P_eq hτ, qPochhammerInf_eq_one_sub_mul _ (norm_Q_lt hτ),
      qPochhammerInf_eq_tprod _ (norm_Q_lt hτ), sub_neg_eq_add]
    congr 1
    rw [← hP]
    congr 1; funext k
    rw [show cexp (I * z - 2 * τ * ((1 : ℝ) : ℂ)) = cexp (I * z) * cexp (-2 * τ) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring,
      show cexp (-(2 * τ)) = cexp (-2 * τ) by ring_nf]
    ring

lemma n77_ag3_bern_one {k : ℕ} (hk : k ≠ 0) :
    bernoulliFun (k + 1) 1 = (bernoulli (k + 1) : ℝ) := by
  rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero]

lemma n77_ag3_bern11 : bernoulliFun 1 1 = 1 / 2 := by
  rw [bernoulliFun]; simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_one]
  norm_num

/-- The exponent of the Euler–Maclaurin lemma in terms of `qf`/`QK` (`2N` terms). -/
lemma n77_ag3_sum_eq (N : ℕ) {w : ℂ} (hw : w ∈ Uslit) (τ : ℂ) :
    ∑ k ∈ range (2 * N + 1), ((bernoulliFun (k + 1) 1 : ℝ) : ℂ) * (-(2 * τ)) ^ k *
        n69_a_Li k w / ((k + 1).factorial : ℂ) =
      -(Complex.log (1 - w) / 2) - (QK N w τ - (if N = 0 then 0 else τ / 8)) := by
  induction N with
  | zero =>
    simp only [mul_zero, zero_add, range_one, sum_singleton, pow_zero, mul_one,
      Nat.factorial_one, Nat.cast_one, div_one, QK, range_zero, sum_empty, ite_true, sub_zero]
    rw [n77_ag3_bern11]
    simp only [n69_a_Li]; push_cast; ring
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have hQ : QK (N + 1) w τ = QK N w τ + qf w (2 * N) * τ ^ (2 * N) +
        qf w (2 * N + 1) * τ ^ (2 * N + 1) := by
      simp only [QK, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ]
    rw [hQ, qf_even, qf_odd, n77_ag3_bern_one (by omega), n77_ag3_bern_one (by omega),
      bernoulli_eq_zero_of_odd (n := 2 * N + 1 + 1 + 1) ⟨N + 1, by ring⟩ (by omega),
      n77_ag3_Li_Lneg (2 * N) w hw]
    rw [Odd.neg_pow (⟨N, by ring⟩ : Odd (2 * N + 1))]
    simp only [Rat.cast_zero, zero_mul, zero_div, add_zero, bc, mul_zero, ofReal_zero]
    simp only [show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
    rcases N with _ | N
    · simp only [QK, mul_zero, range_zero, sum_empty, ite_true, zero_add, pow_one,
        show (0 + 1 : ℕ) ≠ 0 from one_ne_zero, ite_false]
      push_cast; ring
    · simp only [show N + 1 + 1 ≠ 0 by omega, show N + 1 ≠ 0 by omega, ite_false]
      push_cast; ring

end MockTheta.N77
