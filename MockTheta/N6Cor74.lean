module

public import MockTheta.Theorem226
public import MockTheta.Z5P252
public import MockTheta.LemmaP192b
public import MockTheta.LemmaP184
import Mathlib.Tactic

/-!
# v213 Corollary 74: the recipe (S) at `A = B = 0`

`e_j(s)` is the coefficient of `h^j` in `exp(Σ_{k≥1} B_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!)`, and
`a_j(0, 0; (1 − s)/s) = e_j(s)`. For `0 < s < 1` both sides are coefficients of asymptotic
expansions of `F_s(e^{−h}) = 1/(s; e^{−h})_∞` (Euler): by Lemma P191 of v190 (`z = s`,
`τ = h/2`) and by Lemma P252 (b) with `A = B = 0`, `X = 1 − s`; the two exponents agree by Euler's
reflection formula. Both sides are holomorphic in `s` on `ℂ ∖ {0, 1}`, which is connected.
-/

@[expose] public section

open Complex Real Set Filter Topology PowerSeries

noncomputable section

namespace MockTheta.N6

open MockTheta.V190 MockTheta.V213 MockTheta.Z5 MockTheta.Z5.P252

/-- The coefficient of `h^m` in `Σ_{k≥1} B_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!`. -/
def n6_qE (s : ℂ) (m : ℕ) : ℂ := if m % 2 = 1 then bc ((m + 1) / 2) * Lneg (m - 1) s else 0

/-- The power series `Σ_j e_j(s)h^j = exp(Σ_{k≥1} B_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!)`. -/
def n6_eE (s : ℂ) : ℂ⟦X⟧ := expS (PowerSeries.mk (n6_qE s))

lemma n6_qE_zero (s : ℂ) : n6_qE s 0 = 0 := by simp [n6_qE]

lemma n6_coeff_eE (s : ℂ) (j : ℕ) : coeff j (n6_eE s) = eRec (n6_qE s) j := by
  simp only [n6_eE, expS, coeff_mk]
  exact eRec_congr j fun m _ ↦ by by_cases hm : m = 0 <;> simp [hm, n6_qE_zero]

lemma n6_sum_qE (s h : ℂ) (K : ℕ) :
    ∑ j ∈ Finset.range K, bc (j + 1) * h ^ (2 * j + 1) * Lneg (2 * j) s =
      ∑ m ∈ Finset.range (2 * K), n6_qE s m * h ^ m := by
  rw [sum_range_two_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e1 : ¬ (2 * j % 2 = 1) := by omega
  have e2 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have e4 : 2 * j + 1 - 1 = 2 * j := by omega
  simp only [n6_qE, e1, e2, e3, e4, ite_false, ite_true]
  ring

/-- `exp(Σ_{m<N} q_m z^m + R) = Σ_{j<J} e_j z^j + O(|z|^J + |R|)` for `|z| ≤ 1`, `J ≤ N`. -/
lemma n6_exp_poly (q : ℕ → ℂ) (hq0 : q 0 = 0) {N J : ℕ} (hJ : J ≤ N) :
    ∃ B, 0 ≤ B ∧ ∀ z R : ℂ, ‖z‖ ≤ 1 →
      ‖cexp (∑ m ∈ Finset.range N, q m * z ^ m + R) -
        ∑ j ∈ Finset.range J, eRec q j * z ^ j‖ ≤ B * ‖R‖ * Real.exp ‖R‖ + 2 * B * ‖z‖ ^ J := by
  set B := Real.exp (∑ m ∈ Finset.range N, ‖q m‖ * 2 ^ m)
  refine ⟨B, (Real.exp_pos _).le, fun z R hz ↦ ?_⟩
  set f : ℂ → ℂ := fun z ↦ cexp (∑ m ∈ Finset.range N, q m * z ^ m)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hfB : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_mul, norm_pow]
    gcongr
  have hder : ∀ n < J, iteratedDeriv n f 0 = n.factorial * eRec q n := fun n hn ↦ by
    have h := iteratedDeriv_exp (Q := fun z ↦ ∑ m ∈ Finset.range N, q m * z ^ m)
      (by fun_prop) (q := fun m ↦ if m < N then q m else 0)
      (fun k ↦ iteratedDeriv_poly _ _ k) (by split_ifs <;> simp [hq0]) n
    rw [h, eRec_congr n fun m hm ↦ ite_eq_left (show m < N by omega)]
  have hsum : ∑ j ∈ Finset.range J, eRec q j * z ^ j =
      ∑ n ∈ Finset.range J, iteratedDeriv n f 0 / n.factorial * z ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hder n (Finset.mem_range.1 hn)]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have e : cexp (∑ m ∈ Finset.range N, q m * z ^ m + R) -
      ∑ j ∈ Finset.range J, eRec q j * z ^ j = f z * (cexp R - 1) +
        (f z - ∑ n ∈ Finset.range J, iteratedDeriv n f 0 / n.factorial * z ^ n) := by
    rw [hsum, Complex.exp_add]; ring
  rw [e]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) J hz
  refine (norm_add_le _ _).trans (add_le_add ?_ hT)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hfB z (by linarith)) (V189.norm_exp_sub_one_le' R) (norm_nonneg _)
    (Real.exp_pos _).le

/-! ### The case `0 < s < 1` -/

lemma n6_pochR_eq (h : ℝ) (m : ℕ) :
    ((pochR h m : ℝ) : ℂ) = V189.pochQ (cexp (-2 * ((h / 2 : ℝ) : ℂ))) m := by
  rw [pochR, V189.pochQ, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_nat_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
  congr 2
  push_cast; ring

lemma n6_termA_eq {s h : ℝ} (m : ℕ) :
    ((termA 0 0 s h m : ℝ) : ℂ) = (s : ℂ) ^ m / V189.pochQ (cexp (-2 * ((h / 2 : ℝ) : ℂ))) m := by
  rw [termA, Complex.ofReal_div, n6_pochR_eq]
  simp

lemma n6_Li2_ofReal (x : ℝ) : V210.Li2 (x : ℂ) = (V189.Li2R x : ℂ) := by
  simp only [V210.Li2, V189.Li2R, Complex.ofReal_tsum]
  push_cast; rfl

/-- `Ψ(μ*) = Li₂(s)` at `A = 0`, `X = 1 − s`, by Euler's reflection formula. -/
lemma n6_PsiA_eq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    PsiA 0 s (-Real.log (1 - s)) = V189.Li2R s := by
  have hr := V189.Li2R_reflection hs hs1
  rw [PsiA, neg_neg, Real.exp_log (by linarith)]
  linear_combination -hr

lemma n6_cor74_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (j : ℕ) :
    aS 0 0 ((1 - (s : ℂ)) / s) j = eRec (n6_qE s) j := by
  set f : ℝ → ℂ := fun h ↦ (Fs 0 0 s h : ℂ) * cexp (-((V189.Li2R s / h : ℝ) : ℂ))
  set K1 : ℂ := cexp (-Complex.log (1 - (s : ℂ)) / 2)
  have hcancel : ∀ h : ℝ, ∀ z : ℂ, cexp ((V189.Li2R s / h : ℝ) : ℂ) * z *
      cexp (-((V189.Li2R s / h : ℝ) : ℂ)) = z := fun h z ↦ by
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hs1' : (s : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hsn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs1
  have hδ : 0 < ‖1 - (s : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hs1'))
  -- the expansion from Lemma P191
  have ha : V213.HasExpansion f K1 (eRec (n6_qE s)) := fun J ↦ by
    set K := J + 1
    obtain ⟨B, hB0, hB⟩ := n6_exp_poly (n6_qE s) (n6_qE_zero s) (N := 2 * (K - 1)) (J := J)
      (by omega)
    set CR := CP191 K / ‖1 - (s : ℂ)‖ ^ (2 * K - 1)
    have hCR : 0 ≤ CR := by unfold CR CP191 EN; positivity
    refine ⟨B * CR * Real.exp CR + 2 * B, 1, one_pos, fun h hh hh1 ↦ ?_⟩
    set τ : ℂ := ((h / 2 : ℝ) : ℂ)
    have hτ : τ ∈ V189.Sec := by
      simp only [V189.Sec, Set.mem_ofPred_eq, τ, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by positivity, by positivity⟩
    have hτn : ‖τ‖ ≤ h := by
      simp only [τ, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h / 2)]
      linarith
    have h2τ : 2 * τ = (h : ℂ) := by simp only [τ]; push_cast; ring
    have P191 := lemmaP191 (K := K) (by omega) hτ
    have hP := P191.2.1 (s : ℂ) hsn.le hs1'
    have hQ : ‖cexp (-2 * τ)‖ < 1 :=
      V189.norm_Q_lt (by simp only [τ, Complex.ofReal_re]; positivity)
    have hE := V189.hasSum_euler hQ hsn hP
    have hF : (Fs 0 0 s h : ℂ) = (cexp (-(V210.Li2 (s : ℂ) / (2 * τ) -
        Complex.log (1 - (s : ℂ)) / 2 + ∑ j ∈ Finset.range (K - 1),
          bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (s : ℂ) + RK K (s : ℂ) τ)))⁻¹ := by
      rw [Fs, Complex.ofReal_tsum]
      simp only [n6_termA_eq]
      exact hE.tsum_eq
    set R := RK K (s : ℂ) τ
    have hR : ‖R‖ ≤ CR * h ^ J := by
      refine (P191.2.2.1 (s : ℂ) hsn.le hs1').trans ?_
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ hCR
      calc ‖τ‖ ^ (2 * K - 1) ≤ h ^ (2 * K - 1) := pow_le_pow_left₀ (norm_nonneg _) hτn _
        _ ≤ h ^ J := pow_le_pow_of_le_one hh.le hh1 (by omega)
    have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ hh.le hh1))
    set ε := cexp (∑ m ∈ Finset.range (2 * (K - 1)), n6_qE s m * (h : ℂ) ^ m + R) -
      ∑ j ∈ Finset.range J, eRec (n6_qE s) j * (h : ℂ) ^ j
    refine ⟨ε, ?_, ?_⟩
    · have hb := hB (h : ℂ) R (by rw [Complex.norm_real, Real.norm_of_nonneg hh.le]; exact hh1)
      rw [Complex.norm_real, Real.norm_of_nonneg hh.le] at hb
      refine hb.trans ?_
      have : Real.exp ‖R‖ ≤ Real.exp CR := Real.exp_le_exp.2 hR1
      calc B * ‖R‖ * Real.exp ‖R‖ + 2 * B * h ^ J
          ≤ B * (CR * h ^ J) * Real.exp CR + 2 * B * h ^ J := by gcongr
        _ = _ := by ring
    · have hε : ∑ j ∈ Finset.range J, eRec (n6_qE s) j * (h : ℂ) ^ j + ε =
          cexp (∑ m ∈ Finset.range (2 * (K - 1)), n6_qE s m * (h : ℂ) ^ m + R) := by
        simp only [ε]; ring
      rw [hε]
      simp only [f, K1]
      rw [hF, ← Complex.exp_neg, neg_neg, h2τ, n6_Li2_ofReal, ← n6_sum_qE,
        show ((V189.Li2R s / h : ℝ) : ℂ) = (V189.Li2R s : ℂ) / h by push_cast; rfl,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
  -- the expansion from Lemma P252 (b)
  set X : ℝ := 1 - s
  have hX0 : 0 < X := by simp only [X]; linarith
  have hX1 : X < 1 := by simp only [X]; linarith
  have hXs : 1 - X = s * X ^ (0 : ℝ) := by simp [X]
  set K2 : ℂ := ((X ^ (0 : ℝ) * (X + 0 * (1 - X)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
  have hy : ((X : ℂ) / (1 - X)) = (1 - (s : ℂ)) / s := by simp only [X]; push_cast; ring_nf
  have hb : V213.HasExpansion f K2 (aS 0 0 ((1 - (s : ℂ)) / s)) := fun J ↦ by
    obtain ⟨h₀, hh₀, C, hC⟩ := lemmaP252_b (A := 0) (B := 0) le_rfl hX0 hX1 hXs J
    refine ⟨C, h₀, hh₀, fun h hh hh0 ↦ ?_⟩
    obtain ⟨ε, hε, he⟩ := hC h hh hh0
    refine ⟨ε, hε, ?_⟩
    simp only [Complex.ofReal_zero] at he
    simp only [f, K2]
    rw [he, show -Real.log X = -Real.log (1 - s) from rfl, n6_PsiA_eq hs hs1, hcancel, hy]
  have hu := ha.unique hb
  have hK : K1 = K2 := by
    have := hu 0
    rwa [eRec_zero, aS_zero, mul_one, mul_one] at this
  have := hu j
  rw [hK] at this
  have hK1 : K1 ≠ 0 := Complex.exp_ne_zero _
  exact (mul_left_cancel₀ (hK ▸ hK1) this).symm

/-! ### Holomorphy in `s` and the corollary -/

lemma n6_differentiableAt_Lneg (n : ℕ) {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ (Lneg n) s := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have e : Lneg n = fun w ↦ ∑ i ∈ Finset.range (n + 1),
      (w / (1 - w)) ^ (i + 1) * DN i (fun x ↦ x ^ n) 1 := rfl
  rw [e]
  fun_prop (disch := exact h1)

/-- **Corollary 74** (v213): for `e_j(s)` defined by `Σ_j e_j(s)h^j =
exp(Σ_{k≥1} B_{2k}h^{2k−1}Li_{2−2k}(s)/(2k)!)`, `a_j(0, 0; (1 − s)/s) = e_j(s)` for every `j`.

[formalises: v213 Corollary 74]

Scope: `a_j(A, B; y)` is the recipe (S) (`aS`); `e_j(s)` is `coeff j (n6_eE s)`, the coefficient
of `h^j` in the exponential (`expS`) of the power series `Σ_m q_m h^m` with
`q_{2k−1} = B_{2k}/(2k)!·Li_{2−2k}(s)` (`bc k`, `Lneg (2k − 2) s`, the rational function of
Lemma P191 of v190) and `q_{2k} = 0`. "As rational functions of `s`" is stated as the identity at
every `s ∈ ℂ ∖ {0, 1}` (the poles `s = 0`, from `y = (1 − s)/s`, and `s = 1` left out). For
`0 < s < 1` the proof is the addendum's (Euler's `Σ sᵐ/(Q; Q)_m = 1/(s; Q)_∞`, Lemma P191 of v190
with `z = s`, `τ = h/2`, the formalised Lemma P252 (b) with `A = B = 0`, Euler's reflection
formula, uniqueness of asymptotic coefficients); the continuation is by holomorphy (identity
theorem on the connected set `ℂ ∖ {0, 1}`) in place of rational functions. -/
theorem n6_corollary74 (j : ℕ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    aS 0 0 ((1 - s) / s) j = coeff j (n6_eE s) := by
  simp only [n6_coeff_eE]
  set U : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  have hUo : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUc : IsPreconnected U :=
    ((Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)).isConnected
      |>.isPreconnected
  have hmem : ∀ y ∈ U, y ≠ 0 ∧ y ≠ 1 := fun y hy ↦ by simpa [U, not_or] using hy
  have hg : DifferentiableOn ℂ (fun y : ℂ ↦ (1 - y) / y) U :=
    ((differentiableOn_const 1).sub differentiableOn_id).div differentiableOn_id
      fun y hy ↦ (hmem y hy).1
  have hf : DifferentiableOn ℂ (fun y ↦ aS 0 0 ((1 - y) / y) j) U := by
    refine differentiableOn_fgauss (D := fun y ↦ 0 + (1 - y) / y) (DS_chiS hg) (DS_ampS hg _)
      ((differentiableOn_const _).add hg) (fun y hy ↦ ?_) j
    obtain ⟨hy0, hy1⟩ := hmem y hy
    rw [zero_add]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hy1)) hy0
  have hG : DifferentiableOn ℂ (fun y ↦ eRec (n6_qE y) j) U := by
    refine differentiableOn_eRec (fun m ↦ ?_) j
    unfold n6_qE
    split_ifs
    · exact fun y hy ↦ ((differentiableAt_const _).mul
        (n6_differentiableAt_Lneg _ (hmem y hy).2)).differentiableWithinAt
    · exact differentiableOn_const _
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> norm_num [Complex.ext_iff]
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ),
      aS 0 0 ((1 - z) / z) j = eRec (n6_qE z) j := by
    have ht : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[≠] (1 / 2)) (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        fun r hr h ↦ hr (Complex.ofReal_injective h)
    have hev : ∀ᶠ r : ℝ in 𝓝[≠] (1 / 2),
        aS 0 0 ((1 - (r : ℂ)) / r) j = eRec (n6_qE r) j :=
      (eventually_nhdsWithin_of_eventually_nhds
        (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))).mono
        fun r hr ↦ n6_cor74_pos hr.1 hr.2 j
    exact ht.frequently hev.frequently
  exact (hf.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hUo) hUc
    hhalf hfreq (by simp [U, h0, h1])

end MockTheta.N6
