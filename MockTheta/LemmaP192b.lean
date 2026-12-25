module

public import MockTheta.LemmaP189c
public import MockTheta.LemmaP190
public import MockTheta.LemmaP191
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

/-!
# v190: Lemma P192 (b), `g₁` in the sector to every order

For `τ = t(1 + iσ)`, `0 < t ≤ 1/2`, `|σ| ≤ 1` and every `J`:
`g₁(τ) = e^{π²/(20τ)}·(2/√5)^{1/2}·(Σ_{j<J} a_jτ^j + ε)`, `|ε| ≤ Ct^J`.

The proof of Lemma P189 (c) is repeated with Lemma P190 for Lemma P188 and Lemma P191 for
Lemma P185 (b). On the line `ℝ + iL` the amplitude `𝒜(v, τ) = e^{τ/8}A(v, τ)` is
`a₁(v)·exp(Q(τ))·exp(R_{K+2}(w, τ))` with `Q` the polynomial `τ/8 + Σ_{k≤K+1} B_{2k}(2τ)^{2k−1}
Li_{2−2k}(w)/(2k)!`; its Taylor coefficients `e_k(w)` follow the recursion of the exponential
(`eRec`), and Cauchy's estimate on `|τ| = 2` bounds the Taylor remainder uniformly on the line,
where `|w| = 1/φ`. So `𝒜 = Σ_{k<K} 𝔞_kτ^k + O(|τ|^K)` with `𝔞_k = a₁·e_k(w)`, analytic in a
neighbourhood of the line. Lemma P190 applies on `|v| ≤ 1`; the rest of the line is `O(|τ|^{J+1/2})`
by the Gaussian bound of Lemma P187 (c).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V190

/-! ### The coefficients of `exp(Σ q_m τ^m)` -/

/-- `e_0 = 1`, `(n + 1)e_{n+1} = Σ_{i≤n}(i + 1)q_{i+1}e_{n−i}`: the Taylor coefficients of
`exp(Σ_{m≥1} q_mτ^m)`. -/
def eRec (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), ((i : ℕ) + 1 : ℂ) * q ((i : ℕ) + 1) * eRec q (n - i)) /
      ((n : ℂ) + 1)
termination_by n => n
decreasing_by omega

lemma eRec_zero (q : ℕ → ℂ) : eRec q 0 = 1 := by rw [eRec]

lemma eRec_succ (q : ℕ → ℂ) (n : ℕ) : eRec q (n + 1) =
    (∑ i ∈ Finset.range (n + 1), ((i : ℂ) + 1) * q (i + 1) * eRec q (n - i)) / ((n : ℂ) + 1) := by
  rw [eRec, Fin.sum_univ_eq_sum_range (fun i ↦ ((i : ℂ) + 1) * q (i + 1) * eRec q (n - i))]

lemma eRec_congr {q q' : ℕ → ℂ} (n : ℕ) (h : ∀ m ≤ n, q m = q' m) : eRec q n = eRec q' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [eRec_zero, eRec_zero]
    · rw [eRec_succ, eRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [h (i + 1) (by omega), ih (n - i) (by omega) fun m hm ↦ h m (by omega)]

lemma iteratedDeriv_poly (c : ℕ → ℂ) (M k : ℕ) :
    iteratedDeriv k (fun τ : ℂ ↦ ∑ m ∈ Finset.range M, c m * τ ^ m) 0 =
      k.factorial * (if k < M then c k else 0) := by
  rw [iteratedDeriv_fun_sum fun m _ ↦ by fun_prop]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Ne.symm hm]) (fun h ↦ absurd
      (Finset.mem_range.2 hk) h)]
    simp; ring
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have : k ≠ m := fun h ↦ hk (h ▸ Finset.mem_range.1 hm)
      simp [this]]
    ring

/-- The Taylor coefficients of `exp ∘ Q` at `0` follow the recursion `eRec`. -/
lemma iteratedDeriv_exp {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {q : ℕ → ℂ}
    (hq : ∀ k, iteratedDeriv k Q 0 = k.factorial * q k) (hq0 : q 0 = 0) (n : ℕ) :
    iteratedDeriv n (fun τ ↦ cexp (Q τ)) 0 = n.factorial * eRec q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have h0 := hq 0
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h0 ⊢
      rw [h0, hq0, Complex.exp_zero, eRec_zero]
    · have hd : deriv (fun τ ↦ cexp (Q τ)) = fun τ ↦ deriv Q τ * cexp (Q τ) := by
        funext τ; rw [((hQ τ).hasDerivAt.cexp).deriv]; ring
      have hQc : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) Q := hQ.contDiff
      have hdQ : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv Q) := by
        simpa using hQc.iterate_deriv 1
      have hdQd : Differentiable ℂ (deriv Q) := hdQ.differentiable (by simp)
      rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_mul hdQd.contDiff.contDiffAt
        hQ.cexp.contDiff.contDiffAt]
      have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i (deriv Q) 0 *
          iteratedDeriv (n - i) (fun τ ↦ cexp (Q τ)) 0 =
          n.factorial * (((i : ℂ) + 1) * q (i + 1) * eRec q (n - i)) := fun i hi ↦ by
        have hi' := Finset.mem_range.1 hi
        rw [← iteratedDeriv_succ', hq, ih (n - i) (by omega)]
        have hc : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
        rw [Nat.factorial_succ]; push_cast
        linear_combination ((i : ℂ) + 1) * q (i + 1) * eRec q (n - i) * hc
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eRec_succ, Nat.factorial_succ]
      push_cast
      field_simp

/-- A uniform Taylor bound for entire functions bounded on the circle `|z| = 2`. -/
lemma taylor_unif {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ} (hB : ∀ z, ‖z‖ = 2 → ‖f z‖ ≤ B)
    (K : ℕ) {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    ‖f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n‖ ≤ 2 * B * ‖τ‖ ^ K := by
  have hs := Complex.hasSum_taylorSeries_of_entire hf 0 τ
  simp only [sub_zero, smul_eq_mul] at hs
  have htail := (hasSum_nat_add_iff' K).2 hs
  have hcoef : ∀ n, ‖iteratedDeriv n f 0‖ ≤ n.factorial * B / 2 ^ n := fun n ↦
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n two_pos hf.diffContOnCl
      fun z hz ↦ hB z (by simpa using hz)
  set r := ‖τ‖ / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by simp only [r]; linarith
  have hg : HasSum (fun n ↦ B * r ^ K * r ^ n) (B * r ^ K * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hb : ∀ n, ‖(((n + K).factorial : ℂ))⁻¹ * (τ ^ (n + K) * iteratedDeriv (n + K) f 0)‖ ≤
      B * r ^ K * r ^ n := fun n ↦ by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hfac : (0 : ℝ) < (n + K).factorial := by exact_mod_cast Nat.factorial_pos _
    calc ((n + K).factorial : ℝ)⁻¹ * (‖τ‖ ^ (n + K) * ‖iteratedDeriv (n + K) f 0‖)
        ≤ ((n + K).factorial : ℝ)⁻¹ * (‖τ‖ ^ (n + K) * ((n + K).factorial * B / 2 ^ (n + K))) := by
          gcongr; exact hcoef _
      _ = B * r ^ K * r ^ n := by simp only [r, div_pow]; field_simp; ring
  have hle := htail.norm_le_of_bounded hg hb
  have e : f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n =
      f τ - ∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ * (τ ^ i * iteratedDeriv i f 0) := by
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [e]
  refine hle.trans ?_
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB 2 (by simp))
    exact this
  calc B * r ^ K * (1 - r)⁻¹ ≤ B * r ^ K * 2 := by
        gcongr; rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    _ ≤ 2 * B * ‖τ‖ ^ K := by
        have : r ^ K ≤ ‖τ‖ ^ K :=
          pow_le_pow_left₀ hr0 (by simp only [r]; linarith [norm_nonneg τ]) K
        nlinarith [pow_nonneg hr0 K]


/-! ### The amplitude on the line `ℝ + iL` -/

/-- `w(x) = e^{i(x + iL)}`, `L = log φ`. -/
def wL (x : ℂ) : ℂ := cexp (I * V189.uL x)

/-- The coefficients `q_m(w)` of `τ/8 + Σ_{k≥1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(w)/(2k)!`. -/
def qf (w : ℂ) (m : ℕ) : ℂ :=
  (if m = 1 then 1 / 8 else 0) +
    (if m % 2 = 1 then bc ((m + 1) / 2) * 2 ^ m * Lneg (m - 1) w else 0)

/-- The truncation `Σ_{m<2K} q_m(w)τ^m`. -/
def QK (K : ℕ) (w τ : ℂ) : ℂ := ∑ m ∈ Finset.range (2 * K), qf w m * τ ^ m

lemma qf_zero (w : ℂ) : qf w 0 = 0 := by simp [qf]

lemma qf_even (w : ℂ) (j : ℕ) : qf w (2 * j) = 0 := by
  have e1 : 2 * j ≠ 1 := by omega
  have e2 : 2 * j % 2 ≠ 1 := by omega
  simp only [qf, e1, e2, ite_false]; ring

lemma qf_odd (w : ℂ) (j : ℕ) : qf w (2 * j + 1) = (if j = 0 then 1 / 8 else 0) +
    bc (j + 1) * 2 ^ (2 * j + 1) * Lneg (2 * j) w := by
  have e1 : (2 * j + 1 = 1) ↔ j = 0 := by omega
  have e2 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have e4 : 2 * j + 1 - 1 = 2 * j := by omega
  simp only [qf, e1, e2, e3, e4, ite_true]

lemma QK_eq (K : ℕ) (w τ : ℂ) : QK (K + 1) w τ = τ / 8 +
    ∑ j ∈ Finset.range (K + 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) w := by
  rw [QK, sum_range_two_mul]
  simp only [qf_even, qf_odd, zero_mul, zero_add]
  have e : ∀ j ∈ Finset.range (K + 1), ((if j = 0 then (1 / 8 : ℂ) else 0) +
      bc (j + 1) * 2 ^ (2 * j + 1) * Lneg (2 * j) w) * τ ^ (2 * j + 1) =
      (if j = 0 then τ / 8 else 0) + bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) w :=
    fun j _ ↦ by split_ifs with hj <;> simp [hj] <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (K + 1)) 0,
    ite_eq_left (Finset.mem_range.2 (Nat.succ_pos K))]

/-- The amplitude `𝒜(v, τ) = e^{τ/8}·A(v, τ)` of the proof of Lemma P192. -/
def Abig (v : ℝ) (τ : ℂ) : ℂ := cexp (τ / 8) * V189.A1 v τ

/-- `𝔞_k(x) = a₁(x)·e_k(w(x))`. -/
def aB (k : ℕ) (x : ℂ) : ℂ := V189.a1 x * eRec (qf (wL x)) k

lemma Abig_eq {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) (v : ℝ) :
    Abig v τ = V189.a1 v * cexp (QK (K + 1) (wL v) τ) * cexp (RK (K + 2) (wL v) τ) := by
  rw [Abig, V189.A1_eq hτ, QK_eq]
  have hR : V189.Rrem (wL v) τ = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (wL v) + RK (K + 2) (wL v) τ := by
    simp only [RK, show K + 2 - 1 = K + 1 by omega]; ring
  simp only [wL] at hR ⊢
  rw [hR]
  simp only [Complex.exp_add]
  ring


/-! ### Uniform bounds on the line -/

/-- `‖w/(1 − w)‖ ≤ r/(1 − r)` on the line. -/
lemma norm_zeta_le (v : ℝ) : ‖wL v / (1 - wL v)‖ ≤ V189.rL / (1 - V189.rL) := by
  have h1 := V189.one_sub_wL v
  have hr := V189.rL_lt_one
  rw [norm_div]
  have hw : ‖wL v‖ = V189.rL := V189.norm_wL v
  rw [hw]
  exact div_le_div_of_nonneg_left V189.rL_pos.le (by linarith) h1

/-- The bound of `Li_{−n}` on the line. -/
def LB (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1),
  (V189.rL / (1 - V189.rL)) ^ (i + 1) * ‖DN i (fun x ↦ x ^ n) 1‖

lemma norm_Lneg_le (n : ℕ) (v : ℝ) : ‖Lneg n (wL v)‖ ≤ LB n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact norm_zeta_le v

/-- The bound of `q_m` on the line. -/
def QB (m : ℕ) : ℝ := 1 / 8 + ‖bc ((m + 1) / 2)‖ * 2 ^ m * LB (m - 1)

lemma norm_qf_le (m : ℕ) (v : ℝ) : ‖qf (wL v) m‖ ≤ QB m := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
      exact norm_Lneg_le _ v
    · rw [norm_zero]
      have : 0 ≤ LB (m - 1) := Finset.sum_nonneg fun i _ ↦ by
        have := V189.rL_lt_one; have := V189.rL_pos
        have : 0 ≤ V189.rL / (1 - V189.rL) := div_nonneg this.le (by linarith)
        positivity
      positivity

/-- The bound of `Σ_{m<2N} q_mz^m` for `‖z‖ ≤ 2`. -/
def SQ (N : ℕ) : ℝ := ∑ m ∈ Finset.range (2 * N), QB m * 2 ^ m

lemma norm_QK_le (N : ℕ) (v : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖QK N (wL v) z‖ ≤ SQ N := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (norm_qf_le m v)
  · exact norm_qf_le m v

/-! ### Analyticity of the coefficients -/

lemma differentiableAt_eRec {q : ℂ → ℕ → ℂ} {x : ℂ}
    (hq : ∀ m, DifferentiableAt ℂ (fun y ↦ q y m) x) (k : ℕ) :
    DifferentiableAt ℂ (fun y ↦ eRec (q y) k) x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp only [eRec_zero]; fun_prop
    · simp only [eRec_succ]
      refine DifferentiableAt.div_const (DifferentiableAt.fun_sum fun i hi ↦ ?_) _
      have hi' := Finset.mem_range.1 hi
      exact ((differentiableAt_const _).mul (hq (i + 1))).mul (ih (k - i) (by omega))

lemma norm_wL_lt' {x : ℂ} (hx : 0 < (V189.uL x).im) : ‖wL x‖ < 1 := by
  rw [wL, Complex.norm_exp]
  have : (I * V189.uL x).re = -(V189.uL x).im := by simp
  rw [this]; exact Real.exp_lt_one_iff.2 (by linarith)

lemma differentiableAt_Lneg_wL (n : ℕ) {x : ℂ} (hx : 0 < (V189.uL x).im) :
    DifferentiableAt ℂ (fun y ↦ Lneg n (wL y)) x := by
  have h1 : 1 - wL x ≠ 0 := fun h ↦ by
    have := norm_wL_lt' hx; rw [show wL x = 1 by linear_combination -h, norm_one] at this
    exact lt_irrefl _ this
  simp only [Lneg, wL, V189.uL] at h1 ⊢
  fun_prop (disch := exact h1)

lemma differentiableAt_aB (k : ℕ) {x : ℂ} (hx : 0 < (V189.uL x).im) :
    DifferentiableAt ℂ (aB k) x := by
  refine (V189.differentiableAt_a1 hx).mul (differentiableAt_eRec (fun m ↦ ?_) k)
  simp only [qf]
  split_ifs
  · exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (differentiableAt_Lneg_wL _ hx))
  · fun_prop
  · exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (differentiableAt_Lneg_wL _ hx))
  · fun_prop

lemma isOpen_uL : IsOpen {x : ℂ | 0 < (V189.uL x).im} := by
  simp only [V189.uL_im]
  exact isOpen_lt continuous_const (by fun_prop)

lemma analyticAt_aB (k : ℕ) : AnalyticAt ℂ (aB k) 0 :=
  DifferentiableOn.analyticAt (s := {x : ℂ | 0 < (V189.uL x).im})
    (fun _ hx ↦ (differentiableAt_aB k hx).differentiableWithinAt)
    (isOpen_uL.mem_nhds (by simpa [V189.uL_im] using V189.L_pos))

lemma continuous_aB_real (k : ℕ) : Continuous fun v : ℝ ↦ aB k v :=
  continuous_iff_continuousAt.2 fun v ↦
    (differentiableAt_aB k (V189.uL_real_im v)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

/-! ### The expansion of the amplitude -/

lemma iteratedDeriv_expQK (N : ℕ) (w : ℂ) {k : ℕ} (hk : k < 2 * N) :
    iteratedDeriv k (fun τ ↦ cexp (QK N w τ)) 0 = k.factorial * eRec (qf w) k := by
  have h := iteratedDeriv_exp (Q := QK N w) (by unfold QK; fun_prop)
    (q := fun m ↦ if m < 2 * N then qf w m else 0) (fun k ↦ iteratedDeriv_poly _ _ k)
    (by split_ifs <;> simp [qf_zero]) k
  rw [h, eRec_congr k fun m hm ↦ ite_eq_left (show m < 2 * N by omega)]

/-- **The amplitude expansion**: `𝒜(v, τ) = Σ_{k<K} 𝔞_k(v)τ^k + O(|τ|^K)` on the line. -/
lemma amp_bound (K : ℕ) : ∃ CK, ∀ τ ∈ V189.Sec, ‖τ‖ ≤ 1 → ∀ v : ℝ,
    ‖Abig v τ - ∑ k ∈ Finset.range K, aB k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
  set N := K + 1
  set B := Real.exp (SQ N)
  set Ba := Real.exp (-Real.log (1 - V189.rL) / 2)
  set CR := CP191 (K + 2) / (1 - V189.rL) ^ (2 * (K + 2) - 1)
  have hr := V189.rL_lt_one
  have hCR : 0 ≤ CR := by unfold CR CP191 EN; have : 0 < 1 - V189.rL := by linarith
                          positivity
  refine ⟨Ba * (B * (CR * Real.exp CR) + 2 * B), fun τ hτ hτ1 v ↦ ?_⟩
  set f : ℂ → ℂ := fun z ↦ cexp (QK N (wL v) z)
  have hf : Differentiable ℂ f := by unfold f QK; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_QK_le N v hz))
  set R := RK (K + 2) (wL v) τ
  have hR : ‖R‖ ≤ CR * ‖τ‖ ^ K := by
    have h := (lemmaP191 (K := K + 2) (by omega) hτ).2.2.2 (1 - V189.rL) (by linarith) (wL v)
      (V189.norm_wL_lt v).le (V189.one_sub_wL v)
    refine h.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) hτ1 (show K ≤ 2 * (K + 2) - 1 by omega)) hCR
  have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ (norm_nonneg _) hτ1))
  have hsum : ∑ k ∈ Finset.range K, aB k v * τ ^ k =
      V189.a1 v * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQK N _ (by omega), aB]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have e : Abig v τ - ∑ k ∈ Finset.range K, aB k v * τ ^ k = V189.a1 v * (f τ * (cexp R - 1) +
      (f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n)) := by
    rw [Abig_eq hτ K v, hsum]; ring
  rw [e, norm_mul]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K hτ1
  have hE : ‖cexp R - 1‖ ≤ CR * Real.exp CR * ‖τ‖ ^ K := by
    refine (V189.norm_exp_sub_one_le' R).trans ?_
    calc ‖R‖ * Real.exp ‖R‖ ≤ CR * ‖τ‖ ^ K * Real.exp CR := by gcongr
      _ = _ := by ring
  have hfτ := hfB τ (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖V189.a1 v‖ * ‖f τ * (cexp R - 1) + (f τ - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * τ ^ n)‖
      ≤ Ba * (B * (CR * Real.exp CR * ‖τ‖ ^ K) + 2 * B * ‖τ‖ ^ K) := by
        gcongr
        · exact V189.norm_a1_le v
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

/-- The part of a Gaussian-dominated integral outside `[−1, 1]`, to order `T^J`. -/
lemma tail_J {h : ℝ → ℂ} {B c T : ℝ} (hc : 0 < c) (hT : 0 < T) (J : ℕ)
    (hcont : Continuous h) (hb : ∀ v, ‖h v‖ ≤ B * Real.exp (-(c * v ^ 2) / T)) :
    ‖(∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v‖ ≤
      B * (J.factorial * (2 / c) ^ J) * √(2 * π / c) * (T ^ J * √T) := by
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hgi : Integrable fun v : ℝ ↦ B * Real.exp (-(c / T) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul B
  have hi : Integrable h := hgi.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v ↦ (hb v).trans_eq (by congr 2; ring))
  set e0 := Real.exp (-(c / (2 * T)))
  have hg2 : Integrable fun v : ℝ ↦ B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hsplit : (∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v = ∫ v in (Icc (-1 : ℝ) 1)ᶜ, h v := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl measurableSet_Icc hi]
    ring
  rw [hsplit]
  have hpt : ∀ v ∈ (Icc (-1 : ℝ) 1)ᶜ, ‖h v‖ ≤ B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) := by
    intro v hv
    have hv1 : 1 ≤ v ^ 2 := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h <;> nlinarith
    refine (hb v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [div_le_iff₀ hT]
    have : -(c / (2 * T)) * T = -(c / 2) := by field_simp
    have : -(c / (2 * T)) * v ^ 2 * T = -(c / 2) * v ^ 2 := by field_simp
    nlinarith
  calc ‖∫ v in (Icc (-1 : ℝ) 1)ᶜ, h v‖
      ≤ ∫ v in (Icc (-1 : ℝ) 1)ᶜ, B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        norm_integral_le_of_norm_le hg2.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpt)
    _ ≤ ∫ v, B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        setIntegral_le_integral hg2 (ae_of_all _ fun _ ↦ by positivity)
    _ = B * e0 * √(2 * π / c * T) := by
        rw [integral_const_mul, integral_gaussian]; congr 2; field_simp
    _ ≤ B * (J.factorial * (2 / c) ^ J * T ^ J) * (√(2 * π / c) * √T) := by
        rw [Real.sqrt_mul (by positivity)]
        gcongr
        set x := c / (2 * T)
        have hx0 : 0 < x := by positivity
        have h2 := Real.pow_div_factorial_le_exp x hx0.le J
        have hfac : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
        have he : e0 * Real.exp x = 1 := by
          rw [← Real.exp_add]; simp [x]
        have hx : x ^ J * ((2 / c) ^ J * T ^ J) = 1 := by
          rw [← mul_pow, ← mul_pow]; simp only [x]; field_simp; simp
        have hxJ : 0 < x ^ J := by positivity
        have h3 : x ^ J * e0 ≤ J.factorial := by
          rw [div_le_iff₀ hfac] at h2
          have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(c / (2 * T)))).le
          nlinarith
        calc e0 = (x ^ J * e0) * ((2 / c) ^ J * T ^ J) := by
              linear_combination (-e0) * hx
          _ ≤ J.factorial * ((2 / c) ^ J * T ^ J) := by gcongr
          _ = _ := by ring
    _ = _ := by ring


/-! ### Lemma P192 (b) -/

/-- `β = 1 + φ/2 = −Ψ''(0)`. -/
abbrev betaG : ℂ := 1 + (goldenRatio : ℂ) / 2

/-- The coefficients `a_j = c_j/c_0` of Lemma P192 (b), `c_j` those of Lemma P190 for
`Ψ(v) = Φ₁(v + iL) − π²/20` and the amplitude coefficients `𝔞_k`. -/
def aP (j : ℕ) : ℂ := lapCoef V189.Psi1 betaG aB j / V189.a1 0

lemma lapCoef_zero : lapCoef V189.Psi1 betaG aB 0 = V189.a1 0 := by
  simp [lapCoef, lapIdx, lapTerm, qc, tcoef, aB, Finset.filter_singleton, eRec_zero]

lemma a1_zero_ne : V189.a1 0 ≠ 0 := by
  rw [V189.a1_zero]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'

lemma aP_zero : aP 0 = 1 := by rw [aP, lapCoef_zero, div_self a1_zero_ne]

lemma continuous_Abig {τ : ℂ} (hτ : 0 < τ.re) : Continuous fun v : ℝ ↦ Abig v τ :=
  continuous_const.mul (V189.continuous_A1 hτ)

/-- **Lemma P192 (b)** of v190.

[formalises: v190 Lemma P192 (b)]

Scope: `t₀ = 1/2` for every `J`; for `τ = t(1 + iσ)` with `0 < t ≤ 1/2`, `|σ| ≤ 1`,
`g₁(τ) = e^{π²/(20τ)}·(2/√5)^{1/2}·(Σ_{j<J} a_jτ^j + ε)` with `|ε| ≤ Ct^J` (so `≤ C|τ|^J`),
`g₁ = gc 1` the series of Lemma P184. The coefficients are `a_j = c_j/c₀` (`aP`), `c_j` the
coefficients of Lemma P190 (`lapCoef`) for `Ψ(v) = Φ₁(v + iL) − π²/20`, `β = 1 + φ/2` and the
amplitude coefficients `𝔞_k = a₁·e_k(w)` (`aB`); `a₀ = 1` (`aP_zero`). Not formalised: the
identification of the `a_j` with the recipe (R) of Lemma P193 and their values. As in Lemma P189
(c), the formula of Lemma P184 is used on the line `ℝ + iL` directly, and Lemma P190 is applied on
`|v| ≤ 1`. -/
theorem lemmaP192_b (J : ℕ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 1 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
    V189.gc 1 (t * (1 + σ * I)) = cexp (π ^ 2 / (20 * (t * (1 + σ * I)))) *
      (((√(2 / √5) : ℝ) : ℂ) *
        (∑ j ∈ Finset.range J, aP j * (t * (1 + σ * I)) ^ j + ε)) := by
  set T1 : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ τ.re ∧ τ.re ≤ 1 / 2}
  set BA := Real.exp 1 * (Real.exp (-Real.log (1 - V189.rL) / 2) * Real.exp (16 / 3))
  have hSec : ∀ τ ∈ T1, τ ∈ V189.Sec := fun τ h ↦ ⟨h.1, h.2.1.trans
    (le_mul_of_one_le_left h.1.le (Real.one_le_sqrt.2 (by norm_num)))⟩
  have hre2 : ∀ τ ∈ T1, τ.re ≤ 2 * Real.log goldenRatio := fun τ h ↦ by
    linarith [h.2.2, V189.L_ge]
  have hne : ∀ τ ∈ T1, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hn1 : ∀ τ ∈ T1, ‖τ‖ ≤ 1 := fun τ h ↦ by
    have := Complex.norm_le_abs_re_add_abs_im τ
    rw [abs_of_pos h.1] at this; linarith [h.2.1, h.2.2]
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := V189.Psi1) (𝔞 := aB) (A := Abig)
    (β := betaG) (δ := 1) (κ := 0.07) (T := T1) one_pos (by norm_num)
    V189.continuous_Psi1_real.continuousOn (fun k ↦ (continuous_aB_real k).continuousOn)
    V189.analyticAt_Psi1 analyticAt_aB V189.Psi1_zero V189.deriv_Psi1_zero
    V189.deriv2_Psi1_zero hne (fun τ h v hv ↦ V189.re_Psi1_near h.1 h.2.1 hv)
    (fun τ h ↦ (continuous_Abig h.1).continuousOn)
    (fun K ↦ by
      obtain ⟨CK, hCK⟩ := amp_bound K
      exact ⟨CK, fun τ h v _ ↦ hCK τ (hSec τ h) (hn1 τ h) v⟩) J
  set s0 : ℝ := √(2 / √5)
  have hs0 : 0 < s0 := Real.sqrt_pos.2 (by positivity)
  set Ct := BA * (J.factorial * (2 / (1 / 75)) ^ J) * √(2 * π / (1 / 75))
  set K0 := (|C1| + Ct) / (√(2 * π) * s0)
  refine ⟨K0 * 2 ^ J, fun t σ ht ht2 hσ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hτT : τ ∈ T1 := by
    refine ⟨by rw [hre]; exact ht, ?_, by rw [hre]; exact ht2⟩
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg σ]
  have hτ0 := hne τ hτT
  set T := ‖τ‖ with hTdef
  have hTpos : 0 < T := norm_pos_iff.2 hτ0
  have hT2 : T ≤ 2 * t := by
    have := Complex.norm_le_abs_re_add_abs_im τ
    rw [hre, him, abs_mul, abs_of_pos ht] at this; nlinarith [abs_nonneg σ]
  obtain ⟨-, hL⟩ := hC1 τ hτT (hn1 τ hτT)
  rw [← hTdef] at hL
  set h : ℝ → ℂ := fun v ↦ Abig v τ * cexp (V189.Psi1 v / τ) with hh
  have hcont : Continuous h :=
    (continuous_Abig hτT.1).mul (V189.continuous_Psi1_real.div_const τ).cexp
  have h8 : ‖cexp (τ / 8)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by rw [Complex.div_ofNat_re, hre]; linarith)
  have hb : ∀ v, ‖h v‖ ≤ BA * Real.exp (-((1 / 75) * v ^ 2) / T) := fun v ↦ by
    have h3 : ‖cexp (V189.Psi1 v / τ)‖ ≤ Real.exp (-((1 / 75) * v ^ 2) / T) := by
      rw [Complex.norm_exp, show -((1 / 75) * v ^ 2) / T = -(1 / 75) * v ^ 2 / T by ring]
      exact Real.exp_le_exp.2 (V189.re_Psi1_all hτT.1 hτT.2.1 v)
    calc ‖h v‖ = ‖cexp (τ / 8)‖ * ‖V189.A1 v τ‖ * ‖cexp (V189.Psi1 v / τ)‖ := by
          simp only [hh, Abig, norm_mul]
      _ ≤ BA * Real.exp (-((1 / 75) * v ^ 2) / T) :=
          mul_le_mul (mul_le_mul h8 (V189.norm_A1_le (hSec τ hτT) (hre2 τ hτT) v)
            (norm_nonneg _) (Real.exp_pos 1).le) h3 (norm_nonneg _) (by simp only [BA]; positivity)
  have htail := tail_J (by norm_num) hTpos J hcont hb
  have hg : V189.gc 1 τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) *
      (cexp (π ^ 2 / (20 * τ)) * ∫ v, h v) := by
    have e : ∫ v, h v = cexp (τ / 8) * ∫ v, V189.A1 v τ * cexp (V189.Psi1 v / τ) := by
      rw [← integral_const_mul]; congr 1; funext v; simp only [hh, Abig]; ring
    rw [V189.gc_eq_integral_line (by simp) hτT.1 V189.L_pos,
      integral_congr_ae (ae_of_all _ fun v ↦ V189.integrand_eq hτT.1 v), integral_const_mul, e]
    ring
  set P := (2 * π * τ / betaG) ^ (1 / 2 : ℂ)
  set S := ∑ j ∈ Finset.range J, aP j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef V189.Psi1 betaG aB j * τ ^ j = V189.a1 0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aP]; field_simp [a1_zero_ne]
  rw [hS] at hL
  set err := (∫ v, h v) - P * (V189.a1 0 * S) with herrdef
  have herr : ‖err‖ ≤ (|C1| + Ct) * (T ^ J * √T) := by
    have e : err = ((∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v) +
        ((∫ v in (-1 : ℝ)..1, h v) - P * (V189.a1 0 * S)) := by rw [herrdef]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : C1 * (T ^ J * √T) ≤ |C1| * (T ^ J * √T) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hCt : BA * (J.factorial * (2 / (1 / 75)) ^ J) * √(2 * π / (1 / 75)) * (T ^ J * √T) =
      Ct * (T ^ J * √T) := rfl
    rw [hCt] at htail
    linarith
  have hz : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hm := V189.main_const hz
  have hs0c : ((s0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  refine ⟨(2 * π * τ) ^ (-(1 / 2 : ℂ)) * err / (s0 : ℂ), ?_, ?_⟩
  · have h3 : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ = (√(2 * π) * √T)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hs0n : ‖((s0 : ℝ) : ℂ)‖ = s0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hsT : 0 < √T := Real.sqrt_pos.2 hTpos
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have hK0 : 0 ≤ K0 := by positivity
    calc _ = (√(2 * π) * √T)⁻¹ * ‖err‖ / s0 := by rw [norm_div, norm_mul, h3, hs0n]
      _ ≤ (√(2 * π) * √T)⁻¹ * ((|C1| + Ct) * (T ^ J * √T)) / s0 := by gcongr
      _ = K0 * T ^ J := by simp only [K0]; field_simp
      _ ≤ K0 * (2 * t) ^ J := by gcongr
      _ = K0 * 2 ^ J * t ^ J := by ring
  · have key : ((s0 : ℝ) : ℂ) * (S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * err / (s0 : ℂ)) =
        (s0 : ℂ) * S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * err := by field_simp
    rw [hg, show ∫ v, h v = err + P * (V189.a1 0 * S) by rw [herrdef]; ring, key]
    linear_combination (cexp (π ^ 2 / (20 * τ)) * S) * hm

end MockTheta.V190
