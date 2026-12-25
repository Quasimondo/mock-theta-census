module

public import MockTheta.LemmaP189a
public import MockTheta.LemmaP192b
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# v190: Lemma P192 (a), `g_i` in the sector to every order

For `τ = t(1 + iσ)`, `0 < t ≤ 1/20`, `0 ≤ σ ≤ λ = √15` and every `J`:
`g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} b_jτ^j + ε)`, `|ε| ≤ Ct^J`.

The proof of Lemma P189 (a) is repeated with Lemma P190 for Lemma P188 and Lemma P191 for
Lemma P185 (b). In the variable `ξ` of the text (`w = i·e^{iξ}`) the integrand of Lemma P184 is
`G(ξ) = e^{−(ξ − iτ/2)²/(2τ)}/(w; Q)_∞`, holomorphic for `Im ξ > −2t` away from `w = 1`
(`(w; Q)_∞ = (1 − w)(wQ; Q)_∞`, `Fp`). The line `ℝ + it/2` of Lemma P189 (a) is moved, over
`|ξ + π/6| ≤ 1/2`, to the real interval, where `|w| = 1` and the amplitude is
`a(v)·exp(Q(τ))·exp(R_{K+2}(w, τ))` as in Lemma P192 (b), with `|1 − w| ≥ 1/5`
(Lemma P191 on the unit circle). The two vertical sides are `O(e^{−(3/128)/|τ|})` relative to
`e^{iV/(2τ)}` (Lemma P187 (a) and a mean-value bound of `Φ_i` off the real axis), the rest of the
line is `O(|τ|^{J+1/2})` by the Gaussian bound of Lemma P189 (a).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MockTheta.V190

/-! ### The amplitude on the unit circle -/

/-- `a(x) = e^{iξ/2}(1 − w)^{−1/2}`, `ξ = −π/6 + x`, `w = z(x) = i·e^{iξ}`. -/
def a1I (x : ℂ) : ℂ :=
  cexp (I * (((-(π / 6) : ℝ) : ℂ) + x) / 2 - Complex.log (1 - V189.zA x) / 2)

/-- The amplitude `𝒜(v, τ) = e^{τ/8}e^{iξ/2}e^{−Li₂(w)/(2τ)}/(w; Q)_∞` on the unit circle. -/
def AI (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (τ / 8 + I * (((-(π / 6) : ℝ) : ℂ) + v) / 2 - V210.Li2 (V189.zA v) / (2 * τ)) *
    (V189.Fp (V189.zA v) τ)⁻¹

/-- `𝔞_k(x) = a(x)·e_k(z(x))`. -/
def aBI (k : ℕ) (x : ℂ) : ℂ := a1I x * eRec (qf (V189.zA x)) k

lemma zA_ne_one {v : ℝ} (hv : |v| ≤ 1 / 2) : V189.zA v ≠ 1 := fun h ↦ by
  have := (V189.mem_Bd (V189.zA_mem_Bd hv)).2.2
  rw [h, sub_self, norm_zero] at this; linarith

lemma AI_eq {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    AI v τ = a1I v * cexp (QK (K + 1) (V189.zA v) τ) *
      cexp (RK (K + 2) (V189.zA v) τ) := by
  have hD : V189.zA v ∈ V189.Dp := ⟨(V189.norm_zA v).le, zA_ne_one hv⟩
  rw [AI, V189.Fp_eq_Gp hτ hD, V189.Gp, ← Complex.exp_neg, neg_neg, ← Complex.exp_add, a1I,
    QK_eq]
  have hR : V189.Rrem (V189.zA v) τ = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (V189.zA v) +
        RK (K + 2) (V189.zA v) τ := by
    simp only [RK, show K + 2 - 1 = K + 1 by omega]; ring
  rw [hR]
  simp only [← Complex.exp_add]
  congr 1
  ring

/-! ### Uniform bounds for `|v| ≤ 1/2` -/

lemma norm_zetaI_le {v : ℝ} (hv : |v| ≤ 1 / 2) : ‖V189.zA v / (1 - V189.zA v)‖ ≤ 5 := by
  have h1 := (V189.mem_Bd (V189.zA_mem_Bd hv)).2.2
  rw [norm_div, V189.norm_zA, div_le_iff₀ (by linarith)]; linarith

/-- The bound of `Li_{−n}` for `|v| ≤ 1/2`. -/
def LBI (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (5 : ℝ) ^ (i + 1) * ‖DN i (fun x ↦ x ^ n) 1‖

lemma norm_LnegI_le (n : ℕ) {v : ℝ} (hv : |v| ≤ 1 / 2) : ‖Lneg n (V189.zA v)‖ ≤ LBI n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact norm_zetaI_le hv

/-- The bound of `q_m` for `|v| ≤ 1/2`. -/
def QBI (m : ℕ) : ℝ := 1 / 8 + ‖bc ((m + 1) / 2)‖ * 2 ^ m * LBI (m - 1)

lemma LBI_nonneg (n : ℕ) : 0 ≤ LBI n := Finset.sum_nonneg fun _ _ ↦ by positivity

lemma norm_qfI_le (m : ℕ) {v : ℝ} (hv : |v| ≤ 1 / 2) : ‖qf (V189.zA v) m‖ ≤ QBI m := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
      exact norm_LnegI_le _ hv
    · rw [norm_zero]; have := LBI_nonneg (m - 1); positivity

/-- The bound of `Σ_{m<2N} q_mz^m` for `‖z‖ ≤ 2`. -/
def SQI (N : ℕ) : ℝ := ∑ m ∈ Finset.range (2 * N), QBI m * 2 ^ m

lemma norm_QKI_le (N : ℕ) {v : ℝ} (hv : |v| ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖QK N (V189.zA v) z‖ ≤ SQI N := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (norm_qfI_le m hv)
  · exact norm_qfI_le m hv

lemma norm_a1I_le {v : ℝ} (hv : |v| ≤ 1 / 2) : ‖a1I v‖ ≤ Real.exp (Real.log 5 / 2) := by
  rw [a1I, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 := (V189.mem_Bd (V189.zA_mem_Bd hv)).2.2
  have e1 : (I * (((-(π / 6) : ℝ) : ℂ) + (v : ℂ)) / 2).re = 0 := by simp
  have e2 : (Complex.log (1 - V189.zA v) / 2).re = Real.log ‖1 - V189.zA v‖ / 2 := by
    simp [Complex.log_re]
  rw [sub_re, e1, e2]
  have : Real.log (1 / 5) ≤ Real.log ‖1 - V189.zA v‖ := Real.log_le_log (by norm_num) h1
  rw [one_div, Real.log_inv] at this
  linarith

/-- **The amplitude expansion** on the unit circle: `𝒜(v, τ) = Σ_{k<K} 𝔞_k(v)τ^k + O(|τ|^K)`. -/
lemma amp_boundI (K : ℕ) : ∃ CK, ∀ τ ∈ V189.Sec, ‖τ‖ ≤ 1 → ∀ v : ℝ, |v| ≤ 1 / 2 →
    ‖AI v τ - ∑ k ∈ Finset.range K, aBI k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
  set N := K + 1
  set B := Real.exp (SQI N)
  set Ba := Real.exp (Real.log 5 / 2)
  set CR := CP191 (K + 2) / (1 / 5 : ℝ) ^ (2 * (K + 2) - 1)
  have hCR : 0 ≤ CR := by unfold CR CP191 EN; positivity
  refine ⟨Ba * (B * (CR * Real.exp CR) + 2 * B), fun τ hτ hτ1 v hv ↦ ?_⟩
  set f : ℂ → ℂ := fun z ↦ cexp (QK N (V189.zA v) z)
  have hf : Differentiable ℂ f := by unfold f QK; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_QKI_le N hv hz))
  set R := RK (K + 2) (V189.zA v) τ
  have hR : ‖R‖ ≤ CR * ‖τ‖ ^ K := by
    have h := (lemmaP191 (K := K + 2) (by omega) hτ).2.2.2 (1 / 5) (by norm_num) (V189.zA v)
      (V189.norm_zA v).le (V189.mem_Bd (V189.zA_mem_Bd hv)).2.2
    refine h.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) hτ1 (show K ≤ 2 * (K + 2) - 1 by omega)) hCR
  have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ (norm_nonneg _) hτ1))
  have hsum : ∑ k ∈ Finset.range K, aBI k v * τ ^ k =
      a1I v * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQK N _ (by omega), aBI]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have e : AI v τ - ∑ k ∈ Finset.range K, aBI k v * τ ^ k = a1I v * (f τ * (cexp R - 1) +
      (f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n)) := by
    rw [AI_eq hτ K hv, hsum]; ring
  rw [e, norm_mul]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K hτ1
  have hE : ‖cexp R - 1‖ ≤ CR * Real.exp CR * ‖τ‖ ^ K := by
    refine (V189.norm_exp_sub_one_le' R).trans ?_
    calc ‖R‖ * Real.exp ‖R‖ ≤ CR * ‖τ‖ ^ K * Real.exp CR := by gcongr
      _ = _ := by ring
  have hfτ := hfB τ (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖a1I v‖ * ‖f τ * (cexp R - 1) + (f τ - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * τ ^ n)‖
      ≤ Ba * (B * (CR * Real.exp CR * ‖τ‖ ^ K) + 2 * B * ‖τ‖ ^ K) := by
        gcongr
        · exact norm_a1I_le hv
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

/-! ### Analyticity and continuity -/

lemma isOpen_zA : IsOpen {x : ℂ | V189.zA x ∈ V189.Uslit} :=
  V189.isOpen_Ud.preimage V189.continuous_zA

lemma differentiableAt_aBI (k : ℕ) {x : ℂ} (hx : V189.zA x ∈ V189.Uslit) :
    DifferentiableAt ℂ (aBI k) x := by
  have hs : 1 - V189.zA x ∈ slitPlane := hx
  have h1 : 1 - V189.zA x ≠ 0 := slitPlane_ne_zero hs
  have ha : DifferentiableAt ℂ a1I x := by
    unfold a1I
    have : DifferentiableAt ℂ (fun y ↦ Complex.log (1 - V189.zA y)) x :=
      ((differentiableAt_const _).sub (by unfold V189.zA; fun_prop)).clog hs
    fun_prop
  refine ha.mul (differentiableAt_eRec (fun m ↦ ?_) k)
  have hL : ∀ n, DifferentiableAt ℂ (fun y ↦ Lneg n (V189.zA y)) x := fun n ↦ by
    simp only [Lneg, V189.zA] at h1 ⊢
    fun_prop (disch := exact h1)
  simp only [qf]
  split_ifs
  · exact (differentiableAt_const _).add ((differentiableAt_const _).mul (hL _))
  · fun_prop
  · exact (differentiableAt_const _).add ((differentiableAt_const _).mul (hL _))
  · fun_prop

lemma analyticAt_aBI (k : ℕ) : AnalyticAt ℂ (aBI k) 0 :=
  DifferentiableOn.analyticAt (s := {x : ℂ | V189.zA x ∈ V189.Uslit})
    (fun _ hx ↦ (differentiableAt_aBI k hx).differentiableWithinAt)
    (isOpen_zA.mem_nhds (by
      change V189.zA 0 ∈ V189.Uslit; rw [V189.zA_zero]; exact (V189.mem_Bd V189.ePi3_mem).1))

lemma continuousOn_aBI (k : ℕ) :
    ContinuousOn (fun v : ℝ ↦ aBI k v) (Icc (-(1 / 2)) (1 / 2)) := fun _ hv ↦
  ((differentiableAt_aBI k (V189.mem_Bd (V189.zA_mem_Bd (abs_le.2 hv))).1).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-! ### The integrand in the variable `ξ` -/

lemma norm_one_sub_pow_ge' {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) : 1 - ‖Q‖ ≤ ‖1 - Q ^ (m + 1)‖ := by
  have h1 : ‖Q‖ ^ (m + 1) ≤ ‖Q‖ := pow_le_of_le_one (norm_nonneg _) hQ.le (by omega)
  have h2 := norm_sub_norm_le (1 : ℂ) (Q ^ (m + 1))
  rw [norm_one, norm_pow] at h2
  linarith

lemma differentiableOn_logPoch' {τ : ℂ} (hτ : 0 < τ.re) :
    DifferentiableOn ℂ (fun z ↦ V210.logPoch z τ) (ball 0 1) := by
  intro z0 hz0
  have hz0' : ‖z0‖ < 1 := by simpa using hz0
  set r := (‖z0‖ + 1) / 2
  have hr1 : r < 1 := by simp only [r]; linarith
  have hr0 : 0 ≤ r := by positivity
  have hQ := V210.norm_q_lt hτ
  have hd : DifferentiableOn ℂ (fun z ↦ V210.logPoch z τ) (ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ ↦ r ^ (m + 1) / (1 - ‖cexp (-2 * τ)‖))
      (((summable_geometric_of_lt_one hr0 hr1).mul_left (r / (1 - ‖cexp (-2 * τ)‖))).congr
        fun m ↦ by rw [pow_succ]; ring) (fun m ↦ by
          have : ((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1)) ≠ 0 := mul_ne_zero
            (V210.succ_ne m) (fun h ↦ by
              have := norm_one_sub_pow_ge' hQ m; rw [h, norm_zero] at this; linarith)
          fun_prop (disch := exact this)) isOpen_ball fun m z hz ↦ ?_
    have hz' : ‖z‖ ≤ r := by simpa using (mem_ball_zero_iff.1 hz).le
    rw [norm_div, norm_pow, norm_mul]
    have h1 : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    have h2 := norm_one_sub_pow_ge' hQ m
    have h3 : 0 < 1 - ‖cexp (-2 * τ)‖ := by linarith
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) h3]
    calc ‖z‖ ^ (m + 1) * (1 - ‖cexp (-2 * τ)‖) ≤ r ^ (m + 1) * (1 - ‖cexp (-2 * τ)‖) := by
          gcongr
      _ ≤ r ^ (m + 1) * (‖(m : ℂ) + 1‖ * ‖1 - cexp (-2 * τ) ^ (m + 1)‖) := by
          gcongr; nlinarith
  exact (hd z0 (by rw [mem_ball_zero_iff]; simp only [r]; linarith)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; simp only [r]; linarith)))


/-- `G(ξ) = e^{−(ξ − iτ/2)²/(2τ)}/(w; Q)_∞`, `w = i·e^{iξ}`, with `(w; Q)_∞ = (1 − w)(wQ; Q)_∞`. -/
def Gx (τ ξ : ℂ) : ℂ := cexp (-(ξ - I * τ / 2) ^ 2 / (2 * τ)) * (V189.Fp (I * cexp (I * ξ)) τ)⁻¹

lemma Fp_eq_exp {τ : ℂ} (hτ : τ ∈ V189.Sec) {z : ℂ} (hz : ‖z‖ < 1) :
    V189.Fp z τ = cexp (-V210.logPoch z τ) :=
  (V189.hasProd_Fp hτ hz.le).unique (V210.hasProd_q hz (V189.norm_Q_lt hτ.1))

lemma differentiableAt_Fp {τ : ℂ} (hτ : 0 < τ.re) {z : ℂ} (hz : ‖z * cexp (-2 * τ)‖ < 1) :
    DifferentiableAt ℂ (fun y ↦ V189.Fp y τ) z := by
  have hb : z * cexp (-2 * τ) ∈ Metric.ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff]
  have hL : DifferentiableAt ℂ (fun y ↦ V210.logPoch y τ) (z * cexp (-2 * τ)) :=
    (differentiableOn_logPoch' hτ _ hb).differentiableAt (Metric.isOpen_ball.mem_nhds hb)
  have hL' : DifferentiableAt ℂ (fun y ↦ V210.logPoch (y * cexp (-2 * τ)) τ) z :=
    DifferentiableAt.comp (g := fun y ↦ V210.logPoch y τ) z hL (by fun_prop)
  unfold V189.Fp
  exact (differentiableAt_const _ |>.sub differentiableAt_id).mul hL'.neg.cexp

lemma Fp_ne_zero {τ : ℂ} {z : ℂ} (hz : z ≠ 1) : V189.Fp z τ ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 (Ne.symm hz)) (Complex.exp_ne_zero _)

/-- On the rectangle, `w = e^{−y}z(x + π/6)` lies in the disc `Bd` and `|w| = e^{−y}`. -/
lemma w_rect {x y : ℝ} (hx : |x + π / 6| ≤ 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 40) :
    I * cexp (I * ((x : ℂ) + y * I)) ∈ V189.Bd ∧
      ‖I * cexp (I * ((x : ℂ) + y * I))‖ = Real.exp (-y) := by
  have e : I * cexp (I * ((x : ℂ) + y * I)) = (Real.exp (-y) : ℂ) * V189.zA (x + π / 6 : ℝ) := by
    rw [V189.zA, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring_nf; rw [I_sq]; ring
  rw [e]
  have hz := V189.norm_zA (x + π / 6)
  refine ⟨?_, by rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]⟩
  have h1 := V189.zA_near (v := x + π / 6) hx
  have h2 : ‖(Real.exp (-y) : ℂ) * V189.zA (x + π / 6 : ℝ) - V189.zA (x + π / 6 : ℝ)‖ ≤ y := by
    rw [← sub_one_mul, norm_mul, hz, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
        linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hy0)])]
    linarith [Real.add_one_le_exp (-y)]
  simp only [V189.Bd, Metric.mem_closedBall, dist_eq_norm]
  have := norm_add_le ((Real.exp (-y) : ℂ) * V189.zA (x + π / 6 : ℝ) - V189.zA (x + π / 6 : ℝ))
    (V189.zA (x + π / 6 : ℝ) - V189.ePi3)
  rw [sub_add_sub_cancel] at this
  linarith

lemma differentiableAt_Gx {τ : ℂ} (hτ : 0 < τ.re) {ξ : ℂ}
    (hQ : ‖I * cexp (I * ξ) * cexp (-2 * τ)‖ < 1) (h1 : I * cexp (I * ξ) ≠ 1) :
    DifferentiableAt ℂ (Gx τ) ξ := by
  have hF : DifferentiableAt ℂ (fun ξ ↦ V189.Fp (I * cexp (I * ξ)) τ) ξ :=
    DifferentiableAt.comp (g := fun y ↦ V189.Fp y τ) ξ (differentiableAt_Fp hτ hQ) (by fun_prop)
  have hτ0 : (2 : ℂ) * τ ≠ 0 := mul_ne_zero two_ne_zero fun h ↦ by simp [h] at hτ
  unfold Gx
  exact (by fun_prop : DifferentiableAt ℂ (fun ξ ↦ cexp (-(ξ - I * τ / 2) ^ 2 / (2 * τ))) ξ).mul
    (hF.inv (Fp_ne_zero h1))

/-- `G` on the real interval: `e^{iV/(2τ)}·𝒜(v, τ)·e^{Ψ(v)/τ}`. -/
lemma Gx_real {τ : ℂ} (hτ : 0 < τ.re) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    Gx τ (((-(π / 6) : ℝ) : ℂ) + v) =
      cexp (V210.Vcl / 2 * I / τ) * (AI v τ * cexp (V189.PsiA v / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [V189.PsiA_real hv, Gx, AI]
  change _ * (V189.Fp (V189.zA v) τ)⁻¹ = _
  simp only [V189.PhiI]
  change _ = _ * (_ * _ * cexp ((-(((-(π / 6) : ℝ) : ℂ) + v) ^ 2 / 2 +
    V210.Li2 (V189.zA v) / 2 - V210.Vcl / 2 * I) / τ))
  have e : cexp (-((((-(π / 6) : ℝ) : ℂ) + v) - I * τ / 2) ^ 2 / (2 * τ)) =
      cexp (V210.Vcl / 2 * I / τ) * cexp (τ / 8 + I * (((-(π / 6) : ℝ) : ℂ) + v) / 2 -
        V210.Li2 (V189.zA v) / (2 * τ)) * cexp ((-(((-(π / 6) : ℝ) : ℂ) + v) ^ 2 / 2 +
          V210.Li2 (V189.zA v) / 2 - V210.Vcl / 2 * I) / τ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e]; ring

/-- `G` on the line `ℝ + it/2`: the integrand of Lemma P189 (a) at `v = s + π/6 + tσ/2`. -/
lemma Gx_line' {t σ : ℝ} (ht : 0 < t) (hσ : t * (1 + σ * I) ∈ V189.Sec) (s : ℝ) :
    Gx (t * (1 + σ * I)) ((s : ℂ) + ((t / 2 : ℝ) : ℂ) * I) =
      cexp (V210.Vcl / 2 * I / (t * (1 + σ * I))) *
        (V189.AA (s + π / 6 + t * σ / 2) (t * (1 + σ * I)) *
          cexp ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + ((s + π / 6 + t * σ / 2 : ℝ) : ℂ)) -
            V210.Vcl / 2 * I) / (t * (1 + σ * I)))) := by
  set τ : ℂ := t * (1 + σ * I) with hτdef
  set v : ℝ := s + π / 6 + t * σ / 2
  have hre : τ.re = t := by simp [τ]
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; linarith
  set w := cexp (-τ / 2) * V189.zA v with hwdef
  have hw : I * cexp (I * ((s : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) = w := by
    rw [hwdef, V189.zA, ← mul_assoc, mul_comm (cexp _) I, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [v, τ]; push_cast; ring_nf; rw [I_sq]; ring
  have hwn : ‖w‖ < 1 := by
    rw [hwdef, V189.norm_w_le τ (V189.norm_zA v), hre]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hu : (s : ℂ) + ((t / 2 : ℝ) : ℂ) * I - I * τ / 2 = ((-(π / 6) : ℝ) : ℂ) + (v : ℂ) := by
    simp only [v, τ]; push_cast; ring_nf; rw [I_sq]; ring
  rw [Gx, hw, hu, Fp_eq_exp hσ hwn, ← Complex.exp_neg, neg_neg, V189.AA, ← hwdef]
  simp only [V189.PhiI]
  change _ = _ * (_ * cexp ((-(((-(π / 6) : ℝ) : ℂ) + (v : ℂ)) ^ 2 / 2 +
    V210.Li2 (V189.zA v) / 2 - V210.Vcl / 2 * I) / τ))
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

lemma Gx_line {t σ : ℝ} (ht : 0 < t) (hσ : t * (1 + σ * I) ∈ V189.Sec) (y : ℝ) :
    Gx (t * (1 + σ * I)) (((y - π / 6 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) =
      cexp (V210.Vcl / 2 * I / (t * (1 + σ * I))) *
        (V189.AA (y + t * σ / 2) (t * (1 + σ * I)) *
          cexp ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + ((y + t * σ / 2 : ℝ) : ℂ)) -
            V210.Vcl / 2 * I) / (t * (1 + σ * I)))) := by
  rw [Gx_line' ht hσ]
  have e : y - π / 6 + π / 6 + t * σ / 2 = y + t * σ / 2 := by ring
  rw [e]

/-! ### The tail and the sides -/

lemma expNeg_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (N : ℕ) :
    Real.exp (-(c / T)) ≤ N.factorial * (T / c) ^ N := by
  have h := Real.pow_div_factorial_le_exp (c / T) (by positivity) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have he : Real.exp (-(c / T)) * Real.exp (c / T) = 1 := by rw [← Real.exp_add]; simp
  have hx : (c / T) ^ N * (T / c) ^ N = 1 := by rw [← mul_pow]; field_simp; simp
  rw [div_le_iff₀ hf] at h
  have h0 := Real.exp_pos (-(c / T))
  have h1 : (c / T) ^ N * Real.exp (-(c / T)) ≤ N.factorial := by nlinarith
  calc Real.exp (-(c / T)) = ((c / T) ^ N * Real.exp (-(c / T))) * (T / c) ^ N := by
        linear_combination (-Real.exp (-(c / T))) * hx
    _ ≤ _ := by gcongr

/-- The part of the integral outside `[−1/2, 1/2]`, to the order `T^J√T`. -/
lemma tail_Jh {h : ℝ → ℂ} {B c T : ℝ} (hc : 0 < c) (hT : 0 < T) (J : ℕ)
    (hcont : Continuous h) (hb : ∀ v, ‖h v‖ ≤ B / T ^ 2 * Real.exp (-(c * v ^ 2) / T)) :
    ‖(∫ v, h v) - ∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v‖ ≤
      B * ((J + 2).factorial * (8 / c) ^ (J + 2)) * √(2 * π / c) * (T ^ J * √T) := by
  have h0 : 0 ≤ B / T ^ 2 :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)
  set B' := B / T ^ 2
  have hgi : Integrable fun v : ℝ ↦ B' * Real.exp (-(c / T) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul B'
  have hi : Integrable h := hgi.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v ↦ (hb v).trans_eq (by congr 2; ring))
  set e0 := Real.exp (-(c / (8 * T)))
  have hg2 : Integrable fun v : ℝ ↦ B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hsplit : (∫ v, h v) - ∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v =
      ∫ v in (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ, h v := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl measurableSet_Icc hi]
    ring
  rw [hsplit]
  have hpt : ∀ v ∈ (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ,
      ‖h v‖ ≤ B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) := by
    intro v hv
    have hv1 : 1 / 4 ≤ v ^ 2 := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h <;> nlinarith
    refine (hb v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [div_le_iff₀ hT]
    have : -(c / (8 * T)) * T = -(c / 8) := by field_simp
    have : -(c / (2 * T)) * v ^ 2 * T = -(c / 2) * v ^ 2 := by field_simp
    nlinarith
  have he0 : e0 ≤ (J + 2).factorial * (8 / c) ^ (J + 2) * T ^ (J + 2) := by
    have := expNeg_le (c := c / 8) (T := T) (by positivity) hT (J + 2)
    rw [show c / 8 / T = c / (8 * T) by field_simp] at this
    refine this.trans_eq ?_
    rw [show T / (c / 8) = 8 / c * T by field_simp, mul_pow, mul_assoc]
  calc ‖∫ v in (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ, h v‖
      ≤ ∫ v in (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ, B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        norm_integral_le_of_norm_le hg2.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpt)
    _ ≤ ∫ v, B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        setIntegral_le_integral hg2 (ae_of_all _ fun _ ↦ by positivity)
    _ = B' * e0 * √(2 * π / c * T) := by
        rw [integral_const_mul, integral_gaussian]; congr 2; field_simp
    _ ≤ B / T ^ 2 * ((J + 2).factorial * (8 / c) ^ (J + 2) * T ^ (J + 2)) *
          (√(2 * π / c) * √T) := by
        rw [Real.sqrt_mul (by positivity)]; gcongr
    _ = _ := by field_simp; ring

/-- The two vertical sides: `|G(x₀ + iy)| ≤ |e^{iV/(2τ)}|·e^{K − (3/128)/|τ|}` for
`x₀ = −π/6 ± 1/2`, `0 ≤ y ≤ t/2`. -/
lemma side_boundI : ∃ K2, ∀ τ ∈ V189.TA, ∀ x0 : ℝ, (x0 + π / 6) ^ 2 = 1 / 4 → ∀ y : ℝ,
    0 ≤ y → y ≤ τ.re / 2 →
    ‖Gx τ ((x0 : ℂ) + y * I)‖ ≤
      ‖cexp (V210.Vcl / 2 * I / τ)‖ * Real.exp (K2 - (3 / 128) / ‖τ‖) := by
  obtain ⟨M0', hM0'⟩ := V189.isCompact_Bd.exists_bound_of_continuousOn
    V189.continuousOn_log_one_sub
  set M0 := max M0' 0
  have hM0 : ∀ ξ ∈ V189.Bd, ‖Complex.log (1 - ξ)‖ ≤ M0 :=
    fun ξ h ↦ (hM0' ξ h).trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := le_max_right _ _
  set Mφ := 2 + M0 / 2
  refine ⟨1 / 8 + M0 / 2 + 16 / 3 + Mφ / 2, fun τ hτ x0 hx0 y hy0 hy ↦ ?_⟩
  have hSec := V189.TA_sec hτ
  have hτ0 := V189.TA_ne hτ
  have hN : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hN5 := V189.TA_norm_le' hτ
  have ht := hτ.1
  have ht20 := hτ.2.2.2
  have htN : τ.re ≤ ‖τ‖ := Complex.re_le_norm τ
  have hx : |x0 + π / 6| ≤ 1 / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hx0]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hy40 : y ≤ 1 / 40 := by linarith
  set ξ : ℂ := (x0 : ℂ) + y * I
  set z := I * cexp (I * ξ)
  obtain ⟨hzB, hzn⟩ := w_rect hx hy0 hy40
  obtain ⟨hzU, -, hz1⟩ := V189.mem_Bd hzB
  have hzle : ‖z‖ ≤ 1 := by
    rw [hzn]; exact Real.exp_le_one_iff.2 (by linarith)
  have hzne : z ≠ 1 := fun h ↦ by
    have h' : (1 : ℝ) / 5 ≤ ‖1 - z‖ := hz1
    rw [h, sub_self, norm_zero] at h'; linarith
  -- the form of `G`
  have e : Gx τ ξ = cexp (V210.Vcl / 2 * I / τ) * cexp ((V189.PhiI ξ - V210.Vcl / 2 * I) / τ +
      I * ξ / 2 + τ / 8 - Complex.log (1 - z) / 2 + V189.Rrem z τ) := by
    rw [Gx, V189.Fp_eq_Gp hSec ⟨hzle, hzne⟩, V189.Gp, ← Complex.exp_neg, neg_neg,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [V189.PhiI, z]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e, norm_mul, Complex.norm_exp (_ + _)]
  gcongr
  -- the mean-value bound of `Φ_i` on the vertical segment
  have hseg : ‖V189.PhiI ξ - V189.PhiI x0‖ ≤ Mφ * y := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) y, I * cexp (I * ((x0 : ℂ) + s * I)) ∈ V189.Bd :=
      fun s hs ↦ (w_rect hx hs.1 (by linarith [hs.2])).1
    have hPI : ∀ s ∈ Icc (0 : ℝ) y,
        V189.PhiI ((x0 : ℂ) + s * I) = V189.PhiIc ((x0 : ℂ) + s * I) := fun s hs ↦ by
      have h1 := (V189.mem_Bd (hmem s hs)).2.2
      refine (V189.PhiIc_eq (by simpa using hs.1) fun h ↦ ?_).symm
      rw [h, sub_self, norm_zero] at h1; linarith
    have hd : ∀ s ∈ Icc (0 : ℝ) y, HasDerivWithinAt (fun s : ℝ ↦ V189.PhiIc ((x0 : ℂ) + s * I))
        (V189.PhiI' ((x0 : ℂ) + s * I) * I) (Icc 0 y) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (x0 : ℂ) + s * I) I s := by
        have := ((hasDerivAt_id (s : ℂ)).comp_ofReal).mul_const I
        simpa using this.const_add (x0 : ℂ)
      exact ((V189.hasDerivAt_PhiIc (V189.mem_Bd (hmem s hs)).1).comp s h1).hasDerivWithinAt
    have hbd : ∀ s ∈ Ico (0 : ℝ) y, ‖V189.PhiI' ((x0 : ℂ) + s * I) * I‖ ≤ Mφ := fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) y := Ico_subset_Icc_self hs
      rw [norm_mul, Complex.norm_I, mul_one, V189.PhiI']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have hu : ‖(x0 : ℂ) + s * I‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs'.1]
        have := abs_le.1 hx
        have hp := Real.pi_lt_d2
        have hp0 := Real.pi_pos
        have : |x0| ≤ π / 6 + 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [hs'.2]
      have hl := hM0 _ (hmem s hs')
      simp only [Mφ]; linarith
    have := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd y (right_mem_Icc.2 hy0)
    rw [hPI y (right_mem_Icc.2 hy0), show V189.PhiI x0 = V189.PhiIc ((x0 : ℂ) + (0 : ℝ) * I) by
      rw [← hPI 0 (left_mem_Icc.2 hy0)]; simp]
    simpa using this
  have hre0 : ((V189.PhiI x0 - V210.Vcl / 2 * I) / τ).re ≤ -(3 / 128) / ‖τ‖ := by
    have h := V189.re_shift_le hτ (x0 + π / 6)
    have e1 : (((-(π / 6) : ℝ) : ℂ) + ((x0 + π / 6 : ℝ) : ℂ)) = (x0 : ℂ) := by push_cast; ring
    rw [e1, hx0] at h
    linarith [show -(3 / 32) * (1 / 4 : ℝ) / ‖τ‖ = -(3 / 128) / ‖τ‖ by ring]
  have hre1 : ((V189.PhiI ξ - V210.Vcl / 2 * I) / τ).re ≤ -(3 / 128) / ‖τ‖ + Mφ / 2 := by
    have e2 : (V189.PhiI ξ - V210.Vcl / 2 * I) / τ = (V189.PhiI x0 - V210.Vcl / 2 * I) / τ +
        (V189.PhiI ξ - V189.PhiI x0) / τ := by field_simp; ring
    rw [e2, add_re]
    have h3 : ((V189.PhiI ξ - V189.PhiI x0) / τ).re ≤ Mφ / 2 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, div_le_iff₀ hN]
      have : 0 ≤ Mφ := by positivity
      nlinarith
    linarith
  have hre2 : (I * ξ / 2).re ≤ 0 := by simp [ξ]; linarith
  have hre3 : (τ / 8).re ≤ 1 / 8 := by rw [Complex.div_ofNat_re]; linarith
  have hre4 : (-(Complex.log (1 - z) / 2)).re ≤ M0 / 2 := by
    have := (Complex.re_le_norm _).trans (le_of_eq (norm_neg (Complex.log (1 - z) / 2)))
    rw [norm_div, Complex.norm_ofNat] at this
    linarith [hM0 z hzB]
  have hre5 : (V189.Rrem z τ).re ≤ 16 / 3 := by
    refine (Complex.re_le_norm _).trans ((V189.norm_Rrem_le hSec hzle hzne).trans ?_)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  simp only [add_re, sub_re] at hre4 ⊢
  rw [neg_re] at hre4
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hre1 hre2) hre3) hre4) hre5
  exact le_trans (le_of_eq (by ring)) (hsum.trans (le_of_eq (by ring)))

lemma continuousOn_AI {τ : ℂ} (hτ : 0 < τ.re) :
    ContinuousOn (fun v : ℝ ↦ AI v τ) (Icc (-(1 / 2)) (1 / 2)) := by
  have h2 : Continuous fun v : ℝ ↦ V210.Li2 (V189.zA v) :=
    V189.continuousOn_Li2.comp_continuous (V189.continuous_zA.comp Complex.continuous_ofReal)
      fun v ↦ by simp only [mem_closedBall, dist_zero_right]; rw [V189.norm_zA]
  have hF : ContinuousOn (fun v : ℝ ↦ (V189.Fp (V189.zA v) τ)⁻¹) (Icc (-(1 / 2)) (1 / 2)) :=
    fun v hv ↦ by
      have hQ : ‖V189.zA v * cexp (-2 * τ)‖ < 1 := by
        rw [norm_mul, V189.norm_zA, one_mul]; exact V189.norm_Q_lt hτ
      exact ((((differentiableAt_Fp hτ hQ).continuousAt.comp
        V189.continuous_zA.continuousAt).comp Complex.continuous_ofReal.continuousAt).inv₀
        (Fp_ne_zero (zA_ne_one (abs_le.2 hv)))).continuousWithinAt
  unfold AI
  exact (Continuous.continuousOn (by fun_prop)).mul hF

/-! ### The constant -/

/-- The coefficients `b_j = c_j/c₀` of Lemma P190 at the saddle `−π/6` of `Φ_i`. -/
def bP (j : ℕ) : ℂ := lapCoef V189.PsiA V189.βA aBI j / a1I 0

lemma a1I_zero : a1I 0 = V189.aA 0 := by
  have hp := Real.pi_pos
  rw [V189.aA_zero, a1I, V189.zA_zero, V189.ePi3, V189.one_sub_w0,
    Complex.log_exp (by simp; linarith) (by simp; linarith)]
  congr 1; push_cast; ring

lemma a1I_zero_ne : a1I 0 ≠ 0 := Complex.exp_ne_zero _

lemma lapCoef_zeroI : lapCoef V189.PsiA V189.βA aBI 0 = a1I 0 := by
  simp [lapCoef, lapIdx, lapTerm, qc, tcoef, aBI, Finset.filter_singleton, eRec_zero]

lemma bP_zero : bP 0 = 1 := by rw [bP, lapCoef_zeroI, div_self a1I_zero_ne]

/-! ### Lemma P192 (a) -/

/-- **Lemma P192 (a)** of v190.

[formalises: v190 Lemma P192 (a)]

Scope: `t₀ = 1/20`; for `τ = t(1 + iσ)` with `0 < t ≤ 1/20`, `0 ≤ σ ≤ λ = √15` and every `J`,
`g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} b_jτ^j + ε)` with `|ε| ≤ C·t^J`; `g_i = gc i` the
series, `V = Cl₂(π/3)` (`Vcl`). The `b_j` are the coefficients of Lemma P190 (`lapCoef`) for
`Ψ(v) = Φ_i(−π/6 + v) − iV/2`, `β = (√3/2)e^{iπ/6}` and the amplitude coefficients
`𝔞_k = a·e_k(w)` (`aBI`), divided by `c₀ = e^{iπ/12}`; `b₀ = 1` (`bP_zero`). Not formalised: the
identification of the `b_j` with the recipe (R) of Lemma P193 and their values. The contour is
the one of the text (the line `ℝ + it/2` of Lemma P189 (a), its part over `|ξ + π/6| ≤ 1/2`
replaced by the real interval and two vertical segments); Lemma P190 is applied with `κ = 3/32`
on `|v| ≤ 1/2`. -/
theorem lemmaP192_a (J : ℕ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → 0 ≤ σ → σ ≤ √15 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
    V189.gc I (t * (1 + σ * I)) = cexp (I * V210.Vcl / (2 * (t * (1 + σ * I)))) *
      (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, bP j * (t * (1 + σ * I)) ^ j + ε)) := by
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := V189.PsiA) (𝔞 := aBI) (A := AI) (β := V189.βA)
    (δ := 1 / 2) (κ := 3 / 32) (T := V189.TA) (by norm_num) (by norm_num)
    V189.continuousOn_PsiA continuousOn_aBI V189.analyticAt_PsiA analyticAt_aBI
    V189.PsiA_zero V189.deriv_PsiA_zero V189.deriv2_PsiA_zero (fun _ h ↦ V189.TA_ne h)
    (fun _ h _ hv ↦ V189.re_PsiA h hv) (fun _ h ↦ continuousOn_AI h.1)
    (fun K ↦ by
      obtain ⟨CK, hCK⟩ := amp_boundI K
      exact ⟨CK, fun τ h v hv ↦ hCK τ (V189.TA_sec h) (by linarith [V189.TA_norm_le' h]) v hv⟩) J
  obtain ⟨K2, hK2⟩ := side_boundI
  set B0 := Real.exp (41 / 6) * 32 * Real.exp 1 with hB0
  set Ct := B0 * ((J + 2).factorial * (8 / (3 / 64)) ^ (J + 2)) * √(2 * π / (3 / 64))
  set Cs := 2 * Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1)) with hCs
  set s3 : ℝ := √(2 / √3)
  have hs3 : 0 < s3 := Real.sqrt_pos.2 (by positivity)
  set K0 := (|C1| + Ct + Cs) / (√(2 * π) * s3)
  refine ⟨K0 * 4 ^ J, fun t σ ht ht20 hσ0 hσ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hτT : τ ∈ V189.TA := ⟨by rw [hre]; exact ht, by rw [him]; positivity,
    by rw [him, hre]; nlinarith, by rw [hre]; exact ht20⟩
  have hSec := V189.TA_sec hτT
  have hτ0 := V189.TA_ne hτT
  set N := ‖τ‖ with hNdef
  have hN : 0 < N := norm_pos_iff.2 hτ0
  have hN4 : N ≤ 4 * t := hre ▸ V189.TA_norm_le hτT
  have hN1 : N ≤ 1 := by linarith [V189.TA_norm_le' hτT]
  have htN : t ≤ N := hre ▸ Complex.re_le_norm τ
  have hσ2 : σ ^ 2 ≤ 15 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)]
  set E := cexp (V210.Vcl / 2 * I / τ) with hEdef
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
  set q : ℝ := t / 2 with hq
  have hNJ : 0 ≤ N ^ J * √N := by positivity
  -- the line `ℝ + it/2`
  set F : ℝ → ℂ := fun y ↦ Gx τ (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I) with hF
  set h : ℝ → ℂ := fun v ↦ V189.AA v τ *
    cexp ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I) / τ) with hh
  have hFh : ∀ y, F y = E * h (y + t * σ / 2) := fun y ↦ Gx_line ht hSec y
  have hg : V189.gc I τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * (E * ∫ v, h v) := by
    rw [(V189.lemmaP184 (c := I) (by simp) hτT.1).1]
    congr 1
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_add_left_eq_self _ (-(π / 6))]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    exact V189.integrand_eqA hτT.1 v
  have hFint : ∫ y, F y = E * ∫ v, h v := by
    rw [integral_congr_ae (ae_of_all _ hFh), integral_const_mul]
    congr 1
    exact integral_add_right_eq_self (fun v ↦ h v) (t * σ / 2)
  -- the tail
  have hzq : ∀ x : ℝ, ‖I * cexp (I * ((x : ℂ) + (q : ℂ) * I))‖ = Real.exp (-q) := fun x ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; congr 1; simp
  have hcontF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have hz := hzq (y - π / 6)
    have hz1 : ‖I * cexp (I * (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I))‖ < 1 := by
      rw [hz]; exact Real.exp_lt_one_iff.2 (by simp only [q]; linarith)
    have hQ : ‖I * cexp (I * (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I)) * cexp (-2 * τ)‖ < 1 := by
      rw [norm_mul]
      calc _ < 1 * 1 := mul_lt_mul'' hz1 (V189.norm_Q_lt hτT.1) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    have hne : I * cexp (I * (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I)) ≠ 1 := fun h1 ↦ by
      rw [h1, norm_one] at hz1; exact lt_irrefl _ hz1
    exact (differentiableAt_Gx hτT.1 hQ hne).continuousAt.comp
      (f := fun y : ℝ ↦ ((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I) (x := y) (by fun_prop)
  have hbF : ∀ y, ‖F y‖ ≤ ‖E‖ * B0 / N ^ 2 * Real.exp (-((3 / 64) * y ^ 2) / N) := fun y ↦ by
    set p := t * σ / 2
    have h1 := V189.norm_AA_le hτT (y + p)
    have h2 := V189.re_shift_le hτT (y + p)
    rw [← hNdef] at h1 h2
    have hkey : (3 / 64) * y ^ 2 - (3 / 32) * (y + p) ^ 2 ≤ N := by
      have : (3 / 32) * p ^ 2 ≤ t := by
        simp only [p]; nlinarith [sq_nonneg σ, mul_pos ht ht]
      nlinarith [sq_nonneg (y + 2 * p)]
    have h3 : -(3 / 32) * (y + p) ^ 2 / N ≤ 1 + -((3 / 64) * y ^ 2) / N := by
      have e : -(3 / 32) * (y + p) ^ 2 / N =
          ((3 / 64) * y ^ 2 - (3 / 32) * (y + p) ^ 2) / N + -((3 / 64) * y ^ 2) / N := by
        field_simp; ring
      rw [e]
      gcongr
      exact div_le_one_of_le₀ hkey hN.le
    rw [hFh, norm_mul, hh]
    simp only
    rw [norm_mul, Complex.norm_exp (((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + ((y + p : ℝ) : ℂ)) -
      V210.Vcl / 2 * I) / τ))]
    calc ‖E‖ * (‖V189.AA (y + p) τ‖ * Real.exp (((V189.PhiI (((-(π / 6) : ℝ) : ℂ) +
          ((y + p : ℝ) : ℂ)) - V210.Vcl / 2 * I) / τ).re))
        ≤ ‖E‖ * (Real.exp (41 / 6) * 32 / N ^ 2 * Real.exp (1 + -((3 / 64) * y ^ 2) / N)) := by
          gcongr
          exact h2.trans h3
      _ = _ := by rw [Real.exp_add, hB0]; ring
  have htail := tail_Jh (c := 3 / 64) (by norm_num) hN J hcontF hbF
  have htail' : ‖(∫ y, F y) - ∫ y in (-(1 / 2) : ℝ)..(1 / 2), F y‖ ≤ ‖E‖ * Ct * (N ^ J * √N) :=
    htail.trans_eq (by simp only [Ct]; ring)
  -- the rectangle
  set a : ℝ := -(1 / 2) - π / 6 with ha
  set b : ℝ := 1 / 2 - π / 6 with hb
  have hd : ∀ u : ℂ, u.re ∈ uIcc a b → u.im ∈ uIcc 0 q → DifferentiableAt ℂ (Gx τ) u := by
    intro u hu1 hu2
    rw [uIcc_of_le (by simp only [a, b]; linarith)] at hu1
    rw [uIcc_of_le (by positivity)] at hu2
    have hx : |u.re + π / 6| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
    obtain ⟨hB, hn⟩ := w_rect hx hu2.1 (by simp only [q] at hu2; linarith [hu2.2])
    rw [Complex.re_add_im] at hB hn
    have hne : I * cexp (I * u) ≠ 1 := fun h1 ↦ by
      have := (V189.mem_Bd hB).2.2; rw [h1, sub_self, norm_zero] at this; linarith
    have hQ : ‖I * cexp (I * u) * cexp (-2 * τ)‖ < 1 := by
      rw [norm_mul, hn]
      calc _ < 1 * 1 := mul_lt_mul' (Real.exp_le_one_iff.2 (by linarith [hu2.1]))
            (V189.norm_Q_lt hτT.1) (norm_nonneg _) one_pos
        _ = 1 := one_mul 1
    exact differentiableAt_Gx hτT.1 hQ hne
  have e1 : ((a : ℂ)).re = a := Complex.ofReal_re a
  have e2 : ((a : ℂ)).im = 0 := Complex.ofReal_im a
  have e3 : ((b : ℂ) + (q : ℂ) * I).re = b := by simp
  have e4 : ((b : ℂ) + (q : ℂ) * I).im = q := by simp
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn (Gx τ) (a : ℂ)
    ((b : ℂ) + (q : ℂ) * I) (fun u hu ↦ by
      rw [mem_reProdIm, e1, e2, e3, e4] at hu
      exact (hd u hu.1 hu.2).differentiableWithinAt)
  rw [e1, e2, e3, e4] at hrect
  simp only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero] at hrect
  have hbot : ∫ x in a..b, Gx τ (x : ℂ) =
      E * ∫ v in (-(1 / 2) : ℝ)..(1 / 2), AI v τ * cexp (V189.PsiA v / τ) := by
    rw [ha, hb, ← intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ Gx τ (x : ℂ)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    rw [← Gx_real hτT.1 (abs_le.2 hv)]
    congr 1; push_cast; ring
  have htop : ∫ x in a..b, Gx τ ((x : ℂ) + (q : ℂ) * I) =
      ∫ y in (-(1 / 2) : ℝ)..(1 / 2), F y := by
    rw [ha, hb, ← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ Gx τ ((x : ℂ) + (q : ℂ) * I))]
  rw [hbot, htop] at hrect
  -- the sides
  have hside : ∀ x0 : ℝ, (x0 + π / 6) ^ 2 = 1 / 4 →
      ‖∫ y in (0 : ℝ)..q, Gx τ ((x0 : ℂ) + y * I)‖ ≤ ‖E‖ * (Cs / 4) * (N ^ J * √N) := by
    intro x0 hx0
    have hb1 : ∀ y ∈ Set.uIoc (0 : ℝ) q, ‖Gx τ ((x0 : ℂ) + y * I)‖ ≤
        ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1) * N ^ (J + 1))) := by
      intro y hy
      rw [uIoc_of_le (by positivity)] at hy
      refine (hK2 τ hτT x0 hx0 y hy.1.le (by rw [hre]; exact hy.2)).trans ?_
      gcongr
      rw [sub_eq_add_neg, Real.exp_add]
      gcongr
      have := expNeg_le (c := 3 / 128) (T := N) (by norm_num) hN (J + 1)
      rw [show N / (3 / 128) = 128 / 3 * N by field_simp, mul_pow] at this
      exact this.trans_eq (by ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb1).trans ?_
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < q)]
    have hq2 : q ≤ N / 2 := by simp only [q]; linarith
    have hpow : N ^ (J + 1) * (N / 2) ≤ N ^ J * √N / 2 := by
      have hs : N ≤ √N :=
        calc N = √(N ^ 2) := (Real.sqrt_sq hN.le).symm
          _ ≤ √N := Real.sqrt_le_sqrt (by nlinarith)
      have : N ^ (J + 1) * (N / 2) = N ^ J * N * N / 2 := by ring
      rw [this]
      have h1 : N ^ J * N * N ≤ N ^ J * √N * 1 := by gcongr
      linarith
    have hK : 0 ≤ ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1))) := by
      positivity
    calc ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1) * N ^ (J + 1))) * q
        ≤ ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1))) *
            (N ^ (J + 1) * (N / 2)) := by
          rw [show ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1) *
            N ^ (J + 1))) * q = ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1))) *
            (N ^ (J + 1) * q) by ring]
          gcongr
      _ ≤ ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (128 / 3) ^ (J + 1))) *
            (N ^ J * √N / 2) := by gcongr
      _ = _ := by rw [hCs]; ring
  have hsb := hside b (by simp only [b]; ring)
  have hsa := hside a (by simp only [a]; ring)
  -- Laplace's method on the real interval
  obtain ⟨-, hL⟩ := hC1 τ hτT hN1
  rw [← hNdef] at hL
  set P := (2 * π * τ / V189.βA) ^ (1 / 2 : ℂ)
  set S := ∑ j ∈ Finset.range J, bP j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef V189.PsiA V189.βA aBI j * τ ^ j = a1I 0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bP]; field_simp [a1I_zero_ne]
  rw [hS] at hL
  set X := (∫ y, F y) - E * (P * (a1I 0 * S)) with hXdef
  set Lp := ∫ v in (-(1 / 2) : ℝ)..(1 / 2), AI v τ * cexp (V189.PsiA v / τ)
  have hX : X = ((∫ y, F y) - ∫ y in (-(1 / 2) : ℝ)..(1 / 2), F y) +
      E * (Lp - P * (a1I 0 * S)) + (I * ∫ y in (0 : ℝ)..q, Gx τ ((b : ℂ) + y * I)) -
      I * ∫ y in (0 : ℝ)..q, Gx τ ((a : ℂ) + y * I) := by
    rw [hXdef]; linear_combination (-1 : ℂ) * hrect
  have hXb : ‖X‖ ≤ ‖E‖ * (|C1| + Ct + Cs) * (N ^ J * √N) := by
    rw [hX]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    have hC : C1 * (N ^ J * √N) ≤ |C1| * (N ^ J * √N) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hNJ
    have h2 : ‖E‖ * ‖Lp - P * (a1I 0 * S)‖ ≤ ‖E‖ * (|C1| * (N ^ J * √N)) :=
      mul_le_mul_of_nonneg_left (hL.trans hC) (norm_nonneg _)
    have hCs0 : 0 ≤ ‖E‖ * Cs * (N ^ J * √N) := by rw [hCs]; positivity
    linarith
  -- the assembly
  have hx0 : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hxre : (2 * (π : ℂ) * τ).re = 2 * π * t := by simp [hre]
  have hxim : (2 * (π : ℂ) * τ).im = 2 * π * (t * σ) := by simp [him]
  have hm := V189.main_constA hx0 (by rw [hxre]; positivity) (by rw [hxim]; positivity)
  rw [← a1I_zero] at hm
  set R := (2 * π * τ) ^ (-(1 / 2 : ℂ))
  refine ⟨R * X / (E * s3), ?_, ?_⟩
  · have h3 : ‖R‖ = (√(2 * π) * √N)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hsN : 0 < √N := Real.sqrt_pos.2 hN
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    rw [norm_div, norm_mul, norm_mul, h3, Complex.norm_real, Real.norm_of_nonneg hs3.le]
    have hK0 : 0 ≤ K0 := by
      have : 0 ≤ Ct := by simp only [Ct, B0]; positivity
      have : 0 ≤ Cs := by simp only [Cs]; positivity
      simp only [K0]; positivity
    calc (√(2 * π) * √N)⁻¹ * ‖X‖ / (‖E‖ * s3)
        ≤ (√(2 * π) * √N)⁻¹ * (‖E‖ * (|C1| + Ct + Cs) * (N ^ J * √N)) / (‖E‖ * s3) := by
          gcongr
      _ = K0 * N ^ J := by simp only [K0]; field_simp
      _ ≤ K0 * (4 * t) ^ J := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · have eE : cexp (I * V210.Vcl / (2 * τ)) = E := by rw [hEdef]; congr 1; ring_nf
    rw [eE, hg, ← hFint, show ∫ y, F y = X + E * (P * (a1I 0 * S)) by rw [hXdef]; ring]
    have hs3c : ((s3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs3.ne'
    field_simp
    linear_combination E * S * hm

/-- **Lemma P192** of v190, whole.

[formalises: v190 Lemma P192]

Scope: the conjunction of `lemmaP192_a` (`t₀ = 1/20`, `0 ≤ σ ≤ √15`) and `lemmaP192_b`
(`t₀ = 1/2`, `|σ| ≤ 1`), for every `J`; see their scope lines. -/
theorem lemmaP192 : type_of% lemmaP192_a ∧ type_of% lemmaP192_b :=
  ⟨lemmaP192_a, lemmaP192_b⟩

end MockTheta.V190
