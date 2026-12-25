module

public import MockTheta.V118P99C
public import MockTheta.N74DReal
import Mathlib.Tactic

/-!
# The sums `G(ε)`, `G′(ε)` of v113–v121 over `ℂ`: holomorphy and the bounds on the radius

Notation of v121: `c_r = p^{r²+r}/(p³; p²)_r`, `w_s = p^{s(s+1)/2}/(p²; p²)_s`,
`a_n = ω₀(p^{n+1})` (`ω₀ = V118C.cω p`), and for `ε = ±1`

  `G(ε) = Σ_{r≥0} ε^r·c_r·a_{−r−1}`,  `G′(ε) = −ε(1 − p)·Σ_{n≥0} (−εp)ⁿ·(p; p²)_n·a_n`.

* `n74_d_G`, `n74_d_Gp`: these sums; `n74_d_GD`, `n74_d_GpD`: the double series over `(r, s)`
  resp. `(n, s)` with rational terms (`n74_d_G_eq`, `n74_d_Gp_eq`: equal for `0 < |p| < 1`);
* `n74_d_GD_diff`, `n74_d_GpD_diff`: holomorphic on the unit disc (Weierstrass);
  `n74_d_G_comp_diff`: `x ↦ G(ε)`, `G′(ε)` at `p = −e^{πix}` are holomorphic for `Im x > 0`;
* `n74_d_G_radius`, `n74_d_Gp_radius`: at `p = −p₀`, `p₀ = e^{−ρ/2}` (the radius
  `arg x = π/2`, `ρ = |t|`): `|G(ε)| ≤ (1 − e^{−ρ/4})^{−2}·e^{π²/(6ρ)}` and
  `|G′(ε)| ≤ 2(1 − e^{−ρ/2})^{−2}·e^{2/ρ}`.
-/

@[expose] public section

open Complex Finset Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C

/-- `c_r = p^{r²+r}/(p³; p²)_r`. -/
def n74_d_c (p : ℂ) (r : ℕ) : ℂ := p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r

/-- `a_n = ω₀(p^{n+1})` for `n ∈ ℤ`. -/
def n74_d_a (p : ℂ) (n : ℤ) : ℂ := cω p (p ^ (n + 1))

/-- `G(ε) = Σ_{r≥0} ε^r·c_r·a_{−r−1}` (v113; `S₊ = G(1)`, `S₋ = −G(−1)`). -/
def n74_d_G (ε p : ℂ) : ℂ := ∑' r : ℕ, ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)

/-- `G′(ε) = −ε(1 − p)·Σ_{n≥0} (−εp)ⁿ·(p; p²)_n·a_n` (v115). -/
def n74_d_Gp (ε p : ℂ) : ℂ :=
  -ε * (1 - p) * ∑' n : ℕ, (-ε * p) ^ n * qPochhammer p (p ^ 2) n * n74_d_a p n

/-- The exponent `e(r, s) = r² + r + s(s+1)/2 − rs ≥ 0` of `c_r·w_s·p^{−rs}`. -/
def n74_d_e (r s : ℕ) : ℕ := r ^ 2 + r + (s + 1).choose 2 - r * s

lemma n74_d_choose_two (s : ℕ) : 2 * (s + 1).choose 2 = s * (s + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have := Nat.even_mul_succ_self s
  rw [mul_comm s (s+1)] at this ⊢
  exact Nat.mul_div_cancel' (even_iff_two_dvd.1 this)

lemma n74_d_e_add (r s : ℕ) : n74_d_e r s + r * s = r ^ 2 + r + (s + 1).choose 2 := by
  have h := n74_d_choose_two s
  have : r * s ≤ r ^ 2 + r + (s + 1).choose 2 := by
    zify at h ⊢; nlinarith [sq_nonneg ((r : ℤ) - s)]
  unfold n74_d_e; omega

lemma n74_d_e_ge (r s : ℕ) : r + s ≤ 2 * n74_d_e r s := by
  have h := n74_d_choose_two s
  have h2 := n74_d_e_add r s
  zify at h h2 ⊢; nlinarith [sq_nonneg ((r : ℤ) - s)]

/-- The term `ε^r·p^{e(r,s)}/((p³; p²)_r·(p²; p²)_s)` of the double series of `G(ε)`. -/
def n74_d_TD (ε p : ℂ) (i : ℕ × ℕ) : ℂ :=
  ε ^ i.1 * p ^ n74_d_e i.1 i.2 / (qPochhammer (p ^ 3) (p ^ 2) i.1 *
    qPochhammer (p ^ 2) (p ^ 2) i.2)

/-- The double series of `G(ε)`. -/
def n74_d_GD (ε p : ℂ) : ℂ := ∑' i : ℕ × ℕ, n74_d_TD ε p i

/-- The term `(−εp)ⁿ·(p; p²)_n·p^{s(s+1)/2}·p^{(n+1)s}/(p²; p²)_s` of `G′(ε)`. -/
def n74_d_TpD (ε p : ℂ) (i : ℕ × ℕ) : ℂ :=
  (-ε * p) ^ i.1 * qPochhammer p (p ^ 2) i.1 * cωt p (p ^ (i.1 + 1)) i.2

/-- The double series of `G′(ε)`. -/
def n74_d_GpD (ε p : ℂ) : ℂ := -ε * (1 - p) * ∑' i : ℕ × ℕ, n74_d_TpD ε p i

/-! ### Bounds on discs -/

/-- `|(p^k; p²)_n| ≥ (R; R)_∞` for `|p| ≤ R < 1`, `k ≥ 1`. -/
lemma n74_d_qp_lower {p : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (hp : ‖p‖ ≤ R) {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) : qPochhammerInf R R ≤ ‖qPochhammer (p ^ k) (p ^ 2) n‖ := by
  have hRn : ‖(R : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  have h1 := QSeries.Analytic.qPochhammerInf_norm_le_norm_qPochhammer hRn n
  rw [Real.norm_of_nonneg hR0] at h1
  refine h1.trans ?_
  rw [qPochhammer, qPochhammer, norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have hRi : R * R ^ i ≤ 1 := by
    have := pow_le_one₀ (n := i) hR0 hR.le; nlinarith
  rw [Real.norm_of_nonneg (by linarith)]
  have h2 : ‖p ^ k * (p ^ 2) ^ i‖ ≤ R * R ^ i := by
    rw [norm_mul, norm_pow, norm_pow, norm_pow]
    have hp1 : ‖p‖ ≤ 1 := hp.trans hR.le
    have ha : ‖p‖ ^ k ≤ ‖p‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg p) hp1 hk
    have hb : (‖p‖ ^ 2) ^ i ≤ ‖p‖ ^ i := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one (norm_nonneg _) hp1 (by omega)
    calc ‖p‖ ^ k * (‖p‖ ^ 2) ^ i ≤ ‖p‖ * ‖p‖ ^ i :=
          mul_le_mul ha hb (by positivity) (norm_nonneg _)
      _ ≤ R * R ^ i := by gcongr
  have := norm_sub_norm_le (1 : ℂ) (p ^ k * (p ^ 2) ^ i)
  rw [norm_one] at this
  linarith

lemma n74_d_qp_ne {p : ℂ} (hp : ‖p‖ < 1) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    qPochhammer (p ^ k) (p ^ 2) n ≠ 0 := by
  have hR : ‖(‖p‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have h := n74_d_qp_lower (norm_nonneg p) hp le_rfl hk n
  have h0 := QSeries.Analytic.qPochhammerInf_norm_pos hR
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
  intro h1; rw [h1, norm_zero] at h; linarith

/-- `|(p; p²)_n| ≤ e^{1/(1−R)}` for `|p| ≤ R < 1`. -/
lemma n74_d_qp1_upper {p : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (hp : ‖p‖ ≤ R) (n : ℕ) :
    ‖qPochhammer p (p ^ 2) n‖ ≤ Real.exp (1 / (1 - R)) := by
  rw [qPochhammer, norm_prod]
  have h1 : ∀ i ∈ range n, ‖1 - p * (p ^ 2) ^ i‖ ≤ Real.exp (R ^ i) := fun i _ ↦ by
    have h2 : ‖p * (p ^ 2) ^ i‖ ≤ R ^ i := by
      rw [norm_mul, norm_pow, norm_pow, ← pow_mul]
      calc ‖p‖ * ‖p‖ ^ (2 * i) ≤ 1 * ‖p‖ ^ i :=
            mul_le_mul (hp.trans hR.le)
              (pow_le_pow_of_le_one (norm_nonneg _) (hp.trans hR.le) (by omega))
              (by positivity) zero_le_one
        _ ≤ R ^ i := by rw [one_mul]; gcongr
    calc ‖1 - p * (p ^ 2) ^ i‖ ≤ 1 + R ^ i := by
          have := norm_sub_le (1 : ℂ) (p * (p ^ 2) ^ i); rw [norm_one] at this; linarith
      _ ≤ Real.exp (R ^ i) := by have := Real.add_one_le_exp (R ^ i); linarith
  refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) h1).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [one_div, ← tsum_geometric_of_lt_one hR0 hR]
  exact Summable.sum_le_tsum _ (fun i _ ↦ by positivity) (summable_geometric_of_lt_one hR0 hR)

lemma n74_d_sqrt_lt_one {R : ℝ} (h : R < 1) : √R < 1 :=
  (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact h)

lemma n74_d_summable_prod {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) :
    Summable fun i : ℕ × ℕ ↦ a ^ i.1 * a ^ i.2 :=
  (summable_geometric_of_lt_one ha0 ha).mul_of_nonneg (summable_geometric_of_lt_one ha0 ha)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- On `|p| ≤ R < 1`, `|ε| ≤ 1`: `|TD| ≤ √R^{r+s}/(R; R)_∞²`. -/
lemma n74_d_TD_le {ε p : ℂ} (hε : ‖ε‖ ≤ 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (hp : ‖p‖ ≤ R)
    (i : ℕ × ℕ) : ‖n74_d_TD ε p i‖ ≤
      √R ^ i.1 * √R ^ i.2 / (qPochhammerInf R R * qPochhammerInf R R) := by
  have hRn : ‖(R : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  have hm := QSeries.Analytic.qPochhammerInf_norm_pos hRn
  rw [Real.norm_of_nonneg hR0] at hm
  have h1 := n74_d_qp_lower hR0 hR hp (k := 3) (by norm_num) i.1
  have h2 := n74_d_qp_lower hR0 hR hp (k := 2) (by norm_num) i.2
  rw [n74_d_TD, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have hsR : √R ≤ 1 := Real.sqrt_le_one.mpr hR.le
  have hnum : ‖ε‖ ^ i.1 * ‖p‖ ^ n74_d_e i.1 i.2 ≤ √R ^ i.1 * √R ^ i.2 := by
    calc ‖ε‖ ^ i.1 * ‖p‖ ^ n74_d_e i.1 i.2 ≤ 1 * R ^ n74_d_e i.1 i.2 := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hε
      _ = √R ^ (2 * n74_d_e i.1 i.2) := by
          rw [one_mul, pow_mul, Real.sq_sqrt hR0]
      _ ≤ √R ^ (i.1 + i.2) :=
          pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsR (n74_d_e_ge _ _)
      _ = √R ^ i.1 * √R ^ i.2 := pow_add _ _ _
  exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul h1 h2 hm.le (norm_nonneg _))

lemma n74_d_cωt_norm (p Y : ℂ) (s : ℕ) :
    ‖cωt p Y s‖ = ‖p‖ ^ (s + 1).choose 2 * ‖Y‖ ^ s / ‖qPochhammer (p ^ 2) (p ^ 2) s‖ := by
  rw [cωt, norm_div, norm_mul, norm_pow, norm_pow]

/-- On `|p| ≤ R < 1`, `|ε| ≤ 1`: `|TpD| ≤ e^{1/(1−R)}·Rⁿ·R^s/(R; R)_∞`. -/
lemma n74_d_TpD_le {ε p : ℂ} (hε : ‖ε‖ ≤ 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (hp : ‖p‖ ≤ R)
    (i : ℕ × ℕ) : ‖n74_d_TpD ε p i‖ ≤
      Real.exp (1 / (1 - R)) * (R ^ i.1 * R ^ i.2) / qPochhammerInf R R := by
  have hRn : ‖(R : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  have hm := QSeries.Analytic.qPochhammerInf_norm_pos hRn
  rw [Real.norm_of_nonneg hR0] at hm
  have h2 := n74_d_qp_lower hR0 hR hp (k := 2) (by norm_num) i.2
  have hq := n74_d_qp1_upper hR0 hR hp i.1
  have hp1 : ‖p‖ ≤ 1 := hp.trans hR.le
  rw [n74_d_TpD, norm_mul, norm_mul, n74_d_cωt_norm]
  have ha : ‖(-ε * p) ^ i.1‖ ≤ R ^ i.1 := by
    rw [norm_pow, norm_mul, norm_neg]
    gcongr
    calc ‖ε‖ * ‖p‖ ≤ 1 * R := mul_le_mul hε hp (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  have hb : ‖p‖ ^ (i.2 + 1).choose 2 * ‖p ^ (i.1 + 1)‖ ^ i.2 ≤ R ^ i.2 := by
    rw [norm_pow, ← pow_mul]
    calc ‖p‖ ^ (i.2 + 1).choose 2 * ‖p‖ ^ ((i.1 + 1) * i.2) ≤ 1 * ‖p‖ ^ i.2 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hp1)
            (pow_le_pow_of_le_one (norm_nonneg _) hp1 (by nlinarith)) (by positivity)
            zero_le_one
      _ ≤ R ^ i.2 := by rw [one_mul]; gcongr
  calc ‖(-ε * p) ^ i.1‖ * ‖qPochhammer p (p ^ 2) i.1‖ *
        (‖p‖ ^ (i.2 + 1).choose 2 * ‖p ^ (i.1 + 1)‖ ^ i.2 / ‖qPochhammer (p ^ 2) (p ^ 2) i.2‖)
      ≤ R ^ i.1 * Real.exp (1 / (1 - R)) * (R ^ i.2 / qPochhammerInf R R) := by
        gcongr
    _ = Real.exp (1 / (1 - R)) * (R ^ i.1 * R ^ i.2) / qPochhammerInf R R := by ring

/-! ### Holomorphy -/

lemma n74_d_qp_differentiable {a : ℂ → ℂ} (ha : Differentiable ℂ a) (n : ℕ) :
    Differentiable ℂ (fun p : ℂ ↦ qPochhammer (a p) (p ^ 2) n) := by
  induction n with
  | zero => simp only [qPochhammer, Finset.range_zero, Finset.prod_empty]; fun_prop
  | succ n ih =>
    simp only [qPochhammer, Finset.prod_range_succ] at ih ⊢
    exact ih.mul ((differentiable_const _).sub (ha.mul ((differentiable_id.pow 2).pow n)))

lemma n74_d_GD_diffOn {ε : ℂ} (hε : ‖ε‖ ≤ 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) :
    DifferentiableOn ℂ (n74_d_GD ε) (ball 0 R) := by
  have hsR : √R < 1 := n74_d_sqrt_lt_one hR
  refine differentiableOn_tsum_of_summable_norm
    ((n74_d_summable_prod (Real.sqrt_nonneg R) hsR).div_const _) (fun i ↦ ?_) isOpen_ball
    fun i p hp ↦ n74_d_TD_le hε hR0 hR (by simpa using (mem_ball_zero_iff.1 hp).le) i
  intro p hp
  have hp1 : ‖p‖ < 1 := (mem_ball_zero_iff.1 hp).trans hR
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.div ((differentiable_const _).mul (differentiable_id.pow _) p)
    (((n74_d_qp_differentiable (differentiable_id.pow 3) i.1).mul
      (n74_d_qp_differentiable (differentiable_id.pow 2) i.2)) p)
    (mul_ne_zero (n74_d_qp_ne hp1 (by norm_num) _) (n74_d_qp_ne hp1 (by norm_num) _))

lemma n74_d_GpD_diffOn {ε : ℂ} (hε : ‖ε‖ ≤ 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) :
    DifferentiableOn ℂ (n74_d_GpD ε) (ball 0 R) := by
  have hRn : ‖(R : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  have hs := (n74_d_summable_prod hR0 hR).mul_left (Real.exp (1 / (1 - R)))
  refine DifferentiableOn.mul (by fun_prop) ?_
  refine differentiableOn_tsum_of_summable_norm (hs.div_const (qPochhammerInf R R))
    (fun i ↦ ?_) isOpen_ball
    fun i p hp ↦ n74_d_TpD_le hε hR0 hR (by simpa using (mem_ball_zero_iff.1 hp).le) i
  intro p hp
  have hp1 : ‖p‖ < 1 := (mem_ball_zero_iff.1 hp).trans hR
  apply DifferentiableAt.differentiableWithinAt
  simp only [n74_d_TpD, cωt]
  apply DifferentiableAt.mul
  · exact ((((differentiable_const _).neg.mul differentiable_id).pow _).mul
      (n74_d_qp_differentiable differentiable_id i.1)) p
  apply DifferentiableAt.div (by fun_prop)
    ((n74_d_qp_differentiable (differentiable_id.pow 2) i.2) p)
  simpa using n74_d_qp_ne hp1 (k := 2) (by norm_num) i.2

lemma n74_d_diffAt_of_diffOn {f : ℂ → ℂ} (hf : ∀ R : ℝ, 0 ≤ R → R < 1 →
    DifferentiableOn ℂ f (ball 0 R)) {p : ℂ} (hp : ‖p‖ < 1) : DifferentiableAt ℂ f p := by
  have hR : (‖p‖ + 1) / 2 < 1 := by linarith
  refine (hf _ (by positivity) hR).differentiableAt (isOpen_ball.mem_nhds ?_)
  rw [mem_ball_zero_iff]; linarith

/-! ### The single sums equal the double series -/

lemma n74_d_TD_summable {ε p : ℂ} (hε : ‖ε‖ ≤ 1) (hp : ‖p‖ < 1) :
    Summable (n74_d_TD ε p) := by
  have hsR : √‖p‖ < 1 := n74_d_sqrt_lt_one hp
  exact Summable.of_norm_bounded ((n74_d_summable_prod (Real.sqrt_nonneg _) hsR).div_const _)
    (n74_d_TD_le hε (norm_nonneg _) hp le_rfl)

lemma n74_d_TpD_summable {ε p : ℂ} (hε : ‖ε‖ ≤ 1) (hp : ‖p‖ < 1) :
    Summable (n74_d_TpD ε p) := by
  have hs := (n74_d_summable_prod (norm_nonneg p) hp).mul_left (Real.exp (1 / (1 - ‖p‖)))
  exact Summable.of_norm_bounded (hs.div_const (qPochhammerInf ‖p‖ ‖p‖)) fun i ↦
    n74_d_TpD_le hε (norm_nonneg _) hp le_rfl i

lemma n74_d_TD_eq {ε p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (r s : ℕ) :
    ε ^ r * n74_d_c p r * cωt p (p ^ ((-(r : ℤ) - 1) + 1)) s = n74_d_TD ε p (r, s) := by
  have h1 := n74_d_qp_ne hp (k := 3) (by norm_num) r
  have h2 := n74_d_qp_ne hp (k := 2) (by norm_num) s
  have he : p ^ n74_d_e r s * p ^ (r * s) = p ^ (r ^ 2 + r) * p ^ (s + 1).choose 2 := by
    rw [← pow_add, ← pow_add, n74_d_e_add, add_assoc]
  have hz : (p ^ ((-(r : ℤ) - 1) + 1)) ^ s * p ^ (r * s) = 1 := by
    rw [show (-(r : ℤ) - 1) + 1 = -(r : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
    exact inv_mul_cancel₀ (pow_ne_zero _ hp0)
  have hps : p ^ (r * s) ≠ 0 := pow_ne_zero _ hp0
  simp only [n74_d_TD, n74_d_c, cωt]
  field_simp
  linear_combination (ε ^ r * p ^ n74_d_e r s) * hz -
    (ε ^ r * (p ^ ((-(r : ℤ) - 1) + 1)) ^ s) * he

/-- `G(ε)` is the double series, for `0 < |p| < 1`. -/
lemma n74_d_G_eq {ε p : ℂ} (hε : ‖ε‖ ≤ 1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n74_d_G ε p = n74_d_GD ε p := by
  have hS := n74_d_TD_summable hε hp
  rw [n74_d_GD, hS.tsum_prod' (fun r ↦ hS.prod_factor r), n74_d_G]
  refine tsum_congr fun r ↦ ?_
  rw [n74_d_a, ← (hasSum_cω hp _).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun s ↦ n74_d_TD_eq hp0 hp r s

/-- `G′(ε)` is the double series, for `|p| < 1`. -/
lemma n74_d_Gp_eq {ε p : ℂ} (hε : ‖ε‖ ≤ 1) (hp : ‖p‖ < 1) :
    n74_d_Gp ε p = n74_d_GpD ε p := by
  have hS := n74_d_TpD_summable hε hp
  rw [n74_d_GpD, hS.tsum_prod' (fun r ↦ hS.prod_factor r), n74_d_Gp]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [n74_d_a, ← (hasSum_cω hp _).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  simp only [n74_d_TpD]
  congr 2

/-- `p = −e^{πix}`. -/
def n74_d_p (x : ℂ) : ℂ := -cexp (π * I * x)

lemma n74_d_p_norm (x : ℂ) : ‖n74_d_p x‖ = Real.exp (-(π * x.im)) := by
  rw [n74_d_p, norm_neg, Complex.norm_exp]; congr 1; simp

lemma n74_d_p_lt {x : ℂ} (hx : 0 < x.im) : ‖n74_d_p x‖ < 1 := by
  rw [n74_d_p_norm, Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith

lemma n74_d_p_ne (x : ℂ) : n74_d_p x ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)

/-- `x ↦ G(ε)`, `G′(ε)` at `p = −e^{πix}` are holomorphic for `Im x > 0`. -/
lemma n74_d_G_comp_diff {ε : ℂ} (hε : ‖ε‖ ≤ 1) {x : ℂ} (hx : 0 < x.im) :
    DifferentiableAt ℂ (fun x ↦ n74_d_G ε (n74_d_p x)) x ∧
      DifferentiableAt ℂ (fun x ↦ n74_d_Gp ε (n74_d_p x)) x := by
  have hpd : DifferentiableAt ℂ n74_d_p x := by
    unfold n74_d_p; exact ((differentiable_exp.comp (differentiable_const _ |>.mul
      differentiable_id)).neg) x
  have hU : {x : ℂ | 0 < x.im} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_im).mem_nhds hx
  constructor
  · have hd : DifferentiableAt ℂ (fun x ↦ n74_d_GD ε (n74_d_p x)) x :=
      (n74_d_diffAt_of_diffOn (fun R h0 h1 ↦ n74_d_GD_diffOn hε h0 h1) (n74_d_p_lt hx)).comp
        x hpd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    exact n74_d_G_eq hε (n74_d_p_ne y) (n74_d_p_lt hy)
  · have hd : DifferentiableAt ℂ (fun x ↦ n74_d_GpD ε (n74_d_p x)) x :=
      (n74_d_diffAt_of_diffOn (fun R h0 h1 ↦ n74_d_GpD_diffOn hε h0 h1) (n74_d_p_lt hx)).comp
        x hpd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    exact n74_d_Gp_eq hε (n74_d_p_lt hy)

/-! ### The bounds on the radius -/

/-- At `p = −p₀`: `(p²; p²)_s = (Q; Q)_s` with `Q = p₀²`. -/
lemma n74_d_qq_real (p₀ : ℝ) (s : ℕ) :
    qPochhammer ((-(p₀ : ℂ)) ^ 2) ((-(p₀ : ℂ)) ^ 2) s =
      ((∏ i ∈ range s, (1 - (p₀ ^ 2) ^ (i + 1)) : ℝ) : ℂ) := by
  rw [qPochhammer]; push_cast
  exact Finset.prod_congr rfl fun i _ ↦ by ring

lemma n74_d_qp3_real (p₀ : ℝ) (r : ℕ) :
    qPochhammer ((-(p₀ : ℂ)) ^ 3) ((-(p₀ : ℂ)) ^ 2) r =
      ((∏ i ∈ range r, (1 + p₀ ^ (2 * i + 3)) : ℝ) : ℂ) := by
  rw [qPochhammer]; push_cast
  exact Finset.prod_congr rfl fun i _ ↦ by ring

lemma n74_d_qp1_real (p₀ : ℝ) (n : ℕ) :
    qPochhammer (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ 2) n =
      ((∏ i ∈ range n, (1 + p₀ ^ (2 * i + 1)) : ℝ) : ℂ) := by
  rw [qPochhammer]; push_cast
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- **The bound for `G(ε)` on the radius**: at `p = −p₀`, `p₀ = e^{−ρ/2}`, `|ε| ≤ 1`:
`|G(ε)| ≤ (1 − e^{−ρ/4})^{−2}·e^{π²/(6ρ)}`. -/
theorem n74_d_G_radius {ε : ℂ} (hε : ‖ε‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖n74_d_G ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤
      Real.exp (π ^ 2 / (6 * ρ)) / (1 - Real.exp (-(ρ / 4))) ^ 2 := by
  set p₀ := Real.exp (-(ρ / 2))
  have hp0 : 0 < p₀ := Real.exp_pos _
  have hp1 : p₀ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpn : ‖(-(p₀ : ℂ))‖ = p₀ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have hpl : ‖(-(p₀ : ℂ))‖ < 1 := by rw [hpn]; exact hp1
  have hpne : (-(p₀ : ℂ)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; linarith
  have hsq : √p₀ = Real.exp (-(ρ / 4)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hp0.le (Real.exp_pos _).le, ← Real.exp_add]
    simp only [p₀]; congr 1; ring
  have hs1 : √p₀ < 1 := n74_d_sqrt_lt_one hp1
  have hQ : p₀ ^ 2 = Real.exp (-ρ) := by
    simp only [p₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set E := Real.exp (π ^ 2 / (6 * ρ))
  have hb : ∀ i : ℕ × ℕ, ‖n74_d_TD ε (-(p₀ : ℂ)) i‖ ≤ E * (√p₀ ^ i.1 * √p₀ ^ i.2) := by
    intro i
    rw [n74_d_TD, n74_d_qp3_real, n74_d_qq_real, norm_div, norm_mul, norm_mul, norm_pow,
      norm_pow, hpn, Complex.norm_real, Complex.norm_real]
    have hq := n74_d_qq_ge hρ i.2
    rw [← hQ] at hq
    have hq0 : 0 < ∏ j ∈ range i.2, (1 - (p₀ ^ 2) ^ (j + 1)) := lt_of_lt_of_le (by positivity) hq
    have h3 : 1 ≤ ∏ j ∈ range i.1, (1 + p₀ ^ (2 * j + 3)) := by
      calc (1 : ℝ) = ∏ j ∈ range i.1, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
          have := pow_pos hp0 (2 * j + 3); linarith
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hq0.le]
    have hE : E * Real.exp (-(π ^ 2 / (6 * ρ))) = 1 := by
      simp only [E]; rw [← Real.exp_add]; simp
    have hnum : ‖ε‖ ^ i.1 * p₀ ^ n74_d_e i.1 i.2 ≤ √p₀ ^ i.1 * √p₀ ^ i.2 := by
      calc ‖ε‖ ^ i.1 * p₀ ^ n74_d_e i.1 i.2 ≤ 1 * p₀ ^ n74_d_e i.1 i.2 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hε
        _ = √p₀ ^ (2 * n74_d_e i.1 i.2) := by rw [one_mul, pow_mul, Real.sq_sqrt hp0.le]
        _ ≤ √p₀ ^ (i.1 + i.2) :=
            pow_le_pow_of_le_one (Real.sqrt_nonneg _) hs1.le (n74_d_e_ge _ _)
        _ = √p₀ ^ i.1 * √p₀ ^ i.2 := pow_add _ _ _
    rw [div_le_iff₀ (by positivity)]
    calc ‖ε‖ ^ i.1 * p₀ ^ n74_d_e i.1 i.2 ≤ √p₀ ^ i.1 * √p₀ ^ i.2 := hnum
      _ = E * (√p₀ ^ i.1 * √p₀ ^ i.2) * Real.exp (-(π ^ 2 / (6 * ρ))) := by
          rw [mul_comm E, mul_assoc, hE, mul_one]
      _ ≤ E * (√p₀ ^ i.1 * √p₀ ^ i.2) * ((∏ j ∈ range i.1, (1 + p₀ ^ (2 * j + 3))) *
          ∏ j ∈ range i.2, (1 - (p₀ ^ 2) ^ (j + 1))) := by
          gcongr
          calc Real.exp (-(π ^ 2 / (6 * ρ))) = 1 * Real.exp (-(π ^ 2 / (6 * ρ))) := by ring
            _ ≤ _ := mul_le_mul h3 hq (by positivity) (by linarith)
  have hsum : HasSum (fun i : ℕ × ℕ ↦ E * (√p₀ ^ i.1 * √p₀ ^ i.2))
      (E / (1 - Real.exp (-(ρ / 4))) ^ 2) := by
    have hg := hasSum_geometric_of_lt_one (Real.sqrt_nonneg p₀) hs1
    have h2 := (hg.mul hg (n74_d_summable_prod (Real.sqrt_nonneg _) hs1)).mul_left E
    convert h2 using 1
    rw [hsq]; field_simp
  rw [n74_d_G_eq hε hpne hpl, n74_d_GD]
  exact tsum_of_norm_bounded hsum hb

/-- **The bound for `G′(ε)` on the radius**: at `p = −p₀`, `p₀ = e^{−ρ/2}`, `|ε| ≤ 1`:
`|G′(ε)| ≤ 2(1 − e^{−ρ/2})^{−2}·e^{2/ρ}`. -/
theorem n74_d_Gp_radius {ε : ℂ} (hε : ‖ε‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖n74_d_Gp ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤
      2 * Real.exp (2 / ρ) / (1 - Real.exp (-(ρ / 2))) ^ 2 := by
  set p₀ := Real.exp (-(ρ / 2))
  have hp0 : 0 < p₀ := Real.exp_pos _
  have hp1 : p₀ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpn : ‖(-(p₀ : ℂ))‖ = p₀ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have hpl : ‖(-(p₀ : ℂ))‖ < 1 := by rw [hpn]; exact hp1
  have hQ : p₀ ^ 2 = Real.exp (-ρ) := by
    simp only [p₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set E := Real.exp (1 / ρ)
  -- `|a_n| ≤ e^{1/ρ}/(1 − p₀)`
  have ha : ∀ n : ℕ, ‖cω (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ ((n : ℤ) + 1))‖ ≤ E / (1 - p₀) := by
    intro n
    have hb : ∀ s : ℕ, ‖cωt (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ ((n : ℤ) + 1)) s‖ ≤ E * p₀ ^ s := by
      intro s
      rw [n74_d_cωt_norm, n74_d_qq_real, Complex.norm_real, hpn, norm_zpow, hpn]
      have hq := n74_d_gauss_qq hρ s
      rw [← hQ] at hq
      have hq0 : 0 < ∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1)) := by
        apply Finset.prod_pos; intro j _
        have : (p₀ ^ 2) ^ (j + 1) < 1 := pow_lt_one₀ (by positivity)
          (pow_lt_one₀ hp0.le hp1 (by norm_num)) (by omega)
        linarith
      rw [Real.norm_of_nonneg hq0.le, div_le_iff₀ hq0]
      have hz : (p₀ ^ ((n : ℤ) + 1)) ^ s ≤ p₀ ^ s := by
        rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul]
        exact pow_le_pow_of_le_one hp0.le hp1.le (by nlinarith)
      -- `p₀^{C(s+1,2)}·p₀^s ≤ e^{1/ρ}·p₀^s·(Q; Q)_s`
      have hc : p₀ ^ (s + 1).choose 2 * p₀ ^ s = Real.exp (-(ρ * s ^ 2 / 4)) *
          Real.exp (-(ρ * s / 4)) * p₀ ^ s := by
        have h2 := n74_d_choose_two s
        simp only [p₀]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
        have : ((s + 1).choose 2 : ℝ) = s * (s + 1) / 2 := by
          have := congrArg (fun m : ℕ ↦ (m : ℝ)) h2; push_cast at this; linarith
        rw [this]; ring
      have he : Real.exp (ρ * s / 4) * Real.exp (-(ρ * s / 4)) = 1 := by
        rw [← Real.exp_add]; simp
      calc p₀ ^ (s + 1).choose 2 * (p₀ ^ ((n : ℤ) + 1)) ^ s
          ≤ p₀ ^ (s + 1).choose 2 * p₀ ^ s := by gcongr
        _ = Real.exp (-(ρ * s ^ 2 / 4)) * Real.exp (-(ρ * s / 4)) * p₀ ^ s := hc
        _ ≤ E * Real.exp (ρ * s / 4) * (∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1))) *
            Real.exp (-(ρ * s / 4)) * p₀ ^ s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)
              (pow_nonneg hp0.le _)
        _ = E * p₀ ^ s * (∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1))) *
              (Real.exp (ρ * s / 4) * Real.exp (-(ρ * s / 4))) := by ring
        _ = E * p₀ ^ s * ∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1)) := by rw [he, mul_one]
    have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left E
    rw [← (hasSum_cω hpl _).tsum_eq]
    refine (tsum_of_norm_bounded hg hb).trans (le_of_eq ?_)
    ring
  -- the sum over `n`
  have hbn : ∀ n : ℕ, ‖(-ε * -(p₀ : ℂ)) ^ n * qPochhammer (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ 2) n *
      n74_d_a (-(p₀ : ℂ)) n‖ ≤ E * (E / (1 - p₀)) * p₀ ^ n := by
    intro n
    rw [norm_mul, norm_mul, n74_d_qp1_real, Complex.norm_real, n74_d_a]
    have hq := n74_d_negq_le hρ n
    have h1 : ‖(-ε * -(p₀ : ℂ)) ^ n‖ ≤ p₀ ^ n := by
      rw [norm_pow, norm_mul, norm_neg, hpn]
      gcongr
      calc ‖ε‖ * p₀ ≤ 1 * p₀ := by gcongr
        _ = p₀ := one_mul _
    have h0 : 0 ≤ ∏ i ∈ range n, (1 + p₀ ^ (2 * i + 1)) :=
      Finset.prod_nonneg fun i _ ↦ by positivity
    rw [Real.norm_of_nonneg h0]
    calc ‖(-ε * -(p₀ : ℂ)) ^ n‖ * (∏ i ∈ range n, (1 + p₀ ^ (2 * i + 1))) *
          ‖cω (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ ((n : ℤ) + 1))‖ ≤ p₀ ^ n * E * (E / (1 - p₀)) := by
          exact mul_le_mul (mul_le_mul h1 hq h0 (pow_nonneg hp0.le _)) (ha n)
            (norm_nonneg _) (by positivity)
      _ = E * (E / (1 - p₀)) * p₀ ^ n := by ring
  have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (E * (E / (1 - p₀)))
  have hsum := tsum_of_norm_bounded hg hbn
  rw [n74_d_Gp, norm_mul, norm_mul, norm_neg]
  have h1p : ‖1 - -(p₀ : ℂ)‖ ≤ 2 := by
    rw [sub_neg_eq_add]
    calc ‖1 + (p₀ : ℂ)‖ ≤ 1 + p₀ := by
          have := norm_add_le (1 : ℂ) (p₀ : ℂ)
          rwa [norm_one, Complex.norm_real, Real.norm_of_nonneg hp0.le] at this
      _ ≤ 2 := by linarith
  have hEE : E * E = Real.exp (2 / ρ) := by
    simp only [E]; rw [← Real.exp_add]; congr 1; ring
  calc ‖ε‖ * ‖1 - -(p₀ : ℂ)‖ * ‖∑' n : ℕ, (-ε * -(p₀ : ℂ)) ^ n *
        qPochhammer (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ 2) n * n74_d_a (-(p₀ : ℂ)) n‖
      ≤ 1 * 2 * (E * (E / (1 - p₀)) * (1 - p₀)⁻¹) := by
        gcongr
    _ = 2 * Real.exp (2 / ρ) / (1 - p₀) ^ 2 := by
        rw [← hEE]; have : 1 - p₀ ≠ 0 := by linarith
        field_simp

end MockTheta.N74
