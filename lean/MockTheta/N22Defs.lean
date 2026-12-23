module

public import MockTheta.Z9Phi
public import QSeries.AppellLerch.Residue
import Mathlib.Tactic

/-!
# v85, v86, v110: the solution `Ĝ_d` of `k = 1` as a function of a complex variable, and its
residues

Notation of v85, v86 with `r = Q^{1/4}`, `0 < |r| < 1` (so `Q = r⁴`, `B = Q^{1/2} = r²`):

* `n22_Hi r ζ = Hi(ζ) = Σ_n (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)_n` (`= ω(−ζQ^{1/2}; Q)`, `n22_Hi_eq`);
* `n22_t r n = t_n = Σ_{j>n} (−1)ʲQ^{j(j+1)/2}/(Q; Q)_j`, `n22_Tt r ζ = Tt(ζ) =
  Σ_n ζⁿQ^{−n(n+2)/4}t_n` (entire: `n22_continuous_Tt`);
* `n22_Theta r d ζ = Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d)` (Appell–Lerch sum, v86);
* `n22_That r d ζ = 𝒯̂_d(ζ) = (Q; Q)∞Θ_d(ζ) − Tt(ζ)`;
* `n22_Ghat r d ζ = ½[Hi(−ζ)𝒯̂_d(ζ) + Hi(ζ)𝒯̂_d(−ζ)]`, the solution `Ĝ_d(z)` of v86 at
  `z = −ζ²` (even in `ζ`: `n22_Ghat_neg`).

The residues of `Ĝ_d` (v110 §3, "the residues of the sums in one direction"): the term
`r = t + 1` of the Appell–Lerch sum has its pole at `ζ₀ = −Q^{1/4}B^{−t}/d`, and
`(ζ − ζ₀)·Ĝ_d(ζ) → ½·Hi(−ζ₀)·(Q; Q)∞·Q^{1/4}B^{−t}d⁻¹·(−1)^{t+1}B^{t(t+1)/2}d^{t+1}/j(d; B)`
(`n22_tendsto_Ghat`); with `z = −ζ²`, `dz/dζ = −2ζ₀`, this is the formula
`Res_z Ĝ_d = −(Q)∞Q^{1/2}(−1)ᵗB^{t(t−3)/2}d^{t−1}Hi(Q^{1/4}B^{−t}/d)/j(d; B)` of v110 §3.
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic QSeries.AppellLerch QSeries.Identities

noncomputable section

namespace MockTheta.N22

open MockTheta.V118C

variable {r : ℂ}

/-! ### Preliminaries -/

lemma n22_norm_r4 (hr : ‖r‖ < 1) : ‖r ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)

lemma n22_norm_r2 (hr : ‖r‖ < 1) : ‖r ^ 2‖ < 1 := norm_sq_lt_one hr

lemma n22_sq_zpow (r : ℂ) (k : ℤ) : (r ^ 2) ^ k = r ^ (2 * k) := by
  rw [← zpow_natCast r 2, ← zpow_mul]; norm_num

/-- `ω₀(·)` is continuous. -/
lemma n22_continuous_cω {p : ℂ} (hp : ‖p‖ < 1) : Continuous (cω p) := by
  refine continuous_iff_continuousAt.mpr fun Y₀ ↦ ?_
  have h : ContinuousOn (cω p) (closedBall 0 (‖Y₀‖ + 1)) :=
    continuousOn_tsum
      (fun s ↦ ((continuous_const.mul (continuous_pow s)).div_const _).continuousOn)
      (summable_bound hp (‖Y₀‖ + 1)) fun s Y hY ↦ norm_cωt_le hp (by simpa using hY) s
  exact h.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (lt_add_one _)))

/-- `ω(·; q)` is continuous (`q^{1/4} = r`). -/
lemma n22_continuous_cωq (hr0 : r ≠ 0) (hr : ‖r‖ < 1) : Continuous (cωq r) := by
  have e : cωq r = fun Y ↦ cω (r ^ 2) (Y / r) := funext fun Y ↦ cωq_eq hr0 Y
  rw [e]
  exact (n22_continuous_cω (norm_sq_lt_one hr)).comp (continuous_id.div_const r)

/-! ### `Hi` -/

/-- `Hi(ζ) = Σ_n (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)_n`, `Q = r⁴` (v85). -/
def n22_Hi (r ζ : ℂ) : ℂ :=
  ∑' n : ℕ, (-ζ) ^ n * r ^ (n ^ 2 + 2 * n) / qPochhammer (r ^ 4) (r ^ 4) n

/-- `Hi(ζ) = ω(−ζQ^{1/2}; Q)` (v110 §3). -/
lemma n22_Hi_eq (r ζ : ℂ) : n22_Hi r ζ = cωq r (-ζ * r ^ 2) := by
  refine tsum_congr fun n ↦ ?_
  congr 1
  ring

lemma n22_continuous_Hi (hr0 : r ≠ 0) (hr : ‖r‖ < 1) : Continuous (n22_Hi r) := by
  have e : n22_Hi r = fun ζ ↦ cωq r (-ζ * r ^ 2) := funext fun ζ ↦ n22_Hi_eq r ζ
  rw [e]
  exact (n22_continuous_cωq hr0 hr).comp (continuous_neg.mul continuous_const)

/-! ### The tails `t_n` and `Tt` -/

/-- The terms `(−1)ʲQ^{j(j+1)/2}/(Q; Q)_j` of Euler's series for `(Q; Q)∞`. -/
def n22_eu (r : ℂ) (j : ℕ) : ℂ :=
  (-1) ^ j * (r ^ 4) ^ (j + 1).choose 2 / qPochhammer (r ^ 4) (r ^ 4) j

/-- The tails `t_n = Σ_{j>n} (−1)ʲQ^{j(j+1)/2}/(Q; Q)_j` (v85). -/
def n22_t (r : ℂ) (n : ℕ) : ℂ := ∑' k : ℕ, n22_eu r (k + (n + 1))

/-- `Tt(ζ) = Σ_n ζⁿQ^{−n(n+2)/4}t_n` (v85). -/
def n22_Tt (r ζ : ℂ) : ℂ := ∑' n : ℕ, ζ ^ n * (r ^ (n * (n + 2)))⁻¹ * n22_t r n

lemma n22_norm_eu_le (hr : ‖r‖ < 1) (j : ℕ) :
    ‖n22_eu r j‖ ≤ ‖r ^ 4‖ ^ (j + 1).choose 2 / qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ := by
  have hq := n22_norm_r4 hr
  rw [n22_eu, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (qPochhammerInf_norm_pos hq)
    (qPochhammerInf_norm_le_norm_qPochhammer hq j)

lemma n22_choose_add (n k : ℕ) : (n + 2).choose 2 + k ≤ (k + (n + 1) + 1).choose 2 := by
  induction k with
  | zero => rw [show 0 + (n + 1) + 1 = n + 2 by ring]; exact le_rfl
  | succ k ih =>
    rw [show k + 1 + (n + 1) + 1 = (k + (n + 1) + 1) + 1 by ring,
      choose_two_succ' (k + (n + 1) + 1)]
    omega

/-- `|t_n| ≤ |Q|^{(n+1)(n+2)/2}/((|Q|; |Q|)∞(1 − |Q|))`. -/
lemma n22_norm_t_le (hr : ‖r‖ < 1) (n : ℕ) :
    ‖n22_t r n‖ ≤ ‖r ^ 4‖ ^ (n + 2).choose 2 /
      (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r ^ 4‖)) := by
  have hq := n22_norm_r4 hr
  have hc := qPochhammerInf_norm_pos hq
  have h1 : (0 : ℝ) < 1 - ‖r ^ 4‖ := sub_pos.mpr hq
  have hg : HasSum (fun k : ℕ ↦ ‖r ^ 4‖ ^ (n + 2).choose 2 /
      qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * ‖r ^ 4‖ ^ k)
      (‖r ^ 4‖ ^ (n + 2).choose 2 / qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r ^ 4‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
  refine (tsum_of_norm_bounded hg fun k ↦ ?_).trans_eq (by rw [div_mul_eq_div_div]; rfl)
  refine (n22_norm_eu_le hr _).trans ?_
  rw [div_mul_eq_mul_div, ← pow_add]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg _) hq.le (n22_choose_add n k)) hc.le

lemma n22_four_choose (n : ℕ) : 4 * (n + 2).choose 2 = n * (n + 2) + (n + 2) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, choose_two_succ', mul_add, ih]
    ring

lemma n22_choose_le (n : ℕ) : n.choose 2 ≤ (n + 2) ^ 2 := by
  rw [Nat.choose_two_right]
  calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
    _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (n + 2) ^ 2 := by nlinarith

lemma n22_norm_Tt_term_le (hr0 : r ≠ 0) (hr : ‖r‖ < 1) {R : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) (n : ℕ) :
    ‖ζ ^ n * (r ^ (n * (n + 2)))⁻¹ * n22_t r n‖ ≤
      ‖r‖ ^ n.choose 2 * R ^ n / (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r ^ 4‖)) := by
  have hq := n22_norm_r4 hr
  have hc := qPochhammerInf_norm_pos hq
  have h1 : (0 : ℝ) < 1 - ‖r ^ 4‖ := sub_pos.mpr hq
  have hρ : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hζ
  have ht := n22_norm_t_le hr n
  have e : ‖r ^ 4‖ ^ (n + 2).choose 2 = ‖r‖ ^ (n * (n + 2)) * ‖r‖ ^ ((n + 2) ^ 2) := by
    rw [norm_pow, ← pow_mul, n22_four_choose, pow_add]
  rw [e] at ht
  rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_pow]
  have hK : 0 < qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r ^ 4‖) := mul_pos hc h1
  have hP : 0 < ‖r‖ ^ (n * (n + 2)) := pow_pos hρ _
  calc ‖ζ‖ ^ n * (‖r‖ ^ (n * (n + 2)))⁻¹ * ‖n22_t r n‖
      ≤ R ^ n * (‖r‖ ^ (n * (n + 2)))⁻¹ * (‖r‖ ^ (n * (n + 2)) * ‖r‖ ^ ((n + 2) ^ 2) /
        (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r ^ 4‖))) := by gcongr
    _ = ‖r‖ ^ ((n + 2) ^ 2) * R ^ n / (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r ^ 4‖)) := by
      field_simp
    _ ≤ _ := by
      gcongr ?_ * _ / _
      exact pow_le_pow_of_le_one hρ.le hr.le (n22_choose_le n)

/-- `Tt` is continuous (it is entire). -/
lemma n22_continuous_Tt (hr0 : r ≠ 0) (hr : ‖r‖ < 1) : Continuous (n22_Tt r) := by
  refine continuous_iff_continuousAt.mpr fun ζ₀ ↦ ?_
  have h : ContinuousOn (n22_Tt r) (closedBall 0 (‖ζ₀‖ + 1)) :=
    continuousOn_tsum
      (fun n ↦ (((continuous_pow n).mul continuous_const).mul continuous_const).continuousOn)
      ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hr0) hr (‖ζ₀‖ + 1)).div_const _)
      fun n ζ hζ ↦ n22_norm_Tt_term_le hr0 hr (by simpa using hζ) n
  exact h.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (lt_add_one _)))

/-! ### `Θ_d`, `𝒯̂_d`, `Ĝ_d` -/

/-- `Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d)` (v86). -/
def n22_Theta (r d ζ : ℂ) : ℂ := appellLerch (-ζ / r) (r ^ 2) d

/-- `𝒯̂_d(ζ) = (Q; Q)∞·Θ_d(ζ) − Tt(ζ)` (v86). -/
def n22_That (r d ζ : ℂ) : ℂ :=
  qPochhammerInf (r ^ 4) (r ^ 4) * n22_Theta r d ζ - n22_Tt r ζ

/-- `Ĝ_d(z) = ½[Hi(−ζ)𝒯̂_d(ζ) + Hi(ζ)𝒯̂_d(−ζ)]` at `z = −ζ²` (v85, v86), as a function of `ζ`. -/
def n22_Ghat (r d ζ : ℂ) : ℂ :=
  (n22_Hi r (-ζ) * n22_That r d ζ + n22_Hi r ζ * n22_That r d (-ζ)) / 2

/-- `Ĝ_d` is even in `ζ`: it is a function of `z = −ζ²`. -/
lemma n22_Ghat_neg (r d ζ : ℂ) : n22_Ghat r d (-ζ) = n22_Ghat r d ζ := by
  rw [n22_Ghat, n22_Ghat, neg_neg, add_comm]

/-- The pole `ζ₀ = −Q^{1/4}B^{−t}/d` of `Θ_d`, from the term `t + 1` of the Appell–Lerch sum. -/
def n22_pole (r d : ℂ) (t : ℤ) : ℂ := -(r ^ (1 - 2 * t)) / d

/-- `lim (ζ − ζ₀)Θ_d(ζ)` at `ζ₀ = −Q^{1/4}B^{−t}/d`:
`Q^{1/4}B^{−t}d⁻¹·(−1)^{t+1}B^{t(t+1)/2}d^{t+1}/j(d; B)`. -/
def n22_resTheta (r d : ℂ) (t : ℤ) : ℂ :=
  r ^ (1 - 2 * t) / d * ((-1) ^ (t + 1) * (r ^ 2) ^ zChoose2 (t + 1) * d ^ (t + 1)) /
    jTheta (r ^ 2) d

/-- The simple pole of `Θ_d` at `ζ₀ = −Q^{1/4}B^{−t}/d`. -/
theorem n22_tendsto_Theta (hr0 : r ≠ 0) (hr : ‖r‖ < 1) {d : ℂ} (hd : d ≠ 0) (t : ℤ) :
    Tendsto (fun ζ ↦ (ζ - n22_pole r d t) * n22_Theta r d ζ) (𝓝[≠] (n22_pole r d t))
      (𝓝 (n22_resTheta r d t)) := by
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero _ hr0
  have hq := n22_norm_r2 hr
  have hrz : ∀ k : ℤ, r ^ k ≠ 0 := fun k ↦ zpow_ne_zero _ hr0
  have hζ₀ : n22_pole r d t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hrz _)) hd
  have hc : -d / r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd) hr0
  have hval : -d / r * n22_pole r d t = (r ^ 2) ^ (-(t + 1 - 1)) := by
    rw [n22_pole, n22_sq_zpow, show (1 : ℤ) - 2 * t = 2 * -(t + 1 - 1) + 1 by ring,
      zpow_add_one₀ hr0]
    field_simp
  have hu : Tendsto (fun ζ : ℂ ↦ -d / r * ζ) (𝓝[≠] (n22_pole r d t))
      (𝓝 ((r ^ 2) ^ (-(t + 1 - 1)))) := by
    rw [← hval]
    exact ((continuous_const.mul continuous_id).continuousAt).mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ ζ in 𝓝[≠] (n22_pole r d t), ζ ≠ 0 :=
    (continuousAt_id.eventually_ne hζ₀).filter_mono nhdsWithin_le_nhds
  rw [n22_resTheta]
  refine ((((tendsto_alHat_div_jDiv hq0 hq hd (t + 1)).comp hu).const_mul
    (r ^ (1 - 2 * t) / d)).div_const (jTheta (r ^ 2) d)).congr' ?_
  · filter_upwards [eventually_mul_ne_zpow hq0 hq hc hζ₀, h0] with ζ hζ hζ0
    have hx0 : -ζ / r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hζ0) hr0
    have e : -ζ / r * d = -d / r * ζ := by ring
    have hxz : ∀ k : ℤ, -ζ / r * d ≠ (r ^ 2) ^ k := fun k ↦ by rw [e]; exact hζ k
    have h1 := one_sub_mul_alSum hq0 hq hx0 hd hxz (t + 1)
    simp only [Function.comp_apply]
    rw [← e, ← h1, n22_Theta, appellLerch, n22_pole, n22_sq_zpow,
      show (1 : ℤ) - 2 * t = -(2 * (t + 1 - 1)) + 1 by ring, zpow_add_one₀ hr0, zpow_neg]
    have := hrz (2 * (t + 1 - 1))
    field_simp
    ring

/-- `lim (ζ − ζ₀)Ĝ_d(ζ) = ½·Hi(−ζ₀)·(Q; Q)∞·lim (ζ − ζ₀)Θ_d(ζ)` at `ζ₀ = −Q^{1/4}B^{−t}/d`:
the residue formula of v110 §3 in the variable `ζ` (`z = −ζ²`). -/
theorem n22_tendsto_Ghat (hr0 : r ≠ 0) (hr : ‖r‖ < 1) {d : ℂ} (hd : d ≠ 0) (t : ℤ) :
    Tendsto (fun ζ ↦ (ζ - n22_pole r d t) * n22_Ghat r d ζ) (𝓝[≠] (n22_pole r d t))
      (𝓝 (n22_Hi r (-n22_pole r d t) *
        (qPochhammerInf (r ^ 4) (r ^ 4) * n22_resTheta r d t) / 2)) := by
  have hΘ := n22_tendsto_Theta hr0 hr hd t
  obtain ⟨ζ₀, hζ₀d⟩ : ∃ ζ₀, ζ₀ = n22_pole r d t := ⟨_, rfl⟩
  rw [← hζ₀d] at hΘ ⊢
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero _ hr0
  have hq := n22_norm_r2 hr
  have hrz : ∀ k : ℤ, r ^ k ≠ 0 := fun k ↦ zpow_ne_zero _ hr0
  have hζ₀ : ζ₀ ≠ 0 := by rw [hζ₀d]; exact div_ne_zero (neg_ne_zero.mpr (hrz _)) hd
  have hHi := n22_continuous_Hi hr0 hr
  have hTt := n22_continuous_Tt hr0 hr
  have hsub : Tendsto (fun ζ : ℂ ↦ ζ - ζ₀) (𝓝[≠] ζ₀) (𝓝 0) := by
    have : Tendsto (fun ζ : ℂ ↦ ζ - ζ₀) (𝓝 ζ₀) (𝓝 (ζ₀ - ζ₀)) :=
      (continuous_id.sub continuous_const).continuousAt
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ζ ↦ n22_Hi r (-ζ)) (𝓝[≠] ζ₀) (𝓝 (n22_Hi r (-ζ₀))) :=
    ((hHi.comp continuous_neg).continuousAt).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ζ ↦ n22_Tt r ζ) (𝓝[≠] ζ₀) (𝓝 (n22_Tt r ζ₀)) :=
    hTt.continuousAt.mono_left nhdsWithin_le_nhds
  -- the other half is continuous at `ζ₀`
  have hx1 : -(-ζ₀) / r ≠ 0 := by rw [neg_neg]; exact div_ne_zero hζ₀ hr0
  have hxz : ∀ k : ℤ, -(-ζ₀) / r * d ≠ (r ^ 2) ^ k := fun k hk ↦ by
    have e : -(-ζ₀) / r * d = -((r ^ 2) ^ (-t)) := by
      rw [hζ₀d, n22_pole, n22_sq_zpow, show (1 : ℤ) - 2 * t = 2 * -t + 1 by ring,
        zpow_add_one₀ hr0]
      field_simp
    rw [e] at hk
    refine neg_one_ne_zpow (two_ne_zero) hq (k + t) ?_
    rw [zpow_add₀ hq0, ← hk, zpow_neg]
    have := zpow_ne_zero t hq0
    field_simp
  have hΘc : ContinuousAt (fun ζ ↦ n22_Theta r d (-ζ)) ζ₀ := by
    have hA := continuousAt_alSum hq0 hq hx1 hd hxz
    have hm : ContinuousAt (fun ζ : ℂ ↦ -(-ζ) / r) ζ₀ :=
      ((continuous_neg.comp continuous_neg).div_const r).continuousAt
    have := (hA.comp_of_eq hm rfl).div_const (jTheta (r ^ 2) d)
    exact this
  have h3 : Tendsto (fun ζ ↦ n22_Hi r ζ * n22_That r d (-ζ)) (𝓝[≠] ζ₀)
      (𝓝 (n22_Hi r ζ₀ * n22_That r d (-ζ₀))) := by
    have hT : ContinuousAt (fun ζ ↦ n22_That r d (-ζ)) ζ₀ :=
      (continuousAt_const.mul hΘc).sub (hTt.comp continuous_neg).continuousAt
    exact (hHi.continuousAt.mul hT).mono_left nhdsWithin_le_nhds
  have hall := ((h1.mul ((hΘ.const_mul (qPochhammerInf (r ^ 4) (r ^ 4))).sub
    (hsub.mul h2))).add (hsub.mul h3)).div_const 2
  rw [zero_mul, sub_zero, zero_mul, add_zero] at hall
  refine hall.congr fun ζ ↦ ?_
  simp only [n22_Ghat, n22_That]
  ring

end MockTheta.N22
