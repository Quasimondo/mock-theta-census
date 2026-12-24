module

public import MockTheta.N22Res
import Mathlib.Tactic

/-!
# v110 §0 item 5, §3: `F` on the shifted lattice and the correction (C₂)

Notation of v110, `Im x > 0`: `r = Q^{1/4}` (`z7_r x`), `s = Q̃^{1/4}` (`crt x`),
`Y₀ = e^{−2πub}`, `Ỹ₀ = e^{−2πu/b}`. The poles of `G₂` in the cone of Theorem 121 are the points
`p_{m,n} = c_b + i((m + ½)b + n/b)`, `m, n ≥ 0` (`z9_pt x (m + 1) (n + ½)`).

* `n22_F_pt`: the value of `F` at `p_{m,n}` (v110 §3, "F on the shifted lattices", the case
  `a = ½`, `c = 0`).
* `n22_C2 x u = 𝒞₂(u) = 2πi·Σ_{m,n≥0} F(p_{m,n})·Res_{y=p_{m,n}} G₂` (Theorem 121 of v110 for
  `k = 2`; the residue is `n22_res`, a limit).
* `n22_a r W m`: the summand `Q^{t²/2+t/4}·Wᵗ·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}` of (C₂)
  with `t = m + 1` (`W = i·e^{−2πub}`); `n22_D s W = Σ_n Q̃^{n(n+1)/4}Wⁿ/(−Q̃; Q̃)_n`, so
  `𝔇_± = n22_D s (±Ỹ₀)`; `n22_c x u`: the constant `c` of (C₂).
* `n22_hasSum_C2`, `n22_C2_eq`: **(C₂)**,
  `𝒞₂(u) = c·Σ_{t≥1} [Q^{t²/2+t/4}(i·e^{−2πub})ᵗω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}]·𝔇_{(−1)ᵗ}`,
  with the absolute convergence of the sum over the poles.
-/

@[expose] public section

open Complex Set Filter Topology Finset QSeries.Analytic QSeries.AppellLerch QSeries.Identities

noncomputable section

namespace MockTheta.N22

open MockTheta.V118C MockTheta.Z7 MockTheta.Z9
open scoped Real

variable {x r s : ℂ}

/-! ### Definitions -/

/-- The summand of the series in `Q` of (C₂) with `t = m + 1`:
`Q^{t²/2+t/4}·Wᵗ·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}` (`r = Q^{1/4}`; in (C₂),
`W = i·e^{−2πub}`). -/
def n22_a (r W : ℂ) (m : ℕ) : ℂ :=
  r ^ (2 * (m + 1) ^ 2 + (m + 1)) * W ^ (m + 1) * cωq r (r ^ (1 - 2 * (m : ℤ))) /
    qPochhammer (r ^ 6) (r ^ 4) m

/-- The term `Q̃^{n(n+1)/4}Wⁿ/(−Q̃; Q̃)_n` (`s = Q̃^{1/4}`). -/
def n22_Dt (s W : ℂ) (n : ℕ) : ℂ :=
  s ^ (n * (n + 1)) * W ^ n / qPochhammer (-(s ^ 4)) (s ^ 4) n

/-- `𝔇(W) = Σ_{n≥0} Q̃^{n(n+1)/4}Wⁿ/(−Q̃; Q̃)_n` (`s = Q̃^{1/4}`); `𝔇_± = 𝔇(±e^{−2πu/b})`. -/
def n22_D (s W : ℂ) : ℂ := ∑' n : ℕ, n22_Dt s W n

/-- The constant of (C₂):
`c = i·(Q)∞(Q^{3/2}; Q)∞·Q̃^{−1/16}e^{−πu/b}/(2b·j(−1; Q^{1/2})·(−Q̃; Q̃)∞)`. -/
def n22_c (x u : ℂ) : ℂ :=
  I * qPochhammerInf (z7_r x ^ 4) (z7_r x ^ 4) * qPochhammerInf (z7_r x ^ 6) (z7_r x ^ 4) *
    cexp (π * I / (8 * x)) * cexp (-(π * u / z9_b x)) /
    (2 * z9_b x * jTheta (z7_r x ^ 2) (-1) * qPochhammerInf (-(crt x ^ 4)) (crt x ^ 4))

/-- `𝒞₂(u) = 2πi·Σ_{p ∈ c_b + ω₂ + Λ₊} F(p)·Res_{y=p} G₂` (Theorem 121 of v110, `k = 2`), the
sum over `p = c_b + i((m + ½)b + n/b)`, `m, n ≥ 0`. -/
def n22_C2 (x u : ℂ) : ℂ :=
  2 * π * I * ∑' mn : ℕ × ℕ, z9_F x u (z9_pt x (mn.1 + 1) (mn.2 + 1 / 2)) *
    n22_res (n22_G2 x) (z9_pt x (mn.1 + 1) (mn.2 + 1 / 2))

/-! ### Bounds and convergence -/

lemma n22_norm_neg_qp_ge (hs : ‖s‖ < 1) (n : ℕ) :
    qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖ ≤ ‖qPochhammer (-(s ^ 4)) (s ^ 4) n‖ :=
  (qPochhammerInf_le_qPochhammer_real (norm_nonneg _) (n22_norm_r4 hs) n).trans
    (norm_qPochhammer_ge_of_norm_le (n22_norm_r4 hs) (by rw [norm_neg]) n)

lemma n22_neg_qp_ne (hs : ‖s‖ < 1) (n : ℕ) : qPochhammer (-(s ^ 4)) (s ^ 4) n ≠ 0 := fun h ↦ by
  have := n22_norm_neg_qp_ge hs n
  rw [h, norm_zero] at this
  exact (qPochhammerInf_norm_pos (n22_norm_r4 hs)).not_ge this

lemma n22_norm_six_qp_ge (hr : ‖r‖ < 1) (n : ℕ) :
    qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ ≤ ‖qPochhammer (r ^ 6) (r ^ 4) n‖ :=
  (qPochhammerInf_le_qPochhammer_real (norm_nonneg _) (n22_norm_r4 hr) n).trans
    (norm_qPochhammer_ge_of_norm_le (n22_norm_r4 hr) (by
      rw [norm_pow, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg r) hr.le (by norm_num)) n)

lemma n22_six_qp_ne (hr : ‖r‖ < 1) (n : ℕ) : qPochhammer (r ^ 6) (r ^ 4) n ≠ 0 := fun h ↦ by
  have := n22_norm_six_qp_ge hr n
  rw [h, norm_zero] at this
  exact (qPochhammerInf_norm_pos (n22_norm_r4 hr)).not_ge this

lemma n22_two_choose (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_two_succ' (n + 1), mul_add, ih]; ring

lemma n22_norm_Dt_le (hs : ‖s‖ < 1) (W : ℂ) (n : ℕ) :
    ‖n22_Dt s W n‖ ≤ ‖s‖ ^ n.choose 2 * ‖W‖ ^ n / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖ := by
  have hc := qPochhammerInf_norm_pos (n22_norm_r4 hs)
  rw [n22_Dt, norm_div, norm_mul, norm_pow, norm_pow]
  refine div_le_div₀ (by positivity) ?_ hc (n22_norm_neg_qp_ge hs n)
  gcongr ?_ * _
  refine pow_le_pow_of_le_one (norm_nonneg s) hs.le ?_
  have := n22_two_choose n
  have h2 : n.choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ n)
  omega

lemma n22_summable_norm_Dt (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (W : ℂ) :
    Summable fun n ↦ ‖n22_Dt s W n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n22_norm_Dt_le hs W)
    ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hs0) hs ‖W‖).div_const _)

lemma n22_hasSum_D (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (W : ℂ) : HasSum (n22_Dt s W) (n22_D s W) :=
  (n22_summable_norm_Dt hs0 hs W).of_norm.hasSum

lemma n22_norm_Dt_sign (s W : ℂ) (k n : ℕ) :
    ‖n22_Dt s ((-1) ^ k * W) n‖ = ‖n22_Dt s W n‖ := by
  simp only [n22_Dt, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- `|ω(Q^{3/4−t/2}; Q)| ≤ |Q|^{−t²/4}/((|Q|; |Q|)∞(1 − |Q|^{1/4}))`. -/
lemma n22_norm_ω_le (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (t : ℤ) :
    ‖cωq r (r ^ (3 - 2 * t))‖ ≤
      (‖r‖ ^ (t ^ 2))⁻¹ / (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r‖)) := by
  have hq := n22_norm_r4 hr
  have hc := qPochhammerInf_norm_pos hq
  have hρ : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have hg : HasSum (fun k : ℕ ↦ (‖r‖ ^ (t ^ 2))⁻¹ / qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * ‖r‖ ^ k)
      ((‖r‖ ^ (t ^ 2))⁻¹ / qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg r) hr).mul_left _
  rw [cωq]
  refine (tsum_of_norm_bounded hg fun k ↦ ?_).trans_eq (by rw [div_mul_eq_div_div]; rfl)
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_zpow]
  have key : ‖r‖ ^ (k ^ 2) * (‖r‖ ^ (3 - 2 * t)) ^ k ≤ (‖r‖ ^ (t ^ 2))⁻¹ * ‖r‖ ^ k := by
    have e1 : ‖r‖ ^ (k ^ 2) * (‖r‖ ^ (3 - 2 * t)) ^ k =
        ‖r‖ ^ ((k : ℤ) ^ 2 + (3 - 2 * t) * k) := by
      rw [zpow_add₀ hρ.ne', zpow_mul, zpow_natCast, ← zpow_natCast ‖r‖ (k ^ 2)]
      push_cast; rfl
    have e2 : (‖r‖ ^ (t ^ 2))⁻¹ * ‖r‖ ^ k = ‖r‖ ^ (-(t ^ 2) + (k : ℤ)) := by
      rw [zpow_add₀ hρ.ne', zpow_neg, zpow_natCast]
    rw [e1, e2]
    refine zpow_le_zpow_right_of_le_one₀ hρ hr.le ?_
    nlinarith [sq_nonneg ((k : ℤ) - t), (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  calc ‖r‖ ^ (k ^ 2) * (‖r‖ ^ (3 - 2 * t)) ^ k / ‖qPochhammer (r ^ 4) (r ^ 4) k‖
      ≤ (‖r‖ ^ (t ^ 2))⁻¹ * ‖r‖ ^ k / qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ :=
        div_le_div₀ (by positivity) key hc (qPochhammerInf_norm_le_norm_qPochhammer hq k)
    _ = _ := by ring

lemma n22_exp_le (m : ℕ) : m.choose 2 ≤ (m + 1) ^ 2 + (m + 1) := by
  rw [Nat.choose_two_right]
  calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
    _ ≤ m * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (m + 1) ^ 2 + (m + 1) := by nlinarith

lemma n22_norm_a_le (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (W : ℂ) (m : ℕ) :
    ‖n22_a r W m‖ ≤ ‖r‖ ^ m.choose 2 * ‖W‖ ^ m *
      (‖W‖ / (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r‖) * qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖)) := by
  have hq := n22_norm_r4 hr
  have hc := qPochhammerInf_norm_pos hq
  have hρ : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have h1 : (0 : ℝ) < 1 - ‖r‖ := sub_pos.mpr hr
  have hω := n22_norm_ω_le hr0 hr ((m : ℤ) + 1)
  rw [show (3 : ℤ) - 2 * ((m : ℤ) + 1) = 1 - 2 * m by ring,
    show ((m : ℤ) + 1) ^ 2 = (((m + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hω
  rw [n22_a, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have hP : 0 < ‖r‖ ^ ((m + 1) ^ 2) := pow_pos hρ _
  calc ‖r‖ ^ (2 * (m + 1) ^ 2 + (m + 1)) * ‖W‖ ^ (m + 1) * ‖cωq r (r ^ (1 - 2 * (m : ℤ)))‖ /
        ‖qPochhammer (r ^ 6) (r ^ 4) m‖
      ≤ ‖r‖ ^ (2 * (m + 1) ^ 2 + (m + 1)) * ‖W‖ ^ (m + 1) * ((‖r‖ ^ ((m + 1) ^ 2))⁻¹ /
        (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r‖))) / qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ :=
        div_le_div₀ (by positivity) (by gcongr) hc (n22_norm_six_qp_ge hr m)
    _ = ‖r‖ ^ ((m + 1) ^ 2 + (m + 1)) * ‖W‖ ^ m * (‖W‖ /
        (qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖ * (1 - ‖r‖) * qPochhammerInf ‖r ^ 4‖ ‖r ^ 4‖)) := by
      rw [show 2 * (m + 1) ^ 2 + (m + 1) = (m + 1) ^ 2 + ((m + 1) ^ 2 + (m + 1)) by ring,
        pow_add _ ((m + 1) ^ 2)]
      field_simp
      ring
    _ ≤ _ := by
      gcongr ?_ * _ * _
      exact pow_le_pow_of_le_one hρ.le hr.le (n22_exp_le m)

/-- The series in `Q` of (C₂) converges absolutely, for every `W`. -/
lemma n22_summable_norm_a (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (W : ℂ) :
    Summable fun m ↦ ‖n22_a r W m‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n22_norm_a_le hr0 hr W)
    ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hr0) hr ‖W‖).mul_right _)

/-! ### `F` on the shifted lattice -/

/-- `(−q^{−n}; q)_n·q^{n(n+1)/2} = (−q; q)_n`. -/
lemma n22_qPochhammer_neg_inv_pow {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammer (-(q ^ n)⁻¹) q n * q ^ (n + 1).choose 2 = qPochhammer (-q) q n := by
  have hpow : ∀ k : ℕ, ∏ j ∈ range k, q ^ (j + 1) = q ^ (k + 1).choose 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ih, ← pow_add, choose_two_succ' (k + 1)]
  rw [qPochhammer, qPochhammer, ← prod_range_reflect (fun i ↦ 1 - -(q ^ n)⁻¹ * q ^ i) n,
    ← hpow, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj' : j < n := mem_range.mp hj
  have e : q ^ n = q ^ (n - 1 - j) * q ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  have h1 : q ^ (n - 1 - j) ≠ 0 := pow_ne_zero _ hq0
  have h2 : q ^ (j + 1) ≠ 0 := pow_ne_zero _ hq0
  rw [e]
  field_simp
  ring

lemma n22_norm_crt4 (hx : 0 < x.im) : ‖crt x ^ 4‖ < 1 := n22_norm_r4 (norm_crt_lt_one hx)

/-- `N` at `p_{m,n}`: `(Q^{m+3/2}; Q)∞ = (Q^{3/2}; Q)∞/(Q^{3/2}; Q)_m`. -/
lemma n22_N_pt (hx : 0 < x.im) (m n : ℕ) :
    z9_N x (z9_pt x (m + 1) (n + 1 / 2)) =
      qPochhammerInf (z7_r x ^ 6) (z7_r x ^ 4) / qPochhammer (z7_r x ^ 6) (z7_r x ^ 4) m := by
  have hr := z9_norm_r_lt_one hx
  have ha : z9_aN x (z9_pt x (m + 1) (n + 1 / 2)) = z7_r x ^ 6 * (z7_r x ^ 4) ^ m := by
    rw [z9_aN_pt hx, z7_r, ← pow_mul, ← pow_add, ← Complex.exp_nat_mul,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n + 1, by push_cast; ring⟩
  rw [z9_N, ha, ← z9_r_pow_four, eq_div_iff (n22_six_qp_ne hr m),
    qPochhammerInf_eq_qPochhammer_mul (z7_r x ^ 6) (n22_norm_r4 hr) m]
  ring

/-- `D` at `p_{m,n}`: `(−Q̃^{−n}; Q̃)∞ = 2·Q̃^{−n(n+1)/2}(−Q̃; Q̃)_n(−Q̃; Q̃)∞`. -/
lemma n22_D_pt (hx : 0 < x.im) (m n : ℕ) :
    z9_D x (z9_pt x (m + 1) (n + 1 / 2)) * (crt x ^ (n * (n + 1))) ^ 2 =
      2 * qPochhammer (-(crt x ^ 4)) (crt x ^ 4) n *
        qPochhammerInf (-(crt x ^ 4)) (crt x ^ 4) := by
  have hq := n22_norm_crt4 hx
  have hq0 : crt x ^ 4 ≠ 0 := pow_ne_zero _ (crt_ne_zero x)
  have hqn : (crt x ^ 4) ^ n ≠ 0 := pow_ne_zero _ hq0
  have ha : z9_aD x (z9_pt x (m + 1) (n + 1 / 2)) = -((crt x ^ 4) ^ n)⁻¹ := by
    have h := z9_aD_mul_pow hx (m + 1) (n + 1 / 2) n
    rw [show (2 * π * I * ((((m + 1 : ℝ)) : ℂ) + 1 / 2) +
        2 * π * I * (((n + 1 / 2 : ℝ) : ℂ) - n - 1 / 2) / x) =
        ((m + 1 : ℕ) : ℂ) * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul, ← z9_crt_pow_four] at h
    rw [eq_div_of_mul_eq hqn h]
    ring
  have e2 : (crt x ^ (n * (n + 1))) ^ 2 = (crt x ^ 4) ^ (n + 1).choose 2 := by
    rw [← pow_mul, ← pow_mul, ← n22_two_choose n]; congr 1; ring
  rw [z9_D, ← z9_crt_pow_four, ha, qPochhammerInf_eq_qPochhammer_mul _ hq n,
    neg_mul, inv_mul_cancel₀ hqn, qPochhammerInf_eq_one_sub_mul (-1) hq, e2,
    ← n22_qPochhammer_neg_inv_pow hq0 n]
  ring_nf

/-- The Gaussian factor at `p_{m,n}`, `t = m + 1`:
`Q̃^{n(n+1)/4}e^{−πip²/2+2πiup} = Q̃^{−1/16}·Q^{t²/4}·iᵗ(−1)^{tn}·Y₀ᵗ·e^{−πu/b}·Ỹ₀ⁿ`. -/
lemma n22_gauss_pt (hx : 0 < x.im) (u : ℂ) (m n : ℕ) :
    crt x ^ (n * (n + 1)) * z9_gauss u (z9_pt x (m + 1) (n + 1 / 2)) =
      cexp (π * I / (8 * x)) * z7_r x ^ ((m + 1) ^ 2) * I ^ (m + 1) * (-1) ^ ((m + 1) * n) *
        cexp (-(2 * π * u * z9_b x)) ^ (m + 1) * cexp (-(π * u / z9_b x)) *
        cexp (-(2 * π * u / z9_b x)) ^ n := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  simp only [z9_pow_I, z9_pow_neg_one, z7_r, crt, z9_gauss, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  rw [z9_pt]
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  push_cast
  field_simp
  ring_nf
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  simp only [I_sq, h3]
  ring_nf

/-- **`F` on the shifted lattice** (v110 §3, the case `a = ½`, `c = 0`): at
`p = c_b + i((m + ½)b + n/b)`, `t = m + 1`,
`F(p) = [(Q^{3/2}; Q)∞/(Q^{3/2}; Q)_m]·Q̃^{−1/16}Q^{t²/4}iᵗ(−1)^{tn}Y₀ᵗe^{−πu/b}Ỹ₀ⁿ·
Q̃^{n(n+1)/4}/(2(−Q̃; Q̃)_n(−Q̃; Q̃)∞)`. -/
theorem n22_F_pt (hx : 0 < x.im) (u : ℂ) (m n : ℕ) :
    z9_F x u (z9_pt x (m + 1) (n + 1 / 2)) =
      qPochhammerInf (z7_r x ^ 6) (z7_r x ^ 4) / qPochhammer (z7_r x ^ 6) (z7_r x ^ 4) m *
        (cexp (π * I / (8 * x)) * z7_r x ^ ((m + 1) ^ 2) * I ^ (m + 1) *
          (-1) ^ ((m + 1) * n) * cexp (-(2 * π * u * z9_b x)) ^ (m + 1) *
          cexp (-(π * u / z9_b x)) * cexp (-(2 * π * u / z9_b x)) ^ n) *
        crt x ^ (n * (n + 1)) / (2 * qPochhammer (-(crt x ^ 4)) (crt x ^ 4) n *
          qPochhammerInf (-(crt x ^ 4)) (crt x ^ 4)) := by
  have hs := norm_crt_lt_one hx
  have hc1 : crt x ^ (n * (n + 1)) ≠ 0 := pow_ne_zero _ (crt_ne_zero x)
  have hA := n22_neg_qp_ne hs n
  have hB : qPochhammerInf (-(crt x ^ 4)) (crt x ^ 4) ≠ 0 := fun h ↦ by
    have := norm_qPochhammerInf_ge_of_norm_le (n22_norm_r4 hs)
      (a := -(crt x ^ 4)) (by rw [norm_neg])
    rw [h, norm_zero] at this
    exact (qPochhammerInf_norm_pos (n22_norm_r4 hs)).not_ge this
  have hD : z9_D x (z9_pt x (m + 1) (n + 1 / 2)) = 2 * qPochhammer (-(crt x ^ 4)) (crt x ^ 4) n *
      qPochhammerInf (-(crt x ^ 4)) (crt x ^ 4) / (crt x ^ (n * (n + 1))) ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero _ hc1) (n22_D_pt hx m n)
  have hg := n22_gauss_pt hx u m n
  rw [mul_comm] at hg
  rw [z9_F, z9_Phi, n22_N_pt hx, hD, eq_div_of_mul_eq hc1 hg]
  field_simp

/-! ### (C₂) -/

lemma n22_jTheta_ne_zero (hr0 : r ≠ 0) (hr : ‖r‖ < 1) : jTheta (r ^ 2) (-1) ≠ 0 :=
  jTheta_ne_zero (pow_ne_zero _ hr0) (n22_norm_r2 hr) (by norm_num)
    (neg_one_ne_zpow two_ne_zero (n22_norm_r2 hr))

/-- The term of `𝒞₂` at `p_{m,n}`, factorised. -/
lemma n22_term (hx : 0 < x.im) (u : ℂ) (m n : ℕ) :
    2 * π * I * (z9_F x u (z9_pt x (m + 1) (n + 1 / 2)) * n22_rho x m) =
      n22_c x u * (n22_a (z7_r x) (I * cexp (-(2 * π * u * z9_b x))) m *
        n22_Dt (crt x) ((-1) ^ (m + 1) * cexp (-(2 * π * u / z9_b x))) n) := by
  have hr := z9_norm_r_lt_one hx
  have hs := norm_crt_lt_one hx
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hj := n22_jTheta_ne_zero (n22_r_ne_zero x) hr
  have hA := n22_neg_qp_ne hs n
  have h6 := n22_six_qp_ne hr m
  have hB : qPochhammerInf (-(crt x ^ 4)) (crt x ^ 4) ≠ 0 := fun h ↦ by
    have := norm_qPochhammerInf_ge_of_norm_le (n22_norm_r4 hs)
      (a := -(crt x ^ 4)) (by rw [norm_neg])
    rw [h, norm_zero] at this
    exact (qPochhammerInf_norm_pos (n22_norm_r4 hs)).not_ge this
  rw [n22_F_pt hx, n22_rho, n22_c, n22_a, n22_Dt]
  field_simp
  ring

/-- **(C₂) of v110**, with convergence: the sum over the poles `p_{m,n}` of
`2πi·F(p)·Res_{y=p} G₂` converges absolutely, to
`c·Σ_{t≥1} [Q^{t²/2+t/4}(i·e^{−2πub})ᵗ·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}]·𝔇_{(−1)ᵗ}`
(`t = m + 1`), and the series over `t` converges. -/
theorem n22_hasSum_C2 (hx : 0 < x.im) (u : ℂ) :
    HasSum (fun mn : ℕ × ℕ ↦ 2 * π * I * (z9_F x u (z9_pt x (mn.1 + 1) (mn.2 + 1 / 2)) *
        n22_res (n22_G2 x) (z9_pt x (mn.1 + 1) (mn.2 + 1 / 2))))
      (n22_c x u * ∑' m : ℕ, n22_a (z7_r x) (I * cexp (-(2 * π * u * z9_b x))) m *
        n22_D (crt x) ((-1) ^ (m + 1) * cexp (-(2 * π * u / z9_b x)))) ∧
    HasSum (fun m : ℕ ↦ n22_a (z7_r x) (I * cexp (-(2 * π * u * z9_b x))) m *
        n22_D (crt x) ((-1) ^ (m + 1) * cexp (-(2 * π * u / z9_b x))))
      (∑' m : ℕ, n22_a (z7_r x) (I * cexp (-(2 * π * u * z9_b x))) m *
        n22_D (crt x) ((-1) ^ (m + 1) * cexp (-(2 * π * u / z9_b x)))) := by
  have hr0 := n22_r_ne_zero x
  have hr := z9_norm_r_lt_one hx
  have hs0 := crt_ne_zero x
  have hs := norm_crt_lt_one hx
  set W := I * cexp (-(2 * π * u * z9_b x)) with hW
  set V := cexp (-(2 * π * u / z9_b x)) with hV
  have hsumm : Summable fun mn : ℕ × ℕ ↦
      n22_a (z7_r x) W mn.1 * n22_Dt (crt x) ((-1) ^ (mn.1 + 1) * V) mn.2 := by
    refine Summable.of_norm ?_
    have h := (n22_summable_norm_a hr0 hr W).mul_of_nonneg (n22_summable_norm_Dt hs0 hs V)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact h.congr fun mn ↦ by rw [norm_mul, n22_norm_Dt_sign]
  have hin : ∀ m : ℕ, HasSum (fun n ↦ n22_a (z7_r x) W m *
      n22_Dt (crt x) ((-1) ^ (m + 1) * V) n)
      (n22_a (z7_r x) W m * n22_D (crt x) ((-1) ^ (m + 1) * V)) := fun m ↦
    (n22_hasSum_D hs0 hs _).mul_left _
  have hout := hsumm.hasSum.prod_fiberwise hin
  refine ⟨?_, hout.summable.hasSum⟩
  rw [hout.tsum_eq]
  exact (hsumm.hasSum.mul_left (n22_c x u)).congr_fun fun mn ↦ by
    rw [n22_res_G2 hx, n22_term hx]

/-- **(C₂) of v110**:
`𝒞₂(u) = c·Σ_{t≥1} [Q^{t²/2+t/4}(i·e^{−2πub})ᵗ·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}]·𝔇_{(−1)ᵗ}`,
`𝔇_± = Σ_{n≥0} Q̃^{n(n+1)/4}(±e^{−2πu/b})ⁿ/(−Q̃; Q̃)_n`.

Scope: `Im x > 0`, every `u ∈ ℂ`; the sum over `t ≥ 1` is indexed by `m = t − 1 ≥ 0`.
`𝒞₂(u)` is the sum over the poles of Theorem 121 of v110 (`n22_C2`), with `Ĝ^{(2)} = Ĝ_{−1}`
defined from `Hi`, `Tt` and the Appell–Lerch sum as in v85, v86 (`n22_Ghat`) and the residue
of `G₂` taken as `lim (y − p)G₂(y)` (`n22_res`; the limit exists, `n22_tendsto_G2`). v110
labels (C₂) a derivation; here it is proved. Not included: Theorem 121 itself (the integral
of `F·G₂` over `Γ` is `ℛ + 𝒞₂`). -/
theorem n22_C2_eq (hx : 0 < x.im) (u : ℂ) :
    n22_C2 x u = n22_c x u * ∑' m : ℕ, n22_a (z7_r x) (I * cexp (-(2 * π * u * z9_b x))) m *
      n22_D (crt x) ((-1) ^ (m + 1) * cexp (-(2 * π * u / z9_b x))) := by
  rw [n22_C2, ← tsum_mul_left]
  exact (n22_hasSum_C2 hx u).1.tsum_eq

end MockTheta.N22
