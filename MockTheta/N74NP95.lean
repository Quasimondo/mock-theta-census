module

public import MockTheta.N74DG
public import MockTheta.N65EP95i
public import QSeries.Analytic.PochPowerSeries
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v114 Lemma P95 (iv) as an identity of analytic functions

For `p ∈ ℂ` with `0 < |p| < 1` and `ε = ±1`, with `G(ε) = n74_d_G ε p`, `G′(ε) = n74_d_Gp ε p`,
`ℱ = n65e_F`, `ℱ̃ = n65e_Ft`, `ℋ = ℱ − ℱ̃` (`n74_n_H`), `w_s = p^{s(s+1)/2}/(p²; p²)_s`:

* `n74_n_G_hasSum`: `G(ε) = Σ_s w_s·ℱ(εp^{−s})` (the double series summed over `r` first);
* `n74_n_Gp_hasSum`: `G′(ε) = Σ_s w_s·ℱ̃(εp^{−s})` (the double series of `G′` summed over `n`
  first, with `Σ_n (p; p²)_n zⁿ = Σ_k (−pz)^k p^{k(k−1)}/(z; p²)_{k+1}`
  (`QSeries.Analytic.pochPow_hasSum`), which is `ℱ̃(y) = −(1 − p)·y⁻¹·f(−p/y)` of Lemma P96
  (ii) at `y = εp^{−s}`);
* `n74_n_H_even`, `n74_n_H_odd`: `ℋ(εp^{−2l}) = ε^l p^{−l(l−1)}(−εp; p²)_l·ℋ(ε)` and
  `ℋ(εp^{−2l−1}) = ε^l p^{−l²}(−εp²; p²)_l·ℋ(ε/p)` (from the two recurrences);
* `n74_n_P95_iv`: `G(ε) − G′(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p)` with
  `α_ε = Σ_l ε^l p^{l²+2l}(−εp; p²)_l/(p²; p²)_{2l}` and
  `β_ε = Σ_l ε^l p^{l²+3l+1}(−εp²; p²)_l/(p²; p²)_{2l+1}` (`n74_n_α`, `n74_n_β`).
-/

@[expose] public section

open Complex Finset Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.N65 QSeries.Analytic

/-- `w_s = p^{s(s+1)/2}/(p²; p²)_s`. -/
def n74_n_w (p : ℂ) (s : ℕ) : ℂ := p ^ (s + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) s

/-- `y_s = ε·p^{−s}`. -/
def n74_n_y (ε p : ℂ) (s : ℕ) : ℂ := ε * (p ^ s)⁻¹

/-- `ℋ = ℱ − ℱ̃`. -/
def n74_n_H (p y : ℂ) : ℂ := n65e_F p y - n65e_Ft p y

/-- The term `ε^l p^{l²+2l}(−εp; p²)_l/(p²; p²)_{2l}` of `α_ε`. -/
def n74_n_αT (ε p : ℂ) (l : ℕ) : ℂ :=
  ε ^ l * p ^ (l ^ 2 + 2 * l) * qPochhammer (-ε * p) (p ^ 2) l /
    qPochhammer (p ^ 2) (p ^ 2) (2 * l)

/-- The term `ε^l p^{l²+3l+1}(−εp²; p²)_l/(p²; p²)_{2l+1}` of `β_ε`. -/
def n74_n_βT (ε p : ℂ) (l : ℕ) : ℂ :=
  ε ^ l * p ^ (l ^ 2 + 3 * l + 1) * qPochhammer (-ε * p ^ 2) (p ^ 2) l /
    qPochhammer (p ^ 2) (p ^ 2) (2 * l + 1)

/-- `α_ε = Σ_l w_{2l}·ε^l p^{−l(l−1)}(−εp; p²)_l`. -/
def n74_n_α (ε p : ℂ) : ℂ := ∑' l : ℕ, n74_n_αT ε p l

/-- `β_ε = Σ_l w_{2l+1}·ε^l p^{−l²}(−εp²; p²)_l`. -/
def n74_n_β (ε p : ℂ) : ℂ := ∑' l : ℕ, n74_n_βT ε p l

variable {ε p : ℂ}

lemma n74_n_eps (hε : ε = 1 ∨ ε = -1) : ε⁻¹ = ε ∧ ε ^ 2 = 1 ∧ ‖ε‖ = 1 := by
  rcases hε with rfl | rfl <;> norm_num

/-! ### `G = Σ_s w_s ℱ(εp^{−s})` -/

lemma n74_n_TD_eq (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (r s : ℕ) :
    n74_d_TD ε p (r, s) = n74_n_w p s *
      (n74_n_y ε p s ^ r * p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r) := by
  have h1 := n74_d_qp_ne hp (k := 3) (by norm_num) r
  have h2 := n74_d_qp_ne hp (k := 2) (by norm_num) s
  have he : p ^ n74_d_e r s * p ^ (r * s) = p ^ (r ^ 2 + r) * p ^ (s + 1).choose 2 := by
    rw [← pow_add, ← pow_add, n74_d_e_add, add_assoc]
  have hps : p ^ (r * s) ≠ 0 := pow_ne_zero _ hp0
  have hy : n74_n_y ε p s ^ r * p ^ (r * s) = ε ^ r := by
    rw [n74_n_y, mul_pow, inv_pow, ← pow_mul, mul_comm s r, mul_assoc, inv_mul_cancel₀ hps,
      mul_one]
  simp only [n74_d_TD, n74_n_w]
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h2 h1)]
  rw [← hy]
  linear_combination (n74_n_y ε p s ^ r * qPochhammer (p ^ 3) (p ^ 2) r *
    qPochhammer (p ^ 2) (p ^ 2) s) * he

/-- `G(ε) = Σ_s w_s·ℱ(εp^{−s})` for `0 < |p| < 1`, `|ε| ≤ 1`. -/
theorem n74_n_G_hasSum (hε : ‖ε‖ ≤ 1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    HasSum (fun s ↦ n74_n_w p s * n65e_F p (n74_n_y ε p s)) (n74_d_G ε p) := by
  have hS := n74_d_TD_summable hε hp
  have hsw : Summable (n74_d_TD ε p ∘ Equiv.prodComm ℕ ℕ) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hS
  have h := hsw.hasSum.prod_fiberwise fun s ↦
    ((n65e_summable_F hp hp0 (n74_n_y ε p s)).hasSum.mul_left (n74_n_w p s)).congr_fun
      fun r ↦ by
        simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
        exact n74_n_TD_eq hp0 hp r s
  have h' : HasSum (fun s ↦ n74_n_w p s * n65e_F p (n74_n_y ε p s))
      (∑' b, n74_d_TD ε p b) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]; exact h
  rw [n74_d_G_eq hε hp0 hp, n74_d_GD]
  exact h'

/-! ### `G′ = Σ_s w_s ℱ̃(εp^{−s})` -/

lemma n74_n_TpD_eq (n s : ℕ) :
    n74_d_TpD ε p (n, s) = n74_n_w p s * p ^ s *
      (qPochhammer p (p ^ 2) n * (-ε * p ^ (s + 1)) ^ n) := by
  simp only [n74_d_TpD, cωt, n74_n_w]
  rw [← pow_mul]
  ring

lemma n74_n_ftT_eq (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (s k : ℕ) :
    n65e_ftT p (n74_n_y ε p s) k = ε * p ^ s *
      ((-(p * (-ε * p ^ (s + 1)))) ^ k * (p ^ 2) ^ k.choose 2 /
        qPochhammer (-ε * p ^ (s + 1)) (p ^ 2) (k + 1)) := by
  have hps : p ^ s ≠ 0 := pow_ne_zero _ hp0
  have hz : -p / n74_n_y ε p s = -ε * p ^ (s + 1) := by
    rcases hε with rfl | rfl <;> simp only [n74_n_y] <;> field_simp <;> ring
  have hy : (n74_n_y ε p s)⁻¹ = ε * p ^ s := by
    rcases hε with rfl | rfl <;> simp [n74_n_y]
  rw [n65e_ftT, hz, hy]
  have hc : (k + 1) * k = 2 * k.choose 2 + 2 * k := by
    rw [n65e_choose, Nat.choose_succ_succ', Nat.choose_one_right]; ring
  rw [hc]
  rcases hε with rfl | rfl <;> ring

lemma n74_n_z_norm (hε : ε = 1 ∨ ε = -1) (hp : ‖p‖ < 1) (s : ℕ) :
    ‖-ε * p ^ (s + 1)‖ < 1 := by
  rw [norm_mul, norm_neg, (n74_n_eps hε).2.2, one_mul, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hp (by omega)

/-- `G′(ε) = Σ_s w_s·ℱ̃(εp^{−s})` for `0 < |p| < 1`, `ε = ±1`. -/
theorem n74_n_Gp_hasSum (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    HasSum (fun s ↦ n74_n_w p s * n65e_Ft p (n74_n_y ε p s)) (n74_d_Gp ε p) := by
  have hε1 : ‖ε‖ ≤ 1 := (n74_n_eps hε).2.2.le
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by norm_num)
  have hS := n74_d_TpD_summable hε1 hp
  have hsw : Summable (n74_d_TpD ε p ∘ Equiv.prodComm ℕ ℕ) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hS
  set X : ℕ → ℂ := fun s ↦ ∑' n : ℕ, qPochhammer p (p ^ 2) n * (-ε * p ^ (s + 1)) ^ n
  have h := hsw.hasSum.prod_fiberwise fun s ↦
    ((pochPow_summable_R (a := p) hp2 (n74_n_z_norm hε hp s)).hasSum.mul_left
      (n74_n_w p s * p ^ s)).congr_fun fun n ↦ by
        simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
        exact n74_n_TpD_eq n s
  have h' : HasSum (fun s ↦ n74_n_w p s * p ^ s * X s) (∑' b, n74_d_TpD ε p b) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]; exact h
  have h2 := h'.mul_left (-ε * (1 - p))
  rw [n74_d_Gp_eq hε1 hp, n74_d_GpD]
  refine h2.congr_fun fun s ↦ ?_
  have hX := (pochPow_hasSum (a := p) hp2 (n74_n_z_norm hε hp s)).tsum_eq
  rw [n65e_Ft, tsum_congr (n74_n_ftT_eq hε hp0 s), tsum_mul_left, hX]
  ring

/-! ### The recurrence of `ℋ` on the orbit -/

lemma n74_n_y_norm (hε : ε = 1 ∨ ε = -1) (s : ℕ) : ‖n74_n_y ε p s‖ = (‖p‖ ^ s)⁻¹ := by
  rw [n74_n_y, norm_mul, (n74_n_eps hε).2.2, one_mul, norm_inv, norm_pow]

lemma n74_n_H_rec (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (s : ℕ) :
    n74_n_H p (n74_n_y ε p (s + 2)) = (p + ε * (p ^ s)⁻¹) * n74_n_H p (n74_n_y ε p s) := by
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  set y := n74_n_y ε p (s + 2)
  have hyn : ‖y‖ = (‖p‖ ^ (s + 2))⁻¹ := n74_n_y_norm hε (s + 2)
  have hps : ‖p‖ ^ (s + 2) < ‖p‖ := by
    calc ‖p‖ ^ (s + 2) ≤ ‖p‖ ^ 2 := pow_le_pow_of_le_one hpn.le hp.le (by omega)
      _ < ‖p‖ := by nlinarith
  have hps0 : 0 < ‖p‖ ^ (s + 2) := by positivity
  have hy0 : y ≠ 0 := by
    rw [← norm_pos_iff, hyn]; positivity
  have hyp : ‖p‖ < ‖y‖ := by
    rw [hyn]
    have h1 : 1 < (‖p‖ ^ (s + 2))⁻¹ := by
      rw [lt_inv_comm₀ one_pos hps0, inv_one]; linarith
    linarith
  have hP := n65e_P_ne_of_norm hp hyp
  have hy1 : y ≠ -1 / p := by
    intro h
    have := congrArg norm h
    rw [hyn, norm_div, norm_neg, norm_one, one_div] at this
    have := inv_injective this
    linarith
  have hy2 : p ^ 2 * y = n74_n_y ε p s := by
    simp only [y, n74_n_y]; rw [pow_add]; field_simp
  have hF := n65e_F_rec hp hp0 y
  have hFt := n65e_Ft_rec hp hp0 hy0 hP hy1
  rw [hy2] at hF hFt
  have e : p * (1 + y * p) = p + ε * (p ^ s)⁻¹ := by
    simp only [y, n74_n_y]; rw [pow_add]; field_simp
  simp only [n74_n_H]
  rw [← e]
  linear_combination hF - hFt

lemma n74_n_H_even (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (l : ℕ) :
    n74_n_H p (n74_n_y ε p (2 * l)) * p ^ (2 * l.choose 2) =
      ε ^ l * qPochhammer (-ε * p) (p ^ 2) l * n74_n_H p ε := by
  induction l with
  | zero => simp [n74_n_y, qPochhammer]
  | succ l ih =>
    have hr := n74_n_H_rec hε hp0 hp (2 * l)
    rw [show 2 * l + 2 = 2 * (l + 1) by ring] at hr
    rw [hr, qPochhammer_succ', Nat.choose_succ_succ', Nat.choose_one_right,
      show 2 * (l + l.choose 2) = 2 * l.choose 2 + 2 * l by ring, pow_add]
    have hp2 : p ^ (2 * l) * (p ^ (2 * l))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0)
    have e2 := (n74_n_eps hε).2.1
    have e3 : (p ^ 2) ^ l = p ^ (2 * l) := by rw [← pow_mul]
    rw [e3]
    linear_combination (p ^ (2 * l) * p + ε) * ih +
      (n74_n_H p (n74_n_y ε p (2 * l)) * p ^ (2 * l.choose 2) * ε) * hp2 +
      (-(ε ^ l * qPochhammer (-ε * p) (p ^ 2) l * n74_n_H p ε) * p * p ^ (2 * l)) * e2

lemma n74_n_H_odd (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (l : ℕ) :
    n74_n_H p (n74_n_y ε p (2 * l + 1)) * p ^ (l ^ 2) =
      ε ^ l * qPochhammer (-ε * p ^ 2) (p ^ 2) l * n74_n_H p (ε / p) := by
  induction l with
  | zero => simp [n74_n_y, qPochhammer, div_eq_mul_inv]
  | succ l ih =>
    have hr := n74_n_H_rec hε hp0 hp (2 * l + 1)
    rw [show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring] at hr
    rw [hr, qPochhammer_succ', show (l + 1) ^ 2 = l ^ 2 + (2 * l + 1) by ring, pow_add]
    have hp2 : p ^ (2 * l + 1) * (p ^ (2 * l + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0)
    have e2 := (n74_n_eps hε).2.1
    have e3 : (p ^ 2) ^ l = p ^ (2 * l) := by rw [← pow_mul]
    rw [e3]
    linear_combination (p ^ (2 * l + 1) * p + ε) * ih +
      (n74_n_H p (n74_n_y ε p (2 * l + 1)) * p ^ (l ^ 2) * ε) * hp2 +
      (-(ε ^ l * qPochhammer (-ε * p ^ 2) (p ^ 2) l * n74_n_H p (ε / p)) * p ^ 2 * p ^ (2 * l)) *
        e2

/-! ### Summability of `α_ε`, `β_ε` -/

lemma n74_n_αT_le (hε : ε = 1 ∨ ε = -1) (hp : ‖p‖ < 1) (l : ℕ) :
    ‖n74_n_αT ε p l‖ ≤ Real.exp (‖p‖ / (1 - ‖p ^ 2‖)) / qPochhammerInf ‖p‖ ‖p‖ * ‖p‖ ^ l := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by norm_num)
  have hRn : ‖(‖p‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hm := qPochhammerInf_norm_pos hRn
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
  have h1 := n74_d_qp_lower (norm_nonneg p) hp le_rfl (k := 2) (by norm_num) (2 * l)
  have h2 := pochPow_norm_le (a := -ε * p) hp2 l
  rw [norm_mul, norm_neg, (n74_n_eps hε).2.2, one_mul] at h2
  have h3 : ‖p‖ ^ (l ^ 2 + 2 * l) ≤ ‖p‖ ^ l :=
    pow_le_pow_of_le_one (norm_nonneg _) hp.le (by nlinarith)
  rw [n74_n_αT, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, (n74_n_eps hε).2.2, one_pow,
    one_mul, div_le_iff₀ (hm.trans_le h1)]
  calc ‖p‖ ^ (l ^ 2 + 2 * l) * ‖qPochhammer (-ε * p) (p ^ 2) l‖
      ≤ ‖p‖ ^ l * Real.exp (‖p‖ / (1 - ‖p ^ 2‖)) := mul_le_mul h3 h2 (norm_nonneg _)
        (by positivity)
    _ = Real.exp (‖p‖ / (1 - ‖p ^ 2‖)) / qPochhammerInf ‖p‖ ‖p‖ * ‖p‖ ^ l *
        qPochhammerInf ‖p‖ ‖p‖ := by field_simp
    _ ≤ _ := by gcongr

lemma n74_n_βT_le (hε : ε = 1 ∨ ε = -1) (hp : ‖p‖ < 1) (l : ℕ) :
    ‖n74_n_βT ε p l‖ ≤
      Real.exp (‖p ^ 2‖ / (1 - ‖p ^ 2‖)) / qPochhammerInf ‖p‖ ‖p‖ * ‖p‖ ^ l := by
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by norm_num)
  have hRn : ‖(‖p‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hm := qPochhammerInf_norm_pos hRn
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
  have h1 := n74_d_qp_lower (norm_nonneg p) hp le_rfl (k := 2) (by norm_num) (2 * l + 1)
  have h2 := pochPow_norm_le (a := -ε * p ^ 2) hp2 l
  rw [norm_mul, norm_neg, (n74_n_eps hε).2.2, one_mul] at h2
  have h3 : ‖p‖ ^ (l ^ 2 + 3 * l + 1) ≤ ‖p‖ ^ l :=
    pow_le_pow_of_le_one (norm_nonneg _) hp.le (by nlinarith)
  rw [n74_n_βT, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, (n74_n_eps hε).2.2, one_pow,
    one_mul, div_le_iff₀ (hm.trans_le h1)]
  calc ‖p‖ ^ (l ^ 2 + 3 * l + 1) * ‖qPochhammer (-ε * p ^ 2) (p ^ 2) l‖
      ≤ ‖p‖ ^ l * Real.exp (‖p ^ 2‖ / (1 - ‖p ^ 2‖)) := mul_le_mul h3 h2 (norm_nonneg _)
        (by positivity)
    _ = Real.exp (‖p ^ 2‖ / (1 - ‖p ^ 2‖)) / qPochhammerInf ‖p‖ ‖p‖ * ‖p‖ ^ l *
        qPochhammerInf ‖p‖ ‖p‖ := by field_simp
    _ ≤ _ := by gcongr

lemma n74_n_αT_summable (hε : ε = 1 ∨ ε = -1) (hp : ‖p‖ < 1) : Summable (n74_n_αT ε p) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left _)
    (n74_n_αT_le hε hp)

lemma n74_n_βT_summable (hε : ε = 1 ∨ ε = -1) (hp : ‖p‖ < 1) : Summable (n74_n_βT ε p) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left _)
    (n74_n_βT_le hε hp)

/-! ### Lemma P95 (iv) -/

lemma n74_n_choose_even (l : ℕ) : (2 * l + 1).choose 2 = 2 * l.choose 2 + (l ^ 2 + 2 * l) := by
  have h1 := n65e_choose (2 * l)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rfl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h2 := n65e_choose m
  zify at h1 h2 ⊢
  nlinarith

lemma n74_n_choose_odd (l : ℕ) : (2 * l + 1 + 1).choose 2 = l ^ 2 + (l ^ 2 + 3 * l + 1) := by
  have h1 := n65e_choose (2 * l + 1)
  zify at h1 ⊢
  nlinarith

lemma n74_n_wH_even (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (l : ℕ) :
    n74_n_w p (2 * l) * n74_n_H p (n74_n_y ε p (2 * l)) = n74_n_αT ε p l * n74_n_H p ε := by
  have h := n74_n_H_even hε hp0 hp l
  have hq := n74_d_qp_ne hp (k := 2) (by norm_num) (2 * l)
  have hpc : p ^ (2 * l.choose 2) ≠ 0 := pow_ne_zero _ hp0
  rw [n74_n_w, n74_n_αT, n74_n_choose_even, pow_add, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  linear_combination p ^ (l ^ 2 + 2 * l) * h

lemma n74_n_wH_odd (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (l : ℕ) :
    n74_n_w p (2 * l + 1) * n74_n_H p (n74_n_y ε p (2 * l + 1)) =
      n74_n_βT ε p l * n74_n_H p (ε / p) := by
  have h := n74_n_H_odd hε hp0 hp l
  have hq := n74_d_qp_ne hp (k := 2) (by norm_num) (2 * l + 1)
  have hpc : p ^ (l ^ 2) ≠ 0 := pow_ne_zero _ hp0
  rw [n74_n_w, n74_n_βT, n74_n_choose_odd, pow_add, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  linear_combination p ^ (l ^ 2 + 3 * l + 1) * h

/-- **Lemma P95 (iv) of v114, analytically**: for `0 < |p| < 1` and `ε = ±1`,
`G(ε) − G′(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p)`. -/
theorem n74_n_P95_iv (hε : ε = 1 ∨ ε = -1) (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n74_d_G ε p - n74_d_Gp ε p = n74_n_α ε p * n74_n_H p ε + n74_n_β ε p * n74_n_H p (ε / p) := by
  have hε1 : ‖ε‖ ≤ 1 := (n74_n_eps hε).2.2.le
  have hD := (n74_n_G_hasSum hε1 hp0 hp).sub (n74_n_Gp_hasSum hε hp0 hp)
  have hE : HasSum (fun l ↦ n74_n_w p (2 * l) * n74_n_H p (n74_n_y ε p (2 * l)))
      (n74_n_α ε p * n74_n_H p ε) :=
    ((n74_n_αT_summable hε hp).hasSum.mul_right _).congr_fun fun l ↦
      n74_n_wH_even hε hp0 hp l
  have hO : HasSum (fun l ↦ n74_n_w p (2 * l + 1) * n74_n_H p (n74_n_y ε p (2 * l + 1)))
      (n74_n_β ε p * n74_n_H p (ε / p)) :=
    ((n74_n_βT_summable hε hp).hasSum.mul_right _).congr_fun fun l ↦
      n74_n_wH_odd hε hp0 hp l
  have hEO := HasSum.even_add_odd
    (f := fun s ↦ n74_n_w p s * n74_n_H p (n74_n_y ε p s)) hE hO
  refine hD.unique (hEO.congr_fun fun s ↦ ?_)
  simp only [n74_n_H]; ring

end MockTheta.N74
