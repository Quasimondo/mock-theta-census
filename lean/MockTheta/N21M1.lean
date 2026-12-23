module

public import MockTheta.N21Defs
public import QSeries.Modular.RogersSlater
import Mathlib.Tactic

/-!
# v24, Proposition M: the series `H(y; q)` at the special points

With `t = q^{1/4}` the series of v6 is `H(y; q) = 𝔥(y) = Σ_m y^m t^{m²}/(t⁴; t⁴)_m`
(`n21_m_h t y`, `n21_m_H_eq`). For `‖t‖ < 1`, with the Rogers–Ramanujan sums
`G(Q) = Σ Q^{n²}/(Q; Q)_n` (`n21_m_rG`), `H(Q) = Σ Q^{n²+n}/(Q; Q)_n` (`n21_m_rH`):

* `n21_m_h_sub`: `𝔥(y) − 𝔥(t⁴y) = y·t·𝔥(t²y)`;
* `n21_m_h_casorati`: `𝔥(1)𝔥(−t²) + 𝔥(−1)𝔥(t²) = 2` (the Casoratian
  `W(y) = 𝔥(y)𝔥(−t²y) + 𝔥(−y)𝔥(t²y)` is invariant under `y ↦ t²y` and `W(0) = 2`); this is
  the identity (R5) of v24, `G(t)H(−t) + G(−t)H(t) = 2(−t²; t²)_∞²`, in the form used;
* `n21_m_h_one`, `n21_m_h_neg_one`, `n21_m_h_sq`, `n21_m_h_neg_sq` (the identities (S1), (S2)
  of v24 at `±t`): `(−t²; t²)_∞·𝔥(±1) = G(±t)`, `(−t²; t²)_∞·𝔥(±t²) = H(±t)`;
* `n21_m_he_one`, `n21_m_ho_one`, `n21_m_he_sq`, `n21_m_ho_sq` ((S3)–(S6) at `q = t⁴`): the even
  and odd parts of `𝔥` at `y = 1` and `y = t² = q^{1/2}` times `(q; q²)_∞` are `G(q⁴)`,
  `t·H(−q)`, `G(−q)`, `t³·H(q⁴)`.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular QSeries.Analytic QSeries.Identities

/-- The first Rogers–Ramanujan sum `G(Q) = Σ_n Q^{n²}/(Q; Q)_n`. -/
def n21_m_rG (Q : ℂ) : ℂ := ∑' n : ℕ, Q ^ n ^ 2 / (Q; Q)_n

/-- The second Rogers–Ramanujan sum `H(Q) = Σ_n Q^{n²+n}/(Q; Q)_n`. -/
def n21_m_rH (Q : ℂ) : ℂ := ∑' n : ℕ, Q ^ (n ^ 2 + n) / (Q; Q)_n

/-- `𝔥(y) = Σ_m y^m t^{m²}/(t⁴; t⁴)_m`, that is `H(y; q)` with `t = q^{1/4}`. -/
def n21_m_h (t y : ℂ) : ℂ := ∑' m : ℕ, y ^ m * t ^ m ^ 2 / (t ^ 4; t ^ 4)_m

lemma n21_m_norm_pow_four {t : ℂ} (ht : ‖t‖ < 1) : ‖t ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)

lemma n21_m_norm_term_le {t : ℂ} (ht : ‖t‖ < 1) (y : ℂ) (m : ℕ) :
    ‖y ^ m * t ^ m ^ 2 / (t ^ 4; t ^ 4)_m‖ ≤
      (‖t‖ ^ 2) ^ m.choose 2 * (‖t‖ * ‖y‖) ^ m / qPochhammerInf ‖t ^ 4‖ ‖t ^ 4‖ := by
  have h4 := n21_m_norm_pow_four ht
  have hδ := qPochhammerInf_norm_pos h4
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have e : ‖y‖ ^ m * ‖t‖ ^ m ^ 2 = (‖t‖ ^ 2) ^ m.choose 2 * (‖t‖ * ‖y‖) ^ m := by
    rw [← two_mul_choose_two_add m, pow_add, pow_mul, mul_pow]; ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) hδ
    (qPochhammerInf_norm_le_norm_qPochhammer h4 m)

lemma n21_m_summable_bound {t : ℂ} (ht : ‖t‖ < 1) (R : ℝ) :
    Summable fun m : ℕ ↦
      (‖t‖ ^ 2) ^ m.choose 2 * (‖t‖ * R) ^ m / qPochhammerInf ‖t ^ 4‖ ‖t ^ 4‖ :=
  (summable_pow_choose_two_mul_pow_of_nonneg (by positivity)
    (pow_lt_one₀ (norm_nonneg t) ht two_ne_zero) (‖t‖ * R)).div_const _

lemma n21_m_summable_h {t : ℂ} (ht : ‖t‖ < 1) (y : ℂ) :
    Summable fun m : ℕ ↦ y ^ m * t ^ m ^ 2 / (t ^ 4; t ^ 4)_m :=
  Summable.of_norm_bounded (n21_m_summable_bound ht ‖y‖) fun m ↦ n21_m_norm_term_le ht y m

lemma n21_m_h_zero (t : ℂ) : n21_m_h t 0 = 1 := by
  rw [n21_m_h, tsum_eq_single 0 fun m hm ↦ by rw [zero_pow hm, zero_mul, zero_div]]
  simp

/-- `𝔥(y) − 𝔥(t⁴y) = y·t·𝔥(t²y)`. -/
lemma n21_m_h_sub {t : ℂ} (ht : ‖t‖ < 1) (y : ℂ) :
    n21_m_h t y - n21_m_h t (t ^ 4 * y) = y * t * n21_m_h t (t ^ 2 * y) := by
  have h4 := n21_m_norm_pow_four ht
  have hs := (n21_m_summable_h ht y).sub (n21_m_summable_h ht (t ^ 4 * y))
  rw [n21_m_h, n21_m_h, n21_m_h,
    ← (n21_m_summable_h ht y).tsum_sub (n21_m_summable_h ht (t ^ 4 * y)), ← tsum_mul_left,
    hs.tsum_eq_zero_add]
  simp only [pow_zero, sub_self, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hne := qPochhammer_self_ne_zero h4 (m + 1)
  rw [qPochhammer_succ'] at hne ⊢
  have h1 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  field_simp
  ring

lemma n21_m_tendsto_h {t : ℂ} (ht : ‖t‖ < 1) : Tendsto (n21_m_h t) (𝓝 0) (𝓝 1) := by
  have hδ := qPochhammerInf_norm_pos (n21_m_norm_pow_four ht)
  have hc : ContinuousOn (n21_m_h t) (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun m ↦ ?_) (n21_m_summable_bound ht 1) fun m y hy ↦ ?_
    · fun_prop
    · refine (n21_m_norm_term_le ht y m).trans (div_le_div_of_nonneg_right ?_ hδ.le)
      have hy1 : ‖y‖ ≤ 1 := by simpa using hy
      gcongr
  have h0 := (hc.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)).tendsto
  rwa [n21_m_h_zero] at h0

/-- **The Casoratian**: `𝔥(1)𝔥(−t²) + 𝔥(−1)𝔥(t²) = 2`. -/
theorem n21_m_h_casorati {t : ℂ} (ht : ‖t‖ < 1) :
    n21_m_h t 1 * n21_m_h t (-t ^ 2) + n21_m_h t (-1) * n21_m_h t (t ^ 2) = 2 := by
  obtain ⟨W, hW⟩ : ∃ W : ℂ → ℂ, ∀ y, W y = n21_m_h t y * n21_m_h t (-(t ^ 2 * y)) +
      n21_m_h t (-y) * n21_m_h t (t ^ 2 * y) := ⟨_, fun _ ↦ rfl⟩
  have hstep : ∀ y, W (t ^ 2 * y) = W y := fun y ↦ by
    have h1 := n21_m_h_sub ht y
    have h2 := n21_m_h_sub ht (-y)
    rw [mul_neg, mul_neg] at h2
    rw [hW, hW, show t ^ 2 * (t ^ 2 * y) = t ^ 4 * y by ring]
    linear_combination -n21_m_h t (t ^ 2 * y) * h2 - n21_m_h t (-(t ^ 2 * y)) * h1
  have hiter : ∀ n : ℕ, W ((t ^ 2) ^ n) = W 1 := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ', hstep, ih]
  have hH := n21_m_tendsto_h ht
  have c1 : Tendsto (fun y : ℂ ↦ -(t ^ 2 * y)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun y : ℂ ↦ -(t ^ 2 * y) := by fun_prop
    simpa using hc.tendsto 0
  have c2 : Tendsto (fun y : ℂ ↦ -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℂ)).tendsto 0
  have c3 : Tendsto (fun y : ℂ ↦ t ^ 2 * y) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun y : ℂ ↦ t ^ 2 * y := by fun_prop
    simpa using hc.tendsto 0
  have hlim : Tendsto W (𝓝 0) (𝓝 2) := by
    have h := (hH.mul (hH.comp c1)).add ((hH.comp c2).mul (hH.comp c3))
    rw [show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num] at h
    exact h.congr fun y ↦ (hW y).symm
  have hseq : Tendsto (fun n : ℕ ↦ (t ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_sq_lt_one ht)
  have h2 := tendsto_nhds_unique (tendsto_const_nhds (x := W 1))
    ((hlim.comp hseq).congr hiter)
  rw [hW, mul_one] at h2
  exact h2

/-! ### Even and odd parts -/

lemma n21_m_h_even_odd {t : ℂ} (ht : ‖t‖ < 1) (y : ℂ) :
    (n21_m_h t y + n21_m_h t (-y)) / 2 =
        ∑' m : ℕ, y ^ (2 * m) * t ^ (2 * m) ^ 2 / (t ^ 4; t ^ 4)_(2 * m) ∧
      (n21_m_h t y - n21_m_h t (-y)) / 2 =
        ∑' m : ℕ, y ^ (2 * m + 1) * t ^ (2 * m + 1) ^ 2 / (t ^ 4; t ^ 4)_(2 * m + 1) := by
  have hinj0 : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ two_ne_zero
  have hinj1 : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega
  have he : ∀ z : ℂ, Summable fun m : ℕ ↦
      z ^ (2 * m) * t ^ (2 * m) ^ 2 / (t ^ 4; t ^ 4)_(2 * m) := fun z ↦
    (n21_m_summable_h ht z).comp_injective hinj0
  have ho : ∀ z : ℂ, Summable fun m : ℕ ↦
      z ^ (2 * m + 1) * t ^ (2 * m + 1) ^ 2 / (t ^ 4; t ^ 4)_(2 * m + 1) := fun z ↦
    (n21_m_summable_h ht z).comp_injective hinj1
  have e1 : ∀ z : ℂ, n21_m_h t z =
      ∑' m : ℕ, z ^ (2 * m) * t ^ (2 * m) ^ 2 / (t ^ 4; t ^ 4)_(2 * m) +
      ∑' m : ℕ, z ^ (2 * m + 1) * t ^ (2 * m + 1) ^ 2 / (t ^ 4; t ^ 4)_(2 * m + 1) := fun z ↦
    (tsum_even_add_odd (f := fun k : ℕ ↦ z ^ k * t ^ k ^ 2 / (t ^ 4; t ^ 4)_k) (he z)
      (ho z)).symm
  have e3 : ∑' m : ℕ, (-y) ^ (2 * m) * t ^ (2 * m) ^ 2 / (t ^ 4; t ^ 4)_(2 * m) =
      ∑' m : ℕ, y ^ (2 * m) * t ^ (2 * m) ^ 2 / (t ^ 4; t ^ 4)_(2 * m) :=
    tsum_congr fun m ↦ by rw [(even_two_mul m).neg_pow]
  have e4 : ∑' m : ℕ, (-y) ^ (2 * m + 1) * t ^ (2 * m + 1) ^ 2 / (t ^ 4; t ^ 4)_(2 * m + 1) =
      -∑' m : ℕ, y ^ (2 * m + 1) * t ^ (2 * m + 1) ^ 2 / (t ^ 4; t ^ 4)_(2 * m + 1) := by
    rw [← tsum_neg]
    exact tsum_congr fun m ↦ by rw [(odd_two_mul_add_one m).neg_pow]; ring
  rw [e1 y, e1 (-y), e3, e4]
  constructor <;> ring

lemma n21_m_neg_one_pow_sq (m : ℕ) : (-1 : ℂ) ^ m ^ 2 = (-1) ^ m := by
  rw [← two_mul_choose_two_add m, pow_add, pow_mul]; simp

/-! ### The identities (S1), (S2) at `±t` -/

lemma n21_m_h_one {t : ℂ} (ht : ‖t‖ < 1) : (-t ^ 2; t ^ 2)_∞ * n21_m_h t 1 = n21_m_rG t := by
  rw [n21_m_h, n21_m_rG, ← rogers_sum_pow_four_G ht]
  congr 1
  exact tsum_congr fun m ↦ by rw [one_pow, one_mul]

lemma n21_m_h_neg_one {t : ℂ} (ht : ‖t‖ < 1) :
    (-t ^ 2; t ^ 2)_∞ * n21_m_h t (-1) = n21_m_rG (-t) := by
  have h := rogers_sum_pow_four_G (q := -t) (by rwa [norm_neg])
  rw [neg_sq, show (-t) ^ 4 = t ^ 4 by ring] at h
  rw [n21_m_h, n21_m_rG, ← h]
  congr 1
  exact tsum_congr fun m ↦ by rw [neg_pow t (m ^ 2), n21_m_neg_one_pow_sq]

lemma n21_m_h_sq {t : ℂ} (ht : ‖t‖ < 1) : (-t ^ 2; t ^ 2)_∞ * n21_m_h t (t ^ 2) = n21_m_rH t := by
  rw [n21_m_h, n21_m_rH, ← rogers_sum_pow_four_H ht]
  congr 1
  exact tsum_congr fun m ↦ by congr 1; ring

lemma n21_m_h_neg_sq {t : ℂ} (ht : ‖t‖ < 1) :
    (-t ^ 2; t ^ 2)_∞ * n21_m_h t (-t ^ 2) = n21_m_rH (-t) := by
  have h := rogers_sum_pow_four_H (q := -t) (by rwa [norm_neg])
  rw [neg_sq, show (-t) ^ 4 = t ^ 4 by ring] at h
  rw [n21_m_h, n21_m_rH, ← h]
  congr 1
  refine tsum_congr fun m ↦ ?_
  congr 1
  rw [neg_pow t (m ^ 2 + 2 * m), pow_add (-1 : ℂ), n21_m_neg_one_pow_sq, neg_pow (t ^ 2) m,
    pow_mul (-1 : ℂ) 2 m]
  ring

/-! ### The identities (S3)–(S6) at `q = t⁴` -/

lemma n21_m_he_one {t : ℂ} (ht : ‖t‖ < 1) :
    (t ^ 4; (t ^ 4) ^ 2)_∞ * ((n21_m_h t 1 + n21_m_h t (-1)) / 2) = n21_m_rG ((t ^ 4) ^ 4) := by
  rw [(n21_m_h_even_odd ht 1).1, n21_m_rG, ← rogers_sum_even_G4 (n21_m_norm_pow_four ht)]
  congr 1
  exact tsum_congr fun m ↦ by congr 1; ring

lemma n21_m_ho_one {t : ℂ} (ht : ‖t‖ < 1) :
    (t ^ 4; (t ^ 4) ^ 2)_∞ * ((n21_m_h t 1 - n21_m_h t (-1)) / 2) = t * n21_m_rH (-t ^ 4) := by
  rw [(n21_m_h_even_odd ht 1).2, n21_m_rH, ← rogers_sum_odd_Hneg (n21_m_norm_pow_four ht),
    mul_left_comm t, ← tsum_mul_left (a := t)]
  congr 1
  exact tsum_congr fun m ↦ by rw [← mul_div_assoc]; congr 1; ring

lemma n21_m_he_sq {t : ℂ} (ht : ‖t‖ < 1) :
    (t ^ 4; (t ^ 4) ^ 2)_∞ * ((n21_m_h t (t ^ 2) + n21_m_h t (-t ^ 2)) / 2) =
      n21_m_rG (-t ^ 4) := by
  rw [(n21_m_h_even_odd ht (t ^ 2)).1, n21_m_rG,
    ← rogers_sum_even_Gneg (n21_m_norm_pow_four ht)]
  congr 1
  exact tsum_congr fun m ↦ by congr 1; ring

lemma n21_m_ho_sq {t : ℂ} (ht : ‖t‖ < 1) :
    (t ^ 4; (t ^ 4) ^ 2)_∞ * ((n21_m_h t (t ^ 2) - n21_m_h t (-t ^ 2)) / 2) =
      t ^ 3 * n21_m_rH ((t ^ 4) ^ 4) := by
  rw [(n21_m_h_even_odd ht (t ^ 2)).2, n21_m_rH, ← rogers_sum_odd_H4 (n21_m_norm_pow_four ht),
    mul_left_comm (t ^ 3), ← tsum_mul_left (a := t ^ 3)]
  congr 1
  exact tsum_congr fun m ↦ by rw [← mul_div_assoc]; congr 1; ring

/-! ### `H(y; q)` as `𝔥` -/

lemma n21_m_qOf_four (x : ℂ) : qOf (x / 4) ^ 4 = qOf x := by
  rw [qOf_pow]; congr 1; push_cast; ring

lemma n21_m_qOf_half (x : ℂ) : qOf (x / 4) ^ 2 = qOf (x / 2) := by
  rw [qOf_pow]; congr 1; push_cast; ring

lemma n21_m_H_eq (x y : ℂ) : n21_H x y = n21_m_h (qOf (x / 4)) y := by
  rw [n21_H, n21_m_h]
  refine tsum_congr fun m ↦ ?_
  rw [n21_m_qOf_four, qOf_pow]
  congr 3; push_cast; ring

lemma n21_m_norm_lt {x : ℂ} (hx : 0 < x.im) : ‖qOf (x / 4)‖ < 1 :=
  norm_qOf_lt_one (by rw [Complex.div_ofNat_im]; positivity)

end MockTheta.N21
