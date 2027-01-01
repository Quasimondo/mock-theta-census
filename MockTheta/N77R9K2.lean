module

public import MockTheta.N77R9HEta
public import MockTheta.N77R9M21An
public import QSeries.Modular.ThetaPairS
public import QSeries.Analytic.AltGaussRate
public import QSeries.Analytic.SinPiSeven
import Mathlib.Tactic

/-!
# v281 Theorem 318 (2) at `k = 2`: the radius `p = −e^{−t/2}`

For `Re t > 0` and `p = −e^{−t/2}` (the cusp `h/k = 1/2`, `t = 2t_{v115}`), as `t → 0` in every
sector `|arg t| ≤ α₀ < π/2` (`OnePlusO`, `QSeries/Analytic/SectorOnePlus.lean`):

* `β₋(p) = −2(1 + O(|t|))` (`n77_r9_betaMinus_k2`), from the false theta series of
  Observation M21 and `QSeries.Analytic.onePlusO_alt_gauss`;
* `(p; p²)_∞ = e^{π²/(12t) − t/48}(−e^{−2π²/t}; e^{−4π²/t})_∞` exactly (`n77_r9_poch_k2`);
* `−β₋ℋ(−1/p) = 4e^{π²/(12t)}(1 + O(|t|))` (`n77_r9_minus_k2`);
* `α₊(p)`, `β₊(p)` in modular form (`n77_r9_alphaPlus_k2`, `n77_r9_betaPlus_k2`), from the
  products of Observation M21 and `QSeries.Modular.pairPlus_t`, `pairMinus_t`;
* `−α₊ℋ(+1) − β₊ℋ(+1/p) = −4√(2π/(7t)) sin(3π/7) e^{5π²/(84t)}(1 + O(|t|))`
  (`n77_r9_plus_k2`), the `β₊`-term being `e^{−4π²/(7t)}` times smaller (`n77_r9_betaH_k2`);
* the combination `n77_r9_thm318_k2`.
-/

open Complex QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

/-- The radius `p = −e^{−t/2}`. -/
def n77_r9_pk (t : ℂ) : ℂ := -cexp (-(t / 2))

lemma n77_r9_pk_norm {t : ℂ} (ht : 0 < t.re) : ‖n77_r9_pk t‖ < 1 := by
  rw [n77_r9_pk, norm_neg, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [neg_re, div_ofNat_re]; linarith

lemma n77_r9_pk_ne {t : ℂ} : n77_r9_pk t ≠ 0 := by
  rw [n77_r9_pk, neg_ne_zero]; exact Complex.exp_ne_zero _

lemma n77_r9_pk_pow (t : ℂ) (n : ℕ) : n77_r9_pk t ^ n = (-1) ^ n * cexp (-((n : ℂ) * t / 2)) := by
  rw [n77_r9_pk, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring

lemma n77_r9_pk_pow_odd (t : ℂ) (a j : ℕ) :
    n77_r9_pk t ^ (2 * a + j * (j + 1) + 1) =
      -cexp (-(((2 * a + j * (j + 1) + 1 : ℕ) : ℂ) * t / 2)) := by
  rw [n77_r9_pk_pow]
  have h : (-1 : ℂ) ^ (2 * a + j * (j + 1) + 1) = -1 := by
    rw [pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      (Nat.even_mul_succ_self j).neg_one_pow, one_mul]
  rw [h]; ring

/-- `p^{21j² + bj + c} = −e^{−t(21j² + bj + c)/2}` as a value of `gaussW`. -/
lemma n77_r9_pk_pow_gauss (t : ℂ) (a j b c : ℕ)
    (h : 21 * j ^ 2 + b * j + c = 2 * a + j * (j + 1) + 1) :
    n77_r9_pk t ^ (21 * j ^ 2 + b * j + c) = -gaussW (21 / 2) (b / 2) (c / 2) t j := by
  rw [h, n77_r9_pk_pow_odd, gaussW, gaussF]
  congr 2
  have : ((2 * a + j * (j + 1) + 1 : ℕ) : ℂ) = ((21 * j ^ 2 + b * j + c : ℕ) : ℂ) := by rw [h]
  rw [this]; push_cast; ring

lemma n77_r9_summable_gauss {t : ℂ} (ht : 0 < t.re) (b c : ℕ) :
    Summable fun j : ℕ ↦ (-1 : ℂ) ^ j * gaussW (21 / 2) (b / 2) (c / 2) t j := by
  refine Summable.of_norm_bounded (summable_exp_neg_mul_sq (a := t.re * (21 / 2)) (by positivity))
    fun j ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have := norm_gaussW_le (A := 21 / 2) (B := b / 2) (C := c / 2) (by positivity) (by positivity)
    ht.le (Nat.cast_nonneg (α := ℝ) j)
  simpa [mul_assoc] using this

/-- `F_{b,c}(t) = 2Σ_j (−1)^j e^{−t(21j² + bj + c)/2}`. -/
def n77_r9_F (b c : ℕ) (t : ℂ) : ℂ :=
  2 * ∑' j : ℕ, (-1) ^ j * gaussW (21 / 2) (b / 2) (c / 2) t j

lemma n77_r9_F_onePlusO (b c : ℕ) : OnePlusO (n77_r9_F b c) :=
  onePlusO_alt_gauss (by norm_num) (by positivity) (by positivity)

/-- The factor `f` with `β₋ = −2f`. -/
def n77_r9_fm (t : ℂ) : ℂ :=
  ((n77_r9_F 11 1 t + n77_r9_F 17 3 t) / 2 + (n77_r9_F 25 7 t + n77_r9_F 31 11 t) / 2) / 2

lemma n77_r9_fm_onePlusO : OnePlusO n77_r9_fm :=
  ((n77_r9_F_onePlusO 11 1).half_add (n77_r9_F_onePlusO 17 3)).half_add
    ((n77_r9_F_onePlusO 25 7).half_add (n77_r9_F_onePlusO 31 11))

/-- **`β₋(−e^{−t/2}) = −2(1 + O(|t|))`** (v281 Theorem 318 (2a) at `k = 2`). -/
theorem n77_r9_betaMinus_k2 {t : ℂ} (ht : 0 < t.re) :
    n74_n_β (-1) (n77_r9_pk t) = -2 * n77_r9_fm t := by
  have hH := (n77_r9_M21_analytic (n77_r9_pk_norm ht)).2.2.1
  have e : ∀ j : ℕ, (-1 : ℂ) ^ j * (n77_r9_pk t ^ (21 * j ^ 2 + 11 * j + 1) +
      n77_r9_pk t ^ (21 * j ^ 2 + 17 * j + 3) + n77_r9_pk t ^ (21 * j ^ 2 + 25 * j + 7) +
        n77_r9_pk t ^ (21 * j ^ 2 + 31 * j + 11)) =
      -((-1) ^ j * gaussW (21 / 2) (11 / 2) (1 / 2) t j +
        (-1) ^ j * gaussW (21 / 2) (17 / 2) (3 / 2) t j +
        ((-1) ^ j * gaussW (21 / 2) (25 / 2) (7 / 2) t j +
          (-1) ^ j * gaussW (21 / 2) (31 / 2) (11 / 2) t j)) := fun j ↦ by
    have h1 := n77_r9_pk_pow_gauss t (10 * j ^ 2 + 5 * j) j 11 1 (by ring)
    have h2 := n77_r9_pk_pow_gauss t (10 * j ^ 2 + 8 * j + 1) j 17 3 (by ring)
    have h3 := n77_r9_pk_pow_gauss t (10 * j ^ 2 + 12 * j + 3) j 25 7 (by ring)
    have h4 := n77_r9_pk_pow_gauss t (10 * j ^ 2 + 15 * j + 5) j 31 11 (by ring)
    push_cast at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  simp only [e] at hH
  have s1 := n77_r9_summable_gauss ht 11 1
  have s2 := n77_r9_summable_gauss ht 17 3
  have s3 := n77_r9_summable_gauss ht 25 7
  have s4 := n77_r9_summable_gauss ht 31 11
  push_cast at s1 s2 s3 s4
  have hs := ((s1.add s2).add (s3.add s4)).hasSum.neg
  rw [hH.unique hs, (s1.add s2).tsum_add (s3.add s4), s1.tsum_add s2, s3.tsum_add s4]
  simp only [n77_r9_fm, n77_r9_F]; push_cast; ring

/-- **`(p; p²)_∞ = e^{π²/(12t) − t/48}·(−e^{−2π²/t}; e^{−4π²/t})_∞`** at `p = −e^{−t/2}`. -/
theorem n77_r9_poch_k2 {t : ℂ} (ht : 0 < t.re) :
    qPochhammerInf (n77_r9_pk t) (n77_r9_pk t ^ 2) =
      cexp (π ^ 2 / (12 * t) - t / 48) *
        qPochhammerInf (-cexp (-(2 * π ^ 2 / t))) (cexp (-(4 * π ^ 2 / t))) := by
  have h := weber_t (l := 1) one_pos ht
  simp only [Complex.ofReal_one, one_mul, mul_one] at h
  have e1 : n77_r9_pk t = -cexp (-(1 / 2 * t)) := by rw [n77_r9_pk]; ring_nf
  have e2 : n77_r9_pk t ^ 2 = cexp (-t) := by
    rw [n77_r9_pk_pow]; push_cast; ring_nf
  rw [e2, e1, h]

/-- `(−e^{−2π²/t}; e^{−4π²/t})_∞ = 1 + O(|t|)`. -/
lemma n77_r9_R_onePlusO {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (s : ℂ) (hs : ‖s‖ ≤ 1) :
    OnePlusO fun t ↦ qPochhammerInf (s * cexp (-(A / t))) (cexp (-(B / t))) := by
  refine OnePlusO.poch hA hB (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · rw [norm_mul, Complex.norm_exp]
    calc ‖s‖ * Real.exp (-(A / t)).re ≤ 1 * Real.exp (-(A / t)).re := by gcongr
      _ = _ := by
        rw [one_mul]; congr 1
        rw [neg_re, div_eq_mul_one_div, Complex.re_ofReal_mul]
  · rw [Complex.norm_exp, neg_re, div_eq_mul_one_div, Complex.re_ofReal_mul]

/-- **`−β₋ℋ(−1/p) = 4e^{π²/(12t)}(1 + O(|t|))`** at `p = −e^{−t/2}` (v281 Theorem 318 (2a),
`k = 2`). -/
theorem n77_r9_minus_k2 : ∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ t : ℂ, 0 < t.re →
    -n74_n_β (-1) (n77_r9_pk t) * n74_n_H (n77_r9_pk t) (-1 / n77_r9_pk t) =
      4 * cexp (π ^ 2 / (12 * t)) * g t := by
  refine ⟨fun t ↦ n77_r9_fm t * ((1 + cexp (-(1 / 2) * t)) / 2) * cexp (-(1 / 48) * t) *
    qPochhammerInf (-1 * cexp (-((2 * π ^ 2 : ℝ) / t))) (cexp (-((4 * π ^ 2 : ℝ) / t))),
    ?_, fun t ht ↦ ?_⟩
  · refine ((n77_r9_fm_onePlusO.mul (OnePlusO.one.half_add (OnePlusO.cexp_mul _))).mul
      (OnePlusO.cexp_mul _)).mul (n77_r9_R_onePlusO (by positivity) (by positivity) _ (by simp))
  · have hH := (n77_r9_H_eta n77_r9_pk_ne (n77_r9_pk_norm ht)).2.2.2.1
    rw [hH, n77_r9_betaMinus_k2 ht, n77_r9_poch_k2 ht]
    have e : cexp (π ^ 2 / (12 * t) - t / 48) =
        cexp (π ^ 2 / (12 * t)) * cexp (-(1 / 48) * t) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e, n77_r9_pk]
    push_cast
    have e2 : cexp (-(t / 2)) = cexp (-(1 / 2) * t) := by congr 1; ring
    rw [e2]; ring_nf

/-! ### `α₊` at `p = −e^{−t/2}` -/

lemma n77_r9_pk_pow_eq (t : ℂ) (n : ℕ) (x : ℂ) (hx : x * 28 = n) :
    n77_r9_pk t ^ n = (-1) ^ n * cexp (-(x * 14 * t)) := by
  rw [n77_r9_pk_pow]; congr 2; rw [← hx]; ring

lemma n77_r9_pk_pow_even (t : ℂ) (n : ℕ) (x : ℂ) (hx : x * 28 = n) (he : Even n) :
    n77_r9_pk t ^ n = cexp (-(x * 14 * t)) := by
  rw [n77_r9_pk_pow_eq t n x hx, he.neg_one_pow, one_mul]

lemma n77_r9_pk_pow_odd2 (t : ℂ) (n : ℕ) (x : ℂ) (hx : x * 28 = n) (he : Odd n) :
    n77_r9_pk t ^ n = -cexp (-(x * 14 * t)) := by
  rw [n77_r9_pk_pow_eq t n x hx, he.neg_one_pow]; ring

/-- `R₊(c) = (q'e(c); q')_∞(q'e(−c); q')_∞`, `q' = e^{−4π²/(λt)}`. -/
def n77_r9_Rp (l : ℝ) (c t : ℂ) : ℂ :=
  (cexp (-(4 * π ^ 2 / (l * t))) * qOf c; cexp (-(4 * π ^ 2 / (l * t))))_∞ *
    (cexp (-(4 * π ^ 2 / (l * t))) * qOf (-c); cexp (-(4 * π ^ 2 / (l * t))))_∞

/-- `R₋(c) = (q'^{1/2}e(c); q')_∞(q'^{1/2}e(−c); q')_∞`. -/
def n77_r9_Rm (l : ℝ) (c t : ℂ) : ℂ :=
  (cexp (-(2 * π ^ 2 / (l * t))) * qOf c; cexp (-(4 * π ^ 2 / (l * t))))_∞ *
    (cexp (-(2 * π ^ 2 / (l * t))) * qOf (-c); cexp (-(4 * π ^ 2 / (l * t))))_∞

/-- `N = (−q'; q')_∞` and `N₁ = (−q'^{1/2}; q')_∞`, `Q = (q'; q')_∞`. -/
def n77_r9_N (l : ℝ) (t : ℂ) : ℂ :=
  (-cexp (-(4 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞

def n77_r9_Q (l : ℝ) (t : ℂ) : ℂ :=
  (cexp (-(4 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞

lemma n77_r9_poch_onePlusO {l A : ℝ} (hl : 0 < l) (hA : 0 < A) (s : ℂ) (hs : ‖s‖ ≤ 1) :
    OnePlusO fun t ↦ (cexp (-(A * π ^ 2 / (l * t))) * s; cexp (-(4 * π ^ 2 / (l * t))))_∞ := by
  refine (n77_r9_R_onePlusO (A := A * π ^ 2 / l) (B := 4 * π ^ 2 / l) (by positivity)
    (by positivity) s hs).congr fun t _ ↦ ?_
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  rw [mul_comm s]; congr 3 <;> field_simp

lemma n77_r9_norm_qOf_real (c : ℝ) : ‖qOf (c : ℂ)‖ ≤ 1 := by
  rw [norm_qOf]; simp

lemma n77_r9_Rp_onePlusO {l : ℝ} (hl : 0 < l) (c : ℝ) : OnePlusO (n77_r9_Rp l c) := by
  have h1 := n77_r9_poch_onePlusO hl (A := 4) (by norm_num) _ (n77_r9_norm_qOf_real c)
  have h2 := n77_r9_poch_onePlusO hl (A := 4) (by norm_num) _ (n77_r9_norm_qOf_real (-c))
  push_cast at h2
  exact h1.mul h2

lemma n77_r9_Rm_onePlusO {l : ℝ} (hl : 0 < l) (c : ℝ) : OnePlusO (n77_r9_Rm l c) := by
  have h1 := n77_r9_poch_onePlusO hl (A := 2) (by norm_num) _ (n77_r9_norm_qOf_real c)
  have h2 := n77_r9_poch_onePlusO hl (A := 2) (by norm_num) _ (n77_r9_norm_qOf_real (-c))
  push_cast at h2
  exact h1.mul h2

lemma n77_r9_N_onePlusO {l : ℝ} (hl : 0 < l) : OnePlusO (n77_r9_N l) := by
  refine (n77_r9_poch_onePlusO hl (A := 4) (by norm_num) (-1) (by simp)).congr fun t _ ↦ ?_
  simp [n77_r9_N]

lemma n77_r9_Q_onePlusO {l : ℝ} (hl : 0 < l) : OnePlusO (n77_r9_Q l) := by
  refine (n77_r9_poch_onePlusO hl (A := 4) (by norm_num) 1 (by simp)).congr fun t _ ↦ ?_
  simp [n77_r9_Q]

/-- The constant `√2/(4 sin(π/7) sin(2π/7))` of `α₊`. -/
def n77_r9_Ka : ℂ := (√2 : ℝ) / (4 * Complex.sin (π * (1 / 7)) * Complex.sin (π * (2 / 7)))

/-- The linear exponent of `α₊`. -/
def n77_r9_γa : ℂ := -(14 / 48) - 7 * ((1 / 7 : ℂ) ^ 2 - 1 / 7 + 1 / 6 +
    ((2 / 7) ^ 2 - 2 / 7 + 1 / 6) +
      ((3 / 28) ^ 2 - 3 / 28 + 1 / 6) + ((5 / 28) ^ 2 - 5 / 28 + 1 / 6) +
      ((7 / 28) ^ 2 - 7 / 28 + 1 / 6) +
  ((9 / 28) ^ 2 - 9 / 28 + 1 / 6) + ((11 / 28) ^ 2 - 11 / 28 + 1 / 6))

/-- The factor `1 + O(|t|)` of `α₊`. -/
def n77_r9_Fa (t : ℂ) : ℂ :=
  cexp (n77_r9_γa * t) * n77_r9_N 14 t /
    (n77_r9_Rp 14 (1 / 7) t * n77_r9_Rp 14 (2 / 7) t * n77_r9_Rm 14 (3 / 28) t *
      n77_r9_Rm 14 (5 / 28) t * n77_r9_Rm 14 (7 / 28) t * n77_r9_Rm 14 (9 / 28) t *
        n77_r9_Rm 14 (11 / 28) t)

lemma n77_r9_Fa_onePlusO : OnePlusO n77_r9_Fa := by
  have hl : (0 : ℝ) < 14 := by norm_num
  have h := ((OnePlusO.cexp_mul n77_r9_γa).mul (n77_r9_N_onePlusO hl)).div
    ((((((n77_r9_Rp_onePlusO hl (1 / 7)).mul (n77_r9_Rp_onePlusO hl (2 / 7))).mul
      (n77_r9_Rm_onePlusO hl (3 / 28))).mul (n77_r9_Rm_onePlusO hl (5 / 28))).mul
        (n77_r9_Rm_onePlusO hl (7 / 28))).mul (n77_r9_Rm_onePlusO hl (9 / 28)) |>.mul
          (n77_r9_Rm_onePlusO hl (11 / 28)))
  refine h.congr fun t _ ↦ ?_
  simp only [n77_r9_Fa]; push_cast; ring_nf

/-- **`α₊(−e^{−t/2}) = √2/(4 sin(π/7) sin(2π/7))·e^{−π²/(42t)}·(1 + O(|t|))`**. -/
theorem n77_r9_alphaPlus_k2 {t : ℂ} (ht : 0 < t.re) :
    n74_n_α 1 (n77_r9_pk t) = n77_r9_Ka * cexp (-(π ^ 2 / (42 * t))) * n77_r9_Fa t := by
  have ht0 := t_ne_zero_of_re ht
  have hl : (0 : ℝ) < 14 := by norm_num
  have hM := (n77_r9_M21_analytic (n77_r9_pk_norm ht)).1
  have h28 : n77_r9_pk t ^ 28 = cexp (-((14 : ℝ) * t)) := by
    rw [n77_r9_pk_pow_even t 28 1 (by norm_num) (by decide)]; push_cast; ring_nf
  have hpe : ∀ (n : ℕ) (x : ℂ), x * 28 = n → Even n →
      (n77_r9_pk t ^ n; n77_r9_pk t ^ 28)_∞ =
          (cexp (-(x * (14 : ℝ) * t)); cexp (-((14 : ℝ) * t)))_∞ :=
    fun n x hx he ↦ by rw [h28, n77_r9_pk_pow_even t n x hx he]; push_cast; rfl
  have hpo : ∀ (n : ℕ) (x : ℂ), x * 28 = n → Odd n →
      (n77_r9_pk t ^ n; n77_r9_pk t ^ 28)_∞ =
          (-cexp (-(x * (14 : ℝ) * t)); cexp (-((14 : ℝ) * t)))_∞ :=
    fun n x hx he ↦ by rw [h28, n77_r9_pk_pow_odd2 t n x hx he]; push_cast; rfl
  have hD : ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
      (n77_r9_pk t ^ a; n77_r9_pk t ^ 28)_∞ =
      ((n77_r9_pk t ^ 4; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 24; n77_r9_pk t ^ 28)_∞) *
      ((n77_r9_pk t ^ 8; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 20; n77_r9_pk t ^ 28)_∞) *
      ((n77_r9_pk t ^ 3; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 25; n77_r9_pk t ^ 28)_∞) *
      ((n77_r9_pk t ^ 5; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 23; n77_r9_pk t ^ 28)_∞) *
      ((n77_r9_pk t ^ 7; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 21; n77_r9_pk t ^ 28)_∞) *
      ((n77_r9_pk t ^ 9; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 19; n77_r9_pk t ^ 28)_∞) *
      ((n77_r9_pk t ^ 11; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ 17; n77_r9_pk t ^ 28)_∞) := by
    simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.prod_singleton]
    ring
  have hP : ∀ (n m : ℕ) (c : ℂ), c * 28 = n → (1 - c) * 28 = m → Even n → Even m →
      (n77_r9_pk t ^ n; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ m; n77_r9_pk t ^ 28)_∞ =
        2 * Complex.sin (π * c) *
          cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) + (14 : ℝ) * (c ^ 2 - c + 1 / 6) / 2 * t) *
            n77_r9_Rp 14 c t := fun n m c hn hm hen hem ↦ by
    rw [hpe n c hn hen, hpe m (1 - c) hm hem]; exact pairPlus_t hl ht c
  have hMm : ∀ (n m : ℕ) (c : ℂ), c * 28 = n → (1 - c) * 28 = m → Odd n → Odd m →
      (n77_r9_pk t ^ n; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ m; n77_r9_pk t ^ 28)_∞ =
        cexp (π ^ 2 / (6 * (14 : ℝ) * t) + (14 : ℝ) * (c ^ 2 - c + 1 / 6) / 2 * t) *
            n77_r9_Rm 14 c t := fun n m c hn hm hen hem ↦ by
    rw [hpo n c hn hen, hpo m (1 - c) hm hem]; exact pairMinus_t hl ht c
  have hN : (n77_r9_pk t ^ 14; n77_r9_pk t ^ 28)_∞ =
      (√2 : ℝ) * cexp (-(π ^ 2 / (6 * (14 : ℝ) * t)) - (14 : ℝ) * t / 48) * n77_r9_N 14 t := by
    rw [hpe 14 (1 / 2) (by norm_num) (by decide)]; exact weberOne_t hl ht
  have hne : ∀ n : ℕ, 1 ≤ n → (n77_r9_pk t ^ n; n77_r9_pk t ^ 28)_∞ ≠ 0 := fun n hn ↦
    n77_r9_poch_ne (n77_r9_pk_norm ht) (n77_r9_np_lt (n77_r9_pk_norm ht) n hn)
      (n77_r9_np (n77_r9_pk_norm ht) 28 (by norm_num))
  have hpne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (n77_r9_pk t ^ n; n77_r9_pk t ^ 28)_∞ * (n77_r9_pk t ^ m; n77_r9_pk t ^ 28)_∞ ≠ 0 :=
    fun n m hn hm ↦ mul_ne_zero (hne n hn) (hne m hm)
  have p4 := hP 4 24 (1 / 7) (by norm_num) (by norm_num) (by decide) (by decide)
  have p8 := hP 8 20 (2 / 7) (by norm_num) (by norm_num) (by decide) (by decide)
  have m3 := hMm 3 25 (3 / 28) (by norm_num) (by norm_num) (by decide) (by decide)
  have m5 := hMm 5 23 (5 / 28) (by norm_num) (by norm_num) (by decide) (by decide)
  have m7 := hMm 7 21 (7 / 28) (by norm_num) (by norm_num) (by decide) (by decide)
  have m9 := hMm 9 19 (9 / 28) (by norm_num) (by norm_num) (by decide) (by decide)
  have m11 := hMm 11 17 (11 / 28) (by norm_num) (by norm_num) (by decide) (by decide)
  have n4 := hpne 4 24 (by norm_num) (by norm_num)
  have n8 := hpne 8 20 (by norm_num) (by norm_num)
  have n3 := hpne 3 25 (by norm_num) (by norm_num)
  have n5 := hpne 5 23 (by norm_num) (by norm_num)
  have n7 := hpne 7 21 (by norm_num) (by norm_num)
  have n9 := hpne 9 19 (by norm_num) (by norm_num)
  have n11 := hpne 11 17 (by norm_num) (by norm_num)
  rw [p4] at n4; rw [p8] at n8; rw [m3] at n3; rw [m5] at n5; rw [m7] at n7; rw [m9] at n9
  rw [m11] at n11
  rw [hD, p4, p8, m3, m5, m7, m9, m11, hN] at hM
  simp only [ne_eq, mul_eq_zero, not_or] at n4 n8 n3 n5 n7 n9 n11
  set X := n74_n_α 1 (n77_r9_pk t)
  set E4 := cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
      (14 : ℝ) * ((1 / 7 : ℂ) ^ 2 - 1 / 7 + 1 / 6) / 2 * t)
  set E8 := cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
      (14 : ℝ) * ((2 / 7 : ℂ) ^ 2 - 2 / 7 + 1 / 6) / 2 * t)
  set E3 := cexp (π ^ 2 / (6 * (14 : ℝ) * t) +
      (14 : ℝ) * ((3 / 28 : ℂ) ^ 2 - 3 / 28 + 1 / 6) / 2 * t)
  set E5 := cexp (π ^ 2 / (6 * (14 : ℝ) * t) +
      (14 : ℝ) * ((5 / 28 : ℂ) ^ 2 - 5 / 28 + 1 / 6) / 2 * t)
  set E7 := cexp (π ^ 2 / (6 * (14 : ℝ) * t) +
      (14 : ℝ) * ((7 / 28 : ℂ) ^ 2 - 7 / 28 + 1 / 6) / 2 * t)
  set E9 := cexp (π ^ 2 / (6 * (14 : ℝ) * t) +
      (14 : ℝ) * ((9 / 28 : ℂ) ^ 2 - 9 / 28 + 1 / 6) / 2 * t)
  set E11 := cexp (π ^ 2 / (6 * (14 : ℝ) * t) +
    (14 : ℝ) * ((11 / 28 : ℂ) ^ 2 - 11 / 28 + 1 / 6) / 2 * t)
  have hexp : cexp (-(π ^ 2 / (6 * (14 : ℝ) * t)) - (14 : ℝ) * t / 48) =
      cexp (-(π ^ 2 / (42 * t))) * cexp (n77_r9_γa * t) * (E4 * E8 * E3 * E5 * E7 * E9 * E11) := by
    simp only [E4, E8, E3, E5, E7, E9, E11, ← Complex.exp_add]
    congr 1; simp only [n77_r9_γa]; push_cast; field_simp; ring
  rw [hexp] at hM
  have hE : E4 * E8 * E3 * E5 * E7 * E9 * E11 ≠ 0 := by
    simp only [E4, E8, E3, E5, E7, E9, E11, ← Complex.exp_add]; exact Complex.exp_ne_zero _
  set R := n77_r9_Rp 14 (1 / 7) t * n77_r9_Rp 14 (2 / 7) t * n77_r9_Rm 14 (3 / 28) t *
      n77_r9_Rm 14 (5 / 28) t * n77_r9_Rm 14 (7 / 28) t * n77_r9_Rm 14 (9 / 28) t *
        n77_r9_Rm 14 (11 / 28) t with hR
  have hR0 : R ≠ 0 := by
    simp only [hR, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨⟨n4.2, n8.2⟩, n3.2⟩, n5.2⟩, n7.2⟩, n9.2⟩, n11.2⟩
  have hs1 : Complex.sin (π * (1 / 7)) ≠ 0 := n4.1.1.2
  have hs2 : Complex.sin (π * (2 / 7)) ≠ 0 := n8.1.1.2
  have key : (E4 * E8 * E3 * E5 * E7 * E9 * E11) * (X * (4 * Complex.sin (π * (1 / 7)) *
      Complex.sin (π * (2 / 7)) * R) - (√2 : ℝ) * cexp (-(π ^ 2 / (42 * t))) *
        cexp (n77_r9_γa * t) * n77_r9_N 14 t) = 0 := by
    simp only [hR]; linear_combination hM
  have h2 := (mul_eq_zero.1 key).resolve_left hE
  have h3 : X = (√2 : ℝ) * cexp (-(π ^ 2 / (42 * t))) * cexp (n77_r9_γa * t) * n77_r9_N 14 t /
      (4 * Complex.sin (π * (1 / 7)) * Complex.sin (π * (2 / 7)) * R) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hs1) hs2) hR0)]
    linear_combination h2
  rw [h3]; simp only [n77_r9_Ka, n77_r9_Fa, ← hR]; ring

/-! ### `−α₊ℋ(+1)` at `p = −e^{−t/2}` -/

/-- `s_λ(t) = (λt/(2π))^{1/2}`. -/
def n77_r9_s (l : ℝ) (t : ℂ) : ℂ := ((l : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ)

lemma n77_r9_s_sq (l : ℝ) (t : ℂ) : n77_r9_s l t ^ 2 = (l : ℂ) * t / (2 * π) := by
  rw [n77_r9_s, one_div]; exact cpow_ofNat_inv_pow _ 2

lemma n77_r9_s_ne {l : ℝ} (hl : 0 < l) {t : ℂ} (ht : t ≠ 0) : n77_r9_s l t ≠ 0 := by
  intro h
  have := n77_r9_s_sq l t
  rw [h] at this
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have : (l : ℂ) * t / (2 * π) ≠ 0 :=
    div_ne_zero (mul_ne_zero hl' ht) (mul_ne_zero two_ne_zero hπ)
  simp_all

/-- `E_d` at `p = −e^{−t/2}` for `d = 2λ`: `s_λ·E_d = e^{−π²/(6λt) + λt/24}·Q_λ`. -/
lemma n77_r9_E_k2 {t : ℂ} (ht : 0 < t.re) (l : ℝ) (hl : 0 < l) (d : ℕ) (hd : (d : ℂ) = 2 * l)
    (he : Even d) :
    n77_r9_s l t * n77_r9_E (n77_r9_pk t) d =
      cexp (-(π ^ 2 / (6 * l * t)) + l * t / 24) * n77_r9_Q l t := by
  have h := eta_t hl ht
  have e : n77_r9_pk t ^ d = cexp (-(l * t)) := by
    rw [n77_r9_pk_pow, he.neg_one_pow, one_mul]; congr 1; rw [hd]; ring
  rw [n77_r9_E, e]; exact h

/-- The factor `1 + O(|t|)` of `−α₊ℋ(+1)`. -/
def n77_r9_Ga (t : ℂ) : ℂ :=
  ((1 + cexp (-(1 / 2) * t)) / 2) * cexp ((1 / 6) * t) * n77_r9_Fa t *
    (n77_r9_Q 2 t ^ 3 / n77_r9_Q 1 t ^ 2)

lemma n77_r9_Ga_onePlusO : OnePlusO n77_r9_Ga :=
  (((OnePlusO.one.half_add (OnePlusO.cexp_mul _)).mul (OnePlusO.cexp_mul _)).mul
    n77_r9_Fa_onePlusO).mul (((n77_r9_Q_onePlusO (by norm_num)).pow 3).div
      ((n77_r9_Q_onePlusO (by norm_num)).pow 2))

/-- **`−α₊ℋ(+1) = −2K_α s₂^{−1} e^{5π²/(84t)}(1 + O(|t|))`** at `p = −e^{−t/2}`, with
`K_α = √2/(4 sin(π/7) sin(2π/7))`, `s₂ = (t/π)^{1/2}`. -/
theorem n77_r9_alphaH_k2 {t : ℂ} (ht : 0 < t.re) :
    -n74_n_α 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) 1 =
      -2 * n77_r9_Ka * (n77_r9_s 2 t)⁻¹ * cexp (5 * π ^ 2 / (84 * t)) * n77_r9_Ga t := by
  have ht0 := t_ne_zero_of_re ht
  have hH := (n77_r9_H_eta n77_r9_pk_ne (n77_r9_pk_norm ht)).1
  have h1 := n77_r9_E_k2 ht 1 one_pos 2 (by norm_num) (by decide)
  have h2 := n77_r9_E_k2 ht 2 two_pos 4 (by norm_num) (by decide)
  have hs1 := n77_r9_s_ne (l := 1) one_pos ht0
  have hs2 := n77_r9_s_ne (l := 2) two_pos ht0
  have hp2 : ‖n77_r9_pk t ^ 2‖ < 1 := n77_r9_np_lt (n77_r9_pk_norm ht) 2 (by norm_num)
  have hE2 : n77_r9_E (n77_r9_pk t) 2 ≠ 0 :=
    n77_r9_poch_ne (n77_r9_pk_norm ht) hp2 (n77_r9_np (n77_r9_pk_norm ht) 2 (by norm_num))
  have hQ1 : n77_r9_Q 1 t ≠ 0 := by
    intro h; rw [h, mul_zero] at h1
    exact mul_ne_zero hs1 hE2 h1
  rw [n77_r9_alphaPlus_k2 ht]
  set e1 := cexp (-(π ^ 2 / (6 * ((1 : ℝ) : ℂ) * t)) + ((1 : ℝ) : ℂ) * t / 24)
  set e2 := cexp (-(π ^ 2 / (6 * ((2 : ℝ) : ℂ) * t)) + ((2 : ℝ) : ℂ) * t / 24)
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have hexp : cexp (-(π ^ 2 / (42 * t))) * e2 ^ 3 =
      cexp (5 * π ^ 2 / (84 * t)) * cexp ((1 / 6) * t) * e1 ^ 2 := by
    simp only [e1, e2, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hH' : n74_n_H (n77_r9_pk t) 1 = 2 * (1 - n77_r9_pk t) * n77_r9_E (n77_r9_pk t) 4 ^ 3 /
      n77_r9_E (n77_r9_pk t) 2 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hE2)]; exact hH
  have hE2' : n77_r9_E (n77_r9_pk t) 2 = e1 * n77_r9_Q 1 t / n77_r9_s 1 t := by
    rw [eq_div_iff hs1, ← h1]; ring
  have hE4' : n77_r9_E (n77_r9_pk t) 4 = e2 * n77_r9_Q 2 t / n77_r9_s 2 t := by
    rw [eq_div_iff hs2, ← h2]; ring
  rw [hH', hE2', hE4']
  have q1 := n77_r9_s_sq 1 t
  have q2 := n77_r9_s_sq 2 t
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [n77_r9_Ga, n77_r9_pk]
  rw [show cexp (-(t / 2)) = cexp (-(1 / 2) * t) by congr 1; ring]
  push_cast at q1 q2
  generalize cexp (-(π ^ 2 / (42 * t))) = A at hexp ⊢
  generalize cexp (5 * π ^ 2 / (84 * t)) = B at hexp ⊢
  generalize cexp ((1 / 6) * t) = C at hexp ⊢
  generalize cexp (-(1 / 2) * t) = P
  field_simp
  linear_combination (-2 * n77_r9_Ka * n77_r9_Fa t * (1 + P) * n77_r9_Q 2 t ^ 3 *
    n77_r9_s 1 t ^ 2) * hexp + (n77_r9_Ka * n77_r9_Fa t * (1 + P) * n77_r9_Q 2 t ^ 3 * B * C *
      e1 ^ 2) * (q2 - 2 * q1)

/-! ### `β₊` and `β₊ℋ(+1/p)` at `p = −e^{−t/2}` -/

/-- The constant of `β₊`: `2⁶·sin(π/14) sin(2π/14) sin(3π/14) sin²(5π/14) sin(6π/14)·√2`. -/
def n77_r9_Kd : ℂ := 2 ^ 6 * (Complex.sin (π * (1 / 14)) * Complex.sin (π * (2 / 14)) *
  Complex.sin (π * (3 / 14)) * Complex.sin (π * (5 / 14)) ^ 2 * Complex.sin (π * (6 / 14))) *
    (√2 : ℝ)

/-- The linear exponent of the denominator of `β₊`. -/
def n77_r9_γd : ℂ := 7 * (((1 / 14 : ℂ) ^ 2 - 1 / 14 + 1 / 6) + ((2 / 14) ^ 2 - 2 / 14 + 1 / 6) +
  ((3 / 14) ^ 2 - 3 / 14 + 1 / 6) + 2 * ((5 / 14) ^ 2 - 5 / 14 + 1 / 6) +
    ((6 / 14) ^ 2 - 6 / 14 + 1 / 6)) - 14 / 48

/-- The product `R'` of the dual factors of `β₊`. -/
def n77_r9_Rd (t : ℂ) : ℂ :=
  n77_r9_Rp 14 (1 / 14) t * n77_r9_Rp 14 (2 / 14) t * n77_r9_Rp 14 (3 / 14) t *
    n77_r9_Rp 14 (5 / 14) t ^ 2 * n77_r9_Rp 14 (6 / 14) t * n77_r9_N 14 t

lemma n77_r9_Rd_onePlusO : OnePlusO n77_r9_Rd := by
  have hl : (0 : ℝ) < 14 := by norm_num
  have h := (((((n77_r9_Rp_onePlusO hl (1 / 14)).mul (n77_r9_Rp_onePlusO hl (2 / 14))).mul
    (n77_r9_Rp_onePlusO hl (3 / 14))).mul ((n77_r9_Rp_onePlusO hl (5 / 14)).pow 2)).mul
      (n77_r9_Rp_onePlusO hl (6 / 14))).mul (n77_r9_N_onePlusO hl)
  refine h.congr fun t _ ↦ ?_
  simp only [n77_r9_Rd]; push_cast; ring_nf

/-- **`β₊(−e^{−t/2}) = p·e^{13π²/(84t) − γt}/(K_d R')`**, `R' = 1 + O(|t|)`. -/
theorem n77_r9_betaPlus_k2 {t : ℂ} (ht : 0 < t.re) :
    n74_n_β 1 (n77_r9_pk t) * (n77_r9_Kd * cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) *
      n77_r9_Rd t) = n77_r9_pk t := by
  have hl : (0 : ℝ) < 14 := by norm_num
  have hM := (n77_r9_M21_analytic (n77_r9_pk_norm ht)).2.1
  have hfil : (Finset.range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10) =
      {1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13} := by decide
  have h14 : (n77_r9_pk t ^ 2) ^ 14 = cexp (-((14 : ℝ) * t)) := by
    rw [← pow_mul, n77_r9_pk_pow_even t 28 1 (by norm_num) (by decide)]; push_cast; ring_nf
  have hq : ∀ (m : ℕ) (x : ℂ), x * 14 = m →
      ((n77_r9_pk t ^ 2) ^ m; (n77_r9_pk t ^ 2) ^ 14)_∞ =
        (cexp (-(x * (14 : ℝ) * t)); cexp (-((14 : ℝ) * t)))_∞ := fun m x hx ↦ by
    rw [h14, ← pow_mul, n77_r9_pk_pow_even t (2 * m) x (by push_cast; rw [← hx]; ring)
      (even_two_mul m)]; push_cast; rfl
  have hP : ∀ (n m : ℕ) (c : ℂ), c * 14 = n → (1 - c) * 14 = m →
      ((n77_r9_pk t ^ 2) ^ n; (n77_r9_pk t ^ 2) ^ 14)_∞ *
        ((n77_r9_pk t ^ 2) ^ m; (n77_r9_pk t ^ 2) ^ 14)_∞ =
        2 * Complex.sin (π * c) *
          cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) + (14 : ℝ) * (c ^ 2 - c + 1 / 6) / 2 * t) *
            n77_r9_Rp 14 c t := fun n m c hn hm ↦ by
    rw [hq n c hn, hq m (1 - c) hm]; exact pairPlus_t hl ht c
  have h7 : ((n77_r9_pk t ^ 2) ^ 7; (n77_r9_pk t ^ 2) ^ 14)_∞ =
      (√2 : ℝ) * cexp (-(π ^ 2 / (6 * (14 : ℝ) * t)) - (14 : ℝ) * t / 48) * n77_r9_N 14 t := by
    rw [hq 7 (1 / 2) (by norm_num)]; exact weberOne_t hl ht
  rw [hfil] at hM
  simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.prod_singleton] at hM
  have hD : ∀ f : ℕ → ℂ, f 1 * (f 2 * (f 3 * (f 5 * (f 6 * (f 7 * (f 8 * (f 9 * (f 11 * (f 12 *
      f 13))))))))) * (f 5 * f 9) =
      (f 1 * f 13) * (f 2 * f 12) * (f 3 * f 11) * (f 5 * f 9) ^ 2 * (f 6 * f 8) * f 7 :=
    fun f ↦ by ring
  rw [mul_assoc, hD (fun m ↦ ((n77_r9_pk t ^ 2) ^ m; (n77_r9_pk t ^ 2) ^ 14)_∞),
    hP 1 13 (1 / 14) (by norm_num) (by norm_num), hP 2 12 (2 / 14) (by norm_num) (by norm_num),
    hP 3 11 (3 / 14) (by norm_num) (by norm_num), hP 5 9 (5 / 14) (by norm_num) (by norm_num),
    hP 6 8 (6 / 14) (by norm_num) (by norm_num), h7] at hM
  have hexp : cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) =
      cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
          (14 : ℝ) * ((1 / 14 : ℂ) ^ 2 - 1 / 14 + 1 / 6) / 2 * t) *
      cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
          (14 : ℝ) * ((2 / 14 : ℂ) ^ 2 - 2 / 14 + 1 / 6) / 2 * t) *
      cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
          (14 : ℝ) * ((3 / 14 : ℂ) ^ 2 - 3 / 14 + 1 / 6) / 2 * t) *
      cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
        (14 : ℝ) * ((5 / 14 : ℂ) ^ 2 - 5 / 14 + 1 / 6) / 2 * t) ^ 2 *
      cexp (-(π ^ 2 / (3 * (14 : ℝ) * t)) +
          (14 : ℝ) * ((6 / 14 : ℂ) ^ 2 - 6 / 14 + 1 / 6) / 2 * t) *
      cexp (-(π ^ 2 / (6 * (14 : ℝ) * t)) - (14 : ℝ) * t / 48) := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp only [n77_r9_γd]; push_cast; field_simp; ring
  rw [hexp]; simp only [n77_r9_Kd, n77_r9_Rd]; linear_combination hM

/-- `W' = (−e^{−2π²/t}; e^{−4π²/t})_∞`, so that `(p; p²)_∞ = e^{π²/(12t) − t/48}·W'`. -/
def n77_r9_W (t : ℂ) : ℂ := (-cexp (-(2 * π ^ 2 / t)); cexp (-(4 * π ^ 2 / t)))_∞

lemma n77_r9_W_onePlusO : OnePlusO n77_r9_W := by
  refine (n77_r9_poch_onePlusO (l := 1) one_pos (A := 2) (by norm_num) (-1) (by simp)).congr
    fun t _ ↦ ?_
  simp [n77_r9_W]

/-- The linear exponent of `β₊ℋ(+1/p)`/main. -/
def n77_r9_γb : ℂ := 1 / 6 - n77_r9_γd + 3 / 48 - 1 / 4

/-- The constant `4/(K_α K_d)`. -/
def n77_r9_c0 : ℂ := 4 / (n77_r9_Ka * n77_r9_Kd)

/-- The factor `1 + O(|t|)` of `β₊ℋ(+1/p)`. -/
def n77_r9_Gb (t : ℂ) : ℂ :=
  cexp (-(1 / 2) * t) * ((1 + cexp (-(1 / 2) * t)) / 2) * cexp (n77_r9_γb * t) *
    (n77_r9_Q 1 t ^ 4 / (n77_r9_Rd t * n77_r9_W t ^ 3 * n77_r9_Q 2 t ^ 3))

lemma n77_r9_Gb_onePlusO : OnePlusO n77_r9_Gb :=
  (((OnePlusO.cexp_mul _).mul (OnePlusO.one.half_add (OnePlusO.cexp_mul _))).mul
    (OnePlusO.cexp_mul _)).mul (((n77_r9_Q_onePlusO one_pos).pow 4).div
      ((n77_r9_Rd_onePlusO.mul (n77_r9_W_onePlusO.pow 3)).mul
        ((n77_r9_Q_onePlusO two_pos).pow 3)))

lemma n77_r9_csin_ne (c : ℝ) (h0 : 0 < c) (h1 : c < 1) : Complex.sin (π * c) ≠ 0 := by
  rw [show (π : ℂ) * c = ((π * c : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'

lemma n77_r9_csin_ne2 (c : ℝ) (h0 : 0 < c) (h1 : c < 1) (z : ℂ) (hz : z = c) :
    Complex.sin (π * z) ≠ 0 := by rw [hz]; exact n77_r9_csin_ne c h0 h1

lemma n77_r9_Ka_ne : n77_r9_Ka ≠ 0 := by
  have s1 := n77_r9_csin_ne2 (1 / 7) (by norm_num) (by norm_num) (1 / 7) (by push_cast; ring)
  have s2 := n77_r9_csin_ne2 (2 / 7) (by norm_num) (by norm_num) (2 / 7) (by push_cast; ring)
  have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [n77_r9_Ka]; exact div_ne_zero this (mul_ne_zero (mul_ne_zero (by norm_num) s1) s2)

lemma n77_r9_Kd_ne : n77_r9_Kd ≠ 0 := by
  have s1 := n77_r9_csin_ne2 (1 / 14) (by norm_num) (by norm_num) (1 / 14) (by push_cast; ring)
  have s2 := n77_r9_csin_ne2 (2 / 14) (by norm_num) (by norm_num) (2 / 14) (by push_cast; ring)
  have s3 := n77_r9_csin_ne2 (3 / 14) (by norm_num) (by norm_num) (3 / 14) (by push_cast; ring)
  have s5 := n77_r9_csin_ne2 (5 / 14) (by norm_num) (by norm_num) (5 / 14) (by push_cast; ring)
  have s6 := n77_r9_csin_ne2 (6 / 14) (by norm_num) (by norm_num) (6 / 14) (by push_cast; ring)
  have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [n77_r9_Kd]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero s1 s2) s3) (pow_ne_zero 2 s5)) s6)) this

/-- **`β₊ℋ(+1/p) = (−2K_α s₂^{−1}e^{5π²/(84t)})·c₀e^{−4π²/(7t)}·(1 + O(|t|))`** at
`p = −e^{−t/2}`: exponentially smaller than `−α₊ℋ(+1)`. -/
theorem n77_r9_betaH_k2 {t : ℂ} (ht : 0 < t.re) :
    n74_n_β 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) (1 / n77_r9_pk t) =
      (-2 * n77_r9_Ka * (n77_r9_s 2 t)⁻¹ * cexp (5 * π ^ 2 / (84 * t))) *
        (n77_r9_c0 * cexp (-(((4 * π ^ 2 / 7 : ℝ) : ℂ) / t)) * n77_r9_Gb t) := by
  have ht0 := t_ne_zero_of_re ht
  have hpn := n77_r9_pk_norm ht
  have hH := (n77_r9_H_eta n77_r9_pk_ne hpn).2.1
  have hB := n77_r9_betaPlus_k2 ht
  have h1 := n77_r9_E_k2 ht 1 one_pos 2 (by norm_num) (by decide)
  have h2 := n77_r9_E_k2 ht 2 two_pos 4 (by norm_num) (by decide)
  have hs1 := n77_r9_s_ne (l := 1) one_pos ht0
  have hs2 := n77_r9_s_ne (l := 2) two_pos ht0
  have hp2 : ‖n77_r9_pk t ^ 2‖ < 1 := n77_r9_np_lt hpn 2 (by norm_num)
  have hp4 : ‖n77_r9_pk t ^ 4‖ < 1 := n77_r9_np_lt hpn 4 (by norm_num)
  have hE2 : n77_r9_E (n77_r9_pk t) 2 ≠ 0 :=
    n77_r9_poch_ne hpn hp2 (n77_r9_np hpn 2 (by norm_num))
  have hE4 : n77_r9_E (n77_r9_pk t) 4 ≠ 0 :=
    n77_r9_poch_ne hpn hp4 (n77_r9_np hpn 4 (by norm_num))
  have hWc : qPochhammerInf (n77_r9_pk t) (n77_r9_pk t ^ 2) ≠ 0 :=
    n77_r9_poch_ne hpn hpn (n77_r9_np hpn 2 (by norm_num))
  -- `E₁ = (p; p²)_∞·E₂`
  have hE1 : n77_r9_E (n77_r9_pk t) 1 =
      qPochhammerInf (n77_r9_pk t) (n77_r9_pk t ^ 2) * n77_r9_E (n77_r9_pk t) 2 := by
    rw [n77_r9_E, n77_r9_E, pow_one, qPochhammerInf_split_an _ hpn, ← sq]
  have hW := n77_r9_poch_k2 ht
  have hD0 : n77_r9_Kd * cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) * n77_r9_Rd t ≠ 0 := by
    intro h; rw [h, mul_zero] at hB; exact n77_r9_pk_ne hB.symm
  have hβ : n74_n_β 1 (n77_r9_pk t) = n77_r9_pk t /
      (n77_r9_Kd * cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) * n77_r9_Rd t) := by
    rw [eq_div_iff hD0]; exact hB
  have hH' : n74_n_H (n77_r9_pk t) (1 / n77_r9_pk t) = (1 - n77_r9_pk t) *
      n77_r9_E (n77_r9_pk t) 2 ^ 4 /
        (qPochhammerInf (n77_r9_pk t) (n77_r9_pk t ^ 2) ^ 3 * n77_r9_E (n77_r9_pk t) 4 ^ 3) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 hWc) (pow_ne_zero 3 hE4))]
    rw [hE1] at hH
    apply mul_left_cancel₀ (pow_ne_zero 3 hE2)
    linear_combination hH
  set e1 := cexp (-(π ^ 2 / (6 * ((1 : ℝ) : ℂ) * t)) + ((1 : ℝ) : ℂ) * t / 24)
  set e2 := cexp (-(π ^ 2 / (6 * ((2 : ℝ) : ℂ) * t)) + ((2 : ℝ) : ℂ) * t / 24)
  have hE2' : n77_r9_E (n77_r9_pk t) 2 = e1 * n77_r9_Q 1 t / n77_r9_s 1 t := by
    rw [eq_div_iff hs1, ← h1]; ring
  have hE4' : n77_r9_E (n77_r9_pk t) 4 = e2 * n77_r9_Q 2 t / n77_r9_s 2 t := by
    rw [eq_div_iff hs2, ← h2]; ring
  have hexp : e1 ^ 4 = cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) *
      cexp (π ^ 2 / (12 * t) - t / 48) ^ 3 * e2 ^ 3 * cexp (5 * π ^ 2 / (84 * t)) *
        cexp (-(((4 * π ^ 2 / 7 : ℝ) : ℂ) / t)) * cexp (n77_r9_γb * t) := by
    simp only [e1, e2, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp only [n77_r9_γb]; push_cast; field_simp; ring
  have q1 := n77_r9_s_sq 1 t
  have q2 := n77_r9_s_sq 2 t
  push_cast at q1 q2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hKa : n77_r9_Ka ≠ 0 := n77_r9_Ka_ne
  have hKd : n77_r9_Kd ≠ 0 := n77_r9_Kd_ne
  have hRd : n77_r9_Rd t ≠ 0 := fun h ↦ hD0 (by rw [h, mul_zero])
  have hW0 : n77_r9_W t ≠ 0 := fun h ↦ hWc (by rw [hW]; simp only [n77_r9_W] at h; rw [h, mul_zero])
  have hQ1 : n77_r9_Q 1 t ≠ 0 := fun h ↦ by
    have := h1; rw [h, mul_zero] at this; exact mul_ne_zero hs1 hE2 this
  have hQ2 : n77_r9_Q 2 t ≠ 0 := fun h ↦ by
    have := h2; rw [h, mul_zero] at this; exact mul_ne_zero hs2 hE4 this
  rw [hβ, hH', hE2', hE4', hW]
  change _ = _ * (_ * _ * (cexp (-(1 / 2) * t) * ((1 + cexp (-(1 / 2) * t)) / 2) *
    cexp (n77_r9_γb * t) * (n77_r9_Q 1 t ^ 4 / (n77_r9_Rd t * n77_r9_W t ^ 3 * n77_r9_Q 2 t ^ 3))))
  change _ * ((1 - n77_r9_pk t) * _ / ((cexp (π ^ 2 / (12 * t) - t / 48) * n77_r9_W t) ^ 3 * _)) = _
  rw [n77_r9_pk, show cexp (-(t / 2)) = cexp (-(1 / 2) * t) by congr 1; ring]
  have hRdne := hRd
  have hcne : cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) ≠ 0 := Complex.exp_ne_zero _
  have hcw : cexp (π ^ 2 / (12 * t) - t / 48) ≠ 0 := Complex.exp_ne_zero _
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have he2 : e2 ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (-(13 * π ^ 2 / (84 * t)) + n77_r9_γd * t) = ED at hexp hcne ⊢
  generalize cexp (π ^ 2 / (12 * t) - t / 48) = cw at hexp hcw ⊢
  generalize cexp (5 * π ^ 2 / (84 * t)) = B at hexp ⊢
  generalize cexp (-(((4 * π ^ 2 / 7 : ℝ) : ℂ) / t)) = A at hexp ⊢
  generalize cexp (n77_r9_γb * t) = G at hexp ⊢
  generalize cexp (-(1 / 2) * t) = P
  simp only [n77_r9_c0]
  field_simp
  linear_combination (-(P * (1 + P) * n77_r9_s 2 t ^ 4)) * hexp -
    (P * (1 + P) * (ED * cw ^ 3 * e2 ^ 3 * B * A * G)) *
      ((n77_r9_s 2 t ^ 2 + 2 * t / (2 * π)) * q2 - 4 * (n77_r9_s 1 t ^ 2 + 1 * t / (2 * π)) * q1)

/-! ### The main term in the form of the text -/

/-- `2K_α s₂^{−1} = 4 sin(3π/7)·(2π/(7t))^{1/2}` for `Re t > 0`. -/
theorem n77_r9_main_eq {t : ℂ} (ht : 0 < t.re) :
    2 * n77_r9_Ka * (n77_r9_s 2 t)⁻¹ =
      4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * t)) ^ (1 / 2 : ℂ) := by
  have ht0 := t_ne_zero_of_re ht
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set z : ℂ := (2 : ℝ) * t / (2 * π) with hz
  have hzre : 0 < z.re := by
    rw [hz, show ((2 : ℝ) : ℂ) * t / (2 * π) = ((1 / π : ℝ) : ℂ) * t by push_cast; field_simp]
    rw [Complex.re_ofReal_mul]; exact mul_pos (by positivity) ht
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hzre; exact lt_irrefl _ hzre
  have harg : |z.arg| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hzre)
  have hargpi : z.arg ≠ π := fun h ↦ by
    rw [h, abs_of_pos Real.pi_pos] at harg; linarith [Real.pi_pos]
  -- `(2π/(7t))^{1/2} = √(2/7)·(z^{1/2})⁻¹`
  have e1 : 2 * π / (7 * t) = ((2 / 7 : ℝ) : ℂ) * z⁻¹ := by
    rw [hz]; push_cast; field_simp
  have hmul : (((2 / 7 : ℝ) : ℂ) * z⁻¹) ^ (1 / 2 : ℂ) =
      ((2 / 7 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * z⁻¹ ^ (1 / 2 : ℂ) := by
    apply mul_cpow
    rw [arg_ofReal_of_nonneg (by norm_num), zero_add]
    simp only [arg_inv, hargpi, ↓reduceIte]
    have := abs_lt.1 harg
    constructor <;> linarith [Real.pi_pos]
  have hr : ((2 / 7 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 / 7) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; push_cast; ring_nf
  rw [e1, hmul, hr, inv_cpow _ _ hargpi]
  -- the trigonometric constant
  have hsin := QSeries.Analytic.sin_pi_div_seven_mul
  have c1 : Complex.sin (π * (1 / 7)) = (Real.sin (π / 7) : ℂ) := by
    rw [Complex.ofReal_sin]; push_cast; ring_nf
  have c2 : Complex.sin (π * (2 / 7)) = (Real.sin (2 * π / 7) : ℂ) := by
    rw [Complex.ofReal_sin]; push_cast; ring_nf
  have hs3 : 0 < Real.sin (3 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs1 : 0 < Real.sin (π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (2 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h27 : √(2 / 7) = √2 / √7 := Real.sqrt_div' 2 (by norm_num)
  have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  have hKa : n77_r9_Ka = ((2 * √2 * Real.sin (3 * π / 7) / √7 : ℝ) : ℂ) := by
    rw [n77_r9_Ka, c1, c2]
    have : Real.sin (π / 7) * Real.sin (2 * π / 7) = √7 / (8 * Real.sin (3 * π / 7)) := by
      rw [eq_div_iff (by positivity)]; linear_combination 8 * hsin
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    rw [mul_assoc, this]; field_simp; ring
  have hs : n77_r9_s 2 t = z ^ (1 / 2 : ℂ) := rfl
  rw [hKa, hs, h27]; push_cast; field_simp; ring

/-- **v281 Theorem 318 (2b) at `k = 2`**: `−α₊ℋ(+1) − β₊ℋ(+1/p) =
−4√(2π/(7t)) sin(3π/7) e^{5π²/(84t)}(1 + O(|t|))` at `p = −e^{−t/2}`, `Re t > 0`. -/
theorem n77_r9_plus_k2 : ∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ t : ℂ, 0 < t.re →
    -n74_n_α 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) 1 -
        n74_n_β 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) (1 / n77_r9_pk t) =
      -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * t)) ^ (1 / 2 : ℂ) *
        cexp (5 * π ^ 2 / (84 * t)) * g t := by
  refine ⟨fun t ↦ n77_r9_Ga t + (-n77_r9_c0) * cexp (-(((4 * π ^ 2 / 7 : ℝ) : ℂ) / t)) *
    n77_r9_Gb t, n77_r9_Ga_onePlusO.add_exp_small n77_r9_Gb_onePlusO _ (by positivity),
    fun t ht ↦ ?_⟩
  rw [n77_r9_alphaH_k2 ht, n77_r9_betaH_k2 ht]
  have hm := n77_r9_main_eq ht
  linear_combination (-(cexp (5 * π ^ 2 / (84 * t))) * (n77_r9_Ga t + (-n77_r9_c0) *
    cexp (-(((4 * π ^ 2 / 7 : ℝ) : ℂ) / t)) * n77_r9_Gb t)) * hm

/-- **`−α₊ℋ(+1) = −4√(2π/(7t)) sin(3π/7) e^{5π²/(84t)}(1 + O(|t|))`** alone, and the
`β₊`-term is `e^{−4π²/(7t)}` times it (up to `1 + O(|t|)` and a constant). -/
theorem n77_r9_plus_k2_parts : ∃ g h : ℂ → ℂ, OnePlusO g ∧ OnePlusO h ∧ ∃ c : ℂ,
    ∀ t : ℂ, 0 < t.re →
    -n74_n_α 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) 1 =
      -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * t)) ^ (1 / 2 : ℂ) *
        cexp (5 * π ^ 2 / (84 * t)) * g t ∧
    n74_n_β 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) (1 / n77_r9_pk t) =
      -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * t)) ^ (1 / 2 : ℂ) *
        cexp (5 * π ^ 2 / (84 * t)) * (c * cexp (-(4 * π ^ 2 / (7 * t))) * h t) := by
  refine ⟨n77_r9_Ga, n77_r9_Gb, n77_r9_Ga_onePlusO, n77_r9_Gb_onePlusO, n77_r9_c0,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [n77_r9_alphaH_k2 ht]
    linear_combination (-(cexp (5 * π ^ 2 / (84 * t))) * n77_r9_Ga t) * n77_r9_main_eq ht
  · rw [n77_r9_betaH_k2 ht]
    have : (((4 * π ^ 2 / 7 : ℝ) : ℂ) / t) = 4 * π ^ 2 / (7 * t) := by
      push_cast; field_simp
    rw [this]
    linear_combination (-(cexp (5 * π ^ 2 / (84 * t))) * (n77_r9_c0 *
      cexp (-(4 * π ^ 2 / (7 * t))) * n77_r9_Gb t)) * n77_r9_main_eq ht

/-- **v281 Theorem 318 (2a) and (2b) at the cusp `k = 2`.** For `p = −e^{−t/2}`, `Re t > 0`, and
`t → 0` in every sector `κ|t| ≤ Re t` (`OnePlusO`, an `O(|t|)` error with sector constants):
`β₋(p) = −2(1 + O(|t|))`, `−β₋ℋ(−1/p) = 4e^{π²/(12t)}(1 + O(|t|))`, and
`−α₊ℋ(+1) − β₊ℋ(+1/p) = −4√(2π/(7t)) sin(3π/7) e^{5π²/(84t)}(1 + O(|t|))`
(principal square root). Scope: only `k = 2`; the general even and odd cusps are not covered.
[formalises: v281 Theorem 318 (2a and 2b at k = 2)] -/
theorem n77_r9_thm318_k2 :
    (∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ t : ℂ, 0 < t.re → n74_n_β (-1) (n77_r9_pk t) = -2 * g t) ∧
    (∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ t : ℂ, 0 < t.re →
      -n74_n_β (-1) (n77_r9_pk t) * n74_n_H (n77_r9_pk t) (-1 / n77_r9_pk t) =
        4 * cexp (π ^ 2 / (12 * t)) * g t) ∧
    (∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ t : ℂ, 0 < t.re →
      -n74_n_α 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) 1 -
          n74_n_β 1 (n77_r9_pk t) * n74_n_H (n77_r9_pk t) (1 / n77_r9_pk t) =
        -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * t)) ^ (1 / 2 : ℂ) *
          cexp (5 * π ^ 2 / (84 * t)) * g t) :=
  ⟨⟨n77_r9_fm, n77_r9_fm_onePlusO, fun _ ht ↦ n77_r9_betaMinus_k2 ht⟩, n77_r9_minus_k2,
    n77_r9_plus_k2⟩

end MockTheta.N77
