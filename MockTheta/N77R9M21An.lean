module

public import MockTheta.N74JM21
public import MockTheta.N74NP95
public import QSeries.Analytic.LaurentEvalPochInfPow
import Mathlib.Tactic

/-!
# v113 Observation M21 for `|p| < 1` (analytic transfer of the formal identities)

`MockTheta/N74JM21.lean` proves the four formulas of Observation M21 in `ℂ⸨X⸩` (`p = X`).
Here they are evaluated at a complex `p` with `|p| < 1` through `QSeries.Analytic.LEv`
(absolutely convergent evaluation of formal series): every factor (`p^k`, `(c·p^a; p^d)_n`,
its inverse, `(c·p^a; p^d)_∞`) evaluates to its value, the sums defining `α_ε`, `β_ε`, `ℱ(−1)` have
summable norm sums, and an identity of formal series becomes an identity of values.
The analytic `α_ε`, `β_ε` are `N74.n74_n_α`, `N74.n74_n_β` of `v114` Lemma P95 (iv)
(`N74.n74_n_P95_iv`), and `ℱ = N65.n65e_F`.
-/

open Finset Filter WithZero QSeries.Analytic
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.Theorem31 MockTheta.V113 MockTheta.N74 MockTheta.N65

/-- The variable `X` of `ℂ⸨X⸩`. -/
abbrev n77_r9_x : ℂ⸨X⸩ := HahnSeries.single 1 1

lemma n77_r9_pp : (pp : ℂ⸨X⸩) = n77_r9_x := rfl

variable {p : ℂ}

/-- The constant `1/(|p|; |p|)_∞`. -/
def n77_r9_P (p : ℂ) : ℝ := (qPochhammerInf ‖p‖ ‖p‖)⁻¹

lemma n77_r9_P_nonneg (hp : ‖p‖ < 1) : 0 ≤ n77_r9_P p :=
  inv_nonneg.2 (qPochhammerInf_norm_pos hp).le

lemma n77_r9_lev_αT (hp : ‖p‖ < 1) (ε : ℂ) (hε : ‖ε‖ ≤ 1) (l : ℕ) :
    LEv (ve_αt (HahnSeries.C ε : ℂ⸨X⸩) l) p (n74_n_αT ε p l)
      (‖ε‖ ^ l * ‖p‖ ^ (l ^ 2 + 2 * l) * n77_r9_P p * n77_r9_P p) := by
  have h := ((((LEv.C ε p).pow l).mul (LEv.X_pow p (l ^ 2 + 2 * l))).mul
    (LEv.qPochhammer_C_pow_le (c := -ε) (by simpa using hε) hp (a := 1) (d := 2) le_rfl
      (by norm_num) l)).mul
    (LEv.inv_qPochhammer_C_pow_le (c := (1 : ℂ)) (by simp) hp (a := 2) (d := 2) (by norm_num)
      (by norm_num) (2 * l))
  convert h using 1
  · simp [ve_αt, n77_r9_pp, div_eq_mul_inv, map_neg]
  · simp [n74_n_αT, div_eq_mul_inv]
  · rfl

lemma n77_r9_lev_βT (hp : ‖p‖ < 1) (ε : ℂ) (hε : ‖ε‖ ≤ 1) (l : ℕ) :
    LEv (ve_βt (HahnSeries.C ε : ℂ⸨X⸩) l) p (n74_n_βT ε p l)
      (‖ε‖ ^ l * ‖p‖ ^ (l ^ 2 + 3 * l + 1) * n77_r9_P p * n77_r9_P p) := by
  have h := ((((LEv.C ε p).pow l).mul (LEv.X_pow p (l ^ 2 + 3 * l + 1))).mul
    (LEv.qPochhammer_C_pow_le (c := -ε) (by simpa using hε) hp (a := 2) (d := 2) (by norm_num)
      (by norm_num) l)).mul
    (LEv.inv_qPochhammer_C_pow_le (c := (1 : ℂ)) (by simp) hp (a := 2) (d := 2) (by norm_num)
      (by norm_num) (2 * l + 1))
  convert h using 1
  · simp [ve_βt, n77_r9_pp, div_eq_mul_inv, map_neg]
  · simp [n74_n_βT, div_eq_mul_inv]
  · rfl

lemma n77_r9_summable_bound (hp : ‖p‖ < 1) {e : ℕ → ℕ} (he : ∀ l, l ≤ e l) (c : ℝ)
    (hc : 0 ≤ c) : Summable fun l ↦ (1 : ℝ) ^ l * ‖p‖ ^ e l * c := by
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_right c).of_nonneg_of_le
    (fun l ↦ by positivity) fun l ↦ ?_
  rw [one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hp.le (he l)) hc

lemma n77_r9_C_one : (HahnSeries.C (1 : ℂ) : ℂ⸨X⸩) = 1 := map_one _

lemma n77_r9_C_neg_one : (HahnSeries.C (-1 : ℂ) : ℂ⸨X⸩) = -1 := by simp

/-- `α_ε` evaluates to the analytic `α_ε`. -/
lemma n77_r9_lev_α (hp : ‖p‖ < 1) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ∃ B,
    LEv (ve_α (HahnSeries.C ε : ℂ⸨X⸩)) p (n74_n_α ε p) B := by
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hεf : (HahnSeries.C ε : ℂ⸨X⸩) = 1 ∨ (HahnSeries.C ε : ℂ⸨X⸩) = -1 := by
    rcases hε with rfl | rfl <;> simp
  have hl := fun l ↦ n77_r9_lev_αT hp ε hε1.le l
  rw [hε1] at hl
  have hsb := n77_r9_summable_bound hp (e := fun l ↦ l ^ 2 + 2 * l) (fun l ↦ by nlinarith)
    (n77_r9_P p * n77_r9_P p) (mul_nonneg (n77_r9_P_nonneg hp) (n77_r9_P_nonneg hp))
  obtain ⟨h1, -, -⟩ := LEv.hasSum (ve_summable_α hεf).hasSum hl
    (by simpa only [mul_assoc] using hsb)
  exact ⟨_, h1⟩

/-- `β_ε` evaluates to the analytic `β_ε`. -/
lemma n77_r9_lev_β (hp : ‖p‖ < 1) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ∃ B,
    LEv (ve_β (HahnSeries.C ε : ℂ⸨X⸩)) p (n74_n_β ε p) B := by
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hεf : (HahnSeries.C ε : ℂ⸨X⸩) = 1 ∨ (HahnSeries.C ε : ℂ⸨X⸩) = -1 := by
    rcases hε with rfl | rfl <;> simp
  have hl := fun l ↦ n77_r9_lev_βT hp ε hε1.le l
  rw [hε1] at hl
  have hsb := n77_r9_summable_bound hp (e := fun l ↦ l ^ 2 + 3 * l + 1) (fun l ↦ by nlinarith)
    (n77_r9_P p * n77_r9_P p) (mul_nonneg (n77_r9_P_nonneg hp) (n77_r9_P_nonneg hp))
  obtain ⟨h1, -, -⟩ := LEv.hasSum (ve_summable_β hεf).hasSum hl
    (by simpa only [mul_assoc] using hsb)
  exact ⟨_, h1⟩

/-- `(p^a; p^d)_∞` evaluates to its value (`a, d ≥ 1`). -/
lemma n77_r9_lev_poch (hp : ‖p‖ < 1) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) : ∃ B,
    LEv (((pp : ℂ⸨X⸩) ^ a; (pp : ℂ⸨X⸩) ^ d)_∞) p (qPochhammerInf (p ^ a) (p ^ d)) B := by
  obtain ⟨B, h⟩ := LEv.qPochhammerInf_C_pow (c := (1 : ℂ)) (by simp) hp ha hd
  exact ⟨B, by simpa [n77_r9_pp] using h⟩

/-- Finite products of `(p^{a_i}; p^d)_∞`. -/
lemma n77_r9_lev_prod (hp : ‖p‖ < 1) (s : Finset ℕ) (hs : ∀ a ∈ s, 1 ≤ a) {d : ℕ}
    (hd : 1 ≤ d) : ∃ B, LEv (∏ a ∈ s, ((pp : ℂ⸨X⸩) ^ a; (pp : ℂ⸨X⸩) ^ d)_∞) p
      (∏ a ∈ s, qPochhammerInf (p ^ a) (p ^ d)) B := by
  choose B hB using fun a : s ↦ n77_r9_lev_poch hp (hs a a.2) hd
  have := LEv.finset_prod s.attach (f := fun a ↦ ((pp : ℂ⸨X⸩) ^ (a : ℕ); (pp : ℂ⸨X⸩) ^ d)_∞)
    (v := fun a ↦ qPochhammerInf (p ^ (a : ℕ)) (p ^ d)) (B := B) fun a _ ↦ hB a
  rw [prod_attach s (fun a ↦ ((pp : ℂ⸨X⸩) ^ a; (pp : ℂ⸨X⸩) ^ d)_∞),
    prod_attach s (fun a ↦ qPochhammerInf (p ^ a) (p ^ d))] at this
  exact ⟨_, this⟩

/-- A false theta series `Σ_j (−1)ʲ Σ_i p^{e_i(j)}` with `e_i(j) ≥ j` evaluates termwise. -/
lemma n77_r9_lev_false (hp : ‖p‖ < 1) (e : ℕ → ℕ → ℕ) (n : ℕ) (he : ∀ i < n, ∀ j, j ≤ e i j)
    (hs : Summable fun j : ℕ ↦ (-1 : ℂ⸨X⸩) ^ j * ∑ i ∈ range n, (pp : ℂ⸨X⸩) ^ e i j) :
    LEv (∑' j : ℕ, (-1 : ℂ⸨X⸩) ^ j * ∑ i ∈ range n, (pp : ℂ⸨X⸩) ^ e i j) p
      (∑' j : ℕ, (-1 : ℂ) ^ j * ∑ i ∈ range n, p ^ e i j) (∑' j : ℕ, n * ‖p‖ ^ j) ∧
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * ∑ i ∈ range n, p ^ e i j)
      (∑' j : ℕ, (-1 : ℂ) ^ j * ∑ i ∈ range n, p ^ e i j) := by
  have hl : ∀ j, LEv ((-1 : ℂ⸨X⸩) ^ j * ∑ i ∈ range n, (pp : ℂ⸨X⸩) ^ e i j) p
      ((-1 : ℂ) ^ j * ∑ i ∈ range n, p ^ e i j) (n * ‖p‖ ^ j) := by
    intro j
    have h1 : LEv (∑ i ∈ range n, (pp : ℂ⸨X⸩) ^ e i j) p (∑ i ∈ range n, p ^ e i j)
        (∑ i ∈ range n, ‖p‖ ^ e i j) := by
      clear hs he
      induction n with
      | zero => simpa using LEv.C (0 : ℂ) p
      | succ n ih =>
        simp only [sum_range_succ]
        exact ih.add (LEv.X_pow p _)
    have h2 := ((LEv.C (-1 : ℂ) p).pow j).mul h1
    rw [map_neg, map_one] at h2
    refine h2.mono ?_
    simp only [norm_neg, norm_one, one_pow, one_mul]
    calc ∑ i ∈ range n, ‖p‖ ^ e i j ≤ ∑ i ∈ range n, ‖p‖ ^ j :=
          sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (norm_nonneg _) hp.le
            (he i (mem_range.1 hi) j)
      _ = n * ‖p‖ ^ j := by simp
  obtain ⟨h1, h2, -⟩ := LEv.hasSum hs.hasSum hl
    ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left (n : ℝ))
  exact ⟨h1, h2⟩

/-- `ℱ(−1)` evaluates to `n65e_F p (−1)`. -/
lemma n77_r9_lev_F (hp : ‖p‖ < 1) : ∃ B, LEv (ve_F (-1 : ℂ⸨X⸩)) p (n65e_F p (-1)) B := by
  have hl : ∀ r, LEv (ve_Ft (-1 : ℂ⸨X⸩) r) p ((-1) ^ r * p ^ (r ^ 2 + r) /
      qPochhammer (p ^ 3) (p ^ 2) r) (1 ^ r * ‖p‖ ^ (r ^ 2 + r) * n77_r9_P p) := by
    intro r
    have h := (((LEv.C (-1 : ℂ) p).pow r).mul (LEv.X_pow p (r ^ 2 + r))).mul
      (LEv.inv_qPochhammer_C_pow_le (c := (1 : ℂ)) (by simp) hp (a := 3) (d := 2) (by norm_num)
        (by norm_num) r)
    convert h using 1
    · simp [ve_Ft, n77_r9_pp, div_eq_mul_inv]
    · simp [div_eq_mul_inv]
    · simp [n77_r9_P]
  have hv : Valued.v (-1 : ℂ⸨X⸩) ≤ exp ((0 : ℕ) : ℤ) := by simp
  obtain ⟨h1, -, -⟩ := LEv.hasSum (ve_hasSum_F hv) hl
    (n77_r9_summable_bound hp (e := fun r ↦ r ^ 2 + r) (fun r ↦ by nlinarith) _
      (n77_r9_P_nonneg hp))
  exact ⟨_, h1⟩

/-- **Observation M21 (v113), analytically** (the formulas for `|p| < 1`): for `p ∈ ℂ`,
`|p| < 1`, with `α_ε`, `β_ε` the analytic sums of `v114` Lemma P95 (iv) (`n74_n_α`, `n74_n_β`)
and `ℱ` of `v114` Lemma P95 (`n65e_F`):
`α₊·Π_{n ≡ ±3,±4,±5,±7,±8,±9,±11 (28)} (1 − pⁿ) = (p¹⁴; p²⁸)_∞`,
`β₊·Π_{m≢0,±4 (14)} (1 − p^{2m})·Π_{m≡±5 (14)} (1 − p^{2m}) = p`,
`β₋ = Σ_{j≥0} (−1)ʲ(p^{21j²+11j+1} + p^{21j²+17j+3} + p^{21j²+25j+7} + p^{21j²+31j+11})`,
`ℱ(−1) = (1 − p)Σ_{j≥0} (−1)ʲp^{j(3j+2)}(1 + p^{2j+1})`, and `α₋(p) = α₊(−p)` termwise. -/
theorem n77_r9_M21_analytic (hp : ‖p‖ < 1) :
    n74_n_α 1 p * ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
        qPochhammerInf (p ^ a) (p ^ 28) = qPochhammerInf (p ^ 14) (p ^ 28) ∧
    n74_n_β 1 p * (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
        qPochhammerInf ((p ^ 2) ^ m) ((p ^ 2) ^ 14)) *
        (qPochhammerInf ((p ^ 2) ^ 5) ((p ^ 2) ^ 14) *
          qPochhammerInf ((p ^ 2) ^ 9) ((p ^ 2) ^ 14)) = p ∧
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * (p ^ (21 * j ^ 2 + 11 * j + 1) +
      p ^ (21 * j ^ 2 + 17 * j + 3) + p ^ (21 * j ^ 2 + 25 * j + 7) +
        p ^ (21 * j ^ 2 + 31 * j + 11))) (n74_n_β (-1) p) ∧
    (Summable (fun j : ℕ ↦ (-1 : ℂ) ^ j * p ^ (j * (3 * j + 2)) * (1 + p ^ (2 * j + 1))) ∧
      n65e_F p (-1) =
        (1 - p) * ∑' j : ℕ, (-1 : ℂ) ^ j * p ^ (j * (3 * j + 2)) * (1 + p ^ (2 * j + 1))) ∧
    ∀ l : ℕ, n74_n_αT (-1) p l = n74_n_αT 1 (-p) l := by
  obtain ⟨hF, hA, hB, hBm⟩ := n74_j_obsM21 (K := ℂ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `α₊`
    obtain ⟨B1, h1⟩ := n77_r9_lev_α hp (ε := 1) (Or.inl rfl)
    obtain ⟨B2, h2⟩ := n77_r9_lev_prod hp
      ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ) (by decide) (d := 28)
      (by norm_num)
    obtain ⟨B3, h3⟩ := n77_r9_lev_poch hp (a := 14) (d := 28) (by norm_num) (by norm_num)
    rw [n77_r9_C_one] at h1
    have h12 := h1.mul h2
    rw [hA] at h12
    exact h12.unique h3
  · -- `β₊`
    obtain ⟨B1, h1⟩ := n77_r9_lev_β hp (ε := 1) (Or.inl rfl)
    have hs : ∀ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10), 1 ≤ 2 * m := by decide
    obtain ⟨B2, h2⟩ := n77_r9_lev_prod hp (((range 14).filter
      (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10)).image (2 * ·)) (by
        intro a ha; obtain ⟨m, hm, rfl⟩ := mem_image.1 ha; exact hs m hm) (d := 28)
      (by norm_num)
    rw [prod_image (fun a _ b _ h ↦ by simpa using h),
      prod_image (fun a _ b _ h ↦ by simpa using h)] at h2
    obtain ⟨B3, h3⟩ := n77_r9_lev_poch hp (a := 10) (d := 28) (by norm_num) (by norm_num)
    obtain ⟨B4, h4⟩ := n77_r9_lev_poch hp (a := 18) (d := 28) (by norm_num) (by norm_num)
    rw [n77_r9_C_one] at h1
    have h1234 := (h1.mul h2).mul (h3.mul h4)
    simp only [← pow_mul] at h1234 hB ⊢
    rw [hB] at h1234
    rw [show 2 * 14 = 28 from rfl, show 2 * 5 = 10 from rfl, show 2 * 9 = 18 from rfl]
    exact h1234.unique (by rw [n77_r9_pp]; simpa using LEv.X_pow p 1)
  · -- `β₋`
    obtain ⟨B1, h1⟩ := n77_r9_lev_β hp (ε := -1) (Or.inr rfl)
    rw [n77_r9_C_neg_one, hBm.2] at h1
    have hs := hBm.1
    obtain ⟨h2, h3⟩ := n77_r9_lev_false hp
      (fun i j ↦ [21 * j ^ 2 + 11 * j + 1, 21 * j ^ 2 + 17 * j + 3, 21 * j ^ 2 + 25 * j + 7,
        21 * j ^ 2 + 31 * j + 11].getD i 0) 4 (fun i hi j ↦ by
          interval_cases i <;> simp <;> nlinarith) (by
          refine hs.congr fun j ↦ ?_; simp [sum_range_succ])
    simp only [sum_range_succ, sum_range_zero, zero_add] at h2 h3
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h2 h3
    rw [h1.unique h2]
    exact h3
  · -- `ℱ(−1)`
    obtain ⟨⟨hs, hF1⟩, -⟩ := hF
    obtain ⟨B1, h1⟩ := n77_r9_lev_F hp
    rw [hF1] at h1
    obtain ⟨h2, h3⟩ := n77_r9_lev_false hp
      (fun i j ↦ [j * (3 * j + 2), j * (3 * j + 2) + (2 * j + 1)].getD i 0) 2 (fun i hi j ↦ by
          interval_cases i <;> simp <;> nlinarith) (by
          refine hs.congr fun j ↦ ?_; simp [sum_range_succ, pow_add]; ring)
    simp only [sum_range_succ, sum_range_zero, zero_add] at h2 h3
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h2 h3
    have h4 := ((LEv.one p).sub (LEv.X_pow p 1)).mul h2
    simp only [pow_one] at h4
    have hfun : (fun j : ℕ ↦ (-1 : ℂ) ^ j * (p ^ (j * (3 * j + 2)) +
        p ^ (j * (3 * j + 2) + (2 * j + 1)))) =
        fun j ↦ (-1 : ℂ) ^ j * p ^ (j * (3 * j + 2)) * (1 + p ^ (2 * j + 1)) := by
      funext j; rw [pow_add]; ring
    rw [hfun] at h3
    refine ⟨h3.summable, ?_⟩
    have hform : (pp : ℂ⸨X⸩) = n77_r9_x := rfl
    have h5 : ∑' j : ℕ, (-1 : ℂ⸨X⸩) ^ j * (pp : ℂ⸨X⸩) ^ (j * (3 * j + 2)) *
        (1 + (pp : ℂ⸨X⸩) ^ (2 * j + 1)) = ∑' j : ℕ, (-1 : ℂ⸨X⸩) ^ j *
        ((pp : ℂ⸨X⸩) ^ (j * (3 * j + 2)) + (pp : ℂ⸨X⸩) ^ (j * (3 * j + 2) + (2 * j + 1))) := by
      congr 1; funext j; rw [pow_add]; ring
    rw [h5] at h1
    rw [h1.unique h4, hfun]
  · intro l
    simp only [n74_n_αT]
    have hl : (-1 : ℂ) ^ (l ^ 2 + 2 * l) = (-1) ^ l := by
      have he : Even (l ^ 2 + l) := by
        rw [sq, ← mul_add_one]; exact Nat.even_mul_succ_self l
      rw [show l ^ 2 + 2 * l = (l ^ 2 + l) + l by ring, pow_add, he.neg_one_pow, one_mul]
    rw [neg_pow p, hl, neg_sq]
    ring_nf

/-- **Theorem 318 (1) (v281)**: the four identities of `v113` Observation M21 (`α₊`, `β₊`,
`β₋`, `ℱ(−1)`) together with `α₋(p) = α₊(−p)`, as formal power series in `p` and analytically
for `|p| < 1`.

Scope: formally in `ℂ⸨X⸩` (`n74_j_obsM21`, which holds over every field), with the products
multiplied out instead of divided; analytically for `p ∈ ℂ`, `|p| < 1`, with `α_ε`, `β_ε` the
sums `n74_n_α`, `n74_n_β` of `v114` Lemma P95 (iv) and `ℱ = n65e_F` (`n77_r9_M21_analytic`).
The proof is the transfer of the formal identities, not the Bailey-lemma route of the text
(the Bailey pairs of Lemma P388 are `N77R9P388`; the text's Bailey computations were checked
numerically to `p¹²⁰`).
[formalises: v281 Theorem 318 (1)] -/
theorem n77_r9_thm318_one :
    ((Summable (fun j : ℕ ↦ (-1 : ℂ⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1))) ∧
      ve_F (-1 : ℂ⸨X⸩) =
        (1 - pp) * ∑' j : ℕ, (-1 : ℂ⸨X⸩) ^ j * pp ^ (j * (3 * j + 2)) * (1 + pp ^ (2 * j + 1)))
      ∧ ∀ l : ℕ, ve_αt (1 : ℂ⸨X⸩) l = n74_h_alphaTerm pp l ∧
        ve_αt (-1 : ℂ⸨X⸩) l = n74_h_alphaTerm (-pp) l) ∧
    ve_α (1 : ℂ⸨X⸩) *
        ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
          ((pp : ℂ⸨X⸩) ^ a; (pp : ℂ⸨X⸩) ^ 28)_∞ = ((pp : ℂ⸨X⸩) ^ 14; (pp : ℂ⸨X⸩) ^ 28)_∞ ∧
    ve_β (1 : ℂ⸨X⸩) *
        (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
          (((pp : ℂ⸨X⸩) ^ 2) ^ m; ((pp : ℂ⸨X⸩) ^ 2) ^ 14)_∞) *
        ((((pp : ℂ⸨X⸩) ^ 2) ^ 5; ((pp : ℂ⸨X⸩) ^ 2) ^ 14)_∞ *
          (((pp : ℂ⸨X⸩) ^ 2) ^ 9; ((pp : ℂ⸨X⸩) ^ 2) ^ 14)_∞) = pp ∧
    (Summable (fun j : ℕ ↦ (-1 : ℂ⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11))) ∧
    ve_β (-1 : ℂ⸨X⸩) = ∑' j : ℕ, (-1 : ℂ⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11))) ∧
    ∀ p : ℂ, ‖p‖ < 1 →
    n74_n_α 1 p * ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
        qPochhammerInf (p ^ a) (p ^ 28) = qPochhammerInf (p ^ 14) (p ^ 28) ∧
    n74_n_β 1 p * (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
        qPochhammerInf ((p ^ 2) ^ m) ((p ^ 2) ^ 14)) *
        (qPochhammerInf ((p ^ 2) ^ 5) ((p ^ 2) ^ 14) *
          qPochhammerInf ((p ^ 2) ^ 9) ((p ^ 2) ^ 14)) = p ∧
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * (p ^ (21 * j ^ 2 + 11 * j + 1) +
      p ^ (21 * j ^ 2 + 17 * j + 3) + p ^ (21 * j ^ 2 + 25 * j + 7) +
        p ^ (21 * j ^ 2 + 31 * j + 11))) (n74_n_β (-1) p) ∧
    (Summable (fun j : ℕ ↦ (-1 : ℂ) ^ j * p ^ (j * (3 * j + 2)) * (1 + p ^ (2 * j + 1))) ∧
      n65e_F p (-1) =
        (1 - p) * ∑' j : ℕ, (-1 : ℂ) ^ j * p ^ (j * (3 * j + 2)) * (1 + p ^ (2 * j + 1))) ∧
    ∀ l : ℕ, n74_n_αT (-1) p l = n74_n_αT 1 (-p) l :=
  ⟨n74_j_obsM21.1, n74_j_obsM21.2.1, n74_j_obsM21.2.2.1, n74_j_obsM21.2.2.2,
    fun _ hp ↦ n77_r9_M21_analytic hp⟩

end MockTheta.N77
