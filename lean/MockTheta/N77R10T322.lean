module

public import MockTheta.N77R10Thm318
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# v281 Theorem 322 given Lemma P391

At an odd cusp `h/k`, `p = e(h/k)e^{−t}` (`cuspQ h k t`), on the sector `|arg t| ≤ 45°`
(`n77_r10_Sec`): the constants `A₀(h, k)`, `B_{h,k}(n)`, `A_ε(h, k)`, `C_{h,k,ε}` of v281 §4, the
statement of Lemma P391 (`n77_r10_P391`), and Theorem 322 (1)–(3) deduced from it and from
Theorem 318.
-/

open Complex Finset Filter Topology QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

/-- The sector `|arg t| ≤ 45°`, `t ≠ 0`. -/
def n77_r10_Sec (t : ℂ) : Prop := t ≠ 0 ∧ |t.im| ≤ t.re

/-- `X = π²/(20k²t)`; `‖e^X‖ = exp(π² cos α/(20k²|t|))`. -/
def n77_r10_X (k : ℕ) (t : ℂ) : ℂ := π ^ 2 / (20 * k ^ 2 * t)

/-- `u₀ = φ^{−2/k}`. -/
def n77_r10_u0 (k : ℕ) : ℝ := Real.goldenRatio ^ (-(2 / k : ℝ))

/-- `A₀(h, k) = 2^{1/2}5^{−1/4}φ^{1/2 − 1/(2k)}∏_{b=1}^{k−1}((1 − ζ^{2b}u₀)/(1 − ζ^{2b}))^{1−b/k}`,
`ζ = e(h/k)` (principal powers). -/
def n77_r10_A0 (h : ℤ) (k : ℕ) : ℂ :=
  ((√2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.goldenRatio ^ ((1 / 2 : ℝ) - 1 / (2 * k)) : ℝ) : ℂ) *
    ∏ b ∈ Ico 1 k, ((1 - qOf ((h : ℂ) / k) ^ (2 * b) * n77_r10_u0 k) /
      (1 - qOf ((h : ℂ) / k) ^ (2 * b))) ^ (((1 - b / k : ℝ)) : ℂ)

/-- `B_{h,k}(n) = φ^{−(n+1)/k}Σ_{r<k} ζ^{r(r+1)/2 + r(n+1)}φ^{−r/k}/∏_{b=1}^r(1 − ζ^{2b}u₀)`. -/
def n77_r10_B (h : ℤ) (k n : ℕ) : ℂ :=
  ((Real.goldenRatio ^ (-((n + 1 : ℝ) / k)) : ℝ) : ℂ) * ∑ r ∈ range k,
    qOf ((h : ℂ) / k) ^ ((r + 1).choose 2 + r * (n + 1)) *
      ((Real.goldenRatio ^ (-((r : ℝ) / k)) : ℝ) : ℂ) /
        ∏ b ∈ Ico 1 (r + 1), (1 - qOf ((h : ℂ) / k) ^ (2 * b) * n77_r10_u0 k)

/-- `A_ε(h, k)`: `−εφ^{−1}` at `k = 1`, else
`(1 − ζ)Σ_{n ≤ (k−1)/2}(−ε)^{n+1}ζⁿ(ζ; ζ²)_n B_{h,k}(n)`. -/
def n77_r10_Aeps (ε : ℂ) (h : ℤ) (k : ℕ) : ℂ :=
  if k = 1 then -ε * ((Real.goldenRatio⁻¹ : ℝ) : ℂ) else
    (1 - qOf ((h : ℂ) / k)) * ∑ n ∈ range ((k + 1) / 2), (-ε) ^ (n + 1) *
      qOf ((h : ℂ) / k) ^ n * qPochhammer (qOf ((h : ℂ) / k)) (qOf ((h : ℂ) / k) ^ 2) n *
        n77_r10_B h k n

/-- `C_{h,k,ε} = A₀(h, k)A_ε(h, k)`. -/
def n77_r10_C (ε : ℂ) (h : ℤ) (k : ℕ) : ℂ := n77_r10_A0 h k * n77_r10_Aeps ε h k

/-- **The statement of v281 Lemma P391** at the cusp `h/k`, with `ω₀(p^{n+1}) = n74_d_a p n`:
(1) for each `n`, `ω₀(p^{n+1}) = A₀B_{h,k}(n)e^X + O(|t|·|e^X|)` (absolute error; the text's
relative form `(1 + O(|t|))` fails where `B_{h,k}(n) = 0`); (2) `|ω₀(p^{n+1})| ≤ C|e^X|` uniformly
in `n`; (3) `Σ_{n ≥ (k+1)/2}|pⁿ(p; p²)_n| ≤ C|t|`; all for `t` in the sector, `|t|` small. -/
def n77_r10_P391 (h : ℤ) (k : ℕ) : Prop :=
  (∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
    ‖n74_d_a (cuspQ h k t) n - n77_r10_A0 h k * n77_r10_B h k n * cexp (n77_r10_X k t)‖ ≤
      C * ‖t‖ * ‖cexp (n77_r10_X k t)‖) ∧
  (∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n : ℕ,
    ‖n74_d_a (cuspQ h k t) n‖ ≤ C * ‖cexp (n77_r10_X k t)‖) ∧
  (∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ N : ℕ,
    ∑ n ∈ range N, ‖cuspQ h k t ^ (n + (k + 1) / 2) *
      qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) (n + (k + 1) / 2)‖ ≤ C * ‖t‖)

lemma n77_r10_Sec_re {t : ℂ} (ht : n77_r10_Sec t) : 0 < t.re := by
  obtain ⟨h0, hi⟩ := ht
  rcases (abs_nonneg t.im).trans hi |>.lt_or_eq with h | h
  · exact h
  · exfalso; apply h0
    have : t.im = 0 := abs_eq_zero.1 (le_antisymm (h ▸ hi) (abs_nonneg _))
    exact Complex.ext h.symm this

/-- Eventually in the sector near `0`. -/
lemma n77_r10_ev_iff {Q : ℂ → Prop} :
    (∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0, Q t) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → Q t := by
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  exact ⟨fun ⟨δ, hδ, H⟩ ↦ ⟨δ, hδ, fun t h1 h2 ↦ H ⟨h2, h1⟩⟩,
    fun ⟨δ, hδ, H⟩ ↦ ⟨δ, hδ, fun t h ↦ H t h.2 h.1⟩⟩

lemma n77_r10_ev_of {Q : ℂ → Prop} (H : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → Q t) :
    ∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0, Q t := n77_r10_ev_iff.2 H

/-- `(1 − p)pⁿ(p; p²)_n`. -/
def n77_r10_f (p : ℂ) (n : ℕ) : ℂ := (1 - p) * p ^ n * qPochhammer p (p ^ 2) n

/-- `t ↦ (1 − p)pⁿ(p; p²)_n` at `p = cuspQ h k t` is Lipschitz at `0`. -/
lemma n77_r10_f_lip (h : ℤ) (k n : ℕ) : ∃ L δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ →
    ‖n77_r10_f (cuspQ h k t) n - n77_r10_f (qOf ((h : ℂ) / k)) n‖ ≤ L * ‖t‖ := by
  have hd : DifferentiableAt ℂ (fun t ↦ n77_r10_f (cuspQ h k t) n) 0 := by
    simp only [n77_r10_f, qPochhammer, cuspQ]; fun_prop
  obtain ⟨L, hL⟩ := hd.isBigO_sub.bound
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 hL
  refine ⟨L, δ, hδ, fun t ht ↦ ?_⟩
  have := H (by rwa [dist_zero_right])
  simpa [cuspQ] using this

/-- The split of `G′(ε)` at `M`. -/
lemma n77_r10_Gp_split {ε p : ℂ} (M : ℕ)
    (hs : Summable fun n ↦ (-ε * p) ^ (n + M) * qPochhammer p (p ^ 2) (n + M) *
      n74_d_a p ↑(n + M)) :
    n74_d_Gp ε p = ∑ n ∈ range M, (-ε) ^ (n + 1) * n77_r10_f p n * n74_d_a p n +
      -ε * (1 - p) * ∑' n : ℕ, (-ε * p) ^ (n + M) * qPochhammer p (p ^ 2) (n + M) *
        n74_d_a p ↑(n + M) := by
  have hs' := (summable_nat_add_iff (f := fun n ↦ (-ε * p) ^ n * qPochhammer p (p ^ 2) n *
    n74_d_a p n) M).1 hs
  rw [n74_d_Gp, ← hs'.sum_add_tsum_nat_add M, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [n77_r10_f, mul_pow]; ring

/-- The tail bound from Lemma P391 (2), (3). -/
lemma n77_r10_tail {h : ℤ} {k : ℕ} (hP : n77_r10_P391 h k) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0,
      (Summable fun n ↦ (-ε * cuspQ h k t) ^ (n + (k + 1) / 2) *
        qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) (n + (k + 1) / 2) *
          n74_d_a (cuspQ h k t) ↑(n + (k + 1) / 2)) ∧
      ‖∑' n : ℕ, (-ε * cuspQ h k t) ^ (n + (k + 1) / 2) *
        qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) (n + (k + 1) / 2) *
          n74_d_a (cuspQ h k t) ↑(n + (k + 1) / 2)‖ ≤ K * ‖t‖ * ‖cexp (n77_r10_X k t)‖ := by
  obtain ⟨-, ⟨C2, δ2, hδ2, h2⟩, ⟨C3, δ3, hδ3, h3⟩⟩ := hP
  have hε1 : ‖ε‖ = 1 := (n74_n_eps hε).2.2
  refine ⟨|C2| * C3, n77_r10_ev_of ⟨min δ2 δ3, lt_min hδ2 hδ3, fun t hS ht ↦ ?_⟩⟩
  set p := cuspQ h k t
  set M := (k + 1) / 2
  set E := ‖cexp (n77_r10_X k t)‖
  set g : ℕ → ℝ := fun n ↦ ‖p ^ (n + M) * qPochhammer p (p ^ 2) (n + M)‖
  have hg : Summable g :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (h3 t hS (ht.trans_le (min_le_right _ _)))
  have hb : ∀ n, ‖(-ε * p) ^ (n + M) * qPochhammer p (p ^ 2) (n + M) * n74_d_a p ↑(n + M)‖ ≤
      |C2| * E * g n := by
    intro n
    have ha := h2 t hS (ht.trans_le (min_le_left _ _)) (n + M)
    rw [norm_mul, norm_mul, mul_pow, norm_mul, norm_pow (-ε), norm_neg, hε1, one_pow, one_mul]
    simp only [g, norm_mul]
    have : C2 * E ≤ |C2| * E := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    calc _ ≤ ‖p ^ (n + M)‖ * ‖qPochhammer p (p ^ 2) (n + M)‖ * (|C2| * E) :=
          mul_le_mul_of_nonneg_left (ha.trans this) (by positivity)
      _ = _ := by ring
  have hT : Summable fun n ↦ ‖(-ε * p) ^ (n + M) * qPochhammer p (p ^ 2) (n + M) *
      n74_d_a p ↑(n + M)‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb (hg.mul_left _)
  refine ⟨hT.of_norm, (norm_tsum_le_tsum_norm hT).trans ?_⟩
  calc _ ≤ ∑' n, |C2| * E * g n := hT.tsum_le_tsum hb (hg.mul_left _)
    _ = |C2| * E * ∑' n, g n := tsum_mul_left
    _ ≤ |C2| * E * (C3 * ‖t‖) := mul_le_mul_of_nonneg_left
          (Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _)
            (h3 t hS (ht.trans_le (min_le_right _ _)))) (by positivity)
    _ = _ := by ring

/-- The head bound from Lemma P391 (1) and the Lipschitz bounds. -/
lemma n77_r10_head {h : ℤ} {k : ℕ} (hP : n77_r10_P391 h k) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0,
      ‖∑ n ∈ range ((k + 1) / 2), (-ε) ^ (n + 1) * n77_r10_f (cuspQ h k t) n *
          n74_d_a (cuspQ h k t) n -
        ∑ n ∈ range ((k + 1) / 2), (-ε) ^ (n + 1) * n77_r10_f (qOf ((h : ℂ) / k)) n *
          (n77_r10_A0 h k * n77_r10_B h k n) * cexp (n77_r10_X k t)‖ ≤
        K * ‖t‖ * ‖cexp (n77_r10_X k t)‖ := by
  choose C1 δ1 hδ1 h1 using hP.1
  choose L δL hδL hL using fun n ↦ n77_r10_f_lip h k n
  have hε1 : ‖ε‖ = 1 := (n74_n_eps hε).2.2
  set ζ := qOf ((h : ℂ) / k)
  set M := (k + 1) / 2
  refine ⟨∑ n ∈ range M, ((‖n77_r10_f ζ n‖ + |L n|) * |C1 n| +
    |L n| * ‖n77_r10_A0 h k * n77_r10_B h k n‖), ?_⟩
  have hev : ∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0, ∀ n ∈ range M,
      ‖t‖ < 1 ∧ ‖t‖ < δ1 n ∧ ‖t‖ < δL n ∧ n77_r10_Sec t := by
    rw [eventually_all_finset]
    exact fun n _ ↦ n77_r10_ev_of ⟨min 1 (min (δ1 n) (δL n)),
      lt_min one_pos (lt_min (hδ1 n) (hδL n)), fun t hS ht ↦ ⟨ht.trans_le (min_le_left _ _),
        ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)), hS⟩⟩
  filter_upwards [hev] with t ht
  set E := cexp (n77_r10_X k t)
  set p := cuspQ h k t
  rw [← sum_sub_distrib, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
  obtain ⟨h1t, hδ1t, hδLt, hS⟩ := ht n hn
  have ha := h1 n t hS hδ1t
  have hl := hL n t hδLt
  have hf : ‖n77_r10_f p n‖ ≤ ‖n77_r10_f ζ n‖ + |L n| := by
    have := norm_le_norm_add_norm_sub' (n77_r10_f p n) (n77_r10_f ζ n)
    have : L n * ‖t‖ ≤ |L n| := by
      calc L n * ‖t‖ ≤ |L n| * ‖t‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ |L n| * 1 := mul_le_mul_of_nonneg_left h1t.le (abs_nonneg _)
        _ = |L n| := mul_one _
    linarith
  have e : (-ε) ^ (n + 1) * n77_r10_f p n * n74_d_a p n -
      (-ε) ^ (n + 1) * n77_r10_f ζ n * (n77_r10_A0 h k * n77_r10_B h k n) * E =
      (-ε) ^ (n + 1) * (n77_r10_f p n * (n74_d_a p n - n77_r10_A0 h k * n77_r10_B h k n * E) +
        (n77_r10_f p n - n77_r10_f ζ n) * (n77_r10_A0 h k * n77_r10_B h k n) * E) := by ring
  rw [e, norm_mul, norm_pow, norm_neg, hε1, one_pow, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have hC : C1 n * ‖t‖ * ‖E‖ ≤ |C1 n| * ‖t‖ * ‖E‖ := by gcongr; exact le_abs_self _
  have hL' : L n * ‖t‖ ≤ |L n| * ‖t‖ := by gcongr; exact le_abs_self _
  calc _ ≤ (‖n77_r10_f ζ n‖ + |L n|) * (|C1 n| * ‖t‖ * ‖E‖) +
        |L n| * ‖t‖ * ‖n77_r10_A0 h k * n77_r10_B h k n‖ * ‖E‖ := by
        gcongr
        · exact ha.trans hC
        · exact hl.trans hL'
    _ = _ := by ring

/-- **v281 Theorem 322 (1) given Lemma P391**: at the cusp `h/k`, for `ε = ±1`,
`G′(ε) = C_{h,k,ε}·t^{δ_{k,1}}·e^{π²/(20k²t)} + O(|t|^{1+δ_{k,1}}·exp(π² cos α/(20k²|t|)))`
uniformly on the sector `|arg t| ≤ 45°` as `t → 0`.

Scope: the deduction uses only the statement of Lemma P391 (hypothesis `n77_r10_P391 h k`), not
that `k` is odd or `gcd(h, k) = 1`.
[formalises: v281 Theorem 322 (1, given Lemma P391)] -/
theorem n77_r10_T322_one {h : ℤ} {k : ℕ} (hP : n77_r10_P391 h k) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖n74_d_Gp ε (cuspQ h k t) -
          n77_r10_C ε h k * (if k = 1 then t else 1) * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ ^ (if k = 1 then 2 else 1) * ‖cexp (n77_r10_X k t)‖ := by
  suffices H : ∃ C : ℝ, ∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0,
      ‖n74_d_Gp ε (cuspQ h k t) -
          n77_r10_C ε h k * (if k = 1 then t else 1) * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ ^ (if k = 1 then 2 else 1) * ‖cexp (n77_r10_X k t)‖ by
    obtain ⟨C, hC⟩ := H
    obtain ⟨δ, hδ, H⟩ := n77_r10_ev_iff.1 hC
    exact ⟨C, δ, hδ, H⟩
  obtain ⟨K2, hK2⟩ := n77_r10_tail hP hε
  have hε1 : ‖ε‖ = 1 := (n74_n_eps hε).2.2
  have hev : ∀ᶠ t in 𝓝[{t | n77_r10_Sec t}] 0, ‖t‖ < 1 ∧ n77_r10_Sec t :=
    n77_r10_ev_of ⟨1, one_pos, fun t hS ht ↦ ⟨ht, hS⟩⟩
  by_cases hk : k = 1
  · subst hk
    obtain ⟨C1, δ1, hδ1, h1⟩ := hP.1 0
    refine ⟨2 * |C1| + ‖n77_r10_A0 h 1 * n77_r10_B h 1 0‖ + 2 * |K2|, ?_⟩
    filter_upwards [hK2, hev, n77_r10_ev_of ⟨δ1, hδ1, fun t _ ht ↦ ht⟩] with t ht2 ht hδt
    obtain ⟨hsum, htail⟩ := ht2
    obtain ⟨ht1, hS⟩ := ht
    have ha := h1 t hS hδt
    rw [n77_r10_Gp_split _ hsum]
    simp only [↓reduceIte]
    have hM : (1 + 1) / 2 = 1 := rfl
    simp only [hM, sum_range_one, zero_add, pow_one] at htail ⊢
    have hp : cuspQ h 1 t = cexp (-t) := by
      rw [cuspQ, show ((h : ℂ) / ((1 : ℕ) : ℂ)) = (h : ℂ) by simp, qOf_int, one_mul]
    have hB : n77_r10_C ε h 1 = n77_r10_A0 h 1 * n77_r10_B h 1 0 * (-ε) := by
      simp [n77_r10_C, n77_r10_Aeps, n77_r10_B, Real.rpow_neg_one]; ring
    set E := cexp (n77_r10_X 1 t)
    set S := ∑' n : ℕ, (-ε * cuspQ h 1 t) ^ (n + 1) *
        qPochhammer (cuspQ h 1 t) (cuspQ h 1 t ^ 2) (n + 1) * n74_d_a (cuspQ h 1 t) ↑(n + 1)
    set a := n74_d_a (cuspQ h 1 t) ((0 : ℕ) : ℤ)
    set AB := n77_r10_A0 h 1 * n77_r10_B h 1 0
    have h1p : ‖1 - cuspQ h 1 t‖ ≤ 2 * ‖t‖ := by
      rw [hp, norm_sub_rev, ← norm_neg t]
      exact Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact ht1.le)
    have h1pt : ‖1 - cuspQ h 1 t - t‖ ≤ ‖t‖ ^ 2 := by
      rw [hp, show 1 - cexp (-t) - t = -(cexp (-t) - 1 - (-t)) by ring, norm_neg, ← norm_neg t]
      exact Complex.norm_exp_sub_one_sub_id_le (by rw [norm_neg]; exact ht1.le)
    have e : (-ε) * n77_r10_f (cuspQ h 1 t) 0 * a + -ε * (1 - cuspQ h 1 t) * S -
        n77_r10_C ε h 1 * t * E = (-ε) * ((1 - cuspQ h 1 t) * (a - AB * E) +
          (1 - cuspQ h 1 t - t) * AB * E + (1 - cuspQ h 1 t) * S) := by
      rw [hB, n77_r10_f]; simp only [pow_zero, qPochhammer, range_zero, prod_empty]; ring
    rw [e, norm_mul, norm_neg, hε1, one_mul]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul]
    have hC1 : C1 * ‖t‖ * ‖E‖ ≤ |C1| * ‖t‖ * ‖E‖ := by gcongr; exact le_abs_self _
    have hK : K2 * ‖t‖ * ‖E‖ ≤ |K2| * ‖t‖ * ‖E‖ := by gcongr; exact le_abs_self _
    calc _ ≤ 2 * ‖t‖ * (|C1| * ‖t‖ * ‖E‖) + ‖t‖ ^ 2 * ‖AB‖ * ‖E‖ +
          2 * ‖t‖ * (|K2| * ‖t‖ * ‖E‖) := by
          gcongr
          · exact ha.trans hC1
          · exact htail.trans hK
      _ = _ := by ring
  · obtain ⟨K1, hK1⟩ := n77_r10_head hP hε
    refine ⟨K1 + 2 * |K2|, ?_⟩
    filter_upwards [hK1, hK2, hev] with t hh ht2 ht
    obtain ⟨hsum, htail⟩ := ht2
    obtain ⟨ht1, hS⟩ := ht
    rw [n77_r10_Gp_split _ hsum]
    simp only [hk, ↓reduceIte, pow_one, mul_one]
    set E := cexp (n77_r10_X k t)
    set ζ := qOf ((h : ℂ) / k)
    have hC : n77_r10_C ε h k * E = ∑ n ∈ range ((k + 1) / 2), (-ε) ^ (n + 1) *
        n77_r10_f ζ n * (n77_r10_A0 h k * n77_r10_B h k n) * E := by
      rw [n77_r10_C, n77_r10_Aeps]
      simp only [hk, ↓reduceIte]
      rw [mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [n77_r10_f]; ring
    rw [hC, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have hp1 : ‖1 - cuspQ h k t‖ ≤ 2 := by
      have := norm_cuspQ_lt_one h k (n77_r10_Sec_re hS)
      calc _ ≤ ‖(1 : ℂ)‖ + ‖cuspQ h k t‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    rw [norm_mul, norm_mul, norm_neg, hε1, one_mul]
    have hK : K2 * ‖t‖ * ‖E‖ ≤ |K2| * ‖t‖ * ‖E‖ := by gcongr; exact le_abs_self _
    calc _ ≤ K1 * ‖t‖ * ‖E‖ + 2 * (|K2| * ‖t‖ * ‖E‖) := by
          gcongr
          exact htail.trans hK
      _ = _ := by ring

/-- `F = M(1 + O(u))` gives `log‖F‖ = log‖M‖ + O(u)`. -/
lemma n77_r10_log_close {F M : ℂ} {u : ℝ} (hM : M ≠ 0) (h : ‖F - M‖ ≤ u * ‖M‖) (hu : u ≤ 1 / 2) :
    F ≠ 0 ∧ |Real.log ‖F‖ - Real.log ‖M‖| ≤ 2 * u := by
  have hM0 : 0 < ‖M‖ := norm_pos_iff.2 hM
  have hu0 : 0 ≤ u := by
    by_contra hneg; push Not at hneg
    have := (norm_nonneg _).trans h; nlinarith
  have hlo : (1 - u) * ‖M‖ ≤ ‖F‖ := by
    have := norm_sub_norm_le M F; rw [norm_sub_rev] at this; nlinarith
  have hhi : ‖F‖ ≤ (1 + u) * ‖M‖ := by
    have := norm_le_norm_add_norm_sub' F M; nlinarith
  have hF0 : 0 < ‖F‖ := lt_of_lt_of_le (by nlinarith) hlo
  refine ⟨norm_pos_iff.1 hF0, ?_⟩
  rw [← Real.log_div hF0.ne' hM0.ne']
  set r := ‖F‖ / ‖M‖
  have hr1 : 1 - u ≤ r := by rw [le_div_iff₀ hM0]; exact hlo
  have hr2 : r ≤ 1 + u := by rw [div_le_iff₀ hM0]; exact hhi
  have hr0 : 0 < r := by linarith
  rw [abs_le]; constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ ≤ 1 + 2 * u := by
      rw [inv_le_comm₀ hr0 (by linarith)]
      calc (1 + 2 * u)⁻¹ ≤ 1 - u := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        _ ≤ r := hr1
    linarith
  · have := Real.log_le_sub_one_of_pos hr0; linarith

lemma n77_r10_log_norm_exp (z : ℂ) : Real.log ‖cexp z‖ = z.re := by
  rw [Complex.norm_exp, Real.log_exp]

/-- The log law from an asymptotic `F = C·t^{δ_{k,1}}e^X + O(|t|^{1+δ_{k,1}}|e^X|)`, `C ≠ 0`. -/
lemma n77_r10_log_law {k : ℕ} {F : ℂ → ℂ} {Cc : ℂ} (hC : Cc ≠ 0)
    (hF : ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖F t - Cc * (if k = 1 then t else 1) * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ ^ (if k = 1 then 2 else 1) * ‖cexp (n77_r10_X k t)‖) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      F t ≠ 0 ∧
      |Real.log ‖F t‖ - (n77_r10_X k t).re -
        (if k = 1 then Real.log ‖t‖ else 0) - Real.log ‖Cc‖| ≤ C * ‖t‖ := by
  obtain ⟨K, δ, hδ, H⟩ := hF
  have hC0 : 0 < ‖Cc‖ := norm_pos_iff.2 hC
  set c := ‖Cc‖
  refine ⟨2 * (|K| / c), min δ (c / (2 * |K| + 1)), lt_min hδ (by positivity),
    fun t hS ht ↦ ?_⟩
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 hS.1
  have htδ := H t hS (ht.trans_le (min_le_left _ _))
  set E := cexp (n77_r10_X k t)
  set T : ℂ := if k = 1 then t else 1
  have hT : ‖T‖ * ‖t‖ = ‖t‖ ^ (if k = 1 then 2 else 1) := by
    simp only [T]; split_ifs <;> simp [sq]
  have hT0 : T ≠ 0 := by simp only [T]; split_ifs; exacts [hS.1, one_ne_zero]
  have hM : Cc * T * E ≠ 0 := mul_ne_zero (mul_ne_zero hC hT0) (Complex.exp_ne_zero _)
  have hu : ‖F t - Cc * T * E‖ ≤
      (|K| / c * ‖t‖) * ‖Cc * T * E‖ := by
    refine htδ.trans ?_
    rw [norm_mul, norm_mul, ← hT]
    have : K ≤ |K| / c * c := by rw [div_mul_cancel₀ _ hC0.ne']; exact le_abs_self _
    calc K * (‖T‖ * ‖t‖) * ‖E‖ ≤ (|K| / c * c) * (‖T‖ * ‖t‖) * ‖E‖ := by gcongr
      _ = _ := by ring
  have hsmall : |K| / c * ‖t‖ ≤ 1 / 2 := by
    have h1 : ‖t‖ < c / (2 * |K| + 1) := ht.trans_le (min_le_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg K]
  obtain ⟨hne, hlog⟩ := n77_r10_log_close hM hu hsmall
  refine ⟨hne, ?_⟩
  have hlM : Real.log ‖Cc * T * E‖ =
      Real.log c + (if k = 1 then Real.log ‖t‖ else 0) + (n77_r10_X k t).re := by
    rw [norm_mul, norm_mul,
      Real.log_mul (by positivity) (norm_pos_iff.2 (Complex.exp_ne_zero _)).ne',
      Real.log_mul hC0.ne' (norm_pos_iff.2 hT0).ne', n77_r10_log_norm_exp]
    simp only [T]; split_ifs <;> simp
  rw [hlM] at hlog
  calc _ = |Real.log ‖F t‖ -
        (Real.log c + (if k = 1 then Real.log ‖t‖ else 0) + (n77_r10_X k t).re)| := by
        congr 1; ring
    _ ≤ _ := by linarith

/-- **v281 Theorem 322 (2) given Lemma P391**: if `C_{h,k,ε} ≠ 0` (i.e. `A_ε(h, k) ≠ 0`), then
on the sector `|arg t| ≤ 45°`,
`log|G′(ε)| = π² cos α/(20k²|t|) + δ_{k,1} log|t| + log|C_{h,k,ε}| + O(|t|)`
(with `Re(π²/(20k²t)) = π² cos α/(20k²|t|)`).
[formalises: v281 Theorem 322 (2, given Lemma P391 and C ≠ 0)] -/
theorem n77_r10_T322_two {h : ℤ} {k : ℕ} (hP : n77_r10_P391 h k) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (hC : n77_r10_C ε h k ≠ 0) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_Gp ε (cuspQ h k t) ≠ 0 ∧
      |Real.log ‖n74_d_Gp ε (cuspQ h k t)‖ - (n77_r10_X k t).re -
        (if k = 1 then Real.log ‖t‖ else 0) - Real.log ‖n77_r10_C ε h k‖| ≤ C * ‖t‖ :=
  n77_r10_log_law hC (n77_r10_T322_one hP hε)

lemma n77_r10_C_one (ε : ℂ) (h : ℤ) :
    n77_r10_C ε h 1 = -ε * ((√2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  simp only [n77_r10_C, n77_r10_A0, n77_r10_Aeps, Ico_self, prod_empty, mul_one]
  norm_num; ring

lemma n77_r10_C_one_norm {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (h : ℤ) :
    ‖n77_r10_C ε h 1‖ = √2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.goldenRatio⁻¹ := by
  rw [n77_r10_C_one, norm_mul, norm_neg, (n74_n_eps hε).2.2, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]


lemma n77_r10_Sec_norm {t : ℂ} (ht : n77_r10_Sec t) : ‖t‖ ≤ 2 * t.re := by
  have := Complex.norm_le_abs_re_add_abs_im t
  rw [abs_of_pos (n77_r10_Sec_re ht)] at this; linarith [ht.2]

lemma n77_r10_re_inv {t : ℂ} (ht : n77_r10_Sec t) : 1 / (2 * ‖t‖) ≤ (1 / t).re := by
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have e : (1 / t).re = t.re / ‖t‖ ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [n77_r10_Sec_norm ht]

/-- `exp(−a/s) ≤ 2s²/a²`. -/
lemma n77_r10_exp_neg_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Real.exp (-(a / s)) ≤ 2 * s ^ 2 / a ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (a / s) (le_of_lt (div_pos ha hs)) 2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans ?_ h
  rw [div_pow, Nat.factorial_two]; field_simp; rfl

/-- At `k = 1`, `β₋ℋ(−1/p) = O(|t|²)` on the sector. -/
lemma n77_r10_betaH_small (h : ℤ) : ∃ K δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
    ‖n74_n_β (-1) (cuspQ h 1 t) * n74_n_H (cuspQ h 1 t) (-1 / cuspQ h 1 t)‖ ≤ K * ‖t‖ ^ 2 := by
  obtain ⟨Ch, δh, hδh, Hh⟩ := n77_r10_Hm_one h (1 / 2) (by norm_num)
  refine ⟨16 * Real.exp Ch * (2 * 24 ^ 2 / (π ^ 2) ^ 2), min δh 1, lt_min hδh one_pos,
    fun t hS ht ↦ ?_⟩
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 hS.1
  have hre := n77_r10_Sec_re hS
  have hn := n77_r10_Sec_norm hS
  have ht1 : ‖t‖ < 1 := ht.trans_le (min_le_right _ _)
  set p := cuspQ h 1 t
  have hp : ‖p‖ < 1 := norm_cuspQ_lt_one h 1 hre
  -- `β₋`
  have hβ : ‖n74_n_β (-1) p‖ ≤ 16 / ‖t‖ := by
    have hs := (n77_r9_M21_analytic hp).2.2.1
    have hg := (hasSum_geometric_of_lt_one (norm_nonneg p) hp).mul_left 4
    refine (hs.norm_le_of_bounded hg fun j ↦ ?_).trans ?_
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hle : ∀ e : ℕ, j ≤ e → ‖p ^ e‖ ≤ ‖p‖ ^ j := fun e he ↦ by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hp.le he
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        le_rfl).trans ?_
      have := hle (21 * j ^ 2 + 11 * j + 1) (by nlinarith)
      have := hle (21 * j ^ 2 + 17 * j + 3) (by nlinarith)
      have := hle (21 * j ^ 2 + 25 * j + 7) (by nlinarith)
      have := hle (21 * j ^ 2 + 31 * j + 11) (by nlinarith)
      linarith
    · have hpn : ‖p‖ = Real.exp (-t.re) := norm_cuspQ h 1 t
      have he : Real.exp (-t.re) ≤ 1 / (1 + t.re) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t.re])
      have hre1 : t.re ≤ 1 := (Complex.re_le_norm t).trans ht1.le
      have h1p : t.re / 2 ≤ 1 - ‖p‖ := by
        rw [hpn]
        have : t.re / 2 ≤ 1 - 1 / (1 + t.re) := by
          rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; nlinarith
        linarith
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) ht0]
      nlinarith
  -- `ℋ(−1/p)`
  obtain ⟨-, hH⟩ := Hh t hS.1 (by linarith) (ht.trans_le (min_le_left _ _))
  have hH0 : ‖n74_n_H p (-1 / p)‖ ≤
      Real.exp Ch * Real.exp (-(π ^ 2 / 24 / ‖t‖)) * ‖t‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (n74_n_H p (-1 / p))) with h0 | h0
    · rw [← h0]; positivity
    have hl := (abs_le.1 hH).2
    have hri := n77_r10_re_inv hS
    have : π ^ 2 / (6 * ((1 : ℕ) : ℝ) ^ 2) * (-1 / 2) * (1 / t).re ≤ -(π ^ 2 / 24 / ‖t‖) := by
      have : π ^ 2 / 24 / ‖t‖ = π ^ 2 / 12 * (1 / (2 * ‖t‖)) := by field_simp; ring
      rw [this]; push_cast; nlinarith [Real.pi_pos]
    calc ‖n74_n_H p (-1 / p)‖ = Real.exp (Real.log ‖n74_n_H p (-1 / p)‖) := (Real.exp_log h0).symm
      _ ≤ Real.exp (Ch + -(π ^ 2 / 24 / ‖t‖) + Real.log ‖t‖) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log ht0]
  have hexp := n77_r10_exp_neg_le (a := π ^ 2 / 24) (by positivity) ht0
  rw [norm_mul]
  calc _ ≤ 16 / ‖t‖ * (Real.exp Ch * Real.exp (-(π ^ 2 / 24 / ‖t‖)) * ‖t‖) :=
        mul_le_mul hβ hH0 (norm_nonneg _) (by positivity)
    _ = 16 * Real.exp Ch * Real.exp (-(π ^ 2 / 24 / ‖t‖)) := by field_simp
    _ ≤ 16 * Real.exp Ch * (2 * ‖t‖ ^ 2 / (π ^ 2 / 24) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- **v281 Theorem 322 (3), `G(−1)`, given Lemma P391 at `k = 1`**: for `p = e^{−t}` on the sector
`|arg t| ≤ 45°`, `log|G(−1)| = π² cos α/(20|t|) + log|t| + log(2^{1/2}5^{−1/4}φ^{−1}) + O(|t|)`. -/
theorem n77_r10_T322_three_minus {h : ℤ} (hP : n77_r10_P391 h 1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_G (-1) (cuspQ h 1 t) ≠ 0 ∧
      |Real.log ‖n74_d_G (-1) (cuspQ h 1 t)‖ - (π ^ 2 / (20 * t)).re - Real.log ‖t‖ -
        Real.log (√2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.goldenRatio⁻¹)| ≤ C * ‖t‖ := by
  have hε : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 := Or.inr rfl
  have hC : n77_r10_C (-1) h 1 ≠ 0 := by
    rw [← norm_pos_iff, n77_r10_C_one_norm hε]; positivity
  obtain ⟨K, δ, hδ, H⟩ := n77_r10_T322_one hP hε
  obtain ⟨K', δ', hδ', H'⟩ := n77_r10_betaH_small h
  have hL := n77_r10_log_law (k := 1) (F := fun t ↦ n74_d_G (-1) (cuspQ h 1 t)) hC
    ⟨K + |K'|, min δ δ', lt_min hδ hδ', fun t hS ht ↦ ?_⟩
  · obtain ⟨C, δ2, hδ2, H2⟩ := hL
    refine ⟨C, δ2, hδ2, fun t hS ht ↦ ?_⟩
    obtain ⟨h1, h2⟩ := H2 t hS ht
    simp only [↓reduceIte, n77_r10_X, n77_r10_C_one_norm hε] at h2
    refine ⟨h1, ?_⟩
    convert h2 using 3; push_cast; ring_nf
  · have hre := n77_r10_Sec_re hS
    have hp0 : cuspQ h 1 t ≠ 0 := by
      rw [cuspQ, qOf]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hp := norm_cuspQ_lt_one h 1 hre
    have hG := n74_n_P95_iv hε hp0 hp
    rw [(n77_r9_H_eta hp0 hp).2.2.1, mul_zero, zero_add] at hG
    have h1 := H t hS (ht.trans_le (min_le_left _ _))
    have h2 := H' t hS (ht.trans_le (min_le_right _ _))
    simp only [↓reduceIte] at h1 ⊢
    have hE : 1 ≤ ‖cexp (n77_r10_X 1 t)‖ := by
      rw [Complex.norm_exp, Real.one_le_exp_iff, n77_r10_X]
      have := n77_r10_re_inv hS
      have : (π ^ 2 / (20 * ((1 : ℕ) : ℂ) ^ 2 * t)).re = π ^ 2 / 20 * (1 / t).re := by
        rw [show π ^ 2 / (20 * ((1 : ℕ) : ℂ) ^ 2 * t) = ((π ^ 2 / 20 : ℝ) : ℂ) * (1 / t) by
          push_cast; ring, Complex.re_ofReal_mul]
      rw [this]; have : 0 < 1 / (2 * ‖t‖) := by have := norm_pos_iff.2 hS.1; positivity
      nlinarith [Real.pi_pos]
    rw [show n74_d_G (-1) (cuspQ h 1 t) = n74_d_Gp (-1) (cuspQ h 1 t) +
      n74_n_β (-1) (cuspQ h 1 t) * n74_n_H (cuspQ h 1 t) (-1 / cuspQ h 1 t) by
        rw [← hG]; ring]
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have : K' * ‖t‖ ^ 2 ≤ |K'| * ‖t‖ ^ 2 * ‖cexp (n77_r10_X 1 t)‖ := by
      calc K' * ‖t‖ ^ 2 ≤ |K'| * ‖t‖ ^ 2 * 1 := by
            rw [mul_one]; gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    linarith

/-- **v281 Theorem 322 (3), `G(+1)`, given Lemma P391 at `k = 1`**: for `p = e^{−t}`, `t > 0`
(where `α₊ℋ(+1)`, `β₊ℋ(+1/p)` are positive), `log|G(+1)| = 5π²/(42t) + ½ log t + O(1)`. -/
theorem n77_r10_T322_three_plus {h : ℤ} (hP : n77_r10_P391 h 1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      n74_d_G 1 (cuspQ h 1 t) ≠ 0 ∧
      |Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - 5 * π ^ 2 / (42 * t) - 1 / 2 * Real.log t| ≤ C := by
  have hε : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  obtain ⟨K, δ, hδ, H⟩ := n77_r10_T322_one hP hε
  obtain ⟨hA, hB⟩ := n77_r10_case_one h
  obtain ⟨CA, δA, hδA, HA⟩ := hA 1 one_pos
  obtain ⟨CB, δB, hδB, HB⟩ := hB 1 one_pos
  set c := ‖n77_r10_C 1 h 1‖
  set A := (c + |K|) * Real.exp |CA|
  refine ⟨1 + (|CA| + Real.log (Real.exp |CA| + Real.exp |CB|)),
    min (min δ 1) (min (min δA δB) (1 / (4 * A ^ 2 + 1))), by positivity, fun t ht htδ ↦ ?_⟩
  have htδ' : t < δ := htδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t < 1 := htδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htA : t < δA := htδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have htB : t < δB := htδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have htS : t < 1 / (4 * A ^ 2 + 1) := htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS : n77_r10_Sec (t : ℂ) := ⟨by exact_mod_cast ht.ne', by simp [ht.le]⟩
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hit : (1 / (t : ℂ)).re = 1 / t := by
    rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hκ : 1 * ‖(t : ℂ)‖ ≤ (t : ℂ).re := by rw [hnt, one_mul, Complex.ofReal_re]
  obtain ⟨-, hA1⟩ := HA t (by exact_mod_cast ht.ne') hκ (by rw [hnt]; exact htA)
  obtain ⟨-, hB1⟩ := HB t (by exact_mod_cast ht.ne') hκ (by rw [hnt]; exact htB)
  obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := n77_r10_pos_one h ht
  rw [e1, Complex.norm_real, Real.norm_of_nonneg hr1.le, hnt, hit] at hA1
  rw [e2, Complex.norm_real, Real.norm_of_nonneg hr2.le, hnt, hit] at hB1
  obtain ⟨V, hVd⟩ : ∃ V : ℝ, V = π ^ 2 / (6 * ((1 : ℕ) : ℝ) ^ 2) * (5 / 7) * (1 / t) +
    1 / 2 * Real.log t := ⟨_, rfl⟩
  have hV : V = 5 * π ^ 2 / (42 * t) + 1 / 2 * Real.log t := by
    rw [hVd]; push_cast; field_simp; ring
  obtain ⟨hA3, hA4⟩ := abs_le.1 hA1
  obtain ⟨hB3, hB4⟩ := abs_le.1 hB1
  -- `P = r₁ + r₂`
  have hP0 : 0 < r1 + r2 := by linarith
  have hlogP : |Real.log (r1 + r2) - V| ≤ |CA| + Real.log (Real.exp |CA| + Real.exp |CB|) := by
    have hlo : Real.log r1 ≤ Real.log (r1 + r2) := Real.log_le_log hr1 (by linarith)
    have hu1 : r1 ≤ Real.exp V * Real.exp |CA| := by
      rw [← Real.exp_add, ← Real.exp_log hr1]; exact Real.exp_le_exp.2 (by
        linarith [le_abs_self CA, neg_abs_le CA])
    have hu2 : r2 ≤ Real.exp V * Real.exp |CB| := by
      rw [← Real.exp_add, ← Real.exp_log hr2]; exact Real.exp_le_exp.2 (by
        linarith [le_abs_self CB, neg_abs_le CB])
    have hhi : Real.log (r1 + r2) ≤ V + Real.log (Real.exp |CA| + Real.exp |CB|) := by
      rw [← Real.log_exp V, ← Real.log_mul (Real.exp_pos _).ne' (by positivity)]
      exact Real.log_le_log hP0 (by nlinarith)
    have hl0 : 0 ≤ Real.log (Real.exp |CA| + Real.exp |CB|) :=
      Real.log_nonneg (by linarith [Real.one_le_exp (abs_nonneg CA),
        (Real.exp_pos |CB|)])
    have hr1V : V - CA ≤ Real.log r1 := by rw [hVd]; linarith
    rw [abs_le]; constructor <;> linarith [le_abs_self CA, abs_nonneg CA]
  -- `G′(+1)` is small against `P`
  set s := Real.exp (1 / 2 * Real.log t)
  have hs0 : 0 < s := Real.exp_pos _
  have hss : s ^ 2 = t := by
    rw [← Real.exp_nat_mul, ← mul_assoc]; norm_num; exact Real.exp_log ht
  set x := π ^ 2 / (6 * ((1 : ℕ) : ℝ) ^ 2) * (5 / 7) * (1 / t)
  have hPlo : s * (s * Real.exp x * Real.exp (-|CA|)) ≤ s * (r1 + r2) := by
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    have e : s * Real.exp x * Real.exp (-|CA|) = Real.exp (V - |CA|) := by
      rw [hVd, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    rw [e]
    calc Real.exp (V - |CA|) ≤ Real.exp (Real.log r1) :=
          Real.exp_le_exp.2 (by linarith [le_abs_self CA])
      _ = r1 := Real.exp_log hr1
      _ ≤ r1 + r2 := by linarith
  -- `G′(+1)`
  have h1 := H t hS (by rw [hnt]; exact htδ')
  simp only [↓reduceIte, hnt] at h1
  have hE : ‖cexp (n77_r10_X 1 t)‖ ≤ Real.exp x := by
    rw [Complex.norm_exp, n77_r10_X, show (π ^ 2 / (20 * ((1 : ℕ) : ℂ) ^ 2 * (t : ℂ))) =
      ((π ^ 2 / (20 * t) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    refine Real.exp_le_exp.2 ?_
    have : π ^ 2 / (20 * t) = π ^ 2 / 20 * (1 / t) := by field_simp
    rw [this]; simp only [x]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast; nlinarith [Real.pi_pos]
  have hGp : ‖n74_d_Gp 1 (cuspQ h 1 t)‖ ≤ A * s * (r1 + r2) := by
    have h2 : ‖n74_d_Gp 1 (cuspQ h 1 t)‖ ≤ (c + |K|) * t * ‖cexp (n77_r10_X 1 t)‖ := by
      have := norm_le_norm_add_norm_sub' (n74_d_Gp 1 (cuspQ h 1 t))
        (n77_r10_C 1 h 1 * t * cexp (n77_r10_X 1 t))
      rw [norm_mul, norm_mul, hnt] at this
      have hK : K * t ^ 2 * ‖cexp (n77_r10_X 1 t)‖ ≤ |K| * t * ‖cexp (n77_r10_X 1 t)‖ := by
        have : K * t ^ 2 ≤ |K| * t := by
          calc K * t ^ 2 ≤ |K| * t ^ 2 := by gcongr; exact le_abs_self _
            _ ≤ |K| * t := by
              rw [sq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
        gcongr
      have e : (c + |K|) * t * ‖cexp (n77_r10_X 1 t)‖ =
          c * t * ‖cexp (n77_r10_X 1 t)‖ + |K| * t * ‖cexp (n77_r10_X 1 t)‖ := by ring
      rw [e]; linarith
    have hcK : 0 ≤ c + |K| := by positivity
    calc _ ≤ (c + |K|) * t * Real.exp x := h2.trans (by gcongr)
      _ = (c + |K|) * Real.exp |CA| * s * (s * Real.exp x * Real.exp (-|CA|)) := by
          have e : Real.exp |CA| * Real.exp (-|CA|) = 1 := by rw [← Real.exp_add]; simp
          calc (c + |K|) * t * Real.exp x = (c + |K|) * s ^ 2 * Real.exp x * 1 := by
                rw [hss, mul_one]
            _ = _ := by rw [← e]; ring
      _ ≤ A * s * (r1 + r2) := by
          rw [mul_assoc A s, mul_assoc A s]
          exact mul_le_mul_of_nonneg_left hPlo (by positivity)
  have hA0 : 0 ≤ A := by positivity
  have hu : A * s ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity), ← hss] at htS
    by_contra hc; push Not at hc
    have h1 : (1 / 2 : ℝ) ^ 2 < (A * s) ^ 2 := pow_lt_pow_left₀ hc (by norm_num) two_ne_zero
    have e : (A * s) ^ 2 = A ^ 2 * s ^ 2 := by ring
    have h2 : 0 ≤ s ^ 2 := sq_nonneg s
    have e2 : s ^ 2 * (4 * A ^ 2 + 1) = 4 * (A ^ 2 * s ^ 2) + s ^ 2 := by ring
    rw [e] at h1; rw [e2] at htS; linarith
  -- `G(+1) = G′(+1) + r₁ + r₂`
  have hre : 0 < (t : ℂ).re := by rw [Complex.ofReal_re]; exact ht
  have hp0 : cuspQ h 1 t ≠ 0 := by
    rw [cuspQ, qOf]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hG := n74_n_P95_iv hε hp0 (norm_cuspQ_lt_one h 1 hre)
  have e1' : n74_n_α 1 (cuspQ h 1 t) * n74_n_H (cuspQ h 1 t) 1 = r1 := e1
  have e2' : n74_n_β 1 (cuspQ h 1 t) * n74_n_H (cuspQ h 1 t) (1 / cuspQ h 1 t) = r2 := e2
  rw [e1', e2'] at hG
  have hFM : ‖n74_d_G 1 (cuspQ h 1 t) - ((r1 + r2 : ℝ) : ℂ)‖ ≤ (A * s) * ‖((r1 + r2 : ℝ) : ℂ)‖ := by
    rw [show n74_d_G 1 (cuspQ h 1 t) - ((r1 + r2 : ℝ) : ℂ) = n74_d_Gp 1 (cuspQ h 1 t) by
      push_cast; linear_combination hG, Complex.norm_real, Real.norm_of_nonneg hP0.le]
    linarith
  have hM0 : ((r1 + r2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  obtain ⟨hne, hlog⟩ := n77_r10_log_close hM0 hFM hu
  rw [Complex.norm_real, Real.norm_of_nonneg hP0.le] at hlog
  refine ⟨hne, ?_⟩
  have key : |Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - V| ≤
      1 + (|CA| + Real.log (Real.exp |CA| + Real.exp |CB|)) := by
    have := abs_sub_le (Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖) (Real.log (r1 + r2)) V
    linarith
  rw [show Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - 5 * π ^ 2 / (42 * t) - 1 / 2 * Real.log t =
    Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - V by rw [hV]; ring]
  exact key

lemma n77_r10_C_one_ne {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (h : ℤ) : n77_r10_C ε h 1 ≠ 0 := by
  rw [← norm_pos_iff, n77_r10_C_one_norm hε]; positivity

/-- **v281 Theorem 322, given Lemma P391.** For `p = e(h/k)e^{−t}` (`cuspQ h k t`), `ε = ±1`, on
the sector `|arg t| ≤ 45°` (`n77_r10_Sec`), given the statement of Lemma P391 at `h/k`
(`n77_r10_P391 h k`):
(1) `G′(ε) = C_{h,k,ε}t^{δ_{k,1}}e^{π²/(20k²t)} + O(|t|^{1+δ_{k,1}}exp(π² cos α/(20k²|t|)))`
(`n77_r10_T322_one`); (2) if `C_{h,k,ε} ≠ 0`, `log|G′(ε)| = π² cos α/(20k²|t|) + δ_{k,1} log|t| +
log|C_{h,k,ε}| + O(|t|)` (`n77_r10_T322_two`); at `k = 1`,
`C_{h,1,ε} = −ε2^{1/2}5^{−1/4}φ^{−1} ≠ 0` (`n77_r10_C_one`, `n77_r10_C_one_ne`); (3) at `k = 1`:
`log|G(−1)| = π² cos α/(20|t|) + log|t| + log(2^{1/2}5^{−1/4}φ^{−1}) + O(|t|)` on the sector
(`n77_r10_T322_three_minus`) and `log|G(+1)| = 5π²/(42t) + ½ log t + O(1)` for `t > 0`
(`n77_r10_T322_three_plus`, from Theorem 318 (2c): `α₊ℋ(+1)`, `β₊ℋ(+1/p)` are positive with
exponent `5/7`).

Scope: Lemma P391 is a hypothesis (with an absolute error in its part (1)); (2) assumes
`C_{h,k,ε} ≠ 0` as the text does (the Arb certificate for `k ≤ 45` is not formalised); (3) for
`G(+1)` is proved on `t > 0` only, not on the other rays where the plus terms do not cancel;
`A₀(h, k)` uses principal powers.
[formalises: v281 Theorem 322 (given Lemma P391 and C ≠ 0, real t in 3)] -/
theorem n77_r10_T322 :
    type_of% @n77_r10_T322_one ∧ type_of% @n77_r10_T322_two ∧ type_of% @n77_r10_C_one ∧
      type_of% @n77_r10_C_one_ne ∧ type_of% @n77_r10_T322_three_minus ∧
        type_of% @n77_r10_T322_three_plus :=
  ⟨@n77_r10_T322_one, @n77_r10_T322_two, @n77_r10_C_one, @n77_r10_C_one_ne,
    @n77_r10_T322_three_minus, @n77_r10_T322_three_plus⟩

end MockTheta.N77
