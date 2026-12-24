module

public import MockTheta.G3RadialTail
public import QSeries.Analytic.RootOfUnity
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# The g₃ paper, §4: decay of the Appell–Lerch term (v238 Lemma P319 (a), (4.5))

Instead of the modular transformation of `η` and `ϑ` used in the paper, the size of
`(x; Q)_∞` near `Q₀` is read off from `log (x; Q)_∞ = −Σ_{n≥1} xⁿ / (n (1 − Qⁿ))`
(`g3_poch_eq_exp`): the terms with `m ∣ n` give `−Li₂(x₀^m)/(m² B t)`, and
`Re Li₂(e^{2πiθ}) = π² B₂(θ)`; everything else is `O(t^{−1/2})`.
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic ComplexConjugate
open scoped QTheory Real

noncomputable section

namespace MockTheta.G3

/-- `(x; Q)_∞ = exp(−Σ_{n≥1} xⁿ / (n (1 − Qⁿ)))` for `‖x‖, ‖Q‖ < 1`. -/
lemma g3_poch_eq_exp {x Q : ℂ} (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1) * (1 - Q ^ (n + 1)))) ∧
    (x; Q)_∞ = cexp (-∑' n : ℕ, x ^ (n + 1) / ((n + 1) * (1 - Q ^ (n + 1)))) := by
  set a : ℕ × ℕ → ℂ := fun p ↦ (x * Q ^ p.1) ^ (p.2 + 1) / (p.2 + 1)
  have hQn : ∀ i : ℕ, ‖x * Q ^ i‖ < 1 := fun i ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)).trans_lt
      hx
  have hsa : Summable fun p : ℕ × ℕ ↦ ‖a p‖ := by
    have g1 : Summable fun i : ℕ ↦ ‖Q‖ ^ i := summable_geometric_of_lt_one (norm_nonneg _) hQ
    have g2 : Summable fun n : ℕ ↦ ‖x‖ ^ (n + 1) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hx)
    have h1 : Summable fun p : ℕ × ℕ ↦ ‖Q‖ ^ p.1 * ‖x‖ ^ (p.2 + 1) :=
      g1.mul_of_nonneg g2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    simp only [a, norm_div, norm_pow, norm_mul]
    have h2 : (1 : ℝ) ≤ ‖((p.2 : ℂ) + 1)‖ := by
      rw [show ((p.2 : ℂ) + 1) = ((p.2 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    have h3 : (‖Q‖ ^ p.1) ^ (p.2 + 1) ≤ ‖Q‖ ^ p.1 :=
      pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) hQ.le) (by omega)
    rw [div_le_iff₀ (by linarith), mul_pow]
    calc ‖x‖ ^ (p.2 + 1) * (‖Q‖ ^ p.1) ^ (p.2 + 1) ≤ ‖x‖ ^ (p.2 + 1) * ‖Q‖ ^ p.1 := by gcongr
      _ = ‖Q‖ ^ p.1 * ‖x‖ ^ (p.2 + 1) * 1 := by ring
      _ ≤ _ := by gcongr
  have hT := hsa.of_norm.hasSum
  -- summing over `n` first: `−log (1 − xQⁱ)`
  have hrow : ∀ i : ℕ, HasSum (fun n ↦ a (i, n)) (-Complex.log (1 - x * Q ^ i)) := fun i ↦ by
    simpa [a] using hasSum_taylorSeries_neg_log' (hQn i)
  have h1 := hT.prod_fiberwise hrow
  -- summing over `i` first
  have hcol : ∀ n : ℕ, HasSum (fun i ↦ a (i, n)) (x ^ (n + 1) / ((n + 1) * (1 - Q ^ (n + 1)))) :=
    fun n ↦ by
      have hq : ‖Q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
      have := (hasSum_geometric_of_norm_lt_one hq).mul_left (x ^ (n + 1) / (n + 1))
      convert this using 1
      · ext i; simp only [a]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      · have : (1 : ℂ) - Q ^ (n + 1) ≠ 0 := by
          intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hq; exact lt_irrefl _ hq
        field_simp
  have hT' : HasSum (fun p : ℕ × ℕ ↦ a p.swap) (∑' p, a p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hT
  have h2 := hT'.prod_fiberwise hcol
  refine ⟨h2.summable, ?_⟩
  rw [h2.tsum_eq, ← h1.tsum_eq]
  have hlog : HasSum (fun i ↦ Complex.log (1 - x * Q ^ i)) (∑' i, Complex.log (1 - x * Q ^ i)) :=
    by
    have := h1.neg
    simp only [neg_neg] at this
    exact this.summable.hasSum
  have hP := hlog.cexp
  have hne : ∀ i, (1 : ℂ) - x * Q ^ i ≠ 0 := fun i h ↦ by
    have := hQn i; rw [show x * Q ^ i = 1 by linear_combination -h, norm_one] at this
    exact lt_irrefl _ this
  simp only [Function.comp_def, Complex.exp_log (hne _)] at hP
  rw [(hasProd_qPochhammerInf x hQ).unique hP, tsum_neg, neg_neg]

/-! ### Real estimates -/

/-- `log (1 + y) ≤ 2 √y`. -/
lemma g3_log_one_add_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ 2 * √y := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * √y)
  have hs := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg y]

/-- `Σ_{k≥1} e^{−ks}/k = −log(1 − e^{−s}) ≤ 2/√s`. -/
lemma g3_hasSum_exp_div {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ Real.exp (-s) ^ (n + 1) / (n + 1)) (-Real.log (1 - Real.exp (-s))) ∧
      -Real.log (1 - Real.exp (-s)) ≤ 2 / √s := by
  have h0 : 0 < Real.exp (-s) := Real.exp_pos _
  have h1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos h0]; exact h1), ?_⟩
  rw [← Real.log_inv, ← one_div]
  calc Real.log (1 / (1 - Real.exp (-s))) ≤ Real.log (1 + 1 / s) :=
        Real.log_le_log (by apply div_pos one_pos; linarith) (one_div_one_sub_exp_neg_le hs)
    _ ≤ 2 * √(1 / s) := g3_log_one_add_le (by positivity)
    _ = 2 / √s := by rw [Real.sqrt_div' _ hs.le, Real.sqrt_one]; ring

/-- `|e^{−y}/(1 − e^{−s}) − 1/s| ≤ e^{−y} + √y/s` for `y ≥ 0`, `s > 0`. -/
lemma g3_bracket_le {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) :
    |Real.exp (-y) / (1 - Real.exp (-s)) - 1 / s| ≤ Real.exp (-y) + √y / s := by
  have hes : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : 0 < 1 - Real.exp (-s) := by linarith
  have hφ1 : 1 / (1 - Real.exp (-s)) - 1 / s ≤ 1 := by linarith [one_div_one_sub_exp_neg_le hs]
  have hφ0 : 0 ≤ 1 / (1 - Real.exp (-s)) - 1 / s := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hd (by linarith [Real.add_one_le_exp (-s)])
  have hey : 0 < Real.exp (-y) := Real.exp_pos _
  have hey1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hmin : 1 - Real.exp (-y) ≤ √y := by
    rcases le_total y 1 with h | h
    · calc 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
        _ ≤ √y := by
          have h1 := Real.mul_self_sqrt hy
          have h2 : √y ≤ 1 := Real.sqrt_le_one.2 h
          nlinarith [Real.sqrt_nonneg y]
    · linarith [Real.one_le_sqrt.2 h]
  rw [show Real.exp (-y) / (1 - Real.exp (-s)) - 1 / s =
      Real.exp (-y) * (1 / (1 - Real.exp (-s)) - 1 / s) - (1 - Real.exp (-y)) / s by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (div_nonneg (by linarith) hs.le)]
  gcongr
  nlinarith

/-! ### The series `σ(x, Q) = Σ xⁿ/(n(1 − Qⁿ))` near a root of unity -/

/-- `Li₂(w) = Σ_{k≥1} w^k / k²`. -/
def g3_Li2 (w : ℂ) : ℂ := ∑' l : ℕ, w ^ (l + 1) / ((l + 1 : ℂ) ^ 2)

/-- `x(t) = x₀ e^{−μt}`. -/
def g3_xt (x₀ : ℂ) (μ t : ℝ) : ℂ := x₀ * (Real.exp (-(μ * t)) : ℂ)

/-- `σ(x, Q) = Σ_{n≥1} xⁿ / (n (1 − Qⁿ))`, so that `(x; Q)_∞ = e^{−σ}`. -/
def g3_σ (x Q : ℂ) : ℂ := ∑' n : ℕ, x ^ (n + 1) / ((n + 1) * (1 - Q ^ (n + 1)))

/-- `Σ_{k≥1} k^{−3/2}`. -/
def g3_Z : ℝ := ∑' k : ℕ, 1 / (((k : ℝ) + 1) * √((k : ℝ) + 1))

lemma g3_summable_Z : Summable fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * √((k : ℝ) + 1)) := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
  refine h.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one,
    ← Real.sqrt_eq_rpow, one_div]

lemma g3_summable_Li2 (w : ℂ) (hw : ‖w‖ = 1) :
    Summable fun l : ℕ ↦ w ^ (l + 1) / ((l + 1 : ℂ) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_norm_bounded h fun l ↦ ?_
  rw [norm_div, norm_pow, hw, one_pow, norm_pow, show ((l : ℂ) + 1) = ((l + 1 : ℕ) : ℂ) by
    push_cast; ring, Complex.norm_natCast]

lemma g3_sigma_alg {m B μ g Z u : ℝ} (hm : 0 < m) (hB : 0 < B) (hμ : 0 < μ) (hg : 0 < g)
    (hu : 0 < u) :
    2 / (√μ * u) / g + (1 / m * (2 / (√(m * μ) * u)) + √(m * μ) * u / (m * (m * B * (u * u))) * Z)
      = (2 / √μ / g + 2 / (m * √(m * μ)) + √(m * μ) * Z / (m * (m * B))) / u := by
  have : √μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have : √(m * μ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  ring

variable {m : ℕ} {Q₀ x₀ : ℂ} {B : ℕ}

/-- `σ(x₀e^{−μt}, Q₀e^{−Bt}) = Li₂(x₀^m)/(m² B t) + O(t^{−1/2})`, with an explicit constant. -/
lemma g3_sigma_approx (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 < t) :
    ‖g3_σ (g3_xt x₀ μ t) (g3_Qt Q₀ B t) - g3_Li2 (x₀ ^ m) / (m * (m * B * t))‖ ≤
      (2 / √μ / rootGap m + 2 / (m * √(m * μ)) + √(m * μ) * g3_Z / (m * (m * B))) / √t := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hg := rootGap_pos hm
  set E1 := Real.exp (-(μ * t)) with hE1
  set E2 := Real.exp (-(B * t)) with hE2
  have hE10 : 0 < E1 := Real.exp_pos _
  have hE11 : E1 < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hE20 : 0 < E2 := Real.exp_pos _
  have hE21 : E2 < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set x := g3_xt x₀ μ t
  set Q := g3_Qt Q₀ B t
  have hxn : ‖x‖ = E1 := by
    simp only [x, g3_xt, norm_mul, hx, one_mul, norm_real]; exact Real.norm_of_nonneg hE10.le
  have hQn : ‖Q‖ = E2 := by rw [g3_norm_Qt hQ1]
  set f : ℕ → ℂ := fun n ↦ x ^ (n + 1) / ((n + 1) * (1 - Q ^ (n + 1)))
  have hfs : Summable f := (g3_poch_eq_exp (by rw [hxn]; exact hE11) (by rw [hQn]; exact hE21)).1
  -- the multiples of `m`
  set e : ℕ → ℕ := fun l ↦ m * l + (m - 1)
  have he1 : ∀ l, e l + 1 = m * (l + 1) := fun l ↦ by simp only [e]; rw [mul_add, mul_one]; omega
  have heinj : Function.Injective e := fun a b h ↦ by
    simp only [e] at h
    exact Nat.eq_of_mul_eq_mul_left hm (by omega)
  have hrange : ∀ n, n ∈ Set.range e ↔ m ∣ n + 1 := fun n ↦ by
    constructor
    · rintro ⟨l, rfl⟩; rw [he1]; exact dvd_mul_right _ _
    · rintro ⟨k, hk⟩
      have : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h] at hk
        · exact h
      exact ⟨k - 1, by simp only [e]; zify [this, hm] at hk ⊢; nlinarith⟩
  set S := Set.range e
  have hsplit : g3_σ x Q = ∑' n, Sᶜ.indicator f n + ∑' l, f (e l) := by
    have h1 : ∑' l, f (e l) = ∑' n, S.indicator f n := by
      rw [← heinj.tsum_eq (f := S.indicator f) Set.support_indicator_subset]
      congr 1; ext l; rw [Set.indicator_of_mem (show e l ∈ S from ⟨l, rfl⟩)]
    rw [h1]
    have h2 := (hfs.indicator Sᶜ).hasSum.add (hfs.indicator S).hasSum
    have h3 : (fun n ↦ Sᶜ.indicator f n + S.indicator f n) = f := by
      ext n; rw [add_comm, Set.indicator_self_add_compl_apply]
    rw [h3] at h2
    exact h2.tsum_eq
  -- part A
  have hA : ‖∑' n, Sᶜ.indicator f n‖ ≤ 2 / √(μ * t) / rootGap m := by
    obtain ⟨hs, hle⟩ := g3_hasSum_exp_div (by positivity : 0 < μ * t)
    refine (tsum_of_norm_bounded (hs.div_const (rootGap m)) fun n ↦ ?_).trans ?_
    · by_cases hn : n ∈ S
      · rw [Set.indicator_of_notMem (by simpa using hn), norm_zero]; positivity
      · rw [Set.indicator_of_mem (by simpa using hn)]
        have hnd : ¬ m ∣ n + 1 := fun h ↦ hn ((hrange n).2 h)
        have h1 : rootGap m ≤ ‖1 - Q ^ (n + 1)‖ := by
          have := rootGap_le_norm_one_sub_pow_mul hm hq hnd (pow_nonneg hE20.le (n + 1))
          rwa [show Q ^ (n + 1) = Q₀ ^ (n + 1) * ((E2 ^ (n + 1) : ℝ) : ℂ) by
            simp only [Q, g3_Qt]; rw [mul_pow, ofReal_pow]]
        simp only [f, norm_div, norm_mul, norm_pow, hxn, ← hE1]
        rw [show ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 by
          rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast];
          push_cast; ring]
        rw [div_div]
        gcongr
    · rw [div_le_div_iff_of_pos_right hg]
      exact hle.trans (by rw [Real.sqrt_mul hμ.le])
  -- part B
  set w := x₀ ^ m
  have hw : ‖w‖ = 1 := by rw [norm_pow, hx, one_pow]
  have hL := g3_summable_Li2 w hw
  set μ' := m * μ * t
  set h := m * B * t
  have hμ' : 0 < μ' := by positivity
  have hh : 0 < h := by positivity
  have hq1 : ∀ l : ℕ, Q₀ ^ (m * (l + 1)) = 1 := fun l ↦ by rw [pow_mul, hq.pow_eq_one, one_pow]
  have hfe : ∀ l : ℕ, f (e l) - w ^ (l + 1) / ((l + 1 : ℂ) ^ 2) / (m * (m * B * t)) =
      w ^ (l + 1) * ((1 / (m * (l + 1)) * (Real.exp (-((l + 1) * μ')) /
        (1 - Real.exp (-((l + 1) * h))) - 1 / ((l + 1) * h)) : ℝ) : ℂ) := fun l ↦ by
    have hb : Real.exp (-((l + 1) * h)) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < ((l : ℝ) + 1) * h := by positivity
      linarith)
    have hb' : (1 : ℂ) - (Real.exp (-((l + 1) * h)) : ℝ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
    have ex : x ^ (e l + 1) = w ^ (l + 1) * (Real.exp (-((l + 1) * μ')) : ℝ) := by
      rw [he1]
      simp only [x, g3_xt, w]
      rw [mul_pow, ← pow_mul, ← ofReal_pow, ← Real.exp_nat_mul]
      congr 3; push_cast; simp only [μ']; ring
    have eQ : Q ^ (e l + 1) = (Real.exp (-((l + 1) * h)) : ℝ) := by
      rw [he1]
      simp only [Q, g3_Qt]
      rw [mul_pow, hq1, one_mul, ← ofReal_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; simp only [h]; ring
    have en : ((e l : ℕ) : ℂ) + 1 = (m : ℂ) * ((l : ℂ) + 1) := by
      exact_mod_cast he1 l
    simp only [f]
    rw [ex, eQ, en]
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    have hl0 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    simp only [h] at hb' ⊢
    push_cast
    field_simp
  have hB1 := (hfs.comp_injective heinj).hasSum.sub (hL.hasSum.div_const ((m : ℂ) * (m * B * t)))
  simp only [Function.comp_def, hfe] at hB1
  obtain ⟨hs1, hle1⟩ := g3_hasSum_exp_div hμ'
  have hgB := (hs1.mul_left (1 / (m : ℝ))).add (g3_summable_Z.hasSum.mul_left (√μ' / (m * h)))
  have hBn := hB1.norm_le_of_bounded hgB fun l ↦ by
    rw [norm_mul, norm_pow, hw, one_pow, one_mul, norm_real, Real.norm_eq_abs]
    have hk : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have hbr := g3_bracket_le (by positivity : (0 : ℝ) ≤ ((l : ℝ) + 1) * μ')
      (by positivity : (0 : ℝ) < ((l : ℝ) + 1) * h)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m * ((l : ℝ) + 1)))]
    calc _ ≤ 1 / (m * ((l : ℝ) + 1)) * (Real.exp (-(((l : ℝ) + 1) * μ')) +
          √(((l : ℝ) + 1) * μ') / (((l : ℝ) + 1) * h)) := by gcongr
      _ = _ := by
          rw [show -(((l : ℝ) + 1) * μ') = ((l + 1 : ℕ) : ℝ) * -μ' by push_cast; ring,
            Real.exp_nat_mul, Real.sqrt_mul hk.le]
          have hsk : √((l : ℝ) + 1) * √((l : ℝ) + 1) = (l : ℝ) + 1 := Real.mul_self_sqrt hk.le
          have e3 : 1 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) =
              √((l : ℝ) + 1) / (((l : ℝ) + 1) * ((l : ℝ) + 1)) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (-((l : ℝ) + 1)) * hsk
          rw [e3]
          field_simp
  -- combine
  have hfin : ‖g3_σ x Q - g3_Li2 w / (m * (m * B * t))‖ ≤
      2 / √(μ * t) / rootGap m + (1 / m * (2 / √μ') + √μ' / (m * h) * g3_Z) := by
    rw [hsplit, add_sub_assoc, g3_Li2]
    refine (norm_add_le _ _).trans (add_le_add hA (hBn.trans ?_))
    exact add_le_add (mul_le_mul_of_nonneg_left hle1 (by positivity)) le_rfl
  refine hfin.trans (le_of_eq ?_)
  have hts : √t * √t = t := Real.mul_self_sqrt ht.le
  simp only [μ', h]
  rw [Real.sqrt_mul hμ.le t, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m * μ) t]
  have := g3_sigma_alg (m := m) (B := B) (g := rootGap m) (Z := g3_Z) hmR hBR hμ hg
    (Real.sqrt_pos.2 ht)
  rwa [hts] at this

/-! ### `Re Li₂(e^{2πiθ}) = π² B₂(θ)` -/

/-- `e(θ) = e^{2πiθ}`. -/
def g3_e (θ : ℝ) : ℂ := cexp ((2 * π * θ : ℝ) * I)

lemma g3_norm_e (θ : ℝ) : ‖g3_e θ‖ = 1 := by rw [g3_e, Complex.norm_exp_ofReal_mul_I]

lemma g3_e_add (a b : ℝ) : g3_e (a + b) = g3_e a * g3_e b := by
  rw [g3_e, g3_e, g3_e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma g3_e_half : g3_e (1 / 2) = -1 := by
  rw [g3_e, show ((2 * π * (1 / 2) : ℝ) : ℂ) * I = π * I by push_cast; ring, Complex.exp_pi_mul_I]

lemma g3_e_one : g3_e 1 = 1 := by
  rw [g3_e, show ((2 * π * 1 : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I]

lemma g3_e_neg (a : ℝ) : g3_e (-a) = (g3_e a)⁻¹ := by
  rw [g3_e, g3_e, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma g3_reLi2_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (g3_Li2 (g3_e θ)).re = π ^ 2 * (θ ^ 2 - θ + 1 / 6) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hθ
  have hv : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℕ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval θ =
        π ^ 2 * (θ ^ 2 - θ + 1 / 6) := by
    rw [show (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval θ =
      bernoulliFun 2 θ from rfl, bernoulliFun_two]
    simp only [Nat.mul_one, Nat.factorial_two, Nat.cast_ofNat]
    ring
  rw [hv, ← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_pow two_ne_zero, div_zero,
    zero_mul, sub_zero] at h
  have h2 := Complex.hasSum_re (g3_summable_Li2 _ (g3_norm_e θ)).hasSum
  rw [g3_Li2, h2.unique (h.congr_fun ?_)]
  intro l
  rw [g3_e, ← Complex.exp_nat_mul, show ((l + 1 : ℕ) : ℂ) * (((2 * π * θ : ℝ) : ℂ) * I) =
    ((2 * π * (l + 1 : ℕ) * θ : ℝ) : ℂ) * I by push_cast; ring]
  rw [show ((l : ℂ) + 1) ^ 2 = (((l + 1 : ℕ) : ℝ) ^ 2 : ℝ) by push_cast; ring, div_ofReal_re,
    Complex.exp_ofReal_mul_I_re]
  push_cast; ring

/-- For `|s| ≤ 1/2`: `Re Li₂(e(s)) = π² (s² − |s| + 1/6)` and `Re Li₂(−e(s)) = π² (s² − 1/12)`. -/
lemma g3_reLi2 {s : ℝ} (hs : |s| ≤ 1 / 2) :
    (g3_Li2 (g3_e s)).re = π ^ 2 * (s ^ 2 - |s| + 1 / 6) ∧
      (g3_Li2 (-g3_e s)).re = π ^ 2 * (s ^ 2 - 1 / 12) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  constructor
  · rcases le_total 0 s with h | h
    · rw [g3_reLi2_Icc ⟨h, by linarith⟩, abs_of_nonneg h]
    · rw [show g3_e s = g3_e (s + 1) by rw [g3_e_add, g3_e_one, mul_one],
        g3_reLi2_Icc ⟨by linarith, by linarith⟩, abs_of_nonpos h]
      ring
  · rw [show -g3_e s = g3_e (s + 1 / 2) by rw [g3_e_add, g3_e_half, mul_neg_one],
      g3_reLi2_Icc ⟨by linarith, by linarith⟩]
    ring

/-! ### Bounds for `(x₀e^{−μt}; Q)_∞` -/

/-- A ray `{ωr : r ≥ 0}` with `‖ω‖ = 1`, `ω ≠ 1` stays away from `1`. -/
lemma g3_ray {ω : ℂ} (hω : ‖ω‖ = 1) (h1 : ω ≠ 1) :
    ∃ c > 0, ∀ r : ℝ, 0 ≤ r → c ≤ ‖1 - ω * r‖ := by
  have hre := Complex.abs_re_le_norm ω
  have him := Complex.abs_im_le_norm ω
  rw [hω] at hre him
  have hn : ω.re * ω.re + ω.im * ω.im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, hω, one_pow]
  by_cases h0 : ω.im = 0
  · have hre1 : ω.re = -1 := by
      rw [h0, mul_zero, add_zero] at hn
      rcases mul_self_eq_one_iff.1 hn with h | h
      · exact absurd (Complex.ext (by simpa using h) (by simpa using h0)) h1
      · exact h
    refine ⟨1, one_pos, fun r hr ↦ ?_⟩
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hre1]
    rw [abs_of_nonneg (by linarith)]; linarith
  · refine ⟨|ω.im| / 2, by positivity, fun r hr ↦ ?_⟩
    rcases le_total (1 / 2) r with h | h
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, zero_sub,
        abs_neg, abs_mul, abs_of_nonneg hr]
      nlinarith [abs_nonneg ω.im]
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have : ω.re * r ≤ r := by nlinarith [le_abs_self ω.re]
      rw [abs_of_nonneg (show 0 ≤ 1 - ω.re * r by linarith)]
      linarith

variable {m : ℕ} {Q₀ x₀ : ℂ} {B : ℕ}

lemma g3_xt_mul_Qt_pow (x₀ Q₀ : ℂ) (μ : ℝ) (B : ℕ) (t : ℝ) (N : ℕ) :
    g3_xt x₀ μ t * g3_Qt Q₀ B t ^ N = g3_xt (x₀ * Q₀ ^ N) (μ + N * B) t := by
  simp only [g3_xt, g3_Qt, mul_pow, ← ofReal_pow, ← Real.exp_nat_mul]
  rw [show ((Real.exp (-((μ + N * B) * t)) : ℝ) : ℂ) =
      (Real.exp (-(μ * t)) : ℝ) * (Real.exp (N * -(B * t)) : ℝ) by
    rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring]
  ring

lemma g3_norm_xt (hx : ‖x₀‖ = 1) (μ t : ℝ) : ‖g3_xt x₀ μ t‖ = Real.exp (-(μ * t)) := by
  simp only [g3_xt, norm_mul, hx, one_mul, norm_real]
  exact Real.norm_of_nonneg (Real.exp_pos _).le

/-- Two-sided bounds for `‖(x₀e^{−μt}; Q₀e^{−Bt})_∞‖` with the main term
`−Re Li₂(x₀^m)/(m² B t)` (the lower one when `x₀^m ≠ 1` or `μ > 0`). -/
lemma g3_poch_bounds (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    (μ : ℝ) : ∃ K > 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖ ≤
        Real.exp (-(g3_Li2 (x₀ ^ m)).re / (m * (m * B * t)) + K / √t) ∧
      ((x₀ ^ m ≠ 1 ∨ 0 < μ) → Real.exp (-(g3_Li2 (x₀ ^ m)).re / (m * (m * B * t)) - K / √t) ≤
        ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set N : ℕ := if 0 < μ then 0 else ⌊-μ / B⌋₊ + 1 with hN
  have hμN : 0 < μ + N * B := by
    by_cases h : 0 < μ
    · simp [hN, h]
    · simp only [hN, h, ite_false]
      have := Nat.lt_floor_add_one (-μ / B)
      rw [div_lt_iff₀ hBR] at this
      push_cast; linarith
  set x₁ := x₀ * Q₀ ^ N
  have hx₁ : ‖x₁‖ = 1 := by rw [norm_mul, norm_pow, hx, hQ1, one_pow, one_mul]
  have hx₁m : x₁ ^ m = x₀ ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm N, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  set K₁ := 2 / √(μ + N * B) / rootGap m + 2 / (m * √(m * (μ + N * B))) +
    √(m * (μ + N * B)) * g3_Z / (m * (m * B))
  have hZ : 0 ≤ g3_Z := tsum_nonneg fun k ↦ by positivity
  have hK₁ : 0 ≤ K₁ := by have := rootGap_pos hm; positivity
  set U := (1 + Real.exp |μ|) ^ N
  have hU : 1 ≤ U := one_le_pow₀ (by linarith [Real.exp_pos |μ|])
  -- the finite part from below
  have hω : ∀ i : ℕ, x₀ ^ m ≠ 1 → x₀ * Q₀ ^ i ≠ 1 := fun i h h' ↦ h (by
    have := congrArg (· ^ m) h'
    simp only [one_pow] at this
    rwa [mul_pow, ← pow_mul, mul_comm i, pow_mul, hq.pow_eq_one, one_pow, mul_one] at this)
  have hray : ∀ i : ℕ, ∃ c > 0, x₀ ^ m ≠ 1 → ∀ r : ℝ, 0 ≤ r → c ≤ ‖1 - x₀ * Q₀ ^ i * r‖ :=
    fun i ↦ by
      by_cases h : x₀ ^ m = 1
      · exact ⟨1, one_pos, fun h' ↦ absurd h h'⟩
      · obtain ⟨c, hc, hc'⟩ := g3_ray (by rw [norm_mul, norm_pow, hx, hQ1]; simp) (hω i h)
        exact ⟨c, hc, fun _ ↦ hc'⟩
  choose c hc hc' using hray
  set cN := ∏ i ∈ range N, c i
  have hcN : 0 < cN := prod_pos fun i _ ↦ hc i
  have hlU : 0 ≤ Real.log U := Real.log_nonneg hU
  refine ⟨K₁ + Real.log U + |Real.log cN| + 1, by positivity, fun t ht ht1 ↦ ?_⟩
  have e : (K₁ + Real.log U + |Real.log cN| + 1) / √t =
      K₁ / √t + Real.log U / √t + (|Real.log cN| + 1) / √t := by ring
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hinv : 1 ≤ 1 / √t := by rw [le_div_iff₀ hst]; linarith
  set Q := g3_Qt Q₀ B t
  have hQn : ‖Q‖ < 1 := by rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by
    have : 0 < (B : ℝ) * t := by positivity
    linarith)
  have hsplit := qPochhammerInf_eq_qPochhammer_mul (g3_xt x₀ μ t) hQn N
  rw [g3_xt_mul_Qt_pow] at hsplit
  have hx1n : ‖g3_xt x₁ (μ + N * B) t‖ < 1 := by
    rw [g3_norm_xt hx₁]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  obtain ⟨-, hexp⟩ := g3_poch_eq_exp hx1n hQn
  have happ := g3_sigma_approx hm hq hx₁ hB hμN ht
  rw [hx₁m] at happ
  set σ := g3_σ (g3_xt x₁ (μ + N * B) t) Q
  set L := (g3_Li2 (x₀ ^ m)).re / (m * (m * B * t))
  have hre : |σ.re - L| ≤ K₁ / √t := by
    refine le_trans ?_ happ
    rw [show L = (g3_Li2 (x₀ ^ m) / (m * (m * B * t))).re by
      rw [show ((m : ℂ) * (m * B * t)) = ((m * (m * B * t) : ℝ) : ℂ) by push_cast; ring,
        div_ofReal_re], ← sub_re]
    exact Complex.abs_re_le_norm _
  have hnorm : ‖(g3_xt x₁ (μ + N * B) t; Q)_∞‖ = Real.exp (-σ.re) := by
    rw [hexp, Complex.norm_exp, neg_re]; rfl
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  rw [hsplit, norm_mul, hnorm]
  constructor
  · have hfin : ‖(g3_xt x₀ μ t; Q)_N‖ ≤ U := by
      refine g3_poch_norm_le (fun i ↦ ?_) N
      rw [g3_xt_mul_Qt_pow, g3_norm_xt (by rw [norm_mul, norm_pow, hx, hQ1]; simp)]
      apply Real.exp_le_exp.2
      have : (0 : ℝ) ≤ i * B * t := by positivity
      nlinarith [neg_abs_le μ, abs_nonneg μ]
    calc _ ≤ U * Real.exp (-σ.re) := by gcongr
      _ = Real.exp (Real.log U - σ.re) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : Real.log U ≤ Real.log U / √t := by
            rw [le_div_iff₀ hst]; nlinarith
          have : 0 ≤ (|Real.log cN| + 1) / √t := by positivity
          rw [e, neg_div]
          linarith
  · intro hcond
    have hfin : cN ≤ ‖(g3_xt x₀ μ t; Q)_N‖ := by
      by_cases hN0 : N = 0
      · simp [cN, hN0, qPochhammer]
      · have hx1 : x₀ ^ m ≠ 1 := by
          rcases hcond with h | h
          · exact h
          · exact absurd (by simp [hN, h]) hN0
        rw [qPochhammer, norm_prod]
        refine prod_le_prod₀ (fun i _ ↦ (hc i).le) fun i _ ↦ ?_
        have := hc' i hx1 (Real.exp (-(μ * t)) * Real.exp (-(B * t)) ^ i) (by positivity)
        convert this using 2
        simp only [g3_xt, Q, g3_Qt]; push_cast; ring
    calc _ ≤ cN * Real.exp (-σ.re) := by
          rw [show cN * Real.exp (-σ.re) = Real.exp (Real.log cN + -σ.re) by
            rw [Real.exp_add, Real.exp_log hcN]]
          apply Real.exp_le_exp.2
          have : -|Real.log cN| ≤ Real.log cN := neg_abs_le _
          have : |Real.log cN| ≤ |Real.log cN| / √t := by
            rw [le_div_iff₀ hst]; nlinarith [abs_nonneg (Real.log cN)]
          have : 0 ≤ Real.log U / √t := by positivity
          have : 1 ≤ 1 / √t := hinv
          have hL : L = (g3_Li2 (x₀ ^ m)).re / (m * (m * B * t)) := rfl
          have h4 : (|Real.log cN| + 1) / √t = |Real.log cN| / √t + 1 / √t := add_div _ _ _
          rw [e, neg_div]
          linarith
      _ ≤ _ := by gcongr

/-! ### Bounds for `j(x₀e^{−μt}, Q)` -/

lemma g3_xt_mul (a b : ℂ) (μ ν t : ℝ) : g3_xt a μ t * g3_xt b ν t = g3_xt (a * b) (μ + ν) t := by
  simp only [g3_xt]
  rw [show ((Real.exp (-((μ + ν) * t)) : ℝ) : ℂ) =
      (Real.exp (-(μ * t)) : ℝ) * (Real.exp (-(ν * t)) : ℝ) by
    rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring]
  ring

lemma g3_Qt_div_xt {x₀ : ℂ} (hx : x₀ ≠ 0) (Q₀ : ℂ) (B : ℕ) (μ t : ℝ) :
    g3_Qt Q₀ B t / g3_xt x₀ μ t = g3_xt (Q₀ / x₀) (B - μ) t := by
  simp only [g3_Qt, g3_xt]
  have h1 : ((Real.exp (-(μ * t)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [show ((Real.exp (-((B - μ) * t)) : ℝ) : ℂ) =
      (Real.exp (-(B * t)) : ℝ) / (Real.exp (-(μ * t)) : ℝ) by
    rw [← ofReal_div, ← Real.exp_sub]; congr 2; ring]
  field_simp

lemma g3_Qt_eq_xt (Q₀ : ℂ) (B : ℕ) (t : ℝ) : g3_Qt Q₀ B t = g3_xt Q₀ B t := rfl

/-- `R(w) = Re Li₂(w)`. -/
abbrev g3_R (w : ℂ) : ℝ := (g3_Li2 w).re

/-- Two-sided bounds for `‖j(x₀e^{−μt}, Q₀e^{−Bt})‖`, main term
`−(R(x₀^m) + R(x₀^{−m}) + R(1))/(m² B t)`; the lower one when `x₀^m ≠ 1`. -/
lemma g3_j_bounds (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    (μ : ℝ) : ∃ K > 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ ≤
        Real.exp (-(g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) + K / √t) ∧
      (x₀ ^ m ≠ 1 → Real.exp (-(g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) -
        K / √t) ≤ ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; norm_num)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨K1, hK1, h1⟩ := g3_poch_bounds hm hq hx hB μ
  obtain ⟨K2, hK2, h2⟩ := g3_poch_bounds (x₀ := Q₀ / x₀) hm hq
    (by rw [norm_div, hx, hQ1, div_one]) hB (B - μ)
  obtain ⟨K3, hK3, h3⟩ := g3_poch_bounds (x₀ := Q₀) hm hq hQ1 hB B
  have e2 : (Q₀ / x₀) ^ m = (x₀ ^ m)⁻¹ := by rw [div_pow, hq.pow_eq_one, one_div]
  rw [e2] at h2
  rw [hq.pow_eq_one] at h3
  refine ⟨K1 + K2 + K3, by positivity, fun t ht ht1 ↦ ?_⟩
  obtain ⟨u1, l1⟩ := h1 t ht ht1
  obtain ⟨u2, l2⟩ := h2 t ht ht1
  obtain ⟨u3, l3⟩ := h3 t ht ht1
  have hj : g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t) = (g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞ *
      (g3_xt (Q₀ / x₀) (B - μ) t; g3_Qt Q₀ B t)_∞ * (g3_xt Q₀ B t; g3_Qt Q₀ B t)_∞ := by
    rw [g3_j, g3_Qt_div_xt hx0, ← g3_Qt_eq_xt]
  have e : ∀ a b c d : ℝ, Real.exp (-(a + b + c) / d) =
      Real.exp (-a / d) * Real.exp (-b / d) * Real.exp (-c / d) := fun a b c d ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hj, norm_mul, norm_mul]
  constructor
  · calc _ ≤ Real.exp (-g3_R (x₀ ^ m) / (m * (m * B * t)) + K1 / √t) *
          Real.exp (-g3_R (x₀ ^ m)⁻¹ / (m * (m * B * t)) + K2 / √t) *
          Real.exp (-g3_R 1 / (m * (m * B * t)) + K3 / √t) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  · intro hne
    have hne' : (x₀ ^ m)⁻¹ ≠ 1 := fun h ↦ hne (by rw [← inv_inv (x₀ ^ m), h, inv_one])
    calc _ = Real.exp (-g3_R (x₀ ^ m) / (m * (m * B * t)) - K1 / √t) *
          Real.exp (-g3_R (x₀ ^ m)⁻¹ / (m * (m * B * t)) - K2 / √t) *
          Real.exp (-g3_R 1 / (m * (m * B * t)) - K3 / √t) := by
            simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          gcongr
          · exact l1 (Or.inl hne)
          · exact l2 (Or.inl hne')
          · exact l3 (Or.inr (by exact_mod_cast hB))

/-! ### The Appell–Lerch sum (4.7) -/

/-- If `Re w^m ≤ 0` then `‖1 − w‖ ≥ 2^{−m}`. -/
lemma g3_one_sub_lower {w : ℂ} (hre : (w ^ m).re ≤ 0) : 1 / 2 ^ m ≤ ‖1 - w‖ := by
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  rcases le_or_gt ‖w‖ 2 with h | h
  · have hg := mul_neg_geom_sum w m
    have h1 : 1 ≤ ‖1 - w ^ m‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [sub_re, one_re]; rw [abs_of_nonneg (by linarith)]; linarith
    have h3 : ‖∑ i ∈ range m, w ^ i‖ ≤ 2 ^ m := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ range m, ‖w ^ i‖ ≤ ∑ i ∈ range m, (2 : ℝ) ^ i :=
            sum_le_sum fun i _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h i
        _ ≤ 2 ^ m := by
            have := geom_sum_mul_add (1 : ℝ) m
            norm_num at this; linarith
    rw [← hg, norm_mul] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (1 - w)]
  · have : 1 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le w 1
      rw [norm_one, norm_sub_rev] at this; linarith
    exact le_trans (by rw [div_le_one (by positivity)]; exact h2m) this

lemma g3_exp_zpow (a : ℝ) (n : ℤ) : Real.exp a ^ n = Real.exp (n * a) := by
  rcases n with n | n
  · simp [Real.exp_nat_mul]
  · rw [zpow_negSucc, Int.cast_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf

/-- `Σ_{n∈ℤ} ρ^{|n|} = (1 + ρ)/(1 − ρ)`. -/
lemma g3_hasSum_abs {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℤ ↦ ρ ^ n.natAbs) ((1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹) := by
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa using hasSum_geometric_of_lt_one h0 h1
  · have := (hasSum_geometric_of_lt_one h0 h1).mul_left ρ
    refine this.congr_fun fun n ↦ ?_
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']

/-- `t(An + (B/2)n²) ≥ t|n| − (|A| + 1)²/(2B)` for `0 < t ≤ 1`. -/
lemma g3_gauss_le {A : ℤ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℤ) :
    -((A * n + B / 2 * n ^ 2) * t) ≤ -(t * n.natAbs) + (|(A : ℝ)| + 1) ^ 2 / (2 * B) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hn : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hn]
  have h1 : (A : ℝ) * n ≥ -(|(A : ℝ)| * |(n : ℝ)|) := by
    rw [← abs_mul]; exact neg_abs_le _
  have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
  have key : B / 2 * |(n : ℝ)| ^ 2 - (|(A : ℝ)| + 1) * |(n : ℝ)| + (|(A : ℝ)| + 1) ^ 2 / (2 * B)
      ≥ 0 := by
    have : B / 2 * |(n : ℝ)| ^ 2 - (|(A : ℝ)| + 1) * |(n : ℝ)| + (|(A : ℝ)| + 1) ^ 2 / (2 * B) =
        B / 2 * (|(n : ℝ)| - (|(A : ℝ)| + 1) / B) ^ 2 := by field_simp; ring
    rw [this]; positivity
  have hK : 0 ≤ (|(A : ℝ)| + 1) ^ 2 / (2 * B) := by positivity
  have hE : (A * n + B / 2 * n ^ 2) ≥ |(n : ℝ)| - (|(A : ℝ)| + 1) ^ 2 / (2 * B) := by
    rw [hsq]; nlinarith [abs_nonneg (n : ℝ)]
  nlinarith [abs_nonneg (n : ℝ)]

/-- `Q_h(t) = Q_{h,0} e^{−Bt/2}`. -/
def g3_Qht (Qh₀ : ℂ) (B : ℕ) (t : ℝ) : ℂ := g3_xt Qh₀ (B / 2) t

lemma g3_e_re_nonneg {s : ℝ} (hs : |s| ≤ 1 / 4) : 0 ≤ (g3_e s).re := by
  rw [g3_e, Complex.exp_ofReal_mul_I_re]
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [Real.pi_pos]

/-- `w_n = X^{−1} Q_h^{−1} Qⁿ` has `Re w_n^m ≤ 0`, so `‖1 − w_n‖ ≥ 2^{−m}`. -/
lemma g3_wn_lower {Qh₀ X₀ : ℂ} (hq : IsPrimitiveRoot Q₀ m) {s : ℝ} (hs : |s| ≤ 1 / 4)
    (hXs : X₀ ^ m = g3_e s) (hQhm : Qh₀ ^ m = -1) (A : ℤ) (B : ℕ) (t : ℝ) (n : ℤ) :
    1 / 2 ^ m ≤ ‖1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n‖ := by
  apply g3_one_sub_lower
  set a := Real.exp (-(A * t))
  set b := Real.exp (-(B / 2 * t))
  set c := Real.exp (-(B * t))
  have hw : (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n =
      X₀⁻¹ * Qh₀⁻¹ * Q₀ ^ n * ((a⁻¹ * b⁻¹ * c ^ n : ℝ) : ℂ) := by
    simp only [g3_Xt, g3_Qht, g3_xt, g3_Qt, a, b, c]
    push_cast
    rw [mul_inv, mul_inv, mul_zpow]; ring
  have hQn : (Q₀ ^ n) ^ m = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow]
  rw [hw, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, hXs, hQhm, hQn, ← ofReal_pow, ← g3_e_neg]
  have h0 : 0 ≤ (a⁻¹ * b⁻¹ * c ^ n) ^ m := by positivity
  have := g3_e_re_nonneg (s := -s) (by rwa [abs_neg])
  simp only [inv_neg, inv_one, mul_neg, mul_one, neg_mul, neg_re, re_mul_ofReal]
  nlinarith

/-- `|Σ_{n∈ℤ} (−X)ⁿ Q_h^{n²}/(1 − w_n)| ≤ C₀ e^{2/√t}` for `0 < t ≤ 1` (cf. (4.7), which has
`O(t^{−1/2})`). -/
lemma g3_ALsum_bound {Qh₀ X₀ : ℂ} (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    {s : ℝ} (hs : |s| ≤ 1 / 4) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1) (hQhm : Qh₀ ^ m = -1)
    (A : ℤ) (hB : 0 < B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖∑' n : ℤ, (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)‖ ≤
      2 ^ m * Real.exp ((|(A : ℝ)| + 1) ^ 2 / (2 * B)) * 4 * Real.exp (2 / √t) := by
  set K₀ := (|(A : ℝ)| + 1) ^ 2 / (2 * B)
  set ρ := Real.exp (-t)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hS := (g3_hasSum_abs hρ0 hρ1).mul_left (2 ^ m * Real.exp K₀)
  refine (tsum_of_norm_bounded hS fun n ↦ ?_).trans ?_
  · have hw := g3_wn_lower hq hs hXs hQhm A B t n
    have hwpos : 0 < ‖1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n‖ :=
      lt_of_lt_of_le (by positivity) hw
    have hnum : ‖(-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2)‖ =
        Real.exp ((n : ℝ) * -(A * t) + ((n ^ 2 : ℤ) : ℝ) * -(B / 2 * t)) := by
      rw [norm_mul, norm_zpow, norm_zpow, norm_neg,
        show ‖g3_Xt X₀ A t‖ = _ from g3_norm_xt hX (A : ℝ) t,
        show ‖g3_Qht Qh₀ B t‖ = _ from g3_norm_xt hQh ((B : ℝ) / 2) t,
        g3_exp_zpow, g3_exp_zpow, ← Real.exp_add]
    rw [norm_div, hnum, div_le_iff₀ hwpos]
    have hg := g3_gauss_le (A := A) hB ht ht1 n
    have h1 : Real.exp ((n : ℝ) * -(A * t) + ((n ^ 2 : ℤ) : ℝ) * -(B / 2 * t)) ≤
        Real.exp K₀ * ρ ^ n.natAbs := by
      rw [show ρ ^ n.natAbs = Real.exp (n.natAbs * -t) by rw [Real.exp_nat_mul], ← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      linarith
    calc _ ≤ Real.exp K₀ * ρ ^ n.natAbs := h1
      _ = 2 ^ m * Real.exp K₀ * ρ ^ n.natAbs * (1 / 2 ^ m) := by field_simp
      _ ≤ _ := by gcongr
  · have h2 : (1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹ ≤ 2 * (1 + 1 / t) := by
      have := one_div_one_sub_exp_neg_le ht
      rw [one_div] at this
      have : 0 < (1 - ρ)⁻¹ := inv_pos.2 (by linarith)
      nlinarith
    have h3 : 1 / t ≤ Real.exp (2 / √t) := by
      rw [← Real.exp_log (by positivity : 0 < 1 / t)]
      apply Real.exp_le_exp.2
      calc Real.log (1 / t) ≤ Real.log (1 + 1 / t) :=
            Real.log_le_log (by positivity) (by linarith)
        _ ≤ 2 * √(1 / t) := g3_log_one_add_le (by positivity)
        _ = 2 / √t := by rw [Real.sqrt_div' _ ht.le, Real.sqrt_one]; ring
    have h4 : 2 * (1 + 1 / t) ≤ 4 * Real.exp (2 / √t) := by
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
      linarith
    have : 0 ≤ 2 ^ m * Real.exp K₀ := by positivity
    calc _ ≤ 2 ^ m * Real.exp K₀ * (2 * (1 + 1 / t)) := by gcongr
      _ ≤ _ := by rw [mul_assoc _ 4]; gcongr

/-! ### The decay (4.5) -/

lemma g3_R_values {s : ℝ} (hs : |s| ≤ 1 / 2) :
    g3_R (g3_e s) = π ^ 2 * (s ^ 2 - |s| + 1 / 6) ∧
    g3_R (g3_e s)⁻¹ = π ^ 2 * (s ^ 2 - |s| + 1 / 6) ∧
    g3_R 1 = π ^ 2 * (1 / 6) ∧
    g3_R (-g3_e s) = π ^ 2 * (s ^ 2 - 1 / 12) ∧
    g3_R (-g3_e s)⁻¹ = π ^ 2 * (s ^ 2 - 1 / 12) := by
  have hs' : |-s| ≤ 1 / 2 := by rwa [abs_neg]
  have h0 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  obtain ⟨a1, a2⟩ := g3_reLi2 hs
  obtain ⟨b1, b2⟩ := g3_reLi2 hs'
  obtain ⟨c1, -⟩ := g3_reLi2 h0
  simp only [neg_sq, abs_neg] at b1 b2
  have he0 : g3_e 0 = 1 := by simp [g3_e]
  refine ⟨a1, ?_, ?_, a2, ?_⟩
  · rw [← g3_e_neg]; exact b1
  · rw [← he0]; exact c1.trans (by norm_num)
  · rw [inv_neg, ← g3_e_neg]; exact b2

/-- **The decay (4.5)**, in the normalized variables: for `‖X₀‖ = 1`, `X₀^m = e(s)` with
`|s| < 1/6`, `Q₀` a primitive `m`-th root of unity and `Q_{h,0}^m = −1`, `‖Q_{h,0}‖ = 1`,
`‖AL‖ ≤ C exp(−(2π²/(m²Bt))(1/6 − |s|) + K/√t)` for `0 < t ≤ 1`. -/
theorem g3_AL_decay {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    {s : ℝ} (hs : |s| < 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1) (hQhm : Qh₀ ^ m = -1)
    (A : ℤ) (hB : 0 < B) : ∃ C > 0, ∃ K > 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)‖ ≤
        C * Real.exp (-(2 * π ^ 2 / (m ^ 2 * B * t)) * (1 / 6 - |s|) + K / √t) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hXQ : ‖X₀ * Qh₀‖ = 1 := by rw [norm_mul, hX, hQh, one_mul]
  obtain ⟨K1, hK1, h1⟩ := g3_j_bounds hm hq hX hB (A : ℝ)
  obtain ⟨K2, hK2, h2⟩ := g3_poch_bounds (x₀ := Q₀) hm hq hQ1 hB B
  obtain ⟨K3, hK3, h3⟩ := g3_j_bounds (x₀ := X₀ * Qh₀) hm hq hXQ hB (A + B / 2)
  have hXQm : (X₀ * Qh₀) ^ m = -g3_e s := by rw [mul_pow, hXs, hQhm, mul_neg_one]
  have hne : (X₀ * Qh₀) ^ m ≠ 1 := by
    rw [hXQm]; intro h
    have := g3_e_re_nonneg (s := s) (by linarith [abs_nonneg s])
    have h' : (-g3_e s).re = 1 := by rw [h]; simp
    rw [neg_re] at h'; linarith
  rw [hXs] at h1
  rw [hq.pow_eq_one] at h2
  rw [hXQm] at h3
  obtain ⟨r1, r2, r3, r4, r5⟩ := g3_R_values (s := s) (by linarith)
  set K₀ := (|(A : ℝ)| + 1) ^ 2 / (2 * B)
  refine ⟨Real.exp (3 * |(A : ℝ)|) * (2 ^ m * Real.exp K₀ * 4), by positivity,
    K1 + K2 + K3 + 2, by positivity, fun t ht ht1 ↦ ?_⟩
  have u1 := (h1 t ht ht1).1
  have l2 := (h2 t ht ht1).2 (Or.inr (by exact_mod_cast hB))
  have l3 := (h3 t ht ht1).2 (by rw [← hXQm]; exact hne)
  have hS := g3_ALsum_bound hq hX (by linarith [abs_nonneg s]) hXs hQh hQhm A hB ht ht1
  rw [r1, r2, r3] at u1
  rw [show (g3_Li2 1).re = π ^ 2 * (1 / 6) from r3] at l2
  rw [r4, r5, r3] at l3
  set D := (m : ℝ) * (m * B * t)
  have hXn : Real.exp (-(3 * |(A : ℝ)|)) ≤ ‖g3_Xt X₀ A t‖ ^ 3 := by
    rw [show ‖g3_Xt X₀ A t‖ = _ from g3_norm_xt hX (A : ℝ) t, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    have h1 : (A : ℝ) * t ≤ |(A : ℝ)| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.le
    have h2 : |(A : ℝ)| * t ≤ |(A : ℝ)| := by nlinarith [abs_nonneg (A : ℝ)]
    linarith
  have hXQh : g3_Xt X₀ A t * g3_Qht Qh₀ B t = g3_xt (X₀ * Qh₀) (A + B / 2) t := g3_xt_mul _ _ _ _ _
  rw [g3_AL, hXQh, norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
  rw [← g3_Qt_eq_xt] at l2
  set S := ‖∑' n : ℤ, (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)‖
  set E1 := Real.exp (-(π ^ 2 * (s ^ 2 - |s| + 1 / 6) + π ^ 2 * (s ^ 2 - |s| + 1 / 6) +
    π ^ 2 * (1 / 6)) / D + K1 / √t)
  set E2 := Real.exp (-(π ^ 2 * (1 / 6)) / D - K2 / √t)
  set E3 := Real.exp (-(π ^ 2 * (s ^ 2 - 1 / 12) + π ^ 2 * (s ^ 2 - 1 / 12) +
    π ^ 2 * (1 / 6)) / D - K3 / √t)
  set c := 2 ^ m * Real.exp K₀ * 4
  have hden : Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3 ≤
      ‖g3_Xt X₀ A t‖ ^ 3 * ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ *
        ‖g3_j (g3_xt (X₀ * Qh₀) (A + B / 2) t) (g3_Qt Q₀ B t)‖ := by
    gcongr
  have hdpos : 0 < Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3 := by positivity
  have u1' : ‖g3_j (g3_Xt X₀ A t) (g3_Qt Q₀ B t)‖ ≤ E1 := u1
  calc _ ≤ E1 / (Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3) * (c * Real.exp (2 / √t)) :=
        mul_le_mul (div_le_div₀ (by positivity) u1' hdpos hden) hS (norm_nonneg _)
          (by positivity)
    _ = _ := by
        have key : ∀ x y z w u : ℝ, Real.exp x / (Real.exp y * Real.exp z * Real.exp w) *
            (c * Real.exp u) = c * Real.exp (x - y - z - w + u) := by
          intros; simp only [Real.exp_add, Real.exp_sub]; field_simp
        simp only [E1, E2, E3]
        rw [key, show Real.exp (3 * |(A : ℝ)|) * c *
            Real.exp (-(2 * π ^ 2 / (m ^ 2 * B * t)) * (1 / 6 - |s|) + (K1 + K2 + K3 + 2) / √t) =
          c * Real.exp (3 * |(A : ℝ)| +
            (-(2 * π ^ 2 / (m ^ 2 * B * t)) * (1 / 6 - |s|) + (K1 + K2 + K3 + 2) / √t)) by
          rw [mul_comm (Real.exp _) c, mul_assoc, ← Real.exp_add]]
        congr 2
        have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
        simp only [D]
        field_simp
        ring

/-- In particular `AL → 0` as `t → 0⁺`. -/
theorem g3_AL_tendsto {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    {s : ℝ} (hs : |s| < 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1) (hQhm : Qh₀ ^ m = -1)
    (A : ℤ) (hB : 0 < B) :
    Tendsto (fun t ↦ g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, K, hK, h⟩ := g3_AL_decay hm hq hX hs hXs hQh hQhm A hB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set a := 2 * π ^ 2 / (m ^ 2 * B) * (1 / 6 - |s|)
  have ha : 0 < a := by
    have : 0 < 1 / 6 - |s| := by linarith
    positivity
  have hlim := (tendsto_one_div_pow_mul_exp_neg_div 0 (half_pos ha)).const_mul C
  simp only [pow_zero, one_mul, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  have hδ : 0 < min 1 ((a / 2 / K) ^ 2) := by positivity
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Set.Ioi 0)) (Iio_mem_nhds hδ)]
    with t ht ht'
  have ht0 : 0 < t := ht
  have ht1 : t ≤ 1 := (le_of_lt ht').trans (min_le_left _ _)
  refine (h t ht0 ht1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hts : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hsmall : √t ≤ a / 2 / K := by
    rw [show a / 2 / K = √((a / 2 / K) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt ((le_of_lt ht').trans (min_le_right _ _))
  have e1 : -(2 * π ^ 2 / (m ^ 2 * B * t)) * (1 / 6 - |s|) = -(a / t) := by
    simp only [a]; field_simp
  rw [e1]
  have : K / √t ≤ a / 2 / t := by
    rw [div_le_div_iff₀ hst ht0]
    rw [le_div_iff₀ hK] at hsmall
    have h1 := mul_le_mul_of_nonneg_right hsmall hst.le
    have h2 : K * t = √t * K * √t := by nth_rewrite 1 [← hts]; ring
    linarith
  have : a / 2 / t = a / t / 2 := by ring
  linarith

end MockTheta.G3
