module

public import MockTheta.N74BP165
public import QSeries.Analytic.TwoSidedGeom
import Mathlib.Tactic

/-!
# v171 Lemma P165 (c), and the whole lemma

By (a) and (b), `|τ_{m,n}| ≤ (C/t²)·e^{π²/(6N²t)}·g(m)g(n)` with `g(m) = e^{−(mt−u°)²/(2t)}`.
For `|mt − u°| > ε`: `(mt − u°)² ≥ ε² + 2ε(|mt − u°| − ε)`, so
`g(m) ≤ e^{−ε²/(2t)}(e^{−ε|m − v₊|} + e^{−ε|m − v₋|})`, `v_± = (u° ± ε)/t`, and the two-sided
geometric sums give `Σ_{|mt−u°|>ε} g(m) ≤ (8e/ε)e^{−ε²/(2t)}`; and `Σ_m g(m) ≤ 4e^{3/2}/t`
(from `x²/(2t) ≥ |x| − t/2`).
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `Σ_n e^{−a|n − v|} ≤ 2e^a(1 + 1/a)`. -/
lemma n74_b_two_sided {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-(a * |(n : ℝ) - v|))) ∧
      ∑' n : ℕ, Real.exp (-(a * |(n : ℝ) - v|)) ≤ 2 * Real.exp a * (1 + 1 / a) := by
  obtain ⟨hs, hle⟩ := tsum_exp_neg_abs_sub_le ha v
  refine ⟨hs, hle.trans ?_⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (n74_b_inv_one_sub_exp ha) (by positivity)

/-- The tail of the Gaussian: for `|mt − u| > ε`,
`g(m) ≤ e^{−ε²/(2t)}(e^{−ε|m−v₊|} + e^{−ε|m−v₋|})`. -/
lemma n74_b_gauss_tail {t ε u x : ℝ} (ht : 0 < t) (hε : 0 < ε) (hx : ε < |x * t - u|) :
    Real.exp (-((x * t - u) ^ 2 / (2 * t))) ≤ Real.exp (-(ε ^ 2 / (2 * t))) *
      (Real.exp (-(ε * |x - (u + ε) / t|)) + Real.exp (-(ε * |x - (u - ε) / t|))) := by
  rcases lt_abs.1 hx with h | h
  · have e : |x - (u + ε) / t| = (x * t - u - ε) / t := by
      have h0 : 0 ≤ x * t - u - ε := by linarith
      rw [show x - (u + ε) / t = (x * t - u - ε) / t by field_simp; ring]
      exact abs_of_nonneg (div_nonneg h0 ht.le)
    have hle : Real.exp (-((x * t - u) ^ 2 / (2 * t))) ≤
        Real.exp (-(ε ^ 2 / (2 * t))) * Real.exp (-(ε * |x - (u + ε) / t|)) := by
      rw [← Real.exp_add, Real.exp_le_exp, e]
      rw [show -(ε ^ 2 / (2 * t)) + -(ε * ((x * t - u - ε) / t)) =
        -((ε ^ 2 + 2 * ε * (x * t - u - ε)) / (2 * t)) by field_simp; ring]
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have := Real.exp_pos (-(ε * |x - (u - ε) / t|))
    have := Real.exp_pos (-(ε ^ 2 / (2 * t)))
    nlinarith
  · have e : |x - (u - ε) / t| = (u - ε - x * t) / t := by
      have h0 : 0 ≤ u - ε - x * t := by linarith
      rw [show x - (u - ε) / t = -((u - ε - x * t) / t) by field_simp; ring, abs_neg]
      exact abs_of_nonneg (div_nonneg h0 ht.le)
    have hle : Real.exp (-((x * t - u) ^ 2 / (2 * t))) ≤
        Real.exp (-(ε ^ 2 / (2 * t))) * Real.exp (-(ε * |x - (u - ε) / t|)) := by
      rw [← Real.exp_add, Real.exp_le_exp, e]
      rw [show -(ε ^ 2 / (2 * t)) + -(ε * ((u - ε - x * t) / t)) =
        -((ε ^ 2 + 2 * ε * (u - ε - x * t)) / (2 * t)) by field_simp; ring]
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have := Real.exp_pos (-(ε * |x - (u + ε) / t|))
    have := Real.exp_pos (-(ε ^ 2 / (2 * t)))
    nlinarith

/-- `g(m) ≤ e^{1/2}e^{−t|m − u/t|}` for `t ≤ 1`. -/
lemma n74_b_gauss_all {t u x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-((x * t - u) ^ 2 / (2 * t))) ≤ Real.exp (1 / 2) * Real.exp (-(t * |x - u / t|)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : t * |x - u / t| = |x * t - u| := by
    rw [show x * t - u = t * (x - u / t) by field_simp, abs_mul, abs_of_pos ht]
  rw [e]
  have h1 : 2 * t * |x * t - u| - t ^ 2 ≤ (x * t - u) ^ 2 := by
    nlinarith [sq_abs (x * t - u), sq_nonneg (|x * t - u| - t)]
  have h2 : |x * t - u| - t / 2 ≤ (x * t - u) ^ 2 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- The one-variable sums. -/
lemma n74_b_g_sums {t ε u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Summable (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) ∧
    ∑' m : ℕ, Real.exp (-((m * t - u) ^ 2 / (2 * t))) ≤ 4 * Real.exp (3 / 2) / t ∧
    Summable (fun m : ℕ ↦ {m : ℕ | ε < |m * t - u|}.indicator
      (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) m) ∧
    ∑' m : ℕ, {m : ℕ | ε < |m * t - u|}.indicator
      (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) m ≤
      8 * Real.exp 1 / ε * Real.exp (-(ε ^ 2 / (2 * t))) := by
  obtain ⟨sA, hA⟩ := n74_b_two_sided ht (u / t)
  obtain ⟨sP, hP⟩ := n74_b_two_sided hε ((u + ε) / t)
  obtain ⟨sQ, hQ⟩ := n74_b_two_sided hε ((u - ε) / t)
  have hg0 : ∀ m : ℕ, 0 ≤ Real.exp (-((m * t - u) ^ 2 / (2 * t))) := fun _ ↦ (Real.exp_pos _).le
  have hgle : ∀ m : ℕ, Real.exp (-((m * t - u) ^ 2 / (2 * t))) ≤
      Real.exp (1 / 2) * Real.exp (-(t * |(m : ℝ) - u / t|)) := fun m ↦ n74_b_gauss_all ht ht1
  have sg : Summable (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) :=
    Summable.of_nonneg_of_le hg0 hgle (sA.mul_left _)
  have hi0 : ∀ m : ℕ, 0 ≤ {m : ℕ | ε < |m * t - u|}.indicator
      (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) m :=
    fun m ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) m
  have hile : ∀ m : ℕ, {m : ℕ | ε < |m * t - u|}.indicator
      (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) m ≤
      Real.exp (-(ε ^ 2 / (2 * t))) * (Real.exp (-(ε * |(m : ℝ) - (u + ε) / t|)) +
        Real.exp (-(ε * |(m : ℝ) - (u - ε) / t|))) := by
    intro m
    by_cases hm : ε < |m * t - u|
    · rw [Set.indicator_of_mem (by exact hm)]; exact n74_b_gauss_tail ht hε hm
    · rw [Set.indicator_of_notMem (by exact hm)]; positivity
  have sB : Summable (fun m : ℕ ↦ Real.exp (-(ε ^ 2 / (2 * t))) *
      (Real.exp (-(ε * |(m : ℝ) - (u + ε) / t|)) + Real.exp (-(ε * |(m : ℝ) - (u - ε) / t|)))) :=
    (sP.add sQ).mul_left _
  have si : Summable (fun m : ℕ ↦ {m : ℕ | ε < |m * t - u|}.indicator
      (fun m : ℕ ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))) m) :=
    Summable.of_nonneg_of_le hi0 hile sB
  refine ⟨sg, ?_, si, ?_⟩
  · refine (sg.tsum_le_tsum hgle (sA.mul_left _)).trans ?_
    rw [tsum_mul_left]
    have h1 : 2 * Real.exp t * (1 + 1 / t) ≤ 4 * Real.exp 1 / t := by
      have : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
      have : 1 + 1 / t ≤ 2 / t := by
        rw [show (2 : ℝ) / t = 1 / t + 1 / t by ring]
        have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
        linarith
      calc 2 * Real.exp t * (1 + 1 / t) ≤ 2 * Real.exp 1 * (2 / t) := by gcongr
        _ = 4 * Real.exp 1 / t := by ring
    calc Real.exp (1 / 2) * ∑' m : ℕ, Real.exp (-(t * |(m : ℝ) - u / t|))
        ≤ Real.exp (1 / 2) * (4 * Real.exp 1 / t) :=
          mul_le_mul_of_nonneg_left (hA.trans h1) (Real.exp_pos _).le
      _ = 4 * Real.exp (3 / 2) / t := by
          rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.exp_add]; ring
  · refine (si.tsum_le_tsum hile sB).trans ?_
    rw [tsum_mul_left, Summable.tsum_add sP sQ]
    have h2 : 2 * Real.exp ε * (1 + 1 / ε) ≤ 4 * Real.exp 1 / ε := by
      have : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.2 hε1
      have : 1 + 1 / ε ≤ 2 / ε := by
        rw [show (2 : ℝ) / ε = 1 / ε + 1 / ε by ring]
        have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
        linarith
      calc 2 * Real.exp ε * (1 + 1 / ε) ≤ 2 * Real.exp 1 * (2 / ε) := by gcongr
        _ = 4 * Real.exp 1 / ε := by ring
    have := add_le_add (hP.trans h2) (hQ.trans h2)
    have hE := (Real.exp_pos (-(ε ^ 2 / (2 * t)))).le
    calc Real.exp (-(ε ^ 2 / (2 * t))) * (∑' m : ℕ, Real.exp (-(ε * |(m : ℝ) - (u + ε) / t|)) +
          ∑' m : ℕ, Real.exp (-(ε * |(m : ℝ) - (u - ε) / t|))) ≤
          Real.exp (-(ε ^ 2 / (2 * t))) * (4 * Real.exp 1 / ε + 4 * Real.exp 1 / ε) :=
        mul_le_mul_of_nonneg_left this hE
      _ = 8 * Real.exp 1 / ε * Real.exp (-(ε ^ 2 / (2 * t))) := by ring

lemma n74_b_prod_sum {f g : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m) (hg0 : ∀ m, 0 ≤ g m) (hf : Summable f)
    (hg : Summable g) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) ∧
      ∑' p : ℕ × ℕ, f p.1 * g p.2 = (∑' m, f m) * ∑' n, g n := by
  have hf' : Summable fun x ↦ ‖f x‖ := by simpa only [Real.norm_eq_abs] using hf.abs
  have hg' : Summable fun x ↦ ‖g x‖ := by simpa only [Real.norm_eq_abs] using hg.abs
  exact ⟨summable_mul_of_summable_norm hf' hg', (tsum_mul_tsum_of_summable_norm hf' hg').symm⟩

/-- Lemma P165 (c): the terms with `|mt − u°| > ε` or `|nt − u°| > ε` add up to at most
`(C/(εt³))·e^{(π²/(6N²) − ε²/2)/t}`. -/
lemma n74_b_P165c {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hev : Even N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p : ℕ × ℕ ↦ {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨
        ε < |p.2 * t - n74_b_uo N|}.indicator (fun p ↦ ‖n74_b_tau ζ t p.1 p.2‖) p) ∧
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨ ε < |p.2 * t - n74_b_uo N|}.indicator
        (fun p ↦ ‖n74_b_tau ζ t p.1 p.2‖) p ≤
        C / (ε * t ^ 3) * Real.exp ((π ^ 2 / (6 * (N : ℝ) ^ 2) - ε ^ 2 / 2) / t) := by
  obtain ⟨C, hC, ha⟩ := n74_b_P165a hN hev hζ
  have hb := (n74_b_P165b hN).1
  refine ⟨C * (64 * Real.exp 1 * Real.exp (3 / 2)), by positivity, fun ε hε hε1 t ht ht1 ↦ ?_⟩
  set u := n74_b_uo N
  set μ := π ^ 2 / (6 * (N : ℝ) ^ 2)
  set g : ℕ → ℝ := fun m ↦ Real.exp (-((m * t - u) ^ 2 / (2 * t)))
  set gi : ℕ → ℝ := {m : ℕ | ε < |m * t - u|}.indicator g
  obtain ⟨sg, hgs, si, his⟩ := n74_b_g_sums (u := u) ht ht1 hε hε1
  have hg0 : ∀ m, 0 ≤ g m := fun _ ↦ (Real.exp_pos _).le
  have hgi0 : ∀ m, 0 ≤ gi m := fun m ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) m
  set K := C / t ^ 2 * Real.exp (μ / t)
  have hK : 0 ≤ K := by positivity
  -- pointwise bound
  have hpt : ∀ m n : ℕ, ‖n74_b_tau ζ t m n‖ ≤ K * (g m * g n) := by
    intro m n
    refine (ha t ht ht1 m n).2.trans ?_
    simp only [K, g, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := hb (m * t) (n * t) (by positivity) (by positivity)
    rw [div_le_iff₀ ht]
    have e : (μ / t + (-((m * t - u) ^ 2 / (2 * t)) + -((n * t - u) ^ 2 / (2 * t)))) * t =
        μ - ((m * t - u) ^ 2 + (n * t - u) ^ 2) / 2 := by field_simp; ring
    rw [e]; exact this
  obtain ⟨s1, e1⟩ := n74_b_prod_sum hgi0 hg0 si sg
  obtain ⟨s2, e2⟩ := n74_b_prod_sum hg0 hgi0 sg si
  set F : ℕ × ℕ → ℝ := {p : ℕ × ℕ | ε < |p.1 * t - u| ∨ ε < |p.2 * t - u|}.indicator
    (fun p ↦ ‖n74_b_tau ζ t p.1 p.2‖)
  have hF0 : ∀ p, 0 ≤ F p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
  have hFle : ∀ p : ℕ × ℕ, F p ≤ K * (gi p.1 * g p.2) + K * (g p.1 * gi p.2) := by
    intro p
    have h1 : 0 ≤ K * (gi p.1 * g p.2) := mul_nonneg hK (mul_nonneg (hgi0 _) (hg0 _))
    have h2 : 0 ≤ K * (g p.1 * gi p.2) := mul_nonneg hK (mul_nonneg (hg0 _) (hgi0 _))
    by_cases hp : ε < |p.1 * t - u| ∨ ε < |p.2 * t - u|
    · simp only [F, Set.indicator_of_mem (show p ∈ {p : ℕ × ℕ | ε < |p.1 * t - u| ∨
        ε < |p.2 * t - u|} from hp)]
      rcases hp with hp | hp
      · have : gi p.1 = g p.1 := Set.indicator_of_mem (show p.1 ∈ {m : ℕ | ε < |m * t - u|}
          from hp) g
        rw [this]; linarith [hpt p.1 p.2]
      · have : gi p.2 = g p.2 := Set.indicator_of_mem (show p.2 ∈ {m : ℕ | ε < |m * t - u|}
          from hp) g
        rw [this]; linarith [hpt p.1 p.2]
    · simp only [F, Set.indicator_of_notMem (show p ∉ {p : ℕ × ℕ | ε < |p.1 * t - u| ∨
        ε < |p.2 * t - u|} from hp)]
      linarith
  have sB : Summable (fun p : ℕ × ℕ ↦ K * (gi p.1 * g p.2) + K * (g p.1 * gi p.2)) :=
    (s1.mul_left K).add (s2.mul_left K)
  have sF : Summable F := Summable.of_nonneg_of_le hF0 hFle sB
  refine ⟨sF, (sF.tsum_le_tsum hFle sB).trans ?_⟩
  rw [Summable.tsum_add (s1.mul_left K) (s2.mul_left K), tsum_mul_left, tsum_mul_left, e1, e2]
  have hP : (∑' m, gi m) * ∑' n, g n ≤
      8 * Real.exp 1 / ε * Real.exp (-(ε ^ 2 / (2 * t))) * (4 * Real.exp (3 / 2) / t) :=
    mul_le_mul his hgs (tsum_nonneg hg0) (by positivity)
  have hP' : (∑' m, g m) * ∑' n, gi n ≤
      8 * Real.exp 1 / ε * Real.exp (-(ε ^ 2 / (2 * t))) * (4 * Real.exp (3 / 2) / t) := by
    rw [mul_comm]; exact hP
  calc K * ((∑' m, gi m) * ∑' n, g n) + K * ((∑' m, g m) * ∑' n, gi n)
      ≤ K * (8 * Real.exp 1 / ε * Real.exp (-(ε ^ 2 / (2 * t))) * (4 * Real.exp (3 / 2) / t)) +
        K * (8 * Real.exp 1 / ε * Real.exp (-(ε ^ 2 / (2 * t))) * (4 * Real.exp (3 / 2) / t)) :=
        add_le_add (mul_le_mul_of_nonneg_left hP hK) (mul_le_mul_of_nonneg_left hP' hK)
    _ = C * (64 * Real.exp 1 * Real.exp (3 / 2)) / (ε * t ^ 3) *
        Real.exp ((μ - ε ^ 2 / 2) / t) := by
        have : Real.exp ((μ - ε ^ 2 / 2) / t) =
            Real.exp (μ / t) * Real.exp (-(ε ^ 2 / (2 * t))) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
        rw [this]; simp only [K]; field_simp; ring

/-- **v171 Lemma P165.** At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N`:
(a) `C⁻¹t²e^{H_N(mt,nt)/t} ≤ |τ_{m,n}| ≤ (C/t²)e^{H_N(mt,nt)/t}`;
(b) `H_N(u, v) ≤ π²/(6N²) − ½((u − u°)² + (v − u°)²)`, with equality at `u = v = u°`;
(c) for `0 < ε ≤ 1` the terms with `|mt − u°| > ε` or `|nt − u°| > ε` add up to at most
`(C/(εt³))·e^{(π²/(6N²) − ε²/2)/t}`.

Scope: `0 < t ≤ 1`; `u, v ≥ 0` in (b); the constant `C` of (a) plays the part of `e^{2C_N}`;
`τ = n74_b_tau`, `H_N = n74_b_HN N`, `u° = n74_b_uo N`; (c) also states the summability.
[formalises: v171 Lemma P165] -/
theorem n74_b_lemmaP165 {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hev : Even N)
    (hζ : IsPrimitiveRoot ζ N) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m n : ℕ,
      C⁻¹ * t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t) ≤ ‖n74_b_tau ζ t m n‖ ∧
      ‖n74_b_tau ζ t m n‖ ≤ C / t ^ 2 * Real.exp (n74_b_HN N (m * t) (n * t) / t)) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → n74_b_HN N u v ≤
      π ^ 2 / (6 * (N : ℝ) ^ 2) - ((u - n74_b_uo N) ^ 2 + (v - n74_b_uo N) ^ 2) / 2) ∧
    n74_b_HN N (n74_b_uo N) (n74_b_uo N) = π ^ 2 / (6 * (N : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p : ℕ × ℕ ↦ {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨
        ε < |p.2 * t - n74_b_uo N|}.indicator (fun p ↦ ‖n74_b_tau ζ t p.1 p.2‖) p) ∧
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | ε < |p.1 * t - n74_b_uo N| ∨ ε < |p.2 * t - n74_b_uo N|}.indicator
        (fun p ↦ ‖n74_b_tau ζ t p.1 p.2‖) p ≤
        C / (ε * t ^ 3) * Real.exp ((π ^ 2 / (6 * (N : ℝ) ^ 2) - ε ^ 2 / 2) / t)) :=
  ⟨n74_b_P165a hN hev hζ, (n74_b_P165b hN).1, (n74_b_P165b hN).2, n74_b_P165c hN hev hζ⟩

end MockTheta.N74
