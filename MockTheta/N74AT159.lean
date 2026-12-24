module

public import MockTheta.N74AT158
public import MockTheta.N57BP161
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v167 Theorem 159: `f₀` and `f₁` at `q = −1`

At `q = −e^{−t}` (`ζ = −1`, `N = 2`) the terms are real (`n74_a_T_neg_one`), `E` is the sum of
the even terms `a_{2p} > 0`, `Λ₀ = 1 − x²/(1 − x) < 0` and `Λ₂ = x + x³/(1 − x) = −φΛ₀` with
`x² = 1/φ`. Theorem 161 of v168 (`n74_a_T161`) gives `f₀/E → Λ₀` and `f₁/f₀ → −φ`; the lower
bound `E ≥ a_{2p} ≥ c·t^{1/2}e^{π²/(60t)}` is Lemma P161 (b) at `2pt` next to `u*`, and the upper
bound `Σ a_n ≤ (13/t²)e^{π²/(60t)}` comes from Lemma P160 (c).
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57

/-- At `ζ = −1` the terms are real: `T_n(2k) = n57b_T t k n`. -/
lemma n74_a_T_neg_one (t : ℝ) (k : ℤ) (n : ℕ) : n74_a_T (-1) t k n = ((n57b_T t k n : ℝ) : ℂ) := by
  have hq : (-1 : ℂ) * cexp (-(t : ℂ)) = ((-Real.exp (-t) : ℝ) : ℂ) := by push_cast; ring
  unfold n74_a_T n57b_T n57b_poch n57b_q
  rw [hq, n55d_negPoch_eq]
  push_cast
  rfl

lemma n74_a_Phi_neg_one (t : ℝ) (k : ℤ) :
    n74_a_Phi (-1) t k = ((∑' n, n57b_T t k n : ℝ) : ℂ) := by
  unfold n74_a_Phi
  simp_rw [n74_a_T_neg_one]
  exact (Complex.ofReal_tsum _).symm

lemma n74_a_E_neg_one {t : ℝ} (ht : 0 < t) :
    n74_a_E 1 (-1) t = ((∑' b : ℕ, n57b_a t (2 * b) : ℝ) : ℂ) := by
  unfold n74_a_E
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun b ↦ ?_
  rw [n74_a_T_neg_one, mul_one, n57b_T_zero ht, pow_mul]
  simp

lemma n74_a_x_one_sq : n74_a_x 1 ^ 2 = Real.goldenRatio⁻¹ := by
  unfold n74_a_x n57c_uN
  rw [← Real.exp_nat_mul]
  have e : ((2 : ℕ) : ℝ) * -(Real.log Real.goldenRatio / ((2 * 1 : ℕ) : ℝ)) =
      -Real.log Real.goldenRatio := by push_cast; ring
  rw [e, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]

lemma n74_a_Lam_neg_one_zero :
    n74_a_Lam 1 (-1) 0 = ((1 - n74_a_x 1 ^ 2 / (1 - n74_a_x 1) : ℝ) : ℂ) := by
  simp [n74_a_Lam, Finset.sum_range_succ, qPochhammer]; ring

lemma n74_a_Lam_neg_one_one :
    n74_a_Lam 1 (-1) 1 = ((n74_a_x 1 + n74_a_x 1 ^ 3 / (1 - n74_a_x 1) : ℝ) : ℂ) := by
  simp [n74_a_Lam, Finset.sum_range_succ, qPochhammer]

/-- `Λ₀(−1) = 1 − x²/(1 − x) < 0` and `Λ₂(−1) = −φΛ₀(−1)`. -/
lemma n74_a_Lam_neg_one_facts :
    1 - n74_a_x 1 ^ 2 / (1 - n74_a_x 1) < 0 ∧
    n74_a_x 1 + n74_a_x 1 ^ 3 / (1 - n74_a_x 1) =
      -Real.goldenRatio * (1 - n74_a_x 1 ^ 2 / (1 - n74_a_x 1)) := by
  set x := n74_a_x 1
  set φ := Real.goldenRatio
  have hx0 : 0 < x := n74_a_x_pos 1
  have hx1 : x < 1 := n74_a_x_lt_one one_pos
  have hφ : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ2 : φ < 2 := Real.goldenRatio_lt_two
  have hx2 : x ^ 2 = φ - 1 := by
    rw [n74_a_x_one_sq, Real.inv_goldenRatio]; simp [φ]; ring
  have h1x : 0 < 1 - x := by linarith
  have hφ15 : 3 / 2 < φ := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [sub_neg, one_lt_div h1x]
    -- `x > 2 − φ`
    nlinarith
  · field_simp
    nlinarith

/-- `E ≥ c·t^{1/2}e^{π²/(60t)}` at `ζ = −1`. -/
lemma n74_a_E_neg_one_lower : ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    c * √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ∑' b : ℕ, n57b_a t (2 * b) := by
  set u := n57c_uN 2
  have hu : 0 < u := n57c_uN_pos (by norm_num)
  set L := -Real.log (1 - Real.exp (-((2 : ℕ) * (u / 2)))) / (2 : ℕ)
  have hL : 0 ≤ L := by
    have h1 : 0 < Real.exp (-((2 : ℕ) * (u / 2))) := Real.exp_pos _
    have h2 : Real.exp (-((2 : ℕ) * (u / 2))) < 1 := Real.exp_lt_one_iff.2 (by
      push_cast; linarith)
    have : Real.log (1 - Real.exp (-((2 : ℕ) * (u / 2)))) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    simp only [L]; push_cast
    have : 0 ≤ -Real.log (1 - Real.exp (-(2 * (u / 2)))) := by
      have := this; push_cast at this; linarith
    positivity
  refine ⟨√(1 / (2 * Real.exp 1)) * Real.exp (-(2 * L)), min 1 (u / 4), by positivity,
    lt_min one_pos (by positivity), fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  have htu : t ≤ u / 4 := htt.trans (min_le_right _ _)
  set p := ⌊u / (2 * t)⌋₊
  have hp1 : (p : ℝ) ≤ u / (2 * t) := Nat.floor_le (by positivity)
  have hp2 : u / (2 * t) < p + 1 := Nat.lt_floor_add_one _
  set s := ((2 * p : ℕ) : ℝ) * t
  have hs1 : s ≤ u := by
    simp only [s]; push_cast
    rw [le_div_iff₀ (by positivity)] at hp1; linarith
  have hs2 : u - 2 * t < s := by
    simp only [s]; push_cast
    rw [div_lt_iff₀ (by positivity)] at hp2; linarith
  have hs3 : n57c_uN 2 / 2 ≤ s := by simp only [u] at *; linarith
  have hh := n74_a_h_lower (N := 2) (by norm_num) hs3 hs1
  have hbh : n57c_h 2 s = n57b_h s := by
    unfold n57c_h n57b_h; push_cast; ring_nf
  have hsum : Summable (fun b : ℕ ↦ n57b_a t (2 * b)) :=
    (n57b_summable_a ht ht1).comp_injective (fun a b h ↦ by simpa using h)
  have hle : n57b_a t (2 * p) ≤ ∑' b : ℕ, n57b_a t (2 * b) :=
    hsum.le_tsum p (fun j _ ↦ (n57b_a_pos ht _).le)
  refine le_trans ?_ hle
  have hlow := n57b_a_lower ht ht1 (2 * p)
  refine le_trans ?_ hlow
  have e60 : Real.pi ^ 2 / (15 * ((2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 60 := by norm_num
  rw [e60, hbh] at hh
  have hh' : Real.pi ^ 2 / 60 - L * (u - s) ≤ n57b_h s := hh
  have hexp : Real.exp (-(2 * L)) * Real.exp (Real.pi ^ 2 / 60 / t) ≤
      Real.exp (n57b_h s / t) := by
    rw [← Real.exp_add, Real.exp_le_exp, le_div_iff₀ ht]
    have : L * (u - s) ≤ L * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) hL
    have e : (-(2 * L) + Real.pi ^ 2 / 60 / t) * t = -(2 * L) * t + Real.pi ^ 2 / 60 := by
      field_simp
    rw [e]
    nlinarith
  have hsq : √(1 / (2 * Real.exp 1)) * √t = √(t / (2 * Real.exp 1)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  calc √(1 / (2 * Real.exp 1)) * Real.exp (-(2 * L)) * √t * Real.exp (Real.pi ^ 2 / 60 / t)
      = √(t / (2 * Real.exp 1)) * (Real.exp (-(2 * L)) * Real.exp (Real.pi ^ 2 / 60 / t)) := by
        rw [← hsq]; ring
    _ ≤ √(t / (2 * Real.exp 1)) * Real.exp (n57b_h s / t) := by gcongr
    _ = _ := by simp only [s]

/-- `Σ_n a_n ≤ (13/t²)e^{π²/(60t)}` for `0 < t ≤ 1/2`. -/
lemma n74_a_sum_a_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    Summable (n57b_a t) ∧ ∑' n, n57b_a t n ≤ 13 / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t) := by
  have ht1 : t ≤ 1 := by linarith
  obtain ⟨-, hh60, -, -, hhsq⟩ := n57b_lemmaP160c ht ht1
  set E := Real.exp (Real.pi ^ 2 / 60 / t)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  obtain ⟨hs, hle⟩ := n74_a_split_sum (f := n57b_a t) (fun n ↦ (n57b_a_pos ht n).le) ht
    (by norm_num : (0 : ℝ) ≤ 2) (a := 4 / t * E) (b := 4 / t * Real.exp (-(3 / 2) / t))
    (by positivity)
    (fun n hn ↦ by
      refine (n57b_a_upper ht ht1 n).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
        (hh60 _ (by positivity)) ht.le)) (by positivity))
    (fun n hn ↦ by
      replace hn := not_le.1 hn
      refine (n57b_a_upper ht ht1 n).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have h1 := hhsq ((n : ℝ) * t)
      rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht, div_mul_cancel₀ _ ht.ne']
      nlinarith)
  refine ⟨hs, hle.trans ?_⟩
  have hx : Real.exp (-(3 / 2) / t) ≤ 1 / 2 := by
    have : Real.exp (-(3 / 2) / t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by
      rw [div_le_iff₀ ht]; linarith)
    refine this.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : 4 / t ≤ 2 / t ^ 2 := by
    rw [div_le_div_iff₀ ht (by positivity)]; nlinarith
  have hE0 : 0 ≤ E := by positivity
  calc (2 / t + 1) * (4 / t * E) + 2 * (4 / t * Real.exp (-(3 / 2) / t))
      ≤ (2 / t + 1) * (4 / t * E) + 2 * (4 / t * (1 / 2)) := by gcongr
    _ = 8 / t ^ 2 * E + 4 / t * E + 4 / t := by field_simp; ring
    _ ≤ 8 / t ^ 2 * E + 2 / t ^ 2 * E + 2 / t ^ 2 * E :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hE0))
          (h4.trans (le_mul_of_one_le_right (by positivity) hE))
    _ ≤ 13 / t ^ 2 * E := by
        have : 0 ≤ 1 / t ^ 2 * E := by positivity
        have e : 13 / t ^ 2 * E = 8 / t ^ 2 * E + 2 / t ^ 2 * E + 2 / t ^ 2 * E +
          1 / t ^ 2 * E := by ring
        linarith

/-- **v167 Theorem 159.** At `q = −e^{−t}`, `t → 0+`: (i) `f₁/f₀ → −φ`; (ii) `f₀ < 0` for small
`t`, and `c·t^{1/2}e^{π²/(60t)} ≤ |f₀| ≤ (13/t²)e^{π²/(60t)}`.

Scope: `f₀ = n74_a_Phi (-1) t 0`, `f₁ = n74_a_Phi (-1) t 1` (complex numbers at
`q = (−1)·e^{−t}`, real by `n74_a_Phi_neg_one`); "`f₀ < 0`" is `f₀.im = 0 ∧ f₀.re < 0`; the
bounds hold for `0 < t ≤ t₀`. Nothing is left out.
[formalises: v167 Theorem 159] -/
theorem n74_a_T159 :
    Tendsto (fun t ↦ n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0) (𝓝[>] 0)
      (𝓝 (-(Real.goldenRatio : ℂ))) ∧
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (n74_a_Phi (-1) t 0).im = 0 ∧ (n74_a_Phi (-1) t 0).re < 0 ∧
      c * √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖ ∧
      ‖n74_a_Phi (-1) t 0‖ ≤ 13 / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t) := by
  obtain ⟨-, hii, -, hrat⟩ := n74_a_T161 n74_a_neg_one_prim one_pos
  obtain ⟨hl0, hl1⟩ := n74_a_Lam_neg_one_facts
  set l0 := 1 - n74_a_x 1 ^ 2 / (1 - n74_a_x 1)
  have hL0 : n74_a_Lam 1 (-1) 0 = (l0 : ℂ) := n74_a_Lam_neg_one_zero
  have hL1 : n74_a_Lam 1 (-1) 1 = ((-Real.goldenRatio * l0 : ℝ) : ℂ) := by
    rw [n74_a_Lam_neg_one_one, hl1]
  have hL0ne : n74_a_Lam 1 (-1) 0 ≠ 0 := by
    rw [hL0]; exact_mod_cast hl0.ne
  refine ⟨?_, ?_⟩
  · have h := hrat hL0ne
    rw [hL1, hL0] at h
    convert h using 2
    push_cast
    field_simp [show (l0 : ℂ) ≠ 0 by exact_mod_cast hl0.ne]
  -- (ii)
  obtain ⟨c', t₁, hc', ht₁, hE⟩ := n74_a_E_neg_one_lower
  have h0 := hii 0
  rw [hL0, Metric.tendsto_nhdsWithin_nhds] at h0
  obtain ⟨δ, hδ, hδ'⟩ := h0 (-l0 / 2) (by linarith)
  refine ⟨-l0 / 2 * c', min (min t₁ (1 / 2)) (δ / 2), by nlinarith,
    lt_min (lt_min ht₁ (by norm_num)) (by linarith), fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ 1 / 2 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htδ : t < δ := lt_of_le_of_lt (htt.trans (min_le_right _ _)) (by linarith)
  have hd := hδ' (Set.mem_Ioi.2 ht) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htδ)
  set F := ∑' n, n57b_T t 0 n
  set e := ∑' b : ℕ, n57b_a t (2 * b)
  have hel := hE t ht ht1
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) hel
  rw [n74_a_Phi_neg_one, show ((0 : ℕ) : ℤ) = 0 from rfl, n74_a_E_neg_one ht] at hd
  rw [show ((F : ℂ) / (e : ℂ)) = ((F / e : ℝ) : ℂ) by push_cast; rfl, dist_eq_norm,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
  have hFe : F / e < l0 / 2 := by
    have := (abs_lt.1 hd).2; linarith
  have hF : F < l0 / 2 * e := by rwa [div_lt_iff₀ he0] at hFe
  have hF0 : F < 0 := by nlinarith
  rw [n74_a_Phi_neg_one]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨trivial, hF0, ?_, ?_⟩
  · rw [abs_of_neg hF0]
    have : -l0 / 2 * (c' * √t * Real.exp (Real.pi ^ 2 / 60 / t)) ≤ -l0 / 2 * e :=
      mul_le_mul_of_nonneg_left hel (by linarith)
    nlinarith
  · obtain ⟨hs, hsum⟩ := n74_a_sum_a_le ht ht2
    refine le_trans ?_ hsum
    have hsn : Summable (fun n ↦ ‖n57b_T t 0 n‖) := by
      exact hs.congr fun n ↦ by rw [Real.norm_eq_abs]; rfl
    calc |F| = ‖F‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖n57b_T t 0 n‖ := norm_tsum_le_tsum_norm hsn
      _ = ∑' n, n57b_a t n := by simp [n57b_a, Real.norm_eq_abs]

end MockTheta.N74
