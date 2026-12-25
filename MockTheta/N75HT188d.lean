module

public import MockTheta.N75HT188
public import MockTheta.N74BT169
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 4: tools for `b < 0`

* `B` of v172 (`N74.n74_b_B`) is `B` of v170 (`N60.n60c_B`) on `[0, ∞)`, `v_c` is
  `N74.n74_b_vc c`, and `H_odd` does not depend on the odd order (`n75_h_H_odd`); so the gap of
  the proof of Theorem 169 of v174 (`N74.n74_b_H1_gap`) holds at every odd order (`n75_h_gap`).
* The inner terms at odd order: for `0 ≤ w₀ < log 2`, `|γ_m(t)|e^{w₀m/N} ≤ Cρ^m` with `ρ < 1`
  for `0 ≤ t ≤ t₁` (`n75_h_dom_w`), from Lemma P166 (a) and `B(U) ≥ U·log 2 − U²/4`
  (the bound `G_w(U) ≤ −(log 2 − w)U` of the text).
* The terms of Lemma P167 (`N74.n74_b_term`) are `β_n·γ_m q^{bmn}` (`n75_h_term_eq`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.N55 MockTheta.K159

lemma n75_h_B_eq {u : ℝ} (hu : 0 ≤ u) : n74_b_B u = n60c_B u := by
  rw [n74_b_B_eq hu, n60c_B]

/-- The positive solution of `cV = log(1 + e^{−V})` is unique: `v_c = n74_b_vc c`. -/
lemma n75_h_vc_eq {c : ℤ} (hc : 0 < c) {vc : ℝ} (hvc : c * vc = n60c_h vc) :
    vc = n74_b_vc c := by
  obtain ⟨h0, h1⟩ := n74_b_vc_spec hc
  rw [n55c_g_one] at h1
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  set w := n74_b_vc c
  have key : ∀ x y : ℝ, x < y → (c : ℝ) * x - n60c_h x < c * y - n60c_h y := by
    intro x y hxy
    have h1 : n60c_h y < n60c_h x := by
      unfold n60c_h
      refine Real.log_lt_log (by positivity) ?_
      linarith [Real.exp_lt_exp.2 (show -y < -x by linarith)]
    nlinarith
  have h1' : (c : ℝ) * w = n60c_h w := h1
  rcases lt_trichotomy vc w with h | h | h
  · have := key vc w h; linarith
  · exact h
  · have := key w vc h; linarith

/-- `k_c` of v174 is `k_c` of v177 on `[0, ∞)`. -/
lemma n75_h_kc_eq (c : ℤ) {v : ℝ} (hv : 0 ≤ v) : n74_b_kc c v = n75_d_k c v := by
  rw [n74_b_kc, n75_d_k, n75_h_B_eq hv]; ring

/-- `H_odd` is the same for all odd `N`. -/
lemma n75_h_H_odd {N : ℕ} (hN : Odd N) (a b c ε₁ ε₂ : ℤ) (U V : ℝ) :
    n74_b_H N a b c ε₁ ε₂ U V = n74_b_H 1 a b c ε₁ ε₂ U V := by
  have hn : ¬ Even N := Nat.not_even_iff_odd.2 hN
  simp only [n74_b_H, n74_b_w, hn, Nat.not_even_one, ite_false]

/-- The gap of `H_odd` away from `V = v_c`, at every odd order. -/
lemma n75_h_gap {N : ℕ} (hN : Odd N) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hh : n74_b_hyp169 a b c) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ : ℝ, 0 < γ ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → ε ≤ |V - vc| →
      n74_b_H N a b c 1 (-1) U V ≤ n75_d_k c vc - γ := by
  obtain ⟨γ, hγ, h⟩ := n74_b_H1_gap ha hc hh hε
  have hv := n75_h_vc_eq hc hvc
  refine ⟨γ, hγ, fun U V hU hV hUV ↦ ?_⟩
  rw [n75_h_H_odd hN, ← n75_h_kc_eq c hvc0.le, hv]
  exact h U V hU hV (hv ▸ hUV)

/-- The inner terms for `b < 0`: `|γ_m(t)|·e^{w₀m/N} ≤ C·ρ^m` for `0 ≤ t ≤ t₁`. -/
lemma n75_h_dom_w {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a d : ℤ} {s : ℂ}
    (ha : 0 < a) (had : Even (a + d)) (hs : s = 1 ∨ s = -1) {w₀ : ℝ}
    (hw : w₀ < Real.log 2) : ∃ C ρ t₁ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 < t₁ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₁ → ∀ m : ℕ,
        ‖n75_d_gam179 ζ a d s t m‖ * Real.exp (w₀ * m / N) ≤ C * ρ ^ m := by
  obtain ⟨C₀, hC₀, hP⟩ := (n74_b_lemmaP166 hN hζ).1
  obtain ⟨C₁, -, hP1⟩ := n75_d_poch179 hN hζ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set δ : ℝ := Real.log 2 - w₀ with hδ
  have hδ0 : 0 < δ := by linarith
  set ρ : ℝ := Real.exp (-(δ / (2 * N))) with hρ
  set t₁ : ℝ := min 1 (δ / (N * (|(d : ℝ)| + 1))) with ht₁
  have ht₁0 : 0 < t₁ := lt_min one_pos (by positivity)
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  have hpos : ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ m : ℕ,
      ‖n75_d_gam179 ζ a d s t m‖ * Real.exp (w₀ * m / N) ≤ Real.exp C₀ * ρ ^ m := by
    intro t ht htt m
    have htd : t * (|(d : ℝ)| + 1) ≤ δ / N := by
      have := htt.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hNr]; linarith
    set P := qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) m with hPd
    have hPpos : 0 < ‖P‖ := (hP1 t ht m).1
    have hcast : ((Real.exp (-t) : ℝ) : ℂ) = cexp (-(t : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    have hlog := hP t ht m
    rw [← hcast, ← hPd, n75_d_int_h hN.pos (by positivity)] at hlog
    have e1 : 1 / (N * t) * (n60c_B (N * (m * t)) / N) =
        n60c_B (N * (m * t)) / (N ^ 2 * t) := by
      field_simp
    rw [e1] at hlog
    have hl := (abs_le.1 hlog).1
    have hB := n74_b_B_ge2 (U := N * (m * t)) (by positivity)
    rw [n75_h_B_eq (by positivity)] at hB
    have hBt : (N * (m * t) * Real.log 2 - (N * (m * t)) ^ 2 / 4) / (N ^ 2 * t) ≤
        n60c_B (N * (m * t)) / (N ^ 2 * t) := div_le_div_of_nonneg_right hB (by positivity)
    have e2 : (N * (m * t) * Real.log 2 - (N * (m * t)) ^ 2 / 4) / (N ^ 2 * t) =
        m * Real.log 2 / N - m ^ 2 * t / 4 := by field_simp
    rw [e2] at hBt
    rw [n75_d_norm_gam179 hN.pos hζ had hs, div_mul_eq_mul_div, ← Real.exp_add,
      div_le_iff₀ hPpos, ← Real.exp_log hPpos, hρ, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h3 : -(t * (a * m ^ 2 + d * m) / 2) ≤ -(t * m ^ 2 / 2) + |(d : ℝ)| * t * m / 2 := by
      have h4 : t * m ^ 2 ≤ t * (a * m ^ 2) := by
        have : (m : ℝ) ^ 2 ≤ a * m ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
        exact mul_le_mul_of_nonneg_left this ht.le
      have h5 : -(d * m * t) ≤ |(d : ℝ)| * t * m := by
        have := mul_le_mul_of_nonneg_right (neg_le_abs (d : ℝ))
          (by positivity : (0 : ℝ) ≤ m * t)
        linarith
      nlinarith
    have h6 : |(d : ℝ)| * t * m / 2 ≤ δ * m / (2 * N) := by
      have : |(d : ℝ)| * t ≤ δ / N := by nlinarith
      have := mul_le_mul_of_nonneg_right this hm0
      rw [div_mul_eq_mul_div] at this
      have e3 : δ * m / (2 * N) = (δ * m / N) / 2 := by field_simp
      rw [e3]; linarith
    have e4 : (m : ℝ) * -(δ / (2 * N)) = -(δ * m / (2 * N)) := by ring
    rw [e4]
    have e5 : w₀ * m / N = m * Real.log 2 / N - δ * m / N := by rw [hδ]; field_simp; ring
    rw [e5]
    have e6 : δ * m / N = 2 * (δ * m / (2 * N)) := by field_simp
    nlinarith
  refine ⟨Real.exp C₀, ρ, t₁, Real.exp_pos _, (Real.exp_pos _).le, hρ1, ht₁0,
    fun t ht htt m ↦ ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact hpos t ht htt m
  · have hlim := ((n75_d_gam179_tendsto hN hζ a d s m).norm).mul_const (Real.exp (w₀ * m / N))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht₁0] with t h
    exact hpos t h.1 h.2.le m

/-- The terms of Lemma P167 for `F₁ = 1/(−q)_m` (sign `s`), `F₂ = (−q)_n` are
`β_n·γ_m q^{bmn}`. -/
lemma n75_h_term_eq {ζ : ℂ} (hζ0 : ζ ≠ 0) {a b c d e : ℤ} (had : Even (a + d))
    (hce : Even (c + e)) (s : ℂ) (t : ℝ) (m n : ℕ) :
    n74_b_term ζ t s 1 a b c d e 1 (-1) (m, n) =
      n75_d_beta180 ζ c e t n * n75_h_tm ζ a b d s t n m := by
  have hE : kf_E a b c d e m n = n75_d_E1 a d m + b * m * n + n75_d_E1 c e n := by
    have h1 := kf_two_E (a := a) (b := b) (c := c) (d := d) (e := e)
      (by rw [show a - d = a + d - 2 * d by ring]; exact had.sub (even_two_mul d))
      (by rw [show c - e = c + e - 2 * e by ring]; exact hce.sub (even_two_mul e)) m n
    have h2 := n75_d_E1_two had m
    have h3 := n75_d_E1_two hce n
    linarith
  have hq : ζ * cexp (-(t : ℂ)) = ζ * (Real.exp (-t) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  set q : ℂ := ζ * (Real.exp (-t) : ℂ) with hqd
  simp only [n74_b_term, n74_b_F, hq, n75_d_beta180, n75_h_tm, n75_d_gam179, one_pow, mul_one]
  rw [← hqd, hE]
  have hq0 : q ≠ 0 := mul_ne_zero hζ0 (by exact_mod_cast (Real.exp_pos _).ne')
  rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_neg, zpow_one, neg_neg, zpow_one]
  ring

end MockTheta.N75
