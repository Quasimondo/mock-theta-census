module

public import MockTheta.N75B2Defs
public import MockTheta.N52CAC83
import Mathlib.Tactic

/-!
# v218 Corollary 82: `c(n) − C_{J(n)}(n)` is of the exact size `n^{−1/2}e^{(√V/2)√n}`

Given Theorem 231 of v218 (`n75_b2_T231`: `c(n) = C_{J(n)}(n) + F₄(n) + O(n^{−1}e^{w})`,
`w = √(Vn)/2`):

(a) `c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{w})`, from `|F₄(n)| ≤ (a₊ + a₋)e^{w}/√(2n)`; and
`limsup |c(n) − C_{J(n)}(n)|·√n·e^{−w} = (a₊ + a₋)/√2`: for even `n = 2m`,
`F₄(n) = (−1)^m(a₊ + a₋)cos(w + π/4)e^{w}/√(2n)`, and along even `n` the points `w + π/4` come
arbitrarily close to `πℤ` (`n = 2⌈2y²/V⌉` with `y + π/4 ∈ πℤ` gives `y ≤ w ≤ y + V/(4y)`).

(b) with (L1), `−2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.
-/

@[expose] public section

open Real Filter

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N44

lemma n75_b2_V_pos : 0 < Vcl := lt_of_lt_of_le one_pos Vcl_ge

/-- `|F₄(n)| ≤ ((a₊ + a₋)/√2)·n^{−1/2}e^{w}`. -/
lemma n75_b2_F4_le (n : ℕ) :
    |n44_F4 n| ≤ (n44_ap + n44_am) / √2 * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n)) := by
  have hp := N52.n52_ca_ap_pos
  have hm := N52.n52_ca_am_pos
  have hbr : |n44_ap * Real.cos (n44_wn n + π / 4 - π * n / 2) +
      n44_am * Real.cos (n44_wn n + π / 4 + π * n / 2)| ≤ n44_ap + n44_am := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hm]
    have h1 := abs_cos_le_one (n44_wn n + π / 4 - π * n / 2)
    have h2 := abs_cos_le_one (n44_wn n + π / 4 + π * n / 2)
    nlinarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [n44_F4, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by norm_num)]
  rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  rw [show (n44_ap + n44_am) / √2 * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n)) =
    Real.exp (n44_wn n) / (√2 * √(n : ℝ)) * (n44_ap + n44_am) by field_simp]
  exact mul_le_mul_of_nonneg_left hbr (by positivity)

/-- For even `n = 2m ≥ 1`: `|F₄(n)|·√n·e^{−w} = ((a₊ + a₋)/√2)·|cos(w + π/4)|`. -/
lemma n75_b2_F4_even {m : ℕ} (hm : 1 ≤ m) :
    |n44_F4 (2 * m)| * √((2 * m : ℕ) : ℝ) * Real.exp (-n44_wn (2 * m)) =
      (n44_ap + n44_am) / √2 * |Real.cos (n44_wn (2 * m) + π / 4)| := by
  have hp := N52.n52_ca_ap_pos
  have hm' := N52.n52_ca_am_pos
  set x := n44_wn (2 * m)
  have e1 : x + π / 4 - π * ((2 * m : ℕ) : ℝ) / 2 = (x + π / 4) - m * π := by push_cast; ring
  have e2 : x + π / 4 + π * ((2 * m : ℕ) : ℝ) / 2 = (x + π / 4) + m * π := by push_cast; ring
  have c1 : Real.cos ((x + π / 4) - m * π) = (-1) ^ m * Real.cos (x + π / 4) := by
    rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have c2 : Real.cos ((x + π / 4) + m * π) = (-1) ^ m * Real.cos (x + π / 4) := by
    rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hn0 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith
  have hsn : 0 < √((2 * m : ℕ) : ℝ) := Real.sqrt_pos.2 hn0
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [n44_F4, e1, e2, c1, c2, Real.sqrt_mul (by norm_num)]
  have hpm : |((-1 : ℝ) ^ m)| = 1 := by simp
  rw [show Real.exp x / (√2 * √((2 * m : ℕ) : ℝ)) * (n44_ap * ((-1) ^ m * Real.cos (x + π / 4)) +
      n44_am * ((-1) ^ m * Real.cos (x + π / 4))) = Real.exp x / (√2 * √((2 * m : ℕ) : ℝ)) *
      (n44_ap + n44_am) * (-1) ^ m * Real.cos (x + π / 4) by ring,
    abs_mul, abs_mul, abs_mul, hpm, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos hs2, abs_of_pos hsn, abs_of_pos (by positivity : 0 < n44_ap + n44_am)]
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  rw [mul_comm (Real.exp x), mul_assoc, he]; ring

/-- Along even `n`, `w + π/4` comes within `δ` of `πℤ` far out: `|cos(w + π/4)| ≥ 1 − δ`. -/
lemma n75_b2_dense {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    ∃ m : ℕ, M ≤ 2 * m ∧ 1 ≤ m ∧ 1 - δ ≤ |Real.cos (n44_wn (2 * m) + π / 4)| := by
  have hV := n75_b2_V_pos
  have hπ := Real.pi_pos
  set Y : ℝ := max (Vcl / (4 * δ)) (√(Vcl * M / 2)) + 2
  have hY1 : 2 ≤ Y := by
    have : 0 ≤ max (Vcl / (4 * δ)) (√(Vcl * M / 2)) := le_max_of_le_right (Real.sqrt_nonneg _)
    linarith
  set k : ℕ := ⌈(Y + π / 4) / π⌉₊
  have hk : Y + π / 4 ≤ k * π := by
    have := Nat.le_ceil ((Y + π / 4) / π)
    rwa [div_le_iff₀ hπ] at this
  set y : ℝ := k * π - π / 4
  have hyY : Y ≤ y := by simp only [y]; linarith
  have hy0 : 0 < y := by linarith
  set m : ℕ := ⌈2 * y ^ 2 / Vcl⌉₊
  have hm1 : 2 * y ^ 2 / Vcl ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 2 * y ^ 2 / Vcl + 1 := Nat.ceil_lt_add_one (by positivity)
  have hw2 : n44_wn (2 * m) ^ 2 = Vcl * m / 2 := by
    rw [n44_wn, div_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hw0 : 0 ≤ n44_wn (2 * m) := by rw [n44_wn]; positivity
  have hlo : y ≤ n44_wn (2 * m) := by
    have : y ^ 2 ≤ n44_wn (2 * m) ^ 2 := by
      rw [hw2]; rw [div_le_iff₀ hV] at hm1; nlinarith
    nlinarith
  have hhi : n44_wn (2 * m) ≤ y + Vcl / (4 * y) := by
    have h1 : n44_wn (2 * m) ^ 2 ≤ (y + Vcl / (4 * y)) ^ 2 := by
      rw [hw2]
      have e : (y + Vcl / (4 * y)) ^ 2 = y ^ 2 + Vcl / 2 + (Vcl / (4 * y)) ^ 2 := by
        field_simp; ring
      rw [e]
      have : Vcl * m < 2 * y ^ 2 + Vcl := by
        have := mul_lt_mul_of_pos_left hm2 hV
        rw [mul_add, mul_div_assoc', mul_comm Vcl (2 * y ^ 2), mul_div_assoc, div_self hV.ne',
          mul_one, mul_one] at this
        exact this
      nlinarith [sq_nonneg (Vcl / (4 * y))]
    have hb : 0 < y + Vcl / (4 * y) := by positivity
    nlinarith
  have hVy : Vcl / (4 * y) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have : Vcl / (4 * δ) ≤ y := le_trans (le_trans (le_max_left _ _) (by linarith)) hyY
    rw [div_le_iff₀ (by positivity)] at this; linarith
  refine ⟨m, ?_, ?_, ?_⟩
  · have hMy : Vcl * M / 2 ≤ y ^ 2 := by
      have h1 : √(Vcl * M / 2) ≤ y := le_trans (le_trans (le_max_right _ _) (by linarith)) hyY
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ Vcl * M / 2 by positivity)
      nlinarith [Real.sqrt_nonneg (Vcl * M / 2)]
    have : (M : ℝ) ≤ 2 * m := by
      rw [div_le_iff₀ hV] at hm1; nlinarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ m := by
      have : 1 ≤ 2 * y ^ 2 / Vcl := by
        rw [le_div_iff₀ hV]
        have : Vcl / (4 * δ) ≤ y := le_trans (le_trans (le_max_left _ _) (by linarith)) hyY
        rw [div_le_iff₀ (by positivity)] at this
        have hy2 : 2 ≤ y := by linarith
        nlinarith
      linarith
    exact_mod_cast this
  · set e := n44_wn (2 * m) + π / 4 - k * π
    have he0 : 0 ≤ e := by simp only [e, y] at *; linarith
    have he1 : e ≤ δ := by simp only [e, y] at *; linarith
    have hc : Real.cos (n44_wn (2 * m) + π / 4) = (-1) ^ k * Real.cos e := by
      rw [show n44_wn (2 * m) + π / 4 = e + k * π by simp only [e]; ring, Real.cos_add,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
    rw [hc, abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := e)
    have h2 : e ^ 2 / 2 ≤ δ := by nlinarith
    exact le_trans (by linarith) (le_trans h1 (le_abs_self _))

/-- **Corollary 82 (a)** of v218, given Theorem 231: `c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{w})` and
`limsup_{n→∞} |c(n) − C_{J(n)}(n)|·√n·e^{−w} = (a₊ + a₋)/√2`, `w = √(Vn)/2`.

Scope: `c(n) = N55.n55_c n`, `C_{J(n)}(n) = N71.n71_f_C n`, `a_± = (3(2 ± √3))^{−1/4}`
(`N44.n44_ap`, `N44.n44_am`); Theorem 231 is the hypothesis `n75_b2_T231`.
[formalises: v218 Corollary 82 (a, given Theorem 231)] -/
theorem n75_b2_C82a (H : n75_b2_T231) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n| ≤ K * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n))) ∧
    limsup (fun n : ℕ ↦ |N55.n55_c n - N71.n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n))
      atTop = (n44_ap + n44_am) / √2 := by
  obtain ⟨K, N, hK⟩ := H
  set L := (n44_ap + n44_am) / √2
  have hL : 0 < L := by
    have := N52.n52_ca_ap_pos; have := N52.n52_ca_am_pos; positivity
  set g : ℕ → ℝ := fun n ↦ |N55.n55_c n - N71.n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n)
  set f : ℕ → ℝ := fun n ↦ |n44_F4 n| * √(n : ℝ) * Real.exp (-n44_wn n)
  -- `|g − f| ≤ |K|/√n` far out
  have hgf : ∀ n : ℕ, max N 1 ≤ n → |g n - f n| ≤ |K| / √(n : ℝ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have h := hK n (le_of_max_le_left hn)
    have hE : 0 < √(n : ℝ) * Real.exp (-n44_wn n) := by positivity
    have e1 : g n - f n = (|N55.n55_c n - N71.n71_f_C n| - |n44_F4 n|) *
        (√(n : ℝ) * Real.exp (-n44_wn n)) := by simp only [g, f]; ring
    have h2 : |(|N55.n55_c n - N71.n71_f_C n| - |n44_F4 n|)| ≤
        |N55.n55_c n - N71.n71_f_C n - n44_F4 n| := abs_abs_sub_abs_le_abs_sub _ _
    have hee : Real.exp (n44_wn n) * Real.exp (-n44_wn n) = 1 := by
      rw [← Real.exp_add]; simp
    rw [e1, abs_mul, abs_of_pos hE]
    calc |(|N55.n55_c n - N71.n71_f_C n| - |n44_F4 n|)| * (√(n : ℝ) * Real.exp (-n44_wn n))
        ≤ |K| * ((n : ℝ)⁻¹ * Real.exp (n44_wn n)) * (√(n : ℝ) * Real.exp (-n44_wn n)) := by
          gcongr
          exact h2.trans (h.trans (by gcongr; exact le_abs_self K))
      _ = |K| / √(n : ℝ) := by
          have hinvs : (n : ℝ)⁻¹ * √(n : ℝ) = (√(n : ℝ))⁻¹ := by
            have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ n by positivity)
            calc (n : ℝ)⁻¹ * √(n : ℝ) = (√(n : ℝ) * √(n : ℝ))⁻¹ * √(n : ℝ) := by rw [h]
              _ = (√(n : ℝ))⁻¹ := by field_simp
          rw [show |K| * ((n : ℝ)⁻¹ * Real.exp (n44_wn n)) * (√(n : ℝ) * Real.exp (-n44_wn n)) =
            |K| * ((n : ℝ)⁻¹ * √(n : ℝ)) * (Real.exp (n44_wn n) * Real.exp (-n44_wn n)) by ring,
            hee, hinvs]
          ring
  have hf_le : ∀ n : ℕ, f n ≤ L := by
    intro n
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h0 | h0
    · simp only [f, ← h0, Real.sqrt_zero, mul_zero, zero_mul]; exact hL.le
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
    have h := n75_b2_F4_le n
    have hee : Real.exp (n44_wn n) * Real.exp (-n44_wn n) = 1 := by
      rw [← Real.exp_add]; simp
    calc f n ≤ L * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n)) * √(n : ℝ) * Real.exp (-n44_wn n) := by
          simp only [f]; gcongr
      _ = L := by
          rw [show L * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n)) * √(n : ℝ) * Real.exp (-n44_wn n) =
            L * ((√(n : ℝ))⁻¹ * √(n : ℝ)) * (Real.exp (n44_wn n) * Real.exp (-n44_wn n)) by ring,
            hee, inv_mul_cancel₀ hsn.ne']
          ring
  -- small `|K|/√n`
  have hsmall : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, |K| / √(n : ℝ) ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ |K| / √(n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    exact (ht.eventually (ge_mem_nhds hε))
  have hup : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, g n ≤ L + ε := by
    intro ε hε
    filter_upwards [hsmall ε hε, eventually_ge_atTop (max N 1)] with n h1 h2
    have := hgf n h2
    have := hf_le n
    linarith [le_abs_self (g n - f n)]
  have hlow : ∀ ε > 0, ∃ᶠ n : ℕ in atTop, L - ε ≤ g n := by
    intro ε hε
    rw [frequently_atTop]
    intro M
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hsmall (ε / 2) (by positivity))
    set δ := min (ε / (2 * L)) 1
    have hδ : 0 < δ := lt_min (by positivity) one_pos
    obtain ⟨m, hm, hm1, hc⟩ := n75_b2_dense hδ (min_le_right _ _) (max (max M M₁) (max N 1))
    refine ⟨2 * m, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm, ?_⟩
    have h1 := hgf (2 * m) (le_trans (le_max_right _ _) hm)
    have h2 := hM₁ (2 * m) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm)
    have h3 : f (2 * m) = L * |Real.cos (n44_wn (2 * m) + π / 4)| := n75_b2_F4_even hm1
    have h4 : L * δ ≤ ε / 2 := by
      have : δ ≤ ε / (2 * L) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h5 : L * (1 - δ) ≤ f (2 * m) := by rw [h3]; exact mul_le_mul_of_nonneg_left hc hL.le
    linarith [neg_abs_le (g (2 * m) - f (2 * m))]
  refine ⟨⟨L + |K|, max N 1, fun n hn ↦ ?_⟩, ?_⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hF := n75_b2_F4_le n
    have h := hK n (le_of_max_le_left hn)
    have hinv : (n : ℝ)⁻¹ ≤ (√(n : ℝ))⁻¹ := by
      rw [inv_le_inv₀ (by linarith) hsn]
      have h1 : √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := by
        have : 1 ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        nlinarith
      rwa [Real.mul_self_sqrt (by linarith)] at h1
    have hE := Real.exp_pos (n44_wn n)
    calc |N55.n55_c n - N71.n71_f_C n|
        ≤ |n44_F4 n| + |N55.n55_c n - N71.n71_f_C n - n44_F4 n| := by
          have := abs_add_le (n44_F4 n) (N55.n55_c n - N71.n71_f_C n - n44_F4 n)
          rwa [add_sub_cancel] at this
      _ ≤ L * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n)) +
          |K| * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n)) := by
          gcongr
          exact h.trans (by gcongr; exact le_abs_self K)
      _ = _ := by ring
  · have hcob : IsCoboundedUnder (· ≤ ·) atTop g :=
      isCoboundedUnder_le_of_le atTop (fun n ↦ by simp only [g]; positivity)
    have hbd : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_of_eventually_le (hup 1 one_pos)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · exact limsup_le_of_le hcob (hup ε hε)
    · have := le_limsup_of_frequently_le (hlow ε hε) hbd
      linarith

/-- **Corollary 82 (b)** of v218, given Theorem 231 and (L1): for real sequences `V₁`, `p` with
`c(n) = (−1)ⁿV₁(n) − 2p(n)`, `−2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.

Scope: `V₁(n)`, `p(n)` (the coefficients of `v₁` and `P`) are not defined in Lean; they enter as
arbitrary sequences satisfying Ramanujan's identity (L1) (`n75_b2_L1`, literature).
[formalises: v218 Corollary 82 (b, given Theorem 231)] -/
theorem n75_b2_C82b (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_b2_T231) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - (N71.n71_f_C n + n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n44_wn n)) := by
  obtain ⟨K, N, hK⟩ := H
  refine ⟨K, N, fun n hn ↦ ?_⟩
  rw [hL1 n, show N55.n55_c n - (-1) ^ n * V1 n - (N71.n71_f_C n + n44_F4 n - (-1) ^ n * V1 n) =
    N55.n55_c n - N71.n71_f_C n - n44_F4 n by ring]
  exact hK n hn

/-- **Corollary 82** of v218, both parts, given Theorem 231 (and (L1) for (b)): (a)
`c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{w})` with `limsup |c(n) − C_{J(n)}(n)|·√n·e^{−w} = (a₊ + a₋)/√2`;
(b) `−2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.

Scope: as in `n75_b2_C82a` and `n75_b2_C82b`; Theorem 231 (`n75_b2_T231`) and (L1) are hypotheses.
[formalises: v218 Corollary 82 (given Theorem 231)] -/
theorem n75_b2_C82 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_b2_T231) :
    ((∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n| ≤ K * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n))) ∧
    limsup (fun n : ℕ ↦ |N55.n55_c n - N71.n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n))
      atTop = (n44_ap + n44_am) / √2) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - (N71.n71_f_C n + n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n44_wn n)) :=
  ⟨n75_b2_C82a H, n75_b2_C82b V1 p hL1 H⟩

end MockTheta.N75
