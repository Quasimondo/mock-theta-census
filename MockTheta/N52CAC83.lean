module

public import MockTheta.N44C83
import Mathlib.Tactic

/-!
# v219 Corollary 83 (b): `−2p(n) = C_{J(n)}(n) + O(n^{−1}e^{(√V/2)√n})`, given its sources

Part (b) of Corollary 83 of v219 is proved there from three statements: the theorem of Folsom,
Males, Rolen and Storzer (literature, in the form of v47:
`V₁(n) = M(n)(1 + O(n^{−1/2})) + O(n^{−1/2}e^{w/2})`, `w = √(Vn)/2`), Theorem 231 of v218
(`c(n) = C_{J(n)}(n) + F₄(n) + O(n^{−1}e^{w})`) and Ramanujan's identity (L1)
(`−2p(n) = c(n) − (−1)ⁿV₁(n)` coefficientwise). With part (a) (`(−1)ⁿM(n) = F₄(n)`,
`MockTheta.N44.n44_C83a`):
`−2p − C = (c − C − F₄) − (−1)ⁿ(V₁ − M)`, `|M(n)| ≤ (a₊ + a₋)n^{−1/2}e^{w}` and
`n^{−1/2}e^{w/2} ≤ (4/√V)·n^{−1}e^{w}` (from `e^{w/2} ≥ w/2`).

The three sources enter as hypotheses on arbitrary real sequences; nothing about the actual
`c(n)`, `V₁(n)`, `p(n)` or `C_J(n)` is used.
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N52

open MockTheta.V210 MockTheta.N44

lemma n52_ca_ap_pos : 0 < n44_ap := Real.rpow_pos_of_pos (by positivity) _

lemma n52_ca_am_pos : 0 < n44_am := by
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact Real.rpow_pos_of_pos (by nlinarith) _

/-- `|M(n)| ≤ (a₊ + a₋)·n^{−1/2}·e^{w}`. -/
lemma n52_ca_abs_M_le (n : ℕ) :
    |n44_M n| ≤ (n44_ap + n44_am) * ((√n)⁻¹ * exp (n44_wn n)) := by
  have hp := n52_ca_ap_pos
  have hm := n52_ca_am_pos
  have hs : (0 : ℝ) ≤ (√n)⁻¹ := inv_nonneg.2 (sqrt_nonneg _)
  have he := (exp_pos (n44_wn n)).le
  have hpm : ∀ k : ℕ, |(-1 : ℝ) ^ k| = 1 := fun k ↦ by simp
  have h1 : |n44_am / 2 + (-1) ^ n * (n44_ap / 2)| ≤ (n44_ap + n44_am) / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hpm, abs_of_pos (by positivity), abs_of_pos (by positivity)]; linarith
  have h2 : |cos (n44_wn n) - (-1) ^ n * sin (n44_wn n)| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hpm]; linarith [abs_cos_le_one (n44_wn n), abs_sin_le_one (n44_wn n)]
  unfold n44_M
  rw [abs_mul, abs_mul, abs_mul, abs_mul, hpm, abs_of_nonneg hs, abs_of_nonneg he]
  calc 1 * (√n)⁻¹ * exp (n44_wn n) * |n44_am / 2 + (-1) ^ n * (n44_ap / 2)| *
        |cos (n44_wn n) - (-1) ^ n * sin (n44_wn n)|
      ≤ 1 * (√n)⁻¹ * exp (n44_wn n) * ((n44_ap + n44_am) / 2) * 2 := by gcongr
    _ = _ := by ring

/-- `n^{−1/2}e^{w/2} ≤ (4/√V)·n^{−1}e^{w}` for `n ≥ 1`. -/
lemma n52_ca_half_le {n : ℕ} (hn : 1 ≤ n) :
    (√n)⁻¹ * exp (n44_wn n / 2) ≤ 4 / √Vcl * ((n : ℝ)⁻¹ * exp (n44_wn n)) := by
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos Vcl_ge
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hsV : 0 < √Vcl := sqrt_pos.2 hV
  have hw : n44_wn n / 2 = √Vcl * √n / 4 := by
    rw [n44_wn, sqrt_mul hV.le]; ring
  have he2 : exp (n44_wn n) = exp (n44_wn n / 2) * exp (n44_wn n / 2) := by
    rw [← exp_add]; ring_nf
  have hlow : √Vcl * √n / 4 ≤ exp (n44_wn n / 2) := by
    rw [← hw]; linarith [add_one_le_exp (n44_wn n / 2)]
  have hnn : ((n : ℝ))⁻¹ = (√n)⁻¹ * (√n)⁻¹ := by rw [← mul_inv, mul_self_sqrt hn0.le]
  rw [he2, hnn]
  have hE := exp_pos (n44_wn n / 2)
  rw [show 4 / √Vcl * ((√n)⁻¹ * (√n)⁻¹ * (exp (n44_wn n / 2) * exp (n44_wn n / 2))) =
    (√n)⁻¹ * exp (n44_wn n / 2) * (4 * exp (n44_wn n / 2) / (√Vcl * √n)) by
      field_simp]
  have : 1 ≤ 4 * exp (n44_wn n / 2) / (√Vcl * √n) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h0 : 0 ≤ (√n)⁻¹ * exp (n44_wn n / 2) := by positivity
  nlinarith

/-- **Corollary 83 (b)** of v219: if `c`, `V₁`, `p`, `C` are real sequences (`C n` standing for
`C_{J(n)}(n)`) with (L1) `−2p(n) = c(n) − (−1)ⁿV₁(n)`, the statement of Theorem 231 of v218
`|c(n) − C(n) − F₄(n)| ≤ K₁·n^{−1}e^{w}` and the theorem of Folsom, Males, Rolen and Storzer
`|V₁(n) − M(n)| ≤ K₂·(n^{−1/2}|M(n)| + n^{−1/2}e^{w/2})` (`n ≥ 1`, `w = √(Vn)/2`), then
`|−2p(n) − C(n)| ≤ K·n^{−1}e^{w}` for `n ≥ 1`.

[formalises: v219 Corollary 83 (b, given Theorem 231)]

Scope: the text proves (b) "given that theorem, Theorem 231 of v218 and (L1)"; these three enter
as the hypotheses `hL1`, `hT231`, `hFMRS` on arbitrary sequences, with the `O`-terms written with
explicit constants for `n ≥ 1`; `M(n)`, `F₄(n)` are `n44_M`, `n44_F4` of `MockTheta.N44`, and
`e^{w} = exp (n44_wn n)` is the text's `e^{(√V/2)√n}`. -/
theorem n52_ca_C83b (c V1 p C : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = c n - (-1) ^ n * V1 n)
    (hT231 : ∃ K, ∀ n, 1 ≤ n → |c n - C n - n44_F4 n| ≤ K * ((n : ℝ)⁻¹ * exp (n44_wn n)))
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - n44_M n| ≤
      K * ((√n)⁻¹ * |n44_M n| + (√n)⁻¹ * exp (n44_wn n / 2))) :
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - C n| ≤ K * ((n : ℝ)⁻¹ * exp (n44_wn n)) := by
  obtain ⟨K1, hK1⟩ := hT231
  obtain ⟨K2, hK2⟩ := hFMRS
  have hK2n : 0 ≤ K2 := by
    have h := hK2 1 le_rfl
    have hpos : 0 < (√((1 : ℕ) : ℝ))⁻¹ * |n44_M 1| + (√((1 : ℕ) : ℝ))⁻¹ *
        exp (n44_wn 1 / 2) := by
      have : 0 < (√((1 : ℕ) : ℝ))⁻¹ := by simp
      positivity
    by_contra hneg
    replace hneg := not_le.mp hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith [abs_nonneg (V1 1 - n44_M 1)]
  refine ⟨K1 + K2 * (n44_ap + n44_am + 4 / √Vcl), fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hF := n44_C83a hn
  have hsplit : -2 * p n - C n = (c n - C n - n44_F4 n) - (-1) ^ n * (V1 n - n44_M n) := by
    rw [hL1, ← hF]; ring
  have hM := n52_ca_abs_M_le n
  have hH := n52_ca_half_le hn
  have hinv : (√n)⁻¹ * ((√n)⁻¹ * exp (n44_wn n)) = (n : ℝ)⁻¹ * exp (n44_wn n) := by
    rw [← mul_assoc, ← mul_inv, mul_self_sqrt hn0.le]
  have hB : (√n)⁻¹ * |n44_M n| ≤ (n44_ap + n44_am) * ((n : ℝ)⁻¹ * exp (n44_wn n)) := by
    calc (√n)⁻¹ * |n44_M n| ≤ (√n)⁻¹ * ((n44_ap + n44_am) * ((√n)⁻¹ * exp (n44_wn n))) :=
          mul_le_mul_of_nonneg_left hM (inv_nonneg.2 hsn.le)
      _ = _ := by rw [mul_left_comm, hinv]
  have hV := hK2 n hn
  rw [hsplit]
  calc |c n - C n - n44_F4 n - (-1) ^ n * (V1 n - n44_M n)|
      ≤ |c n - C n - n44_F4 n| + |(-1) ^ n * (V1 n - n44_M n)| := abs_sub _ _
    _ = |c n - C n - n44_F4 n| + |V1 n - n44_M n| := by rw [abs_mul]; simp
    _ ≤ K1 * ((n : ℝ)⁻¹ * exp (n44_wn n)) +
        K2 * ((n44_ap + n44_am) * ((n : ℝ)⁻¹ * exp (n44_wn n)) +
          4 / √Vcl * ((n : ℝ)⁻¹ * exp (n44_wn n))) := by
        gcongr
        · exact hK1 n hn
        · exact hV.trans (mul_le_mul_of_nonneg_left (add_le_add hB hH) hK2n)
    _ = _ := by ring

/-- **Corollary 83** of v219, both parts: (a) `(−1)ⁿM(n) = F₄(n)` for `n ≥ 1`; (b) under (L1),
Theorem 231 of v218 and the theorem of Folsom, Males, Rolen and Storzer (hypotheses as in
`n52_ca_C83b`), `−2p(n) = C_{J(n)}(n) + O(n^{−1}e^{w})`.

[formalises: v219 Corollary 83 (given Theorem 231)]

Scope: (a) is `MockTheta.N44.n44_C83a`; (b) is `n52_ca_C83b`, with the literature theorem,
Theorem 231 and (L1) as hypotheses on arbitrary sequences, exactly the sources the text names
for (b); `O`-terms with explicit constants for `n ≥ 1`. -/
theorem n52_ca_C83_whole (c V1 p C : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = c n - (-1) ^ n * V1 n)
    (hT231 : ∃ K, ∀ n, 1 ≤ n → |c n - C n - n44_F4 n| ≤ K * ((n : ℝ)⁻¹ * exp (n44_wn n)))
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - n44_M n| ≤
      K * ((√n)⁻¹ * |n44_M n| + (√n)⁻¹ * exp (n44_wn n / 2))) :
    (∀ n, 1 ≤ n → (-1 : ℝ) ^ n * n44_M n = n44_F4 n) ∧
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - C n| ≤ K * ((n : ℝ)⁻¹ * exp (n44_wn n)) :=
  ⟨fun _ hn ↦ n44_C83a hn, n52_ca_C83b c V1 p C hL1 hT231 hFMRS⟩

end MockTheta.N52
