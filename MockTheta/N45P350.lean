module

public import Mathlib
import Mathlib.Tactic

/-!
# v257 Lemma P347 (c), the root `Y₊`, and v258 Lemma P350 (the two modes of the state integrals)

For real `θ` with `|θ| ≤ π` put `h = e^{iθ/2}` and
`Y₊(θ) = h·(h + (4 + h²)^{1/2})/2` (principal square root), as in v257 Lemma P347 (c).

* `n45_Yp_sq`: `Y₊² = e^{iθ}(Y₊ + 1)`;
* `n45_one_le_norm_Yp`: `|Y₊| ≥ 1`, and `n45_norm_Yp_eq_one`: for `0 ≤ θ ≤ π`, `|Y₊| = 1` only
  at `θ = π`. (The proof: `|h + s|² = 1 + |s|² + 2·Re(h̄s)` with `|s|² = |4 + e^{iθ}| ≥ 3` and
  `Re(h̄s) = cos(θ/2)·Re s + sin(θ/2)·Im s ≥ 0`.)

v258 Lemma P350 is about a sequence `I_n = I((a + n)/b)` (`n ∈ ℤ`) of state integrals at
`x = 1/X`, `X` odd, which satisfies v254 Lemma P344:
`I_{n−1} + z^X·I_n = z^X·I_{n+1}`. Here P344 is a hypothesis on an arbitrary sequence
`I : ℤ → ℂ`, with `z^X = e^{iθ}`, `θ = arg z^X ∈ (−π, π]`, and
`c_X(a) = −I_{−1} + z^X·I₀/Y₊` (v257 Corollary 119). `n45_lemmaP350`: (1)
`c_X = Y₊I₀ − z^XI₁`; (2) `I_{n+1} = I_n + z^{−X}I_{n−1}`, the roots `λ₊ = Y₊/z^X`,
`λ₋ = −1/Y₊` of `λ² = λ + z^{−X}` are distinct with `|λ₊| ≥ 1 ≥ |λ₋|`, and
`I_n = Aλ₊ⁿ + Bλ₋ⁿ`; (3) `c_X = z^X(λ₊ − λ₋)B`, so `c_X = 0` iff `I_n = λ₊ⁿI₀` for all `n`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N45

/-- `h = e^{iθ/2}`. -/
def n45_h (θ : ℝ) : ℂ := cexp (θ / 2 * I)

/-- `s = (4 + h²)^{1/2}`, principal square root. -/
def n45_s (θ : ℝ) : ℂ := (4 + n45_h θ ^ 2) ^ (2⁻¹ : ℂ)

/-- `Y₊(θ) = h·(h + (4 + h²)^{1/2})/2` (v257 Lemma P347 (c)). -/
def n45_Yp (θ : ℝ) : ℂ := n45_h θ * (n45_h θ + n45_s θ) / 2

lemma n45_h_sq (θ : ℝ) : n45_h θ ^ 2 = cexp (θ * I) := by
  rw [n45_h, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n45_norm_h (θ : ℝ) : ‖n45_h θ‖ = 1 := by
  rw [n45_h, show (θ : ℂ) / 2 * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma n45_s_sq (θ : ℝ) : n45_s θ ^ 2 = 4 + n45_h θ ^ 2 := by
  rw [n45_s]; exact Complex.cpow_ofNat_inv_pow _ 2

/-- `Y₊² = e^{iθ}(Y₊ + 1)`. -/
theorem n45_Yp_sq (θ : ℝ) : n45_Yp θ ^ 2 = cexp (θ * I) * (n45_Yp θ + 1) := by
  have hs := n45_s_sq θ
  have hh := n45_h_sq θ
  rw [n45_Yp, ← hh]
  linear_combination (n45_h θ ^ 2 / 4) * hs

lemma n45_w_re (θ : ℝ) : (4 + n45_h θ ^ 2).re = 4 + Real.cos θ := by
  rw [n45_h_sq, add_re, Complex.exp_ofReal_mul_I_re]; simp

lemma n45_w_im (θ : ℝ) : (4 + n45_h θ ^ 2).im = Real.sin θ := by
  rw [n45_h_sq, add_im, Complex.exp_ofReal_mul_I_im]; simp

/-- Real and imaginary part of a principal square root. -/
lemma n45_sqrt_re_im (w : ℂ) (hw : w ≠ 0) :
    (w ^ (2⁻¹ : ℂ)).re = Real.exp ((Real.log ‖w‖) / 2) * Real.cos (arg w / 2) ∧
    (w ^ (2⁻¹ : ℂ)).im = Real.exp ((Real.log ‖w‖) / 2) * Real.sin (arg w / 2) := by
  rw [Complex.cpow_def_of_ne_zero hw]
  have e : Complex.log w * 2⁻¹ = ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((arg w / 2 : ℝ) : ℂ) * I := by
    rw [Complex.log]; push_cast; ring
  rw [e, Complex.exp_re, Complex.exp_im]
  simp

lemma n45_re_conj_h_mul_s (θ : ℝ) (hθ : |θ| ≤ π) :
    0 ≤ (starRingEnd ℂ (n45_h θ) * n45_s θ).re := by
  have hw0 : 4 + n45_h θ ^ 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [n45_w_re] at this
    simp at this; linarith [Real.neg_one_le_cos θ]
  obtain ⟨hre, him⟩ := n45_sqrt_re_im _ hw0
  have hθ' := abs_le.1 hθ
  have harg := Complex.arg_mem_Ioc (4 + n45_h θ ^ 2)
  have hhre : (n45_h θ).re = Real.cos (θ / 2) := by
    rw [n45_h, show (θ : ℂ) / 2 * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hhim : (n45_h θ).im = Real.sin (θ / 2) := by
    rw [n45_h, show (θ : ℂ) / 2 * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  rw [mul_re, conj_re, conj_im, hhre, hhim, n45_s, hre, him]
  have hc1 : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ Real.cos (arg (4 + n45_h θ ^ 2) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [harg.1], by linarith [harg.2]⟩
  have hE := Real.exp_pos (Real.log ‖4 + n45_h θ ^ 2‖ / 2)
  have key : 0 ≤ Real.sin (θ / 2) * Real.sin (arg (4 + n45_h θ ^ 2) / 2) := by
    rcases le_total 0 θ with h0 | h0
    · have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hθ'.2
      have ha : 0 ≤ arg (4 + n45_h θ ^ 2) := by
        rw [Complex.arg_nonneg_iff, n45_w_im]; exact hs
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [harg.2]))
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hθ'.1
      have ha : arg (4 + n45_h θ ^ 2) ≤ 0 := by
        rcases eq_or_lt_of_le hs with h | h
        · have : (4 + n45_h θ ^ 2).im = 0 := by rw [n45_w_im, h]
          have hre0 : 0 < (4 + n45_h θ ^ 2).re := by
            rw [n45_w_re]; linarith [Real.neg_one_le_cos θ]
          exact (Complex.arg_eq_zero_iff.2 ⟨hre0.le, this⟩).le
        · exact (Complex.arg_neg_iff.2 (by rw [n45_w_im]; exact h)).le
      apply mul_nonneg_of_nonpos_of_nonpos
      · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
          (by linarith [harg.1])
  nlinarith [mul_nonneg hc1 hc2, mul_nonneg hE.le key, mul_nonneg hE.le (mul_nonneg hc1 hc2)]

lemma n45_normSq_add (h s : ℂ) :
    ‖h + s‖ ^ 2 = ‖h‖ ^ 2 + ‖s‖ ^ 2 + 2 * (starRingEnd ℂ h * s).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp [mul_re]

lemma n45_norm_s_sq (θ : ℝ) : ‖n45_s θ‖ ^ 2 = ‖4 + n45_h θ ^ 2‖ := by
  rw [← norm_pow, n45_s_sq]

lemma n45_three_le (θ : ℝ) : 4 + Real.cos θ ≤ ‖4 + n45_h θ ^ 2‖ := by
  rw [← n45_w_re]; exact Complex.re_le_norm _

lemma n45_norm_Yp (θ : ℝ) : ‖n45_Yp θ‖ = ‖n45_h θ + n45_s θ‖ / 2 := by
  rw [n45_Yp, norm_div, norm_mul, n45_norm_h]; simp

/-- `|Y₊(θ)| ≥ 1` for `|θ| ≤ π` (v257 Lemma P347 (c)). -/
theorem n45_one_le_norm_Yp (θ : ℝ) (hθ : |θ| ≤ π) : 1 ≤ ‖n45_Yp θ‖ := by
  have h1 := n45_normSq_add (n45_h θ) (n45_s θ)
  rw [n45_norm_h, n45_norm_s_sq] at h1
  have h2 := n45_re_conj_h_mul_s θ hθ
  have h3 := n45_three_le θ
  have h4 := Real.neg_one_le_cos θ
  have h5 : 2 ≤ ‖n45_h θ + n45_s θ‖ := by nlinarith [norm_nonneg (n45_h θ + n45_s θ)]
  rw [n45_norm_Yp]; linarith

/-- For `0 ≤ θ ≤ π`, `|Y₊(θ)| = 1` only at `θ = π` (v257 Lemma P347 (c)). -/
theorem n45_norm_Yp_eq_one {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (h : ‖n45_Yp θ‖ = 1) : θ = π := by
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  have h1 := n45_normSq_add (n45_h θ) (n45_s θ)
  rw [n45_norm_h, n45_norm_s_sq] at h1
  have h2 := n45_re_conj_h_mul_s θ hθ
  have h3 := n45_three_le θ
  rw [n45_norm_Yp] at h
  have h5 : ‖n45_h θ + n45_s θ‖ = 2 := by linarith
  rw [h5] at h1
  have hc : Real.cos θ ≤ -1 := by nlinarith
  have hc' : Real.cos θ = -1 := le_antisymm hc (Real.neg_one_le_cos θ)
  rw [Real.cos_eq_neg_one_iff] at hc'
  obtain ⟨k, hk⟩ := hc'
  have hk1 : (k : ℝ) < 1 := by
    by_contra hk1; rw [not_lt] at hk1; nlinarith [Real.pi_pos]
  have hk0 : (-1 : ℝ) < k := by
    by_contra hk0; rw [not_lt] at hk0; nlinarith [Real.pi_pos]
  have : k = 0 := by
    have : (k : ℤ) < 1 := by exact_mod_cast hk1
    have : (-1 : ℤ) < k := by exact_mod_cast hk0
    omega
  rw [← hk, this]; simp

lemma n45_Yp_ne_zero (θ : ℝ) (hθ : |θ| ≤ π) : n45_Yp θ ≠ 0 := fun h ↦ by
  have := n45_one_le_norm_Yp θ hθ; rw [h, norm_zero] at this; linarith

/-- Two solutions of `f(n+1) = f(n) + c·f(n−1)` on `ℤ` (`c ≠ 0`) that agree at `0` and `1`
agree everywhere. -/
lemma n45_rec_unique {f g : ℤ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : ∀ n : ℤ, f (n + 1) = f n + c * f (n - 1))
    (hg : ∀ n : ℤ, g (n + 1) = g n + c * g (n - 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  have up : ∀ m : ℕ, f m = g m ∧ f (m + 1) = g (m + 1) := by
    intro m; induction m with
    | zero => simpa using ⟨h0, h1⟩
    | succ m ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have e1 := hf ((m : ℤ) + 1); have e2 := hg ((m : ℤ) + 1)
      push_cast
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 1 + 1 by ring, e1, e2]
      simp only [add_sub_cancel_right]; rw [ih.1, ih.2]
  have down : ∀ m : ℕ, f (-(m : ℤ)) = g (-(m : ℤ)) ∧ f (-(m : ℤ) + 1) = g (-(m : ℤ) + 1) := by
    intro m; induction m with
    | zero => simpa using ⟨h0, h1⟩
    | succ m ih =>
      refine ⟨?_, by push_cast; rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring]; exact ih.1⟩
      have e1 := hf (-(m : ℤ)); have e2 := hg (-(m : ℤ))
      rw [ih.1, ih.2] at e1
      have : c * f (-(m : ℤ) - 1) = c * g (-(m : ℤ) - 1) := by
        linear_combination -e1 + e2
      push_cast
      rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring]
      exact mul_left_cancel₀ hc this
  funext n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (up m).1
  · exact (down m).1

/-- **v258 Lemma P350**, given v254 Lemma P344 as the hypothesis `hP344` on the sequence
`I n = I((a + n)/b)`. With `Z = z^X = e^{iθ}`, `θ = arg z^X`, `c = c_X(a) = −I₋₁ + Z·I₀/Y₊`:
(1) `c = Y₊I₀ − ZI₁`; (2) `I_{n+1} = I_n + Z⁻¹I_{n−1}`; `λ₊ = Y₊/Z` and `λ₋ = −1/Y₊` are the two
different roots of `λ² = λ + Z⁻¹`, `|λ₊| ≥ 1 ≥ |λ₋|`, and `I_n = A·λ₊ⁿ + B·λ₋ⁿ` for all `n ∈ ℤ`;
(3) for these `A, B`: `c = Z(λ₊ − λ₋)B`, and `c = 0` iff `I_n = λ₊ⁿ·I₀` for all `n`.

[formalises: v258 Lemma P350 (given Lemma P344)]

Scope: P344 (`I_{n−1} + z^X·I_n = z^X·I_{n+1}`, a statement about the state integrals at
`x = 1/X`, `X` odd) is the hypothesis `hP344` on an arbitrary sequence `I : ℤ → ℂ`; `θ` is any
real number with `|θ| ≤ π` and `z^X = e^{iθ}`; `Y₊ = n45_Yp θ` is the root of v257 Lemma P347 (c)
(the text's `|Y₊| ≥ 1` is `n45_one_le_norm_Yp`). -/
theorem n45_lemmaP350 (θ : ℝ) (hθ : |θ| ≤ π) (Is : ℤ → ℂ)
    (hP344 : ∀ n : ℤ, Is (n - 1) + cexp (θ * I) * Is n = cexp (θ * I) * Is (n + 1)) :
    (-Is (-1) + cexp (θ * I) * Is 0 / n45_Yp θ = n45_Yp θ * Is 0 - cexp (θ * I) * Is 1) ∧
    ((∀ n : ℤ, Is (n + 1) = Is n + (cexp (θ * I))⁻¹ * Is (n - 1)) ∧
      (n45_Yp θ / cexp (θ * I)) ^ 2 = n45_Yp θ / cexp (θ * I) + (cexp (θ * I))⁻¹ ∧
      (-1 / n45_Yp θ) ^ 2 = -1 / n45_Yp θ + (cexp (θ * I))⁻¹ ∧
      n45_Yp θ / cexp (θ * I) ≠ -1 / n45_Yp θ ∧
      ‖-1 / n45_Yp θ‖ ≤ 1 ∧ 1 ≤ ‖n45_Yp θ / cexp (θ * I)‖ ∧
      ∃ A B : ℂ, (∀ n : ℤ, Is n = A * (n45_Yp θ / cexp (θ * I)) ^ n + B * (-1 / n45_Yp θ) ^ n) ∧
        -Is (-1) + cexp (θ * I) * Is 0 / n45_Yp θ =
          cexp (θ * I) * (n45_Yp θ / cexp (θ * I) - -1 / n45_Yp θ) * B ∧
        (-Is (-1) + cexp (θ * I) * Is 0 / n45_Yp θ = 0 ↔
          ∀ n : ℤ, Is n = (n45_Yp θ / cexp (θ * I)) ^ n * Is 0)) := by
  set Z := cexp (θ * I) with hZ
  set Y := n45_Yp θ with hYdef
  have hZ0 : Z ≠ 0 := Complex.exp_ne_zero _
  have hZn : ‖Z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hY0 : Y ≠ 0 := n45_Yp_ne_zero θ hθ
  have hYn : 1 ≤ ‖Y‖ := n45_one_le_norm_Yp θ hθ
  have hYsq : Y ^ 2 = Z * (Y + 1) := n45_Yp_sq θ
  set lp := Y / Z with hlp
  set lm := -1 / Y with hlm
  have hrec : ∀ n : ℤ, Is (n + 1) = Is n + Z⁻¹ * Is (n - 1) := by
    intro n; have := hP344 n
    apply mul_left_cancel₀ hZ0
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hZ0, one_mul]
    linear_combination -this
  have hlp2 : lp ^ 2 = lp + Z⁻¹ := by
    have e : lp ^ 2 - lp - Z⁻¹ = (Y ^ 2 - Z * (Y + 1)) / Z ^ 2 := by
      rw [hlp]; field_simp; ring
    rw [hYsq, sub_self, zero_div] at e; linear_combination e
  have hlm2 : lm ^ 2 = lm + Z⁻¹ := by
    have e : lm ^ 2 - lm - Z⁻¹ = -(Y ^ 2 - Z * (Y + 1)) / (Y ^ 2 * Z) := by
      rw [hlm]; field_simp; ring
    rw [hYsq, sub_self, neg_zero, zero_div] at e; linear_combination e
  have hne : lp ≠ lm := by
    intro h
    -- then `Y² = −Z`, and with `Y² = Z(Y + 1)`: `Y = −2`, so `4 = −Z`, impossible.
    have h1 : Y ^ 2 = -Z := by
      have e : Y ^ 2 + Z = (lp - lm) * (Y * Z) := by rw [hlp, hlm]; field_simp; ring
      rw [h, sub_self, zero_mul] at e; linear_combination e
    have h2 : Y = -2 := by
      have : Z * (Y + 2) = 0 := by linear_combination h1 - hYsq
      have := (mul_eq_zero.1 this).resolve_left hZ0; linear_combination this
    rw [h2] at h1
    have : ‖Z‖ = 4 := by rw [← neg_neg Z, norm_neg, ← h1]; norm_num
    rw [hZn] at this; norm_num at this
  have hlmn : ‖lm‖ ≤ 1 := by
    rw [hlm, norm_div, norm_neg, norm_one]; exact div_le_one_of_le₀ hYn (norm_nonneg _)
  have hlpn : 1 ≤ ‖lp‖ := by rw [hlp, norm_div, hZn, div_one]; exact hYn
  have hdiff : lp - lm ≠ 0 := sub_ne_zero.2 hne
  have hdiff' : lm - lp ≠ 0 := sub_ne_zero.2 hne.symm
  set B := (Is 1 - lp * Is 0) / (lm - lp) with hB
  set A := Is 0 - B with hA
  have hlp0 : lp ≠ 0 := by rw [hlp]; exact div_ne_zero hY0 hZ0
  have hlm0 : lm ≠ 0 := by rw [hlm]; exact div_ne_zero (by norm_num) hY0
  have step : ∀ l : ℂ, l ≠ 0 → l ^ 2 = l + Z⁻¹ → ∀ n : ℤ,
      l ^ (n + 1) = l ^ n + Z⁻¹ * l ^ (n - 1) := by
    intro l hl hl2 n
    have e1 : l ^ (n + 1) = l ^ (n - 1) * l ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hl]; congr 1; push_cast; ring
    have e2 : l ^ n = l ^ (n - 1) * l := by
      rw [← zpow_add_one₀ hl]; congr 1; ring
    rw [e1, e2]; linear_combination l ^ (n - 1) * hl2
  have hAB1 : A * lp + B * lm = Is 1 := by
    rw [hA, hB]; field_simp; ring
  have hrepr : ∀ n : ℤ, Is n = A * lp ^ n + B * lm ^ n := by
    have hfun := n45_rec_unique (f := Is) (g := fun n ↦ A * lp ^ n + B * lm ^ n)
      (inv_ne_zero hZ0) hrec ?_ ?_ ?_
    · exact fun n ↦ congrFun hfun n
    · intro n
      change A * lp ^ (n + 1) + B * lm ^ (n + 1) =
        A * lp ^ n + B * lm ^ n + Z⁻¹ * (A * lp ^ (n - 1) + B * lm ^ (n - 1))
      rw [step lp hlp0 hlp2 n, step lm hlm0 hlm2 n]; ring
    · rw [zpow_zero, zpow_zero, hA]; ring
    · rw [zpow_one, zpow_one, hAB1]
  have hZY : Z / Y = Y - Z := by
    rw [div_eq_iff hY0]; linear_combination -hYsq
  have hc1 : -Is (-1) + Z * Is 0 / Y = Y * Is 0 - Z * Is 1 := by
    have := hP344 0
    rw [zero_sub, zero_add] at this
    rw [show Z * Is 0 / Y = (Z / Y) * Is 0 by ring, hZY]
    linear_combination -this
  have hcB : -Is (-1) + Z * Is 0 / Y = Z * (lp - lm) * B := by
    rw [hc1, ← hAB1, hA, hlp]
    have : Y * (Is 0 - B) + Y * B - Z * ((Is 0 - B) * (Y / Z) + B * lm) = Z * (Y / Z - lm) * B
      := by field_simp; ring
    rw [← this]; ring
  refine ⟨hc1, hrec, hlp2, hlm2, hne, hlmn, hlpn, A, B, hrepr, hcB, ?_⟩
  rw [hcB]
  constructor
  · intro h
    have hB0 : B = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (mul_ne_zero hZ0 hdiff)
      · exact h
    intro n
    rw [hrepr n, hrepr 0, hB0, zpow_zero, zpow_zero]; ring
  · intro h
    have h1 := h 1
    rw [zpow_one] at h1
    have hB0 : B = 0 := by rw [hB, h1]; ring
    rw [hB0, mul_zero]

end MockTheta.N45
