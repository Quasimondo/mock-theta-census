module

public import MockTheta.N57CP174a
import Mathlib.Tactic

/-!
# v168 Lemma P162 (d): the two-sided bound of `|T_n(0)|` by `e^{h_N(nt)/t}` at `q = ζe^{−t}`

`ζ` a primitive root of unity of even order `N = 2M`, `T_n(e) = q^{n²+en/2}/(−q)_n`,
`h_N(u) = −u² + (π²/6 − Li₂(e^{−Nu}))/N²`. The comparison
`|log|(−q)_n| − (1/(Nt))∫₀^{nt} log(1 − e^{−Ns}) ds| ≤ C_N + log(1/t)` comes from
`n57c_upper`, `n57c_lower` of `N57CSum`; the facts on `h_N` (`h_N″ ≤ −2`, the maximum
`h_N(u_N) = π²/(15N²)` at `u_N = (log φ)/N`, `h_N(u) ≤ π²/(6N²) − u²`) from `Li₂(1/φ)`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Set

noncomputable section

namespace MockTheta.N57

open MockTheta.V189 MockTheta.N55

/-! ### `h_N` -/

/-- `h_N(u) = −u² + (π²/6 − Li₂(e^{−Nu}))/N²`. -/
def n57c_h (N : ℕ) (u : ℝ) : ℝ :=
  -u ^ 2 + (Real.pi ^ 2 / 6 - Li2R (Real.exp (-(N * u)))) / (N : ℝ) ^ 2

/-- `h_N′(u) = −2u − log(1 − e^{−Nu})/N`. -/
def n57c_h1 (N : ℕ) (u : ℝ) : ℝ := -2 * u - Real.log (1 - Real.exp (-(N * u))) / N

/-- `h_N″(u) = −2 − e^{−Nu}/(1 − e^{−Nu})`. -/
def n57c_h2 (N : ℕ) (u : ℝ) : ℝ := -2 - Real.exp (-(N * u)) / (1 - Real.exp (-(N * u)))

/-- `u_N = (log φ)/N`. -/
def n57c_uN (N : ℕ) : ℝ := Real.log Real.goldenRatio / N

/-- `T_n(e) = q^{n²+en/2}/(−q)_n` with `e = 2k`, at `q = ζe^{−t}`. -/
def n57c_T (ζ : ℂ) (t : ℝ) (k n : ℕ) : ℂ :=
  (ζ * cexp (-t)) ^ (n ^ 2 + k * n) / qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n

section H

variable {N : ℕ}

lemma n57c_hasDerivAt_h (hN : 0 < N) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (n57c_h N) (n57c_h1 N u) u := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have := ((hasDerivAt_pow 2 u).neg).add
    (((n57c_hasDerivAt_Li2 (c := N) (x := u) (mul_pos hNr hu)).const_sub
      (Real.pi ^ 2 / 6)).div_const ((N : ℝ) ^ 2))
  refine this.congr_deriv ?_
  rw [n57c_h1]; field_simp; ring

lemma n57c_continuousOn_h (N : ℕ) : ContinuousOn (n57c_h N) (Ici 0) :=
  ((continuous_pow 2).neg.continuousOn).add
    ((continuousOn_const.sub (n57c_continuousOn_Li2 (Nat.cast_nonneg N))).div_const _)

lemma n57c_hasDerivAt_h1 (hN : 0 < N) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (n57c_h1 N) (n57c_h2 N u) u := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : Real.exp (-(N * u)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(N * u))) (Real.exp (-(N * u)) * (-N)) u := by
    simpa using ((hasDerivAt_id u).const_mul (N : ℝ)).neg.exp
  have h2 := ((h1.const_sub 1).log (by linarith)).div_const (N : ℝ)
  have h3 := ((hasDerivAt_id u).const_mul (-2)).sub h2
  refine h3.congr_deriv ?_
  rw [n57c_h2]; field_simp

lemma n57c_h2_le {u : ℝ} (hN : 0 < N) (hu : 0 < u) : n57c_h2 N u ≤ -2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : Real.exp (-(N * u)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have : 0 ≤ Real.exp (-(N * u)) / (1 - Real.exp (-(N * u))) :=
    div_nonneg (Real.exp_pos _).le (by linarith)
  rw [n57c_h2]; linarith

lemma n57c_inv_gold : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  have h := Real.goldenRatio_sq
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  linear_combination h

lemma n57c_exp_uN (hN : 0 < N) : Real.exp (-(N * n57c_uN N)) = Real.goldenRatio⁻¹ := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n57c_uN, mul_div_cancel₀ _ hNr, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]

lemma n57c_uN_pos (hN : 0 < N) : 0 < n57c_uN N :=
  div_pos (Real.log_pos Real.one_lt_goldenRatio) (by exact_mod_cast hN)

/-- `h_N(u_N) = π²/(15N²)`. -/
lemma n57c_h_uN (hN : 0 < N) : n57c_h N (n57c_uN N) = Real.pi ^ 2 / (15 * (N : ℝ) ^ 2) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n57c_h, n57c_exp_uN hN, Li2R_inv_gold, n57c_uN]
  field_simp; ring

lemma n57c_log_one_sub_uN (hN : 0 < N) :
    Real.log (1 - Real.exp (-(N * n57c_uN N))) = -2 * Real.log Real.goldenRatio := by
  have e : 1 - Real.exp (-(N * n57c_uN N)) = Real.goldenRatio⁻¹ ^ 2 := by
    rw [n57c_exp_uN hN, n57c_inv_gold]
    have := Real.goldenRatio_sq; nlinarith
  rw [e, Real.log_pow, Real.log_inv]; push_cast; ring

/-- `h_N′(u_N) = 0`. -/
lemma n57c_h1_uN (hN : 0 < N) : n57c_h1 N (n57c_uN N) = 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n57c_h1, n57c_log_one_sub_uN hN, n57c_uN]
  field_simp; ring

/-- `h_N(u) ≤ π²/(6N²) − u²`. -/
lemma n57c_h_le_sq (N : ℕ) (u : ℝ) : n57c_h N u ≤ Real.pi ^ 2 / (6 * (N : ℝ) ^ 2) - u ^ 2 := by
  have h0 : 0 ≤ Li2R (Real.exp (-(N * u))) := tsum_nonneg fun m ↦ by positivity
  have h1 : (Real.pi ^ 2 / 6 - Li2R (Real.exp (-(N * u)))) / (N : ℝ) ^ 2 ≤
      Real.pi ^ 2 / 6 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [div_div] at h1
  rw [n57c_h]; linarith

/-- `h_N(u) ≤ π²/(15N²) − (u − u_N)²` for `u ≥ 0`. -/
lemma n57c_h_le_quad (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) :
    n57c_h N u ≤ Real.pi ^ 2 / (15 * (N : ℝ) ^ 2) - (u - n57c_uN N) ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr' : (N : ℝ) ≠ 0 := hNr.ne'
  set G : ℝ → ℝ := fun u ↦ n57c_h N u + (u - n57c_uN N) ^ 2 with hG
  set G' : ℝ → ℝ := fun x ↦
    (-Real.log (1 - Real.exp (-(N * x))) - 2 * Real.log Real.goldenRatio) / N with hG'
  have hc : ContinuousOn G (Ici 0) := (n57c_continuousOn_h N).add (by fun_prop)
  have hd : ∀ x, 0 < x → HasDerivAt G (G' x) x := by
    intro x hx
    have := (n57c_hasDerivAt_h hN hx).add (((hasDerivAt_id x).sub_const (n57c_uN N)).pow 2)
    refine this.congr_deriv ?_
    simp only [hG', n57c_h1, n57c_uN, id_eq]
    norm_num
    field_simp
    ring
  have hus := n57c_uN_pos hN
  have hlu := n57c_log_one_sub_uN hN
  have hGus : G (n57c_uN N) = Real.pi ^ 2 / (15 * (N : ℝ) ^ 2) := by
    simp [hG, n57c_h_uN hN]
  have hmono : ∀ x y, 0 < x → x ≤ y →
      Real.log (1 - Real.exp (-(N * x))) ≤ Real.log (1 - Real.exp (-(N * y))) := by
    intro x y hx hxy
    have h1 : Real.exp (-(N * x)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    exact Real.log_le_log (by linarith) (by
      linarith [Real.exp_le_exp.2 (show -(N * y) ≤ -(N * x) by nlinarith)])
  suffices G u ≤ G (n57c_uN N) by
    rw [hGus] at this; simp only [hG] at this; linarith
  rcases le_total u (n57c_uN N) with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (n57c_uN N)) (f' := G')
      (hc.mono Icc_subset_Ici_self) (fun x hx ↦ ?_) (fun x hx ↦ ?_) ⟨hu, h⟩ ⟨hus.le, le_rfl⟩ h
    · rw [interior_Icc] at hx; exact (hd x hx.1).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have := hmono x (n57c_uN N) hx.1 hx.2.le
      simp only [hG']
      exact div_nonneg (by linarith) hNr.le
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (n57c_uN N)) (f' := G')
      (hc.mono (Ici_subset_Ici.2 hus.le)) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (le_refl _) h h
    · rw [interior_Ici] at hx
      exact (hd x (by linarith [show n57c_uN N < x from hx])).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have := hmono (n57c_uN N) x hus (le_of_lt hx)
      simp only [hG']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNr.le

end H

/-! ### The comparison and `T_n` -/

lemma n57c_one_sub_exp_ge {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have h := Real.add_one_le_exp t
  have hpos := Real.exp_pos t
  have e : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  rw [e]
  have hinv : (Real.exp t)⁻¹ ≤ 1 / (1 + t) := by
    rw [le_div_iff₀ (by linarith)]
    have : (Real.exp t)⁻¹ * Real.exp t = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith [inv_pos.2 hpos]
  have : 1 / (1 + t) ≤ 1 - t / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The comparison `|log|(−q)_n| − (1/(Nt))∫₀^{nt} log(1 − e^{−Ns}) ds| ≤ C + log(1/t)`. -/
lemma n57c_P162d_log {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      |Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
        1 / (2 * M * t) * ∫ s in (0 : ℝ)..n * t, Real.log (1 - Real.exp (-(2 * M * s)))| ≤
        C + Real.log (1 / t) := by
  obtain ⟨m, hm0, hm1, hmj⟩ := n57c_exists_m hζ hM
  have hm : n57c_Hm ζ m := ⟨hm0, hm1, hmj⟩
  set E := 2 * M / m + 2 * (2 * M) * n57c_B m with hE
  refine ⟨1 / 2 + M / 4 + E + Real.log 2, fun t ht ht1 n ↦ ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hh : 0 < 2 * M * t := by positivity
  rw [n57c_integral_log (by positivity) (by positivity),
    show Real.log (1 / t) = -Real.log t by rw [one_div, Real.log_inv]]
  set L := Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖
  set I := (Li2R (Real.exp (-(2 * M * (n * t)))) - Real.pi ^ 2 / 6) / (2 * M) with hI
  have hU := n57c_upper hζ hM hm ht n
  have hLo := n57c_lower hζ hM hm ht n
  have hA := n57c_A_Mt hM ht ht1
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have hlog2 : Real.log (1 - Real.exp (-(M * t))) ≥ Real.log t - Real.log 2 := by
    have h1 := n57c_one_sub_exp_ge ht ht1
    have h2 : Real.exp (-(M * t)) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by nlinarith)
    have h3 := Real.log_le_log (by positivity) (show t / 2 ≤ 1 - Real.exp (-(M * t)) by linarith)
    rw [Real.log_div ht.ne' two_ne_zero] at h3
    linarith
  have hup : L - 1 / (2 * M * t) * I ≤ 1 / 2 + M / 4 + E + Real.log 2 + -Real.log t := by
    have : (2 * M * t) * (L - 1 / (2 * M * t) * I) ≤
        (2 * M * t) * (1 / 2 + M / 4 + E + Real.log 2 + -Real.log t) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [mul_sub, show (2 * M * t) * (1 / (2 * M * t) * I) = I by field_simp]
      nlinarith
    exact le_of_mul_le_mul_left this hh
  have hlo : -(1 / 2 + M / 4 + E + Real.log 2 + -Real.log t) ≤ L - 1 / (2 * M * t) * I := by
    have : (2 * M * t) * -(1 / 2 + M / 4 + E + Real.log 2 + -Real.log t) ≤
        (2 * M * t) * (L - 1 / (2 * M * t) * I) := by
      rw [mul_sub, show (2 * M * t) * (1 / (2 * M * t) * I) = I by field_simp]
      have hE0 : 0 ≤ E := by
        have := n57c_B_nonneg hm
        rw [hE]; positivity
      nlinarith
    exact le_of_mul_le_mul_left this hh
  rw [abs_le]; exact ⟨hlo, hup⟩

lemma n57c_norm_T {ζ : ℂ} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ)
    (k n : ℕ) :
    ‖n57c_T ζ t k n‖ = Real.exp (-(((n ^ 2 + k * n : ℕ) : ℝ) * t)) /
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ := by
  rw [n57c_T, norm_div, n57c_q_pow, norm_mul, n57c_norm_zeta_pow hζ hM, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Lemma P162 (d)** of v168: at `q = ζe^{−t}`, `ζ` a primitive root of unity of even order
`N = 2M`, there is `C_N` with `|log|(−q)_n| − (1/(Nt))∫₀^{nt} log(1 − e^{−Ns}) ds| ≤
C_N + log(1/t)` for all `n`; so `e^{−C_N}·t·e^{h_N(nt)/t} ≤ |T_n(0)| ≤ (e^{C_N}/t)·e^{h_N(nt)/t}`
and `|T_n(e)| ≤ |T_n(0)|` for even `e ≥ 0`; and `h_N″ ≤ −2`, `h_N′(u_N) = 0`,
`h_N(u_N) = π²/(15N²)`, `h_N(u) ≤ π²/(6N²) − u²`.

[formalises: v168 Lemma P162 (d)]

Scope: `0 < t ≤ 1` (the text: `t ≤ ½`). `T_n(e)` with `e = 2k` is `n57c_T ζ t k n =
q^{n²+kn}/(−q)_n`; `h_N = n57c_h N`, `u_N = (log φ)/N = n57c_uN N`, `Li₂ = V189.Li2R`.
`h_N″ ≤ −2` is stated as `h_N′ = n57c_h1 N`, `h_N″ = n57c_h2 N ≤ −2` on `u > 0` (for `u ≤ 0`
the series `Li2R(e^{−Nu})` is not the dilogarithm); the maximum is stated as
`h_N(u) ≤ π²/(15N²) − (u − u_N)²` for `u ≥ 0`, and `h_N(u) ≤ π²/(6N²) − u²` for all real `u`.
The comparison follows the text's residue classes (`N57CSum`), with `|F_c(x) − F_c(y)| ≤
(e^{−x} − e^{−y})/m` for the classes `c ≢ M` in place of the variation bound. -/
theorem n57c_lemmaP162d {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      |Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
        1 / (2 * M * t) * ∫ s in (0 : ℝ)..n * t, Real.log (1 - Real.exp (-(2 * M * s)))| ≤
        C + Real.log (1 / t) ∧
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n57c_h (2 * M) (n * t) / t) ∧
      ∀ k : ℕ, ‖n57c_T ζ t k n‖ ≤ ‖n57c_T ζ t 0 n‖) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (n57c_h (2 * M)) (n57c_h1 (2 * M) u) u ∧
      HasDerivAt (n57c_h1 (2 * M)) (n57c_h2 (2 * M) u) u ∧ n57c_h2 (2 * M) u ≤ -2) ∧
    n57c_h1 (2 * M) (n57c_uN (2 * M)) = 0 ∧
    n57c_h (2 * M) (n57c_uN (2 * M)) = Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) ∧
    (∀ u : ℝ, 0 ≤ u → n57c_h (2 * M) u ≤
      Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) - (u - n57c_uN (2 * M)) ^ 2) ∧
    (∀ u : ℝ, n57c_h (2 * M) u ≤ Real.pi ^ 2 / (6 * ((2 * M : ℕ) : ℝ) ^ 2) - u ^ 2) := by
  have hN : 0 < 2 * M := by omega
  refine ⟨?_, fun u hu ↦ ⟨n57c_hasDerivAt_h hN hu, n57c_hasDerivAt_h1 hN hu, n57c_h2_le hN hu⟩,
    n57c_h1_uN hN, n57c_h_uN hN, fun u hu ↦ n57c_h_le_quad hN hu, n57c_h_le_sq _⟩
  obtain ⟨C, hC⟩ := n57c_P162d_log hζ hM
  refine ⟨C, fun t ht ht1 n ↦ ?_⟩
  have hb := hC t ht ht1 n
  refine ⟨hb, ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set P := ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ with hP
  have hPpos : 0 < P := by
    rw [hP, n55d_negPoch_eq, norm_prod]
    refine prod_pos fun i _ ↦ ?_
    rw [n57c_q_pow]
    have := n57c_one_sub_le_norm (n57c_norm_zeta_pow hζ hM (i + 1))
      (Real.exp_pos (-(((i + 1 : ℕ) : ℝ) * t))).le
    have h2 : Real.exp (-(((i + 1 : ℕ) : ℝ) * t)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    linarith
  rw [n57c_integral_log (by positivity) (by positivity)] at hb
  have eh : n57c_h (2 * M) (n * t) / t = -(((n ^ 2 + 0 * n : ℕ) : ℝ) * t) -
      1 / (2 * M * t) * ((Li2R (Real.exp (-(2 * M * (n * t)))) - Real.pi ^ 2 / 6) / (2 * M)) := by
    rw [n57c_h]; push_cast; field_simp; ring
  have hT0 : ‖n57c_T ζ t 0 n‖ = Real.exp (-(((n ^ 2 + 0 * n : ℕ) : ℝ) * t) - Real.log P) := by
    rw [n57c_norm_T hζ hM, Real.exp_sub, Real.exp_log hPpos]
  have hlt : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  rw [abs_le] at hb
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [hT0, eh, show Real.exp (-C) * t = Real.exp (-C + Real.log t) by
      rw [Real.exp_add, Real.exp_log ht], ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hb.2])
  · rw [hT0, eh, show Real.exp C / t = Real.exp (C - Real.log t) by
      rw [Real.exp_sub, Real.exp_log ht], ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hb.1])
  · rw [n57c_norm_T hζ hM, n57c_norm_T hζ hM]
    have hc : ((n ^ 2 + 0 * n : ℕ) : ℝ) ≤ ((n ^ 2 + k * n : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : n ^ 2 + 0 * n ≤ n ^ 2 + k * n)
    have := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc ht.le))
    exact div_le_div_of_nonneg_right this hPpos.le

end MockTheta.N57
