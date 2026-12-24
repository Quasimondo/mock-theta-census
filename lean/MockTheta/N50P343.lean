module

public import MockTheta.LemmaP238
public import QSeries.Analytic.FaddeevResidue
import Mathlib.Tactic

/-!
# v252 Lemma P343 (1) for `K ≤ 2`: `Λ(u)` on `Re u ≤ −δ` up to the edges `|Im u| = π`

Notation of v16 §1 at real `x = 1/X`, `X ≥ 2`: `Λ(u) = fadInt x u (1/2)` is Faddeev's integral
`∫ e^{−iuσ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ` over the line `Im σ = ½`, `t = −2πix`, and
`Li₂(z) = Σ zⁿ/n²` (`V210.Li2`) on the closed unit disc.

Following the text, the line `Im σ = ½` is moved up to `Im σ = M + ½`, `M = ⌊X/2⌋`, across the
simple poles `σ = in` (`1 ≤ n ≤ M`) of `1/sinh(πσ)` (`fadInt_half_eq_sum`); the residues are
`−i(−e^u)ⁿ/(2n·sin(πnx)) = (−e^u)ⁿ/(n²t)·(πnx/sin(πnx))`, and the top line is `O(X e^{−δX/4})`
(`norm_fadInt_le_of_sin`).

* `n50_p343_inv_sin_sub_inv`: `0 ≤ 1/sin θ − 1/θ ≤ πθ/12` on `(0, π/2]`;
* `n50_p343_one_explicit` (`K = 1`): `‖Λ(u) + Li₂(−e^u)/t‖ ≤ C(δ)·x`, explicit `C(δ)`;
* `n50_p343_two_explicit` (`K = 2`): `‖Λ(u) + Li₂(−e^u)/t − (t/24)·Li₀(−e^u)‖ ≤ C₂(δ)·x³`,
  `Li₀(z) = z/(1 − z)`, using `|1/sin θ − 1/θ − θ/6| ≤ 3θ³` on `(0, π/2]`;
* `n50_p343_one` (tagged): both, as `−Λ(u) = Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j−1}·Li_{2−2j}(−e^u) + E_K`
  with `|E_K| ≤ C_δ|t|^{2K−1}`, `K = 1, 2`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N50

/-- `0 ≤ 1/sin θ − 1/θ ≤ πθ/12` for `0 < θ ≤ π/2`. -/
lemma n50_p343_inv_sin_sub_inv {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    0 ≤ 1 / Real.sin θ - 1 / θ ∧ 1 / Real.sin θ - 1 / θ ≤ π * θ / 12 := by
  have hpi := Real.pi_pos
  have hs := Real.mul_le_sin h0.le h1
  have hsp : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hs
  have hle := Real.sin_le h0.le
  have hcube := Real.sin_ge_sub_cube h0.le
  have e : 1 / Real.sin θ - 1 / θ = (θ - Real.sin θ) / (θ * Real.sin θ) := by
    field_simp
  rw [e]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h2 : 2 / π * θ * π = 2 * θ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ π * θ ^ 2)]

/-- `e^{−y} ≤ 2/y²` for `y > 0`. -/
lemma n50_p343_exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  nlinarith

/-- `e^{−δ(M+1)} ≤ 8x²/δ²` if `1/(2x) < M + 1`. -/
lemma n50_p343_exp_pow_le {δ x : ℝ} (hδ : 0 < δ) (hx0 : 0 < x) {M : ℕ}
    (hM2 : 1 / (2 * x) < M + 1) : Real.exp (-δ) ^ (M + 1) ≤ 8 * x ^ 2 / δ ^ 2 := by
  rw [← Real.exp_nat_mul]
  have e1 : Real.exp (((M + 1 : ℕ) : ℝ) * -δ) ≤ Real.exp (-(δ / (2 * x))) := by
    refine Real.exp_le_exp.2 ?_
    have : δ / (2 * x) ≤ δ * ((M : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hM2
      have := mul_lt_mul_of_pos_left hM2 hδ
      linarith
    push_cast; linarith
  have e2 := n50_p343_exp_neg_le (y := δ / (2 * x)) (by positivity)
  have e3 : 2 / (δ / (2 * x)) ^ 2 = 8 * x ^ 2 / δ ^ 2 := by field_simp; ring
  rw [e3] at e2
  exact e1.trans e2

/-- The constant `C(δ) = 128/(πδ²) + 4/(πδ²(1 − e^{−δ})) + π²/(24(1 − e^{−δ}))`. -/
noncomputable def n50_p343_C (δ : ℝ) : ℝ :=
  128 / (π * δ ^ 2) + 4 / (π * δ ^ 2 * (1 - Real.exp (-δ))) +
    π ^ 2 / (24 * (1 - Real.exp (-δ)))

/-- One residue against one term of `Li₂(−e^u)/t`: for `π(n+1)x ≤ π/2`,
`‖fadRes x u (n+1) + zⁿ⁺¹/((n+1)²t)‖ ≤ ‖z‖ⁿ⁺¹·π²x/24`, `z = −e^u`. -/
lemma n50_p343_term {x : ℝ} (hx0 : 0 < x) (u : ℂ) (n : ℕ)
    (hn : π * ((n + 1 : ℕ) : ℝ) * x ≤ π / 2) :
    ‖fadRes x u (n + 1) + (-cexp u) ^ (n + 1) / ((n : ℂ) + 1) ^ 2 / (-2 * π * I * x)‖ ≤
      ‖-cexp u‖ ^ (n + 1) * (π ^ 2 * x / 24) := by
  have hpi := Real.pi_pos
  set θ : ℝ := π * ((n + 1 : ℕ) : ℝ) * x with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨b0, b1⟩ := n50_p343_inv_sin_sub_inv hθ0 hn
  have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have e : fadRes x u (n + 1) + (-cexp u) ^ (n + 1) / ((n : ℂ) + 1) ^ 2 / (-2 * π * I * x) =
      (-(I * (-cexp u) ^ (n + 1)) / (2 * ((n : ℂ) + 1))) *
        ((1 / Real.sin θ - 1 / θ : ℝ) : ℂ) := by
    rw [fadRes, ← hθ]
    have hs : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    have hθc : (θ : ℂ) = π * ((n : ℂ) + 1) * x := by rw [hθ]; push_cast; ring
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    push_cast
    rw [hθc]
    field_simp
    ring_nf
    rw [I_sq]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b0, norm_div, norm_neg,
    norm_mul, norm_I, one_mul, norm_pow, norm_mul, Complex.norm_two]
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn1]
  have hz := pow_nonneg (norm_nonneg (-cexp u)) (n + 1)
  calc ‖-cexp u‖ ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (1 / Real.sin θ - 1 / θ)
      ≤ ‖-cexp u‖ ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (π * θ / 12) :=
        mul_le_mul_of_nonneg_left b1 (by positivity)
    _ = _ := by rw [hθ]; push_cast; field_simp; ring

/-- **v252 Lemma P343 (1) for `K = 1`**, explicit form: for real `0 < x ≤ ½`, `δ > 0`,
`Re u ≤ −δ` and `|Im u| ≤ π`, `‖Λ(u) + Li₂(−e^u)/t‖ ≤ C(δ)·x` with `Λ(u) = fadInt x u (1/2)`,
`t = −2πix` and `C(δ) = n50_p343_C δ`. -/
theorem n50_p343_one_explicit {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2)
    {u : ℂ} (hre : u.re ≤ -δ) (him : |u.im| ≤ π) :
    ‖fadInt x u (1 / 2) + V210.Li2 (-cexp u) / (-2 * π * I * x)‖ ≤ n50_p343_C δ * x := by
  have hpi := Real.pi_pos
  set M : ℕ := ⌊1 / (2 * x)⌋₊ with hMdef
  have hM1 : (M : ℝ) ≤ 1 / (2 * x) := Nat.floor_le (by positivity)
  have hM2 : 1 / (2 * x) < M + 1 := Nat.lt_floor_add_one _
  have hMx : (M : ℝ) * x ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hM1; linarith
  have hMx2 : 1 / 2 < ((M : ℝ) + 1) * x := by
    rw [div_lt_iff₀ (by positivity)] at hM2; linarith
  have hMge : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hMge' : (1 : ℝ) ≤ M := by exact_mod_cast hMge
  set h : ℝ := (M : ℝ) + 1 / 2 with hh
  have hhx : h * x < 1 := by rw [hh]; nlinarith
  -- the expansion by residues
  have hsum := fadInt_half_eq_sum hx0 him M hhx
  -- the top line
  have hsin : Real.sin (π * h) ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq ((M : ℝ) * π)
    rw [Real.sin_nat_mul_pi] at h1
    rw [show π * h = (M : ℝ) * π + π / 2 by rw [hh]; ring, Real.sin_add_pi_div_two]
    linarith
  have hsx : 1 / 2 ≤ |Real.sin (π * x * h)| := by
    have a1 : π / 4 ≤ π * x * h := by rw [hh]; nlinarith
    have a2 : π * x * h ≤ 3 * π / 4 := by rw [hh]; nlinarith
    rcases le_or_gt (π * x * h) (π / 2) with c | c
    · have := Real.mul_le_sin (by linarith) c
      have e : 2 / π * (π * x * h) = 2 * (x * h) := by field_simp
      refine le_trans ?_ (le_abs_self _)
      rw [e] at this; nlinarith
    · rw [← Real.sin_pi_sub]
      have := Real.mul_le_sin (x := π - π * x * h) (by linarith) (by linarith)
      have e : 2 / π * (π - π * x * h) = 2 * (1 - x * h) := by field_simp
      refine le_trans ?_ (le_abs_self _)
      rw [e] at this; nlinarith
  have htop := norm_fadInt_le_of_sin hx0 him (by rw [hh]; positivity) hsin (by norm_num) hsx
  have hh4 : 1 / (4 * x) ≤ h := by
    rw [hh, div_le_iff₀ (by positivity)]; nlinarith
  have htop2 : ‖fadInt x u h‖ ≤ 128 / (π * δ ^ 2) * x := by
    refine htop.trans ?_
    have e1 : Real.exp (h * u.re) ≤ Real.exp (-(δ / (4 * x))) := by
      refine Real.exp_le_exp.2 ?_
      have : δ / (4 * x) ≤ δ * h := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hh4; nlinarith
      nlinarith
    have e2 := n50_p343_exp_neg_le (y := δ / (4 * x)) (by positivity)
    have e3 : 2 / (δ / (4 * x)) ^ 2 = 32 * x ^ 2 / δ ^ 2 := by field_simp; ring
    rw [e3] at e2
    have e4 : 2 / (π * x * h * (1 / 2)) ≤ 4 / (π * x) := by
      rw [div_le_div_iff₀ (by rw [hh]; positivity) (by positivity)]
      have : 1 ≤ h := by rw [hh]; linarith
      nlinarith [mul_pos hpi hx0]
    calc Real.exp (h * u.re) * (2 / (π * x * h * (1 / 2)))
        ≤ 32 * x ^ 2 / δ ^ 2 * (4 / (π * x)) :=
          mul_le_mul (e1.trans e2) e4 (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  -- the series `Li₂(z) = Σ f m`, `z = −e^u`
  set z : ℂ := -cexp u with hz
  set q : ℝ := Real.exp (-δ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hzq : ‖z‖ ≤ q := by rw [hz, norm_neg, Complex.norm_exp]; exact Real.exp_le_exp.2 hre
  have hzn : ∀ k : ℕ, ‖z‖ ^ k ≤ q ^ k := fun k ↦ pow_le_pow_left₀ (norm_nonneg _) hzq k
  set f : ℕ → ℂ := fun m ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 with hf
  have hfb : ∀ m, ‖f m‖ ≤ q ^ (m + 1) := by
    intro m
    have h1 : (1 : ℝ) ≤ ‖((m : ℂ) + 1) ^ 2‖ := by
      rw [norm_pow]
      have : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
        have := Complex.re_le_norm ((m : ℂ) + 1)
        simp only [add_re, natCast_re, one_re] at this
        linarith [m.cast_nonneg (α := ℝ)]
      nlinarith
    simp only [f]; rw [norm_div, norm_pow]
    exact (div_le_self (by positivity) h1).trans (hzn _)
  have hg : Summable (fun m : ℕ ↦ q ^ (m + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq1).mul_right q
  have hfs : Summable f := Summable.of_norm_bounded hg hfb
  have hsplit : V210.Li2 z = ∑ n ∈ Finset.range M, f n + ∑' k, f (k + M) :=
    (hfs.sum_add_tsum_nat_add M).symm
  set c : ℂ := -2 * π * I * x with hc
  have hcn : ‖c‖ = 2 * π * x := by
    rw [hc, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hx0]
    ring
  have key : fadInt x u (1 / 2) + V210.Li2 z / c = fadInt x u h +
      ∑ n ∈ Finset.range M, (fadRes x u (n + 1) + f n / c) + (∑' k, f (k + M)) / c := by
    rw [hsum, hsplit, add_div, Finset.sum_div, Finset.sum_add_distrib]; ring
  -- the residue sum against the partial sum of `Li₂`
  have hS : ‖∑ n ∈ Finset.range M, (fadRes x u (n + 1) + f n / c)‖ ≤
      π ^ 2 / (24 * (1 - q)) * x := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ n ∈ Finset.range M, ‖fadRes x u (n + 1) + f n / c‖ ≤ q ^ n * (π ^ 2 * x / 24) := by
      intro n hn
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ M := by
        have := Finset.mem_range.1 hn; exact_mod_cast this
      have h0 : ((n + 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by nlinarith
      have h1 := n50_p343_term hx0 u n (by nlinarith [mul_le_mul_of_nonneg_left h0 hpi.le])
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (hzn _).trans (pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ n))
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.sum_mul, geom_sum_eq hq1.ne]
    have hqM := pow_nonneg hq0 M
    have e : (q ^ M - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (q ^ M - 1) / (q - 1) * (π ^ 2 * x / 24) ≤ 1 / (1 - q) * (π ^ 2 * x / 24) :=
          mul_le_mul_of_nonneg_right e (by positivity)
      _ = _ := by field_simp
  -- the tail of `Li₂`
  have hT : ‖(∑' k, f (k + M)) / c‖ ≤ 4 / (π * δ ^ 2 * (1 - q)) * x := by
    have hgs := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ (M + 1))
    have h1 : ‖∑' k, f (k + M)‖ ≤ q ^ (M + 1) * (1 - q)⁻¹ :=
      tsum_of_norm_bounded hgs fun k ↦ (hfb (k + M)).trans_eq (by ring)
    have h2 : q ^ (M + 1) ≤ 8 * x ^ 2 / δ ^ 2 := n50_p343_exp_pow_le hδ hx0 hM2
    have hq1' : 0 < 1 - q := by linarith
    rw [norm_div, hcn, div_le_iff₀ (by positivity)]
    calc ‖∑' k, f (k + M)‖ ≤ q ^ (M + 1) * (1 - q)⁻¹ := h1
      _ ≤ 8 * x ^ 2 / δ ^ 2 * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hq1'.le)
      _ = _ := by field_simp; ring
  rw [key]
  refine norm_add₃_le.trans ?_
  have eC : n50_p343_C δ * x = 128 / (π * δ ^ 2) * x + π ^ 2 / (24 * (1 - q)) * x +
      4 / (π * δ ^ 2 * (1 - q)) * x := by
    rw [n50_p343_C, hq]; ring
  rw [eC]
  linarith

lemma n50_p343_C_pos {δ : ℝ} (hδ : 0 < δ) : 0 < n50_p343_C δ := by
  have hpi := Real.pi_pos
  have hq : Real.exp (-δ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq' : 0 < 1 - Real.exp (-δ) := by linarith
  unfold n50_p343_C; positivity

/-! ### `K = 2` -/

/-- The common part of the proofs: with `M = ⌊1/(2x)⌋`, the residue expansion and the bound
`e^{−δ/(4x)}·4/(πx)` for the top line `Im σ = M + ½`. -/
lemma n50_p343_setup {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {u : ℂ}
    (hre : u.re ≤ -δ) (him : |u.im| ≤ π) :
    ∃ M : ℕ, (M : ℝ) * x ≤ 1 / 2 ∧ 1 / (2 * x) < M + 1 ∧
      fadInt x u (1 / 2) = fadInt x u ((M : ℝ) + 1 / 2) +
        ∑ n ∈ Finset.range M, fadRes x u (n + 1) ∧
      ‖fadInt x u ((M : ℝ) + 1 / 2)‖ ≤ Real.exp (-(δ / (4 * x))) * (4 / (π * x)) := by
  have hpi := Real.pi_pos
  set M : ℕ := ⌊1 / (2 * x)⌋₊ with hMdef
  have hM1 : (M : ℝ) ≤ 1 / (2 * x) := Nat.floor_le (by positivity)
  have hM2 : 1 / (2 * x) < M + 1 := Nat.lt_floor_add_one _
  have hMx : (M : ℝ) * x ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hM1; linarith
  have hMx2 : 1 / 2 < ((M : ℝ) + 1) * x := by
    rw [div_lt_iff₀ (by positivity)] at hM2; linarith
  have hMge : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hMge' : (1 : ℝ) ≤ M := by exact_mod_cast hMge
  refine ⟨M, hMx, hM2, ?_⟩
  set h : ℝ := (M : ℝ) + 1 / 2 with hh
  have hhx : h * x < 1 := by rw [hh]; nlinarith
  refine ⟨fadInt_half_eq_sum hx0 him M hhx, ?_⟩
  have hsin : Real.sin (π * h) ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq ((M : ℝ) * π)
    rw [Real.sin_nat_mul_pi] at h1
    rw [show π * h = (M : ℝ) * π + π / 2 by rw [hh]; ring, Real.sin_add_pi_div_two]
    linarith
  have hsx : 1 / 2 ≤ |Real.sin (π * x * h)| := by
    have a1 : π / 4 ≤ π * x * h := by rw [hh]; nlinarith
    have a2 : π * x * h ≤ 3 * π / 4 := by rw [hh]; nlinarith
    rcases le_or_gt (π * x * h) (π / 2) with c | c
    · have := Real.mul_le_sin (by linarith) c
      have e : 2 / π * (π * x * h) = 2 * (x * h) := by field_simp
      refine le_trans ?_ (le_abs_self _)
      rw [e] at this; nlinarith
    · rw [← Real.sin_pi_sub]
      have := Real.mul_le_sin (x := π - π * x * h) (by linarith) (by linarith)
      have e : 2 / π * (π - π * x * h) = 2 * (1 - x * h) := by field_simp
      refine le_trans ?_ (le_abs_self _)
      rw [e] at this; nlinarith
  have htop := norm_fadInt_le_of_sin hx0 him (by rw [hh]; positivity) hsin (by norm_num) hsx
  have hh4 : 1 / (4 * x) ≤ h := by
    rw [hh, div_le_iff₀ (by positivity)]; nlinarith
  refine htop.trans ?_
  have e1 : Real.exp (h * u.re) ≤ Real.exp (-(δ / (4 * x))) := by
    refine Real.exp_le_exp.2 ?_
    have : δ / (4 * x) ≤ δ * h := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hh4; nlinarith
    nlinarith
  have e4 : 2 / (π * x * h * (1 / 2)) ≤ 4 / (π * x) := by
    rw [div_le_div_iff₀ (by rw [hh]; positivity) (by positivity)]
    have : 1 ≤ h := by rw [hh]; linarith
    nlinarith [mul_pos hpi hx0]
  exact mul_le_mul e1 e4 (by positivity) (by positivity)

/-- `e^{−y} ≤ 24/y⁴` for `y > 0`. -/
lemma n50_p343_exp_neg_le_four {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 24 / y ^ 4 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 4
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  rw [div_le_iff₀ (by norm_num)] at h
  linarith

/-- `e^{−δ(M+1)} ≤ 384x⁴/δ⁴` if `1/(2x) < M + 1`. -/
lemma n50_p343_exp_pow_le_four {δ x : ℝ} (hδ : 0 < δ) (hx0 : 0 < x) {M : ℕ}
    (hM2 : 1 / (2 * x) < M + 1) : Real.exp (-δ) ^ (M + 1) ≤ 384 * x ^ 4 / δ ^ 4 := by
  rw [← Real.exp_nat_mul]
  have e1 : Real.exp (((M + 1 : ℕ) : ℝ) * -δ) ≤ Real.exp (-(δ / (2 * x))) := by
    refine Real.exp_le_exp.2 ?_
    have : δ / (2 * x) ≤ δ * ((M : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hM2
      have := mul_lt_mul_of_pos_left hM2 hδ
      linarith
    push_cast; linarith
  have e2 := n50_p343_exp_neg_le_four (y := δ / (2 * x)) (by positivity)
  have e3 : 24 / (δ / (2 * x)) ^ 4 = 384 * x ^ 4 / δ ^ 4 := by field_simp; ring
  rw [e3] at e2
  exact e1.trans e2

/-- `Σ_{n<M} r^{n+1} ≤ 1/(1 − r)` for `0 ≤ r < 1`. -/
lemma n50_p343_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (M : ℕ) :
    ∑ n ∈ Finset.range M, r ^ (n + 1) ≤ 1 / (1 - r) := by
  have hb : ∀ n ∈ Finset.range M, r ^ (n + 1) ≤ r ^ n := fun n _ ↦
    pow_le_pow_of_le_one h0 h1.le (Nat.le_succ n)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [geom_sum_eq h1.ne, show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 M]) (by linarith)

/-- `m²e^{−δm} ≤ (8/δ²)·e^{−δm/2}`. -/
lemma n50_p343_sq_mul_pow_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    (m : ℝ) ^ 2 * Real.exp (-δ) ^ m ≤ 8 / δ ^ 2 * Real.exp (-(δ / 2)) ^ m := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h := Real.quadratic_le_exp_of_nonneg (x := δ * m / 2) (by positivity)
  have e : Real.exp ((m : ℝ) * -δ) * Real.exp (δ * m / 2) = Real.exp ((m : ℝ) * -(δ / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hm := (m.cast_nonneg (α := ℝ))
  have h2 : (m : ℝ) ^ 2 ≤ 8 / δ ^ 2 * Real.exp (δ * m / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (δ * m / 2)]
  calc (m : ℝ) ^ 2 * Real.exp ((m : ℝ) * -δ)
      ≤ 8 / δ ^ 2 * Real.exp (δ * m / 2) * Real.exp ((m : ℝ) * -δ) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← e]; ring

/-- `|1/sin θ − 1/θ − θ/6| ≤ 3θ³` for `0 < θ ≤ π/2`. -/
lemma n50_p343_inv_sin_two {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    |1 / Real.sin θ - 1 / θ - θ / 6| ≤ 3 * θ ^ 3 := by
  have hpi := Real.pi_pos
  have hs := Real.mul_le_sin h0.le h1
  have hsp : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hs
  have hs2 : 2 * θ ≤ π * Real.sin θ := by
    have : 2 / π * θ * π = 2 * θ := by field_simp
    nlinarith
  rcases le_or_gt θ 1 with c | c
  · have hb := Real.sin_bound (x := θ) (by rw [abs_of_pos h0]; exact c)
    rw [abs_of_pos h0] at hb
    set r := Real.sin θ - (θ - θ ^ 3 / 6)
    have e : 1 / Real.sin θ - 1 / θ - θ / 6 =
        (θ ^ 5 / 6 - r * (6 + θ ^ 2)) / (6 * θ * Real.sin θ) := by
      simp only [r]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 6 * θ * Real.sin θ),
      div_le_iff₀ (by positivity)]
    have hr := abs_le.1 hb
    have hθ5 : 0 ≤ θ ^ 5 := by positivity
    have hn : |θ ^ 5 / 6 - r * (6 + θ ^ 2)| ≤ θ ^ 5 / 4 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg θ, pow_le_one₀ h0.le c (n := 2)]
    refine hn.trans ?_
    have : θ ^ 5 / 4 ≤ 3 * θ ^ 3 * (6 * θ * (2 * θ / π)) := by
      rw [show 3 * θ ^ 3 * (6 * θ * (2 * θ / π)) = θ ^ 5 * (36 / π) by field_simp; ring]
      have : 1 / 4 ≤ 36 / π := by
        rw [div_le_div_iff₀ (by norm_num) hpi]; linarith [Real.pi_le_four]
      nlinarith
    refine this.trans ?_
    have : 2 * θ / π ≤ Real.sin θ := by rw [div_le_iff₀ hpi]; linarith
    gcongr
  · have hi1 : 1 / Real.sin θ ≤ π / 2 := by
      rw [div_le_div_iff₀ hsp (by norm_num)]; nlinarith
    have hi2 : 1 / θ ≤ 1 := by rw [div_le_one h0]; exact c.le
    have hθ3 : 1 ≤ θ ^ 3 := one_le_pow₀ c.le
    have hp : π ≤ 4 := Real.pi_le_four
    rw [abs_le]; constructor
    · have : 0 ≤ 1 / θ := by positivity
      have : 0 ≤ 1 / Real.sin θ := by positivity
      nlinarith
    · have : 0 ≤ 1 / θ := by positivity
      nlinarith

/-- One residue against one term of `Li₂(−e^u)/t − (t/24)·Li₀(−e^u)`: for `π(n+1)x ≤ π/2`,
the difference is at most `‖z‖ⁿ⁺¹·3π³(n+1)²x³/2`, `z = −e^u`. -/
lemma n50_p343_term_two {x : ℝ} (hx0 : 0 < x) (u : ℂ) (n : ℕ)
    (hn : π * ((n + 1 : ℕ) : ℝ) * x ≤ π / 2) :
    ‖fadRes x u (n + 1) + (-cexp u) ^ (n + 1) / ((n : ℂ) + 1) ^ 2 / (-2 * π * I * x) -
        (-2 * π * I * x) / 24 * (-cexp u) ^ (n + 1)‖ ≤
      ‖-cexp u‖ ^ (n + 1) * (3 * π ^ 3 * ((n : ℝ) + 1) ^ 2 * x ^ 3 / 2) := by
  have hpi := Real.pi_pos
  set θ : ℝ := π * ((n + 1 : ℕ) : ℝ) * x with hθ
  have hθ0 : 0 < θ := by positivity
  have b := n50_p343_inv_sin_two hθ0 hn
  have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have e : fadRes x u (n + 1) + (-cexp u) ^ (n + 1) / ((n : ℂ) + 1) ^ 2 / (-2 * π * I * x) -
      (-2 * π * I * x) / 24 * (-cexp u) ^ (n + 1) =
      (-(I * (-cexp u) ^ (n + 1)) / (2 * ((n : ℂ) + 1))) *
        ((1 / Real.sin θ - 1 / θ - θ / 6 : ℝ) : ℂ) := by
    rw [fadRes, ← hθ]
    have hs : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    have hθc : (θ : ℂ) = π * ((n : ℂ) + 1) * x := by rw [hθ]; push_cast; ring
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    push_cast
    rw [hθc]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_neg,
    norm_mul, norm_I, one_mul, norm_pow, norm_mul, Complex.norm_two]
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn1]
  have hz := pow_nonneg (norm_nonneg (-cexp u)) (n + 1)
  calc ‖-cexp u‖ ^ (n + 1) / (2 * ((n : ℝ) + 1)) * |1 / Real.sin θ - 1 / θ - θ / 6|
      ≤ ‖-cexp u‖ ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (3 * θ ^ 3) :=
        mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [hθ]; push_cast; field_simp

/-- The constant of `K = 2`: `24576/(πδ⁴) + 192/(πδ⁴(1 − e^{−δ})) + 8π/(δ⁴(1 − e^{−δ})) +
12π³/(δ²(1 − e^{−δ/2}))`. -/
noncomputable def n50_p343_C2 (δ : ℝ) : ℝ :=
  24576 / (π * δ ^ 4) + 192 / (π * δ ^ 4 * (1 - Real.exp (-δ))) +
    8 * π / (δ ^ 4 * (1 - Real.exp (-δ))) + 12 * π ^ 3 / (δ ^ 2 * (1 - Real.exp (-(δ / 2))))

lemma n50_p343_C2_pos {δ : ℝ} (hδ : 0 < δ) : 0 < n50_p343_C2 δ := by
  have hpi := Real.pi_pos
  have hq : Real.exp (-δ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq2 : Real.exp (-(δ / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq' : 0 < 1 - Real.exp (-δ) := by linarith
  have hq2' : 0 < 1 - Real.exp (-(δ / 2)) := by linarith
  unfold n50_p343_C2; positivity

/-- **v252 Lemma P343 (1) for `K = 2`**, explicit form: for real `0 < x ≤ ½`, `δ > 0`,
`Re u ≤ −δ` and `|Im u| ≤ π`, `‖Λ(u) + Li₂(−e^u)/t − (t/24)·Li₀(−e^u)‖ ≤ C₂(δ)·x³` with
`Λ(u) = fadInt x u (1/2)`, `t = −2πix`, `Li₀(z) = z/(1 − z)` and `C₂(δ) = n50_p343_C2 δ`. -/
theorem n50_p343_two_explicit {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2)
    {u : ℂ} (hre : u.re ≤ -δ) (him : |u.im| ≤ π) :
    ‖fadInt x u (1 / 2) + V210.Li2 (-cexp u) / (-2 * π * I * x) -
        (-2 * π * I * x) / 24 * (-cexp u / (1 - -cexp u))‖ ≤ n50_p343_C2 δ * x ^ 3 := by
  have hpi := Real.pi_pos
  obtain ⟨M, hMx, hM2, hsum, htop⟩ := n50_p343_setup hδ hx0 hx hre him
  -- the top line
  have htop2 : ‖fadInt x u ((M : ℝ) + 1 / 2)‖ ≤ 24576 / (π * δ ^ 4) * x ^ 3 := by
    refine htop.trans ?_
    have e2 := n50_p343_exp_neg_le_four (y := δ / (4 * x)) (by positivity)
    have e3 : 24 / (δ / (4 * x)) ^ 4 = 6144 * x ^ 4 / δ ^ 4 := by field_simp; ring
    rw [e3] at e2
    calc Real.exp (-(δ / (4 * x))) * (4 / (π * x))
        ≤ 6144 * x ^ 4 / δ ^ 4 * (4 / (π * x)) :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = _ := by field_simp; ring
  -- the series
  set z : ℂ := -cexp u with hz
  set q : ℝ := Real.exp (-δ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hzq : ‖z‖ ≤ q := by rw [hz, norm_neg, Complex.norm_exp]; exact Real.exp_le_exp.2 hre
  have hzn : ∀ k : ℕ, ‖z‖ ^ k ≤ q ^ k := fun k ↦ pow_le_pow_left₀ (norm_nonneg _) hzq k
  set f : ℕ → ℂ := fun m ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 with hf
  have hfb : ∀ m, ‖f m‖ ≤ q ^ (m + 1) := by
    intro m
    have h1 : (1 : ℝ) ≤ ‖((m : ℂ) + 1) ^ 2‖ := by
      rw [norm_pow]
      have : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
        have := Complex.re_le_norm ((m : ℂ) + 1)
        simp only [add_re, natCast_re, one_re] at this
        linarith [m.cast_nonneg (α := ℝ)]
      nlinarith
    simp only [f]; rw [norm_div, norm_pow]
    exact (div_le_self (by positivity) h1).trans (hzn _)
  have hg : Summable (fun m : ℕ ↦ q ^ (m + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq1).mul_right q
  have hfs : Summable f := Summable.of_norm_bounded hg hfb
  have hsplit : V210.Li2 z = ∑ n ∈ Finset.range M, f n + ∑' k, f (k + M) :=
    (hfs.sum_add_tsum_nat_add M).symm
  have hgz : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z / (1 - z)) := by
    have := (hasSum_geometric_of_norm_lt_one (hzq.trans_lt hq1)).mul_left z
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using this
  have hsplit0 : z / (1 - z) = ∑ n ∈ Finset.range M, z ^ (n + 1) + ∑' k, z ^ (k + M + 1) := by
    rw [← hgz.tsum_eq]; exact (hgz.summable.sum_add_tsum_nat_add M).symm
  set c : ℂ := -2 * π * I * x with hc
  have hcn : ‖c‖ = 2 * π * x := by
    rw [hc, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hx0]
    ring
  have key : fadInt x u (1 / 2) + V210.Li2 z / c - c / 24 * (z / (1 - z)) =
      fadInt x u ((M : ℝ) + 1 / 2) +
        ∑ n ∈ Finset.range M, (fadRes x u (n + 1) + f n / c - c / 24 * z ^ (n + 1)) +
        (∑' k, f (k + M)) / c - c / 24 * ∑' k, z ^ (k + M + 1) := by
    rw [hsum, hsplit, hsplit0, add_div, Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  -- the residue sum
  set q2 : ℝ := Real.exp (-(δ / 2)) with hq2
  have hq20 : 0 ≤ q2 := (Real.exp_pos _).le
  have hq21 : q2 < 1 := by rw [hq2, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hS : ‖∑ n ∈ Finset.range M, (fadRes x u (n + 1) + f n / c - c / 24 * z ^ (n + 1))‖ ≤
      12 * π ^ 3 / (δ ^ 2 * (1 - q2)) * x ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ n ∈ Finset.range M, ‖fadRes x u (n + 1) + f n / c - c / 24 * z ^ (n + 1)‖ ≤
        3 * π ^ 3 * x ^ 3 / 2 * (8 / δ ^ 2) * q2 ^ (n + 1) := by
      intro n hn
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ M := by
        have := Finset.mem_range.1 hn; exact_mod_cast this
      have h0 : ((n + 1 : ℕ) : ℝ) * x ≤ 1 / 2 := by nlinarith
      have h1 := n50_p343_term_two hx0 u n (by nlinarith [mul_le_mul_of_nonneg_left h0 hpi.le])
      have h2 := n50_p343_sq_mul_pow_le hδ (n + 1)
      rw [← hq, ← hq2] at h2
      push_cast at h2
      refine h1.trans ?_
      have h3 : ‖z‖ ^ (n + 1) * ((n : ℝ) + 1) ^ 2 ≤ 8 / δ ^ 2 * q2 ^ (n + 1) :=
        (mul_le_mul_of_nonneg_right (hzn _) (by positivity)).trans (by linarith)
      calc ‖z‖ ^ (n + 1) * (3 * π ^ 3 * ((n : ℝ) + 1) ^ 2 * x ^ 3 / 2)
          = 3 * π ^ 3 * x ^ 3 / 2 * (‖z‖ ^ (n + 1) * ((n : ℝ) + 1) ^ 2) := by ring
        _ ≤ 3 * π ^ 3 * x ^ 3 / 2 * (8 / δ ^ 2 * q2 ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    calc 3 * π ^ 3 * x ^ 3 / 2 * (8 / δ ^ 2) * ∑ i ∈ Finset.range M, q2 ^ (i + 1)
        ≤ 3 * π ^ 3 * x ^ 3 / 2 * (8 / δ ^ 2) * (1 / (1 - q2)) :=
          mul_le_mul_of_nonneg_left (n50_p343_geom_le hq20 hq21 M) (by positivity)
      _ = _ := by field_simp; ring
  -- the tails
  have hq1' : 0 < 1 - q := by linarith
  have hqM : q ^ (M + 1) ≤ 384 * x ^ 4 / δ ^ 4 := n50_p343_exp_pow_le_four hδ hx0 hM2
  have hgs := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ (M + 1))
  have hT : ‖(∑' k, f (k + M)) / c‖ ≤ 192 / (π * δ ^ 4 * (1 - q)) * x ^ 3 := by
    have h1 : ‖∑' k, f (k + M)‖ ≤ q ^ (M + 1) * (1 - q)⁻¹ :=
      tsum_of_norm_bounded hgs fun k ↦ (hfb (k + M)).trans_eq (by ring)
    rw [norm_div, hcn, div_le_iff₀ (by positivity)]
    calc ‖∑' k, f (k + M)‖ ≤ q ^ (M + 1) * (1 - q)⁻¹ := h1
      _ ≤ 384 * x ^ 4 / δ ^ 4 * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_right hqM (inv_nonneg.2 hq1'.le)
      _ = _ := by field_simp; ring
  have hT0 : ‖c / 24 * ∑' k, z ^ (k + M + 1)‖ ≤ 8 * π / (δ ^ 4 * (1 - q)) * x ^ 3 := by
    have h1 : ‖∑' k, z ^ (k + M + 1)‖ ≤ q ^ (M + 1) * (1 - q)⁻¹ :=
      tsum_of_norm_bounded hgs fun k ↦ by
        rw [norm_pow]; exact (hzn _).trans_eq (by ring)
    rw [norm_mul, norm_div, hcn, Complex.norm_ofNat]
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    calc 2 * π * x / 24 * ‖∑' k, z ^ (k + M + 1)‖
        ≤ 2 * π * x / 24 * (384 * x ^ 4 / δ ^ 4 * (1 - q)⁻¹) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hqM
            (inv_nonneg.2 hq1'.le))) (by positivity)
      _ = 32 * π / (δ ^ 4 * (1 - q)) * x ^ 3 * x ^ 2 := by field_simp; ring
      _ ≤ 32 * π / (δ ^ 4 * (1 - q)) * x ^ 3 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = _ := by ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_add₃_le (a := fadInt x u ((M : ℝ) + 1 / 2))
    (b := ∑ n ∈ Finset.range M, (fadRes x u (n + 1) + f n / c - c / 24 * z ^ (n + 1)))
    (c := (∑' k, f (k + M)) / c)
  have eC : n50_p343_C2 δ * x ^ 3 = 24576 / (π * δ ^ 4) * x ^ 3 +
      192 / (π * δ ^ 4 * (1 - q)) * x ^ 3 + 8 * π / (δ ^ 4 * (1 - q)) * x ^ 3 +
      12 * π ^ 3 / (δ ^ 2 * (1 - q2)) * x ^ 3 := by
    rw [n50_p343_C2, hq, hq2]; ring
  rw [eC]
  linarith

/-- **v252 Lemma P343 (1) for `K ≤ 2`**: for every `δ > 0` there is `C_δ > 0` such that for every
real `x = 1/X` with `X ≥ 2`, `t = −2πix`, and every `u` with `Re u ≤ −δ` and `|Im u| ≤ π`,
`−Λ(u) = Li₂(−e^u)/t + E₁` and `−Λ(u) = Li₂(−e^u)/t + (B₂(½)/2!)·t·Li₀(−e^u) + E₂` with
`|E₁| ≤ C_δ|t|`, `|E₂| ≤ C_δ|t|³`.

[formalises: v252 Lemma P343 (1 for K ≤ 2 and |Im u| ≤ π)]

Scope: `Λ(u) = fadInt x u (1/2)`, Faddeev's integral over the line `Im σ = ½` (the text writes
`ℝ + i0`; every `0 < c < 1` gives the same value), `Li₂ = V210.Li2` (the series `Σ zⁿ/n²`),
`Li₀(z) = z/(1 − z)`, and `B₂(½)/2! = −1/24` is written out. Only `K = 1` and `K = 2` of part
(1), and only `|Im u| ≤ π`: for `π < |Im u| ≤ 3π` the text uses the analytic continuation of `Λ`
by the functional equation, but `fadInt` (an integral over a line) diverges for
`|Im u| ≥ π(1 + x)`, so that range has no counterpart for `fadInt`. Part (2) needs the inversion
relation of `Λ`, which is not formalised. The constants are explicit (`n50_p343_one_explicit`,
`n50_p343_two_explicit`): `‖E₁‖ ≤ n50_p343_C δ·x`, `‖E₂‖ ≤ n50_p343_C2 δ·x³`. -/
theorem n50_p343_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℂ, u.re ≤ -δ → |u.im| ≤ π →
      ‖-fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) -
          V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))‖ ≤
        C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ∧
      ‖-fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) -
          (V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) +
            -(1 / 24) * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) * (-cexp u / (1 - -cexp u)))‖ ≤
        C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ 3 := by
  have hpi := Real.pi_pos
  refine ⟨max (n50_p343_C δ / (2 * π)) (n50_p343_C2 δ / (2 * π) ^ 3),
    lt_max_of_lt_left (div_pos (n50_p343_C_pos hδ) (by positivity)), fun X hX u hre him ↦ ?_⟩
  have hx0 : 0 < X⁻¹ := inv_pos.2 (by linarith)
  have hx : X⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hX
  have h1 := n50_p343_one_explicit hδ hx0 hx hre him
  have h2 := n50_p343_two_explicit hδ hx0 hx hre him
  have hcn : ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ = 2 * π * X⁻¹ := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hx0]
    ring
  rw [hcn]
  constructor
  · rw [show -fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) -
        V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) =
        -(fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) +
          V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) by ring, norm_neg]
    calc _ ≤ n50_p343_C δ * X⁻¹ := h1
      _ = n50_p343_C δ / (2 * π) * (2 * π * X⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [show -fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) -
        (V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) +
          -(1 / 24) * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) * (-cexp u / (1 - -cexp u))) =
        -(fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) +
          V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) -
          (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) / 24 * (-cexp u / (1 - -cexp u))) by ring, norm_neg]
    calc _ ≤ n50_p343_C2 δ * X⁻¹ ^ 3 := h2
      _ = n50_p343_C2 δ / (2 * π) ^ 3 * (2 * π * X⁻¹) ^ 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MockTheta.N50
