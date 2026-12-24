module

public import MockTheta.N62GHeight
import Mathlib.Tactic

/-!
# v19 §5: the integrand on `Γ` at complex `x` (condition (L2))

Notation of v19 §1–§2: `x ≠ 0`, `b = √x` (`z9_b`), `t = −2πix`, `y = w/(2πb)`,
`F(w) = n54_s_F x (a/b) w = e^{−πiy² + 2πay/b}·(1/Φ_b)(y)` the integrand of `I(a/b)` in the
variable `w` (`1/Φ_b = n34_e_iPhi`), `Ψ = n29_Psi x (1/2)` the continuation of `1/Φ_b` by the
functional equation, `V = n51_gV (1/2)`.

* `n62_g_good`: points with `Im w > −π` are not poles of `Ψ` (`Re x > 0`);
* `n62_g_F_eq`: `F(w) = e^{(−w²/2 − 2πiaw)/t}·Ψ(y)` for `Im w > −π`;
* `n62_g_Psi_up`: Lemma B (iii) in the form needed off the ray: for `Re w ≤ 0`, `Im w ≥ −π` and
  `Re((w − iπ)/x) ≤ 0`, `|Ψ(y)| ≤ e^{63π}·2^N·|e^{Li₂(−e^w)/t}|`, `N ≤ Im w/(2π) + ½`;
* `n62_g_bound`: (L2) on `Γ`, `|F(γ(s))| ≤ e^{63π + 1}·e^{|s|}·|e^{V(γ(s))/t}|` for `a = −½`,
  from Lemma B (iii) with `δ₁ = 30°` on `Γ₁` and Lemma B (i) on `Γ₂ ∪ Γ₃`;
* `n62_g_near`: (L2) near the saddle, `|F(γ(s)) − e^{V(γ(s))/t}| ≤ C|t|·|e^{V(γ(s))/t}|` for
  `|s| ≤ π/6` (Lemma B (ii) with `ε₁ = π/6`);
* `n62_g_F_cone`: for fixed `x` with `Im x > 0`, a Gaussian bound
  `|F(w)| ≤ K·e^{Re w}` on the cone `Re w ≤ 0`, `0 ≤ Im w ≤ 2|Re w|` (used to move the contour).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N47 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N54 QSeries.Analytic

/-- Points with `Im w > −π` are not poles of `Ψ` at `y = w/(2πb)` (`Re x > 0`). -/
lemma n62_g_good {x : ℂ} (hx : 0 < x.re) {w : ℂ} (hw : -π < w.im) :
    n29_good x (w / (2 * π * z9_b x)) := by
  intro m n h
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : w = -(2 * π * I * (((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * x)) := by
    have : w = 2 * π * z9_b x * (w / (2 * π * z9_b x)) := by field_simp
    rw [this, h]
    generalize z9_b x = b at hb hb2 ⊢
    rw [← hb2]; field_simp
  have him : w.im = -(2 * π * ((m + 1 / 2) + (n + 1 / 2) * x.re)) := by
    rw [e]; simp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [him] at hw
  nlinarith [Real.pi_pos, mul_nonneg hn hx.le]

/-- The Gaussian factor: `−πiy² + 2πay/b = (−w²/2 − 2πiaw)/t` at `y = w/(2πb)`. -/
lemma n62_g_gauss {x : ℂ} (hx : 0 < x.re) (a w : ℂ) :
    -(π * I * (w / (2 * π * z9_b x)) ^ 2) + 2 * π * (a / z9_b x) * (w / (2 * π * z9_b x)) =
      (-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x) := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  generalize z9_b x = b at hb hb2 ⊢
  subst hb2
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `F(w) = e^{(−w²/2 − 2πiaw)/t}·Ψ(y)` for `Im w > −π`. -/
lemma n62_g_F_eq {x : ℂ} (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) (a : ℂ) {w : ℂ}
    (hw : -π < w.im) :
    n54_s_F x (a / z9_b x) w = cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
      n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) := by
  unfold n54_s_F
  rw [n34_e_iPhi_eq_Psi hx (c := 1 / 2) (by norm_num) (by norm_num) hcx (n62_g_good hx hw),
    n62_g_gauss hx]

/-- `e^{(−w²/2 + iπw)/t}·e^{Li₂(−e^w)/t} = e^{V(w)/t}`. -/
lemma n62_g_expV (x w : ℂ) :
    cexp ((-(w ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * w) / (-2 * π * I * x)) *
      cexp (Li2c (-cexp w) / (-2 * π * I * x)) = cexp (n51_gV (1 / 2) w / (-2 * π * I * x)) := by
  rw [← Complex.exp_add]; congr 1; simp only [n51_gV]; push_cast; ring

/-- **Lemma B (iii) off the ray**: for `Re w ≤ 0`, `Im w ≥ −π`, `Re((w − iπ)/x) ≤ 0`
(`Im x ≥ 0`, `|arg x| ≤ 60°`): `|Ψ(y)| ≤ e^{63π}·2^N·|e^{Li₂(−e^w)/t}|`, `N = n29_N w`,
`0 ≤ N ≤ Im w/(2π) + ½`. -/
theorem n62_g_Psi_up {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 ≤ x.im) {w : ℂ} (hre : w.re ≤ 0) (him : -π ≤ w.im)
    (hc : ((w - π * I) / x).re ≤ 0) :
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
      Real.exp (63 * π) * 2 ^ (n29_N w).toNat * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
      0 ≤ n29_N w ∧ (n29_N w : ℝ) ≤ w.im / (2 * π) + 1 / 2 := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hb := n29_b_ne hxr
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hN0 : 0 ≤ n29_N w := by
    rw [n29_N, Int.le_floor]
    push_cast
    have : 0 ≤ (w.im + π) / (2 * π) := div_nonneg (by linarith) (by positivity)
    rw [add_div] at this
    have e : π / (2 * π) = 1 / 2 := by field_simp
    linarith
  have hN2 : (n29_N w : ℝ) ≤ w.im / (2 * π) + 1 / 2 := Int.floor_le _
  refine ⟨?_, hN0, hN2⟩
  have hw' : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  rw [n29_Psi, hw', n29_T, n29_P, ite_eq_left hN0, norm_mul]
  set N := n29_N w
  set w' := w - 2 * π * I * N
  have hspec := n29_N_spec w
  have hw'im : |w'.im| ≤ π := by
    have : w'.im = w.im - 2 * π * N := by simp [w']
    rw [abs_le, this]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : w'.re ≤ 0 := by
    have : w'.re = w.re := by simp [w']
    rw [this]; exact hre
  have hexp : cexp w' = cexp w := by
    simp only [w']
    rw [Complex.exp_sub, show 2 * (π : ℂ) * I * N = N * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have h1 := n49_B_left hx0 hx hcone hw're hw'im
  rw [hexp] at h1
  have hIx : 0 ≤ (I / x).re := by
    rw [div_re]; simp only [I_re, I_im, zero_mul, zero_div, one_mul, zero_add]
    exact div_nonneg hxi (normSq_nonneg _)
  have hf : ∀ j : ℕ, ‖n29_f x w (j : ℤ)‖ ≤ 2 := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hre' : ((w - 2 * π * I * ((j : ℤ) : ℂ) - π * I) / x).re ≤ 0 := by
      have e : (w - 2 * π * I * ((j : ℤ) : ℂ) - π * I) / x =
          (w - π * I) / x - ((2 * π * j : ℝ) : ℂ) * (I / x) := by
        push_cast; ring
      rw [e, sub_re, re_ofReal_mul]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * j) hIx]
    rw [n29_f]
    calc ‖1 + cexp ((w - 2 * π * I * ((j : ℤ) : ℂ) - π * I) / x)‖
        ≤ ‖(1 : ℂ)‖ + ‖cexp ((w - 2 * π * I * ((j : ℤ) : ℂ) - π * I) / x)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, Complex.norm_exp]
          gcongr
          exact Real.exp_le_one_iff.2 hre'
      _ = 2 := by norm_num
  have hP : ‖∏ j ∈ Finset.range N.toNat, n29_f x w (j : ℤ)‖ ≤ 2 ^ N.toNat := by
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ j ∈ Finset.range N.toNat, ‖n29_f x w (j : ℤ)‖ ≤ ∏ _j ∈ Finset.range N.toNat, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hf j)
      _ = 2 ^ N.toNat := by simp
  calc ‖cexp (-fadInt x w' (1 / 2))‖ * ‖∏ j ∈ Finset.range N.toNat, n29_f x w (j : ℤ)‖ ≤
        (Real.exp (21 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) * 2 ^ N.toNat :=
        mul_le_mul h1 hP (norm_nonneg _) (by positivity)
    _ ≤ Real.exp (63 * π) * 2 ^ N.toNat * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
        rw [mul_right_comm, mul_comm (Real.exp (21 * π))]
        rw [mul_comm (Real.exp (63 * π))]
        gcongr; linarith

/-- `2^n ≤ e^n`. -/
lemma n62_g_two_pow_le (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

/-- **(L2) on `Γ`**: `|F(γ(s))| ≤ e^{63π + 1}·e^{|s|}·|e^{V(γ(s))/t}|` (`a = −½`). -/
theorem n62_g_bound {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) (s : ℝ) :
    ‖n54_s_F x ((-1 / 2 : ℂ) / z9_b x) (n62_g_gam s)‖ ≤
      Real.exp (63 * π + 1) * Real.exp |s| *
        ‖cexp (n51_gV (1 / 2) (n62_g_gam s) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have harg' : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg
  have hcone := n49_cone_of_arg harg'
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hxi : 0 ≤ x.im := Complex.arg_nonneg_iff.1 harg0
  have hE : 1 ≤ Real.exp 1 * Real.exp |s| := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
  set t : ℂ := -2 * π * I * x
  rcases le_or_gt s (-(π / 3)) with h1 | h1
  · -- `Γ₁`: Lemma B (iii) with `δ₁ = π/6`
    set ρ := -(π / 3) - s with hρ
    have hρ0 : 0 ≤ ρ := by linarith
    rw [(n62_g_gam_G1 h1).1, ← hρ]
    have hB := n49_lemmaB_iii_cone hx0 hx harg' hxi (δ₁ := π / 6) (ρ := ρ) (by positivity)
      (by linarith) hρ0
    simp only [n62_g_d_exp] at hB
    obtain ⟨hB, -, hN⟩ := hB
    have him : -π < (π * I + ρ * n62_g_d).im := by
      simp [n62_g_d_re, n62_g_d_im]; nlinarith
    rw [n62_g_F_eq hxr hcx (-1 / 2) him, norm_mul]
    have h2 : (2 : ℝ) ^ (n29_N (π * I + ρ * n62_g_d)).toNat ≤ Real.exp 1 * Real.exp |s| := by
      refine (n62_g_two_pow_le _).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h0 : (0 : ℤ) ≤ n29_N (π * I + ρ * n62_g_d) := by
        have : (1 : ℝ) ≤ n29_N (π * I + ρ * n62_g_d) := by
          have := (n49_lemmaB_iii_cone hx0 hx harg' hxi (δ₁ := π / 6) (ρ := ρ) (by positivity)
            (by linarith) hρ0).2.1
          simp only [n62_g_d_exp] at this
          exact_mod_cast this
        exact_mod_cast (by linarith : (0 : ℝ) ≤ n29_N (π * I + ρ * n62_g_d))
      have e : ((n29_N (π * I + ρ * n62_g_d)).toNat : ℝ) = n29_N (π * I + ρ * n62_g_d) := by
        exact_mod_cast Int.toNat_of_nonneg h0
      rw [e]
      have hs : ρ ≤ |s| := by rw [abs_of_neg (by linarith)]; linarith
      have : ρ / (2 * π) ≤ ρ := div_le_self hρ0 (by linarith [Real.pi_gt_three])
      linarith
    calc ‖cexp ((-((π * I + ρ * n62_g_d) ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) *
          (π * I + ρ * n62_g_d)) / t)‖ * ‖n29_Psi x (1 / 2) ((π * I + ρ * n62_g_d) /
          (2 * π * z9_b x))‖
        ≤ ‖cexp ((-((π * I + ρ * n62_g_d) ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) *
          (π * I + ρ * n62_g_d)) / t)‖ * (Real.exp (63 * π) * (Real.exp 1 * Real.exp |s|) *
          ‖cexp (Li2c (-cexp (π * I + ρ * n62_g_d)) / t)‖) := by
          gcongr
          refine hB.trans ?_
          gcongr
      _ = Real.exp (63 * π + 1) * Real.exp |s| *
          ‖cexp (n51_gV (1 / 2) (π * I + ρ * n62_g_d) / t)‖ := by
          rw [← n62_g_expV, norm_mul, Real.exp_add]; ring
  · -- `Γ₂ ∪ Γ₃`: Lemma B (i)
    have hs : |(n62_g_gam s).im| < π := by
      rcases le_or_gt s (2 * π / 3) with h2 | h2
      · rw [(n62_g_gam_G2 h1 h2).1, mul_comm, I_mul_im, ofReal_re, abs_lt]
        constructor <;> linarith
      · rw [(n62_g_gam_G3 h2).1]; simp [hpi]
    rw [show ((-1 / 2 : ℂ)) = ((-1 / 2 : ℂ)) from rfl, n54_s_F_strip hxr hcx _ hs, norm_mul]
    have hB : ‖cexp (-fadInt x (n62_g_gam s) (1 / 2))‖ ≤
        Real.exp (63 * π) * ‖cexp (Li2c (-cexp (n62_g_gam s)) / t)‖ :=
      n49_lemmaB_i_cone hx0 hx hcone hs.le
    have hN := norm_nonneg (cexp (Li2c (-cexp (n62_g_gam s)) / t))
    have hE0 := Real.exp_pos (63 * π)
    calc ‖cexp ((-(n62_g_gam s ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * n62_g_gam s) / t)‖ *
          ‖cexp (-fadInt x (n62_g_gam s) (1 / 2))‖
        ≤ ‖cexp ((-(n62_g_gam s ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * n62_g_gam s) / t)‖ *
          (Real.exp (63 * π) * (Real.exp 1 * Real.exp |s|) *
            ‖cexp (Li2c (-cexp (n62_g_gam s)) / t)‖) := by
          gcongr
          refine hB.trans ?_
          nlinarith [mul_nonneg hE0.le hN]
      _ = Real.exp (63 * π + 1) * Real.exp |s| *
          ‖cexp (n51_gV (1 / 2) (n62_g_gam s) / t)‖ := by
          rw [← n62_g_expV, norm_mul, Real.exp_add]; ring

/-- **(L2) near the saddle**: `|F(γ(s)) − e^{V(γ(s))/t}| ≤ C|t|·|e^{V(γ(s))/t}|` for
`|s| ≤ π/6` (`a = −½`). -/
theorem n62_g_near : ∃ C > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → ‖x‖ ≤ 2 * x.re → ∀ s : ℝ,
    |s| ≤ π / 6 →
    ‖n54_s_F x ((-1 / 2 : ℂ) / z9_b x) (n62_g_gam s) -
        cexp (n51_gV (1 / 2) (n62_g_gam s) / (-2 * π * I * x))‖ ≤
      C * ‖(-2 * π * I * x : ℂ)‖ * ‖cexp (n51_gV (1 / 2) (n62_g_gam s) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hB⟩ := n49_lemmaB_ii_cone (ε := π / 6) (by positivity)
  refine ⟨C, hC, fun x hx0 hx hcone s hs ↦ ?_⟩
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  rw [(n62_g_gam_near hs).1]
  set w := Complex.log (cexp (2 * π * I / 3)) - I * s
  have hwim : w.im = 2 * π / 3 - s := by
    simp only [w, sub_im, n51_gm_half_log, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    simp
  rw [abs_le] at hs
  have hs1 : |w.im| < π := by rw [hwim, abs_lt]; constructor <;> linarith
  have hs2 : |w.im| ≤ π - π / 6 := by rw [hwim, abs_le]; constructor <;> linarith
  set t : ℂ := -2 * π * I * x
  rw [n54_s_F_strip hxr hcx _ hs1, ← n62_g_expV, ← mul_sub, norm_mul, norm_mul (cexp _)]
  have := hB x hx0 hx hcone w hs2
  calc ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * w) / t)‖ *
        ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / t)‖
      ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * w) / t)‖ *
        (C * ‖t‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by gcongr
    _ = _ := by ring

/-- `−σU² + λU ≤ −U + (λ + 1)²/(4σ)`. -/
lemma n62_g_quad_le {σ l U : ℝ} (hσ : 0 < σ) :
    -(σ * U ^ 2) + l * U ≤ -U + (l + 1) ^ 2 / (4 * σ) := by
  have h : 0 ≤ σ * (U - (l + 1) / (2 * σ)) ^ 2 := by positivity
  have e : σ * (U - (l + 1) / (2 * σ)) ^ 2 = σ * U ^ 2 - (l + 1) * U + (l + 1) ^ 2 / (4 * σ) := by
    field_simp; ring
  linarith

/-- **A Gaussian bound on the left cone** for fixed `x` with `Im x > 0`, `5·Im x ≤ Re x`:
`|F(w)| ≤ K·e^{Re w}` for `Re w ≤ 0`, `0 ≤ Im w ≤ 2|Re w|`, any `a`. -/
theorem n62_g_F_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 < x.im) (h5 : 5 * x.im ≤ x.re) (a : ℂ) :
    ∃ K : ℝ, ∀ w : ℂ, w.re ≤ 0 → 0 ≤ w.im → w.im ≤ 2 * -w.re →
      ‖n54_s_F x (a / z9_b x) w‖ ≤ K * Real.exp w.re := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxn : x.re ≤ ‖x‖ := re_le_norm x
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  set σ := x.im / (4 * π * ‖x‖ ^ 2) with hσ
  have hσ0 : 0 < σ := by positivity
  set l := 6 * ‖a‖ / ‖x‖ + 2 with hl
  set c₀ := π ^ 2 / 6 / (2 * π * ‖x‖) with hc₀
  refine ⟨Real.exp (63 * π + 1 + c₀ + (l + 1) ^ 2 / (4 * σ)), fun w hre him0 him1 ↦ ?_⟩
  set U := -w.re with hU
  have hU0 : 0 ≤ U := by linarith
  have hwn : ‖w‖ ≤ 3 * U := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_nonpos hre, abs_of_nonneg him0] at this
    linarith
  set t : ℂ := -2 * π * I * x with ht
  rw [n62_g_F_eq hxr hcx a (by linarith), norm_mul]
  -- the factor `Ψ`
  have hc : ((w - π * I) / x).re ≤ 0 := by
    rw [div_re]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
      mul_one, sub_zero, add_zero]
    rw [← add_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
    nlinarith
  obtain ⟨hP, hN0, hN⟩ := n62_g_Psi_up hx0 hx harg hxi.le hre (by linarith) hc
  have h2 : (2 : ℝ) ^ (n29_N w).toNat ≤ Real.exp (2 * U + 1) := by
    refine (n62_g_two_pow_le _).trans (Real.exp_le_exp.2 ?_)
    have e : ((n29_N w).toNat : ℝ) = n29_N w := by exact_mod_cast Int.toNat_of_nonneg hN0
    rw [e]
    have : w.im / (2 * π) ≤ w.im := div_le_self him0 (by linarith)
    linarith
  have hL : ‖cexp (Li2c (-cexp w) / t)‖ ≤ Real.exp c₀ := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
    have hz : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
    rw [norm_div, ht, n54_s_norm_t]
    exact div_le_div_of_nonneg_right (n53_vl_norm_le hz) (by positivity)
  -- the Gaussian factor
  have hG : ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / t)‖ ≤
      Real.exp (-(σ * U ^ 2) + (l - 2) * U) := by
    rw [Complex.norm_exp, ht, n54_s_re_div _ hx0]
    refine Real.exp_le_exp.2 ?_
    set L : ℂ := -(2 * π * I * a * w) with hLd
    have hLn : ‖L‖ ≤ 2 * π * ‖a‖ * (3 * U) := by
      rw [hLd, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]
      have := norm_nonneg a
      nlinarith [mul_le_mul_of_nonneg_left hwn (by positivity : (0 : ℝ) ≤ 2 * π * ‖a‖)]
    have hLr := (le_abs_self _).trans (abs_re_le_norm L)
    have hLi := (neg_abs_le _).trans' (neg_le_neg ((abs_im_le_norm L)))
    have e : -(w ^ 2 / 2) - 2 * π * I * a * w = -(w ^ 2 / 2) + L := by rw [hLd]; ring
    rw [e]
    have hre2 : (-(w ^ 2 / 2) + L).re = (w.im ^ 2 - w.re ^ 2) / 2 + L.re := by
      simp [sq]; ring
    have him2 : (-(w ^ 2 / 2) + L).im = -(w.re * w.im) + L.im := by
      simp [sq]; ring
    rw [hre2, him2, div_le_iff₀ (by positivity)]
    have hσe : σ * U ^ 2 * (2 * π * ‖x‖ ^ 2) = x.im * U ^ 2 / 2 := by
      rw [hσ]; field_simp; ring
    have hle : (l - 2) * U * (2 * π * ‖x‖ ^ 2) = 12 * π * ‖a‖ * ‖x‖ * U := by
      rw [hl]; field_simp; ring
    rw [add_mul, neg_mul, hσe, hle]
    have hwre : w.re = -U := by rw [hU]; ring
    rw [hwre]
    set Y := w.im
    have hY : Y ^ 2 ≤ 2 * U * Y := by nlinarith
    have hUY : 0 ≤ U * Y := mul_nonneg hU0 him0
    have hb1 : x.im * Y ^ 2 / 2 ≤ x.re * (U * Y) := by
      nlinarith [mul_le_mul_of_nonneg_left hY hxi.le, mul_le_mul_of_nonneg_left h5 hUY]
    have hq1 : x.im * L.re ≤ x.im * ‖L‖ := mul_le_mul_of_nonneg_left hLr hxi.le
    have hq2 : -(x.re * L.im) ≤ x.re * ‖L‖ := by
      have h1 := abs_im_le_norm L
      have h2 := neg_abs_le L.im
      have h3 : -L.im ≤ ‖L‖ := by linarith
      have := mul_le_mul_of_nonneg_left h3 hxr.le
      linarith
    have hq3 : (x.im + x.re) * ‖L‖ ≤ 2 * ‖x‖ * (2 * π * ‖a‖ * (3 * U)) :=
      mul_le_mul (by linarith) hLn (norm_nonneg _) (by positivity)
    have e2 : x.im * ((Y ^ 2 - (-U) ^ 2) / 2 + L.re) - x.re * (-(-U * Y) + L.im) =
        -(x.im * U ^ 2 / 2) + (x.im * Y ^ 2 / 2 - x.re * (U * Y)) +
          (x.im * L.re - x.re * L.im) := by ring
    rw [e2]
    have e3 : 2 * ‖x‖ * (2 * π * ‖a‖ * (3 * U)) = 12 * π * ‖a‖ * ‖x‖ * U := by ring
    linarith
  have hq := n62_g_quad_le (σ := σ) (l := l) (U := U) hσ0
  calc ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / t)‖ *
        ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖
      ≤ Real.exp (-(σ * U ^ 2) + (l - 2) * U) *
        (Real.exp (63 * π) * Real.exp (2 * U + 1) * Real.exp c₀) := by
        gcongr
        refine hP.trans ?_
        gcongr
    _ = Real.exp (63 * π + 1 + c₀ + (-(σ * U ^ 2) + l * U)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (63 * π + 1 + c₀ + (l + 1) ^ 2 / (4 * σ)) * Real.exp w.re := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [hU] at hq
        linarith

end MockTheta.N62
