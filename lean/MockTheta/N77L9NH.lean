module

public import MockTheta.N74NP95
public import MockTheta.N77L9MBulk
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v121 Theorem 124, Step 5, on the ray `α = 9/10`: the theta quotients `ℋ(±1)`, `ℋ(±1/p)`

A copy of `MockTheta.N74NH` for the ray `x = ρe^{iε}`, `ε = π/2 − 9/10` (`n77_l9_xr`). By Lemma P95
(iii) (`n65e_F_sub_Ft`), for `0 < |p| < 1` and `q = p²`:
`ℋ(1) = 2(1 − p)(−q; q)∞²(q; q)∞/((p; q)∞(−p; q)∞)`,
`ℋ(1/p) = (1 − p)(−p; q)∞²(q; q)∞/((p; q)∞(−q; q)∞)`, `ℋ(−1) = 0`,
`ℋ(−1/p) = (1 − p)(p; q)∞²(q; q)∞/((p; q)∞(q; q)∞)` (`n77_l9_n_H_one`, …).

On the ray (`h = |t| = 2πρ`, `z = e^{−9i/10}`, `s = Re z = cos(9/10)`, `p = −e^{−hz/2}`) the four
infinite products are `∏(1 ∓ e^{−(j+σ)hz})` with `σ ∈ {½, 1}`, and Lemma P102 (i) with `m = ∞`
(`n74_k_P102_i`) gives, with `V = (π²/12)·s`, `B = C·log(1/h)`:
`|ℋ(1)|, |ℋ(−1/p)| ≤ 4·e^{V/h + 5B}` and `|ℋ(1/p)| ≤ 2·e^{−8V/h + 5B}` (`n77_l9_n_H_bounds`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

open MockTheta.V118C MockTheta.N65 QSeries.Analytic

/-! ### The special values for `0 < |p| < 1` -/

section general

variable {p : ℂ}

lemma n77_l9_n_p2_lt (hp : ‖p‖ < 1) : ‖p ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by norm_num)

lemma n77_l9_n_P_ne (hp : ‖p‖ < 1) {y : ℂ} (hy : 1 ≤ ‖y‖) : n65e_P p y ≠ 0 :=
  n65e_P_ne_of_norm hp (hp.trans_le hy)

lemma n77_l9_n_H_one (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n74_n_H p 1 = (1 - p) * (qPochhammerInf (-p ^ 2) (p ^ 2) *
      (2 * qPochhammerInf (-p ^ 2) (p ^ 2)) * qPochhammerInf (p ^ 2) (p ^ 2)) /
        (qPochhammerInf p (p ^ 2) * qPochhammerInf (-p) (p ^ 2)) := by
  have hP := n77_l9_n_P_ne hp (y := 1) (by simp)
  rw [n74_n_H, n65e_F_sub_Ft hp hp0 one_ne_zero hP, n65e_j, n65e_P]
  have hq0 : p ^ 2 ≠ 0 := pow_ne_zero _ hp0
  have e1 : -(1 : ℂ) * p ^ 2 = -p ^ 2 := by ring
  have e2 : p ^ 2 / -p ^ 2 = -1 := by field_simp
  have e3 : -p / (1 : ℂ) = -p := by ring
  have e4 := qPochhammerInf_eq_one_sub_mul (-1 : ℂ) (n77_l9_n_p2_lt hp)
  rw [e1, e2, e3, e4, show (-1 : ℂ) * p ^ 2 = -p ^ 2 by ring]
  ring

lemma n77_l9_n_H_inv (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n74_n_H p (1 / p) = (1 - p) * (qPochhammerInf (-p) (p ^ 2) * qPochhammerInf (-p) (p ^ 2) *
      qPochhammerInf (p ^ 2) (p ^ 2)) /
        (qPochhammerInf p (p ^ 2) * qPochhammerInf (-p ^ 2) (p ^ 2)) := by
  have hy : 1 ≤ ‖1 / p‖ := by
    rw [norm_div, norm_one, le_div_iff₀ (norm_pos_iff.2 hp0), one_mul]; exact hp.le
  have hP := n77_l9_n_P_ne hp hy
  rw [n74_n_H, n65e_F_sub_Ft hp hp0 (by simp [hp0]) hP, n65e_j, n65e_P]
  have e1 : -(1 / p) * p ^ 2 = -p := by field_simp
  have e2 : p ^ 2 / -p = -p := by field_simp
  have e3 : -p / (1 / p) = -p ^ 2 := by field_simp
  rw [e1, e2, e3]

lemma n77_l9_n_H_neg_one (hp0 : p ≠ 0) (hp : ‖p‖ < 1) : n74_n_H p (-1) = 0 := by
  have hP := n77_l9_n_P_ne hp (y := -1) (by simp)
  rw [n74_n_H, n65e_F_sub_Ft hp hp0 (by norm_num) hP, n65e_j]
  have hq0 : p ^ 2 ≠ 0 := pow_ne_zero _ hp0
  have e2 : p ^ 2 / (-(-1 : ℂ) * p ^ 2) = 1 := by field_simp
  have e4 := qPochhammerInf_eq_one_sub_mul (1 : ℂ) (n77_l9_n_p2_lt hp)
  rw [e2, e4]
  simp

lemma n77_l9_n_H_neg_inv (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n74_n_H p (-1 / p) = (1 - p) * (qPochhammerInf p (p ^ 2) * qPochhammerInf p (p ^ 2) *
      qPochhammerInf (p ^ 2) (p ^ 2)) /
        (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2)) := by
  have hy : 1 ≤ ‖-1 / p‖ := by
    rw [norm_div, norm_neg, norm_one, le_div_iff₀ (norm_pos_iff.2 hp0), one_mul]; exact hp.le
  have hP := n77_l9_n_P_ne hp hy
  rw [n74_n_H, n65e_F_sub_Ft hp hp0 (by simp [hp0]) hP, n65e_j, n65e_P]
  have e1 : -(-1 / p) * p ^ 2 = p := by field_simp
  have e2 : p ^ 2 / p = p := by field_simp
  have e3 : -p / (-1 / p) = p ^ 2 := by field_simp
  rw [e1, e2, e3]

end general

/-! ### The products on the ray -/

lemma n77_l9_n_z_norm1 : ‖n77_l9_k_z‖ = 1 := n77_l9_k_z_norm

lemma n77_l9_n_p_xr (ρ : ℝ) : n74_d_p (n77_l9_xr ρ) = -n74_k_E n77_l9_k_z (π * ρ) := by
  rw [n74_d_p, n77_l9_m_xr_exp]

lemma n77_l9_n_p2_pow (ρ : ℝ) (i : ℕ) :
    (n74_d_p (n77_l9_xr ρ) ^ 2) ^ i = n74_k_E n77_l9_k_z (i * (2 * π * ρ)) := by
  rw [n77_l9_n_p_xr, neg_sq, ← pow_mul, n74_k_E_pow]; congr 1; push_cast; ring

lemma n77_l9_n_p_lt {ρ : ℝ} (hρ : 0 < ρ) : ‖n74_d_p (n77_l9_xr ρ)‖ < 1 := by
  rw [n77_l9_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
  have := n77_l9_k_s_pos; have := Real.pi_pos; positivity

lemma n77_l9_n_p_ne (ρ : ℝ) : n74_d_p (n77_l9_xr ρ) ≠ 0 := by
  rw [← norm_pos_iff, n77_l9_m_p_norm_xr]; exact Real.exp_pos _

/-- The factor `a·(p²)^j` for `a = c·p^k` on the ray. -/
lemma n77_l9_n_fac (ρ : ℝ) (j : ℕ) :
    n74_d_p (n77_l9_xr ρ) ^ 2 * (n74_d_p (n77_l9_xr ρ) ^ 2) ^ j =
      n74_k_E n77_l9_k_z ((j + 1) * (2 * π * ρ)) ∧
    n74_d_p (n77_l9_xr ρ) * (n74_d_p (n77_l9_xr ρ) ^ 2) ^ j =
      -n74_k_E n77_l9_k_z ((j + 1 / 2) * (2 * π * ρ)) := by
  constructor
  · rw [← pow_succ', n77_l9_n_p2_pow]; congr 1; push_cast; ring
  · rw [n77_l9_n_p2_pow, n77_l9_n_p_xr, neg_mul, ← n74_k_E_add]; congr 2; ring

/-- `(q; q)∞`, `(−q; q)∞`, `(p; q)∞`, `(−p; q)∞` on the ray as products `∏(1 ∓ e^{−(j+σ)hz})`. -/
lemma n77_l9_n_tprods {ρ : ℝ} (hρ : 0 < ρ) :
    qPochhammerInf (n74_d_p (n77_l9_xr ρ) ^ 2) (n74_d_p (n77_l9_xr ρ) ^ 2) =
      ∏' j : ℕ, (1 - n74_k_E n77_l9_k_z ((j + 1) * (2 * π * ρ))) ∧
    qPochhammerInf (-n74_d_p (n77_l9_xr ρ) ^ 2) (n74_d_p (n77_l9_xr ρ) ^ 2) =
      ∏' j : ℕ, (1 + n74_k_E n77_l9_k_z ((j + 1) * (2 * π * ρ))) ∧
    qPochhammerInf (n74_d_p (n77_l9_xr ρ)) (n74_d_p (n77_l9_xr ρ) ^ 2) =
      ∏' j : ℕ, (1 + n74_k_E n77_l9_k_z ((j + 1 / 2) * (2 * π * ρ))) ∧
    qPochhammerInf (-n74_d_p (n77_l9_xr ρ)) (n74_d_p (n77_l9_xr ρ) ^ 2) =
      ∏' j : ℕ, (1 - n74_k_E n77_l9_k_z ((j + 1 / 2) * (2 * π * ρ))) := by
  have hq := n77_l9_n_p2_lt (n77_l9_n_p_lt hρ)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [qPochhammerInf_eq_tprod _ hq] <;> congr 1 <;> ext j
  · rw [(n77_l9_n_fac ρ j).1]
  · rw [neg_mul, (n77_l9_n_fac ρ j).1, sub_neg_eq_add]
  · rw [(n77_l9_n_fac ρ j).2, sub_neg_eq_add]
  · rw [neg_mul, (n77_l9_n_fac ρ j).2, neg_neg]

/-- Upper bound from `|log‖X‖ + a| ≤ B`. -/
lemma n77_l9_n_log_up {X : ℂ} {a B : ℝ} (h : |Real.log ‖X‖ + a| ≤ B) :
    ‖X‖ ≤ Real.exp (-a + B) := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [norm_zero]; exact (Real.exp_pos _).le
  · rw [← Real.exp_log (norm_pos_iff.2 hX)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])

/-- Lower bound from `|log‖X‖ + a| ≤ B`, `X ≠ 0`. -/
lemma n77_l9_n_log_low {X : ℂ} {a B : ℝ} (hX : X ≠ 0) (h : |Real.log ‖X‖ + a| ≤ B) :
    Real.exp (-a - B) ≤ ‖X‖ := by
  rw [← Real.exp_log (norm_pos_iff.2 hX)]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1])

/-- Lemma P102 (i) with `m = ∞` for the four products on the ray, `h = 2πρ ≤ e^{−1}`. -/
lemma n77_l9_n_inf_bounds {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) :
    let p := n74_d_p (n77_l9_xr ρ)
    let h := 2 * π * ρ
    let B := n74_k_C n77_l9_k_z * Real.log (1 / h)
    let V := π ^ 2 / 12 * n77_l9_k_s
    (‖qPochhammerInf (p ^ 2) (p ^ 2)‖ ≤ Real.exp (-(2 * (V / h)) + B) ∧
      Real.exp (-(2 * (V / h)) - B) ≤ ‖qPochhammerInf (p ^ 2) (p ^ 2)‖) ∧
    (‖qPochhammerInf (-p) (p ^ 2)‖ ≤ Real.exp (-(2 * (V / h)) + B) ∧
      Real.exp (-(2 * (V / h)) - B) ≤ ‖qPochhammerInf (-p) (p ^ 2)‖) ∧
    (‖qPochhammerInf (-p ^ 2) (p ^ 2)‖ ≤ Real.exp (V / h + B) ∧
      Real.exp (V / h - B) ≤ ‖qPochhammerInf (-p ^ 2) (p ^ 2)‖) ∧
    (‖qPochhammerInf p (p ^ 2)‖ ≤ Real.exp (V / h + B) ∧
      Real.exp (V / h - B) ≤ ‖qPochhammerInf p (p ^ 2)‖) := by
  intro p h B V
  have hpi := Real.pi_pos
  have hh0 : 0 < h := by positivity
  have hp := n77_l9_n_p_lt hρ
  have hp0 := n77_l9_n_p_ne ρ
  have hP := (n74_k_P102_i n77_l9_n_z_norm1 n77_l9_k_zre_pos).1 h hh0 hh1
  obtain ⟨-, i1m, i1p⟩ := hP 1 (by simp)
  obtain ⟨-, ihm, ihp⟩ := hP (1 / 2) (by simp)
  obtain ⟨t1, t2, t3, t4⟩ := n77_l9_n_tprods hρ
  rw [n77_l9_k_z_re] at i1m i1p ihm ihp
  have ea : π ^ 2 / 6 * n77_l9_k_s / h = 2 * (V / h) := by simp only [V]; ring
  have eb : -(π ^ 2 / 12) * n77_l9_k_s / h = -(V / h) := by simp only [V]; ring
  rw [ea] at i1m ihm
  rw [eb] at i1p ihp
  -- nonvanishing
  have n1 : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := n65e_p2inf_ne hp
  have n3 : qPochhammerInf p (p ^ 2) ≠ 0 := n65e_pinf_ne hp
  have n2 : qPochhammerInf (-p ^ 2) (p ^ 2) ≠ 0 := by
    have := n77_l9_n_P_ne hp (y := 1 / p) (by
      rw [norm_div, norm_one, le_div_iff₀ (norm_pos_iff.2 hp0), one_mul]; exact hp.le)
    rw [n65e_P, show -p / (1 / p) = -p ^ 2 by field_simp] at this
    exact this
  have n4 : qPochhammerInf (-p) (p ^ 2) ≠ 0 := by
    have := n77_l9_n_P_ne hp (y := 1) (by simp)
    rw [n65e_P, div_one] at this
    exact this
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [t1]; exact n77_l9_n_log_up i1m
  · have := n77_l9_n_log_low (t1 ▸ n1) i1m; rwa [← t1] at this
  · rw [t4]; exact n77_l9_n_log_up ihm
  · have := n77_l9_n_log_low (t4 ▸ n4) ihm; rwa [← t4] at this
  · rw [t2]; have := n77_l9_n_log_up i1p; rwa [neg_neg] at this
  · have := n77_l9_n_log_low (t2 ▸ n2) i1p; rwa [← t2, neg_neg] at this
  · rw [t3]; have := n77_l9_n_log_up ihp; rwa [neg_neg] at this
  · have := n77_l9_n_log_low (t3 ▸ n3) ihp; rwa [← t3, neg_neg] at this

lemma n77_l9_n_one_sub_p_le (ρ : ℝ) (hρ : 0 < ρ) : ‖1 - n74_d_p (n77_l9_xr ρ)‖ ≤ 2 := by
  have := norm_sub_le (1 : ℂ) (n74_d_p (n77_l9_xr ρ))
  rw [norm_one] at this
  linarith [n77_l9_n_p_lt hρ]

/-- **The bounds for `ℋ` on the ray**: `|ℋ(1)| ≤ 4e^{V/h + 5B}`, `|ℋ(1/p)| ≤ 2e^{−8V/h + 5B}`,
`|ℋ(−1/p)| ≤ 4e^{V/h + 5B}`, `V = (π²/12)·s`, `B = C·log(1/h)`. -/
theorem n77_l9_n_H_bounds {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) :
    let p := n74_d_p (n77_l9_xr ρ)
    let h := 2 * π * ρ
    let B := n74_k_C n77_l9_k_z * Real.log (1 / h)
    let V := π ^ 2 / 12 * n77_l9_k_s
    ‖n74_n_H p 1‖ ≤ 4 * Real.exp (V / h + 5 * B) ∧
    ‖n74_n_H p (1 / p)‖ ≤ 4 * Real.exp (-(8 * V / h) + 5 * B) ∧
    ‖n74_n_H p (-1 / p)‖ ≤ 4 * Real.exp (V / h + 5 * B) := by
  intro p h B V
  have hp := n77_l9_n_p_lt hρ
  have hp0 := n77_l9_n_p_ne ρ
  obtain ⟨⟨a1, b1⟩, ⟨a4, b4⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := n77_l9_n_inf_bounds hρ hh1
  have h1p := n77_l9_n_one_sub_p_le ρ hρ
  set A1 := qPochhammerInf (p ^ 2) (p ^ 2)
  set A2 := qPochhammerInf (-p ^ 2) (p ^ 2)
  set A3 := qPochhammerInf p (p ^ 2)
  set A4 := qPochhammerInf (-p) (p ^ 2)
  set X := V / h
  have hn := fun (a : ℂ) ↦ norm_nonneg a
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [n77_l9_n_H_one hp0 hp]
    simp only [norm_div, norm_mul, h2]
    have hD : Real.exp (X - B) * Real.exp (-(2 * X) - B) ≤ ‖A3‖ * ‖A4‖ :=
      mul_le_mul b3 b4 (Real.exp_pos _).le (hn _)
    have hN : ‖1 - p‖ * (‖A2‖ * (2 * ‖A2‖) * ‖A1‖) ≤
        2 * (Real.exp (X + B) * (2 * Real.exp (X + B)) * Real.exp (-(2 * X) + B)) := by
      gcongr
    refine (div_le_div₀ (by positivity) hN (by positivity) hD).trans (le_of_eq ?_)
    rw [show 2 * (Real.exp (X + B) * (2 * Real.exp (X + B)) * Real.exp (-(2 * X) + B)) =
      4 * (Real.exp (X + B) * Real.exp (X + B) * Real.exp (-(2 * X) + B)) by ring,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]
    congr 2; ring
  · rw [n77_l9_n_H_inv hp0 hp]
    simp only [norm_div, norm_mul]
    have hD : Real.exp (X - B) * Real.exp (X - B) ≤ ‖A3‖ * ‖A2‖ :=
      mul_le_mul b3 b2 (Real.exp_pos _).le (hn _)
    have hN : ‖1 - p‖ * (‖A4‖ * ‖A4‖ * ‖A1‖) ≤
        4 * (Real.exp (-(2 * X) + B) * Real.exp (-(2 * X) + B) * Real.exp (-(2 * X) + B)) := by
      gcongr; linarith
    refine (div_le_div₀ (by positivity) hN (by positivity) hD).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]
    congr 2; simp only [X]; ring
  · rw [n77_l9_n_H_neg_inv hp0 hp]
    simp only [norm_div, norm_mul]
    have hD : Real.exp (X - B) * Real.exp (-(2 * X) - B) ≤ ‖A3‖ * ‖A1‖ :=
      mul_le_mul b3 b1 (Real.exp_pos _).le (hn _)
    have hN : ‖1 - p‖ * (‖A3‖ * ‖A3‖ * ‖A1‖) ≤
        4 * (Real.exp (X + B) * Real.exp (X + B) * Real.exp (-(2 * X) + B)) := by
      gcongr; linarith
    refine (div_le_div₀ (by positivity) hN (by positivity) hD).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]
    congr 2; ring

end MockTheta.N77
