module

public import MockTheta.N77S17C
public import MockTheta.N77S13D
public import MockTheta.N77S14B
public import MockTheta.N77S16C
import Mathlib.Tactic

/-!
# v281 Theorem 321, the middle region `0 ≤ r ≤ a₁(ε)/|t|` on a sector

Notation: `h = |t| = 2π|x|`, `ε = arg x`, `s = sin ε`, `a = rh`, `a₁(ε) = π/(2cos ε)`,
`Z = exp(Cl₂cos ε/h)` (`= |exp(−i·Cl₂/t)|`).

* `n77_s17_a_MN`: `|a_{−r−1}| ≤ 2(1 + 2/L)(|M_{−r/2}| + |N_{−r/2}|)` when `|Q̃^{1/4}| ≤ ½`
  (Lemma P97 (i) of v115 and Lemma P102 (iv) of v121, as in `N74.n74_m_a_le`);
* `n77_s17_I1_step`: `I₁(b) ≤ I₁(a) + (b − a) ln 2`;
* `n77_s17_c_both`: for `(2r − 1)π Re x ≤ π/2`: `|c_r| ≤ C_c 2^{−r/2}` and
  `|c_r|² ≤ C_c²·e^{−2(r²+r)π Im x}·e^{−I₁(rT)/T}` (`T = 4π Im x`, `C_c = 4/(1 − e^{−s₀})`);
  this covers the text's range `(2r + 3)h cos ε/2 ≤ π/2` and the last index `r ≤ a₁/h` beyond it;
* `n77_s17_mid`: `|c_r|·|a_{−r−1}| ≤ D h^{−1/2} Z (2^{−r/2} + e^{−δ/h})` for all `rh ≤ a₁(ε)`,
  uniformly on `ε₀ ≤ ε ≤ ε_max < 90°`: by Lemma P389 (3a) for `ε ≤ 45°`, and for `ε > 45°` by
  P389 (3b) with `g ≤ F` (`n77_s17_g_le`), `sF(a/s) − (s/2)a² ≤ sπ²/24` on `45° < ε < 60°` and
  `Ψ ≤ 0` (`n77_s17_Psi_le`) on `ε ≥ 60°`.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V118C MockTheta.N74

/-- `|a_{−r−1}| ≤ 2(1 + 2/L)(|M_{−r/2}| + |N_{−r/2}|)` when `Im x > 0`, `|Q̃^{1/4}| ≤ ½`. -/
theorem n77_s17_a_MN {x : ℂ} (him : 0 < x.im) (hr2 : ‖crt x‖ ≤ 1 / 2) (r : ℕ) :
    ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤
      2 * (1 + 2 / n74_d_L) * (‖cM x (-((r : ℝ) / 2))‖ + ‖n74_d_N x (-((r : ℝ) / 2))‖) := by
  have hL := n74_d_L_pos
  set E := 1 + 2 / n74_d_L
  have hE0 : 0 ≤ E := by positivity
  set c : ℝ := -((r : ℝ) / 2)
  obtain ⟨-, hA, hB⟩ := n74_d_lemmaP102_iv him c
  have hr0 := crt_ne_zero x
  have hY : ‖cYt x c‖ ≤ 1 := by rw [n74_d_cYt_norm]; linarith
  have hY2 : ‖crt x ^ 2 * cYt x c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, n74_d_cYt_norm]
    have h0 := norm_nonneg (crt x)
    have : ‖crt x‖ ^ 2 * ‖crt x‖ ≤ 1 := by
      have h3 : ‖crt x‖ ^ 2 ≤ 1 := pow_le_one₀ h0 (by linarith)
      nlinarith
    linarith
  obtain ⟨hE1, hO1⟩ := n74_m_EO_le hr0 hr2 hY
  obtain ⟨hE2, hO2⟩ := n74_m_EO_le hr0 hr2 hY2
  have hMn := norm_nonneg (cM x c)
  have hNn := norm_nonneg (n74_d_N x c)
  have hAle : ‖cA x c‖ ≤ E * ‖cM x c‖ + E * ‖n74_d_N x c‖ := by
    rw [hA]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hBle : ‖cB x c‖ ≤ E * ‖n74_d_N x c‖ + E * ‖cM x c‖ := by
    rw [hB]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hcast : (((-(r : ℤ) - 1 : ℤ) : ℝ) + 1) / 2 = c := by simp only [c]; push_cast; ring
  obtain ⟨e1, -⟩ := n74_d_omega_AB him (-(r : ℤ) - 1)
  rw [hcast] at e1
  rw [n74_d_a, e1]
  have hσ : ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1) = 1 ∨ ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1) = -1 :=
    neg_one_zpow_cases _
  obtain ⟨n1, n2⟩ := n74_d_norm_one_pm hσ
  have hs := n74_d_sqrt2_half
  set σ := ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1)
  have e : ((1 - σ * I) * cB x c + (1 + σ * I) * cA x c) / 2 =
      (1 - σ * I) / 2 * cB x c + (1 + σ * I) / 2 * cA x c := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n1, n2]
  have hA0 := norm_nonneg (cA x c)
  have hB0 := norm_nonneg (cB x c)
  have h2 : 0 ≤ √2 / 2 := by positivity
  nlinarith

/-- `I₁(b) ≤ I₁(a) + (b − a)·ln 2` for `0 ≤ a ≤ b`. -/
lemma n77_s17_I1_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    n77_s10_I1 b ≤ n77_s10_I1 a + (b - a) * Real.log 2 := by
  have h := n77_s10_step (F := n77_s10_I1) (f := fun u ↦ Real.log (1 + Real.exp (-u))) hab
    (n77_s10_I1_cont.mono fun s hs ↦ mem_Ici.2 (ha.trans hs.1))
    (fun s hs ↦ n77_s10_hasDerivAt_I1 (lt_of_le_of_lt ha hs.1))
    (fun s hs ↦ n77_s10_fanti hs.1.le)
  have h2 : Real.log (1 + Real.exp (-a)) ≤ Real.log 2 := Real.log_le_log (by positivity)
    (by have := Real.exp_le_one_iff.2 (show -a ≤ 0 by linarith); linarith)
  have : (b - a) * Real.log (1 + Real.exp (-a)) ≤ (b - a) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-- **The coefficients in the middle**: if `Im x > 0`, `Re x ≥ 0`, `s₀·Re x ≤ Im x`, `0 < s₀`
and `(2r − 1)π Re x ≤ π/2`, then with `C_c = 4/(1 − e^{−s₀})` and `T = 4π Im x`:
`|c_r| ≤ C_c·2^{−r/2}` and `|c_r|² ≤ C_c²·e^{−2(r²+r)π Im x}·e^{−I₁(rT)/T}`. -/
theorem n77_s17_c_both {x : ℂ} (him : 0 < x.im) (hre : 0 ≤ x.re) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hs₀1 : s₀ ≤ 1) (hsx : s₀ * x.re ≤ x.im) {r : ℕ}
    (hr : (2 * (r : ℝ) - 1) * (π * x.re) ≤ π / 2) :
    ‖n74_d_c (n74_d_p x) r‖ ≤ 4 / (1 - Real.exp (-s₀)) * (1 / √2) ^ r ∧
    ‖n74_d_c (n74_d_p x) r‖ ^ 2 ≤ (4 / (1 - Real.exp (-s₀))) ^ 2 *
      (Real.exp (-(2 * (r ^ 2 + r) * (π * x.im))) *
        Real.exp (-(n77_s10_I1 (r * (4 * π * x.im)) / (4 * π * x.im)))) := by
  have hpi := Real.pi_pos
  set θ := Real.exp (-s₀) with hθ
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hθ0 : 0 < θ := Real.exp_pos _
  set Cc := 4 / (1 - θ) with hCc
  have hCc4 : 4 ≤ Cc := by
    rw [hCc, le_div_iff₀ (by linarith)]; nlinarith
  have hCc0 : 0 ≤ Cc := by linarith
  have hCc2 : 16 ≤ Cc ^ 2 := by nlinarith
  have hs2 : 2 * √2 ≤ 3 := by
    have : √2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hw0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  set T := 4 * π * x.im with hT
  have hT0 : 0 < T := by positivity
  rcases r with _ | k
  · rw [n77_gg_c_zero]
    simp only [norm_one, pow_zero, CharP.cast_eq_zero, zero_mul, n77_s10_I1_zero, zero_div,
      neg_zero, Real.exp_zero, mul_one, one_pow]
    refine ⟨by linarith, ?_⟩
    norm_num
    rw [abs_of_nonneg hCc0]; linarith
  by_cases hg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (π * x.re) ≤ π / 2
  · have h1 := n77_s17_c_geom him.le hre hg
    have h2 := n77_s17_c_exp him hre hg
    refine ⟨h1.trans (le_mul_of_one_le_left (pow_nonneg hw0 _) (by linarith)), ?_⟩
    rw [mul_assoc] at h2
    refine h2.trans ?_
    have : 2 * √2 ≤ Cc ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · push Not at hg
    · push_cast at hr hg ⊢
      have hk : (2 * (k : ℝ) + 1) * (π * x.re) ≤ π / 2 := by linarith
      have hp1 : ‖n74_d_p x‖ ≤ 1 := by
        rw [n74_d_p_norm, Real.exp_le_one_iff]; nlinarith
      have hp0 := norm_nonneg (n74_d_p x)
      have hpk : ‖n74_d_p x‖ ^ (2 * k + 3) ≤ θ := by
        rw [n74_d_p_norm, ← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        have : s₀ * ((2 * k + 3) * (π * x.re)) ≤ (2 * k + 3) * (π * x.im) := by
          have : 0 ≤ (2 * (k : ℝ) + 3) * π := by positivity
          nlinarith
        have : s₀ * (π / 2) ≤ s₀ * ((2 * k + 3) * (π * x.re)) :=
          mul_le_mul_of_nonneg_left (by linarith) hs₀.le
        nlinarith [Real.pi_gt_three]
      have hed := n77_s17_c_edge (p := n74_d_p x) (r := k) hθ1 hpk
      have h1 := n77_s17_c_geom him.le hre hk
      have h2 := n77_s17_c_exp him hre hk
      rw [← hT] at h2
      have hppow : ‖n74_d_p x‖ ^ (2 * k + 2) ≤ 1 := pow_le_one₀ hp0 hp1
      have hc0 := norm_nonneg (n74_d_c (n74_d_p x) k)
      constructor
      · refine hed.trans ?_
        have hw : (1 / √2 : ℝ) ^ k = √2 * (1 / √2) ^ (k + 1) := by
          rw [pow_succ]; field_simp
        calc ‖n74_d_c (n74_d_p x) k‖ * ‖n74_d_p x‖ ^ (2 * k + 2) / (1 - θ)
            ≤ (1 / √2) ^ k * 1 / (1 - θ) := by gcongr
          _ = √2 / (1 - θ) * (1 / √2) ^ (k + 1) := by rw [hw]; ring
          _ ≤ Cc * (1 / √2) ^ (k + 1) := by
              gcongr
              rw [hCc]; gcongr; linarith
      · have hsq : ‖n74_d_c (n74_d_p x) (k + 1)‖ ^ 2 ≤
            ‖n74_d_c (n74_d_p x) k‖ ^ 2 * (‖n74_d_p x‖ ^ (2 * k + 2)) ^ 2 / (1 - θ) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hed 2
          rw [div_pow, mul_pow] at this; exact this
        refine hsq.trans ?_
        have hpn : (‖n74_d_p x‖ ^ (2 * k + 2)) ^ 2 =
            Real.exp (-((4 * k + 4) * (π * x.im))) := by
          rw [n74_d_p_norm, ← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hpn]
        have hI := n77_s17_I1_step (a := k * T) (b := (k + 1) * T) (by positivity)
          (by nlinarith)
        have hIe : Real.exp (-(n77_s10_I1 (k * T) / T)) ≤
            2 * Real.exp (-(n77_s10_I1 ((k + 1) * T) / T)) := by
          have e2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          rw [e2, ← Real.exp_add, Real.exp_le_exp]
          have : ((k + 1) * T - k * T) * Real.log 2 = T * Real.log 2 := by ring
          rw [this] at hI
          have : n77_s10_I1 ((k + 1) * T) / T ≤ n77_s10_I1 (k * T) / T + Real.log 2 := by
            rw [div_add' _ _ _ hT0.ne', div_le_div_iff_of_pos_right hT0]; linarith
          linarith
        have hexp : Real.exp (-(2 * (k ^ 2 + k) * (π * x.im))) *
            Real.exp (-((4 * k + 4) * (π * x.im))) =
            Real.exp (-(2 * ((k + 1) ^ 2 + (k + 1)) * (π * x.im))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2' : ‖n74_d_c (n74_d_p x) k‖ ^ 2 ≤ 3 * (Real.exp (-(2 * (k ^ 2 + k) * (π * x.im))) *
            Real.exp (-(n77_s10_I1 (k * T) / T))) := by
          refine h2.trans ?_
          rw [mul_assoc]
          gcongr
        have hθ' : 0 < 1 - θ := by linarith
        calc ‖n74_d_c (n74_d_p x) k‖ ^ 2 * Real.exp (-((4 * k + 4) * (π * x.im))) / (1 - θ) ^ 2
            ≤ 3 * (Real.exp (-(2 * (k ^ 2 + k) * (π * x.im))) *
                Real.exp (-(n77_s10_I1 (k * T) / T))) *
                Real.exp (-((4 * k + 4) * (π * x.im))) / (1 - θ) ^ 2 := by gcongr
          _ = 3 / (1 - θ) ^ 2 * (Real.exp (-(2 * ((k + 1) ^ 2 + (k + 1)) * (π * x.im))) *
                Real.exp (-(n77_s10_I1 (k * T) / T))) := by rw [← hexp]; ring
          _ ≤ 3 / (1 - θ) ^ 2 * (Real.exp (-(2 * ((k + 1) ^ 2 + (k + 1)) * (π * x.im))) *
                (2 * Real.exp (-(n77_s10_I1 ((k + 1) * T) / T)))) := by gcongr
          _ = 6 / (1 - θ) ^ 2 * (Real.exp (-(2 * ((k + 1) ^ 2 + (k + 1)) * (π * x.im))) *
                Real.exp (-(n77_s10_I1 ((k + 1) * T) / T))) := by ring
          _ ≤ Cc ^ 2 * (Real.exp (-(2 * ((k + 1) ^ 2 + (k + 1)) * (π * x.im))) *
                Real.exp (-(n77_s10_I1 ((k + 1) * T) / T))) := by
              gcongr
              rw [hCc, div_pow]; gcongr; norm_num

end MockTheta.N77
