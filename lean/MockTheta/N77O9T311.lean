module

public import MockTheta.N77O9T310
public import MockTheta.N56C124
public import MockTheta.N76BT247
import Mathlib.Tactic

/-!
# v278 Theorem 311: the odd-`k` volume rule for every fixed `h ≥ 1`

`h ≥ 1` fixed, `k → ∞` odd prime to `h`, `0 < a < 1`, `z = e^{2πia}`, `p₀ = e^{−πik/h}`,
`T₀ = e^{πi(2a−1)k/h}`, `S_{h,k}(z)` (`n77_o9_S`), `𝒲̃_{[h]}` (`n77_o9_W h`), and
`Π(z; h/k) = n53_Pi a (k/h)` (as in `N56T292.lean`). The proof is that of v260 Theorem 292
(`N56.n56_thm292_both`) with Theorem 310 in place of Theorem 291, `|1 − 2z^k| ≤ 3` on the
kernel term and `|𝒲̃_{[h]}| ≤ 2^h` on the unit circle.

* `n77_o9_t311_both`: (1) with the finer error used for (2);
* `n77_o9_t311_one`, `n77_o9_t311_two`, `n77_o9_t311_three`: (1), (2), (3);
* `n77_o9_t311`: **Theorem 311**.
-/

@[expose] public section

open Complex Set Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.Z2 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43
  MockTheta.N46 MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56
  MockTheta.N76 MockTheta.Z10

lemma n77_o9_norm_z (a : ℝ) : ‖cexp (2 * π * I * a)‖ = 1 := by
  rw [show 2 * (π : ℂ) * I * a = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring]
  exact n56_norm_exp_imag _

/-- `|𝒲̃_{[h]}(T; p)| ≤ 2^h` for `|p| = |T| = 1`. -/
lemma n77_o9_norm_W_le (h : ℕ) {p T : ℂ} (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) :
    ‖n77_o9_W h p T‖ ≤ 2 ^ h := by
  unfold n77_o9_W
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ range h, ‖n1_c p n * T ^ n‖ ≤ 2 ^ n := fun n _ ↦ by
    rw [norm_mul, norm_pow, hT, one_pow, mul_one]; exact n56_norm_zfc_le hp n
  refine (sum_le_sum this).trans ?_
  have hg := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) h
  rw [hg]; norm_num

lemma n77_o9_norm_p0 (h k : ℕ) : ‖n50_t291_p0 h k‖ = 1 := by
  rw [n50_t291_p0, show -((π : ℂ) * I * k / h) = ((-(π * k / h)) : ℝ) * I by push_cast; ring]
  exact n56_norm_exp_imag _

lemma n77_o9_norm_T0_real (h k : ℕ) (a : ℝ) : ‖n77_o9_T0 h k a‖ = 1 := by
  rw [n77_o9_norm_T0]; simp

set_option maxHeartbeats 1000000 in
-- one estimate with many local definitions
/-- **Theorem 311 (1) with the finer error**: besides `|S_{h,k} − 𝒲̃Π| ≤ C(h/k)|Π|`, also
`|S_{h,k} − 𝒲̃Π| ≤ K₂(h/k)|𝒲̃||Π| + 3/(2√2 sin πa) + 8·2^h·e^{−Vol·k/(πh)}|Π|` (the three terms
of the proof), with `𝒲̃ = 𝒲̃_{[h]}(T₀; p₀)`; and the decaying saddle
`|P·I(a/b)| ≤ 8e^{−Vol·k/(πh)}|Π|`. -/
theorem n77_o9_t311_both {h : ℕ} (hh : 0 < h) {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ k₀ : ℕ, ∃ C K₂ : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂,
      ‖n77_o9_S h k (cexp (2 * π * I * a)) -
          n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖n53_Pi a (k / h)‖ ∧
      ‖n77_o9_S h k (cexp (2 * π * I * a)) -
          n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
        K₂ * (h / k) * ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)‖ *
          ‖n53_Pi a (k / h)‖ + 3 / (2 * Real.sqrt 2 * Real.sin (π * a)) +
        8 * 2 ^ h * Real.exp (-(n53_Vol a * (k / h) / π)) *
          ‖n53_Pi a (k / h)‖ ∧
      ‖n33_P (n50_t291_x0 h k) *
          n29_FI (π / 18) (n50_t291_x0 h k) (a / z9_b (n50_t291_x0 h k))‖ ≤
        8 * Real.exp (-(n53_Vol a * (k / h) / π)) * ‖n53_Pi a (k / h)‖ := by
  have hpi := Real.pi_pos
  rcases lt_or_ge a₂ a₁ with h12 | h12
  · exact ⟨0, 0, 0, fun k _ _ _ a ha ↦ absurd (ha.1.trans ha.2) (not_le.2 h12)⟩
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  -- uniform constants on `[a₁, a₂]`
  obtain ⟨x₁, hx₁, K₁, hK₁⟩ := n56_thm13_unif h0 h1
  obtain ⟨xK, hxK, CK, hP⟩ := n56_lemmaP351 h0 h1
  have hcV : ContinuousOn n53_Vol (Icc a₁ a₂) := fun a ha ↦
    (n53_vv_hasDerivAt_Vol (by linarith [ha.1])
      (by linarith [ha.2])).continuousAt.continuousWithinAt
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h12) hcV
  set m := n53_Vol a₀ with hmdef
  have hm0 : 0 < m := n53_vv_Vol_pos (by linarith [ha₀.1]) (by linarith [ha₀.2])
  have hcS : ContinuousOn (fun a : ℝ ↦ Real.sin (π * a)) (Icc a₁ a₂) := by fun_prop
  obtain ⟨a₃, ha₃, hminS⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h12) hcS
  set sK := Real.sin (π * a₃) with hsK
  have hsK0 : 0 < sK := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ha₃.1])
    (by nlinarith [ha₃.2])
  set BW : ℝ := 2 ^ h with hBW
  have hBW0 : 0 ≤ BW := by positivity
  set DJ : ℝ := 3 / (2 * Real.sqrt 2 * sK) with hDJ
  set K₂ : ℝ := |K₁| + π with hK₂
  set C : ℝ := BW * K₂ + 1 + BW * (8 * π / m) with hC
  -- the range of `x = h/k`
  set x₂ : ℝ := min (min x₁ xK) (min (1 / (6 * π * (|CK| + 1))) (1 / K₂)) with hx₂
  have hx₂0 : 0 < x₂ := lt_min (lt_min hx₁ hxK) (lt_min (by positivity) (by positivity))
  set X₂ : ℝ := (DJ * 4 * Real.sqrt 10 * (2 * π / m)) ^ 2 with hX₂
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (h * (1 / x₂ + X₂))
  refine ⟨k₀, C, K₂, fun k hk hhk hkk a ha ↦ ?_⟩
  have hk0' := hk.pos
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hkr : (h : ℝ) * (1 / x₂ + X₂) < k := lt_of_lt_of_le hk₀ (by exact_mod_cast hkk)
  have hX2 : 0 ≤ X₂ := by positivity
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hkr
  have hk0n : 0 < k := by exact_mod_cast hk0
  set x : ℝ := h / k with hxdef
  set X : ℝ := k / h with hXdef
  have hx : 0 < x := by positivity
  have hX : 0 < X := by positivity
  have hxX : x = 1 / X := by rw [hxdef, hXdef, one_div_div]
  have hXx : 1 / x₂ + X₂ < X := by
    rw [hXdef, lt_div_iff₀ hhr]; linarith
  have hxx₂ : x ≤ x₂ := by
    rw [hxX, div_le_iff₀ hX]
    have : 1 / x₂ < X := by linarith
    rw [div_lt_iff₀ hx₂0] at this; linarith
  have hxx₁ : x ≤ x₁ := hxx₂.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxxK : x ≤ xK := hxx₂.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxC : x ≤ 1 / (6 * π * (|CK| + 1)) :=
    hxx₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxK₂ : x ≤ 1 / K₂ := hxx₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK₂0 : 0 < K₂ := by positivity
  have hK₂x : K₂ * x ≤ 1 := by rw [le_div_iff₀ hK₂0] at hxK₂; linarith
  -- the exact formula
  have hT291 := n77_o9_t310 hh hk hhk (a : ℂ)
  have hx0 : n50_t291_x0 h k = ((x : ℝ) : ℂ) := rfl
  rw [n77_o9_bracket, hx0] at hT291
  set W := n46_W a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n46_W_eq]; congr 1; ring
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  set P := n33_P x
  set e := cexp (-(π * I * a)) with hedef
  set J := n29_FJ (π / 18) x (a / z9_b x)
  set I1 := n29_FI (π / 18) x ((a - 1) / z9_b x)
  set I2 := n29_FI (π / 18) x (a / z9_b x)
  set p0 := n50_t291_p0 h k with hp0
  set T0 := n77_o9_T0 h k a with hT0
  set Wh := n77_o9_W h p0 T0
  set Wh2 := n77_o9_W h p0 (p0 ^ 2 * T0)
  set Dk := 1 - 2 * cexp (2 * π * I * a) ^ k with hDk
  set Pm := n53_Pi a X with hPm
  set M13 := n51_M13 a W x
  -- norms of the roots of unity
  have hp0n : ‖p0‖ = 1 := by
    rw [hp0, n50_t291_p0, show -((π : ℂ) * I * k / h) = ((-(π * k / h)) : ℝ) * I by
      push_cast; ring]
    exact n56_norm_exp_imag _
  have hT0n : ‖T0‖ = 1 := by
    rw [hT0, n77_o9_norm_T0]; simp
  have hDkn : ‖Dk‖ ≤ 3 := by
    rw [hDk]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, Complex.norm_two, n77_o9_norm_z]; norm_num
  have he : ‖e‖ = 1 := by
    rw [hedef, show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring]
    exact n56_norm_exp_imag _
  have hWh : ‖Wh‖ ≤ BW := n77_o9_norm_W_le h hp0n hT0n
  have hWh2 : ‖Wh2‖ ≤ BW :=
    n77_o9_norm_W_le h hp0n (by rw [norm_mul, norm_pow, hp0n, hT0n]; simp)
  -- (i) the growing term
  have hmain := n51_main15_eq ha0 ha1 hW hWi hx
  have hPiM : Pm = n51_Main15 a W x := by rw [hPm, n56_Pi_eq ha0 ha1, hxX]
  have hE6 : ‖cexp (n51_t x / 6)‖ = 1 := n51_norm_exp_t6 x
  have hE6s : ‖cexp (n51_t x / 6) - 1‖ ≤ π * x := by
    have e1 : n51_t x / 6 = I * ((-(π * x / 3) : ℝ) : ℂ) := by rw [n51_t]; push_cast; ring
    rw [e1]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(π * x / 3))).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have := mul_pos hpi hx; linarith
  have hPM : ‖P * M13‖ = ‖Pm‖ := by
    have := congrArg norm hmain
    rw [norm_mul, norm_mul, norm_mul, norm_mul, he, hE6, norm_neg, norm_I] at this
    rw [norm_mul, hPiM]; linarith
  have hI1 : ‖I1 - M13‖ ≤ K₁ * x * ‖M13‖ := by
    have hb := hK₁ a ha (π / 18) (by positivity) (by linarith) x hx hxx₁
    have e : M13 = 1 / (2 * π * z9_b x) * (-I) *
        (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
        cexp (n51_gV a (Complex.log (n46_W a)) / (-2 * π * I * x)) := by
      simp only [M13, n51_M13, n29_b_real hx, n51_V13, n51_t, n51_gV, hWdef]
    rw [e]; exact hb
  have hA : ‖-I * P * e * I1 - Pm‖ ≤ K₂ * x * ‖Pm‖ := by
    have dec : -I * P * e * I1 - Pm = -I * e * (P * (I1 - M13)) +
        Pm * (cexp (n51_t x / 6) - 1) := by
      rw [hPiM]; linear_combination hmain
    rw [dec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_I, he, norm_mul, norm_mul]
    have h1 : ‖P‖ * ‖I1 - M13‖ ≤ |K₁| * x * ‖Pm‖ := by
      calc ‖P‖ * ‖I1 - M13‖ ≤ ‖P‖ * (K₁ * x * ‖M13‖) := by gcongr
        _ = K₁ * x * ‖P * M13‖ := by rw [norm_mul]; ring
        _ ≤ |K₁| * x * ‖Pm‖ := by rw [hPM]; gcongr; exact le_abs_self _
    have h2 : ‖Pm‖ * ‖cexp (n51_t x / 6) - 1‖ ≤ ‖Pm‖ * (π * x) := by gcongr
    have : K₂ * x * ‖Pm‖ = |K₁| * x * ‖Pm‖ + ‖Pm‖ * (π * x) := by rw [hK₂]; ring
    rw [this]; linarith
  have hAn : ‖P * I1‖ ≤ 2 * ‖Pm‖ := by
    have : ‖-I * P * e * I1‖ = ‖P * I1‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_I, he, norm_mul]; ring
    have h := norm_le_insert' (-I * P * e * I1) Pm
    rw [this] at h
    have : K₂ * x * ‖Pm‖ ≤ ‖Pm‖ := by
      have := norm_nonneg Pm; nlinarith
    linarith
  -- (ii) the kernel term
  have hJ : ‖Dk * (P * J)‖ ≤ DJ := by
    rw [norm_mul]
    have hJ0 := (n43_lemmaJ hx (show (0 : ℝ) < π / 18 by positivity) (by linarith) ha0 ha1).2.2
    have hJ1 : 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) ≤ 1 / (2 * Real.sqrt 2 * sK) := by
      apply one_div_le_one_div_of_le (by positivity)
      have := hminS ha; simp only [Set.mem_ofPred_eq] at this
      gcongr
    calc ‖Dk‖ * ‖P * J‖ ≤ 3 * (1 / (2 * Real.sqrt 2 * sK)) :=
          mul_le_mul hDkn (hJ0.trans hJ1) (norm_nonneg _) (by norm_num)
      _ = DJ := by rw [hDJ]; ring
  have hPilow := n56_norm_Pi_low ha0 ha1 hX
  have hVa : m ≤ n53_Vol a := hmin ha
  have hJx : DJ ≤ x * ‖Pm‖ := by
    have hy : m * X / (2 * π) ≤ Real.exp (X * n53_Vol a / (2 * π)) := by
      refine le_trans ?_ (Real.add_one_le_exp _ |>.trans' le_rfl)
      have : m * X / (2 * π) ≤ X * n53_Vol a / (2 * π) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [mul_comm X]; exact mul_le_mul_of_nonneg_right hVa hX.le
      linarith
    have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
    have hs10 : 0 < Real.sqrt 10 := by positivity
    have hsq10 : Real.sqrt (X / 10) = Real.sqrt X / Real.sqrt 10 := Real.sqrt_div' _ (by norm_num)
    -- `√X ≥ DJ·4√10·(2π/m)`
    have hXbig : DJ * 4 * Real.sqrt 10 * (2 * π / m) ≤ Real.sqrt X := by
      have h1 : X₂ ≤ X := by linarith [show 0 < 1 / x₂ from by positivity]
      rw [hX₂] at h1
      have hDJ0 : 0 ≤ DJ * 4 * Real.sqrt 10 * (2 * π / m) := by positivity
      calc DJ * 4 * Real.sqrt 10 * (2 * π / m) =
          Real.sqrt ((DJ * 4 * Real.sqrt 10 * (2 * π / m)) ^ 2) := (Real.sqrt_sq hDJ0).symm
        _ ≤ Real.sqrt X := Real.sqrt_le_sqrt h1
    calc DJ = DJ * 4 * Real.sqrt 10 * (2 * π / m) * (1 / 4 / Real.sqrt 10 * (m / (2 * π))) := by
          field_simp
      _ ≤ Real.sqrt X * (1 / 4 / Real.sqrt 10 * (m / (2 * π))) := by gcongr
      _ = x * (1 / 4 * (Real.sqrt X / Real.sqrt 10) * (m * X / (2 * π))) := by
          rw [hxX]; field_simp
      _ ≤ x * (1 / 4 * Real.sqrt (X / 10) * Real.exp (X * n53_Vol a / (2 * π))) := by
          rw [hsq10]; gcongr
      _ ≤ x * ‖Pm‖ := by gcongr
  -- (iii) the decaying term
  obtain ⟨-, -, r, -, -, -, -, hr, hq⟩ :=
    hP a ha x hx hxxK (π / 18) (by positivity) (by linarith)
  rw [n51_dec_norm_t hx] at hr
  have hr1s : |r| < 1 := by
    refine lt_of_le_of_lt hr ?_
    rw [le_div_iff₀ (by positivity)] at hxC
    have h1 := le_abs_self CK
    have h2 : 0 < 6 * π * x := by positivity
    have e1 : 3 * CK * (2 * π * x) < x * (6 * π * (|CK| + 1)) := by nlinarith
    linarith
  have hr1 : |r| ≤ 1 := hr1s.le
  have hI2 : ‖P * I2‖ ≤ 8 * Real.exp (-(n53_Vol a * X / π)) * ‖Pm‖ := by
    rw [norm_mul]
    rcases eq_or_ne I1 0 with h0' | h0'
    · -- then `I2 = 0` as well (the quotient identity)
      have hq' := hq
      rw [show n29_FI (π / 18) (↑x) ((↑a - 1) / z9_b ↑x) = I1 from rfl, h0', norm_zero,
        div_zero] at hq'
      have hW0 : 0 < ‖n46_W a‖ := norm_pos_iff.2 (n46_W_ne ha0 ha1)
      have : 0 < ‖n46_W a‖ * Real.exp (-(n53_Vol a / (π * x))) * (1 + r) := by
        have := Real.exp_pos (-(n53_Vol a / (π * x)))
        have : 0 < 1 + r := by linarith [(abs_lt.1 hr1s).1]
        positivity
      linarith
    · have hq2 : ‖I2‖ = ‖I1‖ * (‖n46_W a‖ * Real.exp (-(n53_Vol a / (π * x))) * (1 + r)) := by
        have hI1n : 0 < ‖I1‖ := norm_pos_iff.2 h0'
        rw [← hq, mul_div_cancel₀ _ hI1n.ne']
      rw [hq2]
      have hVx : n53_Vol a / (π * x) = n53_Vol a * X / π := by rw [hxX]; field_simp
      rw [hVx]
      have hWu := (n56_W_bounds a).2.1
      have h1r : 1 + r ≤ 2 := by linarith [(abs_le.1 hr1).2]
      have h1r0 : 0 ≤ 1 + r := by linarith [(abs_le.1 hr1).1]
      have hE := Real.exp_pos (-(n53_Vol a * X / π))
      have hPI : ‖P‖ * ‖I1‖ ≤ 2 * ‖Pm‖ := by rw [← norm_mul]; exact hAn
      calc ‖P‖ * (‖I1‖ * (‖n46_W a‖ * Real.exp (-(n53_Vol a * X / π)) * (1 + r))) =
          (‖P‖ * ‖I1‖) * (‖n46_W a‖ * (1 + r)) * Real.exp (-(n53_Vol a * X / π)) := by ring
        _ ≤ (2 * ‖Pm‖) * (2 * 2) * Real.exp (-(n53_Vol a * X / π)) := by gcongr
        _ = _ := by ring
  have hdec : Real.exp (-(n53_Vol a * X / π)) ≤ π / m * x := by
    have hy : 0 < m * X / π := by positivity
    have h1 : m * X / π ≤ Real.exp (n53_Vol a * X / π) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have : m * X / π ≤ n53_Vol a * X / π := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVa hX.le) hpi.le
      linarith
    rw [Real.exp_neg, hxX]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc (1 : ℝ) = (π / m * (1 / X)) * (m * X / π) := by field_simp
      _ ≤ (π / m * (1 / X)) * Real.exp (n53_Vol a * X / π) := by gcongr
      _ = _ := by ring
  -- assembly
  have hFk : n77_o9_S h k (cexp (2 * π * I * a)) - Wh * Pm =
      Wh * (-I * P * e * I1 - Pm) + I * e * (Dk * (P * J)) +
        I * e * p0 * T0 * Wh2 * (P * I2) := by
    rw [hT291]; ring
  rw [hFk]
  have hsum := norm_add₃_le (a := Wh * (-I * P * e * I1 - Pm)) (b := I * e * (Dk * (P * J)))
    (c := I * e * p0 * T0 * Wh2 * (P * I2))
  have hJ' := (n43_lemmaJ hx (show (0 : ℝ) < π / 18 by positivity) (by linarith) ha0 ha1).2.2
  have n1' : ‖Wh * (-I * P * e * I1 - Pm)‖ ≤ K₂ * x * ‖Wh‖ * ‖Pm‖ := by
    rw [norm_mul]
    calc ‖Wh‖ * ‖-I * P * e * I1 - Pm‖ ≤ ‖Wh‖ * (K₂ * x * ‖Pm‖) := by gcongr
      _ = _ := by ring
  have n2' : ‖I * e * (Dk * (P * J))‖ ≤ 3 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by
    rw [norm_mul, norm_mul, norm_I, he, one_mul, one_mul, norm_mul]
    calc ‖Dk‖ * ‖P * J‖ ≤ 3 * (1 / (2 * Real.sqrt 2 * Real.sin (π * a))) :=
          mul_le_mul hDkn hJ' (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have n3' : ‖I * e * p0 * T0 * Wh2 * (P * I2)‖ ≤
      8 * BW * Real.exp (-(n53_Vol a * X / π)) * ‖Pm‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, he, hp0n, hT0n]
    rw [one_mul, one_mul, one_mul, one_mul]
    calc ‖Wh2‖ * ‖P * I2‖ ≤ BW * (8 * Real.exp (-(n53_Vol a * X / π)) * ‖Pm‖) :=
          mul_le_mul hWh2 hI2 (norm_nonneg _) hBW0
      _ = _ := by ring
  refine ⟨?_, hsum.trans (add_le_add (add_le_add n1' n2') n3'), hI2⟩
  have n1 : ‖Wh * (-I * P * e * I1 - Pm)‖ ≤ BW * (K₂ * x * ‖Pm‖) := by
    rw [norm_mul]; exact mul_le_mul hWh hA (norm_nonneg _) hBW0
  have n2 : ‖I * e * (Dk * (P * J))‖ ≤ x * ‖Pm‖ := by
    rw [norm_mul, norm_mul, norm_I, he, one_mul, one_mul]; exact hJ.trans hJx
  have n3 : ‖I * e * p0 * T0 * Wh2 * (P * I2)‖ ≤ BW * (8 * π / m) * x * ‖Pm‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, he, hp0n, hT0n]
    have hPm0 := norm_nonneg Pm
    calc 1 * 1 * 1 * 1 * ‖Wh2‖ * ‖P * I2‖ ≤ BW * (8 * (π / m * x) * ‖Pm‖) := by
          rw [one_mul, one_mul, one_mul, one_mul]
          refine mul_le_mul hWh2 (hI2.trans ?_) (norm_nonneg _) hBW0
          gcongr
      _ = _ := by ring
  calc ‖Wh * (-I * P * e * I1 - Pm) + I * e * (Dk * (P * J)) +
        I * e * p0 * T0 * Wh2 * (P * I2)‖
      ≤ ‖Wh * (-I * P * e * I1 - Pm)‖ + ‖I * e * (Dk * (P * J))‖ +
        ‖I * e * p0 * T0 * Wh2 * (P * I2)‖ := norm_add₃_le
    _ ≤ BW * (K₂ * x * ‖Pm‖) + x * ‖Pm‖ + BW * (8 * π / m) * x * ‖Pm‖ :=
        add_le_add (add_le_add n1 n2) n3
    _ = C * x * ‖Pm‖ := by rw [hC]; ring

/-- Theorem 311 (1). -/
theorem n77_o9_t311_one {h : ℕ} (hh : 0 < h) {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂,
      ‖n77_o9_S h k (cexp (2 * π * I * a)) -
          n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖n53_Pi a (k / h)‖ := by
  obtain ⟨k₀, C, _K₂, hC⟩ := n77_o9_t311_both hh h0 h1
  exact ⟨k₀, C, fun k hk hhk hkk a ha ↦ (hC k hk hhk hkk a ha).1⟩

/-- Theorem 311 (2), the `limsup`: for every `ε > 0`, `(1/k)·log|S_{h,k}(z)| ≤ Vol/(2πh) + ε` for
all odd `k ≥ k₁` prime to `h` (with `log 0 = 0`). -/
theorem n77_o9_t311_limsup {h : ℕ} (hh : 0 < h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ k₁ : ℕ, ∀ k : ℕ, Odd k → h.Coprime k → k₁ ≤ k →
      Real.log ‖n77_o9_S h k (cexp (2 * π * I * a))‖ / k ≤ n53_Vol a / (2 * π * h) + ε := by
  have hpi := Real.pi_pos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨k₀, C, hC⟩ := n77_o9_t311_one hh h0 h1
  set L := n53_Vol a / (2 * π * h)
  have hL0 : 0 < L := div_pos (n53_vv_Vol_pos h0 h1) (by positivity)
  set B : ℝ := 2 ^ h + |C| * h + 1 with hB
  have hB1 : 1 ≤ B := by
    have h1' := mul_nonneg (abs_nonneg C) hhr.le
    have h2' : (0 : ℝ) ≤ 2 ^ h := by positivity
    simp only [hB]; linarith
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlB : Tendsto (fun k : ℕ ↦ Real.log B / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk
  have hev := ((hlB.add (n56_logPi_tendsto hh h0 h1)).eventually
    (gt_mem_nhds (show 0 + L < L + ε by linarith)))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (max k₀ 1)))
  refine ⟨k₁, fun k hk hhk hkk ↦ ?_⟩
  obtain ⟨hb, hkm⟩ := hk₁ k hkk
  have hk0 : 0 < k := lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hkm)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hb2 := hC k hk hhk ((le_max_left _ _).trans hkm) a ⟨le_rfl, le_rfl⟩
  set F := n77_o9_S h k (cexp (2 * π * I * a))
  set Wk := n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)
  set Pm := n53_Pi a (k / h)
  have hWk : ‖Wk‖ ≤ 2 ^ h :=
    n77_o9_norm_W_le h (n77_o9_norm_p0 h k) (n77_o9_norm_T0_real h k a)
  have hFB : ‖F‖ ≤ B * ‖Pm‖ := by
    have h1' := norm_le_insert' F (Wk * Pm)
    rw [norm_mul] at h1'
    have hxh : (h : ℝ) / k ≤ h := div_le_self hhr.le (by exact_mod_cast hk0)
    have : C * (h / k) * ‖Pm‖ ≤ |C| * h * ‖Pm‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc C * (h / k) ≤ |C| * (h / k) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * h := mul_le_mul_of_nonneg_left hxh (abs_nonneg C)
    have hP0 := norm_nonneg Pm
    calc ‖F‖ ≤ ‖Wk‖ * ‖Pm‖ + C * (h / k) * ‖Pm‖ := by linarith
      _ ≤ 2 ^ h * ‖Pm‖ + |C| * h * ‖Pm‖ := by gcongr
      _ ≤ B * ‖Pm‖ := by rw [hB]; nlinarith
  rcases eq_or_ne F 0 with hF | hF
  · rw [hF, norm_zero, Real.log_zero, zero_div]; linarith
  have hFp : 0 < ‖F‖ := norm_pos_iff.2 hF
  have hPp : 0 < ‖Pm‖ := by
    by_contra hc; push Not at hc
    have : ‖Pm‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [this, mul_zero] at hFB; linarith
  have hlog := Real.log_le_log hFp hFB
  rw [Real.log_mul (by positivity) hPp.ne'] at hlog
  rw [div_le_iff₀ hkr]
  have : Real.log B / k + Real.log ‖Pm‖ / k < L + ε := hb
  rw [← add_div, div_lt_iff₀ hkr] at this
  linarith

/-- Theorem 311 (2), the limit along sequences with `|𝒲̃_{[h]}(T₀; p₀)| ≥ e^{−o(k)}` and the
`d`-form. -/
theorem n77_o9_t311_seq {h : ℕ} (hh : 0 < h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
        ‖n77_o9_W h (n50_t291_p0 h (ks n)) (n77_o9_T0 h (ks n) a)‖) →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (2 * π * h)))) ∧
    (∀ d > 0, ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k →
      d ≤ ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)‖ →
      ‖n77_o9_S h k (cexp (2 * π * I * a)) -
          n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / (d * k)) *
          ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖) := by
  have hpi := Real.pi_pos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  set L := n53_Vol a / (2 * π * h) with hLdef
  have hV0 := n53_vv_Vol_pos h0 h1
  have hL0 : 0 < L := div_pos hV0 (by positivity)
  refine ⟨fun ks hks hkt hW ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨k₀, C, K₂, hC⟩ := n77_o9_t311_both hh h0 h1
    have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hkt
    have hPi := (n56_logPi_tendsto hh h0 h1).comp hkt
    refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · -- the lower bound
      set ε := min ((L - l) / 2) (L / 2) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hεL : ε ≤ L / 2 := min_le_right _ _
      have hεl : ε ≤ (L - l) / 2 := min_le_left _ _
      set BW : ℝ := 2 ^ h
      set DJ : ℝ := 3 / (2 * Real.sqrt 2 * Real.sin (π * a))
      have hDJ : 0 < DJ := by
        have : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by nlinarith)
        positivity
      have hc1 : Tendsto (fun n ↦ (Real.log 4 + Real.log DJ) / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      have hc2 : Tendsto (fun n ↦ Real.log (32 * BW) / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      have hc3 : Tendsto (fun n ↦ Real.log 4 / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      have hc4 : Tendsto (fun n ↦ |K₂| * h / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      filter_upwards [hW ε hε0, hkt.eventually_ge_atTop (max k₀ 1),
        hPi.eventually (lt_mem_nhds (show L - ε / 2 < L by linarith)),
        hc1.eventually (gt_mem_nhds (show (0 : ℝ) < L / 4 by linarith)),
        hc2.eventually (gt_mem_nhds (show (0 : ℝ) < L / 2 by linarith)),
        hc3.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
        hc4.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
        with n hWn hkn hPn h1n h2n h3n h4n
      set k := ks n
      have hk0 : 0 < k := lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hkn)
      have hkr0 : (0 : ℝ) < k := by exact_mod_cast hk0
      obtain ⟨-, hfine, -⟩ := hC k (hks n).1 (hks n).2 ((le_max_left _ _).trans hkn) a
        ⟨le_rfl, le_rfl⟩
      set F := n77_o9_S h k (cexp (2 * π * I * a))
      set Wk := n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)
      set Pm := n53_Pi a (k / h)
      simp only [Function.comp] at hPn
      -- sizes
      have hlP : (L - ε / 2) * k < Real.log ‖Pm‖ := by
        rw [lt_div_iff₀ hkr0] at hPn; exact hPn
      have hPpos : 0 < ‖Pm‖ := by
        by_contra hc; push Not at hc
        have : ‖Pm‖ = 0 := le_antisymm hc (norm_nonneg _)
        rw [this, Real.log_zero] at hlP
        have : 0 < (L - ε / 2) * k := by
          apply mul_pos _ hkr0; linarith
        linarith
      have hWe : Real.exp (-(ε * k)) ≤ ‖Wk‖ := hWn
      have hWpos : 0 < ‖Wk‖ := lt_of_lt_of_le (Real.exp_pos _) hWe
      have hεk := mul_le_mul_of_nonneg_right hεL hkr0.le
      have hεk2 := mul_le_mul_of_nonneg_right hεl hkr0.le
      have hPe : Real.exp ((L - ε / 2) * k) ≤ ‖Pm‖ := by
        rw [← Real.exp_log hPpos]; exact Real.exp_le_exp.2 hlP.le
      -- (a) `K₂(h/k) ≤ 1/4`
      have hK2 : K₂ * (h / k) ≤ 1 / 4 := by
        have : |K₂| * h / k < 1 / 4 := h4n
        calc K₂ * (h / k) ≤ |K₂| * (h / k) := by gcongr; exact le_abs_self K₂
          _ = |K₂| * h / k := by ring
          _ ≤ 1 / 4 := this.le
      -- (b) `DJ ≤ |W||Π|/4`
      have hJb : DJ ≤ ‖Wk‖ * ‖Pm‖ / 4 := by
        have e1 : (Real.log 4 + Real.log DJ) < L / 4 * k := by
          rw [div_lt_iff₀ hkr0] at h1n; exact h1n
        have : Real.log (4 * DJ) ≤ -(ε * k) + (L - ε / 2) * k := by
          rw [Real.log_mul (by norm_num) hDJ.ne']
          linarith
        have h4 : 4 * DJ ≤ Real.exp (-(ε * k)) * Real.exp ((L - ε / 2) * k) := by
          rw [← Real.exp_add, ← Real.exp_log (show 0 < 4 * DJ by positivity)]
          exact Real.exp_le_exp.2 this
        have := mul_le_mul hWe hPe (by positivity) hWpos.le
        linarith
      -- (c) `8·BW·e^{−Vol·X/π}|Π| ≤ |W||Π|/4`
      have hDb : 8 * BW * Real.exp (-(n53_Vol a * (k / h) / π)) * ‖Pm‖ ≤ ‖Wk‖ * ‖Pm‖ / 4 := by
        have hVX : n53_Vol a * (k / h) / π = 2 * L * k := by
          rw [hLdef]; field_simp
        rw [hVX]
        have e2 : Real.log (32 * BW) < L / 2 * k := by
          rw [div_lt_iff₀ hkr0] at h2n; exact h2n
        have h32 : 0 < 32 * BW := by positivity
        have : 32 * BW * Real.exp (-(2 * L * k)) ≤ Real.exp (-(ε * k)) := by
          rw [← Real.exp_log h32, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have := mul_pos hL0 hkr0
          linarith
        have := mul_le_mul_of_nonneg_right (this.trans hWe) hPpos.le
        nlinarith
      -- the lower bound for `|F|`
      have hF : ‖Wk‖ * ‖Pm‖ / 4 ≤ ‖F‖ := by
        have h1' := norm_sub_norm_le (Wk * Pm) F
        rw [norm_mul, norm_sub_rev] at h1'
        have : K₂ * (h / k) * ‖Wk‖ * ‖Pm‖ ≤ ‖Wk‖ * ‖Pm‖ / 4 := by
          have := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hWpos.le hPpos.le)
          nlinarith
        linarith
      have hFpos : 0 < ‖F‖ := lt_of_lt_of_le (by positivity) hF
      have hlog := Real.log_le_log (by positivity) hF
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hWpos.ne' hPpos.ne'] at hlog
      have e3 : Real.log 4 < ε / 2 * k := by
        rw [div_lt_iff₀ hkr0] at h3n; exact h3n
      rw [lt_div_iff₀ hkr0]
      have hWl : -(ε * k) ≤ Real.log ‖Wk‖ := by
        rw [← Real.log_exp (-(ε * k))]; exact Real.log_le_log (Real.exp_pos _) hWe
      linarith
    · -- the upper bound
      obtain ⟨k₁, hk₁⟩ := n77_o9_t311_limsup hh h0 h1 (show 0 < (u - L) / 2 by linarith)
      filter_upwards [hkt.eventually_ge_atTop k₁] with n hn
      have := hk₁ (ks n) (hks n).1 (hks n).2 hn
      linarith
  · obtain ⟨k₀, C, hC⟩ := n77_o9_t311_one hh h0 h1
    refine ⟨k₀, |C|, fun k hk hhk hkk hdW ↦ ?_⟩
    refine (hC k hk hhk hkk a ⟨le_rfl, le_rfl⟩).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [norm_mul]
    set P := ‖n53_Pi a (k / h)‖
    set Wn := ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)‖
    have hP : 0 ≤ P := norm_nonneg _
    have hq : 0 ≤ |C| * (h / (d * k)) := by positivity
    calc C * (h / k) * P ≤ |C| * (h / k) * P := by
          gcongr; exact le_abs_self C
      _ = |C| * (h / (d * k)) * (d * P) := by field_simp
      _ ≤ |C| * (h / (d * k)) * (Wn * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdW hP) hq

/-- `|1 − 2z^k| ≥ 1` on `|z| = 1`. -/
lemma n77_o9_norm_D_ge (a : ℝ) (k : ℕ) : 1 ≤ ‖1 - 2 * cexp (2 * π * I * a) ^ k‖ := by
  have h := norm_sub_norm_le (2 * cexp (2 * π * I * a) ^ k) 1
  rw [norm_mul, norm_pow, n77_o9_norm_z, one_pow, Complex.norm_two, norm_one,
    norm_sub_rev] at h
  linarith

/-- Theorem 311 (3): on `|arg z^k| > θ_c` (`‖ka‖ > a₀`, written with the nearest integer `N` of
`ka`), the radial limit of `F(z; q)` at `q₀` is `S_{h,k}(z)/(1 − 2z^k)`, and it obeys the law
of (1). -/
theorem n77_o9_t311_three {h : ℕ} (hh : 0 < h) {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂, ∀ N : ℤ,
      -(1 / 2) < k * a - N → k * a - N ≤ 1 / 2 → z10_a0 < |k * a - N| →
      Tendsto (fun t : ℝ ↦ V231.Fz (cexp (2 * π * I * a)) (V231.zeta h k * cexp (-(t : ℂ))))
        (𝓝[>] 0)
        (𝓝 (n77_o9_S h k (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ k))) ∧
      ‖n77_o9_S h k (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ k) -
          n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) /
            (1 - 2 * cexp (2 * π * I * a) ^ k) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖n53_Pi a (k / h)‖ := by
  obtain ⟨k₀, C, hC⟩ := n77_o9_t311_one hh h0 h1
  refine ⟨k₀, C, fun k hk hhk hkk a ha N hα1 hα2 hgt ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨C', t₀, ht₀, hb⟩ := n76_thm247_b hk hhk (ζ := V231.zeta h k) rfl hα1 hα2 hgt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun t : ℝ ↦ C' * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ C' * t) (𝓝 0) (𝓝 (C' * 0)) := Continuous.tendsto (by fun_prop) _
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht₀)] with t ht ht'
    exact (hb t ht ht'.le).1
  · have hD := n77_o9_norm_D_ge a k
    have hD0 : (1 - 2 * cexp (2 * π * I * a) ^ k) ≠ 0 := by
      intro h0'; rw [h0', norm_zero] at hD; linarith
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    refine (div_le_self (norm_nonneg _) hD).trans (hC k hk hhk hkk a ha)

/-- **v278 Theorem 311** (the odd-`k` volume rule for every fixed `h ≥ 1`). Let `h ≥ 1`,
`0 < a₁ ≤ a₂ < 1`, `z = e^{2πia}`, `k` odd prime to `h`. (1) There are `k₀`, `C` with
`|S_{h,k}(z) − 𝒲̃_{[h]}(T₀; p₀)Π(z; h/k)| ≤ C(h/k)|Π(z; h/k)|` for `k ≥ k₀`, `a ∈ [a₁, a₂]`.
(2) For `0 < a < 1`: `limsup (1/k)log|S_{h,k}(z)| ≤ Vol(z)/(2πh)`; along every sequence with
`|𝒲̃_{[h]}(T₀; p₀)| ≥ e^{−o(k)}` the limit is `Vol(z)/(2πh)`; if `|𝒲̃_{[h]}(T₀; p₀)| ≥ d > 0`,
then `S_{h,k} = 𝒲̃Π(1 + O(h/(dk)))`. (3) For `k ≥ k₀`, `a ∈ [a₁, a₂]` with `‖ka‖ > a₀`, the radial
limit `F(z; q₀)` exists, equals `S_{h,k}(z)/(1 − 2z^k)`, and
`|F(z; q₀) − 𝒲̃_{[h]}(T₀; p₀)Π/(1 − 2z^k)| ≤ C(h/k)|Π|`.

Scope: `K` is a closed interval `[a₁, a₂] ⊂ (0, 1)` (every compact `K ⊂ (0, 1)` lies in one);
`S_{h,k} = n77_o9_S h k`, `𝒲̃_{[h]} = n77_o9_W h`, `p₀ = n50_t291_p0 h k`, `T₀ = n77_o9_T0 h k a`,
`Π(z; h/k) = n53_Pi a (k/h)`, `Vol = n53_Vol a`. The `limsup` is written with `ε` (`log 0 = 0`),
"`≥ e^{−o(k)}`" as `≥ e^{−εkₙ}` eventually for every `ε > 0`, `O(h/(dk))` with explicit `k₀`, `C`
for each `d`. In (3), `‖ka‖ > a₀` is `z10_a0 < |ka − N|` with `−1/2 < ka − N ≤ 1/2`, the radial
limit is `s → 0⁺` in `F(z; q₀e^{−s})` (`V231.Fz`), from v236 Theorem 247 (`n76_thm247_b`).
The limit statement of (2) uses the finer error of the proof (`n77_o9_t311_both`):
`K₂(h/k)|𝒲̃||Π| + 3/(2√2 sin πa) + 8·2^h e^{−Vol·k/(πh)}|Π|`.

[formalises: v278 Theorem 311] -/
theorem n77_o9_t311 {h : ℕ} (hh : 0 < h) :
    (∀ a₁ a₂ : ℝ, 0 < a₁ → a₂ < 1 →
      ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂,
        ‖n77_o9_S h k (cexp (2 * π * I * a)) -
            n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
          C * (h / k) * ‖n53_Pi a (k / h)‖) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      (∀ ε > 0, ∃ k₁ : ℕ, ∀ k : ℕ, Odd k → h.Coprime k → k₁ ≤ k →
        Real.log ‖n77_o9_S h k (cexp (2 * π * I * a))‖ / k ≤ n53_Vol a / (2 * π * h) + ε) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
          ‖n77_o9_W h (n50_t291_p0 h (ks n)) (n77_o9_T0 h (ks n) a)‖) →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (2 * π * h)))) ∧
      (∀ d > 0, ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k →
        d ≤ ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)‖ →
        ‖n77_o9_S h k (cexp (2 * π * I * a)) -
            n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
          C * (h / (d * k)) *
            ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖)) ∧
    (∀ a₁ a₂ : ℝ, 0 < a₁ → a₂ < 1 →
      ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂, ∀ N : ℤ,
        -(1 / 2) < k * a - N → k * a - N ≤ 1 / 2 → z10_a0 < |k * a - N| →
        Tendsto (fun t : ℝ ↦ V231.Fz (cexp (2 * π * I * a)) (V231.zeta h k * cexp (-(t : ℂ))))
          (𝓝[>] 0)
          (𝓝 (n77_o9_S h k (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ k))) ∧
        ‖n77_o9_S h k (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ k) -
            n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) /
              (1 - 2 * cexp (2 * π * I * a) ^ k) * n53_Pi a (k / h)‖ ≤
          C * (h / k) * ‖n53_Pi a (k / h)‖) :=
  ⟨fun _ _ h0 h1 ↦ n77_o9_t311_one hh h0 h1,
    fun _ h0 h1 ↦ ⟨fun _ hε ↦ n77_o9_t311_limsup hh h0 h1 hε, n77_o9_t311_seq hh h0 h1⟩,
    fun _ _ h0 h1 ↦ n77_o9_t311_three hh h0 h1⟩

end MockTheta.N77
