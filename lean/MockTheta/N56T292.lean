module

public import MockTheta.N56T283
public import MockTheta.N50T291
public import MockTheta.N56U3
import Mathlib.Tactic

/-!
# v260 Theorem 292: the growth of `F_k(z)` at `q₀ = e^{2πih/k}`, `h` odd fixed, `k → ∞` even

Notation of v260 §0, §3: `h ≥ 1` odd, `k` even prime to `h`, `x₀ = h/k`, `b = x₀^{1/2}`,
`z = e^{2πia}`, `p₀ = e^{−πik/h}` (`N50.n50_t291_p0`), `T₀ = e^{πi(2a−1)k/h}`
(`N50.n50_t291_T0`), `F_k(z)` the finite sum of v231 Theorem 242 (`N50.n50_t291_Fk`),
`𝒲_{[h]} = Z2.zf_W h`, and `Π(z; x₀) = n53_Pi a (k/h)` (the `Π(a, X)` of v254 at `X = 1/x₀`).

* `n56_norm_zfc_le`, `n56_norm_zfW_le`: `|𝒲_{[h]}(T; p)| ≤ 2^{(h−1)/2+1}` for `|p| = |T| = 1`;
* `n56_norm_Pi_low`: `|Π(a, X)| ≥ (1/4)·(X/10)^{1/2}·e^{X·Vol(a)/(2π)}`;
* `n56_thm292`: **v260 Theorem 292**.
-/

@[expose] public section

open Complex Set Finset
open scoped Real

noncomputable section

namespace MockTheta.N56

open MockTheta.Z2 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N46
  MockTheta.N50 MockTheta.N51 MockTheta.N53

lemma n56_norm_zfc_le {p : ℂ} (hp : ‖p‖ = 1) (n : ℕ) : ‖zf_c p n‖ ≤ 2 ^ n := by
  induction n with
  | zero => simp [zf_c_zero]
  | succ n ih =>
    rw [zf_c_succ, norm_mul, norm_neg, norm_mul, norm_pow, hp, one_pow, one_mul,
      pow_succ (2 : ℝ) n]
    have : ‖1 - p ^ (2 * n + 1)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow, hp, one_pow]; norm_num
    have h0 := norm_nonneg (zf_c p n)
    nlinarith

/-- `|𝒲_{[h]}(T; p)| ≤ 2^{(h−1)/2+1}` for `|p| = |T| = 1`. -/
lemma n56_norm_zfW_le (h : ℕ) {p T : ℂ} (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) :
    ‖zf_W h p T‖ ≤ 2 ^ ((h - 1) / 2 + 1) := by
  unfold zf_W
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ range ((h - 1) / 2 + 1), ‖zf_c p n * T ^ n‖ ≤ 2 ^ n := fun n _ ↦ by
    rw [norm_mul, norm_pow, hT, one_pow, mul_one]; exact n56_norm_zfc_le hp n
  refine (sum_le_sum this).trans ?_
  have hg := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) ((h - 1) / 2 + 1)
  rw [hg]; norm_num

/-- `|Π(a, X)| ≥ (1/4)·(X/10)^{1/2}·e^{X·Vol(a)/(2π)}`. -/
lemma n56_norm_Pi_low {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℝ} (hX : 0 < X) :
    1 / 4 * Real.sqrt (X / 10) * Real.exp (X * n53_Vol a / (2 * π)) ≤ ‖n53_Pi a X‖ := by
  rw [n53_norm_Pi a hX, n53_kappa]
  obtain ⟨hWl, hWu, -⟩ := n56_W_bounds a
  have hm := n46_norm_W_mul a
  have h1W : 1 / 2 ≤ ‖1 + n46_W a‖ := by
    have : ‖1 + n46_W a‖ = 1 / ‖n46_W a‖ := by
      field_simp; linarith
    rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h2W : ‖1 + 2 * n46_W a‖ ≤ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith
  have h2W0 : 0 < ‖1 + 2 * n46_W a‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have hs1 : 1 / 2 ≤ Real.sqrt ‖n46_W a‖ := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hs2 : Real.sqrt (X / 10) ≤ Real.sqrt (X / (2 * ‖1 + 2 * n46_W a‖)) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hX.le (by positivity); linarith
  have hE := Real.exp_pos (X * n53_Vol a / (2 * π))
  calc 1 / 4 * Real.sqrt (X / 10) * Real.exp (X * n53_Vol a / (2 * π)) =
      (1 / 2) * (1 / 2) * Real.sqrt (X / 10) * Real.exp (X * n53_Vol a / (2 * π)) := by ring
    _ ≤ ‖1 + n46_W a‖ * Real.sqrt ‖n46_W a‖ * Real.sqrt (X / (2 * ‖1 + 2 * n46_W a‖)) *
        Real.exp (X * n53_Vol a / (2 * π)) := by gcongr

lemma n56_norm_exp_imag (y : ℝ) : ‖cexp (y * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I y

set_option maxHeartbeats 1000000 in
-- one estimate with many local definitions
/-- **v260 Theorem 292 with the finer error**: besides `|F_k − 𝒲Π| ≤ C(h/k)|Π|`, also
`|F_k − 𝒲Π| ≤ K₂(h/k)|𝒲||Π| + 1/(2√2 sin πa) + 8·2^{(h−1)/2+1}·e^{−Vol·k/(πh)}|Π|`
(the three terms of the proof in v260), with `𝒲 = 𝒲_{[h]}(T₀; p₀)`. -/
theorem n56_thm292_both {h : ℕ} (hodd : Odd h) {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ k₀ : ℕ, ∃ C K₂ : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂,
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖n53_Pi a (k / h)‖ ∧
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        K₂ * (h / k) * ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)‖ *
          ‖n53_Pi a (k / h)‖ + 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) +
        8 * 2 ^ ((h - 1) / 2 + 1) * Real.exp (-(n53_Vol a * (k / h) / π)) *
          ‖n53_Pi a (k / h)‖ := by
  have hpi := Real.pi_pos
  rcases lt_or_ge a₂ a₁ with h12 | h12
  · exact ⟨0, 0, 0, fun k _ _ _ a ha ↦ absurd (ha.1.trans ha.2) (not_le.2 h12)⟩
  have hh : 0 < h := hodd.pos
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
  set BW : ℝ := 2 ^ ((h - 1) / 2 + 1) with hBW
  have hBW0 : 0 ≤ BW := by positivity
  set DJ : ℝ := 1 / (2 * Real.sqrt 2 * sK) with hDJ
  set K₂ : ℝ := |K₁| + π with hK₂
  set C : ℝ := BW * K₂ + 1 + BW * (8 * π / m) with hC
  -- the range of `x = h/k`
  set x₂ : ℝ := min (min x₁ xK) (min (1 / (6 * π * (|CK| + 1))) (1 / K₂)) with hx₂
  have hx₂0 : 0 < x₂ := lt_min (lt_min hx₁ hxK) (lt_min (by positivity) (by positivity))
  set X₂ : ℝ := (DJ * 4 * Real.sqrt 10 * (2 * π / m)) ^ 2 with hX₂
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (h * (1 / x₂ + X₂))
  refine ⟨k₀, C, K₂, fun k hk hhk hkk a ha ↦ ?_⟩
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
  have hT291 := n50_t291 hodd hk hk0n (Nat.Coprime.symm hhk |>.symm) ha1.le
  have hx0 : n50_t291_x0 h k = ((x : ℝ) : ℂ) := rfl
  rw [hx0] at hT291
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
  set T0 := n50_t291_T0 h k a with hT0
  set Wh := zf_W h p0 T0
  set Wh2 := zf_W h p0 (p0 ^ 2 * T0)
  set Pm := n53_Pi a X with hPm
  set M13 := n51_M13 a W x
  -- norms of the roots of unity
  have hp0n : ‖p0‖ = 1 := by
    rw [hp0, n50_t291_p0, show -((π : ℂ) * I * k / h) = ((-(π * k / h)) : ℝ) * I by
      push_cast; ring]
    exact n56_norm_exp_imag _
  have hT0n : ‖T0‖ = 1 := by
    rw [hT0, n50_t291_T0, show (π : ℂ) * I * (2 * a - 1) * k / h =
      ((π * (2 * a - 1) * k / h) : ℝ) * I by push_cast; ring]
    exact n56_norm_exp_imag _
  have he : ‖e‖ = 1 := by
    rw [hedef, show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring]
    exact n56_norm_exp_imag _
  have hWh : ‖Wh‖ ≤ BW := n56_norm_zfW_le h hp0n hT0n
  have hWh2 : ‖Wh2‖ ≤ BW := n56_norm_zfW_le h hp0n (by rw [norm_mul, norm_pow, hp0n, hT0n]; simp)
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
  have hJ : ‖P * J‖ ≤ DJ := by
    refine (n43_lemmaJ hx (by positivity) (by linarith) ha0 ha1).2.2.trans ?_
    rw [hDJ]
    apply one_div_le_one_div_of_le (by positivity)
    have := hminS ha; simp only [Set.mem_ofPred_eq] at this
    gcongr
  have hPilow := n56_norm_Pi_low ha0 ha1 hX
  have hVa : m ≤ n53_Vol a := hmin ha
  have hJx : DJ ≤ x * ‖Pm‖ := by
    have hy : m * X / (2 * π) ≤ Real.exp (X * n53_Vol a / (2 * π)) := by
      refine le_trans ?_ (Real.add_one_le_exp _ |>.trans' le_rfl)
      have : m * X / (2 * π) ≤ X * n53_Vol a / (2 * π) := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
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
        apply div_le_div_of_nonneg_right _ hpi.le; nlinarith
      linarith
    rw [Real.exp_neg, hxX]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc (1 : ℝ) = (π / m * (1 / X)) * (m * X / π) := by field_simp
      _ ≤ (π / m * (1 / X)) * Real.exp (n53_Vol a * X / π) := by gcongr
      _ = _ := by ring
  -- assembly
  have hFk : n50_t291_Fk h k (cexp (2 * π * I * a)) - Wh * Pm =
      Wh * (-I * P * e * I1 - Pm) + I * e * (P * J) + I * e * p0 * T0 * Wh2 * (P * I2) := by
    rw [hT291]; ring
  rw [hFk]
  have hsum := norm_add₃_le (a := Wh * (-I * P * e * I1 - Pm)) (b := I * e * (P * J))
    (c := I * e * p0 * T0 * Wh2 * (P * I2))
  have hJ' := (n43_lemmaJ hx (show (0 : ℝ) < π / 18 by positivity) (by linarith) ha0 ha1).2.2
  have n1' : ‖Wh * (-I * P * e * I1 - Pm)‖ ≤ K₂ * x * ‖Wh‖ * ‖Pm‖ := by
    rw [norm_mul]
    calc ‖Wh‖ * ‖-I * P * e * I1 - Pm‖ ≤ ‖Wh‖ * (K₂ * x * ‖Pm‖) := by gcongr
      _ = _ := by ring
  have n2' : ‖I * e * (P * J)‖ ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by
    rw [norm_mul, norm_mul, norm_I, he, one_mul, one_mul]; exact hJ'
  have n3' : ‖I * e * p0 * T0 * Wh2 * (P * I2)‖ ≤
      8 * BW * Real.exp (-(n53_Vol a * X / π)) * ‖Pm‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, he, hp0n, hT0n]
    rw [one_mul, one_mul, one_mul, one_mul]
    calc ‖Wh2‖ * ‖P * I2‖ ≤ BW * (8 * Real.exp (-(n53_Vol a * X / π)) * ‖Pm‖) :=
          mul_le_mul hWh2 hI2 (norm_nonneg _) hBW0
      _ = _ := by ring
  refine ⟨?_, hsum.trans (add_le_add (add_le_add n1' n2') n3')⟩
  have n1 : ‖Wh * (-I * P * e * I1 - Pm)‖ ≤ BW * (K₂ * x * ‖Pm‖) := by
    rw [norm_mul]; exact mul_le_mul hWh hA (norm_nonneg _) hBW0
  have n2 : ‖I * e * (P * J)‖ ≤ x * ‖Pm‖ := by
    rw [norm_mul, norm_mul, norm_I, he, one_mul, one_mul]; exact hJ.trans hJx
  have n3 : ‖I * e * p0 * T0 * Wh2 * (P * I2)‖ ≤ BW * (8 * π / m) * x * ‖Pm‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, he, hp0n, hT0n]
    have hPm0 := norm_nonneg Pm
    calc 1 * 1 * 1 * 1 * ‖Wh2‖ * ‖P * I2‖ ≤ BW * (8 * (π / m * x) * ‖Pm‖) := by
          rw [one_mul, one_mul, one_mul, one_mul]
          refine mul_le_mul hWh2 (hI2.trans ?_) (norm_nonneg _) hBW0
          gcongr
      _ = _ := by ring
  calc ‖Wh * (-I * P * e * I1 - Pm) + I * e * (P * J) + I * e * p0 * T0 * Wh2 * (P * I2)‖
      ≤ ‖Wh * (-I * P * e * I1 - Pm)‖ + ‖I * e * (P * J)‖ +
        ‖I * e * p0 * T0 * Wh2 * (P * I2)‖ := norm_add₃_le
    _ ≤ BW * (K₂ * x * ‖Pm‖) + x * ‖Pm‖ + BW * (8 * π / m) * x * ‖Pm‖ :=
        add_le_add (add_le_add n1 n2) n3
    _ = C * x * ‖Pm‖ := by rw [hC]; ring

/-- [formalises: v260 Theorem 292]

Scope: `K` is a closed interval `[a₁, a₂]` with `0 < a₁`, `a₂ < 1` (every compact `K ⊂ (0, 1)`
lies in one). `F_k = n50_t291_Fk h k`, `𝒲_{[h]} = zf_W h`, `p₀ = n50_t291_p0 h k`,
`T₀ = n50_t291_T0 h k a`, `Π(z; h/k) = n53_Pi a (k/h)`; `k` runs over the even numbers prime to
`h` with `k ≥ k₀`. The constants `k₀`, `C` depend on `h`, `a₁`, `a₂`. Proof as in v260: Theorem
291 (`N50.n50_t291`), v22 Theorem 13 (a) uniformly on `K` (`n56_thm13_unif`), Lemma P351 (3)
(`n56_lemmaP351`), Lemma J of v23, and `|𝒲_{[h]}| ≤ 2^{(h−1)/2+1}` on the unit circle. -/
theorem n56_thm292 {h : ℕ} (hodd : Odd h) {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k → ∀ a ∈ Icc a₁ a₂,
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖n53_Pi a (k / h)‖ := by
  obtain ⟨k₀, C, _K₂, hC⟩ := n56_thm292_both hodd h0 h1
  exact ⟨k₀, C, fun k hk hhk hkk a ha ↦ (hC k hk hhk hkk a ha).1⟩

end MockTheta.N56
