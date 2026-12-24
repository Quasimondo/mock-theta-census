module

public import MockTheta.N73GLemma2L
public import MockTheta.N49B
public import MockTheta.N49Prop1
public import MockTheta.N34PhiB
import Mathlib.Tactic

/-!
# v15 Lemma 2′, right form on the right half, and the whole lemma

Notation of `MockTheta.N73GLemma2` and `MockTheta.N73GLemma2L`. The right half of the contour is
`w = ρe^{iα}` (`N49.n49_wR`), `α = arg x/2 − 10°`; then `−w` lies on the left half. On
`Re w ≥ 0` the `G` of v15 §1.1 is `N49.n49_GR w = −w² − Li₂(−e^{−w}) − π²/12`, and the
reflection `G(w) + G(−w) = −3w²/2` holds exactly (`n73g_GR_reflect`, with the left `G` of
`n73g_G`).

* `n73g_R_pair`: the inversion relation `R(y)·R(−y)·K₀e^{πiy²} = 1` of the products, where
  `N(−y) ≠ 0` and `D(−y) ≠ 0`;
* `n73g_lemma2_right_exact`: **the right form as an exact identity**:
  `C₀e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/12 + S_K(t, −w) − E}·D′`, `|E| ≤ C|t|^K`,
  `D′ = (−p₁/w′; p₁²)_∞^{∓1}`;
* `n73g_lemma2_right`: the right form with `O(1)` (`K = 1`);
* `n73g_lemma2`: **v15 Lemma 2′** (left form near `0` and on the left half, right form on the
  right half), uniformly on the sector of Theorem 2.
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N73

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N62 MockTheta.N66 MockTheta.N67 MockTheta.N69

/-- **Reflection** `G(w) + G(−w) = −3w²/2` for `Re w ≥ 0`, with the right `G = n49_GR` and the
left `G = n73g_G`. -/
lemma n73g_GR_reflect {w : ℂ} (hw : 0 ≤ w.re) : n49_GR w = -(3 * w ^ 2 / 2) - n73g_G (-w) := by
  have h := n49_mem_ball_neg hw
  rw [Metric.mem_closedBall, dist_zero_right] at h
  have hd := n49_Li2c_eq_Li2_disc h
  rw [n49_GR, n73g_G, hd]
  ring

/-- For `Im x > 0` the dual product `(−p₁w′; p₁²)_∞` (`p₁ = e^{−πi/x}`) does not vanish where
`Re(v/x) ≤ 0`. -/
lemma n73g_dual_ne_pos {x : ℂ} (hx0 : x ≠ 0) (hi : 0 < x.im) {v : ℂ} (hv : (v / x).re ≤ 0) :
    qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x))) ≠ 0 := by
  have hN : 0 < Complex.normSq x := Complex.normSq_pos.2 hx0
  have hpi := Real.pi_pos
  have hre1 : (-(π * I / x)).re = -(π * x.im / Complex.normSq x) := by
    rw [neg_re, div_re]; simp
  have hre2 : (-(2 * π * I / x)).re = -(2 * π * x.im / Complex.normSq x) := by
    rw [neg_re, div_re]; simp
  have hpos1 : 0 < π * x.im / Complex.normSq x := div_pos (by positivity) hN
  have hpos2 : 0 < 2 * π * x.im / Complex.normSq x := div_pos (by positivity) hN
  have hq : ‖cexp (-(2 * π * I / x))‖ < 1 := by
    rw [Complex.norm_exp, hre2]; exact Real.exp_lt_one_iff.2 (by linarith)
  have ha : ‖-cexp (-(π * I / x)) * cexp (v / x)‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, hre1]
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have : ‖-cexp (-(π * I / x)) * cexp (v / x) * cexp (-(2 * π * I / x)) ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc _ ≤ ‖-cexp (-(π * I / x)) * cexp (v / x)‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ < 1 := by rw [mul_one]; exact ha
  rw [h, norm_one] at this
  exact lt_irrefl _ this

/-- The inversion relation of the products: where `N(−y) ≠ 0` and `D(−y) ≠ 0`,
`R(y)·R(−y)·K₀e^{πiy²} = 1`. -/
lemma n73g_R_pair {X y : ℂ} (hX : 0 < X.im) (hN : z9_N X (-y) ≠ 0) (hD : z9_D X (-y) ≠ 0) :
    n34_e_R X y * n34_e_R X (-y) * (z9_K0 X * cexp (π * I * y ^ 2)) = 1 := by
  rw [n34_e_R_inv hX hD, n34_e_R_of_ne hN, z9_Phi, inv_div]
  have hK := n33_K0_ne hX
  have hE := Complex.exp_ne_zero (π * I * y ^ 2)
  field_simp

/-- The products at `y = v/(2πb)` for `Im x > 0`. -/
lemma n73g_prod_pos {x : ℂ} (hx0 : x ≠ 0) (v : ℂ) :
    z9_N x (v / (2 * π * z9_b x)) =
        qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) ∧
      z9_D x (v / (2 * π * z9_b x)) =
        qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x))) := by
  have hb : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hyb : 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / x := by
    calc 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / z9_b x ^ 2 := by field_simp
      _ = v / x := by rw [hb2]
  have hwb : 2 * π * z9_b x * (v / (2 * π * z9_b x)) = v := by field_simp
  constructor
  · unfold z9_N z9_aN z9_Q
    congr 1
    · rw [neg_mul, ← Complex.exp_add, hwb]
      congr 2; rw [n62_s_t]; ring
    · rw [n62_s_t]; congr 1; ring
  · unfold z9_D z9_aD z9_Qt
    rw [hyb]

/-- The products at `y = v/(2πb)` and the modulus `1/x`, for `Im x < 0`. -/
lemma n73g_prod_neg {x : ℂ} (hx0 : x ≠ 0) (hi : x.im < 0) (v : ℂ) :
    z9_N x⁻¹ (v / (2 * π * z9_b x)) =
        qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x)) ∧
      z9_D x⁻¹ (v / (2 * π * z9_b x)) =
        qPochhammerInf (-cexp (v + n62_s_t x / 2)) (cexp (n62_s_t x)) := by
  have hb : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hyb : 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / x := by
    calc 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / z9_b x ^ 2 := by field_simp
      _ = v / x := by rw [hb2]
  have hbi : z9_b x⁻¹ = (z9_b x)⁻¹ := n33_b_inv (Or.inr hi.ne)
  constructor
  · unfold z9_N z9_aN z9_Q
    congr 1
    · rw [hbi, show 2 * π * (z9_b x)⁻¹ * (v / (2 * π * z9_b x)) =
        2 * π * (v / (2 * π * z9_b x)) / z9_b x by ring, hyb]
      simp only [div_eq_mul_inv]
  · unfold z9_D z9_aD z9_Qt
    congr 1
    · rw [hbi, neg_mul, ← Complex.exp_add]
      congr 2
      rw [n62_s_t]; field_simp; ring
    · rw [n62_s_t, div_inv_eq_mul]; congr 1; ring

/-- The exponent identity behind the right form. -/
lemma n73g_right_exp (x v Gv S E : ℂ) (hx : x ≠ 0) :
    2 * (π ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 - ((Real.log 2 / 2 : ℝ) : ℂ)) -
        v ^ 2 / n62_s_t x =
      ((-(3 * v ^ 2 / 2) - Gv) / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 12 +
          S - E) +
        (Gv / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 - S + E) +
        π * I * (x + x⁻¹) / 12 + π * I * (v / (2 * π * z9_b x)) ^ 2 := by
  have hb : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hy : π * I * (v / (2 * π * z9_b x)) ^ 2 = I * v ^ 2 / (4 * π * x) := by
    rw [div_pow, mul_pow, hb2]; field_simp; ring
  rw [hy, n62_s_t]
  field_simp
  linear_combination (-(384 * (π : ℂ) ^ 2) - 1152 * v ^ 2) * I_sq

lemma n73g_wR_re (ρ α : ℝ) (hρ : 0 ≤ ρ) (hα : 0 ≤ Real.cos α) : 0 ≤ (n49_wR ρ α).re := by
  rw [n49_wR, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im]
  nlinarith

/-- `1/Φ_b(y)·1/Φ_b(−y)·Φ_b(0)²e^{πiy²} = 1` at `y = −v/(2πb)` for `v` on the left half of the
sector, `Φ_b(0)² = e^{πi(x + 1/x)/12}`. -/
lemma n73g_pair_left {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ n73g_Sec ε) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n34_e_iPhi x (-n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) *
        n34_e_iPhi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) *
        (cexp (π * I * (x + x⁻¹) / 12) *
          cexp (π * I * (-n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) ^ 2)) = 1 := by
  set v := n49_wL ρ (arg x / 2 - π / 18)
  have hx0 := hx.1
  obtain ⟨Cq, -, hQ⟩ := n69_a_qprod (K := 1) le_rfl (n73g_eta_pos hε)
  have hyp := n73g_left_hyp hε hx hρ
  have hv := n73g_re_div_x hx0 hx.2.2.1 hx.2.2.2.1 hρ
  have him := n73g_Sec_im hε hx
  have hs := n73g_sin_pos hε
  have hi : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him; exact absurd him (not_le.2 (by positivity))
  have hy : -v / (2 * π * z9_b x) = -(v / (2 * π * z9_b x)) := neg_div _ _
  rw [hy]
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hX := n34_e_im_inv_pos hi
    obtain ⟨hN, hD⟩ := n73g_prod_neg hx0 hi v
    have hN0 : z9_N x⁻¹ (-(-(v / (2 * π * z9_b x)))) ≠ 0 := by
      rw [neg_neg, hN]; exact n73g_dual_ne hx0 hi hv
    have hD0 : z9_D x⁻¹ (-(-(v / (2 * π * z9_b x)))) ≠ 0 := by
      rw [neg_neg, hD]
      rw [n73g_t1_of_neg hi] at hyp
      have hre : 0 < (-n62_s_t x).re := by rw [neg_re, n66_t_re]; nlinarith
      obtain ⟨E', -, hq⟩ := hQ _ v hre hyp
      rw [neg_div, sub_neg_eq_add, neg_neg] at hq
      rw [hq]; exact Complex.exp_ne_zero _
    have h := n73g_R_pair hX hN0 hD0
    rw [neg_neg, n34_K0 hX, inv_inv, add_comm x⁻¹ x] at h
    rw [n34_e_iPhi, n34_e_iPhi, if_neg (by linarith), if_pos hi, if_neg (by linarith), if_pos hi]
    exact h
  · obtain ⟨hN, hD⟩ := n73g_prod_pos hx0 v
    have hN0 : z9_N x (-(-(v / (2 * π * z9_b x)))) ≠ 0 := by
      rw [neg_neg, hN]
      rw [n73g_t1_of_pos hi] at hyp
      have hre : 0 < (n62_s_t x).re := by rw [n66_t_re]; positivity
      obtain ⟨E', -, hq⟩ := hQ _ v hre hyp
      rw [hq]; exact Complex.exp_ne_zero _
    have hD0 : z9_D x (-(-(v / (2 * π * z9_b x)))) ≠ 0 := by
      rw [neg_neg, hD]; exact n73g_dual_ne_pos hx0 hi hv
    have h := n73g_R_pair hi hN0 hD0
    rw [neg_neg, n34_K0 hi] at h
    rw [n34_e_iPhi, n34_e_iPhi, if_pos hi, if_pos hi]
    exact h

/-- **v15 Lemma 2′, right form, as an exact identity, on the right half of the sector of
Theorem 2.** For `ε > 0` and `K ≥ 1` there is `C` such that for all `x ∈ n73g_Sec ε` and
`w = ρe^{iα}` (`ρ ≥ 0`, `α = arg x/2 − 10°`):
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/12 + S_K(t, −w) − E}·D′`, `|E| ≤ C|t|^K`,
with the right `G = n49_GR` and `D′ = (−p₁/w′; p₁²)_∞^{∓1} = (n73g_D x (−w))⁻¹`; `E` is the error
of the left form at `−w`, and `C₀·Φ_b(0)^{−2} = 2^{−1/2}·e^{t/8}·C₀^{−1}` produces `t/12`. -/
theorem n73g_lemma2_right_exact {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x -
            ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 12 +
            n69_a_S K (n62_s_t x) (-n49_wR ρ (arg x / 2 - π / 18)) - E) *
            (n73g_D x (-n49_wR ρ (arg x / 2 - π / 18)))⁻¹ := by
  obtain ⟨C, hC, hL⟩ := n73g_lemma2_left hε hK
  refine ⟨C, hC, fun x hx ρ hρ ↦ ?_⟩
  have hx0 := hx.1
  have hre := n73g_wR_re ρ (arg x / 2 - π / 18) hρ (by linarith [n73g_Sec_cos_alpha hx])
  have hvw : n49_wR ρ (arg x / 2 - π / 18) = -n49_wL ρ (arg x / 2 - π / 18) := by
    simp [n49_wL, n49_wR]
  rw [n73g_GR_reflect hre]
  have hP := n73g_pair_left hε hx hρ
  obtain ⟨E, hE, heq⟩ := hL x hx ρ hρ
  refine ⟨E, hE, ?_⟩
  rw [hvw, neg_neg, neg_sq]
  rw [hvw] at hre
  set v := n49_wL ρ (arg x / 2 - π / 18)
  set t := n62_s_t x
  set Dd := n73g_D x v
  set P := n34_e_iPhi x (v / (2 * π * z9_b x))
  set Q := n34_e_iPhi x (-v / (2 * π * z9_b x))
  set A := n73g_G v / t - ((Real.log 2 / 2 : ℝ) : ℂ) + t / 24 - n69_a_S K t v + E
  set B := (-(3 * v ^ 2 / 2) - n73g_G v) / t - ((Real.log 2 / 2 : ℝ) : ℂ) + t / 12 +
    n69_a_S K t v - E
  set k1 := π * I * (x + x⁻¹) / 12
  set k2 := π * I * (-v / (2 * π * z9_b x)) ^ 2
  have hkey := n73g_right_exp x v (n73g_G v) (n69_a_S K t v) E hx0
  have hC0 := n69_a_C0_eq x
  set c := π ^ 2 / (12 * t) + t / 24 - ((Real.log 2 / 2 : ℝ) : ℂ)
  have h3 : cexp B * cexp A * (cexp k1 * cexp k2) =
      n62_s_C0 x * n62_s_C0 x * cexp (-(v ^ 2 / (2 * t))) * cexp (-(v ^ 2 / (2 * t))) := by
    rw [hC0, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have ht := n62_s_t_ne hx0
    have e : 2 * c - v ^ 2 / t = B + A + k1 + π * I * (v / (2 * π * z9_b x)) ^ 2 := hkey
    have hk2 : k2 = π * I * (v / (2 * π * z9_b x)) ^ 2 := by simp only [k2, neg_div, neg_sq]
    rw [hk2]
    linear_combination -e
  have hPQ : Q * P ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hP; exact zero_ne_one hP
  have hP0 : P ≠ 0 := right_ne_zero_of_mul hPQ
  have hC00 : n62_s_C0 x ≠ 0 := by rw [hC0]; exact Complex.exp_ne_zero _
  have hX : n62_s_C0 x * cexp (-(v ^ 2 / (2 * t))) * P ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC00 (Complex.exp_ne_zero _)) hP0
  have hDd : Dd ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; exact hX heq
  have h4 : Dd⁻¹ * Dd = 1 := inv_mul_cancel₀ hDd
  refine mul_right_cancel₀ hX ?_
  linear_combination (cexp B * cexp A) * hP - (Q * P) * h3 - (cexp B * cexp A) * h4 -
    (cexp B * Dd⁻¹) * heq

lemma n73g_S_one (t w : ℂ) : n69_a_S 1 t w = 0 := by
  simp [n69_a_S, bernoulliFun_one]

/-- **v15 Lemma 2′, right form, on the right half of the sector of Theorem 2**: for `ε > 0` there
is `C` such that for `x ∈ n73g_Sec ε` and `w = ρe^{iα}` (`ρ ≥ 0`, `α = arg x/2 − 10°`)
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t + R}·D′` with `|R| ≤ C`, `D′ = (−p₁/w′; p₁²)_∞^{∓1}`.

Scope: the sector is `n73g_Sec ε` (`|t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`, `|arg t + 90°| ≥ ε`,
`δ = 10°`); `G = n49_GR`, the `G` of v15 §1.1 on `Re w ≥ 0`; `D′ = (n73g_D x (−w))⁻¹`; the
`O(1)` term is explicit in `n73g_lemma2_right_exact`.
[formalises: v15 Lemma 2′ (right form on the right half, sector of Theorem 2)] -/
theorem n73g_lemma2_right {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ R : ℂ, ‖R‖ ≤ C ∧
        n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x + R) *
            (n73g_D x (-n49_wR ρ (arg x / 2 - π / 18)))⁻¹ := by
  obtain ⟨C, hC, h⟩ := n73g_lemma2_right_exact hε (K := 1) le_rfl
  refine ⟨Real.log 2 / 2 + 1 / 12 + C, by positivity, fun x hx ρ hρ ↦ ?_⟩
  obtain ⟨E, hE, heq⟩ := h x hx ρ hρ
  refine ⟨-((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 12 - E, ?_, ?_⟩
  · have ht : ‖n62_s_t x‖ ≤ 1 := by
      rw [n62_s_norm_t]
      have := hx.2.1
      have hpi := Real.pi_pos
      calc 2 * π * ‖x‖ ≤ 2 * π * (1 / (200 * π)) := by gcongr
        _ ≤ 1 := by field_simp; norm_num
    have hl : 0 ≤ Real.log 2 / 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    calc ‖-((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 12 - E‖
        ≤ ‖((Real.log 2 / 2 : ℝ) : ℂ)‖ + ‖n62_s_t x‖ / 12 + ‖E‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_div, Complex.norm_ofNat]
      _ ≤ Real.log 2 / 2 + 1 / 12 + C := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
          have h1 : ‖E‖ ≤ C := hE.trans (by rw [pow_one]; nlinarith)
          linarith
  · rw [heq, n73g_S_one]
    congr 2
    ring

/-- **v15 Lemma 2′ (two forms).** On the sector of Theorem 2 (`ε > 0`, `K ≥ 1`):
(1) the left form (2.1′) for `|w| ≤ η_ε/4` (`n73g_lemma2_disc`); (2) the left form on the left
half (`n73g_lemma2_left`); (3) the right form on the right half, exactly with the error of the left
form at `−w` (`n73g_lemma2_right_exact`), and (4) with `O(1)` (`n73g_lemma2_right`).

Scope: the sector is `n73g_Sec ε` (`|t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`, `|arg t + 90°| ≥ ε`,
contour `δ = 10°`); in (1) for `Im x < 0` the non-vanishing of the dual product is a hypothesis
and `η` is the uniform `η_ε`; the left `G` is `n73g_G` (principal `Li₂`), the right `G` is
`n49_GR`, related by the reflection `G(w) + G(−w) = −3w²/2` (`n73g_GR_reflect`).
[formalises: v15 Lemma 2′ (for Im x < 0 given that the dual product D does not vanish)] -/
theorem n73g_lemma2 {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ w : ℂ, ‖w‖ ≤ n73g_eta ε / 4 →
      (x.im < 0 → qPochhammerInf (-cexp (π * I / x) * cexp (w / x)) (cexp (2 * π * I / x)) ≠ 0) →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x)) =
          cexp (n73g_G w / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) w + E) * n73g_D x w) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(n49_wL ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n73g_G (n49_wL ρ (arg x / 2 - π / 18)) / n62_s_t x -
            ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) (n49_wL ρ (arg x / 2 - π / 18)) + E) *
            n73g_D x (n49_wL ρ (arg x / 2 - π / 18))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x -
            ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 12 +
            n69_a_S K (n62_s_t x) (-n49_wR ρ (arg x / 2 - π / 18)) - E) *
            (n73g_D x (-n49_wR ρ (arg x / 2 - π / 18)))⁻¹) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ R : ℂ, ‖R‖ ≤ C ∧
        n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x + R) *
            (n73g_D x (-n49_wR ρ (arg x / 2 - π / 18)))⁻¹) :=
  ⟨n73g_lemma2_disc hε hK, n73g_lemma2_left hε hK, n73g_lemma2_right_exact hε hK,
    n73g_lemma2_right hε⟩

end MockTheta.N73

end
