module

public import MockTheta.N77P9EL
import Mathlib.Tactic

/-!
# The sector engine with the top edge `Im w = π` allowed

`n77_p9_engine2`: `n77_p9_engine` for the relaxed condition `n77_p9_good`, which asks
`Re((w − πi)/x) ≤ 0` only for `Im w > π` (and nothing about `Re w`), so that a contour may run
along `Im w = π` with `Re w > 0` (the piece `C₃` of v279 Lemma P383). The proof is the same
(a copy of `N77P9EL`); only the bound `n77_p9_f_L2` changes.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 MockTheta.N76 QSeries.Analytic

/-- The relaxed good condition: as `n76_h_good`, with `Re((w − πi)/x) ≤ 0` only above
`Im w = π` and no condition on `Re w`. -/
def n77_p9_good (a c : ℝ) (x w₀ w : ℂ) : Prop :=
  -π < w.im ∧ w.im < 3 * π ∧ (π < w.im → ((w - π * I) / x).re ≤ 0) ∧
    ((n51_gV a w - n51_gV a w₀) * (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
      -(c * min (‖w - w₀‖ ^ 2) ‖w - w₀‖)

/-- `n77_p9_e_L2` for the relaxed condition. -/
theorem n77_p9_f_L2 {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (a : ℝ) {w : ℂ}
    (h1 : -π < w.im) (h2 : w.im < 3 * π) (h3 : π < w.im → ((w - π * I) / x).re ≤ 0) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      n77_p9_E εm * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  rcases le_or_gt w.im π with h | h
  · exact n77_p9_e_strip hεm hx0 harg hxs a h1 h
  · exact n77_p9_e_up hεm hx0 harg hxs a h.le h2 (h3 h)

/-- A certified contour for `I((a − 1)/b)` at `x` (as `n76_h_path`, with `Im p_n < π` in place
of `Im p_n ≤ 0`). -/
def n77_p9_f_path (a c : ℝ) (x : ℂ) (B s₀ : ℝ) (N : ℕ) (W d : ℂ) : Prop :=
  ∃ n j : ℕ, ∃ p : ℕ → ℂ, n ≤ N ∧ j < n ∧
    p j = Complex.log W + s₀ * d ∧ p (j + 1) = Complex.log W - s₀ * d ∧
    0 ≤ (p 0).im ∧ (p n).im < π ∧ (∀ i ≤ n, ‖p i - Complex.log W‖ ≤ B) ∧
    (∀ i < n, ∀ τ ∈ Icc (0 : ℝ) 1,
      n77_p9_good a c x (Complex.log W) (p i + τ * (p (i + 1) - p i))) ∧
    (∀ r : ℝ, 0 ≤ r → n77_p9_good a c x (Complex.log W) (p 0 - r) ∧
      n77_p9_good a c x (Complex.log W) (p n + r)) ∧
    (∀ i < n, i ≠ j → ∀ τ ∈ Icc (0 : ℝ) 1,
      s₀ ≤ ‖p i + τ * (p (i + 1) - p i) - Complex.log W‖) ∧
    (∀ r : ℝ, 0 ≤ r → s₀ ≤ ‖p 0 - r - Complex.log W‖ ∧ s₀ ≤ ‖p n + r - Complex.log W‖)

lemma n77_p9_f_good_le {εm : ℝ} (hεm : εm < π / 2) {a c : ℝ} {x w₀ w : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2))
    (h : n77_p9_good a c x w₀ w) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) * ‖cexp (n51_gV a w₀ / (-2 * π * I * x))‖ *
        Real.exp (-(c * min (‖w - w₀‖ ^ 2) ‖w - w₀‖) / ‖-2 * π * I * x‖) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [t, hx0, this, I_ne_zero]
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hL2 := n77_p9_f_L2 hεm hx0 harg hxs a h1 h2 h3
  refine hL2.trans ?_
  rw [mul_assoc ((2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)))]
  refine mul_le_mul_of_nonneg_left ?_ (n77_p9_E_pos εm).le
  set D : ℂ := (n51_gV a w - n51_gV a w₀) * (((‖t‖ : ℝ) : ℂ) / t)
  have e : n51_gV a w / t = n51_gV a w₀ / t + D * ((1 / ‖t‖ : ℝ) : ℂ) := by
    have hTc : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [D]; push_cast
    field_simp
    ring
  rw [e, Complex.norm_exp, Complex.norm_exp, Complex.add_re, Real.exp_add]
  gcongr
  rw [Complex.re_mul_ofReal]
  have := mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 hT.le)
  simpa [div_eq_mul_inv] using this

/-- **The rest of the contour.** -/
lemma n77_p9_f_rest {εm : ℝ} (hεm : εm < π / 2) {a c B s₀ : ℝ} {N n j : ℕ} {p : ℕ → ℂ}
    {x w₀ : ℂ} (hc : 0 < c)
    (hs₀ : 0 < s₀) (hx0 : x ≠ 0) (harg : |arg x| ≤ εm)
    (hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (hT1 : ‖(-2 * π * I * x : ℂ)‖ ≤ 1) (hnN : n ≤ N)
    (hpB : ∀ i ≤ n, ‖p i - w₀‖ ≤ B)
    (hseg : ∀ i < n, ∀ τ ∈ Icc (0 : ℝ) 1, n77_p9_good a c x w₀ (p i + τ * (p (i + 1) - p i)))
    (hray : ∀ r : ℝ, 0 ≤ r → n77_p9_good a c x w₀ (p 0 - r) ∧ n77_p9_good a c x w₀ (p n + r))
    (hsegd : ∀ i < n, i ≠ j → ∀ τ ∈ Icc (0 : ℝ) 1, s₀ ≤ ‖p i + τ * (p (i + 1) - p i) - w₀‖)
    (hrayd : ∀ r : ℝ, 0 ≤ r → s₀ ≤ ‖p 0 - r - w₀‖ ∧ s₀ ≤ ‖p n + r - w₀‖) :
    ‖(∫ r in Ioi (0 : ℝ), n54_s_F x (((a : ℂ) - 1) / z9_b x) (p 0 - r)) +
        (∑ i ∈ (Finset.range n).erase j,
          segInt (n54_s_F x (((a : ℂ) - 1) / z9_b x)) (p i) (p (i + 1))) +
        ∫ r in Ioi (0 : ℝ), n54_s_F x (((a : ℂ) - 1) / z9_b x) (p n + r)‖ ≤
      (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) *
        (2 * B * N + 2 * (Real.exp (c / 2 * (B + 1)) / (c / 2))) *
        ‖cexp (n51_gV a w₀ / (-2 * π * I * x))‖ *
        Real.exp (-(c * min (s₀ ^ 2) s₀ / 2 / ‖(-2 * π * I * x : ℂ)‖)) := by
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [t, hx0, this, I_ne_zero]
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set F := n54_s_F x (((a : ℂ) - 1) / z9_b x)
  set N0 := ‖cexp (n51_gV a w₀ / t)‖
  set E := Real.exp (-(c * min (s₀ ^ 2) s₀ / 2 / ‖t‖))
  set M := (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) * N0 * E with hM
  have hm00 : 0 ≤ min (s₀ ^ 2) s₀ := le_min (by positivity) hs₀.le
  have hM0 : 0 ≤ M := by positivity
  -- the bound at a point at distance `≥ s₀`
  have hpt : ∀ w : ℂ, n77_p9_good a c x w₀ w → s₀ ≤ ‖w - w₀‖ →
      ‖F w‖ ≤ M * Real.exp (-(c * min (‖w - w₀‖ ^ 2) ‖w - w₀‖ / 2)) := by
    intro w hg hd
    refine (n77_p9_f_good_le hεm hx0 harg hxs hg).trans ?_
    have h := n76_h_rest_pt (m := min (‖w - w₀‖ ^ 2) ‖w - w₀‖) hc hT hT1
      (n76_h_min_le hs₀.le hd) hm00
    simp only [M]
    rw [mul_assoc ((2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) * N0)]
    gcongr
  -- segments
  have hsegb : ∀ i ∈ (Finset.range n).erase j, ‖segInt F (p i) (p (i + 1))‖ ≤ M * (2 * B) := by
    intro i hi
    obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
    rw [Finset.mem_range] at hi
    refine (norm_segInt_le (B := M) fun τ hτ ↦ ?_).trans ?_
    · refine (hpt _ (hseg i hi τ hτ) (hsegd i hi hij τ hτ)).trans ?_
      have : Real.exp (-(c * min (‖p i + τ * (p (i + 1) - p i) - w₀‖ ^ 2)
          ‖p i + τ * (p (i + 1) - p i) - w₀‖ / 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.2
        have : 0 ≤ min (‖p i + τ * (p (i + 1) - p i) - w₀‖ ^ 2)
            ‖p i + τ * (p (i + 1) - p i) - w₀‖ := le_min (by positivity) (norm_nonneg _)
        have := mul_nonneg hc.le this
        linarith
      nlinarith
    · gcongr
      calc ‖p (i + 1) - p i‖ = ‖(p (i + 1) - w₀) - (p i - w₀)‖ := by ring_nf
        _ ≤ ‖p (i + 1) - w₀‖ + ‖p i - w₀‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hpB _ (by omega)) (hpB _ hi.le)
        _ = 2 * B := by ring
  have hsum : ‖∑ i ∈ (Finset.range n).erase j, segInt F (p i) (p (i + 1))‖ ≤ N * (M * (2 * B)) :=
    by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hsegb).trans ?_)
    rw [nsmul_eq_mul]
    have hcard : ((Finset.range n).erase j).card ≤ N :=
      (Finset.card_erase_le).trans ((Finset.card_range n).le.trans hnN)
    have h0 : 0 ≤ M * (2 * B) := by
      have := hpB 0 (Nat.zero_le _)
      have : 0 ≤ B := (norm_nonneg _).trans this
      positivity
    gcongr
  -- rays
  have hdecay : ∀ w : ℂ, ∀ r : ℝ, r - B ≤ ‖w - w₀‖ →
      Real.exp (-(c * min (‖w - w₀‖ ^ 2) ‖w - w₀‖ / 2)) ≤
        Real.exp (-(c / 2 * (r - (B + 1)))) := by
    intro w r hr
    apply Real.exp_le_exp.2
    have := n76_h_min_ge ‖w - w₀‖
    nlinarith
  have hL : ‖∫ r in Ioi (0 : ℝ), F (p 0 - r)‖ ≤ M * Real.exp (c / 2 * (B + 1)) / (c / 2) := by
    refine n76_h_ray (by positivity) fun r hr ↦ ?_
    refine (hpt _ (hray r hr).1 (hrayd r hr).1).trans ?_
    refine mul_le_mul_of_nonneg_left (hdecay _ r ?_) hM0
    have h1 := norm_sub_norm_le ((r : ℂ)) (p 0 - w₀)
    rw [show (r : ℂ) - (p 0 - w₀) = -(p 0 - r - w₀) by ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr] at h1
    linarith [hpB 0 (Nat.zero_le _)]
  have hR : ‖∫ r in Ioi (0 : ℝ), F (p n + r)‖ ≤ M * Real.exp (c / 2 * (B + 1)) / (c / 2) := by
    refine n76_h_ray (by positivity) fun r hr ↦ ?_
    refine (hpt _ (hray r hr).2 (hrayd r hr).2).trans ?_
    refine mul_le_mul_of_nonneg_left (hdecay _ r ?_) hM0
    have h1 := norm_sub_norm_le ((r : ℂ)) (-(p n - w₀))
    rw [norm_neg, show (r : ℂ) - -(p n - w₀) = p n + r - w₀ by ring, Complex.norm_real,
      Real.norm_of_nonneg hr] at h1
    linarith [hpB n le_rfl]
  calc _ ≤ ‖∫ r in Ioi (0 : ℝ), F (p 0 - r)‖ +
        ‖∑ i ∈ (Finset.range n).erase j, segInt F (p i) (p (i + 1))‖ +
        ‖∫ r in Ioi (0 : ℝ), F (p n + r)‖ := norm_add₃_le
    _ ≤ M * Real.exp (c / 2 * (B + 1)) / (c / 2) + N * (M * (2 * B)) +
        M * Real.exp (c / 2 * (B + 1)) / (c / 2) := by gcongr
    _ = _ := by simp only [M]; ring


set_option maxHeartbeats 3200000 in
-- one long assembly
/-- **The engine.** Uniform saddle point asymptotics of `I((a − 1)/b)` on certified contours. -/
theorem n77_p9_engine2 {εm : ℝ} (hεm0 : 0 ≤ εm) (hεm : εm < π / 2) {c ρ B s₀ : ℝ} (N : ℕ)
    (hc : 0 < c) (hρ : 0 < ρ) (hρ2 : ρ ≤ π / 2)
    (hB : 0 ≤ B) (hs₀ : 0 < s₀) (hs₀ρ : s₀ ≤ ρ / 2) :
    ∃ x₁ K : ℝ, 0 < x₁ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ W d x : ℂ, ∀ δ : ℝ,
      0 < x.im → |arg x| ≤ εm → ‖x‖ ≤ x₁ → 0 < δ → δ < π / 2 - εm / 2 →
      W ≠ 0 → 0 ≤ W.im → 1 + W ≠ 0 → 1 + 2 * W ≠ 0 → n53_vc_Vp a (Complex.log W) = 0 →
      ‖Complex.log W‖ ≤ B → |(Complex.log W).im| ≤ π - 2 * ρ →
      ‖d‖ = 1 → d.re ≤ 0 → 0 ≤ d.im → n77_p9_f_path a c x B s₀ N W d →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤ K * ‖x‖ * ‖n67_u_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₄, Φ3, A, hC₄, hΦ3, hA, hTay⟩ := n76_h_taylor hρ hρ2 hB
  obtain ⟨CB, hCB, hnear⟩ := n77_p9_e_near hεm hρ
  have hE63 : 0 < Real.exp ((30 * n77_p9_kap εm + 3) * π) := Real.exp_pos _
  set Cl : ℝ := (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) + CB + 1 with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  obtain ⟨T₀, hT₀, KL, hKL⟩ := laplace_amp_rel (c := c) (r := s₀) (C₄ := C₄) (Φ3 := Φ3)
    (C := Cl) (G0 := 1) (G1 := 0) (L := 0) (A := A) (γ := 1) hc hs₀ hC₄ hΦ3 hCl0 zero_le_one
    le_rfl le_rfl hA one_pos
  set m₀ : ℝ := min (s₀ ^ 2) s₀ with hm₀
  have hm₀0 : 0 < m₀ := lt_min (by positivity) hs₀
  set κ : ℝ := c * m₀ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set Q : ℝ := (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) *
    (2 * B * N + 2 * (Real.exp (c / 2 * (B + 1)) / (c / 2)))
    with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set K2 : ℝ := Q * (2 / κ ^ 2) / Real.sqrt (2 * π / A) with hK2
  have hsA : 0 < Real.sqrt (2 * π / A) := Real.sqrt_pos.2 (by positivity)
  have hK20 : 0 ≤ K2 := by positivity
  have hcm : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  refine ⟨min (min (1 / 4) (Real.cos εm / 2)) (min (T₀ / (2 * π)) (1 / (2 * π))),
    (|KL| + K2) * (2 * π),
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro a ha0 ha1 W d x δ hxi harg hxx hδ hδ3 hW0 hWi h1W h2W hcrit hwB hwim hd1 hdre hdim
    hpath
  obtain ⟨n, j, p, hnN, hjn, hpj, hpj1, hp0, hpn, hpB, hseg, hray, hsegd, hrayd⟩ := hpath
  set w₀ := Complex.log W with hw₀
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxx.trans (min_le_left _ _)
  obtain ⟨hxr, -, hx14⟩ := n77_p9_e_sec hεm hx0 harg hxs
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [t, hx0, this, I_ne_zero]
  have hTn : ‖t‖ = 2 * π * ‖x‖ := by
    simp only [t]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]; ring
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hxx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ ≤ 1 / (2 * π) := hxx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTT₀ : ‖t‖ ≤ T₀ := by
    rw [hTn]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hT1 : ‖t‖ ≤ 1 := by
    rw [hTn]; rw [le_div_iff₀ (by positivity)] at hx2; linarith
  set F := n54_s_F x (((a : ℂ) - 1) / z9_b x) with hF
  set V0 := n51_gV a w₀ with hV0
  set N0 := ‖cexp (V0 / t)‖ with hN0
  -- the contour identity
  have hδ' : δ < π / 2 - |arg (z9_b x)| := by
    rw [n54_s_arg_b hx0, abs_div, abs_two]; linarith
  have hline := n77_p9_e_line hxi hxr (((a : ℂ) - 1) / z9_b x) hδ hδ'
  obtain ⟨CL, XL, hL⟩ := n77_p9_e_left hεm hx0 harg hxs hxi ha1 ha0
  obtain ⟨CR, XR, hR⟩ := n77_p9_e_right hεm hx0 harg hxs hxi ha1 ha0
  have hpim : ∀ i ≤ n, -π < (p i).im := by
    intro i hi
    rcases hi.lt_or_eq with h | rfl
    · have := (hseg i h 0 ⟨le_rfl, zero_le_one⟩).1
      simpa using this
    · have := (hray 0 le_rfl).2.1
      simpa using this
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨-, -, -, hpoly⟩ := integral_eq_polyline (f := F) (c := -π) (by linarith)
    (fun w hw ↦ n62_g_F_diff hxr _ hw) n p hpim (C := max CL CR) (X₀ := max XL XR)
    (κ := 1 / (2 * π * ‖x‖ ^ 2)) (by positivity)
    (fun w hw hi ↦ by
      rw [uIcc_of_le hp0] at hi
      have h3 : (p 0).im < 3 * π := by
        have := (hray 0 le_rfl).1.2.1; simpa using this
      refine (hL w (by linarith [le_max_left XL XR]) hi.1 (by linarith [hi.2])).trans ?_
      gcongr; exact le_max_left _ _)
    (fun w hw hi ↦ by
      have h3 : -π < (p n).im := hpim n le_rfl
      rw [Set.mem_uIcc] at hi
      have hw1 : -π < w.im := by rcases hi with h | h <;> linarith [h.1, h.2]
      have hw2 : w.im < π := by rcases hi with h | h <;> linarith [h.1, h.2]
      refine (hR w (by linarith [le_max_right XL XR]) hw1 hw2).trans ?_
      gcongr; exact le_max_right _ _)
  -- the core
  have hcore : ∀ σ : ℝ, |σ| ≤ s₀ → n77_p9_good a c x w₀ (w₀ - σ * d) := by
    intro σ hσ
    have hτ : (σ + s₀) / (2 * s₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [(abs_le.1 hσ).1]) (by positivity),
        (div_le_one (by positivity)).2 (by linarith [(abs_le.1 hσ).2])⟩
    have h := hseg j hjn _ hτ
    have e : p j + (((σ + s₀) / (2 * s₀) : ℝ) : ℂ) * (p (j + 1) - p j) = w₀ - σ * d := by
      rw [hpj, hpj1]
      have : (s₀ : ℂ) ≠ 0 := by exact_mod_cast hs₀.ne'
      push_cast
      field_simp
      ring
    rwa [e] at h
  have hcn : ∀ σ : ℝ, ‖w₀ - σ * d - w₀‖ = |σ| := fun σ ↦ by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hd1,
      mul_one]
  have hcim : ∀ σ : ℝ, |σ| ≤ s₀ → |(w₀ - σ * d).im| ≤ π - ρ := by
    intro σ hσ
    have h1 := abs_im_le_norm ((σ : ℂ) * d)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hd1, mul_one] at h1
    rw [sub_im]
    have := abs_sub (w₀.im) ((σ : ℂ) * d).im
    linarith
  have hcslit : ∀ σ : ℝ, |σ| ≤ s₀ → 1 + cexp (w₀ - σ * d) ∈ slitPlane := fun σ hσ ↦
    n76_h_slit (by linarith [hcim σ hσ])
  -- the functions of the Laplace lemma
  set cl : ℝ → ℝ := fun s ↦ max (-s₀) (min s s₀) with hcl
  have hclm : ∀ s, |cl s| ≤ s₀ := fun s ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcle : ∀ s, |s| ≤ s₀ → cl s = s := fun s hs ↦ by
    simp only [cl]
    rw [min_eq_left (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
  set mm : ℝ → ℝ := fun s ↦ min (s ^ 2) |s| with hmm
  set k : ℂ := ((‖t‖ : ℝ) : ℂ) / t with hk
  have hTc : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hkk : t / ((‖t‖ : ℝ) : ℂ) * k = 1 := by simp only [k]; field_simp
  have hkn : ‖k‖ = 1 := by
    simp only [k]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le]
    exact div_self hT.ne'
  set Vf : ℝ → ℂ := fun s ↦ n51_gV a (w₀ - (cl s : ℂ) * d) -
    ((c * (mm s - mm (cl s)) : ℝ) : ℂ) * (t / ((‖t‖ : ℝ) : ℂ)) with hVf
  set f : ℝ → ℂ := (Icc (-s₀) s₀).indicator (fun s ↦ F (w₀ - s * d) * (-d)) with hf
  have hVfe : ∀ s, |s| ≤ s₀ → Vf s = n51_gV a (w₀ - s * d) := fun s hs ↦ by
    simp only [Vf, hcle s hs, sub_self, mul_zero, ofReal_zero, zero_mul, sub_zero]
  have hfe : ∀ s, |s| ≤ s₀ → f s = F (w₀ - s * d) * (-d) := fun s hs ↦
    Set.indicator_of_mem (abs_le.1 hs) _
  have hf0 : ∀ s, ¬ |s| ≤ s₀ → f s = 0 := fun s hs ↦
    Set.indicator_of_notMem (fun h ↦ hs (abs_le.2 h)) _
  -- (L1)
  have hL1 : ∀ s : ℝ, ((Vf s - V0) * k).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    have e : (Vf s - V0) * k = (n51_gV a (w₀ - (cl s : ℂ) * d) - V0) * k -
        ((c * (mm s - mm (cl s)) : ℝ) : ℂ) := by
      simp only [Vf]
      linear_combination (-((c * (mm s - mm (cl s)) : ℝ) : ℂ)) * hkk
    rw [e, sub_re, ofReal_re]
    have hg := (hcore (cl s) (hclm s)).2.2.2
    rw [hcn, sq_abs] at hg
    simp only [mm] at hg ⊢
    nlinarith
  -- Taylor
  obtain ⟨hV2A, A3', hA3', hT3⟩ := hTay a ha0 ha1 w₀ hwB hwim hcrit
  set A2 : ℂ := n53_vc_V2 w₀ * d ^ 2 with hA2
  set A3 : ℂ := -(A3' * d ^ 3) with hA3
  have hTaylor : ∀ s : ℝ, |s| ≤ s₀ →
      ‖Vf s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    rw [hVfe s hs]
    have hu : ‖-((s : ℂ) * d)‖ ≤ ρ / 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hd1, mul_one]; linarith
    have h := hT3 _ hu
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hd1, mul_one] at h
    rw [show s ^ 4 = |s| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    refine le_of_eq_of_le ?_ h
    congr 1
    simp only [A2, A3, ← sub_eq_add_neg]
    ring
  -- Re(A₂·|t|/t) < 0
  set σ : ℝ := min (min s₀ 1) (c / (4 * (Φ3 + C₄ + 1))) with hσ
  have hσ0 : 0 < σ := lt_min (lt_min hs₀ one_pos) (by positivity)
  have hσs : σ ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hσ1 : σ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hσc : σ * (4 * (Φ3 + C₄ + 1)) ≤ c := by
    have := min_le_right (min s₀ 1) (c / (4 * (Φ3 + C₄ + 1)))
    rw [le_div_iff₀ (by positivity)] at this; exact this
  have hReA : (A2 * k).re < 0 := by
    have h1 := hL1 σ
    have h2 := hTaylor σ (by rw [abs_of_pos hσ0]; exact hσs)
    rw [abs_of_pos hσ0, min_eq_left (by nlinarith)] at h1
    set X := Vf σ - V0
    have e : A2 / 2 * (σ : ℂ) ^ 2 * k = (A2 * k) * ((σ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (A2 / 2 * (σ : ℂ) ^ 2 * k).re ≤ -(c * σ ^ 2) + ‖X - A2 / 2 * σ ^ 2‖ := by
      have : A2 / 2 * (σ : ℂ) ^ 2 * k = X * k - (X - A2 / 2 * σ ^ 2) * k := by ring
      rw [this, sub_re]
      have h7 := abs_re_le_norm ((X - A2 / 2 * (σ : ℂ) ^ 2) * k)
      rw [norm_mul, hkn, mul_one] at h7
      have h8 := neg_le_abs ((X - A2 / 2 * (σ : ℂ) ^ 2) * k).re
      have h9 : (X * k).re ≤ -(c * σ ^ 2) := h1
      linarith
    have h4 : ‖X - A2 / 2 * σ ^ 2‖ ≤ Φ3 * σ ^ 3 + C₄ * σ ^ 4 := by
      have : X - A2 / 2 * σ ^ 2 = (X - A2 / 2 * σ ^ 2 - A3 * σ ^ 3) + A3 * σ ^ 3 := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      have : ‖A3‖ ≤ Φ3 := by
        simp only [A3]; rw [norm_neg, norm_mul, norm_pow, hd1, one_pow, mul_one]; exact hA3'
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ σ ^ 3)
      linarith
    rw [e, re_mul_ofReal] at h3
    have h5 : Φ3 * σ ^ 3 + C₄ * σ ^ 4 ≤ c * σ ^ 2 / 4 := by
      have : σ ^ 4 ≤ σ ^ 3 := by
        have := pow_le_pow_of_le_one hσ0.le hσ1 (by norm_num : 3 ≤ 4); exact this
      have h6 : (Φ3 + C₄) * σ ≤ c / 4 := by
        have : (Φ3 + C₄) * σ ≤ (Φ3 + C₄ + 1) * σ := by nlinarith
        have h10 : (Φ3 + C₄ + 1) * σ * 4 ≤ c := by linarith [hσc]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this hC₄, sq_nonneg σ]
    have : 0 < c * σ ^ 2 := by positivity
    have : (A2 * k).re * (σ ^ 2 / 2) < 0 := by linarith
    have hs2 : 0 < σ ^ 2 / 2 := by positivity
    by_contra hcon; push Not at hcon
    nlinarith
  have hA2ne : A2 ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_re] at hReA; exact lt_irrefl _ hReA
  have hA2A : ‖A2‖ ≤ A := by
    simp only [A2]; rw [norm_mul, norm_pow, hd1, one_pow, mul_one]; exact hV2A
  -- measurability
  have hVc : ∀ σ : ℝ, |σ| ≤ s₀ → ContinuousAt (n51_gV a) (w₀ - σ * d) := fun σ hσ ↦ by
    rw [n76_h_gV_eq]; exact (n53_vl_hasDerivAt_V a (hcslit σ hσ)).continuousAt
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hmmc : Continuous mm := (continuous_pow 2).min continuous_abs
  have hVm : Measurable Vf := by
    refine Continuous.measurable (Continuous.sub ?_ ?_)
    · refine continuous_iff_continuousAt.2 fun s ↦ ?_
      exact (hVc (cl s) (hclm s)).comp (f := fun s : ℝ ↦ w₀ - (cl s : ℂ) * d)
        (continuous_const.sub ((continuous_ofReal.comp hclc).mul continuous_const)).continuousAt
    · exact (continuous_ofReal.comp (continuous_const.mul (hmmc.sub (hmmc.comp hclc)))).mul
        continuous_const
  have hfm : AEStronglyMeasurable f := by
    refine (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
      (ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Icc)
    have hs' : |s| ≤ s₀ := abs_le.2 hs
    refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
    exact (n62_g_F_diff hxr _ (hcore s hs').1).continuousAt.comp
      (f := fun s : ℝ ↦ w₀ - (s : ℂ) * d) (by fun_prop)
  -- the bounds
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ Cl * Real.exp (Cl * |s|) * ‖cexp (Vf s / t)‖ := by
    intro s
    have hexp : 1 ≤ Real.exp (Cl * |s|) := Real.one_le_exp (by positivity)
    by_cases hs : |s| ≤ s₀
    · rw [hfe s hs, hVfe s hs, norm_mul, norm_neg, hd1, mul_one]
      obtain ⟨h1, h2, h3, -⟩ := hcore s hs
      refine (n77_p9_f_L2 hεm hx0 harg hxs a h1 h2 h3).trans ?_
      unfold n77_p9_E
      have := norm_nonneg (cexp (n51_gV a (w₀ - s * d) / t))
      have : (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) ≤ Cl * Real.exp (Cl * |s|) := by
        have : (2 * Real.exp ((30 * n77_p9_kap εm + 3) * π)) ≤ Cl := by simp only [Cl]; linarith
        nlinarith
      gcongr
    · rw [hf0 s hs, norm_zero]; positivity
  have hfl : ∀ s : ℝ, |s| ≤ s₀ →
      ‖f s - cexp (Vf s / t) * (fun _ ↦ -d) s‖ ≤ Cl * ‖t‖ * ‖cexp (Vf s / t)‖ := by
    intro s hs
    rw [hfe s hs, hVfe s hs, ← sub_mul, norm_mul, norm_neg, hd1, mul_one]
    refine (hnear x hx0 harg hxs a _ (hcim s hs)).trans ?_
    have := norm_nonneg (cexp (n51_gV a (w₀ - s * d) / t))
    have : CB ≤ Cl := by simp only [Cl]; linarith
    gcongr
  have hnd : ‖-d‖ = 1 := by rw [norm_neg, hd1]
  have hA3n : ‖A3‖ ≤ Φ3 := by
    simp only [A3]; rw [norm_neg, norm_mul, norm_pow, hd1, one_pow, mul_one]; exact hA3'
  have hgb : ∀ s : ℝ, ‖(fun _ : ℝ ↦ -d) s‖ ≤ Cl * Real.exp (Cl * |s|) := fun s ↦ by
    simp only [hnd]
    have : 1 ≤ Real.exp (Cl * |s|) := Real.one_le_exp (by positivity)
    have : 1 ≤ Cl := by simp only [Cl]; linarith
    nlinarith
  have hgT : ∀ s : ℝ, |s| ≤ s₀ →
      ‖(fun _ : ℝ ↦ -d) s - -d - 0 * (s : ℂ)‖ ≤ 0 * s ^ 2 := fun s _ ↦ by simp
  obtain ⟨-, hmain⟩ := hKL t ht0 hTT₀ V0 A2 A3 (-d) 0 Vf f (fun _ ↦ -d) hA2ne hA2A
    hnd.ge hA3n hnd.le (by simp) hVm measurable_const hfm hTaylor hL1 hgT hgb hfb hfl
  -- the root
  have hV2 : n53_vc_V2 w₀ = -(1 + 2 * W) / (1 + W) := n76_h_V2_log hW0 h1W
  set Mlap : ℂ := (2 * π * t / -A2) ^ (1 / 2 : ℂ) * cexp (V0 / t) * -d with hMlap
  have hadm : 0 < (2 * π * t / (-(-(1 + 2 * W) / (1 + W)) * d ^ 2)).re := by
    rw [neg_mul, ← hV2]
    have e : 2 * π * t / -(n53_vc_V2 w₀ * d ^ 2) = ((2 * π * ‖t‖ : ℝ) : ℂ) * (-(A2 * k))⁻¹ := by
      simp only [k, A2]
      have : n53_vc_V2 w₀ * d ^ 2 ≠ 0 := hA2ne
      push_cast
      field_simp
    rw [e, re_ofReal_mul, inv_re]
    have hne : -(A2 * k) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hA2ne (by
      simp only [k]; exact div_ne_zero hTc ht0))
    have : 0 < normSq (-(A2 * k)) := normSq_pos.2 hne
    have : 0 < (-(A2 * k)).re := by rw [neg_re]; linarith
    positivity
  have hroot := n76_h_root hWi h1W h2W hd1 hdre hdim hxr hxi hadm
  have hMl : Mlap = -I * (2 * π * t / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (V0 / t) := by
    simp only [Mlap]
    rw [show -A2 = -(-(1 + 2 * W) / (1 + W)) * d ^ 2 by simp only [A2, hV2]; ring, ← hroot]
    ring
  have hM : n67_u_M a W x = 1 / (2 * π * z9_b x) * Mlap := by
    rw [hMl]; simp only [n67_u_M, V0, n51_gV, w₀, t]; ring
  -- the rest
  have hrest := n77_p9_f_rest hεm (a := a) (N := N) (j := j) hc hs₀ hx0 harg hxs hT1 hnN hpB
    hseg hray hsegd hrayd
  set Rest := (∫ r in Ioi (0 : ℝ), F (p 0 - r)) +
    (∑ i ∈ (Finset.range n).erase j, segInt F (p i) (p (i + 1))) +
    ∫ r in Ioi (0 : ℝ), F (p n + r) with hRest
  have hcoreq : segInt F (p j) (p (j + 1)) = ∫ s, f s := by
    rw [hpj, hpj1, n76_h_seg_core F w₀ d hs₀, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  have hsplit : ∫ s : ℝ, F s = (∫ s, f s) + Rest := by
    rw [hpoly, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hjn), hcoreq]
    simp only [Rest]; ring
  -- the norms
  have hMn : ‖Mlap‖ = Real.sqrt (2 * π * ‖t‖ / ‖A2‖) * N0 := by
    simp only [Mlap]
    rw [norm_mul, norm_mul, lm_norm_sqrt, norm_neg, hd1, mul_one, norm_div, norm_neg, norm_mul,
      norm_mul, Complex.norm_real, Complex.norm_two, Real.norm_of_nonneg hpi.le]
  have hA2p : 0 < ‖A2‖ := norm_pos_iff.2 hA2ne
  have hlow : Real.sqrt (2 * π / A) * Real.sqrt ‖t‖ * N0 ≤ ‖Mlap‖ := by
    rw [hMn, ← Real.sqrt_mul (by positivity)]
    gcongr
    rw [show 2 * π / A * ‖t‖ = 2 * π * ‖t‖ / A by ring]
    exact div_le_div_of_nonneg_left (by positivity) hA2p hA2A
  have hE := n76_h_exp_small hκ0 hT
  have hsq : ‖t‖ ^ 2 ≤ ‖t‖ * Real.sqrt ‖t‖ := by
    have h1 : ‖t‖ ≤ Real.sqrt ‖t‖ := by
      rw [Real.le_sqrt hT.le hT.le]; nlinarith
    nlinarith
  have hRb : ‖Rest‖ ≤ K2 * ‖t‖ * ‖Mlap‖ := by
    refine hrest.trans ?_
    have hN00 : 0 ≤ N0 := norm_nonneg _
    have e1 : Real.exp (-(c * min (s₀ ^ 2) s₀ / 2 / ‖t‖)) = Real.exp (-(κ / ‖t‖)) := rfl
    rw [e1]
    calc Q * N0 * Real.exp (-(κ / ‖t‖)) ≤ Q * N0 * (2 / κ ^ 2 * ‖t‖ ^ 2) := by gcongr
      _ ≤ Q * N0 * (2 / κ ^ 2 * (‖t‖ * Real.sqrt ‖t‖)) := by gcongr
      _ = K2 * ‖t‖ * (Real.sqrt (2 * π / A) * Real.sqrt ‖t‖ * N0) := by
          simp only [K2]; field_simp
      _ ≤ K2 * ‖t‖ * ‖Mlap‖ := by gcongr
  -- assembly
  rw [hline, hM, hsplit]
  have e : 1 / (2 * π * z9_b x) * ((∫ s, f s) + Rest) - 1 / (2 * π * z9_b x) * Mlap =
      1 / (2 * π * z9_b x) * (((∫ s, f s) - Mlap) + Rest) := by ring
  rw [e, norm_mul, norm_mul (1 / (2 * π * z9_b x))]
  have hmain' : ‖(∫ s, f s) - Mlap‖ ≤ KL * ‖t‖ * ‖Mlap‖ := by
    simpa only [Mlap] using hmain
  have hb : ‖((∫ s, f s) - Mlap) + Rest‖ ≤ (|KL| + K2) * (2 * π) * ‖x‖ * ‖Mlap‖ := by
    refine (norm_add_le _ _).trans ?_
    have : KL * ‖t‖ * ‖Mlap‖ ≤ |KL| * ‖t‖ * ‖Mlap‖ := by
      gcongr; exact le_abs_self KL
    rw [hTn] at hmain' hRb this
    nlinarith
  calc ‖1 / (2 * π * z9_b x)‖ * ‖((∫ s, f s) - Mlap) + Rest‖ ≤
      ‖1 / (2 * π * z9_b x)‖ * ((|KL| + K2) * (2 * π) * ‖x‖ * ‖Mlap‖) := by gcongr
    _ = _ := by ring

end MockTheta.N77
