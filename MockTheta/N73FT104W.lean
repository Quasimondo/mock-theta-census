module

public import MockTheta.N73FUH
public import MockTheta.N73FT105
public import MockTheta.N55DP76
import Mathlib.Tactic

/-!
# v97 Theorem 104 whole, v85 Observation M1, v97 Theorem 105 and v85 Observation M3

The vector `U₁` of `MockTheta.N73FU` (`k = 1`) has the components `u_{(3/10,1/6)} = u₁` (index
`(1, 0)`) and `u_{(1/10,1/6)} = u₃` (index `(0, 0)`). Its halves `F₁`, `F₃` (`n65fF`) are, by
`MockTheta.N73FUH` and Lemma P74 (iii), (iv):

* above the axis `F₁ = q^{11/60}𝒢(−1; q)`, `F₃ = q^{59/60}𝒢(−q; q)` (`q = e(z)`);
* below the axis `F₁ = −Q^{−11/60}P₁(Q)`, `F₃ = −Q^{1/60}P₃(Q)` (`Q = e(−z)`).

So `F = (F₁, F₃)` is the function `F` of v93–v97, and Theorem 104 (a) for vectors as in
Lemma P71 applies with the decay `n73f_hdec_U`; Lemma P76 identifies the limits.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N60 MockTheta.N64
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- The index of `u₁ = u_{(3/10, 1/6)}` in `U₁`. -/
abbrev n73f_i1 : Fin (1 + 1) × Fin 1 := (1, 0)
/-- The index of `u₃ = u_{(1/10, 1/6)}` in `U₁`. -/
abbrev n73f_i3 : Fin (1 + 1) × Fin 1 := (0, 0)

/-- `F₁`: the half of `u₁`. -/
def n73f_F1 (z : ℂ) : ℂ := n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) n73f_i1 z
/-- `F₃`: the half of `u₃`. -/
def n73f_F3 (z : ℂ) : ℂ := n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) n73f_i3 z

lemma n73f_cls1 : n73f_cls 1 n73f_i1 = n60f_a1 := by
  simp only [n73f_cls, n73f_i1, n60f_a1]; norm_num

lemma n73f_cls3 : n73f_cls 1 n73f_i3 = ((1 : ℝ) / 10, (1 : ℝ) / 6) := by
  simp only [n73f_cls, n73f_i3, n60f_ev, n60f_N1_eq, n60f_N2_eq]; norm_num

lemma n73f_a3_pt (n : ℤ × ℤ) :
    n60f_pt n60f_a3 (-n.1, n.2) = (-(n60f_pt (n73f_cls 1 n73f_i3) n).1,
      (n60f_pt (n73f_cls 1 n73f_i3) n).2) := by
  rw [n73f_cls3, n60f_a3_eq]
  ext
  · simp only [n60f_pt, Prod.fst_add, Int.cast_neg]; ring
  · simp only [n60f_pt, Prod.snd_add]

lemma n73f_Q_negfst (r : ℝ × ℝ) : n60f_Q 1 (-r.1, r.2) = n60f_Q 1 r := by
  rw [n60f_Q_eq, n60f_Q_eq]; ring

lemma n73f_w_negfst (r : ℝ × ℝ) :
    n60f_rhoA 1 (-r.1, r.2) + n60f_rhoP 1 (-r.1, r.2) = n60f_rhoA 1 r + n60f_rhoP 1 r := by
  simp only [n60f_rhoA_eq, n60f_rhoP_eq, abs_neg, mul_neg]

lemma n73f_negpow (m n : ℤ) : ((-1 : ℂ) ^ (-m + n)) = (-1) ^ (m + n) := by
  rw [show -m + n = (m + n) - 2 * m by ring, zpow_sub₀ (by norm_num), zpow_mul]
  simp

lemma n73f_lW_w (a : ℝ × ℝ) (n : ℤ × ℤ) : n65e_lW 1 a n =
    ((n60f_rhoA 1 (n60f_pt a n) + n60f_rhoP 1 (n60f_pt a n) : ℝ) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) := by
  rw [n65e_lW, n60f_rho_eq_w]

/-- The positive half of a class at `k = 1` is the series `n64_Nplus74`. -/
lemma n73f_gp_Nplus (a : ℝ × ℝ) (z : ℂ) : ∑' n, n73f_gp 1 a z n = n64_Nplus74 a z := by
  rw [n64_Nplus74]
  refine tsum_congr fun n ↦ ?_
  rw [n73f_gp, n73f_lW_w]
  split_ifs <;> push_cast <;> ring_nf

/-- The negative half of a class at `k = 1` is the series `n60f_Nminus` at `−z`. -/
lemma n73f_gm_Nminus (a : ℝ × ℝ) (z : ℂ) : ∑' n, n73f_gm 1 a z n = n60f_Nminus a (-z) := by
  rw [n60f_Nminus]
  refine tsum_congr fun n ↦ ?_
  rw [n73f_gm, n73f_lW_w]
  split_ifs with h
  · rw [abs_of_neg h]; push_cast; ring_nf
  · simp

lemma n73f_reindex (g : ℤ × ℤ → ℂ) : ∑' n, g n = ∑' n : ℤ × ℤ, g (-n.1, n.2) :=
  (((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).tsum_eq g).symm

lemma n73f_gp3 (z : ℂ) : ∑' n, n73f_gp 1 (n73f_cls 1 n73f_i3) z n = n64_Nplus74 n60f_a3 z := by
  rw [← n73f_gp_Nplus, n73f_reindex (n73f_gp 1 n60f_a3 z)]
  refine tsum_congr fun n ↦ ?_
  simp only [n73f_gp, n73f_lW_w, n73f_a3_pt, n73f_Q_negfst, n73f_w_negfst, n73f_negpow]

lemma n73f_gm3 (z : ℂ) : ∑' n, n73f_gm 1 (n73f_cls 1 n73f_i3) z n = n60f_Nminus n60f_a3 (-z) := by
  rw [← n73f_gm_Nminus, n73f_reindex (n73f_gm 1 n60f_a3 z)]
  refine tsum_congr fun n ↦ ?_
  simp only [n73f_gm, n73f_lW_w, n73f_a3_pt, n73f_Q_negfst, n73f_w_negfst, n73f_negpow]

/-- **`F` is the function of v93–v97**: above the axis `F₁ = q^{11/60}𝒢(−1; q)`,
`F₃ = q^{59/60}𝒢(−q; q)`; below `F₁ = −Q^{−11/60}P₁(Q)`, `F₃ = −Q^{1/60}P₃(Q)`, with `q = e(z)`,
`Q = e(−z)`, `q^s = e(sz)`, `Q^s = e(−sz)`. -/
theorem n73f_F_eq :
    (∀ z : ℂ, 0 < z.im →
      n73f_F1 z = cexp (2 * π * I * z * (11 / 60)) * n64_G (-1) (cexp (2 * π * I * z)) ∧
      n73f_F3 z = cexp (2 * π * I * z * (59 / 60)) *
        n64_G (-cexp (2 * π * I * z)) (cexp (2 * π * I * z))) ∧
    (∀ z : ℂ, z.im < 0 →
      n73f_F1 z = -(cexp (2 * π * I * (-z) * (-(11 / 60))) * n60f_P1 (-z)) ∧
      n73f_F3 z = -(cexp (2 * π * I * (-z) * (1 / 60)) * n60f_P3 (-z))) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨h1, h3⟩ := n64_lemmaP74_iii hz
    refine ⟨?_, ?_⟩
    · rw [n73f_F1, n73f_FU_pos _ hz, n73f_cls1, n73f_gp_Nplus, h1]
    · rw [n73f_F3, n73f_FU_pos _ hz, n73f_gp3, h3]
  · obtain ⟨h1, h3⟩ := n60_lemmaP74_iv (-z)
    refine ⟨?_, ?_⟩
    · rw [n73f_F1, n73f_FU_neg _ hz, n73f_cls1, n73f_gm_Nminus, h1]
    · rw [n73f_F3, n73f_FU_neg _ hz, n73f_gm3, h3]

/-! ### The limits -/

lemma n73f_xi_prim (x₀ : ℚ) : IsPrimitiveRoot (cexp (2 * π * I * (x₀ : ℂ))) x₀.den := by
  have hc : IsCoprime x₀.num (x₀.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using x₀.reduced)
  have h := Complex.isPrimitiveRoot_exp_of_isCoprime x₀.num x₀.den x₀.den_nz hc
  rwa [show ((x₀.num : ℂ) / (x₀.den : ℂ)) = (x₀ : ℂ) by
    rw [Rat.cast_def]] at h

lemma n73f_G_t (j : ℕ) (q : ℂ) : n64_G (-(q ^ j)) q = ∑' n, N55.n55d_t j q n := by
  refine tsum_congr fun n ↦ ?_
  rw [N55.n55d_t, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]

lemma n73f_G_fin (j : ℕ) (ξ : ℂ) (d : ℕ) :
    n73fG (-(ξ ^ j)) ξ d = ∑ n ∈ Finset.range d, N55.n55d_t j ξ n := rfl

/-- The vertical path `x₀ + is`, `s → 0+`, lies in the cone `ntCone 0 x₀` above the axis. -/
lemma n73f_path (x₀ : ℝ) : Tendsto (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0)
    (𝓝[ntCone 0 x₀ ∩ {w | 0 < w.im}] (x₀ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
  · have : Continuous fun s : ℝ ↦ (x₀ : ℂ) + s * I := by fun_prop
    have h := this.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · simp only [Set.mem_Ioi] at hs
    refine ⟨⟨by simpa using hs.ne', by simp⟩, by simpa using hs⟩

/-- Radial limits of `e(cz)·𝒢(−qʲ; q)` at `q → ξ = e(x₀)` (Lemma P76). -/
lemma n73f_radial (x₀ : ℚ) (j : ℕ) (c : ℂ) :
    Tendsto (fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * c) *
      n64_G (-(cexp (2 * π * I * ((x₀ : ℂ) + s * I)) ^ j)) (cexp (2 * π * I * ((x₀ : ℂ) + s * I))))
      (𝓝[>] 0) (𝓝 (cexp (2 * π * I * (x₀ : ℂ) * c) *
        n73fG (-(cexp (2 * π * I * (x₀ : ℂ)) ^ j)) (cexp (2 * π * I * (x₀ : ℂ))) x₀.den)) := by
  set ξ := cexp (2 * π * I * (x₀ : ℂ))
  have hξ := n73f_xi_prim x₀
  have hq : ∀ s : ℝ, cexp (2 * π * I * ((x₀ : ℂ) + s * I)) = ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) * ξ
      := fun s ↦ by
    rw [mul_add, Complex.exp_add, mul_comm, ofReal_exp]; congr 2
    push_cast; ring_nf; rw [I_sq]; ring
  have hP := (N55.n55d_lemmaP76 hξ x₀.den_pos j).2.2
  have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * π * s))) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
    · have h : Continuous fun s : ℝ ↦ Real.exp (-(2 * π * s)) := by fun_prop
      have := h.tendsto 0
      simp only [mul_zero, neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_Ioi] at hs
      rw [Set.mem_Iio, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hpre : Tendsto (fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * c)) (𝓝[>] 0)
      (𝓝 (cexp (2 * π * I * (x₀ : ℂ) * c))) := by
    have h : Continuous fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * c) := by fun_prop
    have := h.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hpre.mul ?_
  rw [n73f_G_fin]
  refine (hP.comp hρ).congr fun s ↦ ?_
  simp only [Function.comp_apply]
  rw [hq, n73f_G_t]

/-- The vector `U₁` in the setting of Lemma P71, its function `Ψ`, and Theorem 104 (a) for it. -/
lemma n73f_U1_limits :
    (∀ x₀ : ℚ, ∃ ℓ : Fin (1 + 1) × Fin 1 → ℂ, ∀ i (K : ℝ),
      Tendsto (n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) i) (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ))
        (𝓝 (ℓ i))) ∧
    ∀ i (K : ℝ), Tendsto (n65fF (n73f_kap 1) (n73f_AU 1) (1 / 2) i) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ))
      (𝓝 (2 * n73fLstar1 (n73f_kap 1) (n73f_AU 1) i 0)) := by
  obtain ⟨Φ, hd, he, -⟩ := n73f_P71 (n73f_setting_U (k := 1))
  exact n73f_theorem104_a n73f_setting_U hd he n73f_hdec_U

lemma n73f_F1_up (x₀ : ℚ) : (fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * (11 / 60)) *
      n64_G (-(cexp (2 * π * I * ((x₀ : ℂ) + s * I)) ^ 0)) (cexp (2 * π * I * ((x₀ : ℂ) + s * I))))
    =ᶠ[𝓝[>] 0] fun s ↦ n73f_F1 ((x₀ : ℂ) + s * I) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hz : 0 < ((x₀ : ℂ) + s * I).im := by simpa using hs
  rw [(n73f_F_eq.1 _ hz).1, pow_zero]

lemma n73f_F3_up (x₀ : ℚ) : (fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * (59 / 60)) *
      n64_G (-(cexp (2 * π * I * ((x₀ : ℂ) + s * I)) ^ 1)) (cexp (2 * π * I * ((x₀ : ℂ) + s * I))))
    =ᶠ[𝓝[>] 0] fun s ↦ n73f_F3 ((x₀ : ℂ) + s * I) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hz : 0 < ((x₀ : ℂ) + s * I).im := by simpa using hs
  rw [(n73f_F_eq.1 _ hz).2, pow_one]

/-- The limits of `F₁`, `F₃` at a rational point (Theorem 104 (a) and (b)). -/
lemma n73f_F_lim (x₀ : ℚ) (K : ℝ) :
    Tendsto n73f_F1 (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ)) (𝓝 (cexp (2 * π * I * (x₀ : ℂ) * (11 / 60)) *
      n73fG (-1) (cexp (2 * π * I * (x₀ : ℂ))) x₀.den)) ∧
    Tendsto n73f_F3 (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ)) (𝓝 (cexp (2 * π * I * (x₀ : ℂ) * (59 / 60)) *
      n73fG (-cexp (2 * π * I * (x₀ : ℂ))) (cexp (2 * π * I * (x₀ : ℂ))) x₀.den)) := by
  obtain ⟨ℓ, hℓ⟩ := n73f_U1_limits.1 x₀
  have hp : Tendsto (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0)
      (𝓝[ntCone 0 x₀] ((x₀ : ℝ) : ℂ)) := by
    have := (n73f_path x₀).mono_right (nhdsWithin_mono _ Set.inter_subset_left)
    simpa using this
  have e1 := tendsto_nhds_unique ((hℓ n73f_i1 0).comp hp)
    ((n73f_radial x₀ 0 (11 / 60)).congr' (n73f_F1_up x₀))
  have e3 := tendsto_nhds_unique ((hℓ n73f_i3 0).comp hp)
    ((n73f_radial x₀ 1 (59 / 60)).congr' (n73f_F3_up x₀))
  simp only [pow_zero, pow_one] at e1 e3
  exact ⟨e1 ▸ hℓ n73f_i1 K, e3 ▸ hℓ n73f_i3 K⟩

lemma n73f_neg_cone (w₀ : ℚ) (K : ℝ) : Tendsto (fun w : ℂ ↦ -w)
    (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
    (𝓝[ntCone K ((-w₀ : ℚ) : ℝ)] (((-w₀ : ℚ) : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦ ?_⟩
  · have h := (continuous_neg (G := ℂ)).tendsto ((w₀ : ℝ) : ℂ)
    rw [show -((w₀ : ℝ) : ℂ) = (((-w₀ : ℚ) : ℝ) : ℂ) by push_cast; ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  · obtain ⟨⟨h1, h2⟩, -⟩ := hw
    refine ⟨by simpa using h1, ?_⟩
    rw [neg_re, neg_im, abs_neg, show -w.re - (((-w₀ : ℚ) : ℝ)) = -(w.re - w₀) by push_cast; ring,
      abs_neg]
    exact h2

lemma n73f_P1_eq {w : ℂ} (hw : 0 < w.im) :
    n60f_P1 w = -cexp (2 * π * I * w * (11 / 60)) * n73f_F1 (-w) := by
  have h := (n73f_F_eq.2 (-w) (by simpa using hw)).1
  rw [neg_neg] at h
  have hE : cexp (2 * π * I * w * (11 / 60)) * cexp (2 * π * I * w * (-(11 / 60))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  rw [h]; linear_combination (-n60f_P1 w) * hE

lemma n73f_P3_eq {w : ℂ} (hw : 0 < w.im) :
    n60f_P3 w = -cexp (2 * π * I * w * (-(1 / 60))) * n73f_F3 (-w) := by
  have h := (n73f_F_eq.2 (-w) (by simpa using hw)).2
  rw [neg_neg] at h
  have hE : cexp (2 * π * I * w * (-(1 / 60))) * cexp (2 * π * I * w * (1 / 60)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  rw [h]; linear_combination (-n60f_P3 w) * hE

/-- The limits of `P₁`, `P₃` at a root of unity `ζ = e(w₀)` (Theorem 104 (c)), in the variable
`w` with `Q = e(w)`, inside every cone at `w₀` in the upper half-plane. -/
lemma n73f_P_lim (w₀ : ℚ) (K : ℝ) :
    Tendsto n60f_P1 (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n73fG (-1) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) ∧
    Tendsto n60f_P3 (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-((cexp (2 * π * I * (w₀ : ℂ)))⁻¹ * n73fG (-(cexp (2 * π * I * (w₀ : ℂ)))⁻¹)
        (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den))) := by
  obtain ⟨h1, h3⟩ := n73f_F_lim (-w₀) K
  have hn := n73f_neg_cone w₀ K
  have hup : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ), 0 < w.im :=
    eventually_nhdsWithin_of_forall fun w hw ↦ hw.2
  have hξ : cexp (2 * π * I * (((-w₀ : ℚ)) : ℂ)) = (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hd : (-w₀).den = w₀.den := Rat.den_neg_eq_den w₀
  rw [hξ, hd] at h1 h3
  have hc : ∀ c : ℂ, Tendsto (fun w ↦ cexp (2 * π * I * w * c))
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)) (𝓝 (cexp (2 * π * I * (w₀ : ℂ) * c))) := by
    intro c
    have h : Continuous fun w : ℂ ↦ cexp (2 * π * I * w * c) := by fun_prop
    have := h.tendsto ((w₀ : ℝ) : ℂ)
    rw [ofReal_ratCast] at this
    exact this.mono_left nhdsWithin_le_nhds
  constructor
  · have := ((hc (11 / 60)).neg.mul (h1.comp hn)).congr' (by
      filter_upwards [hup] with w hw; exact (n73f_P1_eq hw).symm)
    convert this using 2
    have hE : cexp (2 * π * I * (w₀ : ℂ) * (11 / 60)) *
        cexp (2 * π * I * (((-w₀ : ℚ)) : ℂ) * (11 / 60)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    linear_combination (n73fG (-1) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den) * hE
  · have := ((hc (-(1 / 60))).neg.mul (h3.comp hn)).congr' (by
      filter_upwards [hup] with w hw; exact (n73f_P3_eq hw).symm)
    convert this using 2
    have hE : cexp (2 * π * I * (w₀ : ℂ) * (-(1 / 60))) *
        cexp (2 * π * I * (((-w₀ : ℚ)) : ℂ) * (59 / 60)) = (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
    linear_combination (n73fG (-(cexp (2 * π * I * (w₀ : ℂ)))⁻¹)
      (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den) * hE

lemma n73f_G_one (z q : ℂ) : n73fG z q 1 = 1 := by
  simp [n73fG, qPochhammer]

/-- `Ψ(0) = 2L*₁(0) = (1, 1)` for `U₁`. -/
lemma n73f_Psi0 : 2 * n73fLstar1 (n73f_kap 1) (n73f_AU 1) n73f_i1 0 = 1 ∧
    2 * n73fLstar1 (n73f_kap 1) (n73f_AU 1) n73f_i3 0 = 1 := by
  have hp : Tendsto (fun s : ℝ ↦ ((0 : ℚ) : ℂ) + s * I) (𝓝[>] 0)
      (𝓝[ntCone 0 ((0 : ℚ) : ℝ)] ((((0 : ℚ) : ℝ)) : ℂ)) := by
    have := (n73f_path ((0 : ℚ) : ℝ)).mono_right (nhdsWithin_mono _ Set.inter_subset_left)
    simpa using this
  obtain ⟨h1, h3⟩ := n73f_F_lim 0 0
  have l1 := n73f_U1_limits.2 n73f_i1 0
  have l3 := n73f_U1_limits.2 n73f_i3 0
  simp only [Rat.cast_zero, ofReal_zero] at hp h1 h3
  simp only [ofReal_zero] at l1 l3
  refine ⟨tendsto_nhds_unique (l1.comp hp) (h1.comp hp) |>.trans ?_,
    tendsto_nhds_unique (l3.comp hp) (h3.comp hp) |>.trans ?_⟩ <;>
  simp [Rat.den_zero, n73f_G_one]

/-- **v97 Theorem 104.** Let `F = (F₁, F₃)` be the halves of `U = (u₁, u₃)` (`n73f_F1`,
`n73f_F3`): above the axis `F₁ = q^{11/60}𝒢(−1; q)`, `F₃ = q^{59/60}𝒢(−q; q)`, below the axis
`F₁ = −Q^{−11/60}P₁(Q)`, `F₃ = −Q^{1/60}P₃(Q)` (`q = e(z)`, `Q = 1/q`; the first conjunct).

* (a), (b) For every rational `x₀`, with `ξ = e(x₀)` of order `d` (the denominator of `x₀`), as
  `z → x₀` inside every double cone `|Re z − x₀| ≤ K|Im z|` (`Im z ≠ 0`, from above and from
  below): `F₁(z) → e(11x₀/60)·𝒢(−1; ξ)` and `F₃(z) → e(59x₀/60)·𝒢(−ξ; ξ)`, the finite sums
  `𝒢(z; ξ) = Σ_{n<d} zⁿξ^{n(n+1)/2}(ξ; ξ)ₙ`. At `x₀ = 0` the limit is `Ψ(0) = 2L*₁(0) = (1, 1)`.
* (c) For every root of unity `ζ = e(w₀)` (`w₀` rational, `ζ` of order `m`), as `Q = e(w) → ζ`
  with `w → w₀` inside every cone in the upper half-plane: `P₁ → −𝒢(−1; ζ⁻¹)` and
  `P₃ → −ζ⁻¹·𝒢(−ζ⁻¹; ζ⁻¹)`.

Scope: `F` is the half of Lemma P71 for the vector `U₁` of the `K₀`-series (`n73f_setting_U`),
identified with the `q`-series and the cone sums `P₁`, `P₃` of v85, v93 (`n60f_P1`, `n60f_P3`) by
Lemma P74 (iii), (iv); "non-tangentially inside the disc" in (c) is taken in the variable `w`,
`Q = e(w)` (cones at `w₀`); the radial limits of Lemma P76 identify the limits in (b).
[formalises: v97 Theorem 104] -/
theorem n73f_theorem104 :
    type_of% n73f_F_eq ∧
    (∀ (x₀ : ℚ) (K : ℝ), type_of% (n73f_F_lim x₀ K)) ∧
    type_of% n73f_Psi0 ∧
    ∀ (w₀ : ℚ) (K : ℝ), type_of% (n73f_P_lim w₀ K) :=
  ⟨n73f_F_eq, n73f_F_lim, n73f_Psi0, n73f_P_lim⟩

/-- **v85 Observation M1**: for `ζ = e(w₀)` a root of unity (`w₀` rational, `ζ` of order `m`),
`lim_{ε→0+} P₁(ζe^{−ε}) = −𝒢(−1; 1/ζ)`, the finite sum `Σ_{n<m} (−1)ⁿζ^{−n(n+1)/2}(ζ⁻¹; ζ⁻¹)ₙ`;
here `ζe^{−ε} = e(w₀ + iε/(2π))`. The same holds non-tangentially (Theorem 104 (c)).

Scope: `P₁` is the cone sum of v85 as a function of `w` with `Q = e(w)` (`n60f_P1`); the table
of numerical values is not formalised (it is the statement at the listed roots of unity).
[formalises: v85 Observation M1] -/
theorem n73f_obsM1 (w₀ : ℚ) :
    Tendsto (fun ε : ℝ ↦ n60f_P1 ((w₀ : ℂ) + (ε / (2 * π) : ℝ) * I)) (𝓝[>] 0)
      (𝓝 (-n73fG (-1) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) := by
  have hs : Tendsto (fun ε : ℝ ↦ ε / (2 * π)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ ?_⟩
    · have h := (continuous_id.div_const (2 * π)).tendsto (0 : ℝ)
      simp only [id, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_Ioi] at hε ⊢; positivity
  have h := (n73f_P_lim w₀ 0).1.comp ((n73f_path (w₀ : ℝ)).comp hs)
  simpa [Function.comp_def] using h

/-! ### Theorem 105 -/

/-- The lattice argument of Theorem 105 along any filter `l` with a function `q → ζ`. -/
lemma n73f_lattice {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {l : Filter ℂ}
    {q : ℂ → ℂ} (hl : Tendsto q l (𝓝 ζ)) (u : ℤ → ℂ → ℂ)
    (hrec : ∀ k : ℤ, ∀ᶠ w in l,
      u k w = 1 - q w ^ (k - 1) * u (k - 1) w + q w ^ (k - 2) * u (k - 2) w)
    (h0 : Tendsto (u 0) l (𝓝 (n73fG (-1) ζ⁻¹ m)))
    (h1 : Tendsto (u (-1)) l (𝓝 (n73fG (-ζ⁻¹) ζ⁻¹ m))) (k : ℤ) :
    Tendsto (u k) l (𝓝 (n73fG (-ζ ^ k) ζ⁻¹ m)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  set v : ℤ → ℂ := fun k ↦ n73fG (-ζ ^ k) ζ⁻¹ m
  have hpow : ∀ j : ℤ, Tendsto (fun w ↦ q w ^ j) l (𝓝 (ζ ^ j)) := fun j ↦
    ((continuousAt_zpow₀ ζ j (Or.inl hζ0)).tendsto).comp hl
  set P : ℤ → Prop := fun k ↦ Tendsto (u k) l (𝓝 (v k))
  have up : ∀ k, P k → P (k - 1) → P (k + 1) := by
    intro k hk hk1
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub ((hpow k).mul hk)).add
      ((hpow (k - 1)).mul hk1)
    have e := n73f_v_rec hζ hm (k + 1)
    simp only [add_sub_cancel_right, show k + 1 - 2 = k - 1 by ring] at e
    change Tendsto (u (k + 1)) l (𝓝 (v (k + 1)))
    simp only [v]; rw [e]
    refine h.congr' ?_
    filter_upwards [hrec (k + 1)] with w hw
    rw [hw]; simp only [add_sub_cancel_right, show k + 1 - 2 = k - 1 by ring]
  have down : ∀ k, P k → P (k - 1) → P (k - 2) := by
    intro k hk hk1
    have h := (hpow (-(k - 2))).mul ((hk.sub (tendsto_const_nhds (x := (1 : ℂ)))).add
      ((hpow (k - 1)).mul hk1))
    have e := n73f_v_rec hζ hm k
    have hz : ζ ^ (k - 2) ≠ 0 := zpow_ne_zero _ hζ0
    have e' : v (k - 2) = ζ ^ (-(k - 2)) * (v k - 1 + ζ ^ (k - 1) * v (k - 1)) := by
      simp only [v]; rw [e, zpow_neg]; field_simp; ring
    change Tendsto (u (k - 2)) l (𝓝 (v (k - 2)))
    rw [e']
    refine h.congr' ?_
    have hne : ∀ᶠ w in l, q w ^ (k - 2) ≠ 0 :=
      (hpow (k - 2)).eventually (isOpen_ne.mem_nhds hz)
    filter_upwards [hrec k, hne] with w hw hw0
    rw [hw, zpow_neg]; field_simp; ring
  have base : P 0 ∧ P (-1) := ⟨by simpa [P, v] using h0, by simpa [P, v, zpow_neg_one] using h1⟩
  have all : ∀ k : ℤ, P k ∧ P (k - 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using base
    | succ n ih => exact ⟨up n ih.1 ih.2, by simpa using ih.1⟩
    | pred n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have := down (-(n : ℤ)) ih.1 ih.2
      simpa [show -(n : ℤ) - 2 = -(n : ℤ) - 1 - 1 by ring] using this
  exact (all k).1

/-- **v97 Theorem 105**, given Theorem 103 in analytic form. Let `ζ = e(w₀)` be a root of unity
(`w₀` rational, `ζ` of order `m`), `K ≥ 0`, `l` the approach `w → w₀` inside the cone
`|Re w − w₀| ≤ K Im w` in the upper half-plane, `Q = e(w)`, and `u_k` (`k ∈ ℤ`) functions with
`u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}` near `w₀` in the cone (the rule of v85 for
`u_k = Ĝ(−Qᵏ)`), `u₀ = −P₁` and `u₋₁ = −Q·P₃` (Theorem 103: `Ĝ(−1) = −P₁`, `Ĝ(−1/Q) = −QP₃`).
Then `u_k → 𝒢(−ζᵏ; ζ⁻¹)` for every `k ∈ ℤ`, the finite sum of the member at `q = ζ⁻¹`,
`z = −q^{−k}`.

Scope: the lattice `u_k` is abstract, given by the three-term relation of v85; Theorem 103 (in
the repository a statement about formal power series, `MockTheta.ZS.theorem103_v96`) enters as
the hypothesis `u₀ = −P₁`, `u₋₁ = −QP₃` on the cone; Theorem 104 (c) is `n73f_P_lim`.
[formalises: v97 Theorem 105 (given Theorem 103)] -/
theorem n73f_theorem105_full (w₀ : ℚ) (K : ℝ) (u : ℤ → ℂ → ℂ)
    (hrec : ∀ k : ℤ, ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      u k w = 1 - cexp (2 * π * I * w) ^ (k - 1) * u (k - 1) w +
        cexp (2 * π * I * w) ^ (k - 2) * u (k - 2) w)
    (h103 : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      u 0 w = -n60f_P1 w ∧ u (-1) w = -(cexp (2 * π * I * w) * n60f_P3 w)) (k : ℤ) :
    Tendsto (u k) (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n73fG (-(cexp (2 * π * I * (w₀ : ℂ))) ^ k) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) := by
  set ζ := cexp (2 * π * I * (w₀ : ℂ))
  have hζ := n73f_xi_prim w₀
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hq : Tendsto (fun w ↦ cexp (2 * π * I * w)) (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}]
      ((w₀ : ℝ) : ℂ)) (𝓝 ζ) := by
    have h : Continuous fun w : ℂ ↦ cexp (2 * π * I * w) := by fun_prop
    have := h.tendsto ((w₀ : ℝ) : ℂ)
    rw [ofReal_ratCast] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨p1, p3⟩ := n73f_P_lim w₀ K
  refine n73f_lattice hζ w₀.den_pos hq u hrec ?_ ?_ k
  · refine (p1.neg.congr' ?_).trans (by rw [neg_neg])
    filter_upwards [h103] with w hw; rw [hw.1]
  · have := (hq.mul p3).neg
    refine (this.congr' ?_).trans ?_
    · filter_upwards [h103] with w hw; rw [hw.2]
    · have : -(ζ * -(ζ⁻¹ * n73fG (-ζ⁻¹) ζ⁻¹ w₀.den)) = n73fG (-ζ⁻¹) ζ⁻¹ w₀.den := by
        field_simp
      rw [this]

/-- **v85 Observation M3**: for every `k` the non-tangential (in particular radial) limits of
`Ĝ(−Qᵏ)` at a root of unity `ζ` are the member at `q = 1/ζ`, `z = −q^{−k}`, a finite sum; this
is `n73f_theorem105_full`.

Scope: as in `n73f_theorem105_full` (all `k ∈ ℤ`; the text checks `k = −1, 0, 1, 2`
numerically); Theorem 103 enters as the hypothesis `u₀ = −P₁`, `u₋₁ = −QP₃`.
[formalises: v85 Observation M3 (given Theorem 103)] -/
theorem n73f_obsM3_full (w₀ : ℚ) (K : ℝ) (u : ℤ → ℂ → ℂ)
    (hrec : ∀ k : ℤ, ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      u k w = 1 - cexp (2 * π * I * w) ^ (k - 1) * u (k - 1) w +
        cexp (2 * π * I * w) ^ (k - 2) * u (k - 2) w)
    (h103 : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      u 0 w = -n60f_P1 w ∧ u (-1) w = -(cexp (2 * π * I * w) * n60f_P3 w)) :
    ∀ k : ℤ, Tendsto (u k) (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n73fG (-(cexp (2 * π * I * (w₀ : ℂ))) ^ k) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) :=
  n73f_theorem105_full w₀ K u hrec h103

end MockTheta.N73
