module

public import MockTheta.N77PV274C
public import MockTheta.N77TCusp
public import MockTheta.N58RIdent
import Mathlib.Tactic

/-!
# v274 Corollary 141: upgraded exclusions

By `N77PV274C.n77_pp_theorem305a_decomp`, every member of `n77_pp_ClassD` (mock modular forms of
every finite depth in the shape of Lemma P371 (i), weakly holomorphic modular forms, partial and
false theta functions, finite sums of products) has modular growth at every rational cusp. The
functions of v28 Theorem 19 lack it at `0`, those of v120 Corollary 13 and v121 Corollary 14 at
`½` (`p = −1`).

* `n77_pp_mg_half`: modular growth survives `x ↦ x/2`, so modular growth at `X = ½`
  (`n77_pp_MGat ½`) gives modular growth of `x ↦ f((x + 1)/2)` (`N77TCusp`);
* `n77_pp_R_not_classD`: `θ₄R₁ = 2ψ₁* − f₁*`, `θ₄R₀ = f₀* − 2ψ₀*` (`N58RIdent`) grow like `ψ*`
  at `0`, and `θ₄` is in the class, so `θ₄R₁`, `θ₄R₀`, `R₁`, `R₀` are not;
* `n77_pp_corollary141` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189
open QSeries.Modular MockTheta.N58 MockTheta.N6 MockTheta.N47 MockTheta.N62

/-- Modular growth at `0` survives `x ↦ x/2`. -/
lemma n77_pp_mg_half {g : ℂ → ℂ} (hg : n67_c_modGrowth g) :
    n67_c_modGrowth fun x ↦ g (x / 2) := by
  obtain ⟨D, hD, h⟩ := hg
  refine ⟨2 * D, by positivity, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C, B, hC⟩ := h ε hε hε2
  refine ⟨|C| * 2 ^ B, B, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hxa, hxb, hx1⟩ := hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have harg : arg (x / 2) = arg x := by
    rw [div_eq_mul_inv, mul_comm, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num)]
  have hnorm : ‖x / 2‖ = ‖x‖ / 2 := by rw [norm_div]; simp
  have hmem : x / 2 ∈ n67_c_cone ε :=
    ⟨div_ne_zero hx0 two_ne_zero, harg ▸ hxa, harg ▸ hxb, by rw [hnorm]; linarith⟩
  have h1 := hC _ hmem
  rw [harg, hnorm] at h1
  have e1 : (‖x‖ / 2) ^ (-B) = 2 ^ B * ‖x‖ ^ (-B) := by
    rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg hn.le]
    field_simp
  have e2 : D * Real.sin (arg x) / (‖x‖ / 2) = 2 * D * Real.sin (arg x) / ‖x‖ := by
    field_simp
  rw [e1, e2] at h1
  refine h1.trans ?_
  have : 0 ≤ 2 ^ B * ‖x‖ ^ (-B) * Real.exp (2 * D * Real.sin (arg x) / ‖x‖) := by positivity
  nlinarith [le_abs_self C]

/-- Modular growth at the cusp `½` gives modular growth of `x ↦ f((x + 1)/2)` at `0`. -/
lemma n77_pp_mg_at_half {f : ℂ → ℂ} (hf : n77_pp_MGat ((1 / 2 : ℚ) : ℝ) f) :
    n67_c_modGrowth fun x ↦ f ((x + 1) / 2) := by
  have := n77_pp_mg_half hf
  refine n67_c_mg_congr this fun x _ ↦ ?_
  congr 1
  push_cast
  ring

/-- A function of `p` without modular growth at `p = −1` (in the variable `x`, `p = −e^{πix}`)
is, as a function of `X` with `p = e(X)`, not in `n77_pp_ClassD`. -/
theorem n77_pp_not_classD_half {G : ℂ → ℂ} (h : ¬ n74_d_modGrowth fun x ↦ G (n74_d_p x)) :
    ¬ n77_pp_ClassD fun X ↦ G (cexp (2 * π * I * X)) := fun hc ↦ by
  have := n77_gg_mg_of_n67 (n77_pp_mg_at_half
    (n77_pp_theorem305a_decomp.2.2.2.2 _ hc (1 / 2)))
  simp only [n77_tt_e_half] at this
  exact h this

/-- A function without modular growth at `0` is not in `n77_pp_ClassD`. -/
theorem n77_pp_not_classD_zero {f : ℂ → ℂ} (h : ¬ n67_c_modGrowth f) : ¬ n77_pp_ClassD f :=
  fun hc ↦ h <| by
    have := n77_pp_theorem305a_decomp.2.2.2.2 _ hc 0
    simpa [n77_pp_MGat] using this

/-! ### `θ₄R₁`, `θ₄R₀`, `R₀`, `R₁` -/

/-- If `|a|/d₁ → 1`, `|b|/d₂ → 1` and `d₂/d₁ → 0`, then `|c·a + b|/(|c|·d₁) → 1`. -/
lemma n77_pp_dom {a b : ℝ → ℂ} {d₁ d₂ : ℝ → ℝ} {c : ℂ} (hc : c ≠ 0)
    (ha : Tendsto (fun r ↦ ‖a r‖ / d₁ r) (𝓝[>] 0) (𝓝 1))
    (hb : Tendsto (fun r ↦ ‖b r‖ / d₂ r) (𝓝[>] 0) (𝓝 1))
    (hd : Tendsto (fun r ↦ d₂ r / d₁ r) (𝓝[>] 0) (𝓝 0))
    (hpos : ∀ᶠ r in 𝓝[>] 0, 0 < d₁ r ∧ 0 < d₂ r) :
    Tendsto (fun r ↦ ‖c * a r + b r‖ / (‖c‖ * d₁ r)) (𝓝[>] 0) (𝓝 1) := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hZ : Tendsto (fun r ↦ ‖b r‖ / d₂ r * (d₂ r / d₁ r) / ‖c‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hb.mul hd).div_const ‖c‖
  have hY : Tendsto (fun r ↦ ‖a r‖ / d₁ r - ‖b r‖ / d₂ r * (d₂ r / d₁ r) / ‖c‖)
      (𝓝[>] 0) (𝓝 1) := by simpa using ha.sub hZ
  have hY' : Tendsto (fun r ↦ ‖a r‖ / d₁ r + ‖b r‖ / d₂ r * (d₂ r / d₁ r) / ‖c‖)
      (𝓝[>] 0) (𝓝 1) := by simpa using ha.add hZ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hY hY' ?_ ?_
  · filter_upwards [hpos] with r ⟨h1, h2⟩
    have e : ‖a r‖ / d₁ r - ‖b r‖ / d₂ r * (d₂ r / d₁ r) / ‖c‖ =
        (‖c * a r‖ - ‖b r‖) / (‖c‖ * d₁ r) := by
      rw [norm_mul]; field_simp
    rw [e]
    gcongr
    have := norm_sub_le (c * a r + b r) (b r)
    rw [add_sub_cancel_right] at this
    linarith
  · filter_upwards [hpos] with r ⟨h1, h2⟩
    have e : ‖a r‖ / d₁ r + ‖b r‖ / d₂ r * (d₂ r / d₁ r) / ‖c‖ =
        (‖c * a r‖ + ‖b r‖) / (‖c‖ * d₁ r) := by
      rw [norm_mul]; field_simp
    rw [e]
    gcongr
    exact norm_add_le _ _

/-- The two growth rates of v28 Theorem 19 differ by `e^{−π sin ε/r}`. -/
lemma n77_pp_ratio {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) :
    Tendsto (fun r : ℝ ↦ (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))) /
      (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have h1 : Tendsto (fun r : ℝ ↦ -(π * Real.sin ε) * r⁻¹) (𝓝[>] 0) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by nlinarith)
  have h2 : Tendsto (fun r : ℝ ↦ 2 * Real.exp (-(π * Real.sin ε) * r⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hP : 0 < (2 * π * r) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hE : Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) =
      Real.exp (-(π * Real.sin ε) * r⁻¹) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hE, eq_div_iff (by positivity)]
  ring

/-- `θ₄(q)` as a function of `x` (`q = e(x)`) is in the class (a partial theta function plus a
constant). -/
lemma n77_pp_theta4_classD : n77_pp_ClassD fun x ↦ n6_c101_theta4 (qOf x) := by
  have h1 : n77_pp_ClassD fun _ ↦ (1 : ℂ) := by
    refine .theta ⟨fun n ↦ if n = 0 then 1 else 0, 1, 0, 0, 1, one_pos, fun n ↦ ?_,
      fun x _ ↦ ?_⟩
    · by_cases hn : n = 0 <;> simp [hn]
    · rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
      simp
  have h2 : n77_pp_ClassD fun x ↦
      ∑' n : ℕ, (2 * (-1) ^ (n + 1) : ℂ) * (((n : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) *
        cexp (2 * π * I * x * ((n : ℂ) + (1 : ℝ)) ^ 2 / ((1 : ℝ) : ℂ)) :=
    .theta ⟨fun n ↦ 2 * (-1) ^ (n + 1), 2, 0, 1, 1, one_pos, fun n ↦ by simp,
      fun x _ ↦ rfl⟩
  refine .congr (h1.add h2) fun x _ ↦ ?_
  simp only [n6_c101_theta4, Real.rpow_zero, Complex.ofReal_one, mul_one, div_one]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [qOf_pow, qOf]
  push_cast
  ring_nf

/-- `θ₄R₁ = 2ψ₁* − f₁*` has no modular growth at `0`. -/
lemma n77_pp_theta4R1_not_mg :
    ¬ n67_c_modGrowth fun x ↦ 2 * n21_F (qOf x) (-1) + -n21_Fc (qOf x) (-1) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  refine n67_c_key _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦ ⟨2 * n62_A, by positivity, ?_⟩
  have ha := ((n62_u_thm19 h0).1 (h1.trans (by linarith))).1
  have hb := ((n62_u_thm19 h0).2 h1).1
  have hd := n77_pp_ratio h0 (by linarith)
  have := n77_pp_dom (c := 2) two_ne_zero ha (b := fun r ↦ -n21_Fc (qOf (r * cexp (ε * I))) (-1))
    (by simpa only [norm_neg] using hb) hd (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have : 0 < (2 * π * r) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      constructor <;> positivity)
  refine this.congr fun r ↦ ?_
  simp only [Complex.norm_ofNat]
  ring_nf

/-- `θ₄R₀ = f₀* − 2ψ₀*` has no modular growth at `0`. -/
lemma n77_pp_theta4R0_not_mg :
    ¬ n67_c_modGrowth fun x ↦
      -2 * (qOf x * n21_F (qOf x) (-qOf x)) + n21_Fc (qOf x) (-(qOf x)⁻¹) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  refine n67_c_key _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦ ⟨2 * n62_A, by positivity, ?_⟩
  have ha := ((n62_u_thm19 h0).1 (h1.trans (by linarith))).2
  have hb := ((n62_u_thm19 h0).2 h1).2
  have hd := n77_pp_ratio h0 (by linarith)
  have := n77_pp_dom (c := -2) (by norm_num) ha hb hd (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have : 0 < (2 * π * r) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      constructor <;> positivity)
  refine this.congr fun r ↦ ?_
  simp only [norm_neg, Complex.norm_ofNat]
  ring_nf

lemma n77_pp_f1_eq (q : ℂ) : n58_r_f 1 q = n21_Fc q (-1) := by
  unfold n58_r_f n21_Fc; exact tsum_congr fun n ↦ by ring_nf

lemma n77_pp_f0_eq {q : ℂ} (hq : q ≠ 0) : n58_r_f 0 q = n21_Fc q (-q⁻¹) := by
  unfold n58_r_f n21_Fc
  refine tsum_congr fun n ↦ ?_
  simp only [zero_mul, add_zero]
  rw [neg_pow (q⁻¹), inv_pow, pow_add]
  field_simp

/-- `θ₄R₁`, `θ₄R₀`, `R₁`, `R₀` (functions of `x`, `q = e(x)`) are not in the class. -/
theorem n77_pp_R_not_classD :
    ¬ n77_pp_ClassD (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
    ¬ n77_pp_ClassD (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) ∧
    ¬ n77_pp_ClassD (fun x ↦ n58_r_R 1 (qOf x)) ∧
    ¬ n77_pp_ClassD (fun x ↦ n58_r_R 0 (qOf x)) := by
  have hR1 : ¬ n77_pp_ClassD (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) :=
    fun hc ↦ n77_pp_not_classD_zero n77_pp_theta4R1_not_mg (.congr hc fun x hx ↦ by
      have h := n58_r_identity_II (norm_qOf_lt_one hx)
      rw [n47_psi1s_eq, n77_pp_f1_eq] at h
      linear_combination h)
  have hR0 : ¬ n77_pp_ClassD (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) :=
    fun hc ↦ n77_pp_not_classD_zero n77_pp_theta4R0_not_mg (.congr hc fun x hx ↦ by
      have h := n58_r_identity_I (norm_qOf_lt_one hx)
      rw [n47_psi0s_eq, n77_pp_f0_eq (qOf_ne_zero x)] at h
      linear_combination -h)
  exact ⟨hR1, hR0, fun hc ↦ hR1 (n77_pp_theta4_classD.mul hc),
    fun hc ↦ hR0 (n77_pp_theta4_classD.mul hc)⟩

/-- **Corollary 141** (v274). None of the following is a weakly holomorphic modular form, a mock
modular form of any finite depth `d ≥ 0`, a partial or false theta function, or a finite sum of
products of these, for any weight and level: (i) `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*`, `θ₄R₁`, `θ₄R₀`, `R₀`,
`R₁` (functions of `x`, `q = e(x)`; cusp `0`); (ii) `S₊ = G(1)`, `S₋ = −G(−1)`, `G′(1)`, `G′(−1)`
as functions of `X`, `p = e(X)` (cusp `½`); (iii) `ω₀(p^{n+1})`, `ω₀(−p^{n+1})` for every
`n ∈ ℤ` (cusp `½`).

Scope: the classes are `n77_pp_ClassD` of `n77_pp_theorem305a_decomp`: mock modular forms of
depth `d` in the shape given by Lemma P371 (i) (`n77_pp_MockD`; the derivation of that shape from
the differential recursion is not formalised), weakly holomorphic modular forms
(`n77_nn_WHF`), partial and false theta functions, sums, products. `ψ₁* = n21_F q (−1)`,
`ψ₀* = q·n21_F q (−q)`, `f₁* = n21_Fc q (−1)`, `f₀* = n21_Fc q (−q⁻¹)` as in v28 Theorem 19;
`R_s = n58_r_R s`, `θ₄ = n6_c101_theta4`. `θ₄R₁ = 2ψ₁* − f₁*` and `θ₄R₀ = f₀* − 2ψ₀*`
(identities (II), (I) of v2) grow like `ψ*`; `θ₄` is in the class, so `R₀`, `R₁` are not.
Not formalised: the clause "in particular" (indefinite theta series are not shown to be in the
class).

[formalises: v274 Corollary 141 (for mock forms of the shape of P371 i, without in particular)] -/
theorem n77_pp_corollary141 :
    (¬ n77_pp_ClassD (fun x ↦ n21_F (qOf x) (-1)) ∧
      ¬ n77_pp_ClassD (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
      ¬ n77_pp_ClassD (fun x ↦ n21_Fc (qOf x) (-1)) ∧
      ¬ n77_pp_ClassD (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
      ¬ n77_pp_ClassD (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
      ¬ n77_pp_ClassD (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) ∧
      ¬ n77_pp_ClassD (fun x ↦ n58_r_R 0 (qOf x)) ∧
      ¬ n77_pp_ClassD (fun x ↦ n58_r_R 1 (qOf x))) ∧
    (¬ n77_pp_ClassD (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_pp_ClassD (fun X ↦ -n74_d_G (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_pp_ClassD (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_pp_ClassD (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) ∧
    (∀ n : ℤ,
      ¬ n77_pp_ClassD (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1))) ∧
      ¬ n77_pp_ClassD
        (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1))))) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩ := n67_c_thm19c
  obtain ⟨r1, r0, r1', r0'⟩ := n77_pp_R_not_classD
  obtain ⟨⟨g1, -⟩, ⟨g2, -⟩, ⟨g3, -⟩, ⟨g4, -⟩⟩ := n77_tt_cor14
  obtain ⟨-, -, w⟩ := n77_tt_cor13
  refine ⟨⟨n77_pp_not_classD_zero h1, n77_pp_not_classD_zero h2, n77_pp_not_classD_zero h3,
    n77_pp_not_classD_zero h4, r1, r0, r0', r1'⟩,
    ⟨n77_pp_not_classD_half (G := fun p ↦ n74_d_G 1 p) g1,
      n77_pp_not_classD_half (G := fun p ↦ -n74_d_G (-1) p) g2,
      n77_pp_not_classD_half (G := fun p ↦ n74_d_Gp 1 p) g3,
      n77_pp_not_classD_half (G := fun p ↦ n74_d_Gp (-1) p) g4⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · exact n77_pp_not_classD_half (G := fun p ↦ cω p (p ^ (n + 1))) (w n).1.1
  · exact n77_pp_not_classD_half (G := fun p ↦ cω p (-(p ^ (n + 1)))) (w n).2.1

end MockTheta.N77

end
