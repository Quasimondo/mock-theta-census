module

public import MockTheta.N63GLocal
import Mathlib.Tactic

/-!
# v248 Theorem 271 (2): the closed forms of `c₁^{int}(W; 0)` and `c₁^{int}(W; 1)`

Notation of `N63GLocal`: `V₀ = N51.n51_dV 0` (`−w²/2 + Li₂(−e^w)`), the amplitudes
`a_m = n63_g_amp N m`, and `c_k^{int}(W; 0) = n63_g_cint N (Log W) k`. For `r = 1` the amplitude of
the text is `e^{w − w*}·Σ_m a_m(w)t^m` (`n63_g_cint1`).

* `n63_g_dV0_d1` … `n63_g_dV0_d4`: on the strip `|Im w| < π`, `V₀′ = −w − log(1 + e^w)`,
  `V₀″ = −1 − e^w/(1 + e^w)`, `V₀‴ = −e^w/(1 + e^w)²`, `V₀⁗ = −e^w(1 − e^w)/(1 + e^w)³`
  (with `u = e^w/(1 + e^w)`: `−(1 + u)`, `−P₁(u)`, `−P₂(u)` of v248 §2);
* `n63_g_cint_rotate`: the Taylor data along a direction `d ≠ 0` give the same `c_k^{int}`;
* `n63_g_thm271_two` (tagged): `c₁^{int}(W; 0) = W(4W² + 5W − 1)/(12(2W + 1)³)` and
  `c₁^{int}(W; 1) = (4W + 3)(7W² + 5W + 2)/(12(2W + 1)³)` (`N ≥ 2`, `W ∉ (−∞, 0]`, `W ≠ −½`), from
  the `c₁` formula `QSeries.Analytic.lao_coeff_one` of Lemma P337 (v248 Step 2).
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.N49 MockTheta.N51

/-- `c_k^{int}(W; 1)` at the saddle `w`: the amplitude `e^{v − w}·a_m(v)`. -/
def n63_g_cint1 (N : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  lao_coeff N (iteratedDeriv 2 (n51_dV 0) w) (fun j ↦ iteratedDeriv j (n51_dV 0) w / (j ! : ℂ))
    (fun m l ↦ iteratedDeriv l (fun v ↦ cexp (v - w) * n63_g_amp N m v) w / (l ! : ℂ)) k

/-! ### The derivatives of `V₀` on the strip -/

/-- One more derivative from an identity on an open set. -/
lemma n63_g_next {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} {n : ℕ}
    (h : ∀ v ∈ U, iteratedDeriv n f v = g v) {w : ℂ} (hw : w ∈ U) {g' : ℂ}
    (hg : HasDerivAt g g' w) : iteratedDeriv (n + 1) f w = g' := by
  rw [iteratedDeriv_succ]
  have e : iteratedDeriv n f =ᶠ[𝓝 w] g := by
    filter_upwards [hU.mem_nhds hw] with v hv using h v hv
  rw [e.deriv_eq]; exact hg.deriv

lemma n63_g_dV0_d1 {w : ℂ} (hw : |w.im| < π) : iteratedDeriv 1 (n51_dV 0) w = n51_dV1 0 w := by
  rw [iteratedDeriv_one]; exact (n51_dv_hasDeriv 0 hw).deriv

lemma n63_g_dV0_d2 {w : ℂ} (hw : |w.im| < π) :
    iteratedDeriv 2 (n51_dV 0) w = -1 - cexp w / (1 + cexp w) :=
  n63_g_next n63_g_strip_open (fun v hv ↦ n63_g_dV0_d1 hv) hw (n51_dv1_hasDeriv 0 hw)

lemma n63_g_hd2 {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt (fun v ↦ -1 - cexp v / (1 + cexp v)) (-cexp w / (1 + cexp w) ^ 2) w := by
  have hne := n63_f_one_add_exp_ne hw
  have h := ((hasDerivAt_exp w).div ((hasDerivAt_exp w).const_add 1) hne).const_sub (-1)
  convert h using 1
  field_simp; ring

lemma n63_g_dV0_d3 {w : ℂ} (hw : |w.im| < π) :
    iteratedDeriv 3 (n51_dV 0) w = -cexp w / (1 + cexp w) ^ 2 :=
  n63_g_next n63_g_strip_open (fun v hv ↦ n63_g_dV0_d2 hv) hw (n63_g_hd2 hw)

lemma n63_g_hd3 {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt (fun v ↦ -cexp v / (1 + cexp v) ^ 2)
      (-cexp w * (1 - cexp w) / (1 + cexp w) ^ 3) w := by
  have hne := n63_f_one_add_exp_ne hw
  have h := (hasDerivAt_exp w).neg.div (((hasDerivAt_exp w).const_add 1).pow 2)
    (pow_ne_zero 2 hne)
  convert h using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  field_simp; ring

lemma n63_g_dV0_d4 {w : ℂ} (hw : |w.im| < π) :
    iteratedDeriv 4 (n51_dV 0) w = -cexp w * (1 - cexp w) / (1 + cexp w) ^ 3 :=
  n63_g_next n63_g_strip_open (fun v hv ↦ n63_g_dV0_d3 hv) hw (n63_g_hd3 hw)

/-! ### The Taylor polynomial of an exponent `V₀ + λw` -/

/-- For `V = V₀ + λw` with `V₀′(w₀) = −λ`, the Taylor remainder of `V` along `d` in the form of
Lemma P337 is that of `V₀`. -/
lemma n63_g_taylor_V {N : ℕ} (hN : 1 ≤ N) {w₀ d l : ℂ}
    (hcrit : iteratedDeriv 1 (n51_dV 0) w₀ = -l) {V : ℂ → ℂ}
    (hV : ∀ w, V w = n51_dV 0 w + l * w) (s : ℝ) :
    V (w₀ + s * d) - V w₀ - iteratedDeriv 2 (n51_dV 0) w₀ * d ^ 2 / 2 * (s : ℂ) ^ 2 -
      ∑ j ∈ Finset.range (2 * N - 1),
        iteratedDeriv (j + 3) (n51_dV 0) w₀ * d ^ (j + 3) / ((j + 3) ! : ℂ) * (s : ℂ) ^ (j + 3) =
      n51_dV 0 (w₀ + s * d) - ∑ j ∈ Finset.range (2 * N + 2),
        iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ) * (s : ℂ) ^ j := by
  rw [show 2 * N + 2 = 3 + (2 * N - 1) by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hV, hcrit, iteratedDeriv_zero]
  have e : ∀ j, 3 + j = j + 3 := fun j ↦ by ring
  simp only [e]
  norm_num
  ring

/-! ### Rotation -/

/-- **The coefficients do not depend on the direction**: the Taylor data along `d ≠ 0`
(`A₂ = V₀″d²`, `A_j = V₀^{(j)}dʲ/j!`, `B_{m,l} = a_m^{(l)}dˡ/l!`) give `c_k^{int}`. -/
theorem n63_g_cint_rotate (N : ℕ) (w : ℂ) {d : ℂ} (hd : d ≠ 0) (k : ℕ) :
    lao_coeff N (iteratedDeriv 2 (n51_dV 0) w * d ^ 2)
      (fun j ↦ iteratedDeriv j (n51_dV 0) w * d ^ j / (j ! : ℂ))
      (fun m l ↦ iteratedDeriv l (n63_g_amp N m) w * d ^ l / (l ! : ℂ)) k = n63_g_cint N w k := by
  have h := n63_g_lao_coeff_rotate N (iteratedDeriv 2 (n51_dV 0) w)
    (fun j ↦ iteratedDeriv j (n51_dV 0) w / (j ! : ℂ))
    (fun m l ↦ iteratedDeriv l (n63_g_amp N m) w / (l ! : ℂ)) hd k
  rw [n63_g_cint, ← h]
  congr 1
  · funext j; ring
  · funext m l; ring

/-! ### The closed forms -/

lemma n63_g_W_strip {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) :
    |(Complex.log W).im| < π := by
  rw [Complex.log_im]
  refine abs_lt.2 ⟨?_, ?_⟩
  · exact neg_pi_lt_arg W
  · refine lt_of_le_of_ne (arg_le_pi W) fun h ↦ ?_
    rw [arg_eq_pi_iff] at h
    rcases hW0 with h0 | h0
    · linarith [h.1]
    · exact h0 h.2

set_option maxHeartbeats 1000000 in
-- `field_simp` on rational functions of `W`
/-- **v248 Theorem 271 (2)**: for `N ≥ 2` and `W` off the half-line `(−∞, 0]` with `W ≠ −½`,
`c₁^{int}(W; 0) = W(4W² + 5W − 1)/(12(2W + 1)³)` and
`c₁^{int}(W; 1) = (4W + 3)(7W² + 5W + 2)/(12(2W + 1)³)`.

Scope: `c_k^{int}(W; r)` is Lemma P337's `c_k` (`lao_coeff N`, which is how the text defines it)
at the Taylor data of `V₀ = −w²/2 + Li₂(−e^w)` and of the amplitude `e^{r(w − w*)}·a_m(w)` at
`w* = Log W` (`n63_g_cint`, `n63_g_cint1`; derivatives of order `≥ 2` of the exponents
`V(w) = V₀(w) − 2πia′w` are those of `V₀`); the text's "for every `W ≠ −½`" (an identity in
`ℚ(W)`) is stated for the `W` at which `Log W` lies in the strip of holomorphy, i.e.
`W ∉ (−∞, 0]` (all `W` with `W² + W = 1/z`, `z ≠ 1` unimodular, are such). The Eulerian-polynomial
description of the higher `c_k^{int}` is not formalised.
[formalises: v248 Theorem 271 (2)] -/
theorem n63_g_thm271_two {N : ℕ} (hN : 2 ≤ N) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0)
    (hW2 : 2 * W + 1 ≠ 0) :
    n63_g_cint N (Complex.log W) 1 = W * (4 * W ^ 2 + 5 * W - 1) / (12 * (2 * W + 1) ^ 3) ∧
    n63_g_cint1 N (Complex.log W) 1 =
      (4 * W + 3) * (7 * W ^ 2 + 5 * W + 2) / (12 * (2 * W + 1) ^ 3) := by
  have hs := n63_g_W_strip hW0
  have hW00 : W ≠ 0 := fun h ↦ by rw [h] at hW0; simp at hW0
  have hexp : cexp (Complex.log W) = W := Complex.exp_log hW00
  have h1W : 1 + W ≠ 0 := by
    intro h
    have : W = -1 := by linear_combination h
    rw [this] at hW0; norm_num at hW0
  set w := Complex.log W
  have hd2 := n63_g_dV0_d2 hs
  have hd3 := n63_g_dV0_d3 hs
  have hd4 := n63_g_dV0_d4 hs
  rw [hexp] at hd2 hd3 hd4
  have hN1 : 1 ≤ N := by omega
  have hA0 : n63_g_amp N 0 = fun _ ↦ 1 := funext (n63_g_amp_zero hN1)
  have hB0 : ∀ l, iteratedDeriv l (n63_g_amp N 0) w = if l = 0 then 1 else 0 := fun l ↦ by
    rw [hA0, iteratedDeriv_const]
  have hB10 : iteratedDeriv 0 (n63_g_amp N 1) w = -(1 / 24) * (-W / (1 + W)) := by
    rw [iteratedDeriv_zero, n63_g_amp_one hN, n63_b_coef_one, n63_f_L0, hexp]
  -- `r = 1`: the derivatives of `e^{v − w}`
  have hE : ∀ v, cexp (v - w) * n63_g_amp N 0 v = cexp (v - w) := fun v ↦ by
    rw [n63_g_amp_zero hN1, mul_one]
  have hEd : ∀ v : ℂ, HasDerivAt (fun v ↦ cexp (v - w)) (cexp (v - w)) v := fun v ↦ by
    simpa using ((hasDerivAt_id' v).sub_const w).cexp
  have hE1 : ∀ v, iteratedDeriv 1 (fun v ↦ cexp (v - w)) v = cexp (v - w) := fun v ↦ by
    rw [iteratedDeriv_one]; exact (hEd v).deriv
  have hE2 : iteratedDeriv 2 (fun v ↦ cexp (v - w)) w = 1 := by
    rw [n63_g_next isOpen_univ (fun v _ ↦ hE1 v) (mem_univ w) (hEd w), sub_self, Complex.exp_zero]
  have hE1w : iteratedDeriv 1 (fun v ↦ cexp (v - w)) w = 1 := by
    rw [hE1, sub_self, Complex.exp_zero]
  have hE10 : iteratedDeriv 0 (fun v ↦ cexp (v - w) * n63_g_amp N 1 v) w =
      -(1 / 24) * (-W / (1 + W)) := by
    rw [iteratedDeriv_zero, sub_self, Complex.exp_zero, one_mul, n63_g_amp_one hN,
      n63_b_coef_one, n63_f_L0, hexp]
  have hE00 : iteratedDeriv 0 (fun v ↦ cexp (v - w) * n63_g_amp N 0 v) w = 1 := by
    rw [iteratedDeriv_zero, sub_self, Complex.exp_zero, one_mul, n63_g_amp_zero hN1]
  have hEf : (fun v ↦ cexp (v - w) * n63_g_amp N 0 v) = fun v ↦ cexp (v - w) := funext hE
  have hA : -1 - W / (1 + W) = -(2 * W + 1) / (1 + W) := by field_simp; ring
  have h2' : W * 2 + 1 ≠ 0 := by rwa [mul_comm]
  have h1' : W + 1 ≠ 0 := by rwa [add_comm]
  have hα : -1 / (-(2 * W + 1) / (1 + W)) = (1 + W) / (2 * W + 1) := by
    rw [neg_div, neg_div, div_neg, neg_neg, one_div_div]
  have f2 : ((2 ! : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  have f3 : ((3 ! : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  have f4 : ((4 ! : ℕ) : ℂ) = 24 := by norm_num [Nat.factorial]
  have f1 : ((1 ! : ℕ) : ℂ) = 1 := by norm_num [Nat.factorial]
  have f0 : ((0 ! : ℕ) : ℂ) = 1 := by norm_num [Nat.factorial]
  constructor
  · rw [n63_g_cint, lao_coeff_one hN]
    try dsimp only
    rw [hB0 0, hB0 1, hB0 2, hB10, hd2, hd3, hd4, hA, hα, f0, f1, f2, f3, f4]
    simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero]
    field_simp
    ring
  · rw [n63_g_cint1, lao_coeff_one hN]
    try dsimp only
    rw [hEf, hE10, hE1w, hE2, hd2, hd3, hd4, hA, hα, f0, f1, f2, f3, f4, iteratedDeriv_zero,
      sub_self,
      Complex.exp_zero]
    field_simp
    ring

end MockTheta.N63
