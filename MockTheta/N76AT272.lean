module

public import MockTheta.N76ASym
public import MockTheta.N67CThm
import Mathlib.Tactic

/-!
# v248 Theorem 272 (1): the forward laws of v19 Theorem 8 to all orders

Notation of `N76ASym`, `N62FLaw`, `N66EThm8`: `0 < arg x ≤ 10°`, `t = −2πix`, `p` the dual nome,
`A = (π/√3)^{1/2}`, `S = π²/3 − i·Cl₂(π/3)`, `𝒮[Φ] = borelSum (−π/2) B` the Borel sum of v17
Theorem 5. The growing-sector series of v248 §3 are
`s̄(t) = e^{5t/24}β(t)` (`n76_a_sb N k = Σ_{i≤k} (5/24)^i/i!·β_{k−i}`) and
`s̄⁽⁰⁾(t) = e^{−t/24}conj(β)(−t)` (`n76_a_sb0 N k = Σ_{i≤k} (−1/24)^i/i!·(−1)^{k−i}conj(β_{k−i})`).

* `n76_a_exp2`: `e^{(l₁+l₂)t}Σ_{k<N} c_k t^k` and the twice convolved coefficients agree to
  `O(|t|^N)`;
* `n76_a_ser`: the four products `(I/M)·e^{t/6}` (and `·q^{1/2}`) of the state integrals at
  `a = ½` divided by their main terms are `Σ_{k<N} s̄_k t^k`, `Σ conj(s̄_k) t^k`,
  `Σ s̄⁽⁰⁾_k t^k`, `Σ conj(s̄⁽⁰⁾_k) t^k` up to `O(|x|^N)`;
* `n76_a_t272_one` (tagged): v248 Theorem 272 (1).
-/

@[expose] public section

open Complex Set Filter Topology Metric MockTheta.Z9 QSeries.Modular QSeries.Borel
  QSeries.Analytic
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N51
  MockTheta.N54 MockTheta.N62 MockTheta.N63 MockTheta.N66 MockTheta.N67 MockTheta.N68 MockTheta.Z7

/-- `s̄_k`: the coefficients of `s̄(t) = e^{5t/24}β(t)`. -/
def n76_a_sb (N k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (5 / 24 : ℂ) ^ i / (i ! : ℂ) * n68_d_beta N (k - i)

/-- `s̄⁽⁰⁾_k`: the coefficients of `s̄⁽⁰⁾(t) = e^{−t/24}conj(β)(−t)`. -/
def n76_a_sb0 (N k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (-1 / 24 : ℂ) ^ i / (i ! : ℂ) *
    ((-1) ^ (k - i) * conj (n68_d_beta N (k - i)))

/-- The coefficients of `e^{lt}Σ_k c_k t^k`. -/
def n76_a_conv (l : ℂ) (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), l ^ i / (i ! : ℂ) * c (k - i)

/-- `e^{(l₁+l₂)t}Σ_{k<N} c_k t^k = Σ_{k<N} (l₂ ∗ (l₁ ∗ c))_k t^k + O(|t|^N)` for `|t| ≤ 1`. -/
lemma n76_a_exp2 (N : ℕ) (c : ℕ → ℂ) {l₁ l₂ : ℂ} (h₁ : ‖l₁‖ ≤ 1) (h₂ : ‖l₂‖ ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖cexp ((l₁ + l₂) * t) * ∑ k ∈ Finset.range N, c k * t ^ k -
        ∑ k ∈ Finset.range N, n76_a_conv l₂ (n76_a_conv l₁ c) k * t ^ k‖ ≤ D * ‖t‖ ^ N := by
  obtain ⟨D₁, hD₁, h1⟩ := emt_exp_mul N c h₁
  obtain ⟨D₂, hD₂, h2⟩ := emt_exp_mul N (n76_a_conv l₁ c) h₂
  refine ⟨3 * D₁ + D₂, by positivity, fun t ht ↦ ?_⟩
  have e : cexp ((l₁ + l₂) * t) * ∑ k ∈ Finset.range N, c k * t ^ k -
      ∑ k ∈ Finset.range N, n76_a_conv l₂ (n76_a_conv l₁ c) k * t ^ k =
      cexp (l₂ * t) * (cexp (l₁ * t) * ∑ k ∈ Finset.range N, c k * t ^ k -
        ∑ k ∈ Finset.range N, n76_a_conv l₁ c k * t ^ k) +
      (cexp (l₂ * t) * ∑ k ∈ Finset.range N, n76_a_conv l₁ c k * t ^ k -
        ∑ k ∈ Finset.range N, n76_a_conv l₂ (n76_a_conv l₁ c) k * t ^ k) := by
    rw [add_mul, Complex.exp_add]; ring
  rw [e]
  have hE : ‖cexp (l₂ * t)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_mul]; nlinarith [norm_nonneg l₂, norm_nonneg t])
  have b1 := h1 t ht
  have b2 := h2 t ht
  simp only [n76_a_conv] at b1 b2 ⊢
  calc _ ≤ ‖cexp (l₂ * t)‖ * ‖cexp (l₁ * t) * ∑ k ∈ Finset.range N, c k * t ^ k -
          ∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), l₁ ^ i / (i ! : ℂ) * c (k - i)) *
            t ^ k‖ + D₂ * ‖t‖ ^ N := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr
    _ ≤ 3 * (D₁ * ‖t‖ ^ N) + D₂ * ‖t‖ ^ N := by gcongr
    _ = _ := by ring

lemma n76_a_divM {F M M0 S : ℂ} {K : ℝ} (hM : M ≠ 0) (hn : ‖M‖ = ‖M0‖)
    (h : ‖F - M * S‖ ≤ K * ‖M0‖) : ‖F / M - S‖ ≤ K := by
  have e : F / M - S = (F - M * S) / M := by field_simp
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hM), hn]; exact h

lemma n76_a_stepE {Q S E T : ℂ} {Cq D : ℝ} (hQ : ‖Q - S‖ ≤ Cq) (hE : ‖E‖ ≤ 3)
    (hT : ‖E * S - T‖ ≤ D) : ‖Q * E - T‖ ≤ 3 * Cq + D := by
  have e : Q * E - T = E * (Q - S) + (E * S - T) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul hE hQ (norm_nonneg _) (by norm_num)
  linarith

lemma n76_a_unit_pos : ‖cexp (2 * π * I / 3)‖ = 1 := by
  rw [show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma n76_a_unit_neg : ‖cexp (-(2 * π * I / 3))‖ = 1 := by
  rw [show -(2 * (π : ℂ) * I / 3) = ((-(2 * π / 3)) : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma n76_a_Mh_ne {x : ℂ} (hx : x ≠ 0) : n68_s_Mh x ≠ 0 := by
  have hpi := Real.pi_pos
  have hb : z9_b x ≠ 0 := z7_sqrt_ne hx
  have ht : (-2 * π * I * x / (2 * π)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    simp [hx, this, I_ne_zero]
  have h3 : (((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold n68_s_Mh
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ h3) (Complex.exp_ne_zero _))
    (one_div_ne_zero hb)) (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]; tauto

lemma n76_a_dM6_ne {x : ℂ} (hx : x ≠ 0) : n62_dM6 x ≠ 0 := by
  have hpi := Real.pi_pos
  have hb : z9_b x ≠ 0 := z7_sqrt_ne hx
  have ht : (-2 * π * I * x / (2 * π)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    simp [hx, this, I_ne_zero]
  unfold n62_dM6
  refine mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)) hb)
    (Complex.exp_ne_zero _)
  · rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  · rw [Ne, Complex.cpow_eq_zero_iff]; norm_num

lemma n76_a_W0hyp : (0 < (cexp (2 * π * I / 3)).re ∨ (cexp (2 * π * I / 3)).im ≠ 0) ∧
    1 + 2 * cexp (2 * π * I / 3) ≠ 0 := n68_d_W0_hyp

/-- `conj` commutes with the convolution of a real exponential. -/
lemma n76_a_conv_conj (l : ℚ) (c : ℕ → ℂ) (k : ℕ) :
    n76_a_conv (l : ℂ) (fun j ↦ conj (c j)) k = conj (n76_a_conv (l : ℂ) c k) := by
  simp only [n76_a_conv, map_sum, map_mul, map_div₀, map_pow, map_ratCast, map_natCast]

/-- The four coefficient sequences of the forward laws. -/
lemma n76_a_coefs {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k < N) :
    n76_a_conv ((5 / 24 : ℚ) : ℂ) (n76_a_conv ((-1 / 24 : ℚ) : ℂ)
      (fun j ↦ n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) j)) k = n76_a_sb N k ∧
    n76_a_conv ((5 / 24 : ℚ) : ℂ) (n76_a_conv ((-1 / 24 : ℚ) : ℂ)
      (fun j ↦ n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) j)) k =
        conj (n76_a_sb N k) ∧
    n76_a_conv ((-1 / 24 : ℚ) : ℂ) (n76_a_conv ((-7 / 24 : ℚ) : ℂ)
      (fun j ↦ n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) j)) k = n76_a_sb0 N k ∧
    n76_a_conv ((-1 / 24 : ℚ) : ℂ) (n76_a_conv ((-7 / 24 : ℚ) : ℂ)
      (fun j ↦ n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) j)) k =
        conj (n76_a_sb0 N k) := by
  obtain ⟨hW0, hW2⟩ := n76_a_W0hyp
  have c0 : ∀ j, n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) j =
      conj (n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) j) := fun j ↦ by
    rw [← n68_d_W0]; exact n68_e_cint_conj N j hW0 hW2
  have c1 : ∀ j, n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) j =
      conj (n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) j) := fun j ↦ by
    rw [← n68_d_W0]; exact n68_e_cint1_conj N j hW0 hW2
  have hb : n76_a_conv ((-1 / 24 : ℚ) : ℂ)
      (fun j ↦ n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) j) = n68_d_beta N := by
    funext j; simp [n76_a_conv, n68_d_beta]
  have hg : n76_a_conv ((-7 / 24 : ℚ) : ℂ)
      (fun j ↦ n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) j) = n68_d_gam N := by
    funext j; simp [n76_a_conv, n68_d_gam]
  have h1 : n76_a_conv ((5 / 24 : ℚ) : ℂ) (n68_d_beta N) k = n76_a_sb N k := by
    simp [n76_a_conv, n76_a_sb]
  have h3 : n76_a_conv ((-1 / 24 : ℚ) : ℂ) (n68_d_gam N) k = n76_a_sb0 N k := by
    simp only [n76_a_conv, n76_a_sb0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [n76_a_gam hN (by omega)]; push_cast; ring
  refine ⟨by rw [hb, h1], ?_, by rw [hg, h3], ?_⟩
  · simp only [c0]
    rw [funext (n76_a_conv_conj (-1 / 24) _), n76_a_conv_conj, hb, h1]
  · simp only [c1]
    rw [funext (n76_a_conv_conj (-7 / 24) _), n76_a_conv_conj, hg, h3]

lemma n76_a_eps {F M M0 S0 E T : ℂ} {Cq D y : ℝ} (hM : M ≠ 0) (hn : ‖M‖ = ‖M0‖)
    (h : ‖F - M * S0‖ ≤ Cq * y * ‖M0‖) (hE : ‖E‖ ≤ 3) (hT : ‖E * S0 - T‖ ≤ D) :
    ‖(1 + (F / M - 1)) * E - T‖ ≤ 3 * (Cq * y) + D := by
  rw [add_sub_cancel]
  exact n76_a_stepE (n76_a_divM hM hn h) hE hT

set_option maxHeartbeats 4000000 in
-- four expansions, four exponential factors and the four laws
/-- **v248 Theorem 272 (1)**: the forward laws of v19 Theorem 8 to all orders. There are the
Borel transforms `B`, `B⁰` of `Φ₁`, `Φ₀` (v17 Theorem 5, coefficients of v13 §1) and, for every
`N ≥ 1`, `C`, `x₁ > 0` such that for `0 < arg x ≤ 10°`, `|x| ≤ x₁`, with `|ε_j| ≤ C|x|^N`:
`ψ₁* = 𝒮[Φ₁](t) + A·t^{−1/2}·[e^{5πi/12}e^{−S̄/t}W(p)(Σ_{k<N} s̄_k t^k + ε₁) +
e^{−5πi/12}e^{−S/t}pW₃(p)(Σ_{k<N} conj(s̄_k) t^k + ε₃)]`,
`ψ₀* = 𝒮[Φ₀](t) − A·t^{−1/2}·[e^{iπ/12}e^{−S̄/t}W(p)(Σ s̄⁽⁰⁾_k t^k + ε₂) +
e^{−iπ/12}e^{−S/t}pW₃(p)(Σ conj(s̄⁽⁰⁾_k) t^k + ε₄)]`, and the same for `f₁*`, `f₀*` with
`(2𝒮, −2F_a, −2F_b)` in place of `(𝒮, W, pW₃)`.

Scope: `Im x > 0`, `0 < arg x ≤ 10°`; `ψ₁* = n21_F q (−1)`, `ψ₀* = q·n21_F q (−q)`,
`f₁* = n21_Fc q (−1)`, `f₀* = n21_Fc q (−q⁻¹)` as in `N66.n66_thm8`; `𝒮[Φ] = borelSum (−π/2) B`
(direction `θ₀ = −90°`); `s̄_k = n76_a_sb N k`, `s̄⁽⁰⁾_k = n76_a_sb0 N k` are the text's
`e^{5t/24}β(t)`, `e^{−t/24}conj(β)(−t)` with `β_k = n68_d_beta N k`; `O(|t|^N)` is written
`C·|x|^N`. The proof substitutes Theorem 271 (1), (3) (`n68_s_half`, `n68_s_dec`, `n76_a_gam`)
into the exact identity behind v19 Theorem 8 (`n62_f_law_at`).
[formalises: v248 Theorem 272 (1)] -/
theorem n76_a_t272_one {N : ℕ} (hN : 1 ≤ N) : ∃ B B0 : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    DifferentiableOn ℂ B0 {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n67_c_phi k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n67_c_phi0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ)) ∧
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, ‖x‖ ≤ x₁ → 0 < arg x → arg x ≤ π / 18 →
    ∃ ε₁ ε₂ ε₃ ε₄ : ℂ, ‖ε₁‖ ≤ C * ‖x‖ ^ N ∧ ‖ε₂‖ ≤ C * ‖x‖ ^ N ∧ ‖ε₃‖ ≤ C * ‖x‖ ^ N ∧
      ‖ε₄‖ ≤ C * ‖x‖ ^ N ∧
    let t : ℂ := -2 * π * I * x
    let p := n21_p x
    let S₁ := ∑ k ∈ Finset.range N, n76_a_sb N k * t ^ k
    let S₁c := ∑ k ∈ Finset.range N, conj (n76_a_sb N k) * t ^ k
    let S₀ := ∑ k ∈ Finset.range N, n76_a_sb0 N k * t ^ k
    let S₀c := ∑ k ∈ Finset.range N, conj (n76_a_sb0 N k) * t ^ k
    n21_F (qOf x) (-1) = borelSum (-(π / 2)) B t +
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 * (S₁ + ε₁) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) * (S₁c + ε₃)) ∧
    qOf x * n21_F (qOf x) (-qOf x) = borelSum (-(π / 2)) B0 t -
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 * (S₀ + ε₂) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) * (S₀c + ε₄)) ∧
    n21_Fc (qOf x) (-1) = 2 * borelSum (-(π / 2)) B t -
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p * (S₁ + ε₁) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * (S₁c + ε₃)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) = 2 * borelSum (-(π / 2)) B0 t +
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p * (S₀ + ε₂) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * (S₀c + ε₄)) := by
  rw [← n67_c_ha, ← n67_c_ha0]
  obtain ⟨B, B0, hB1, hB2, hB3, hB4, -, hB⟩ := n66_thm5
  have hpi := Real.pi_pos
  have hδ : (0 : ℝ) < π / 18 := by positivity
  have hδ2 : π / 18 < π / 2 - π / 6 := by linarith
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨Cg, xg, hxg, hg⟩ := n68_s_half hδ hδ2 hN
  obtain ⟨Cd, xd, hxd, hd⟩ := n68_s_dec ha0 ha1 n51_dh_eq n51_dh_im le_rfl zero_le_one hδ hδ2 hN
  obtain ⟨Ce, xe, hxe, he⟩ := n68_s_dec ha0 ha1 n51_dh_eq n51_dh_im zero_le_one le_rfl hδ hδ2 hN
  have hl : ∀ a : ℚ, ‖((a : ℚ) : ℂ)‖ ≤ 1 → ‖((a : ℚ) : ℂ)‖ ≤ 1 := fun _ h ↦ h
  obtain ⟨D₁, hD₁, hT₁⟩ := n76_a_exp2 N
    (fun j ↦ n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) j)
    (l₁ := ((-1 / 24 : ℚ) : ℂ)) (l₂ := ((5 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
    (by push_cast; norm_num)
  obtain ⟨D₂, hD₂, hT₂⟩ := n76_a_exp2 N
    (fun j ↦ n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) j)
    (l₁ := ((-1 / 24 : ℚ) : ℂ)) (l₂ := ((5 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
    (by push_cast; norm_num)
  obtain ⟨D₃, hD₃, hT₃⟩ := n76_a_exp2 N
    (fun j ↦ n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) j)
    (l₁ := ((-7 / 24 : ℚ) : ℂ)) (l₂ := ((-1 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
    (by push_cast; norm_num)
  obtain ⟨D₄, hD₄, hT₄⟩ := n76_a_exp2 N
    (fun j ↦ n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) j)
    (l₁ := ((-7 / 24 : ℚ) : ℂ)) (l₂ := ((-1 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
    (by push_cast; norm_num)
  set K : ℝ := 3 * (|Cg| + |Cd| + |Ce|) + (D₁ + D₂ + D₃ + D₄) * (2 * π) ^ N with hK
  refine ⟨B, B0, hB1, hB2, hB3, hB4, K, min (min xg (min xd xe)) (1 / (800 * π)),
    lt_min (lt_min hxg (lt_min hxd hxe)) (by positivity), fun x hx h0 h1 ↦ ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at h0
  have hxi : 0 < x.im := n62_f_im_pos h0 (by linarith)
  have hxg' : ‖x‖ ≤ xg := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxd' : ‖x‖ ≤ xd :=
    hx.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hxe' : ‖x‖ ≤ xe :=
    hx.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hx8 : ‖x‖ ≤ 1 / (800 * π) := hx.trans (min_le_right _ _)
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx8; nlinarith
  have htN : ‖t‖ ^ N = (2 * π) ^ N * ‖x‖ ^ N := by rw [htn, mul_pow]
  -- the four expansions
  obtain ⟨g1, g2⟩ := hg x hx0 hxg' h0.le (by linarith)
  have d1 := hd x hx0 hxd' h0.le (by linarith)
  have d2 := he x hx0 hxe' h0.le (by linarith)
  have hu0 : ((0 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by
    push_cast; ring
  have hu1 : ((1 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x =
      z9_b x + 1 / (2 * z9_b x) := by push_cast; ring
  rw [hu0, ofReal_zero, zero_mul, Complex.exp_zero, one_mul, n62_d_M6 hx0 h0.le (by linarith)]
    at d1
  simp only [n68_cint_zero] at d1
  rw [hu1, ofReal_one, one_mul, Complex.exp_log (Complex.exp_ne_zero _),
    n62_d_M6 hx0 h0.le (by linarith)] at d2
  simp only [n68_cint_one] at d2
  have hMh := n76_a_Mh_ne hx0
  have hMd := n76_a_dM6_ne hx0
  have hn2 : ‖cexp (2 * π * I / 3) * n68_s_Mh x‖ = ‖n68_s_Mh x‖ := by
    rw [norm_mul, n76_a_unit_pos, one_mul]
  have hn4 : ‖cexp (-(2 * π * I / 3)) * n62_dM6 x‖ = ‖n62_dM6 x‖ := by
    rw [norm_mul, n76_a_unit_neg, one_mul]
  have hM2 : cexp (2 * π * I / 3) * n68_s_Mh x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hMh
  have hM4 : cexp (-(2 * π * I / 3)) * n62_dM6 x ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hMd
  -- the factors `1 + eⱼ`
  set e₁ := n29_FI (π / 18) x (-1 / (2 * z9_b x)) / n68_s_Mh x - 1 with he₁
  set e₂ := n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x)) /
    (cexp (2 * π * I / 3) * n68_s_Mh x) - 1 with he₂
  set e₃ := n29_FI (π / 18) x (1 / (2 * z9_b x)) / n62_dM6 x - 1 with he₃
  set e₄ := n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) /
    (cexp (-(2 * π * I / 3)) * n62_dM6 x) - 1 with he₄
  have hFI : ∀ u, n29_FI (π / 18) x u = n21_I x (π / 18) u := fun u ↦ by
    simp only [n29_FI, hxi, ↓reduceIte]
  have h1' : n21_I x (π / 18) (-1 / (2 * z9_b x)) = n62_gM6 x * (1 + e₁) := by
    rw [← hFI, he₁, add_sub_cancel, show n62_gM6 x = n68_s_Mh x from rfl,
      mul_div_cancel₀ _ hMh]
  have h2' : n21_I x (π / 18) (z9_b x - 1 / (2 * z9_b x)) =
      cexp (2 * π * I / 3) * n62_gM6 x * (1 + e₂) := by
    rw [← hFI, he₂, add_sub_cancel, show n62_gM6 x = n68_s_Mh x from rfl,
      mul_div_cancel₀ _ hM2]
  have h3' : n21_I x (π / 18) (1 / (2 * z9_b x)) = n62_dM6 x * (1 + e₃) := by
    rw [← hFI, he₃, add_sub_cancel, mul_div_cancel₀ _ hMd]
  have h4' : n21_I x (π / 18) (z9_b x + 1 / (2 * z9_b x)) =
      cexp (-(2 * π * I / 3)) * n62_dM6 x * (1 + e₄) := by
    rw [← hFI, he₄, add_sub_cancel, mul_div_cancel₀ _ hM4]
  have hδ' : π / 18 < π / 2 - arg (z9_b x) := by
    rw [n62_f_arg_b hx0]; linarith
  have hlaw := n62_f_law_at hxi hδ hδ' h1' h2' h3' h4'
  -- the exponential factors
  have hE6 : cexp (t / 6) = cexp ((((-1 / 24 : ℚ) : ℂ) + ((5 / 24 : ℚ) : ℂ)) * t) := by
    congr 1; push_cast; ring
  have hE3 : cexp (t / 6) * qOf (x / 2) =
      cexp ((((-7 / 24 : ℚ) : ℂ) + ((-1 / 24 : ℚ) : ℂ)) * t) := by
    unfold qOf; rw [← Complex.exp_add]; congr 1; rw [ht]; push_cast; ring
  have hEb : ∀ a b : ℚ, ‖((a : ℚ) : ℂ) + ((b : ℚ) : ℂ)‖ ≤ 1 →
      ‖cexp ((((a : ℚ) : ℂ) + ((b : ℚ) : ℂ)) * t)‖ ≤ 3 := fun a b hab ↦
    n68_d_exp_le (by rw [norm_mul]; exact mul_le_one₀ hab (norm_nonneg _) ht1)
  have hc : ∀ (c : ℕ → ℂ) (s : ℕ → ℂ), (∀ k < N, c k = s k) →
      ∑ k ∈ Finset.range N, c k * t ^ k = ∑ k ∈ Finset.range N, s k * t ^ k :=
    fun c s h ↦ Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.1 hk)]
  have T₁ := hT₁ t ht1
  rw [hc _ _ fun k hk ↦ (n76_a_coefs hN hk).1] at T₁
  have T₂ := hT₂ t ht1
  rw [hc _ _ fun k hk ↦ (n76_a_coefs hN hk).2.1] at T₂
  have T₃ := hT₃ t ht1
  rw [hc _ _ fun k hk ↦ (n76_a_coefs hN hk).2.2.1] at T₃
  have T₄ := hT₄ t ht1
  rw [hc _ _ fun k hk ↦ (n76_a_coefs hN hk).2.2.2] at T₄
  have b₁ := n76_a_eps hMh rfl g1 (hEb _ _ (by push_cast; norm_num)) T₁
  have b₂ := n76_a_eps hM2 hn2 g2 (hEb _ _ (by push_cast; norm_num)) T₃
  have b₃ := n76_a_eps hMd rfl d1 (hEb _ _ (by push_cast; norm_num)) T₂
  have b₄ := n76_a_eps hM4 hn4 d2 (hEb _ _ (by push_cast; norm_num)) T₄
  rw [← hE6] at b₁ b₃
  rw [← hE3, ← mul_assoc] at b₂ b₄
  have hfin : ∀ (Cj Dj : ℝ), |Cj| ≤ |Cg| + |Cd| + |Ce| → Dj ≤ D₁ + D₂ + D₃ + D₄ → 0 ≤ Dj →
      3 * (Cj * ‖x‖ ^ N) + Dj * ‖t‖ ^ N ≤ K * ‖x‖ ^ N := by
    intro Cj Dj hC hD hD0
    rw [htN, hK]
    have hxN := pow_nonneg (norm_nonneg x) N
    have h2N := pow_pos (by positivity : (0 : ℝ) < 2 * π) N
    have := le_abs_self Cj
    nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg h2N.le hxN)]
  refine ⟨_, _, _, _, b₁.trans (hfin _ _ (by linarith [abs_nonneg Cd, abs_nonneg Ce])
      (by linarith) hD₁),
    b₂.trans (hfin _ _ (by linarith [abs_nonneg Cd, abs_nonneg Ce]) (by linarith) hD₃),
    b₃.trans (hfin _ _ (by linarith [abs_nonneg Cg, abs_nonneg Ce]) (by linarith) hD₂),
    b₄.trans (hfin _ _ (by linarith [abs_nonneg Cg, abs_nonneg Cd]) (by linarith) hD₄), ?_⟩
  obtain ⟨hS1, hS0⟩ := hB x (n66_sector_disc hx8 h0 h1)
  have hJ : ∀ u, n29_FJ (π / 18) x u = n21_J x (π / 18) u := fun u ↦ by
    simp [n29_FJ, hxi]
  have hP : n33_P x = n21_P x := (n21_m_P hxi).symm
  rw [hJ, hP] at hS1 hS0
  have hS0' : qOf (x / 2) * n21_P x * n21_J x (π / 18) (z9_b x + 1 / (2 * z9_b x)) =
      borelSum (-(π / 2)) B0 (n62_s_t x) := by rw [← hS0]; ring
  dsimp only at hlaw ⊢
  rw [hS1, hS0'] at hlaw
  simp only [add_sub_cancel, he₁, he₂, he₃, he₄] at hlaw ⊢
  exact hlaw

end MockTheta.N76
