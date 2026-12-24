module

public import MockTheta.N68SDec
public import MockTheta.N68SHalf
public import MockTheta.N68ERat
public import MockTheta.N50C121
public import MockTheta.N24C
public import MockTheta.N51GrowThm6
public import QSeries.Analytic.ExpMulTrunc
import Mathlib.Tactic

/-!
# v248 Theorem 271 (3): all-orders expansions of `𝓑₁, …, 𝓑₄`

Notation of v6 §2 and v12 Theorem C (`N24C`): `Im x > 0`, `b = √x`, `t = −2πix`,
`𝓑₁, …, 𝓑₄ = n24_B1, …, n24_B4`, `c·p^{1/8} = n21_c x · e(−1/(16x))`
(`= 2^{−1/2}e^{−iπ/4}e^{t/24}e^{−5π²/(12t)}`), `Cl = Cl₂(π/3)`, `W₀ = e^{2πi/3}`,
`W₁ = e^{−2πi/3} = conj W₀`.

* `n68_d_beta N k = Σ_{i≤k} (−1/24)^i/i!·c_{k−i}^{int}(W₀; 0)`: the coefficients of
  `β(t) = e^{−t/24}Σ_k c_k^{int}(W₀; 0)t^k` (v248 Theorem 271 (3));
  `n68_d_gam N k = Σ_{i≤k} (−7/24)^i/i!·c_{k−i}^{int}(W₀; 1)`: those of
  `γ(t) = e^{−7t/24}Σ_k c_k^{int}(W₀; 1)t^k`;
* `n68_d_root`, `n68_d_M6`: the main term of `I(1/(2b))` is `c·p^{1/8}·e^{−t/24}` times
  `(4/3)^{1/4}e^{iπ/12}e^{iCl/t}`;
* `n68_d_B2`: `𝓑₂ = (4/3)^{1/4}e^{iπ/12}e^{iCl/t}(Σ_{k<N} conj(β_k)t^k + O(|x|^N))`;
* `n68_d_B1`: `𝓑₁ = (4/3)^{1/4}e^{−iπ/12}e^{iCl/t}(Σ_{k<N} conj(γ_k)t^k + O(|x|^N))`;
* `n68_d_Mh`, `n68_d_B4`, `n68_d_B3`: on `0 < arg x ≤ 11°`,
  `𝓑₄ = (4/3)^{1/4}e^{−iπ/12}e^{−iCl/t}(Σ_{k<N} β_k t^k + …)` and
  `𝓑₃ = (4/3)^{1/4}e^{iπ/12}e^{−iCl/t}(Σ_{k<N} γ_k t^k + …)`
  (the text's `(−1)^kβ_k`, `(−1)^k conj(β_k)` in place of `conj(γ_k)`, `γ_k` for `𝓑₁`, `𝓑₃` is
  the four-fold symmetry, which needs the real-axis identity `𝓑₁ = conj 𝓑₂` and is not
  formalised).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic QSeries.Modular
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N49
  MockTheta.N50 MockTheta.N51 MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- `c·p^{1/8}` of v12 Theorem C. -/
def n68_d_cp (x : ℂ) : ℂ := n21_c x * qOf (-1 / x / 16)

/-- The prefactor `(4/3)^{1/4}·e^{±iπ/12}·e^{iCl₂(π/3)/t}` (sign `s = ±1`). -/
def n68_d_P (s : ℝ) (x : ℂ) : ℂ :=
  (((4 / 3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (s * (π * I / 12)) *
    cexp (I * (Cl2 (π / 3) : ℂ) / (-2 * π * I * x))

/-- The prefactor `(4/3)^{1/4}·e^{±iπ/12}·e^{−iCl₂(π/3)/t}` (sign `s = ±1`). -/
def n68_d_Pm (s : ℝ) (x : ℂ) : ℂ :=
  (((4 / 3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (s * (π * I / 12)) *
    cexp (-(I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))

/-- `β_k = Σ_{i≤k} (−1/24)^i/i!·c_{k−i}^{int}(e^{2πi/3}; 0)`. -/
def n68_d_beta (N k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (-1 / 24 : ℂ) ^ i / (i ! : ℂ) *
    n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) (k - i)

/-- `γ_k = Σ_{i≤k} (−7/24)^i/i!·c_{k−i}^{int}(e^{2πi/3}; 1)`. -/
def n68_d_gam (N k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (-7 / 24 : ℂ) ^ i / (i ! : ℂ) *
    n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) (k - i)

lemma n68_d_cp_ne (x : ℂ) : n68_d_cp x ≠ 0 := by
  unfold n68_d_cp n21_c qOf
  have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  simp [Complex.exp_ne_zero, this]

lemma n68_d_W0 : starRingEnd ℂ (cexp (2 * π * I / 3)) = cexp (-(2 * π * I / 3)) := by
  rw [← Complex.exp_conj]; congr 1
  rw [map_div₀, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_ofNat]
  ring

lemma n68_d_W0_hyp : (0 < (cexp (2 * π * I / 3)).re ∨ (cexp (2 * π * I / 3)).im ≠ 0) ∧
    1 + 2 * cexp (2 * π * I / 3) ≠ 0 := by
  obtain ⟨-, hWi⟩ := n51_gm_half_W
  refine ⟨Or.inr hWi.ne', fun h ↦ ?_⟩
  have := congrArg Complex.im h
  simp at this; linarith

/-- The principal roots: `(t/2π)^{1/2} = e^{−iπ/4}·b` for `0 ≤ arg x ≤ 60°`. -/
lemma n68_d_root {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    ((-2 * π * I * x) / (2 * π)) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) * z9_b x := by
  have hpi := Real.pi_pos
  set ρ := ‖x‖
  set θ := arg x
  have hρ0 : 0 < ρ := norm_pos_iff.2 hx0
  have hxp : x = (ρ : ℂ) * cexp (θ * I) := (norm_mul_exp_arg_mul_I x).symm
  have hB : (-2 * π * I * x) / (2 * π) = ((ρ : ℝ) : ℂ) * cexp ((θ - π / 2 : ℝ) * I) := by
    rw [show ((θ - π / 2 : ℝ) : ℂ) * I = θ * I + -(((π / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, exp_mul_I (((π / 2 : ℝ) : ℂ)), ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two, hxp]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hb : z9_b x = (Real.sqrt ρ : ℂ) * cexp ((θ / 2 : ℝ) * I) := by
    rw [z9_b, Complex.sqrt, ← one_div]
    conv_lhs => rw [hxp]
    exact n51_dh_sqrt_polar hρ0 (by linarith) (by linarith)
  rw [hB, n51_dh_sqrt_polar hρ0 (by linarith) (by linarith), hb, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **The main term at `a = ½`**: `M₆(x) = c·p^{1/8}·(4/3)^{1/4}e^{iπ/12}e^{iCl/t}·e^{−t/24}`. -/
lemma n68_d_M6 {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    n62_dM6 x = n68_d_cp x * n68_d_P 1 x * cexp (-(-2 * π * I * x) / 24) := by
  have hpi := Real.pi_pos
  have hxr : 0 < x.re := n49_re_pos hx0 (n54_s_cone hx0 h0 h1)
  have hb := n29_b_ne hxr
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have h3 : (3 : ℂ) ^ (-(1 / 4 : ℂ)) * ((√2 : ℝ) : ℂ) = (((4 / 3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (-(1 / 4 : ℂ)) = ((-(1 / 4) : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_cpow (by norm_num)]
    norm_cast
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), Real.rpow_neg
      (by norm_num)]
    norm_num
    ring
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  unfold n62_dM6 n68_d_cp n68_d_P n21_c qOf
  rw [n68_d_root hx0 h0 h1, ← h3]
  simp only [ofReal_one, one_mul]
  have key : 2 * π * I * (-x / 24) + 2 * π * I * (-1 / x / 24) + 2 * π * I * (-1 / x / 16) +
      I * (Cl2 (π / 3) : ℂ) / (-2 * π * I * x) + -(-2 * π * I * x) / 24 =
      (-((5 * π ^ 2 / 12 : ℝ) : ℂ) + (Cl2 (π / 3) : ℂ) * I) / (-2 * π * I * x) := by
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [← key, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  field_simp

/-- **The growing main term at `a = ½`**:
`M_h(x) = c·p^{1/8}·(4/3)^{1/4}e^{−iπ/12}e^{−iCl/t}·e^{−t/24}`. -/
lemma n68_d_Mh {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    n68_s_Mh x = n68_d_cp x * n68_d_Pm (-1) x * cexp (-(-2 * π * I * x) / 24) := by
  have hpi := Real.pi_pos
  have hxr : 0 < x.re := n49_re_pos hx0 (n54_s_cone hx0 h0 h1)
  have hb := n29_b_ne hxr
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have h3r : (3 : ℝ) ^ (-(1 / 4) : ℝ) * √2 = (4 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), Real.rpow_neg
      (by norm_num)]
    norm_num
    ring
  have h3 : (((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) =
      (((4 / 3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [← h3r]; push_cast; ring
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  unfold n68_s_Mh n68_d_cp n68_d_Pm n21_c qOf
  rw [n68_d_root hx0 h0 h1, ← h3]
  rw [show ((-1 : ℝ) : ℂ) * (π * I / 12) = -(π * I / 12) by push_cast; ring]
  have key : 2 * π * I * (-x / 24) + 2 * π * I * (-1 / x / 24) + 2 * π * I * (-1 / x / 16) +
      -(I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x) + -(-2 * π * I * x) / 24 =
      (-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x) := by
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [← key, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  field_simp

/-- Dividing an expansion of `I = κ·𝓑` with main term `W·M = κ·P` (`|W| = 1`) by `κ`. -/
lemma n68_d_div {Iv B M S P κ W : ℂ} {R : ℝ} (hκ : κ ≠ 0) (hW : ‖W‖ = 1) (hI : Iv = κ * B)
    (hM : W * M = κ * P) (h : ‖Iv - W * M * S‖ ≤ R * ‖M‖) : ‖B - P * S‖ ≤ R * ‖P‖ := by
  have e : B - P * S = (Iv - W * M * S) / κ := by
    rw [hI, hM]; field_simp
  have hMn : ‖M‖ = ‖κ‖ * ‖P‖ := by
    rw [← norm_mul, ← hM, norm_mul, hW, one_mul]
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hκ)]
  calc _ ≤ R * ‖M‖ := h
    _ = _ := by rw [hMn]; ring

/-- Replacing `E·S` by its truncated product `T`. -/
lemma n68_d_step {B P E S T : ℂ} {R D : ℝ} (hR : 0 ≤ R) (h : ‖B - P * E * S‖ ≤ R * ‖P * E‖)
    (hE : ‖E‖ ≤ 3) (hT : ‖E * S - T‖ ≤ D) : ‖B - P * T‖ ≤ (3 * R + D) * ‖P‖ := by
  have e : B - P * T = (B - P * E * S) + P * (E * S - T) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul P]
  have h1 : R * ‖P * E‖ ≤ 3 * R * ‖P‖ := by
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (norm_nonneg P)) hR
    linarith
  have h2 : ‖P‖ * ‖E * S - T‖ ≤ ‖P‖ * D := mul_le_mul_of_nonneg_left hT (norm_nonneg P)
  linarith

lemma n68_d_exp_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cexp z‖ ≤ 3 := by
  refine (Complex.norm_exp_le_exp_norm z).trans ?_
  calc Real.exp ‖z‖ ≤ Real.exp 1 := Real.exp_le_exp.2 hz
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- The coefficients of `e^{λt}Σ_k c_k(W₁)t^k` are the conjugates of those for `W₀`. -/
lemma n68_d_conj_coef (l : ℚ) (c : ℕ → ℂ → ℂ) (hc : ∀ k, c k (cexp (-(2 * π * I / 3))) =
    starRingEnd ℂ (c k (cexp (2 * π * I / 3)))) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((l : ℂ)) ^ i / (i ! : ℂ) * c (k - i) (cexp (-(2 * π * I / 3))) =
      starRingEnd ℂ (∑ i ∈ Finset.range (k + 1), ((l : ℂ)) ^ i / (i ! : ℂ) *
        c (k - i) (cexp (2 * π * I / 3))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_div₀, map_pow, map_ratCast, map_natCast, hc]

set_option maxHeartbeats 1000000 in
-- the main term at `a = ½` and the bookkeeping of the factors
/-- **v248 Theorem 271 (3) for `𝓑₂`** on `0 < arg x ≤ 60°`: for every `N ≥ 1`,
`|𝓑₂ − (4/3)^{1/4}e^{iπ/12}e^{iCl/t}Σ_{k<N} conj(β_k)t^k| ≤ C|x|^N·|(4/3)^{1/4}e^{iCl/t}|`. -/
theorem n68_d_B2 {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n24_B2 x - n68_d_P 1 x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_beta N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P 1 x‖ := by
  have hpi := Real.pi_pos
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_dec ha0 ha1 n51_dh_eq n51_dh_im le_rfl zero_le_one
    (δ := π / 4) (by positivity) (by linarith) hN
  obtain ⟨D, hD0, hD⟩ := emt_exp_mul N
    (fun k ↦ n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) k)
    (l := ((-1 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
  obtain ⟨hW0, hW2⟩ := n68_d_W0_hyp
  refine ⟨3 * |C| + D * (2 * π) ^ N, min x₁ (1 / (24 * π)), lt_min hx₁ (by positivity),
    fun x hxi harg hxx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have hxr : 0 < x.re := n49_re_pos hx0 (n54_s_cone hx0 harg0 harg)
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have hx24 : ‖x‖ ≤ 1 / (24 * π) := hxx.trans (min_le_right _ _)
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx24; nlinarith
  have hb : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
  have hargb : arg (z9_b x) ≤ arg x / 2 := by rw [← hb]; exact le_abs_self _
  obtain ⟨hC2, -, -, -, -⟩ := n24_thmC_special hxi (δ := π / 4) (by positivity) (by linarith)
  have h1 := h x hx0 (hxx.trans (min_le_left _ _)) harg0 harg
  have hu : ((0 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by
    push_cast; ring
  rw [hu, n50_c121_FI_pos hxi, hC2] at h1
  rw [ofReal_zero] at h1
  simp only [n68_cint_zero] at h1
  have hdiv := n68_d_div (n68_d_cp_ne x) (W := cexp ((0 : ℂ) *
    Complex.log (cexp (-(2 * π * I / 3))))) (P := n68_d_P 1 x * cexp (-t / 24))
    (by simp) (by rw [n68_d_cp]) (by
      rw [zero_mul, Complex.exp_zero, one_mul, n62_d_M6 hx0 harg0 harg, n68_d_M6 hx0 harg0 harg]
      ring) h1
  have hdiv' : ‖n24_B2 x - n68_d_P 1 x * cexp (-t / 24) * ∑ k ∈ Finset.range N,
      n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) k * t ^ k‖ ≤
      (|C| * ‖x‖ ^ N) * ‖n68_d_P 1 x * cexp (-t / 24)‖ := by
    refine hdiv.trans ?_
    gcongr
    exact le_abs_self C
  have hT := hD t ht1
  have hl : cexp ((((-1 / 24 : ℚ) : ℂ)) * t) = cexp (-t / 24) := by congr 1; push_cast; ring
  rw [hl] at hT
  have hcoef : ∀ k, (∑ i ∈ Finset.range (k + 1), (((-1 / 24 : ℚ) : ℂ)) ^ i / (i ! : ℂ) *
      n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) (k - i)) =
      starRingEnd ℂ (n68_d_beta N k) := fun k ↦ by
    rw [n68_d_beta]
    have := n68_d_conj_coef (-1 / 24) (fun k W ↦ n63_g_cint N (Complex.log W) k)
      (fun k ↦ by rw [← n68_d_W0]; exact n68_e_cint_conj N k hW0 hW2) k
    simpa using this
  simp only [hcoef] at hT
  have hE : ‖cexp (-t / 24)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith)
  have hst := n68_d_step (by positivity) hdiv' hE hT
  refine hst.trans ?_
  gcongr
  rw [htn, mul_pow]
  nlinarith [pow_nonneg (norm_nonneg x) N, pow_pos (by positivity : (0 : ℝ) < 2 * π) N]

set_option maxHeartbeats 1000000 in
-- the main term at `a = ½`, the factors `−i`, `q^{−1/4}` and the bookkeeping
/-- **v248 Theorem 271 (3) for `𝓑₁`, up to the symmetry** on `0 < arg x ≤ 60°`: for every
`N ≥ 1`, `|𝓑₁ − (4/3)^{1/4}e^{−iπ/12}e^{iCl/t}Σ_{k<N} conj(γ_k)t^k| ≤
C|x|^N·|(4/3)^{1/4}e^{iCl/t}|`. -/
theorem n68_d_B1 {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n24_B1 x - n68_d_P (-1) x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_gam N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P (-1) x‖ := by
  have hpi := Real.pi_pos
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_dec ha0 ha1 n51_dh_eq n51_dh_im zero_le_one le_rfl
    (δ := π / 4) (by positivity) (by linarith) hN
  obtain ⟨D, hD0, hD⟩ := emt_exp_mul N
    (fun k ↦ n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k)
    (l := ((-7 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
  obtain ⟨hW0, hW2⟩ := n68_d_W0_hyp
  refine ⟨3 * |C| + D * (2 * π) ^ N, min x₁ (1 / (24 * π)), lt_min hx₁ (by positivity),
    fun x hxi harg hxx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have hxr : 0 < x.re := n49_re_pos hx0 (n54_s_cone hx0 harg0 harg)
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have hx24 : ‖x‖ ≤ 1 / (24 * π) := hxx.trans (min_le_right _ _)
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx24; nlinarith
  have hb : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
  have hargb : arg (z9_b x) ≤ arg x / 2 := by rw [← hb]; exact le_abs_self _
  obtain ⟨-, -, hC2, -, -⟩ := n24_thmC_special hxi (δ := π / 4) (by positivity) (by linarith)
  have h1 := h x hx0 (hxx.trans (min_le_left _ _)) harg0 harg
  have hu : ((1 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x =
      z9_b x + 1 / (2 * z9_b x) := by
    push_cast; ring
  rw [hu, n50_c121_FI_pos hxi, hC2] at h1
  rw [ofReal_one] at h1
  simp only [n68_cint_one, one_mul] at h1
  have hκ : -I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) ≠ 0 := by
    have := n68_d_cp_ne x
    unfold n68_d_cp at this
    have hq : qOf (-x / 4) ≠ 0 := Complex.exp_ne_zero _
    intro h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact I_ne_zero (neg_eq_zero.1 h0)
        · exact this (by rw [h0, zero_mul])
      · exact hq h0
    · exact this (by rw [h0, mul_zero])
  have hWn : ‖cexp (Complex.log (cexp (-(2 * π * I / 3))))‖ = 1 := by
    rw [Complex.exp_log (Complex.exp_ne_zero _), Complex.norm_exp]
    simp
  have hdiv := n68_d_div hκ (W := cexp (Complex.log (cexp (-(2 * π * I / 3)))))
    (B := n24_B1 x) (P := n68_d_P (-1) x * cexp (-(7 * t) / 24)) hWn (by ring) (by
      rw [Complex.exp_log (Complex.exp_ne_zero _), n62_d_M6 hx0 harg0 harg,
        n68_d_M6 hx0 harg0 harg, n68_d_cp, n68_d_P, n68_d_P]
      simp only [qOf, ht]
      have hI : -I = cexp (-(π * I / 2)) := by
        rw [Complex.exp_neg, show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
          exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [hI]
      have hE : ∀ A B : ℂ, cexp A * cexp B = cexp (A + B) := fun A B ↦ (Complex.exp_add A B).symm
      simp only [mul_assoc, mul_left_comm (cexp _), hE]
      push_cast
      ring_nf) h1
  have hdiv' : ‖n24_B1 x - n68_d_P (-1) x * cexp (-(7 * t) / 24) * ∑ k ∈ Finset.range N,
      n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k * t ^ k‖ ≤
      (|C| * ‖x‖ ^ N) * ‖n68_d_P (-1) x * cexp (-(7 * t) / 24)‖ := by
    refine hdiv.trans ?_
    gcongr
    exact le_abs_self C
  have hT := hD t ht1
  have hl : cexp ((((-7 / 24 : ℚ) : ℂ)) * t) = cexp (-(7 * t) / 24) := by congr 1; push_cast; ring
  rw [hl] at hT
  have hcoef : ∀ k, (∑ i ∈ Finset.range (k + 1), (((-7 / 24 : ℚ) : ℂ)) ^ i / (i ! : ℂ) *
      n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) (k - i)) =
      starRingEnd ℂ (n68_d_gam N k) := fun k ↦ by
    rw [n68_d_gam]
    have := n68_d_conj_coef (-7 / 24) (fun k W ↦ n63_g_cint1 N (Complex.log W) k)
      (fun k ↦ by rw [← n68_d_W0]; exact n68_e_cint1_conj N k hW0 hW2) k
    simpa using this
  simp only [hcoef] at hT
  have hE : ‖cexp (-(7 * t) / 24)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_div, norm_neg, norm_mul]; simp only [Complex.norm_ofNat]; linarith)
  have hst := n68_d_step (by positivity) hdiv' hE hT
  refine hst.trans ?_
  gcongr
  rw [htn, mul_pow]
  nlinarith [pow_nonneg (norm_nonneg x) N, pow_pos (by positivity : (0 : ℝ) < 2 * π) N]


set_option maxHeartbeats 1000000 in
-- the growing main term at `a = ½` and the bookkeeping of the factors
/-- **v248 Theorem 271 (3) for `𝓑₄`** on `0 < arg x ≤ 11°`: for every `N ≥ 1`,
`|𝓑₄ − (4/3)^{1/4}e^{−iπ/12}e^{−iCl/t}Σ_{k<N} β_k t^k| ≤ C|x|^N·|(4/3)^{1/4}e^{−iCl/t}|`. -/
theorem n68_d_B4 {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ 11 * π / 180 → ‖x‖ ≤ x₁ →
      ‖n24_B4 x - n68_d_Pm (-1) x * ∑ k ∈ Finset.range N,
          n68_d_beta N k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_Pm (-1) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_half (δ := π / 4) (by positivity) (by linarith) hN
  obtain ⟨D, hD0, hD⟩ := emt_exp_mul N
    (fun k ↦ n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) k)
    (l := ((-1 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
  refine ⟨3 * |C| + D * (2 * π) ^ N, min x₁ (1 / (24 * π)), lt_min hx₁ (by positivity),
    fun x hxi harg hxx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg3 : arg x ≤ π / 3 := harg.trans (by linarith)
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have hx24 : ‖x‖ ≤ 1 / (24 * π) := hxx.trans (min_le_right _ _)
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx24; nlinarith
  have hb : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
  have hargb : arg (z9_b x) ≤ arg x / 2 := by rw [← hb]; exact le_abs_self _
  obtain ⟨-, hC4, -, -, -⟩ := n24_thmC_special hxi (δ := π / 4) (by positivity) (by linarith)
  have h1 := (h x hx0 (hxx.trans (min_le_left _ _)) harg0 harg).1
  rw [show -1 / (2 * z9_b x) = -(1 / (2 * z9_b x)) by ring, n50_c121_FI_pos hxi, hC4] at h1
  have hdiv := n68_d_div (n68_d_cp_ne x) (W := 1) (B := n24_B4 x) (M := n68_s_Mh x)
    (P := n68_d_Pm (-1) x * cexp (-t / 24)) (by simp) (by rw [n68_d_cp]) (by
      rw [one_mul, n68_d_Mh hx0 harg0 harg3]; ring) (by rw [one_mul]; exact h1)
  have hdiv' : ‖n24_B4 x - n68_d_Pm (-1) x * cexp (-t / 24) * ∑ k ∈ Finset.range N,
      n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) k * t ^ k‖ ≤
      (|C| * ‖x‖ ^ N) * ‖n68_d_Pm (-1) x * cexp (-t / 24)‖ := by
    refine hdiv.trans ?_
    gcongr
    exact le_abs_self C
  have hT := hD t ht1
  have hl : cexp ((((-1 / 24 : ℚ) : ℂ)) * t) = cexp (-t / 24) := by congr 1; push_cast; ring
  rw [hl] at hT
  have hcoef : ∀ k, (∑ i ∈ Finset.range (k + 1), (((-1 / 24 : ℚ) : ℂ)) ^ i / (i ! : ℂ) *
      n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) (k - i)) = n68_d_beta N k := fun k ↦ by
    unfold n68_d_beta
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  simp only [hcoef] at hT
  have hE : ‖cexp (-t / 24)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith)
  have hst := n68_d_step (by positivity) hdiv' hE hT
  refine hst.trans ?_
  gcongr
  rw [htn, mul_pow]
  nlinarith [pow_nonneg (norm_nonneg x) N, pow_pos (by positivity : (0 : ℝ) < 2 * π) N]

set_option maxHeartbeats 1000000 in
-- the growing main term at `a = ½`, the factors `i`, `q^{−1/4}` and the bookkeeping
/-- **v248 Theorem 271 (3) for `𝓑₃`, up to the symmetry** on `0 < arg x ≤ 11°`: for every
`N ≥ 1`, `|𝓑₃ − (4/3)^{1/4}e^{iπ/12}e^{−iCl/t}Σ_{k<N} γ_k t^k| ≤ C|x|^N·|(4/3)^{1/4}e^{−iCl/t}|`.
-/
theorem n68_d_B3 {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ 11 * π / 180 → ‖x‖ ≤ x₁ →
      ‖n24_B3 x - n68_d_Pm 1 x * ∑ k ∈ Finset.range N,
          n68_d_gam N k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_Pm 1 x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_half (δ := π / 4) (by positivity) (by linarith) hN
  obtain ⟨D, hD0, hD⟩ := emt_exp_mul N
    (fun k ↦ n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k)
    (l := ((-7 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
  refine ⟨3 * |C| + D * (2 * π) ^ N, min x₁ (1 / (24 * π)), lt_min hx₁ (by positivity),
    fun x hxi harg hxx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg3 : arg x ≤ π / 3 := harg.trans (by linarith)
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have hx24 : ‖x‖ ≤ 1 / (24 * π) := hxx.trans (min_le_right _ _)
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx24; nlinarith
  have hb : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
  have hargb : arg (z9_b x) ≤ arg x / 2 := by rw [← hb]; exact le_abs_self _
  obtain ⟨-, -, -, hC3, -⟩ := n24_thmC_special hxi (δ := π / 4) (by positivity) (by linarith)
  have h1 := (h x hx0 (hxx.trans (min_le_left _ _)) harg0 harg).2
  rw [n50_c121_FI_pos hxi, hC3] at h1
  have hκ : I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) ≠ 0 := by
    have := n68_d_cp_ne x
    unfold n68_d_cp at this
    have hq : qOf (-x / 4) ≠ 0 := Complex.exp_ne_zero _
    intro h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact I_ne_zero h0
        · exact this (by rw [h0, zero_mul])
      · exact hq h0
    · exact this (by rw [h0, mul_zero])
  have hWn : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hdiv := n68_d_div hκ (W := cexp (2 * π * I / 3)) (B := n24_B3 x)
    (M := n68_s_Mh x)
    (P := n68_d_Pm 1 x * cexp (-(7 * t) / 24)) hWn (by ring) (by
      rw [n68_d_Mh hx0 harg0 harg3, n68_d_cp, n68_d_Pm, n68_d_Pm]
      simp only [qOf, ht]
      have hI : I = cexp (π * I / 2) := by
        rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
          exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [show I * n21_c x = cexp (π * I / 2) * n21_c x by rw [← hI]]
      have hE : ∀ A B : ℂ, cexp A * cexp B = cexp (A + B) := fun A B ↦ (Complex.exp_add A B).symm
      simp only [mul_assoc, mul_left_comm (cexp _), hE]
      push_cast
      ring_nf) h1
  have hdiv' : ‖n24_B3 x - n68_d_Pm 1 x * cexp (-(7 * t) / 24) * ∑ k ∈ Finset.range N,
      n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k * t ^ k‖ ≤
      (|C| * ‖x‖ ^ N) * ‖n68_d_Pm 1 x * cexp (-(7 * t) / 24)‖ := by
    refine hdiv.trans ?_
    gcongr
    exact le_abs_self C
  have hT := hD t ht1
  have hl : cexp ((((-7 / 24 : ℚ) : ℂ)) * t) = cexp (-(7 * t) / 24) := by
    congr 1; push_cast; ring
  rw [hl] at hT
  have hcoef : ∀ k, (∑ i ∈ Finset.range (k + 1), (((-7 / 24 : ℚ) : ℂ)) ^ i / (i ! : ℂ) *
      n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) (k - i)) = n68_d_gam N k := fun k ↦ by
    unfold n68_d_gam
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  simp only [hcoef] at hT
  have hE : ‖cexp (-(7 * t) / 24)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_div, norm_neg, norm_mul]; simp only [Complex.norm_ofNat]; linarith)
  have hst := n68_d_step (by positivity) hdiv' hE hT
  refine hst.trans ?_
  gcongr
  rw [htn, mul_pow]
  nlinarith [pow_nonneg (norm_nonneg x) N, pow_pos (by positivity : (0 : ℝ) < 2 * π) N]

end MockTheta.N68
