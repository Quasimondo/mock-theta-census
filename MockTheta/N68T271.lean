module

public import MockTheta.N68DBil
public import MockTheta.N68CIndep
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1) on the sectors and (3) without the four-fold symmetry

* `n68_t271_one`: the three bullets of Theorem 271 (1) uniformly on their sectors (complex `x`),
  with `c_k^{int}(W; r)` independent of `N`, in `ℚ(W)` and given by Lemma P337 at
  `u₀ = W/(1 + W)` with Eulerian polynomials;
* `n68_t271_three`: the all-orders expansions of `𝓑₁, …, 𝓑₄` of Theorem 271 (3), with
  coefficients `β_k`, `conj(β_k)` (`𝓑₄`, `𝓑₂`) and `γ_k`, `conj(γ_k)` (`𝓑₃`, `𝓑₁`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Polynomial
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N49
  MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- **v248 Theorem 271 (1)**. Fix `0 < a < 1`, `N ≥ 1`, `0 < δ < π/3`; `t = −2πix`.
* (decaying) for the root `W₁` of `W² + W = e^{−2πia}` with `Im W₁ < 0`, uniformly on
  `0 ≤ arg x ≤ 60°`, `I(a/b) = M(W₁)(Σ_{k<N} c_k^{int}(W₁; 0)t^k + O(|x|^N))`;
* (growing) for the root `W₀` with `Im W₀ > 0`, uniformly on `0 ≤ arg x ≤ ε(a)`,
  `I((a − 1)/b) = M(W₀)(Σ_{k<N} c_k^{int}(W₀; 0)t^k + O(|x|^N))`;
* (`e^w`-integrals at `a = ½`) `I(b + 1/(2b)) = e^{−2πi/3}M(W₁)(Σ_{k<N} c_k^{int}(W₁; 1)t^k + …)`
  on `0 ≤ arg x ≤ 60°` and `I(b − 1/(2b)) = e^{2πi/3}M(W₀)(Σ_{k<N} c_k^{int}(W₀; 1)t^k + …)` on
  `0 ≤ arg x ≤ 11°`;
* `c_k^{int}(W; r)` (`r = 0, 1`) does not depend on `N > k`, is `p(W)/((1 + W)(1 + 2W))^n` with
  `p ∈ ℚ[X]`, and is Lemma P337's `c_k` with `A₂ = −(1 + u₀)`, `A_j = −P_{j−2}(u₀)/j!` and the
  amplitude `B_{m,l} = (((r + X(1 − X)d/dX)^l A_{N,m})(u₀))/l!`, `u₀ = W/(1 + W)`.

Scope: `I` is `n29_FI δ`, `M(W)` is `(1/(2πb))(2πt(1 + W)/(1 + 2W))^{1/2}e^{V(Log W)/t}`
(`n54_s_M` decaying, `n68_s_M` growing, with the root of positive real part after division by
`−i`), `ε(a) = arctan(Vol(a)/1800)` and `c_k^{int}(W; r)` is `n63_g_cint`/`n63_g_cint1`. The
`O(|x|^N)` is relative to `|M|`, and the domain of the `ℚ(W)` and Eulerian descriptions is
`W ∉ (−∞, 0]`, `W ≠ −½`. Not formalised: local uniformity of the constants in `a`.
[formalises: v248 Theorem 271 (1)] -/
theorem n68_t271_one {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) {N : ℕ} (hN : 1 ≤ N) :
    (∀ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
        ‖n29_FI δ x (a / z9_b x) - n54_s_M a W x *
            ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
          C * ‖x‖ ^ N * ‖n54_s_M a W x‖) ∧
    (∀ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
        arg x ≤ Real.arctan (n53_Vol a / 1800) →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n68_s_M a W x *
            ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
          C * ‖x‖ ^ N * ‖n68_s_M a W x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) -
          cexp (-(2 * π * I / 3)) * n54_s_M (1 / 2) (cexp (-(2 * π * I / 3))) x *
          ∑ k ∈ Finset.range N, n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k *
            (-2 * π * I * x) ^ k‖ ≤ C * ‖x‖ ^ N * ‖n54_s_M (1 / 2) (cexp (-(2 * π * I / 3))) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ 11 * π / 180 →
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) -
          cexp (2 * π * I / 3) * n68_s_M (1 / 2) (cexp (2 * π * I / 3)) x *
          ∑ k ∈ Finset.range N, n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k *
            (-2 * π * I * x) ^ k‖ ≤ C * ‖x‖ ^ N * ‖n68_s_M (1 / 2) (cexp (2 * π * I / 3)) x‖) ∧
    (∀ {N' k : ℕ}, k < N → k < N' → ∀ {W : ℂ}, (0 < W.re ∨ W.im ≠ 0) → 1 + 2 * W ≠ 0 →
      n63_g_cint N (Complex.log W) k = n63_g_cint N' (Complex.log W) k ∧
        n63_g_cint1 N (Complex.log W) k = n63_g_cint1 N' (Complex.log W) k) ∧
    (∀ k : ℕ, (∃ p : ℚ[X], ∃ n : ℕ, ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) → 1 + 2 * W ≠ 0 →
        n63_g_cint N (Complex.log W) k * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p) ∧
      (∃ p : ℚ[X], ∃ n : ℕ, ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) → 1 + 2 * W ≠ 0 →
        n63_g_cint1 N (Complex.log W) k * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p)) ∧
    (∀ {W : ℂ}, (0 < W.re ∨ W.im ≠ 0) → ∀ k : ℕ,
      n63_g_cint N (Complex.log W) k =
        lao_coeff N (-(1 + W / (1 + W))) (fun j ↦ -aeval (W / (1 + W)) (eul_P (j - 2)) / (j ! : ℂ))
          (fun m l ↦ aeval (W / (1 + W)) (eul_op^[l] (n68_e_ampP N m)) / (l ! : ℂ)) k ∧
      n63_g_cint1 N (Complex.log W) k =
        lao_coeff N (-(1 + W / (1 + W))) (fun j ↦ -aeval (W / (1 + W)) (eul_P (j - 2)) / (j ! : ℂ))
          (fun m l ↦ aeval (W / (1 + W)) ((eul_opr 1)^[l] (n68_e_ampP N m)) / (l ! : ℂ)) k) := by
  refine ⟨fun W hW hWi ↦ ?_, fun W hW hWi ↦ n68_s_grow ha0 ha1 hW hWi hδ hδ2 hN, ?_, ?_,
    fun hk hk' _ hW0 hW2 ↦ n68_c_indep hk hk' hW0 hW2,
    fun k ↦ ⟨n68_e_cint_rat N k, n68_e_cint1_rat N k⟩,
    fun hW0 k ↦ ⟨n68_e_cint_eq N hW0 k, n68_e_cint1_eq N hW0 k⟩⟩
  · obtain ⟨C, x₁, hx₁, h⟩ := n68_s_dec ha0 ha1 hW hWi le_rfl zero_le_one hδ hδ2 hN
    refine ⟨C, x₁, hx₁, fun x hx0 hxx h0 h1 ↦ ?_⟩
    have := h x hx0 hxx h0 h1
    simp only [ofReal_zero, zero_mul, zero_add, Complex.exp_zero, one_mul, n68_cint_zero] at this
    exact this
  · have ha0' : (0 : ℝ) < 1 / 2 := by norm_num
    have ha1' : (1 / 2 : ℝ) < 1 := by norm_num
    obtain ⟨C, x₁, hx₁, h⟩ := n68_s_dec ha0' ha1' n51_dh_eq n51_dh_im zero_le_one le_rfl hδ hδ2 hN
    refine ⟨C, x₁, hx₁, fun x hx0 hxx h0 h1 ↦ ?_⟩
    have := h x hx0 hxx h0 h1
    have hu : ((1 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x =
        z9_b x + 1 / (2 * z9_b x) := by push_cast; ring
    rw [hu, ofReal_one, one_mul, Complex.exp_log (Complex.exp_ne_zero _)] at this
    simp only [n68_cint_one] at this
    exact this
  · obtain ⟨C, x₁, hx₁, h⟩ := n68_s_half hδ hδ2 hN
    refine ⟨C, x₁, hx₁, fun x hx0 hxx h0 h1 ↦ ?_⟩
    have hpi := Real.pi_pos
    rw [n68_s_Mh_eq hx0 (by linarith) (by linarith)]
    exact (h x hx0 hxx h0 h1).2

/-- **v248 Theorem 271 (3), the expansions of `𝓑₁, …, 𝓑₄`**. With `t = −2πix`,
`β(t) = e^{−t/24}Σ_k c_k^{int}(e^{2πi/3}; 0)t^k` (`n68_d_beta`) and
`γ(t) = e^{−7t/24}Σ_k c_k^{int}(e^{2πi/3}; 1)t^k` (`n68_d_gam`), for every `N ≥ 1`:
`𝓑₄ = (4/3)^{1/4}e^{−iπ/12}e^{−iCl/t}(Σ_{k<N} β_k t^k + O(|x|^N))`,
`𝓑₃ = (4/3)^{1/4}e^{iπ/12}e^{−iCl/t}(Σ_{k<N} γ_k t^k + O(|x|^N))` on `0 < arg x ≤ 11°`, and
`𝓑₂ = (4/3)^{1/4}e^{iπ/12}e^{iCl/t}(Σ_{k<N} conj(β_k)t^k + O(|x|^N))`,
`𝓑₁ = (4/3)^{1/4}e^{−iπ/12}e^{iCl/t}(Σ_{k<N} conj(γ_k)t^k + O(|x|^N))` on `0 < arg x ≤ 60°`.

Scope: `𝓑₁, …, 𝓑₄` are `n24_B1, …, n24_B4` of v6 §2 (defined for `Im x > 0`), `Cl = Cl₂(π/3)`,
the prefactors are `n68_d_P`, `n68_d_Pm`, and `O(|x|^N)` is uniform as `x → 0` in the sectors.
The text states the sectors with `0 ≤ arg x`; the real axis is excluded since `𝓑_j` are theta
quotients defined only for `Im x > 0`. Not formalised: the four-fold symmetry
`γ_k = (−1)^k conj(β_k)` (from the real-axis identity `𝓑₁ = conj 𝓑₂`), so `𝓑₁`, `𝓑₃` are
expressed through `γ` rather than `β`.
[formalises: v248 Theorem 271 (3 without the four-fold symmetry)] -/
theorem n68_t271_three {N : ℕ} (hN : 1 ≤ N) :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ 11 * π / 180 → ‖x‖ ≤ x₁ →
      ‖n24_B4 x - n68_d_Pm (-1) x * ∑ k ∈ Finset.range N,
          n68_d_beta N k * (-2 * π * I * x) ^ k‖ ≤ C * ‖x‖ ^ N * ‖n68_d_Pm (-1) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ 11 * π / 180 → ‖x‖ ≤ x₁ →
      ‖n24_B3 x - n68_d_Pm 1 x * ∑ k ∈ Finset.range N,
          n68_d_gam N k * (-2 * π * I * x) ^ k‖ ≤ C * ‖x‖ ^ N * ‖n68_d_Pm 1 x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n24_B2 x - n68_d_P 1 x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_beta N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P 1 x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n24_B1 x - n68_d_P (-1) x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_gam N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P (-1) x‖) :=
  ⟨n68_d_B4 hN, n68_d_B3 hN, n68_d_B2 hN, n68_d_B1 hN⟩

end MockTheta.N68
