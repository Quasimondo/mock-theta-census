module

public import MockTheta.N63GCor
public import MockTheta.N53T284B
import Mathlib.Tactic

/-!
# v255 Corollary 115, v248 Corollary 112 and v252 Theorem 279 (3): the statements

Notation of `N63GCor`: `0 < a < 1`, `z = e^{2πia}`, `W = N46.n46_W a`, `Π(a, X) = N53.n53_Pi a X`,
`s_k(W) = n63_g_s N W k`, `K(a) = n63_d_K a = −πi(W + 1)(20W² + 9W + 2)/(6(2W + 1)³)`.

* `n63_g_lim_step`: from `|F − Π(1 + s₁t)| ≤ (K/X²)|Π|` (`t = −2πi/X`):
  `|X(F/Π − 1) + 2πi·s₁| ≤ K/X`;
* `n63_g_thm271_one` (tagged): v248 Theorem 271 (1), decaying and growing, at real `x`;
* `n63_g_cor115` (tagged): v255 Corollary 115 at odd `X` (`S_X = n50_t282_S X z`);
* `n63_g_cor112` (tagged): v248 Corollary 112 at even `X = 2M` (`F = N51.n51_F a M`);
* `n63_g_thm279_three` (tagged): v252 Theorem 279 (3).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N46
  MockTheta.N47 MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56

/-- From the expansion to order 2: `|X(F/Π − 1) − (−2πi·s₁)| ≤ K/X`. -/
lemma n63_g_lim_step {F Q s1 : ℂ} {X K : ℝ} (hX : 0 < X) (hQ : Q ≠ 0)
    (h : ‖F - Q * (1 + s1 * (-2 * π * I / X))‖ ≤ K / X ^ 2 * ‖Q‖) :
    ‖(X : ℂ) * (F / Q - 1) - (-2 * π * I * s1)‖ ≤ K / X := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have e : (X : ℂ) * (F / Q - 1) - (-2 * π * I * s1) =
      (X : ℂ) / Q * (F - Q * (1 + s1 * (-2 * π * I / X))) := by
    field_simp; ring
  rw [e, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le]
  have hQn : 0 < ‖Q‖ := norm_pos_iff.2 hQ
  calc X / ‖Q‖ * ‖F - Q * (1 + s1 * (-2 * π * I / X))‖ ≤ X / ‖Q‖ * (K / X ^ 2 * ‖Q‖) := by
        gcongr
    _ = K / X := by field_simp

lemma n63_g_W_conds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (0 < (n46_W a).re ∨ (n46_W a).im ≠ 0) ∧ 2 * n46_W a + 1 ≠ 0 := by
  refine ⟨Or.inr (n46_W_im_pos ha0 ha1).ne', ?_⟩
  rw [add_comm]; exact n46_one_add_two_W_ne a

lemma n63_g_K_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    -2 * π * I * n63_g_s 2 (n46_W a) 1 = n63_d_K a := by
  obtain ⟨h1, h2⟩ := n63_g_W_conds ha0 ha1
  rw [n63_g_s_one le_rfl h1 h2, n63_d_K]
  have h2' : n46_W a * 2 + 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- The sum of order 2. -/
lemma n63_g_sum_two (W : ℂ) (t : ℂ) :
    ∑ k ∈ Finset.range 2, n63_g_s 2 W k * t ^ k = 1 + n63_g_s 2 W 1 * t := by
  simp [Finset.sum_range_succ, n63_g_s_zero (N := 2) (by norm_num)]

/-- The limit along a sequence `X_k → ∞` from the order-2 expansion. -/
lemma n63_g_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {F Q : ℕ → ℂ} {s1 : ℂ} {K : ℝ}
    (h : ∀ᶠ k in atTop, 0 < u k ∧ Q k ≠ 0 ∧
      ‖F k - Q k * (1 + s1 * (-2 * π * I / u k))‖ ≤ K / u k ^ 2 * ‖Q k‖) :
    Tendsto (fun k ↦ (u k : ℂ) * (F k / Q k - 1)) atTop (𝓝 (-2 * π * I * s1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := K)).div_atTop hu)
  filter_upwards [h] with k ⟨hk0, hkQ, hk⟩
  exact n63_g_lim_step hk0 hkQ hk

/-- **v248 Theorem 271 (1), first two bullets, at real `x`**: for `0 < a < 1`, `N ≥ 1`, with
`t = −2πix`, `b = √x`, `I = n29_FI δ x`:
(decaying) `I(a/b) = M₁(x)·(Σ_{k<N} c_k^{int}(W₁; 0)t^k + O(x^N))`, `W₁` the root of
`W² + W = e^{−2πia}` with `Im W₁ < 0`, `M₁ = n51_dM a W₁ x`
`= (1/(2πb))(2πt(1 + W₁)/(1 + 2W₁))^{1/2}e^{V(w₁)/t}`; (growing)
`I((a−1)/b) = M₀(x)·(Σ_{k<N} c_k^{int}(W₀; 0)t^k + O(x^N))`, `W₀` the root with `Im W₀ > 0`,
`M₀ = n63_g_Mgrow a W₀ x` (the root with positive real part after division by `−i`).

Scope: real `x → 0⁺` only (the text has the sectors `0 ≤ arg x ≤ 60°`, resp. `≤ ε(a)`);
`0 < δ < π/2`; every `0 < a < 1`, `a = ½` included; the third bullet (`e^w`-integrals at `a = ½`,
`r = 1`) is not formalised. `c_k^{int}(W; 0) = n63_g_cint N (Log W) k` is Lemma P337's `c_k`
(`lao_coeff N`) at the Taylor data `V^{(j)}(w*)/j!` and `a_m^{(l)}(w*)/l!`, the amplitude
`Σ_m a_m t^m = exp(Σ_{j≥1} B_{2j}(½)/(2j)!·t^{2j−1}Li_{2−2j}(−e^w))` to order `N` (the text's
definition; the Eulerian-polynomial form `V^{(j)} = −P_{j−2}(u)` and the independence of `N`
are not formalised). Proof: `n63_g_dec`, `n63_g_grow`.
[formalises: v248 Theorem 271 (1 at real x, growing and decaying)] -/
theorem n63_g_thm271_one {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ : 0 < δ) (hδ2 : δ < π / 2)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x (a / z9_b x) - n51_dM a W x *
            ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
          C * x ^ N * ‖n51_dM a W x‖) ∧
    (∀ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n63_g_Mgrow a W x *
            ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
          C * x ^ N * ‖n63_g_Mgrow a W x‖) :=
  ⟨fun _ hW hWi ↦ n63_g_dec ha0 ha1 hW hWi hδ hδ2 hN,
    fun _ hW hWi ↦ n63_g_grow ha0 ha1 hW hWi hδ hδ2 hN⟩

/-- **v255 Corollary 115.** For fixed `0 < a < 1` and every `N ≥ 1`, along odd `X`:
`S_X(e^{2πia}) = Π(a, X)·(Σ_{k<N} s_k(W)(−2πi/X)^k + O(X^{−N}))`, with
`s(W; t) = e^{t/6}Σ_k c_k^{int}(W; 0)t^k` (`n63_g_s`); in particular `X(S_X/Π − 1) → K(a)`
along `X = 2k + 1`, `K(a) = −πi(W + 1)(20W² + 9W + 2)/(6(2W + 1)³)`, `|K(a)| ≤ 1.633` and
`K(0⁺) = K(1⁻) = −11πi/30`.

Scope: `S_X = n50_t282_S X`, `Π = n53_Pi a X`, `W = n46_W a`; the error `O(X^{−N})` as
`(K/X^N)·|Π|` for odd `X ≥ X₀`; `s_k(W) = Σ_{i≤k} (1/6)^i/i!·c_{k−i}^{int}(W; 0)` with
`c_k^{int} = n63_g_cint N` (Lemma P337's `c_k` at the Taylor data of v248 Theorem 271 (1)), whose
independence of `N` is not formalised. Proof as in the text: v255 Theorem 284 (1)
(`N53.n53_t284_one`), v248 Theorem 271 (1) (`n63_g_grow`), Lemma J and v19 Theorem 7 (exponentially
small terms), `n63_g_core`; the constant `K(a)` and its properties from `N63D3`.
[formalises: v255 Corollary 115] -/
theorem n63_g_cor115 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ N : ℕ, 1 ≤ N → ∃ K : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X →
      ‖n50_t282_S X (cexp (2 * π * I * a)) - n53_Pi a X *
          ∑ k ∈ Finset.range N, n63_g_s N (n46_W a) k * (-2 * π * I / X) ^ k‖ ≤
        K / X ^ N * ‖n53_Pi a X‖) ∧
    Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) *
      (n50_t282_S (2 * k + 1) (cexp (2 * π * I * a)) / n53_Pi a (2 * k + 1 : ℕ) - 1))
      atTop (𝓝 (n63_d_K a)) ∧
    ‖n63_d_K a‖ ≤ 1.633 ∧ Tendsto n63_d_K (𝓝[>] 0) (𝓝 (-(11 * π * I / 30))) ∧
    Tendsto n63_d_K (𝓝[<] 1) (𝓝 (-(11 * π * I / 30))) := by
  have hexp : ∀ N : ℕ, 1 ≤ N → ∃ K : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X →
      ‖n50_t282_S X (cexp (2 * π * I * a)) - n53_Pi a X *
          ∑ k ∈ Finset.range N, n63_g_s N (n46_W a) k * (-2 * π * I / X) ^ k‖ ≤
        K / X ^ N * ‖n53_Pi a X‖ := by
    intro N hN
    obtain ⟨K, x₀, hx₀, hK⟩ := n63_g_core ha0 ha1 hN
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / x₀)
    refine ⟨K, M₀ + 1, fun X hX hXX ↦ ?_⟩
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hXr : (M₀ : ℝ) + 1 ≤ X := by exact_mod_cast hXX
    set x : ℝ := n46_xX X with hxdef
    have hx1X : x = 1 / X := by rw [hxdef, n46_xX, one_div]
    have hx : 0 < x := by rw [hx1X]; positivity
    have hxx : x ≤ x₀ := by
      rw [hx1X, div_le_iff₀ hX0]
      rw [div_lt_iff₀ hx₀] at hM₀
      nlinarith
    obtain ⟨d1, -, -⟩ := n53_t284_one hX ha0 ha1
    have hY : ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_two, n53_norm_zX]; norm_num
    have h := hK x hx hxx _ _ (n53_norm_zX a X).le hY
    have hPi : n53_Pi a X = n51_Main15 a (n46_W a) x := by rw [n56_Pi_eq ha0 ha1, hx1X]
    have ht : n51_t x = -2 * π * I / X := by
      rw [n51_t, hx1X]; push_cast; ring
    rw [d1, hPi, ← ht]
    have hxN : K * x ^ N = K / X ^ N := by rw [hx1X, div_pow, one_pow]; ring
    rw [← hxN]
    exact h
  refine ⟨hexp, ?_, n63_d_K_norm_le a, n63_d_K_tendsto_zero, n63_d_K_tendsto_one⟩
  obtain ⟨K, X₀, hK⟩ := hexp 2 (by norm_num)
  rw [← n63_g_K_eq ha0 ha1]
  refine n63_g_tendsto (u := fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) (K := K) ?_ ?_
  · refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_mono (f := id) (g := fun k : ℕ ↦ 2 * k + 1)
      (fun k ↦ by simp only [id]; omega) tendsto_id
  · filter_upwards [eventually_ge_atTop X₀] with k hk
    have hX0 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨hX0, n53_Pi_ne ha0 ha1 hX0, ?_⟩
    have := hK (2 * k + 1) (odd_two_mul_add_one k) (by omega)
    rw [n63_g_sum_two] at this
    simpa using this

/-- The even case: `F(z; e^{2πi/(2M)}) − Π·Σ s_k t^k` from the core estimate. -/
theorem n63_g_cor112_exp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖n51_F a M - n53_Pi a (2 * M : ℕ) *
          ∑ k ∈ Finset.range N, n63_g_s N (n46_W a) k * (-2 * π * I / (2 * M : ℕ)) ^ k‖ ≤
        K / ((2 * M : ℕ) : ℝ) ^ N * ‖n53_Pi a (2 * M : ℕ)‖ := by
  obtain ⟨K, x₀, hx₀, hK⟩ := n63_g_core ha0 ha1 hN
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (2 * x₀))
  refine ⟨K, M₀ + 1, fun M hM ↦ ?_⟩
  have hM1 : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hMr : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
  set x : ℝ := 1 / (2 * M) with hxdef
  have hx : 0 < x := by positivity
  have hxx : x ≤ x₀ := by
    rw [hxdef, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM₀
    nlinarith
  have hcast : n47_x0 M = (x : ℂ) := rfl
  have T14 := n51_thm14 hM1 ha1.le
  rw [hcast] at T14
  have hF : n51_F a M = -I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x) +
      I * n33_P x * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ (2 * M) *
        n29_FI (π / 18) x (a / z9_b x) +
      I * n33_P x * cexp (-(π * I * a)) * 1 * n29_FJ (π / 18) x (a / z9_b x) := by
    rw [n51_F, T14]; ring
  have h := hK x hx hxx _ 1 (n53_norm_zX a (2 * M)).le (by norm_num)
  have h2M : ((2 * M : ℕ) : ℝ) = 2 * M := by push_cast; ring
  have hPi : n53_Pi a (2 * M : ℕ) = n51_Main15 a (n46_W a) x := by
    rw [n56_Pi_eq ha0 ha1, h2M]
  have ht : n51_t x = -2 * π * I / (2 * M : ℕ) := by
    rw [n51_t, hxdef]; push_cast; ring
  rw [hF, hPi, ← ht]
  have hxN : K * x ^ N = K / ((2 * M : ℕ) : ℝ) ^ N := by
    rw [hxdef, h2M, div_pow, one_pow]; ring
  rw [← hxN]
  exact h

/-- **v248 Corollary 112** at real `x = 1/X`. For `0 < a < 1`, every `N ≥ 1` and even `X = 2M`:
`F(z; e^{2πi/X}) = Π(a, X)·(Σ_{k<N} s_k(W)(−2πi/X)^k + O(X^{−N}))` with
`Π = (1 + W)W^{1/2}(π/(t(1 + 2W)))^{1/2}e^{(V(w₀) + π²/12)/t}` (`n53_Pi`) and
`s(W; t) = e^{t/6}Σ_k c_k^{int}(W; 0)t^k`; the first correction is
`s₁(W) = (W + 1)(20W² + 9W + 2)/(12(2W + 1)³)`.

Scope: `F = N51.n51_F a M = Σ_{n<M} q₀^{n(n+1)/2}zⁿ(−q₀; q₀)_n`, `q₀ = e^{2πi/(2M)}`;
`W = n46_W a`; the error as `(K/X^N)·|Π|` for `M ≥ M₀`; `s_k = n63_g_s N W k` with
`c_k^{int} = n63_g_cint N` (Lemma P337's `c_k`), whose independence of `N` is not formalised.
Proof as in the text: v22 Theorem 14 (`N51.n51_thm14`), v23 Lemma J, v19 Theorem 7, Theorem 271 (1)
(`n63_g_grow`) and the factor `e^{t/6}` of `P`; `s₁` from Theorem 271 (2).
[formalises: v248 Corollary 112] -/
theorem n63_g_cor112 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ N : ℕ, 1 ≤ N → ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖n51_F a M - n53_Pi a (2 * M : ℕ) *
          ∑ k ∈ Finset.range N, n63_g_s N (n46_W a) k * (-2 * π * I / (2 * M : ℕ)) ^ k‖ ≤
        K / ((2 * M : ℕ) : ℝ) ^ N * ‖n53_Pi a (2 * M : ℕ)‖) ∧
    (∀ N : ℕ, 2 ≤ N → n63_g_s N (n46_W a) 1 = (n46_W a + 1) * (20 * n46_W a ^ 2 +
      9 * n46_W a + 2) / (12 * (2 * n46_W a + 1) ^ 3)) := by
  obtain ⟨h1, h2⟩ := n63_g_W_conds ha0 ha1
  exact ⟨fun N hN ↦ n63_g_cor112_exp ha0 ha1 hN, fun N hN ↦ n63_g_s_one hN h1 h2⟩

/-- **v252 Theorem 279 (3).** For every `0 < a < 1`,
`K(a) := lim_{X→∞, X even} X·(F(e^{2πia}; e^{2πi/X})/Π(a, X) − 1)
= −πi(W + 1)(20W² + 9W + 2)/(6(2W + 1)³)`; `K` is continuous on `(0, 1)` with
`K(0⁺) = K(1⁻) = −11πi/30`, and `|K(a)| ≤ 1.633`.

Scope: `F = N51.n51_F a M` at `X = 2M`, `Π = n53_Pi a X`, `W = n46_W a`, `K = n63_d_K a`; the limit
along `X = 2M`; "extends continuously to `[0, 1]`" as continuity on `(0, 1)` plus the one-sided
limits at the ends (the end values, the bound and the maximum location `a ≈ 0.441` from `N63D3`;
the location of the maximum and `|K(½)| = 1.5837` are not formalised). Proof: v248 Corollary 112
to order 2 (`n63_g_cor112_exp`).
[formalises: v252 Theorem 279 (3)] -/
theorem n63_g_thm279_three {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℂ) * (n51_F a M / n53_Pi a (2 * M : ℕ) - 1)) atTop
      (𝓝 (n63_d_K a)) ∧
    n63_d_K a = -(π * I * (n46_W a + 1) * (20 * n46_W a ^ 2 + 9 * n46_W a + 2)) /
      (6 * (2 * n46_W a + 1) ^ 3) ∧
    ContinuousOn n63_d_K (Ioo 0 1) ∧
    Tendsto n63_d_K (𝓝[>] 0) (𝓝 (-(11 * π * I / 30))) ∧
    Tendsto n63_d_K (𝓝[<] 1) (𝓝 (-(11 * π * I / 30))) ∧ ‖n63_d_K a‖ ≤ 1.633 := by
  refine ⟨?_, rfl, ?_, n63_d_K_tendsto_zero, n63_d_K_tendsto_one, n63_d_K_norm_le a⟩
  · obtain ⟨K, M₀, hK⟩ := n63_g_cor112_exp ha0 ha1 (N := 2) (by norm_num)
    rw [← n63_g_K_eq ha0 ha1]
    refine n63_g_tendsto (u := fun M : ℕ ↦ ((2 * M : ℕ) : ℝ)) (K := K) ?_ ?_
    · refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_atTop_mono (f := id) (g := fun k : ℕ ↦ 2 * k)
        (fun k ↦ by simp only [id]; omega) tendsto_id
    · filter_upwards [eventually_ge_atTop (max M₀ 1)] with M hM
      have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
      have hX0 : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by
        have : 0 < 2 * M := by omega
        exact_mod_cast this
      refine ⟨hX0, n53_Pi_ne ha0 ha1 hX0, ?_⟩
      have := hK M ((le_max_left _ _).trans hM)
      rw [n63_g_sum_two] at this
      simpa using this
  · intro b hb
    have hb0 : 0 < b := hb.1
    have hb1 : b < 1 := hb.2
    have hc := n63_d_K_cont (W₀ := n46_W b) (by rw [add_comm]; exact n46_one_add_two_W_ne b)
    have hW := (n46_hasDerivAt_W hb0 hb1).continuousAt
    exact (hc.comp hW).continuousWithinAt

end MockTheta.N63
