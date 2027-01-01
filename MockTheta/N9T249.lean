module

public import MockTheta.N9T249d
import Mathlib.Tactic

/-!
# v237 Theorem 249: the radial asymptotic of `F(ζ; ζe^{−t})` at `5 ∣ m`, `h ≡ ±1 (mod 5)`

`F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2} e^{π²/(60m²t)} (𝔤(y)/m²)(z·dA/dz)|_{z=ζ} + O(t e^{π²/(60m²t)})`
and its modulus form (`n9_t249`), given that `ψ₀` is bounded on the radius at `ζ`
(Theorem 244 of v233, the hypothesis `n9_t249_psi0_bdd`).

Proof (`N9T249a`–`N9T249d`): `D(t) = F(ζ; q) − y⁻¹F(q; q) = Σ_j G(j)` with
`G(x) = Σ_r ζ^r(1 − y⁻¹e^{−(mx+r)t}) f_r(x)` (`f_r` of Lemma P300 of v231); the sum is the
integral of `G` up to `O(1)` (shifted contours, `n9_sum_main`); on the window `|m²t·x − X*| ≤ δ`
the amplitude is `a v² + b t + O(|v|³ + t|v| + t²)` (`n9_Q_bound`), and Laplace's method
(`QSeries.Analytic.laplace_quad`) gives the main term (`n9_window`); the constant is identified
with `(𝔤(y)/m²)(z·dA/dz)` in `n9_t249_kappa`, and its modulus is Lemma P316 (c).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N9

open MockTheta.V231 MockTheta.Z8 MockTheta.Z2 MockTheta.T4 MockTheta.N6

/-- `ψ₀` is bounded on the radius at `ζ`: `|ψ₀(ζe^{−t})| ≤ C` for `0 < t ≤ t₁` (Theorem 244 of
v233 at `5 ∣ m`, `h ≡ ±1 (mod 5)`). -/
def n9_t249_psi0_bdd (ζ : ℂ) : Prop :=
  ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ‖n6_c101_psi0 (ζ * cexp (-(t : ℂ)))‖ ≤ C

/-- **Theorem 249, second display** (`n6_t258_asym`), given the boundedness of `ψ₀`. -/
theorem n9_t249_second {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 1 ∨ h % 5 = 4)
    (hψ : n9_t249_psi0_bdd ζ) : n6_t258_asym m ζ := by
  have hm := hodd.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set y : ℝ := zf_wφ ^ ((m : ℝ)⁻¹) with hyd
  have hy0 : 0 < y := Real.rpow_pos_of_pos zf_wφ_pos _
  have hy : y ^ m = zf_wφ := Real.rpow_inv_natCast_pow zf_wφ_pos.le hm.ne'
  have hζ := t4_prim hodd hcop hζd
  obtain ⟨Y, hYd, hYζ, hYw⟩ := n9_t249_branch hm hζ.pow_eq_one hy
  obtain ⟨C, t₀, ht₀, hb⟩ := n9_t249_first hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw hψ
  have hc := t4_c2 hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw
  refine ⟨C, t₀, ht₀, fun t ht ht1 ↦ ?_⟩
  have hφ := t4_φ_pos
  set E := Real.exp (π ^ 2 / (60 * m ^ 2 * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : √(2 * π * m ^ 2 * t / (√5 / t4_φ)) = √(2 * π * m ^ 2 / (√5 / t4_φ)) * √t := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e2 : √(π * t / (5 * m)) = √(π / (5 * m)) * √t := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hM : ‖((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) * E : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
      (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)‖ =
      √(π * t / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ * E := by
    have e3 : ((√(2 * π * m ^ 2 / (√5 / t4_φ)) * √t * E : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
        (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ) = ((√t * E : ℝ) : ℂ) *
        (((√(2 * π * m ^ 2 / (√5 / t4_φ)) : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
          (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)) := by
      push_cast; ring
    rw [e1, e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hc, e2]
    ring
  have := hb t ht ht1
  rw [← hM]
  exact (abs_norm_sub_norm_le _ _).trans this

/-- The modulus form gives the limit of `|F(ζ; ζe^{−t})|/(t^{1/2} e^{π²/(60m²t)})`. -/
lemma n9_t249_ratio {m : ℕ} {ζ : ℂ} (h : n6_t258_asym m ζ) :
    Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ /
        (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) (𝓝[>] 0)
      (𝓝 (√(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖)) := by
  obtain ⟨C, t₀, ht₀, hb⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun t : ℝ ↦ |C| * √t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ |C| * √t) (𝓝 0) (𝓝 (|C| * √0)) :=
      (continuous_const.mul Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have hbt := hb t ht.1 ht.2.le
  set E := Real.exp (π ^ 2 / (60 * m ^ 2 * t)) with hE
  set F := ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ with hF
  have hE0 : 0 < E := Real.exp_pos _
  have hst : 0 < √t := Real.sqrt_pos.2 ht.1
  have hs := Real.mul_self_sqrt ht.1.le
  have e2 : √(π * t / (5 * m)) = √(π / (5 * m)) * √t := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [e2] at hbt
  have e3 : F / (√t * E) - √(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) *
      ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ =
      (F - √(π / (5 * m)) * √t * t4_φ ^ ((m : ℝ)⁻¹) *
        ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ * E) / (√t * E) := by
    field_simp
  rw [Real.norm_eq_abs, e3, abs_div, abs_of_pos (by positivity : 0 < √t * E),
    div_le_iff₀ (by positivity)]
  refine hbt.trans ?_
  calc C * (t * E) ≤ |C| * (t * E) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg ht.1.le hE0.le)
    _ = |C| * √t * (√t * E) := by linear_combination (-(|C| * E)) * hs

/-- The constant at `m = 5`: `(π/25)^{1/2} φ^{1/5}·2 sin(π/5) = 0.4588292975…`. -/
lemma n9_t249_const5 :
    (0.4588292975 : ℝ) < √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) ∧
      √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) < 0.4588292976 := by
  set c := √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) with hc
  have hφ := t4_φ_pos
  have hsin : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc0 : 0 < c := by positivity
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : (2 * Real.sin (π / 5)) ^ 2 = (5 - √5) / 2 := by
    have h1 := Real.sin_sq_add_cos_sq (π / 5)
    rw [Real.cos_pi_div_five] at h1
    linear_combination 4 * h1 - (1 / 4) * h5
  have hc10 : c ^ 10 = (π / 25) ^ 5 * ((1 + √5) / 2) ^ 2 * ((5 - √5) / 2) ^ 5 := by
    have e1 : √(π / 25) ^ 10 = (π / 25) ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have e2 : (t4_φ ^ ((5 : ℝ)⁻¹)) ^ 10 = t4_φ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hφ.le, ← Real.rpow_natCast]
      congr 1; norm_num
    have e3 : (2 * Real.sin (π / 5)) ^ 10 = ((5 - √5) / 2) ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hs2]
    rw [hc, mul_pow, mul_pow, e1, e2, e3, t4_φ]
  have hs_lo : (2.23606797749 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : √5 < (2.23606797750 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp_lo : (3.141592653589 : ℝ) < π := lt_trans (by norm_num) Real.pi_gt_d20
  have hp_hi : π < (3.141592653590 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 10 hc0.le ?_
    rw [hc10]
    have A1 : (3.141592653589 / 25 : ℝ) ^ 5 ≤ (π / 25) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have A2 : ((1 + 2.23606797749) / 2 : ℝ) ^ 2 ≤ ((1 + √5) / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have A3 : ((5 - 2.23606797750) / 2 : ℝ) ^ 5 ≤ ((5 - √5) / 2) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (0.4588292975 : ℝ) ^ 10 < (3.141592653589 / 25) ^ 5 *
          ((1 + 2.23606797749) / 2) ^ 2 * ((5 - 2.23606797750) / 2) ^ 5 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul A1 A2 (by norm_num) (by positivity)) A3 (by norm_num)
          (by positivity)
  · refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [hc10]
    have B1 : (π / 25) ^ 5 ≤ (3.141592653590 / 25 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have B2 : ((1 + √5) / 2) ^ 2 ≤ ((1 + 2.23606797750) / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have B3 : ((5 - √5) / 2) ^ 5 ≤ ((5 - 2.23606797749) / 2 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    calc (π / 25) ^ 5 * ((1 + √5) / 2) ^ 2 * ((5 - √5) / 2) ^ 5
        ≤ (3.141592653590 / 25) ^ 5 * ((1 + 2.23606797750) / 2) ^ 2 *
          ((5 - 2.23606797749) / 2) ^ 5 :=
          mul_le_mul (mul_le_mul B1 B2 (by positivity) (by norm_num)) B3
            (pow_nonneg (by linarith) 5) (by norm_num)
      _ < (0.4588292976 : ℝ) ^ 10 := by norm_num

/-- **Theorem 249** (v237), given Theorem 244 of v233. Let `m` be odd with `5 ∣ m`,
`gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`, `ζ = e(h/m)`, `y > 0` with `y^m = 1/φ` (i.e. `y = φ^{−1/m}`),
and assume that `ψ₀` is bounded on the radius at `ζ` (`n9_t249_psi0_bdd ζ`). Then:

1. a holomorphic branch `y(z)` near `ζ` with `y(ζ) = y` and `w(z)² + w(z) = z^{−m}`,
   `w = y(z)^m`, exists, and for every such branch, as `t → 0⁺`,
   `F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2} e^{π²/(60m²t)} (𝔤(y)/m²)(z·dA/dz)|_{z=ζ}
   + O(t e^{π²/(60m²t)})`, `β = √5/φ`;
2. `|F(ζ; ζe^{−t})| = (πt/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)| e^{π²/(60m²t)}
   + O(t e^{π²/(60m²t)})`;
3. `|F(ζ; ζe^{−t})|/(t^{1/2} e^{π²/(60m²t)}) → C(h/m) = (π/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)|`,
   and `C(h/m) ≠ 0` if and only if `S′_{m−1}(1; ζ) ≠ 0`; moreover `S_{m−1}(1; ζ) = 0`,
   `T_m(ζ⁻¹; ζ) = 0` and `T′_m(ζ⁻¹; ζ) = S′_{m−1}(1; ζ)`, so the condition says that `x = 1` is
   a simple root of `S_{m−1}(x; ζ)`, or that `x = ζ⁻¹` is a simple root of `T_m(x; ζ)`;
4. for `m = 5`: `S′₄(1; ζ) = ζ⁻¹ − 1`, `|S′₄(1; ζ)| = 2 sin(π/5)`, the constant is
   `(π/25)^{1/2} φ^{1/5}·2 sin(π/5) ∈ (0.4588292975, 0.4588292976)`, and
   `|F(ζ; ζe^{−t})| → ∞`.

Scope: Theorem 244 of v233 (boundedness of `ψ₀` at these roots; it rests on Theorems 16, 17 of
v24, and the boundedness is also a consequence of Bajpai–Kimport–Liang–Ma–Ricci,
arXiv:2202.12141) is not formalised: it is the hypothesis `n9_t249_psi0_bdd ζ`, i.e.
`|ψ₀(ζe^{−t})| ≤ C` for small `t > 0`, with `ψ₀ = n6_c101_psi0` (`ψ₀(q) = q F(q; q)` is
`n9_t249_psi0`). The other inputs (Lemmas P300–P302 of v231, Corollary 99 of v234, Lemma P316)
are the formalised `z8_P300b`, `z8_bound_f`, `corollary99_abcd`, `lemmaP316` and their lemmas.
`O(g(t))` is read as: there are `C`, `t₀ > 0` with `|…| ≤ C g(t)` for `0 < t ≤ t₀`. `F(z; q)`
is `V231.Fz`, `A(h/m; z)` is `z ↦ zf_Wc m ζ z (Y z) 0` for the branch `Y`, `𝔤` is `zf_g`,
`φ^{1/m}` the real power, `S_k`, `T_k` are `zf_S`, `zf_T` and `′` is `deriv` in `x`. "Grows
like `C t^{1/2} e^{π²/(60m²t)}` iff `S′_{m−1}(1; ζ) ≠ 0`" is stated as the limit of the
quotient together with `C(h/m) ≠ 0 ↔ S′_{m−1}(1; ζ) ≠ 0` (by Theorem 258 (a) of v241,
`n6_t258_a`, `S′_{m−1}(1; ζ) ≠ 0` always holds; see `n9_t258_b`). The decimal value at `m = 5`
is proved as the two-sided bound. The sum over `n` is compared with the integral by the shifted
contours of Theorem 241 of v231 (`QSeries.Analytic.sum_eq_shifted_contour`) rather than by
Lemma P301; the Laplace step is `QSeries.Analytic.laplace_quad`.

[formalises: v237 Theorem 249 (given Theorem 244)] -/
theorem n9_t249 {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5m : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (hh : h % 5 = 1 ∨ h % 5 = 4)
    (hψ : n9_t249_psi0_bdd ζ) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ((∃ Y : ℂ → ℂ, DifferentiableAt ℂ Y ζ ∧ Y ζ = y ∧
        ∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) ∧
      ∀ Y : ℂ → ℂ, DifferentiableAt ℂ Y ζ → Y ζ = y →
        (∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) →
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
          ‖Fz ζ (ζ * cexp (-(t : ℂ))) -
            ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) *
              Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) *
              (zf_g m ζ y / m ^ 2) * (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)‖ ≤
            C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ - √(π * t / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) *
          ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ * Real.exp (π ^ 2 / (60 * m ^ 2 * t))| ≤
        C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
    (Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ /
          (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) (𝓝[>] 0)
        (𝓝 (√(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖)) ∧
      (√(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ ≠ 0 ↔
        deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0) ∧
      zf_S ζ 1 (m - 1) = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
      deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1) ∧
    (m = 5 → deriv (fun x ↦ zf_S ζ x (m - 1)) 1 = ζ⁻¹ - 1 ∧
      ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ = 2 * Real.sin (π / 5) ∧
      ((0.4588292975 : ℝ) < √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) ∧
        √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) < 0.4588292976) ∧
      Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop) := by
  have hm := hodd.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h5 : m % 5 = 0 := Nat.mod_eq_zero_of_dvd h5m
  have hζ := t4_prim hodd hcop hζd
  have hasym := n9_t249_second hodd hcop hζd h5 hh hψ
  obtain ⟨-, -, hT0, hTd⟩ := (n6_t258_a_complex hodd h5m hcop hζd).2
  have hS0 := (t4_vals hodd hcop hζd h5 hh).2.2.1
  refine ⟨⟨n9_t249_branch hm hζ.pow_eq_one hy, fun Y hYd hYζ hYw ↦
    n9_t249_first hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw hψ⟩, hasym,
    ⟨n9_t249_ratio hasym, ?_, hS0, hT0, hTd⟩, fun hm5 ↦ ?_⟩
  · have hφ := t4_φ_pos
    have h1 : 0 < √(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) := by positivity
    rw [mul_ne_zero_iff_left h1.ne', norm_ne_zero_iff]
  · subst hm5
    obtain ⟨-, hd, hn, hne⟩ := t4_d (ζ := ζ) hh (by rw [hζd]; push_cast; rfl)
    have hd' : deriv (fun x ↦ zf_S ζ x (5 - 1)) 1 = ζ⁻¹ - 1 := hd
    refine ⟨hd', by rw [hd', hn], n9_t249_const5, ?_⟩
    exact n6_t258_unbounded (by norm_num) (by rw [hd']; exact hne) hasym

end MockTheta.N9
