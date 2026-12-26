module

public import MockTheta.N77E9Gd
public import MockTheta.N77FM99
import Mathlib.Tactic

/-!
# v237 Observation M99 (b): the mirror growth of `F(e^{−t}; ζe^{−t})`, and M99 whole

At odd `m`, `5 ∣ m`, `h ≡ ±2 (mod 5)`, `ζ = e(h/m)`, where `ψ₁(ζe^{−t}) = F(1; ζe^{−t})` is
bounded, the moving-`z` function `F(e^{−t}; ζe^{−t})` grows like
`C′(h/m) t^{1/2} e^{π²/(60m²t)}` with `C′(h/m) = (π/(5m))^{1/2} φ^{−1/m} |T′_m(1; ζ)| ≠ 0`
(`n77_e9_m99b`): the proof of Theorem 249 of v237 with the weight `z = 1` and the difference
`F(1; q) − y⁻¹F(e^{−t}; q)`, whose factor `1 − y⁻¹e^{−nt}` vanishes at the saddle
(`N77E9Ga`–`N77E9Gc`), and the constant through Theorem 245 of v234 (`N77E9Gd`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.Z8 MockTheta.Z2 MockTheta.T4 MockTheta.N6 MockTheta.N9
  MockTheta.N11

/-- The modulus form: `|F(e^{−t}; ζe^{−t})| = C′ t^{1/2} e^{π²/(60m²t)} + O(t e^{π²/(60m²t)})`. -/
theorem n77_e9_second {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ - √(π * t / (5 * m)) *
          ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t))| ≤
        C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) := by
  have hm := hodd.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set y : ℝ := zf_wφ ^ ((m : ℝ)⁻¹) with hyd
  have hy0 : 0 < y := Real.rpow_pos_of_pos zf_wφ_pos _
  have hy : y ^ m = zf_wφ := Real.rpow_inv_natCast_pow zf_wφ_pos.le hm.ne'
  obtain ⟨Y, hYd, hY1, hYw⟩ := n9_t249_branch hm (one_pow m) hy
  obtain ⟨C, t₀, ht₀, hb⟩ := n77_e9_first hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw
  have hc := n77_e9_const hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw
  refine ⟨C, t₀, ht₀, fun t ht ht1 ↦ ?_⟩
  have hφ := t4_φ_pos
  set E := Real.exp (π ^ 2 / (60 * m ^ 2 * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : √(2 * π * m ^ 2 * t / (√5 / t4_φ)) = √(2 * π * m ^ 2 / (√5 / t4_φ)) * √t := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e2 : √(π * t / (5 * m)) = √(π / (5 * m)) * √t := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  set K := ‖deriv (fun x ↦ zf_T ζ x m) 1‖
  have hM : ‖(y : ℂ) * ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) * E : ℝ) : ℂ) *
      (zf_g m ζ y / m ^ 2) * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1‖ =
      √(π * t / (5 * m)) * K / t4_φ ^ ((m : ℝ)⁻¹) * E := by
    have e3 : (y : ℂ) * ((√(2 * π * m ^ 2 / (√5 / t4_φ)) * √t * E : ℝ) : ℂ) *
        (zf_g m ζ y / m ^ 2) * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 = ((√t * E : ℝ) : ℂ) *
        ((y : ℂ) * ((√(2 * π * m ^ 2 / (√5 / t4_φ)) : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
          deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1) := by
      push_cast; ring
    rw [e1, e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hc, e2]
    ring
  have := hb t ht ht1
  rw [← hM]
  have h2 := abs_norm_sub_norm_le (Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))))
    (-((y : ℂ) * ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) * E : ℝ) : ℂ) *
      (zf_g m ζ y / m ^ 2) * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1))
  rw [norm_neg, sub_neg_eq_add] at h2
  rw [← hE] at this
  exact h2.trans (by convert this using 3)

/-- **Observation M99 (b)** of v237. Let `m` be odd with `5 ∣ m`, `gcd(h, m) = 1`,
`h ≡ ±2 (mod 5)`, `ζ = e(h/m)`, `y = φ^{−1/m}`. Then
1. `ψ₁(ζe^{−t}) = F(1; ζe^{−t})` is bounded as `t → 0⁺`;
2. a holomorphic branch `y(z)` near `1` with `y(1) = y`, `w(z)² + w(z) = z^{−m}`, `w = y(z)^m`,
   exists, and for every such branch, with `A(z) = A(h/m; z)` along it and `β = √5/φ`:
   `F(e^{−t}; ζe^{−t}) = −y(2πm²t/β)^{1/2} e^{π²/(60m²t)} (𝔤(y)/m²) A′(1) + O(t e^{π²/(60m²t)})`,
   `√5·A′(1) = −yζ·A(h/m; ζ)·T′_m(1; ζ)` and `A′(1) ≠ 0`;
3. `|F(e^{−t}; ζe^{−t})| = C′ t^{1/2} e^{π²/(60m²t)} + O(t e^{π²/(60m²t)})` with
   `C′ = C′(h/m) = (π/(5m))^{1/2} φ^{−1/m} |T′_m(1; ζ)|`;
4. `|F(e^{−t}; ζe^{−t})|/(t^{1/2} e^{π²/(60m²t)}) → C′`, `C′ ≠ 0` (`T′_m(1; ζ) ≠ 0`), and
   `|F(e^{−t}; ζe^{−t})| → ∞`.

Scope: the observation is numerical (ratios measured at `h/m = 2/5, 2/15, 7/15`); here the growth
is proved for every odd `5 ∣ m` and `h ≡ ±2`, with the constant in closed form, the mirror of
Theorem 249 (`φ^{1/m}|S′_{m−1}(1; ζ)|` becomes `φ^{−1/m}|T′_m(1; ζ)|`). The quoted values
`0.612, 1.064, 0.918` are the ratios at `m²t = 0.008`, not the limits (numerically
`C′ = 0.61241, 1.06453, 0.91860`); they are not formalised. `O(·)`: a bound `C·(…)` on `(0, t₀]`.
`F(z; q)` is `V231.Fz`, `A(h/m; z)` is `zf_Wc m ζ z (Y z) 0`, `A(h/m; ζ)` at `z = 1` is
`zf_Wc m ζ 1 y 1`, `𝔤` is `zf_g`, `T_m` is `zf_T`, `′` is `deriv`, `φ^{1/m}` the real power.
[formalises: v237 Observation M99 (b)] -/
theorem n77_e9_m99b {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5m : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    (∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ ≤ C) ∧
    ((∃ Y : ℂ → ℂ, DifferentiableAt ℂ Y 1 ∧ Y 1 = y ∧
        ∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) ∧
      ∀ Y : ℂ → ℂ, DifferentiableAt ℂ Y 1 → Y 1 = y →
        (∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) →
        (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
          ‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) -
            -((y : ℂ) * ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) *
              Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) *
              (zf_g m ζ y / m ^ 2) * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1)‖ ≤
            C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
        √5 * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 =
          -((y : ℂ) * ζ * zf_Wc m ζ 1 y 1 * deriv (fun x ↦ zf_T ζ x m) 1) ∧
        deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 ≠ 0) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ - √(π * t / (5 * m)) *
          ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t))| ≤
        C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
    Tendsto (fun t : ℝ ↦ ‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ /
        (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) (𝓝[>] 0)
      (𝓝 (√(π / (5 * m)) * ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹))) ∧
    √(π / (5 * m)) * ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) ≠ 0 ∧
    Tendsto (fun t : ℝ ↦ ‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop := by
  have hm := hodd.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h5 : m % 5 = 0 := Nat.mod_eq_zero_of_dvd h5m
  have hφ := t4_φ_pos
  have hT : deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 :=
    ((n6_t258_a.{0}).2 hodd h5m hcop hζd).2.1
  have hκ : 0 < √(π / (5 * m)) * ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) := by
    have := norm_pos_iff.2 hT
    positivity
  obtain ⟨C, t₀, ht₀, hb⟩ := n77_e9_second hodd hcop hζd h5 hh
  set κ := √(π / (5 * m)) * ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) with hκd
  have hb' : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ - √t * κ *
        Real.exp (π ^ 2 / (60 * m ^ 2) * t⁻¹)| ≤
      C * (t * Real.exp (π ^ 2 / (60 * m ^ 2) * t⁻¹)) := fun t ht ht1 ↦ by
    have e1 : π ^ 2 / (60 * m ^ 2 * t) = π ^ 2 / (60 * m ^ 2) * t⁻¹ := by
      rw [← div_eq_mul_inv, div_div]
    have e2 : √(π * t / (5 * m)) = √(π / (5 * m)) * √t := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have := hb t ht ht1
    rw [e1, e2] at this
    convert this using 3; rw [hκd]; ring
  refine ⟨?_, ⟨n9_t249_branch hm (one_pow m) hy, fun Y hYd hY1 hYw ↦
    ⟨?_, n77_e9_dA_one hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw,
      n77_e9_dA_ne hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw⟩⟩, ⟨C, t₀, ht₀, hb⟩, ?_, hκ.ne',
    n6_t258_tendsto hκ (by positivity) ht₀ hb'⟩
  · obtain ⟨Cψ, t₁, ht₁, hψ⟩ := (n11_t244_bdd hodd h5m hcop hζd).1 hh
    exact ⟨Cψ, t₁, ht₁, fun t ht ht1 ↦ by rw [← n77_e9_psi1]; exact hψ t ht ht1⟩
  · obtain ⟨C', t₀', ht₀', hb₁⟩ := n77_e9_first hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw
    exact ⟨C', t₀', ht₀', fun t ht ht1 ↦ by rw [sub_neg_eq_add]; exact hb₁ t ht ht1⟩
  · -- the limit of the quotient
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun t : ℝ ↦ |C| * √t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ |C| * √t) (𝓝 0) (𝓝 (|C| * √0)) :=
        (continuous_const.mul Real.continuous_sqrt).tendsto 0
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have hbt := hb' t ht.1 ht.2.le
    have e1 : π ^ 2 / (60 * m ^ 2 * t) = π ^ 2 / (60 * m ^ 2) * t⁻¹ := by
      rw [← div_eq_mul_inv, div_div]
    rw [e1]
    set E := Real.exp (π ^ 2 / (60 * m ^ 2) * t⁻¹) with hE
    set F := ‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ with hF
    have hE0 : 0 < E := Real.exp_pos _
    have hst : 0 < √t := Real.sqrt_pos.2 ht.1
    have hs := Real.mul_self_sqrt ht.1.le
    have e3 : F / (√t * E) - κ = (F - √t * κ * E) / (√t * E) := by
      field_simp
    rw [Real.norm_eq_abs, e3, abs_div, abs_of_pos (by positivity : 0 < √t * E),
      div_le_iff₀ (by positivity)]
    refine hbt.trans ?_
    calc C * (t * E) ≤ |C| * (t * E) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg ht.1.le hE0.le)
      _ = |C| * √t * (√t * E) := by linear_combination (-(|C| * E)) * hs

/-- **Observation M99** (v237), whole: (a) is `N77.n77_f_m99_a`, (b) is `n77_e9_m99b`.

Scope: as the two parts; (a) with the non-vanishing and the valuations for every odd `5 ∣ m` and
the minimality of `2 sin(π/5)` over the 136 fractions; (b) for every odd `5 ∣ m`,
`h ≡ ±2 (mod 5)`, with the constant `C′ = (π/(5m))^{1/2} φ^{−1/m} |T′_m(1; ζ)| ≠ 0` (the
ratios quoted at `m²t = 0.008` are not formalised).
[formalises: v237 Observation M99] -/
theorem n77_e9_m99 :
    (((List.range 9).map fun k ↦ (n77_f_hs (10 * k + 5)).length).sum = 136 ∧
      (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
        ζ = cexp (2 * Real.pi * I * (h / m)) →
        (h % 5 = 1 ∨ h % 5 = 4) → deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0) ∧
      (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → m ≤ 85 → h.Coprime m →
        ζ = cexp (2 * Real.pi * I * (h / m)) → (h % 5 = 1 ∨ h % 5 = 4) →
        2 * Real.sin (Real.pi / 5) ≤ ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ ∧
        (‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ = 2 * Real.sin (Real.pi / 5) ↔ m = 5)) ∧
      (∀ {K : Type*} [Field K] [NumberField K] {m r : ℕ} [IsCyclotomicExtension {m} ℚ K],
        Odd r → ¬ 5 ∣ r → ∀ {ζ : NumberField.RingOfIntegers K}, IsPrimitiveRoot ζ m →
        ∀ (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime],
          (5 : NumberField.RingOfIntegers K) ∈ P →
          (m = 5 * r → emultiplicity P (Ideal.span {T3.t3_dP ζ 1 0 1 m}) = 1) ∧
          (m = 25 * r → emultiplicity P (Ideal.span {T3.t3_dP ζ 1 0 1 m}) = 9))) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m → ζ = cexp (2 * π * I * (h / m)) →
      (h % 5 = 2 ∨ h % 5 = 3) →
      deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 ∧
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ - √(π * t / (5 * m)) *
            ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) *
            Real.exp (π ^ 2 / (60 * m ^ 2 * t))| ≤
          C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
      Tendsto (fun t : ℝ ↦ ‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ /
          (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) (𝓝[>] 0)
        (𝓝 (√(π / (5 * m)) * ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹)))) := by
  obtain ⟨h1, h2, h3, -⟩ := n77_f_m99_a.{0}
  refine ⟨⟨h1, h2, h3, n77_f_m99_a.2.2.2⟩, fun {m h ζ} hodd h5m hcop hζd hh ↦ ?_⟩
  have hm := hodd.pos
  set y : ℝ := zf_wφ ^ ((m : ℝ)⁻¹)
  have hy0 : 0 < y := Real.rpow_pos_of_pos zf_wφ_pos _
  have hy : y ^ m = zf_wφ := Real.rpow_inv_natCast_pow zf_wφ_pos.le hm.ne'
  obtain ⟨-, -, h3b, h4b, -, -⟩ := n77_e9_m99b hodd h5m hcop hζd hh hy0 hy
  exact ⟨((n6_t258_a.{0}).2 hodd h5m hcop hζd).2.1, h3b, h4b⟩

end MockTheta.N77
