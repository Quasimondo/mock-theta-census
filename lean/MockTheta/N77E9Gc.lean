module

public import MockTheta.N77E9Gb
public import MockTheta.N11Radial
import Mathlib.Tactic

/-!
# The mirror function `F(e^{−t}; ζe^{−t})` at `5 ∣ m`, `h ≡ ±2 (mod 5)`: the first display

The analogue of `N9T249d` at the weight `z = 1`. With `G₁ = n77_e9_G m ζ 1 y t`,
`F(1; q) − y⁻¹F(e^{−t}; q) = ∫ G₁ + O(1)` (`n77_e9_D_main`), and `F(1; q) = ψ₁(q)` is bounded
on the radius at these roots (Theorem 244 of v233, `N11.n11_t244_bdd`). The window constant is
`κ = A₀′(X*)/(mβ) + B₁/m² = (𝔤(y)/m²)·A′(1)`, `A(z) = A(h/m; z)` along a branch `y(z)` with
`y(1) = y` (`n77_e9_kappa`), because `A(h/m; 1) = 0` (Corollary 99 (c) of v234) and
`y′(1) = −y/β`. Hence `F(e^{−t}; q) = −y(2πm²t/β)^{1/2}e^{π²/(60m²t)}(𝔤(y)/m²)A′(1) +
O(t e^{π²/(60m²t)})` (`n77_e9_first`). Differentiating the first row of Theorem 245 (b) of v234,
`(1 + w − S_m(1/z))W₀ = T_m(1/z)·zyζ·W₁`, at `z = 1` gives
`√5·A′(1) = −yζ·W₁·T′_m(1; ζ)` (`n77_e9_dA_one`), so `A′(1) ≠ 0` by `T′_m(1; ζ) ≠ 0`
(Theorem 258 (a) of v241) and `W₁ = A(h/m; ζ) ≠ 0` (Corollary 99 (c)).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.Z2 MockTheta.T4
  MockTheta.N6 MockTheta.N9 MockTheta.N11 QSeries.Analytic

/-- `z₀·dw/dz = −m/√5` at `z₀`, `z₀^m = 1`, for a branch `w(z) = Y(z)^m`, `w(z₀) = 1/φ`. -/
lemma n77_e9_dw {m : ℕ} (hm : 0 < m) {z₀ : ℂ} (hz0 : z₀ ^ m = 1) {Y : ℂ → ℂ}
    (hYd : DifferentiableAt ℂ Y z₀) (hYz : Y z₀ ^ m = zf_wφ)
    (hYw : ∀ᶠ z in 𝓝 z₀, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    z₀ * deriv (fun z ↦ Y z ^ m) z₀ = -(m / √5) := by
  have hζ0 : z₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hz0; exact zero_ne_one hz0
  have hW : HasDerivAt (fun z ↦ Y z ^ m) (deriv (fun z ↦ Y z ^ m) z₀) z₀ :=
    (hYd.pow m).hasDerivAt
  have hL := (hW.pow 2).add hW
  have hR := ((hasDerivAt_pow m z₀).inv (pow_ne_zero m hζ0)).congr_of_eventuallyEq hYw
  have e := hL.unique hR
  rw [hYz, hz0] at e
  have hk : z₀ ^ (m - 1) * z₀ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hz0]
  have h5 : (1 : ℂ) + 2 * zf_wφ = √5 := by rw [zf_wφ]; push_cast; ring
  have hs5 := t4_sqrt5_ne
  rw [← neg_div, eq_div_iff hs5]
  simp only [Nat.cast_ofNat, pow_one, one_pow, div_one, show 2 - 1 = 1 from rfl] at e
  rw [← h5]
  linear_combination z₀ * e - (m : ℂ) * hk

/-- `(z₀/y)·dy/dz = −1/β` at `z₀`, `z₀^m = 1`. -/
lemma n77_e9_dY {m : ℕ} (hm : 0 < m) {z₀ : ℂ} (hz0 : z₀ ^ m = 1) {y : ℝ}
    (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y z₀) (hYz : Y z₀ = y)
    (hYw : ∀ᶠ z in 𝓝 z₀, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    z₀ * deriv Y z₀ = -(y : ℂ) / z8_beta := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hw0 : (zf_wφ : ℂ) ≠ 0 := by exact_mod_cast zf_wφ_pos.ne'
  have hdw := n77_e9_dw hm hz0 hYd (by rw [hYz, hyc]) hYw
  have hpow : deriv (fun z ↦ Y z ^ m) z₀ = m * Y z₀ ^ (m - 1) * deriv Y z₀ :=
    (hYd.hasDerivAt.pow m).deriv
  rw [hpow, hYz] at hdw
  have hy1 : (y : ℂ) ^ (m - 1) * y = zf_wφ := by
    rw [← pow_succ, Nat.sub_add_cancel hm, hyc]
  have hs5 := t4_sqrt5_ne
  have hdw' : ((√5 : ℝ) : ℂ) * (z₀ * (m * (y : ℂ) ^ (m - 1) * deriv Y z₀)) = -m := by
    rw [hdw]; field_simp
  have hβc : (z8_beta : ℂ) = ((√5 : ℝ) : ℂ) * zf_wφ := by
    rw [n9_t249_beta, t4_wφ_eq]; push_cast; rw [div_eq_mul_inv]
  rw [hβc, eq_div_iff (mul_ne_zero hs5 hw0)]
  have h0 : (m : ℂ) * (z₀ * deriv Y z₀ * (((√5 : ℝ) : ℂ) * zf_wφ) + y) = 0 := by
    linear_combination (y : ℂ) * hdw' - (m * z₀ * deriv Y z₀ * ((√5 : ℝ) : ℂ)) * hy1
  have := (mul_eq_zero.1 h0).resolve_left hmc
  linear_combination this

/-- `∂_y A(z, y) = Σ_r z^r c_r′(y)`. -/
def n77_e9_dP (m : ℕ) (ζ z y : ℂ) : ℂ :=
  ∑ r ∈ range m, z ^ r * deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) y

/-- `z ∂_z A(z, y)`: `Σ_r r z^r c_r(y)`. -/
def n77_e9_D (m : ℕ) (ζ z y : ℂ) : ℂ := ∑ r ∈ range m, (r : ℂ) * (z ^ r * zf_cc ζ 1 y r)

/-- `A₀′(X*) = −(y/m)·𝔤(y)·∂_y A(z, y)` when `A(z, y) = 0`. -/
lemma n77_e9_deriv_A0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ)
    (hW : ∑ r ∈ range m, z ^ r * zf_cc ζ 1 (y : ℂ) r = 0) :
    deriv (n77_e9_A0 m ζ z) 0 = zf_g m ζ y * (-(y : ℂ) / m) * n77_e9_dP m ζ z y := by
  have hm := hodd.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hye := z8_y_eq hm hy0 hy
  have hyc : cexp (-((z8_Xs : ℂ) + 0) / m) = y := by
    rw [hye, ofReal_exp]; congr 1; push_cast; ring
  have hev : n77_e9_A0 m ζ z =ᶠ[𝓝 0] fun v ↦ z8_a m ζ 0 (z8_Xs + v) *
      ∑ r ∈ range m, z ^ r * zf_cc ζ 1 (cexp (-((z8_Xs : ℂ) + v) / m)) r := by
    filter_upwards [n9_isOpen_S.mem_nhds n9_zero_mem_S] with v hv
    rw [n77_e9_A0, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [n9_t249_a_eq hm hζ1 (Finset.mem_range.1 hr).le hv]; ring
  have hE : HasDerivAt (fun v : ℂ ↦ cexp (-((z8_Xs : ℂ) + v) / m)) ((y : ℂ) * (-1 / m)) 0 := by
    have h1 : HasDerivAt (fun v : ℂ ↦ -((z8_Xs : ℂ) + v) / m) (-1 / m) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_add (z8_Xs : ℂ)).neg).div_const (m : ℂ)
    have := h1.cexp
    rwa [hyc] at this
  have hS : HasDerivAt (fun v : ℂ ↦ ∑ r ∈ range m,
      z ^ r * zf_cc ζ 1 (cexp (-((z8_Xs : ℂ) + v) / m)) r)
      (∑ r ∈ range m, z ^ r * (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) y * ((y : ℂ) * (-1 / m))))
      0 := by
    refine HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.const_mul _ ?_
    have h2 : HasDerivAt (fun Y : ℂ ↦ zf_cc ζ 1 Y r) (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) y)
        (cexp (-((z8_Xs : ℂ) + 0) / m)) := by
      rw [hyc]; exact (n9_t249_cc_diff ζ r y).hasDerivAt
    exact h2.comp 0 hE
  have ha := ((n9_diffOn_a hm hζ1 0).differentiableAt
    (n9_isOpen_S.mem_nhds n9_zero_mem_S)).hasDerivAt
  have hd := ha.fun_mul hS
  rw [hev.deriv_eq, hd.deriv, hyc, hW, mul_zero, zero_add, add_zero,
    z8_a_Xs hodd hζ hy0 hy hm, n77_e9_dP, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [zf_cc]
  ring

/-- `z₀·d/dz A(z, y(z))` at `z₀`. -/
lemma n77_e9_deriv_W {m : ℕ} {ζ z₀ : ℂ} {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y z₀) :
    z₀ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) z₀ =
      n77_e9_D m ζ z₀ (Y z₀) + z₀ * deriv Y z₀ * n77_e9_dP m ζ z₀ (Y z₀) := by
  have hfun : (fun z ↦ zf_Wc m ζ z (Y z) 0) =
      fun z ↦ ∑ r ∈ range m, z ^ r * zf_cc ζ 1 (Y z) r := by
    funext z
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one]
    exact sum_congr rfl fun r _ ↦ t4_cc_z ζ z (Y z) r
  have hd : HasDerivAt (fun z ↦ ∑ r ∈ range m, z ^ r * zf_cc ζ 1 (Y z) r)
      (∑ r ∈ range m, ((r : ℂ) * z₀ ^ (r - 1) * zf_cc ζ 1 (Y z₀) r +
        z₀ ^ r * (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) (Y z₀) * deriv Y z₀))) z₀ := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have h2 : HasDerivAt (fun z ↦ zf_cc ζ 1 (Y z) r)
        (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) (Y z₀) * deriv Y z₀) z₀ :=
      ((n9_t249_cc_diff ζ r (Y z₀)).hasDerivAt).comp z₀ hYd.hasDerivAt
    exact (hasDerivAt_pow r z₀).fun_mul h2
  rw [hfun, hd.deriv, n77_e9_D, n77_e9_dP, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases r with _ | r
  · simp; ring
  · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

/-- **The constant at `z = 1`.** For `5 ∣ m`, `h ≡ ±2 (mod 5)`: `A₀(X*) = 0` and
`κ = (𝔤(y)/m²)·A′(1)`. -/
theorem n77_e9_kappa {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y 1)
    (hY1 : Y 1 = y) (hYw : ∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    n77_e9_A0 m ζ 1 0 = 0 ∧
      deriv (n77_e9_A0 m ζ 1) 0 / (m * z8_beta) + n77_e9_B m ζ 1 0 / (m : ℂ) ^ 2 =
        zf_g m ζ y / m ^ 2 * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hβc : (z8_beta : ℂ) ≠ 0 := by exact_mod_cast z8_beta_pos.ne'
  have hW : ∑ r ∈ range m, (1 : ℂ) ^ r * zf_cc ζ 1 (y : ℂ) r = 0 := by
    have h0 := (zf_cor99_c1 hodd hcop hζd hy0 hy).2 ⟨h5, hh⟩
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one] at h0
    rw [← h0]
    exact sum_congr rfl fun r _ ↦ by rw [one_pow, one_mul]
  have hA : n77_e9_A0 m ζ 1 0 = 0 := by
    have h0 : n77_e9_A0 m ζ 1 0 =
        zf_g m ζ y * ∑ r ∈ range m, (1 : ℂ) ^ r * zf_cc ζ 1 (y : ℂ) r := by
      rw [n77_e9_A0, mul_sum]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [add_zero, z8_a_Xs hodd hζ hy0 hy (Finset.mem_range.1 hr)]; ring
    rw [h0, hW, mul_zero]
  have hB : n77_e9_B m ζ 1 0 = zf_g m ζ y * n77_e9_D m ζ 1 y := by
    rw [n77_e9_B, n77_e9_D, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [add_zero, z8_a_Xs hodd hζ hy0 hy (Finset.mem_range.1 hr)]; ring
  refine ⟨hA, ?_⟩
  have hdY := n77_e9_dY hm (one_pow m) hy hYd hY1 hYw
  have hW1 := n77_e9_deriv_W (m := m) (ζ := ζ) hYd
  rw [one_mul, hY1, hdY] at hW1
  rw [n77_e9_deriv_A0 hodd hζ 1 hy0 hy hW, hW1, hB]
  field_simp
  ring

lemma n77_e9_intG {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) (z : ℂ) (y : ℝ) {t : ℝ} (ht : 0 < t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ n77_e9_G m ζ z y t x) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have hx0 : 0 ≤ x := (le_min ha hb).trans hx.1
  have hmem : (x : ℂ) ∈ z8_Om m := by
    change -(1 / (2 * (m : ℝ))) < (x : ℂ).re
    rw [ofReal_re]
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  exact (ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ))
    ((n77_e9_differentiableOn_G hm hζ z y ht).differentiableAt
    ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt (by fun_prop)).continuousWithinAt

/-- The integral over `[1/2, J + 1/2]`: the window and the two side integrals. -/
theorem n77_e9_int {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz1 : ‖z‖ = 1) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) (hA : n77_e9_A0 m ζ z 0 = 0) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖(∫ x in (1 / 2 : ℝ)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2 : ℝ), n77_e9_G m ζ z y t x) -
        ((√(2 * π * ((m : ℝ) ^ 2 * t) / z8_beta) *
          Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          (deriv (n77_e9_A0 m ζ z) 0 / (m * z8_beta) + n77_e9_B m ζ z 0 / (m : ℂ) ^ 2)‖ ≤
        C * ((m : ℝ) ^ 2 * t * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t))) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hXs := z8_Xs_bounds
  obtain ⟨δ, C₂, t₂, hδ, hδ5, ht₂, hWin⟩ := n77_e9_window hodd hζ hz1 hy0 hy hA
  obtain ⟨K, t₃, hK, ht₃, hHB⟩ := n77_e9_HB_G hodd hζ hz1 hy0
  set S := 144 * K / δ ^ 4 with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨2 * S + |C₂|, min t₂ (min t₃ (2 / (5 * (m : ℝ) ^ 2))), by positivity,
    lt_min ht₂ (lt_min ht₃ (by positivity)), fun t ht htt ↦ ?_⟩
  have ht2 : t ≤ t₂ := htt.trans (min_le_left _ _)
  have ht3 : t ≤ t₃ := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht5 : t ≤ 2 / (5 * (m : ℝ) ^ 2) :=
    htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  have hT5 : T ≤ 2 / 5 := by
    rw [le_div_iff₀ (by positivity)] at ht5
    rw [hTd]; linarith
  set E := Real.exp (π ^ 2 / 60 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set J : ℕ := ⌈7 / T⌉₊ with hJ
  set L := (z8_Xs - δ) / T with hL
  set R := (z8_Xs + δ) / T with hR
  have hTL : T * L = z8_Xs - δ := by rw [hL]; field_simp
  have hTR : T * R = z8_Xs + δ := by rw [hR]; field_simp
  have hL1 : 1 / 2 ≤ L := by
    rw [hL, le_div_iff₀ hT0]; linarith
  have hLR : L ≤ R := by
    rw [hL, hR]; gcongr; linarith
  have hJ1 : 7 / T ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 7 / T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRJ : R ≤ J + 1 / 2 := by
    have : R ≤ 7 / T := by rw [hR]; gcongr; linarith
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hR0 : 0 ≤ R := hL0.trans hLR
  have hJ0 : (0 : ℝ) ≤ J + 1 / 2 := by positivity
  have hI : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun x : ℝ ↦ n77_e9_G m ζ z y t x) volume a b :=
    fun ha hb ↦ n77_e9_intG hm hζ.pow_eq_one z y ht ha hb
  have hb := hHB t ht ht3
  have hs1 : ‖∫ x in (1 / 2 : ℝ)..L, n77_e9_G m ζ z y t x‖ ≤ S * (T * E) := by
    refine n9_t249_side hb hT0 hK hδ hL1 (by norm_num) ?_ fun x _ hx ↦ ?_
    · have : L ≤ 9 / T := by rw [hL]; gcongr; linarith
      linarith
    · have : T * x ≤ z8_Xs - δ := by rw [← hTL]; gcongr
      exact le_abs.2 (Or.inr (by linarith))
  have hs2 : ‖∫ x in R..(J + 1 / 2 : ℝ), n77_e9_G m ζ z y t x‖ ≤ S * (T * E) := by
    refine n9_t249_side hb hT0 hK hδ hRJ hR0 ?_ fun x hx _ ↦ ?_
    · have h1 : (3 / 2 : ℝ) ≤ 2 / T := by rw [le_div_iff₀ hT0]; linarith
      have h2 : 7 / T + 2 / T = 9 / T := by ring
      linarith
    · have : z8_Xs + δ ≤ T * x := by rw [← hTR]; gcongr
      exact le_abs.2 (Or.inl (by linarith))
  have hw := hWin t ht ht2
  rw [← hTd, ← hL, ← hR, ← hE] at hw
  have hsplit : ∫ x in (1 / 2 : ℝ)..(J + 1 / 2 : ℝ), n77_e9_G m ζ z y t x =
      (∫ x in (1 / 2 : ℝ)..L, n77_e9_G m ζ z y t x) + (∫ x in L..R, n77_e9_G m ζ z y t x) +
        ∫ x in R..(J + 1 / 2 : ℝ), n77_e9_G m ζ z y t x := by
    rw [integral_add_adjacent_intervals (hI (by norm_num) hL0) (hI hL0 hR0),
      integral_add_adjacent_intervals (hI (by norm_num) hR0) (hI hR0 hJ0)]
  rw [hsplit]
  set M := ((√(2 * π * T / z8_beta) * E : ℝ) : ℂ) *
    (deriv (n77_e9_A0 m ζ z) 0 / (m * z8_beta) + n77_e9_B m ζ z 0 / (m : ℂ) ^ 2) with hM
  set I₁ := ∫ x in (1 / 2 : ℝ)..L, n77_e9_G m ζ z y t x
  set I₂ := ∫ x in L..R, n77_e9_G m ζ z y t x
  set I₃ := ∫ x in R..(J + 1 / 2 : ℝ), n77_e9_G m ζ z y t x
  have hdec : I₁ + I₂ + I₃ - M = I₁ + (I₂ - M) + I₃ := by ring
  rw [hdec]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hs1 hw)) hs2).trans ?_)
  have hC₂ : C₂ * (T * E) ≤ |C₂| * (T * E) := by gcongr; exact le_abs_self _
  linarith


/-- `ψ₁(q) = F(1; q)`. -/
lemma n77_e9_psi1 (q : ℂ) : n6_c101_psi1 q = Fz 1 q := by
  rw [n6_c101_psi1, Fz]
  refine tsum_congr fun n ↦ ?_
  have h1 : qPochhammer (-q) q n = pochN q n := by
    unfold qPochhammer pochN
    refine prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  rw [h1, one_pow, one_mul]

/-- **The mirror function, first display.** For odd `m`, `5 ∣ m`, `gcd(h, m) = 1`,
`h ≡ ±2 (mod 5)`, `ζ = e(h/m)`, `y = φ^{−1/m}` and any branch `y(z)` near `1` with `y(1) = y`:
`F(e^{−t}; ζe^{−t}) = −y(2πm²t/β)^{1/2}e^{π²/(60m²t)}(𝔤(y)/m²)A′(1) + O(t e^{π²/(60m²t)})`. -/
theorem n77_e9_first {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y 1)
    (hY1 : Y 1 = y) (hYw : ∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) +
        (y : ℂ) * ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) *
          (zf_g m ζ y / m ^ 2) * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1‖ ≤
        C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
  obtain ⟨hA, hκ⟩ := n77_e9_kappa hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw
  obtain ⟨C₁, t₁, ht₁, hD⟩ := n77_e9_D_main hodd hζ (one_pow m) h1n hy0
  obtain ⟨C₂, t₂, hC₂, ht₂, hInt⟩ := n77_e9_int hodd hζ h1n hy0 hy hA
  obtain ⟨Cψ, t₄, ht₄, hψb⟩ :=
    (n11_t244_bdd hodd (Nat.dvd_of_mod_eq_zero h5) hcop hζd).1 hh
  refine ⟨(m : ℝ) ^ 2 * (y * (7 * (|C₁| + |Cψ|) + C₂)),
    min (min t₁ t₂) (min t₄ (1 / (m : ℝ) ^ 2)),
    lt_min (lt_min ht₁ ht₂) (lt_min ht₄ (by positivity)), fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht4 : t ≤ t₄ := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht5 : t ≤ 1 / (m : ℝ) ^ 2 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht5
    rw [hTd]; linarith
  set E := Real.exp (π ^ 2 / 60 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hTE : 1 ≤ 7 * (T * E) := by
    have h1 := Real.add_one_le_exp (π ^ 2 / 60 / T)
    have h2 : T * (π ^ 2 / 60 / T) = π ^ 2 / 60 := by field_simp
    have h3 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4 : T * (π ^ 2 / 60 / T + 1) ≤ T * E := by gcongr
    nlinarith
  have hFq : ‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ ≤ |Cψ| := by
    rw [← n77_e9_psi1]; exact (hψb t ht ht4).trans (le_abs_self _)
  have hd := hD t ht ht1
  have hi := hInt t ht ht2
  rw [← hTd] at hd hi
  rw [← hE] at hi
  rw [one_mul] at hd
  set q := ζ * cexp (-(t : ℂ)) with hq
  have e1 : 2 * π * (m : ℝ) ^ 2 * t / (√5 / t4_φ) = 2 * π * T / z8_beta := by
    rw [n9_t249_beta, hTd]; ring
  have e2 : π ^ 2 / (60 * (m : ℝ) ^ 2 * t) = π ^ 2 / 60 / T := by
    rw [hTd, div_div, mul_assoc]
  rw [e1, e2, ← hE, mul_assoc, mul_assoc, ← hκ]
  set M := ((√(2 * π * T / z8_beta) * E : ℝ) : ℂ) *
    (deriv (n77_e9_A0 m ζ 1) 0 / (m * z8_beta) + n77_e9_B m ζ 1 0 / (m : ℂ) ^ 2) with hM
  set I₀ := ∫ x in (1 / 2 : ℝ)..(⌈7 / T⌉₊ + 1 / 2 : ℝ), n77_e9_G m ζ 1 y t x
  set F₁ := Fz (cexp (-(t : ℂ))) q
  have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hdec : F₁ + (y : ℂ) * M = (y : ℂ) * (Fz 1 q -
      (Fz 1 q - (y : ℂ)⁻¹ * F₁ - I₀) - (I₀ - M)) := by
    field_simp; ring
  rw [hdec, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
  have h3 : ‖Fz 1 q - (Fz 1 q - (y : ℂ)⁻¹ * F₁ - I₀) - (I₀ - M)‖ ≤
      |Cψ| + |C₁| + C₂ * (T * E) := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hFq (hd.trans (le_abs_self _)))) hi)
  have hTE0 : 0 ≤ T * E := by positivity
  have hpos : 0 ≤ |C₁| + |Cψ| := by positivity
  have htE : (m : ℝ) ^ 2 * (y * (7 * (|C₁| + |Cψ|) + C₂)) * (t * E) =
      y * ((7 * (|C₁| + |Cψ|) + C₂) * (T * E)) := by
    rw [hTd]; ring
  rw [htE]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) hy0.le
  nlinarith [mul_le_mul_of_nonneg_left hTE hpos]

/-- **`A′(1)` through `T′_m(1; ζ)`.** For `5 ∣ m`, `h ≡ ±2 (mod 5)`, along a branch `y(z)` near `1`
with `y(1) = y`: `√5·A′(1) = −y ζ W₁ T′_m(1; ζ)`, `W₁ = A(h/m; ζ) = zf_Wc m ζ 1 y 1`. -/
theorem n77_e9_dA_one {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y 1)
    (hY1 : Y 1 = y) (hYw : ∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    √5 * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 =
      -((y : ℂ) * ζ * zf_Wc m ζ 1 y 1 * deriv (fun x ↦ zf_T ζ x m) 1) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hW0 : zf_Wc m ζ 1 y 0 = 0 := (zf_cor99_c1 hodd hcop hζd hy0 hy).2 ⟨h5, hh⟩
  obtain ⟨hT1, hS1⟩ := ((theorem245 hζ hodd (zf_wφ_eq m) one_ne_zero hyc).2.2.1
    zf_two_w_ne).1.1 hW0
  rw [inv_one] at hT1 hS1
  -- the derivatives of the pieces
  have hYm : HasDerivAt (fun z ↦ Y z ^ m) (deriv (fun z ↦ Y z ^ m) 1) 1 :=
    (hYd.pow m).hasDerivAt
  have hS : HasDerivAt (fun z ↦ zf_S ζ z⁻¹ m) (t4_dP ζ 1 0 1 (m + 1) * (-((1 : ℂ) ^ 2)⁻¹)) 1 := by
    have := (t4_hasDerivAt_P ζ 0 1 (1 : ℂ)⁻¹ (m + 1)).comp (1 : ℂ) (hasDerivAt_inv one_ne_zero)
    rw [inv_one] at this
    exact this
  have hT : HasDerivAt (fun z ↦ zf_T ζ z⁻¹ m) (t4_dP ζ 1 1 0 (m + 1) * (-((1 : ℂ) ^ 2)⁻¹)) 1 := by
    have := (t4_hasDerivAt_P ζ 1 0 (1 : ℂ)⁻¹ (m + 1)).comp (1 : ℂ) (hasDerivAt_inv one_ne_zero)
    rw [inv_one] at this
    exact this
  have hA := (t4_Wc_diff m ζ hYd 0).hasDerivAt
  have hB := (((differentiableAt_id.mul hYd).mul_const ζ).mul
    (t4_Wc_diff m ζ hYd 1)).hasDerivAt
  have hf := ((((hasDerivAt_const (1 : ℂ) (1 : ℂ)).add hYm).sub hS).mul hA).sub (hT.mul hB)
  have hev : (fun z ↦ (1 + Y z ^ m - zf_S ζ z⁻¹ m) * zf_Wc m ζ z (Y z) 0 -
      zf_T ζ z⁻¹ m * (id z * Y z * ζ * zf_Wc m ζ z (Y z) 1)) =ᶠ[𝓝 1] fun _ ↦ 0 := by
    filter_upwards [hYw, eventually_ne_nhds one_ne_zero] with z hw hz
    have hb := (theorem245 hζ hodd hw hz rfl).2.1.2.2.2.1
    rw [zf_V0, zf_V1] at hb
    simp only [id]
    linear_combination -hb
  have e := hf.unique ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id, hY1, hW0, hT1, hS1, inv_one, mul_zero,
    zero_mul, add_zero, zero_add, one_pow, one_mul] at e
  rw [← t4_deriv_T] at e
  have h5' : (1 : ℂ) + 2 * zf_wφ = √5 := by rw [zf_wφ]; push_cast; ring
  rw [hyc] at e
  rw [← h5']
  linear_combination e

/-- `A′(1) ≠ 0` for `5 ∣ m`, `h ≡ ±2 (mod 5)`: `T′_m(1; ζ) ≠ 0` (Theorem 258 (a) of v241) and
`A(h/m; ζ) ≠ 0` (Corollary 99 (c) of v234). -/
theorem n77_e9_dA_ne {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y 1)
    (hY1 : Y 1 = y) (hYw : ∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 ≠ 0 := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  intro h0
  have e := n77_e9_dA_one hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw
  rw [h0, mul_zero, zero_eq_neg] at e
  have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hW1 : zf_Wc m ζ 1 y 1 ≠ 0 := fun e1 ↦ by
    have := ((zf_cor99_c2 hodd hcop hζd hy).1 e1).2; omega
  have hT := (((n6_t258_a.{0}).2 hodd (Nat.dvd_of_mod_eq_zero h5) hcop hζd).2.1)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0' hζ0) hW1) hT e

end MockTheta.N77
