module

public import MockTheta.N9T249c
public import MockTheta.T4237
public import MockTheta.N6T258
public import MockTheta.N6C101
import Mathlib.Tactic

/-!
# v237 Theorem 249: identification of the constant and the theorem

`κ = A₀′(X*)/(mβ) + B₁/m²` of `n9_window` equals `(𝔤(y)/m²)(z·dA/dz)|_{z=ζ}`
(`n9_t249_kappa`): `𝔞_r(X) = 𝔞₀(X) c_r(e^{−X/m})` (`n9_t249_a_eq`), so
`A₀(X) = 𝔞₀(X)·A(ζ, e^{−X/m})`, and `(z/y)·dy/dz = −1/β` at `z = ζ` (`n9_t249_dY`). The side
integrals are `O(T e^{π²/(60T)})` (`n9_t249_side`), `F(q; q) = q⁻¹ψ₀(q)` (`n9_t249_psi0`), and a
holomorphic branch `y(z)` exists (`n9_t249_branch`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N9

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.Z2 MockTheta.T4
  MockTheta.N6 QSeries.Analytic

/-- `𝔞_r(X) = 𝔞₀(X)·c_r(e^{−X/m})` for `Re X > 0`. -/
lemma n9_t249_a_eq {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) {r : ℕ} (hr : r ≤ m) {X : ℂ}
    (hX : 0 < X.re) : z8_a m ζ r X = z8_a m ζ 0 X * zf_cc ζ 1 (cexp (-X / m)) r := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : ∀ k, cexp (z8_l m ζ k X) = 1 + ζ ^ k * cexp (-X / m) := fun k ↦ by
    rw [z8_l, Complex.exp_log]
    intro h0
    have h1 : ‖ζ ^ k * cexp (-X / m)‖ < 1 := by
      rw [norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
      have : (-X / m).re = -(X.re / m) := by
        rw [neg_div, neg_re, div_natCast_re]
      rw [this]
      have : 0 < X.re / m := by positivity
      linarith
    have h2 : ζ ^ k * cexp (-X / m) = -1 := by linear_combination h0
    rw [h2, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  have hB : z8_B m ζ r X = z8_B m ζ 0 X + (r : ℂ) * (-X / m) +
      ∑ ρ ∈ range r, z8_l m ζ (ρ + 1) X := by
    have key : ∀ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) * z8_l m ζ (ρ + 1) X =
        ((z8_th m 0 (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) * z8_l m ζ (ρ + 1) X +
          (if ρ < r then z8_l m ζ (ρ + 1) X else 0) := fun ρ _ ↦ by
      have h0 : ¬ (ρ + 1 ≤ 0) := by omega
      by_cases h : ρ < r
      · have h' : ρ + 1 ≤ r := h
        simp only [z8_th, z8_eps, h, h', h0, ite_true, ite_false]
        push_cast; field_simp; ring
      · have h' : ¬ (ρ + 1 ≤ r) := by omega
        simp only [z8_th, z8_eps, h, h', h0, ite_false, add_zero]
    have hfil : ∑ ρ ∈ range m, (if ρ < r then z8_l m ζ (ρ + 1) X else 0) =
        ∑ ρ ∈ range r, z8_l m ζ (ρ + 1) X := by
      rw [← Finset.sum_filter]
      congr 1; ext ρ; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [z8_B, z8_B, sum_congr rfl key, sum_add_distrib, hfil]
    push_cast
    field_simp
    ring
  rw [z8_a, z8_a, hB, Complex.exp_add, Complex.exp_add, Complex.exp_sum, z8_cc_eq,
    ← Complex.exp_nat_mul]
  simp only [hl]
  simp only [zero_mul, Nat.zero_div, pow_zero, one_mul]
  ring

lemma n9_t249_cc_diff (ζ : ℂ) (r : ℕ) : Differentiable ℂ (fun Y : ℂ ↦ zf_cc ζ 1 Y r) := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih => simp only [zf_cc]; exact ih.mul (by fun_prop)

/-- `∂_y A(ζ, y) = Σ_r ζ^r c_r′(y)`. -/
def n9_t249_dP (m : ℕ) (ζ y : ℂ) : ℂ :=
  ∑ r ∈ range m, ζ ^ r * deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) y

/-- `z ∂_z A(z, y)` at `z = ζ`: `Σ_r r ζ^r c_r(y)`. -/
def n9_t249_D (m : ℕ) (ζ y : ℂ) : ℂ := ∑ r ∈ range m, (r : ℂ) * (ζ ^ r * zf_cc ζ 1 y r)

/-- `A₀′(X*) = −(y/m)·𝔤(y)·∂_y A(ζ, y)` when `A(ζ, y) = 0`. -/
lemma n9_t249_deriv_A0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ)
    (hW : ∑ r ∈ range m, ζ ^ r * zf_cc ζ 1 (y : ℂ) r = 0) :
    deriv (n9_A0 m ζ) 0 = zf_g m ζ y * (-(y : ℂ) / m) * n9_t249_dP m ζ y := by
  have hm := hodd.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hye := z8_y_eq hm hy0 hy
  have hyc : cexp (-((z8_Xs : ℂ) + 0) / m) = y := by
    rw [hye, ofReal_exp]; congr 1; push_cast; ring
  have hev : n9_A0 m ζ =ᶠ[𝓝 0] fun v ↦ z8_a m ζ 0 (z8_Xs + v) *
      ∑ r ∈ range m, ζ ^ r * zf_cc ζ 1 (cexp (-((z8_Xs : ℂ) + v) / m)) r := by
    filter_upwards [n9_isOpen_S.mem_nhds n9_zero_mem_S] with v hv
    rw [n9_A0, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [n9_t249_a_eq hm hζ1 (Finset.mem_range.1 hr).le hv]; ring
  have hE : HasDerivAt (fun v : ℂ ↦ cexp (-((z8_Xs : ℂ) + v) / m)) ((y : ℂ) * (-1 / m)) 0 := by
    have h1 : HasDerivAt (fun v : ℂ ↦ -((z8_Xs : ℂ) + v) / m) (-1 / m) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_add (z8_Xs : ℂ)).neg).div_const (m : ℂ)
    have := h1.cexp
    rwa [hyc] at this
  have hS : HasDerivAt (fun v : ℂ ↦ ∑ r ∈ range m,
      ζ ^ r * zf_cc ζ 1 (cexp (-((z8_Xs : ℂ) + v) / m)) r)
      (∑ r ∈ range m, ζ ^ r * (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) y * ((y : ℂ) * (-1 / m))))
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
    z8_a_Xs hodd hζ hy0 hy hm, n9_t249_dP, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [zf_cc]
  ring

/-- `z·d/dz A(z, y(z))` at `z = ζ`. -/
lemma n9_t249_deriv_W {m : ℕ} {ζ : ℂ} {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y ζ) :
    ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ =
      n9_t249_D m ζ (Y ζ) + ζ * deriv Y ζ * n9_t249_dP m ζ (Y ζ) := by
  have hfun : (fun z ↦ zf_Wc m ζ z (Y z) 0) =
      fun z ↦ ∑ r ∈ range m, z ^ r * zf_cc ζ 1 (Y z) r := by
    funext z
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one]
    exact sum_congr rfl fun r _ ↦ t4_cc_z ζ z (Y z) r
  have hd : HasDerivAt (fun z ↦ ∑ r ∈ range m, z ^ r * zf_cc ζ 1 (Y z) r)
      (∑ r ∈ range m, ((r : ℂ) * ζ ^ (r - 1) * zf_cc ζ 1 (Y ζ) r +
        ζ ^ r * (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) (Y ζ) * deriv Y ζ))) ζ := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have h2 : HasDerivAt (fun z ↦ zf_cc ζ 1 (Y z) r)
        (deriv (fun Y : ℂ ↦ zf_cc ζ 1 Y r) (Y ζ) * deriv Y ζ) ζ :=
      ((n9_t249_cc_diff ζ r (Y ζ)).hasDerivAt).comp ζ hYd.hasDerivAt
    exact (hasDerivAt_pow r ζ).fun_mul h2
  rw [hfun, hd.deriv, n9_t249_D, n9_t249_dP, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases r with _ | r
  · simp; ring
  · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

lemma n9_t249_beta : z8_beta = √5 / t4_φ := by
  rw [z8_beta, zf_wφ, t4_φ]; congr 1 <;> ring

/-- `(z/y)·dy/dz = −1/β` at `z = ζ`. -/
lemma n9_t249_dY {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y ζ) (hYζ : Y ζ = y)
    (hYw : ∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    ζ * deriv Y ζ = -(y : ℂ) / z8_beta := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hw0 : (zf_wφ : ℂ) ≠ 0 := by exact_mod_cast zf_wφ_pos.ne'
  have hdw := t4_dw hζ hm hYd (by rw [hYζ, hyc]) hYw
  have hpow : deriv (fun z ↦ Y z ^ m) ζ = m * Y ζ ^ (m - 1) * deriv Y ζ :=
    (hYd.hasDerivAt.pow m).deriv
  rw [hpow, hYζ] at hdw
  have hy1 : (y : ℂ) ^ (m - 1) * y = zf_wφ := by
    rw [← pow_succ, Nat.sub_add_cancel hm, hyc]
  have hs5 := t4_sqrt5_ne
  have hdw' : ((√5 : ℝ) : ℂ) * (ζ * (m * (y : ℂ) ^ (m - 1) * deriv Y ζ)) = -m := by
    rw [hdw]; field_simp
  have hβc : (z8_beta : ℂ) = ((√5 : ℝ) : ℂ) * zf_wφ := by
    rw [n9_t249_beta, t4_wφ_eq]; push_cast; rw [div_eq_mul_inv]
  rw [hβc, eq_div_iff (mul_ne_zero hs5 hw0)]
  have h0 : (m : ℂ) * (ζ * deriv Y ζ * (((√5 : ℝ) : ℂ) * zf_wφ) + y) = 0 := by
    linear_combination (y : ℂ) * hdw' - (m * ζ * deriv Y ζ * ((√5 : ℝ) : ℂ)) * hy1
  have := (mul_eq_zero.1 h0).resolve_left hmc
  linear_combination this

/-- **The constant.** `A₀(X*) = 0` and `κ = (𝔤(y)/m²)(z·dA/dz)|_{z=ζ}`. -/
theorem n9_t249_kappa {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 1 ∨ h % 5 = 4)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y ζ)
    (hYζ : Y ζ = y) (hYw : ∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    n9_A0 m ζ 0 = 0 ∧
      deriv (n9_A0 m ζ) 0 / (m * z8_beta) + n9_B m ζ 0 / (m : ℂ) ^ 2 =
        zf_g m ζ y / m ^ 2 * (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hβc : (z8_beta : ℂ) ≠ 0 := by exact_mod_cast z8_beta_pos.ne'
  have hW : ∑ r ∈ range m, ζ ^ r * zf_cc ζ 1 (y : ℂ) r = 0 := by
    have h0 := (t4_A_vals hodd hcop hζd h5 hh hy).1
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one] at h0
    rw [← h0]
    exact sum_congr rfl fun r _ ↦ (t4_cc_z ζ ζ y r).symm
  have hA : n9_A0 m ζ 0 = 0 := by
    have h0 : n9_A0 m ζ 0 = zf_g m ζ y * ∑ r ∈ range m, ζ ^ r * zf_cc ζ 1 (y : ℂ) r := by
      rw [n9_A0, mul_sum]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [add_zero, z8_a_Xs hodd hζ hy0 hy (Finset.mem_range.1 hr)]; ring
    rw [h0, hW, mul_zero]
  have hB : n9_B m ζ 0 = zf_g m ζ y * n9_t249_D m ζ y := by
    rw [n9_B, n9_t249_D, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [add_zero, z8_a_Xs hodd hζ hy0 hy (Finset.mem_range.1 hr)]; ring
  refine ⟨hA, ?_⟩
  have hdY := n9_t249_dY hm hζ hy hYd hYζ hYw
  rw [n9_t249_deriv_A0 hodd hζ hy0 hy hW, n9_t249_deriv_W hYd, hYζ, hdY, hB]
  field_simp
  ring

/-- A holomorphic branch `y(z)` near `ζ`: `w(z)² + w(z) = z^{−m}`, `w = y^m`, `y(ζ) = y`. -/
lemma n9_t249_branch {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {y : ℝ}
    (hy : y ^ m = zf_wφ) :
    ∃ Y : ℂ → ℂ, DifferentiableAt ℂ Y ζ ∧ Y ζ = y ∧
      ∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹ := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw0 : (zf_wφ : ℂ) ≠ 0 := by exact_mod_cast zf_wφ_pos.ne'
  set u : ℂ → ℂ := fun z ↦ 1 + 4 * (z ^ m)⁻¹ with hu
  set W : ℂ → ℂ := fun z ↦ (cexp (Complex.log (u z) / 2) - 1) / 2 with hW
  have huζ : u ζ = 5 := by simp only [hu, hζ]; norm_num
  have hsζ : cexp (Complex.log (u ζ) / 2) = ((√5 : ℝ) : ℂ) := by
    rw [huζ]
    have h1 : Real.exp (Real.log 5 / 2) = √5 := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (Real.exp_pos _).le,
        ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
    rw [← h1, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      ofReal_exp]
    push_cast; rfl
  have hWζ : W ζ = zf_wφ := by
    simp only [hW]; rw [hsζ, zf_wφ]; push_cast; ring
  have hud : DifferentiableAt ℂ u ζ := by
    have h1 : ζ ^ m ≠ 0 := by rw [hζ]; exact one_ne_zero
    exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul ((differentiableAt_id.pow m).inv h1))
  have hWd : DifferentiableAt ℂ W ζ := by
    have h1 : DifferentiableAt ℂ (fun z ↦ Complex.log (u z)) ζ :=
      hud.clog (by rw [huζ, Complex.mem_slitPlane_iff]; left; norm_num)
    exact ((h1.div_const 2).cexp.sub_const 1).div_const 2
  have hLd : DifferentiableAt ℂ (fun z ↦ Complex.log (W z / zf_wφ)) ζ :=
    (hWd.div_const _).clog (by rw [hWζ, div_self hw0]; exact Complex.one_mem_slitPlane)
  refine ⟨fun z ↦ y * cexp (Complex.log (W z / zf_wφ) / m),
    (hLd.div_const _).cexp.const_mul _, ?_, ?_⟩
  · simp only [hWζ, div_self hw0, Complex.log_one, zero_div, Complex.exp_zero, mul_one]
  · have e1 : ∀ᶠ z in 𝓝 ζ, u z ≠ 0 :=
      hud.continuousAt.eventually_ne (by rw [huζ]; norm_num)
    have e2 : ∀ᶠ z in 𝓝 ζ, W z ≠ 0 :=
      hWd.continuousAt.eventually_ne (by rw [hWζ]; exact hw0)
    filter_upwards [e1, e2] with z h1 h2
    have hYm : ((y : ℂ) * cexp (Complex.log (W z / zf_wφ) / m)) ^ m = W z := by
      have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
      rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hmc,
        Complex.exp_log (div_ne_zero h2 hw0), hyc]
      field_simp
    have hs : cexp (Complex.log (u z) / 2) ^ 2 = u z := by
      rw [← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (Complex.log (u z) / 2) = Complex.log (u z) by push_cast; ring,
        Complex.exp_log h1]
    rw [hYm]
    simp only [hW, hu] at hs ⊢
    linear_combination hs / 4

/-- `ψ₀(q) = q·F(q; q)`. -/
lemma n9_t249_psi0 (q : ℂ) : n6_c101_psi0 q = q * Fz q q := by
  rw [n6_c101_psi0, Fz, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h1 : qPochhammer (-q) q n = pochN q n := by
    unfold qPochhammer pochN
    refine prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  have h2 : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
  rw [h1, h2, pow_add, pow_succ]; ring

lemma n9_t249_exp_neg_le_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 4 / u ^ 2 := by
  have h1 := Real.add_one_le_exp (u / 2)
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : u ^ 2 / 4 ≤ Real.exp u := by rw [h2]; nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith

/-- A side integral: `O(T e^{π²/(60T)})` when `|Tx − X*| ≥ δ` on `[a, b]`, `b − a ≤ 9/T`. -/
lemma n9_t249_side {T K : ℝ} {G : ℂ → ℂ} (hb : n9_HB T K G) (hT : 0 < T) (hK : 0 < K)
    {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (hab : a ≤ b) (h0 : 0 ≤ a) (hlen : b - a ≤ 9 / T)
    (hfar : ∀ x, a ≤ x → x ≤ b → δ ≤ |T * x - z8_Xs|) :
    ‖∫ x in a..b, G x‖ ≤ 144 * K / δ ^ 4 * (T * Real.exp (π ^ 2 / 60 / T)) := by
  have hpt : ∀ x ∈ Ι a b, ‖G x‖ ≤
      K * (Real.exp (π ^ 2 / 60 / T) * (16 * T ^ 2 / δ ^ 4)) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hx0 : 0 ≤ x := h0.trans hx.1.le
    have h1 := hb x (by simpa using hx0) (by simp)
    simp only [ofReal_re, ofReal_im, mul_zero, zero_pow two_ne_zero, add_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    have h2 := z8_re_U_real_le (T * x)
    have h3 := hfar x hx.1.le hx.2
    have h4 : δ ^ 2 ≤ (T * x - z8_Xs) ^ 2 := by
      rw [← sq_abs (T * x - z8_Xs)]; gcongr
    have h5 : (z8_U ((T * x : ℝ) : ℂ)).re / T ≤ π ^ 2 / 60 / T + -(δ ^ 2 / 2 / T) := by
      rw [← neg_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hT.le
    calc Real.exp ((z8_U ((T * x : ℝ) : ℂ)).re / T)
        ≤ Real.exp (π ^ 2 / 60 / T + -(δ ^ 2 / 2 / T)) := Real.exp_le_exp.2 h5
      _ = Real.exp (π ^ 2 / 60 / T) * Real.exp (-(δ ^ 2 / 2 / T)) := Real.exp_add _ _
      _ ≤ Real.exp (π ^ 2 / 60 / T) * (16 * T ^ 2 / δ ^ 4) := by
          gcongr
          refine (n9_t249_exp_neg_le_sq (by positivity)).trans_eq ?_
          field_simp; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  rw [abs_of_nonneg (by linarith)]
  calc K * (Real.exp (π ^ 2 / 60 / T) * (16 * T ^ 2 / δ ^ 4)) * (b - a)
      ≤ K * (Real.exp (π ^ 2 / 60 / T) * (16 * T ^ 2 / δ ^ 4)) * (9 / T) := by gcongr
    _ = _ := by field_simp; ring

lemma n9_t249_intG {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) (y : ℝ) {t : ℝ} (ht : 0 < t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ n9_G m ζ y t x) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have hx0 : 0 ≤ x := (le_min ha hb).trans hx.1
  have hmem : (x : ℂ) ∈ z8_Om m := by
    change -(1 / (2 * (m : ℝ))) < (x : ℂ).re
    rw [ofReal_re]
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  exact (ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ))
    ((n9_differentiableOn_G hm hζ y ht).differentiableAt
    ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt (by fun_prop)).continuousWithinAt

/-- `‖y⁻¹F(q; q)‖ ≤ y⁻¹e‖ψ₀(q)‖` for `q = ζe^{−t}`, `0 < t ≤ 1`. -/
lemma n9_t249_Fqq {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) {y : ℝ} (hy0 : 0 < y) {t : ℝ}
    (ht1 : t ≤ 1) {Cψ : ℝ} (hψ : ‖n6_c101_psi0 (ζ * cexp (-(t : ℂ)))‖ ≤ Cψ) :
    ‖(y : ℂ)⁻¹ * Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))‖ ≤
      y⁻¹ * (Real.exp 1 * |Cψ|) := by
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hq0 : q ≠ 0 := mul_ne_zero hζ0 (Complex.exp_ne_zero _)
  have hqn : ‖q‖ = Real.exp (-t) := by
    rw [hq, norm_mul, hζ1, one_mul, Complex.norm_exp]; simp
  have h1 : Fz q q = n6_c101_psi0 q / q := by
    rw [n9_t249_psi0, mul_div_cancel_left₀ _ hq0]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy0.le, h1, norm_div, hqn,
    Real.exp_neg, div_inv_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hy0.le)
  calc ‖n6_c101_psi0 q‖ * Real.exp t ≤ |Cψ| * Real.exp 1 := by
        gcongr
        exact hψ.trans (le_abs_self _)
    _ = _ := mul_comm _ _

/-- The integral over `[1/2, J + 1/2]`: the window and the two side integrals. -/
theorem n9_t249_int {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) (hA : n9_A0 m ζ 0 = 0) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖(∫ x in (1 / 2 : ℝ)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2 : ℝ), n9_G m ζ y t x) -
        ((√(2 * π * ((m : ℝ) ^ 2 * t) / z8_beta) *
          Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          (deriv (n9_A0 m ζ) 0 / (m * z8_beta) + n9_B m ζ 0 / (m : ℂ) ^ 2)‖ ≤
        C * ((m : ℝ) ^ 2 * t * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t))) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hXs := z8_Xs_bounds
  obtain ⟨δ, C₂, t₂, hδ, hδ5, ht₂, hWin⟩ := n9_window hodd hζ hy0 hy hA
  obtain ⟨K, t₃, hK, ht₃, hHB⟩ := n9_HB_G hodd hζ hy0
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
      IntervalIntegrable (fun x : ℝ ↦ n9_G m ζ y t x) volume a b :=
    fun ha hb ↦ n9_t249_intG hm hζ.pow_eq_one y ht ha hb
  have hb := hHB t ht ht3
  have hs1 : ‖∫ x in (1 / 2 : ℝ)..L, n9_G m ζ y t x‖ ≤ S * (T * E) := by
    refine n9_t249_side hb hT0 hK hδ hL1 (by norm_num) ?_ fun x _ hx ↦ ?_
    · have : L ≤ 9 / T := by rw [hL]; gcongr; linarith
      linarith
    · have : T * x ≤ z8_Xs - δ := by rw [← hTL]; gcongr
      exact le_abs.2 (Or.inr (by linarith))
  have hs2 : ‖∫ x in R..(J + 1 / 2 : ℝ), n9_G m ζ y t x‖ ≤ S * (T * E) := by
    refine n9_t249_side hb hT0 hK hδ hRJ hR0 ?_ fun x hx _ ↦ ?_
    · have h1 : (3 / 2 : ℝ) ≤ 2 / T := by rw [le_div_iff₀ hT0]; linarith
      have h2 : 7 / T + 2 / T = 9 / T := by ring
      linarith
    · have : z8_Xs + δ ≤ T * x := by rw [← hTR]; gcongr
      exact le_abs.2 (Or.inl (by linarith))
  have hw := hWin t ht ht2
  rw [← hTd, ← hL, ← hR, ← hE] at hw
  have hsplit : ∫ x in (1 / 2 : ℝ)..(J + 1 / 2 : ℝ), n9_G m ζ y t x =
      (∫ x in (1 / 2 : ℝ)..L, n9_G m ζ y t x) + (∫ x in L..R, n9_G m ζ y t x) +
        ∫ x in R..(J + 1 / 2 : ℝ), n9_G m ζ y t x := by
    rw [integral_add_adjacent_intervals (hI (by norm_num) hL0) (hI hL0 hR0),
      integral_add_adjacent_intervals (hI (by norm_num) hR0) (hI hR0 hJ0)]
  rw [hsplit]
  set M := ((√(2 * π * T / z8_beta) * E : ℝ) : ℂ) *
    (deriv (n9_A0 m ζ) 0 / (m * z8_beta) + n9_B m ζ 0 / (m : ℂ) ^ 2) with hM
  set I₁ := ∫ x in (1 / 2 : ℝ)..L, n9_G m ζ y t x
  set I₂ := ∫ x in L..R, n9_G m ζ y t x
  set I₃ := ∫ x in R..(J + 1 / 2 : ℝ), n9_G m ζ y t x
  have hdec : I₁ + I₂ + I₃ - M = I₁ + (I₂ - M) + I₃ := by ring
  rw [hdec]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hs1 hw)) hs2).trans ?_)
  have hC₂ : C₂ * (T * E) ≤ |C₂| * (T * E) := by gcongr; exact le_abs_self _
  linarith

/-- **Theorem 249, first display**, for any branch `y(z)`, given the boundedness of `ψ₀`. -/
theorem n9_t249_first {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 1 ∨ h % 5 = 4)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y ζ)
    (hYζ : Y ζ = y) (hYw : ∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹)
    (hψ : ∃ Cψ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖n6_c101_psi0 (ζ * cexp (-(t : ℂ)))‖ ≤ Cψ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz ζ (ζ * cexp (-(t : ℂ))) -
        ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) *
          (zf_g m ζ y / m ^ 2) * (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)‖ ≤
        C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  obtain ⟨hA, hκ⟩ := n9_t249_kappa hodd hcop hζd h5 hh hy0 hy hYd hYζ hYw
  obtain ⟨C₁, t₁, ht₁, hD⟩ := n9_D_main hodd hζ hy0
  obtain ⟨C₂, t₂, hC₂, ht₂, hInt⟩ := n9_t249_int hodd hζ hy0 hy hA
  obtain ⟨Cψ, t₄, ht₄, hψb⟩ := hψ
  refine ⟨(m : ℝ) ^ 2 * (7 * (|C₁| + y⁻¹ * (Real.exp 1 * |Cψ|)) + C₂),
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
  have htT : t ≤ T := by
    rw [hTd]
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    nlinarith
  set E := Real.exp (π ^ 2 / 60 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hTE : 1 ≤ 7 * (T * E) := by
    have h1 := Real.add_one_le_exp (π ^ 2 / 60 / T)
    have h2 : T * (π ^ 2 / 60 / T) = π ^ 2 / 60 := by field_simp
    have h3 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4 : T * (π ^ 2 / 60 / T + 1) ≤ T * E := by gcongr
    nlinarith
  have hFq := n9_t249_Fqq hζ1 hy0 (htT.trans hT1) (hψb t ht ht4)
  have hd := hD t ht ht1
  have hi := hInt t ht ht2
  rw [← hTd] at hd hi
  rw [← hE] at hi
  set q := ζ * cexp (-(t : ℂ)) with hq
  have e1 : 2 * π * (m : ℝ) ^ 2 * t / (√5 / t4_φ) = 2 * π * T / z8_beta := by
    rw [n9_t249_beta, hTd]; ring
  have e2 : π ^ 2 / (60 * (m : ℝ) ^ 2 * t) = π ^ 2 / 60 / T := by
    rw [hTd, div_div, mul_assoc]
  rw [e1, e2, ← hE, mul_assoc, ← hκ]
  set M := ((√(2 * π * T / z8_beta) * E : ℝ) : ℂ) *
    (deriv (n9_A0 m ζ) 0 / (m * z8_beta) + n9_B m ζ 0 / (m : ℂ) ^ 2) with hM
  set I₀ := ∫ x in (1 / 2 : ℝ)..(⌈7 / T⌉₊ + 1 / 2 : ℝ), n9_G m ζ y t x
  have hdec : Fz ζ q - M = (Fz ζ q - (y : ℂ)⁻¹ * Fz q q - I₀) + (I₀ - M) +
      (y : ℂ)⁻¹ * Fz q q := by ring
  rw [hdec]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hd hi)) hFq).trans ?_)
  have hC₁ : C₁ ≤ |C₁| := le_abs_self _
  have hTE0 : 0 ≤ T * E := by positivity
  have hpos : 0 ≤ |C₁| + y⁻¹ * (Real.exp 1 * |Cψ|) := by positivity
  have htE : (m : ℝ) ^ 2 * (7 * (|C₁| + y⁻¹ * (Real.exp 1 * |Cψ|)) + C₂) * (t * E) =
      (7 * (|C₁| + y⁻¹ * (Real.exp 1 * |Cψ|)) + C₂) * (T * E) := by
    rw [hTd]; ring
  rw [htE]
  nlinarith [mul_le_mul_of_nonneg_left hTE hpos]

end MockTheta.N9
