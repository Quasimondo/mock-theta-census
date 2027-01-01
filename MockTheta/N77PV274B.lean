module

public import MockTheta.N77PV274A
import Mathlib.Tactic

/-!
# v274 Lemma P370 (iii): polynomial cone bounds for the canonical iterated Eichler kernels

The kernels of v274 §2 as functions `K(τ; t)` (`τ ∈ ℂ`, `t ∈ ℝ`):

* type (P): the monomials `t^a (log t)^m` (`n77_pp_mono a m`);
* the cuspidal integral `I_{g⁰,ℓ}[K](τ; t) = 2i ∫_t^∞ u^{−ℓ} (g⁰)^∨(τ − 2iu) K(τ; u) du`
  (`n77_pp_Iop`), `(g⁰)^∨(w) = conj(g⁰(conj w))`, for `g⁰ = g − g(∞)` with `g` a component of a
  holomorphic modular form (`n77_pp_Cusp0`);
* the constant-term antiderivative of a type (E) kernel `P_ℓ[K](τ; t) = 2i ∫_t^∞ u^{−ℓ} K(τ; u) du`
  (`n77_pp_Pop`);
* `n77_pp_KE`: the type (E) kernels, generated from the monomials by `I_{g⁰,ℓ}` and from type (E)
  kernels by `I_{g⁰,ℓ}` and `P_ℓ`;
* `n77_pp_Ker`: the `ℂ`-span of the monomials and the type (E) kernels. It contains the spaces
  `𝒦^d` of the text for every `d` (the type (P) kernels of the text, `P_ℓ` of a monomial, are
  linear combinations of monomials).

`n77_pp_lemmaP370iii` (tagged): Lemma P370 (iii).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-! ### The kernels -/

/-- The type (P) kernel `t^a (log t)^m`. -/
def n77_pp_mono (a : ℝ) (m : ℕ) : ℂ → ℝ → ℂ := fun _ u ↦ ((u ^ a * Real.log u ^ m : ℝ) : ℂ)

/-- The cuspidal integral `I_{g⁰,ℓ}[K](τ; t) = 2i ∫_t^∞ u^{−ℓ} (g⁰)^∨(τ − 2iu) K(τ; u) du`. -/
def n77_pp_Iop (g₀ : ℂ → ℂ) (ℓ : ℝ) (K : ℂ → ℝ → ℂ) : ℂ → ℝ → ℂ := fun τ t ↦
  2 * I * ∫ u in Ioi t, ((u ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ (conj (τ - 2 * I * u))) * K τ u

/-- The constant-term antiderivative `P_ℓ[K](τ; t) = 2i ∫_t^∞ u^{−ℓ} K(τ; u) du` (type (E)). -/
def n77_pp_Pop (ℓ : ℝ) (K : ℂ → ℝ → ℂ) : ℂ → ℝ → ℂ := fun τ t ↦
  2 * I * ∫ u in Ioi t, ((u ^ (-ℓ) : ℝ) : ℂ) * K τ u

/-- `g⁰ = g − g(∞)` for a component `g` of a holomorphic modular form (`n77_pp_HolMF`). -/
def n77_pp_Cusp0 (g₀ : ℂ → ℂ) : Prop :=
  ∃ (g : ℂ → ℂ) (r : ℝ) (a₀ : ℂ), n77_pp_HolMF g r ∧ Tendsto g (comap im atTop) (𝓝 a₀) ∧
    ∀ z, g₀ z = g z - a₀

/-- The type (E) kernels. -/
inductive n77_pp_KE : (ℂ → ℝ → ℂ) → Prop
  | Imono {g₀ : ℂ → ℂ} {ℓ a : ℝ} {m : ℕ} : n77_pp_Cusp0 g₀ →
      n77_pp_KE (n77_pp_Iop g₀ ℓ (n77_pp_mono a m))
  | IE {g₀ : ℂ → ℂ} {ℓ : ℝ} {K : ℂ → ℝ → ℂ} : n77_pp_Cusp0 g₀ → n77_pp_KE K →
      n77_pp_KE (n77_pp_Iop g₀ ℓ K)
  | PE {ℓ : ℝ} {K : ℂ → ℝ → ℂ} : n77_pp_KE K → n77_pp_KE (n77_pp_Pop ℓ K)

/-- All kernels: the span of the monomials and the type (E) kernels. -/
def n77_pp_Ker : Submodule ℂ (ℂ → ℝ → ℂ) :=
  Submodule.span ℂ ({K | n77_pp_KE K} ∪ range fun p : ℝ × ℕ ↦ n77_pp_mono p.1 p.2)

/-! ### Elementary bounds -/

/-- `u^p e^{−cu} ≤ K u^{−B} e^{−cu/2}` for `p + B ≥ 0`. -/
lemma n77_pp_absorb {p B c : ℝ} (hc : 0 < c) (hpB : 0 ≤ p + B) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 < u →
      u ^ p * Real.exp (-(c * u)) ≤ K * u ^ (-B) * Real.exp (-(c / 2 * u)) := by
  obtain ⟨K, hK0, hK⟩ := n77_pp_rpow_exp_le hpB (half_pos hc)
  refine ⟨K, hK0, fun u hu ↦ ?_⟩
  have e1 : u ^ p = u ^ (-B) * u ^ (p + B) := by
    rw [← Real.rpow_add hu]; ring_nf
  have e2 : Real.exp (-(c * u)) = Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2 * u)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  calc u ^ (-B) * u ^ (p + B) * (Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2 * u)))
      = u ^ (-B) * Real.exp (-(c / 2 * u)) * (u ^ (p + B) * Real.exp (-(c / 2 * u))) := by ring
    _ ≤ u ^ (-B) * Real.exp (-(c / 2 * u)) * K := by
        gcongr; exact hK u hu
    _ = _ := by ring

/-- `|log u| ≤ u + u⁻¹`. -/
lemma n77_pp_abs_log_le {u : ℝ} (hu : 0 < u) : |Real.log u| ≤ u + u⁻¹ := by
  have hi : 0 < u⁻¹ := inv_pos.2 hu
  rcases le_total 1 u with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_sub_one_of_pos hu]
  · rw [abs_of_nonpos (Real.log_nonpos hu.le h), ← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hi]

/-- `|u^a (log u)^m| ≤ 2^m (u^{a+m} + u^{a−m})`. -/
lemma n77_pp_mono_le (a : ℝ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    |u ^ a * Real.log u ^ m| ≤ 2 ^ m * (u ^ (a + m) + u ^ (a - m)) := by
  have hi : 0 < u⁻¹ := inv_pos.2 hu
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu a), abs_pow]
  have h1 : |Real.log u| ^ m ≤ (u + u⁻¹) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) (n77_pp_abs_log_le hu) m
  have h2 : (u + u⁻¹) ^ m ≤ 2 ^ m * (u ^ m + u⁻¹ ^ m) := by
    rcases le_total u u⁻¹ with h | h
    · calc (u + u⁻¹) ^ m ≤ (2 * u⁻¹) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2 ^ m * u⁻¹ ^ m := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg hu.le m]
    · calc (u + u⁻¹) ^ m ≤ (2 * u) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2 ^ m * u ^ m := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg hi.le m]
  have e1 : u ^ a * u ^ m = u ^ (a + m) := by
    rw [Real.rpow_add hu, Real.rpow_natCast]
  have e2 : u ^ a * u⁻¹ ^ m = u ^ (a - m) := by
    rw [Real.rpow_sub hu, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  calc u ^ a * |Real.log u| ^ m ≤ u ^ a * (2 ^ m * (u ^ m + u⁻¹ ^ m)) := by
        gcongr; exact h1.trans h2
    _ = 2 ^ m * (u ^ a * u ^ m + u ^ a * u⁻¹ ^ m) := by ring
    _ = _ := by rw [e1, e2]

/-- The integral bound `|∫_t^∞ f| ≤ (|C|/c) t^{−B} e^{−ct}` from `|f(u)| ≤ C u^{−B} e^{−cu}`. -/
lemma n77_pp_int_bound {f : ℝ → ℂ} {t C B c : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (hc : 0 < c)
    (hf : ∀ u : ℝ, t < u → ‖f u‖ ≤ C * u ^ (-B) * Real.exp (-(c * u))) :
    ‖∫ u in Ioi t, f u‖ ≤ |C| / c * t ^ (-B) * Real.exp (-(c * t)) := by
  have hint : IntegrableOn (fun u : ℝ ↦ |C| * t ^ (-B) * Real.exp (-c * u)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t hc).const_mul _
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi t)), ‖f u‖ ≤ |C| * t ^ (-B) * Real.exp (-c * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : t < u := hu
    have h1 : u ^ (-B) ≤ t ^ (-B) := Real.rpow_le_rpow_of_nonpos ht hu'.le (by linarith)
    calc ‖f u‖ ≤ C * u ^ (-B) * Real.exp (-(c * u)) := hf u hu'
      _ ≤ |C| * u ^ (-B) * Real.exp (-(c * u)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
            (Real.rpow_nonneg (ht.trans hu').le _)) (Real.exp_pos _).le
      _ ≤ |C| * t ^ (-B) * Real.exp (-(c * u)) := by gcongr
      _ = _ := by ring_nf
  refine (norm_integral_le_of_norm_le hint hle).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0)]
  field_simp

/-! ### The type (E) bound -/

/-- The type (E) bound: `|K(α + X; t)| ≤ C t^{−B} e^{−ct}` for `X ∈ 𝒞_ε`, `t ≥ Im X`. -/
theorem n77_pp_KE_bound {K : ℂ → ℝ → ℂ} (hK : n77_pp_KE K) (α : ℚ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < π / 2) : ∃ C B c : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < c ∧ ∀ X ∈ n67_c_cone ε, ∀ t : ℝ,
      X.im ≤ t → ‖K (((α : ℝ) : ℂ) + X) t‖ ≤ C * t ^ (-B) * Real.exp (-(c * t)) := by
  have hy0 : ∀ X ∈ n67_c_cone ε, 0 < X.im := fun X hX ↦ by
    obtain ⟨-, hn, -, hs, hy, -⟩ := n77_pp_cone hε hε2 hX
    exact lt_of_lt_of_le (mul_pos hn hs) hy
  have hcusp : ∀ {g₀ : ℂ → ℂ}, n77_pp_Cusp0 g₀ → ∃ Cg rp cg : ℝ, 0 ≤ Cg ∧ 0 ≤ rp ∧ 0 < cg ∧
      ∀ X ∈ n67_c_cone ε, ∀ u : ℝ, X.im ≤ u →
        ‖conj (g₀ (conj (((α : ℝ) : ℂ) + X - 2 * I * u)))‖ ≤
          Cg * u ^ (-rp) * Real.exp (-(cg * u)) := by
    intro g₀ ⟨g, r, a₀, hg, ha, hg₀⟩
    obtain ⟨C, c, hC, hc, hb⟩ := n77_pp_lemmaP370i hg ha α hε hε2
    exact ⟨C, max r 0, c, hC.le, le_max_right _ _, hc, fun X hX u hu ↦ by
      rw [Complex.norm_conj, hg₀]; exact hb X hX u hu⟩
  have hnu : ∀ {u ℓ : ℝ}, 0 < u → ‖((u ^ (-ℓ) : ℝ) : ℂ)‖ = u ^ (-ℓ) := fun hu ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
  -- the common step: an integrand bounded by `C u^p e^{−cu}`
  have hstep : ∀ {f : ℂ → ℝ → ℂ} {C p c : ℝ}, 0 ≤ C → 0 < c →
      (∀ X ∈ n67_c_cone ε, ∀ u : ℝ, X.im ≤ u →
        ‖f (((α : ℝ) : ℂ) + X) u‖ ≤ C * (u ^ p * Real.exp (-(c * u)))) →
      ∃ C' B c' : ℝ, 0 ≤ C' ∧ 0 ≤ B ∧ 0 < c' ∧ ∀ X ∈ n67_c_cone ε, ∀ t : ℝ, X.im ≤ t →
        ‖2 * I * ∫ u in Ioi t, f (((α : ℝ) : ℂ) + X) u‖ ≤ C' * t ^ (-B) * Real.exp (-(c' * t)) := by
    intro f C p c hC hc hf
    obtain ⟨K₁, hK₁, hk₁⟩ := n77_pp_absorb (p := p) (B := max 0 (-p)) hc
      (by have := le_max_right 0 (-p); linarith)
    refine ⟨2 * (C * K₁ / (c / 2)), max 0 (-p), c / 2, by positivity, le_max_left _ _,
      half_pos hc, fun X hX t ht ↦ ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le (hy0 X hX) ht
    have hb := n77_pp_int_bound (C := C * K₁) ht0 (le_max_left _ _) (half_pos hc)
      (f := fun u ↦ f (((α : ℝ) : ℂ) + X) u) (fun u hu ↦ by
        have hu0 : 0 < u := ht0.trans hu
        calc ‖f (((α : ℝ) : ℂ) + X) u‖ ≤ C * (u ^ p * Real.exp (-(c * u))) :=
              hf X hX u (ht.trans hu.le)
          _ ≤ C * (K₁ * u ^ (-max 0 (-p)) * Real.exp (-(c / 2 * u))) :=
              mul_le_mul_of_nonneg_left (hk₁ u hu0) hC
          _ = _ := by ring)
    rw [abs_of_nonneg (by positivity : 0 ≤ C * K₁)] at hb
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_mul, norm_mul, h2, Complex.norm_I, mul_one]
    calc 2 * ‖∫ u in Ioi t, f (((α : ℝ) : ℂ) + X) u‖
        ≤ 2 * (C * K₁ / (c / 2) * t ^ (-max 0 (-p)) * Real.exp (-(c / 2 * t))) := by gcongr
      _ = _ := by ring
  induction hK with
  | @Imono g₀ ℓ a m hg =>
    obtain ⟨Cg, rp, cg, hCg, hrp, hcg, hb⟩ := hcusp hg
    -- `u^{a+m} + u^{a−m} ≤ 2 u^{−B'}`-type splitting: bound each term separately
    set p₁ := -ℓ - rp + (a + m)
    set p₂ := -ℓ - rp + (a - m)
    set B' := max 0 (max (-p₁) (-p₂))
    obtain ⟨K₁, hK₁, hk₁⟩ := n77_pp_absorb (p := p₁) (B := B') hcg
      (by have := le_max_left (-p₁) (-p₂); have := le_max_right 0 (max (-p₁) (-p₂)); linarith)
    obtain ⟨K₂, hK₂, hk₂⟩ := n77_pp_absorb (p := p₂) (B := B') hcg
      (by have := le_max_right (-p₁) (-p₂); have := le_max_right 0 (max (-p₁) (-p₂)); linarith)
    simp only [n77_pp_Iop]
    refine hstep (f := fun τ u ↦ ((u ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ (conj (τ - 2 * I * u))) *
      n77_pp_mono a m τ u) (C := Cg * 2 ^ m * (K₁ + K₂)) (p := -B') (c := cg / 2) (by positivity)
      (half_pos hcg) fun X hX u hu ↦ ?_
    have hu0 : 0 < u := lt_of_lt_of_le (hy0 X hX) hu
    rw [norm_mul, norm_mul, hnu hu0]
    simp only [n77_pp_mono, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hb X hX u hu
    have h2 := n77_pp_mono_le a m hu0
    have e1 : u ^ (-ℓ) * (u ^ (-rp) * u ^ (a + m)) = u ^ p₁ := by
      rw [show p₁ = -ℓ + (-rp + (a + m)) by simp only [p₁]; ring,
        Real.rpow_add hu0 (-ℓ), Real.rpow_add hu0 (-rp) (a + m)]
    have e2 : u ^ (-ℓ) * (u ^ (-rp) * u ^ (a - m)) = u ^ p₂ := by
      rw [show p₂ = -ℓ + (-rp + (a - m)) by simp only [p₂]; ring,
        Real.rpow_add hu0 (-ℓ), Real.rpow_add hu0 (-rp) (a - m)]
    calc u ^ (-ℓ) * ‖conj (g₀ (conj (((α : ℝ) : ℂ) + X - 2 * I * u)))‖ *
          |u ^ a * Real.log u ^ m|
        ≤ u ^ (-ℓ) * (Cg * u ^ (-rp) * Real.exp (-(cg * u))) *
            (2 ^ m * (u ^ (a + m) + u ^ (a - m))) := by gcongr
      _ = Cg * 2 ^ m * (u ^ (-ℓ) * (u ^ (-rp) * u ^ (a + m)) * Real.exp (-(cg * u)) +
            u ^ (-ℓ) * (u ^ (-rp) * u ^ (a - m)) * Real.exp (-(cg * u))) := by ring
      _ = Cg * 2 ^ m * (u ^ p₁ * Real.exp (-(cg * u)) + u ^ p₂ * Real.exp (-(cg * u))) := by
          rw [e1, e2]
      _ ≤ Cg * 2 ^ m * (K₁ * u ^ (-B') * Real.exp (-(cg / 2 * u)) +
            K₂ * u ^ (-B') * Real.exp (-(cg / 2 * u))) :=
          mul_le_mul_of_nonneg_left (add_le_add (hk₁ u hu0) (hk₂ u hu0)) (by positivity)
      _ = _ := by ring
  | @IE g₀ ℓ K hg hK ih =>
    obtain ⟨Cg, rp, cg, hCg, hrp, hcg, hb⟩ := hcusp hg
    obtain ⟨C₀, B₀, c₀, hC₀, hB₀, hc₀, h0⟩ := ih
    simp only [n77_pp_Iop]
    refine hstep (f := fun τ u ↦ ((u ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ (conj (τ - 2 * I * u))) *
      K τ u) (C := Cg * C₀) (p := -ℓ - rp - B₀) (c := cg + c₀) (by positivity)
      (by positivity) fun X hX u hu ↦ ?_
    have hu0 : 0 < u := lt_of_lt_of_le (hy0 X hX) hu
    rw [norm_mul, norm_mul, hnu hu0]
    have e1 : u ^ (-ℓ) * u ^ (-rp) * u ^ (-B₀) = u ^ (-ℓ - rp - B₀) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; ring_nf
    have e2 : Real.exp (-(cg * u)) * Real.exp (-(c₀ * u)) = Real.exp (-((cg + c₀) * u)) := by
      rw [← Real.exp_add]; ring_nf
    calc u ^ (-ℓ) * ‖conj (g₀ (conj (((α : ℝ) : ℂ) + X - 2 * I * u)))‖ *
          ‖K (((α : ℝ) : ℂ) + X) u‖
        ≤ u ^ (-ℓ) * (Cg * u ^ (-rp) * Real.exp (-(cg * u))) *
            (C₀ * u ^ (-B₀) * Real.exp (-(c₀ * u))) := by
          gcongr
          · exact hb X hX u hu
          · exact h0 X hX u hu
      _ = Cg * C₀ * ((u ^ (-ℓ) * u ^ (-rp) * u ^ (-B₀)) *
            (Real.exp (-(cg * u)) * Real.exp (-(c₀ * u)))) := by ring
      _ = _ := by rw [e1, e2]
  | @PE ℓ K hK ih =>
    obtain ⟨C₀, B₀, c₀, hC₀, hB₀, hc₀, h0⟩ := ih
    simp only [n77_pp_Pop]
    refine hstep (f := fun τ u ↦ ((u ^ (-ℓ) : ℝ) : ℂ) * K τ u) (C := C₀) (p := -ℓ - B₀)
      (c := c₀) hC₀ hc₀ fun X hX u hu ↦ ?_
    have hu0 : 0 < u := lt_of_lt_of_le (hy0 X hX) hu
    rw [norm_mul, hnu hu0]
    have e1 : u ^ (-ℓ) * u ^ (-B₀) = u ^ (-ℓ - B₀) := by
      rw [← Real.rpow_add hu0]; ring_nf
    calc u ^ (-ℓ) * ‖K (((α : ℝ) : ℂ) + X) u‖
        ≤ u ^ (-ℓ) * (C₀ * u ^ (-B₀) * Real.exp (-(c₀ * u))) := by gcongr; exact h0 X hX u hu
      _ = C₀ * ((u ^ (-ℓ) * u ^ (-B₀)) * Real.exp (-(c₀ * u))) := by ring
      _ = _ := by rw [e1]

/-- At `t = Im X`: `Im X ≥ |X| sin ε`, so `(Im X)^{−B} ≤ (sin ε)^{−B} |X|^{−B}`. -/
lemma n77_pp_y_rpow {ε B : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) (hB : 0 ≤ B) {X : ℂ}
    (hX : X ∈ n67_c_cone ε) : X.im ^ (-B) ≤ Real.sin ε ^ (-B) * ‖X‖ ^ (-B) := by
  obtain ⟨-, hn, -, hs, hy, -⟩ := n77_pp_cone hε hε2 hX
  rw [← Real.mul_rpow hs.le hn.le, mul_comm (Real.sin ε)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hn hs) hy (by linarith)

/-- **Lemma P370 (iii)** (v274): for every type (E) kernel `K` there are `C, c > 0`, `B ≥ 0`
with `|K(α + X; t)| ≤ C t^{−B} e^{−ct}` for `X ∈ 𝒞_ε`, `t ≥ Im X`; consequently for every
kernel `K` (type (P) or (E), and their linear combinations) there are `C, B > 0` with
`|K(α + X; Im X)| ≤ C |X|^{−B}` on `𝒞_ε`.

Scope: the kernels are `n77_pp_KE` (type (E)) and `n77_pp_Ker` (the span of all monomials
`t^a (log t)^m` and the type (E) kernels), which contain the kernels of `𝒦^d` of the text for every
`d`; the shadow factors are `g⁰ = g − g(∞)` with `g` as in `n77_pp_lemmaP370i`. The bound is for
every rational cusp `α` and every `ε ∈ (0, π/2)`.

[formalises: v274 Lemma P370 (iii)] -/
theorem n77_pp_lemmaP370iii (α : ℚ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) :
    (∀ K : ℂ → ℝ → ℂ, n77_pp_KE K → ∃ C B c : ℝ, 0 < C ∧ 0 ≤ B ∧ 0 < c ∧
      ∀ X ∈ n67_c_cone ε, ∀ t : ℝ, X.im ≤ t →
        ‖K (((α : ℝ) : ℂ) + X) t‖ ≤ C * t ^ (-B) * Real.exp (-(c * t))) ∧
    ∀ K ∈ n77_pp_Ker, ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ X ∈ n67_c_cone ε,
      ‖K (((α : ℝ) : ℂ) + X) X.im‖ ≤ C * ‖X‖ ^ (-B) := by
  refine ⟨fun K hK ↦ ?_, fun K hK ↦ ?_⟩
  · obtain ⟨C, B, c, hC, hB, hc, h⟩ := n77_pp_KE_bound hK α hε hε2
    refine ⟨C + 1, B, c, by linarith, hB, hc, fun X hX t ht ↦ (h X hX t ht).trans ?_⟩
    have hX0 : 0 < t := by
      obtain ⟨-, hn, -, hs, hy, -⟩ := n77_pp_cone hε hε2 hX
      linarith [mul_pos hn hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_pos_of_pos hX0 _).le) (Real.exp_pos _).le
  -- the weaker bound with `C, B ≥ 0`, by induction over the span
  suffices H : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ X ∈ n67_c_cone ε,
      ‖K (((α : ℝ) : ℂ) + X) X.im‖ ≤ C * ‖X‖ ^ (-B) by
    obtain ⟨C, B, hC, hB, h⟩ := H
    refine ⟨C + 1, B + 1, by linarith, by linarith, fun X hX ↦ (h X hX).trans ?_⟩
    obtain ⟨-, hn, h1, -⟩ := n77_pp_cone hε hε2 hX
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hn h1 (by linarith))
      (Real.rpow_pos_of_pos hn _).le (by linarith)
  induction hK using Submodule.span_induction with
  | mem K hK =>
    rcases hK with hK | ⟨⟨a, m⟩, rfl⟩
    · obtain ⟨C, B, c, hC, hB, hc, h⟩ := n77_pp_KE_bound hK α hε hε2
      refine ⟨C * Real.sin ε ^ (-B), B, by
        have := Real.sin_pos_of_pos_of_lt_pi hε (by linarith); positivity, hB, fun X hX ↦ ?_⟩
      obtain ⟨-, hn, -, hs, hy, -⟩ := n77_pp_cone hε hε2 hX
      have hy0 : 0 < X.im := lt_of_lt_of_le (mul_pos hn hs) hy
      calc ‖K (((α : ℝ) : ℂ) + X) X.im‖ ≤ C * X.im ^ (-B) * Real.exp (-(c * X.im)) :=
            h X hX X.im le_rfl
        _ ≤ C * X.im ^ (-B) * 1 := by
            gcongr; rw [Real.exp_le_one_iff]; nlinarith
        _ ≤ C * (Real.sin ε ^ (-B) * ‖X‖ ^ (-B)) := by
            rw [mul_one]; gcongr; exact n77_pp_y_rpow hε hε2 hB hX
        _ = _ := by ring
    · set B := max 0 (max (-(a + m)) (-(a - m)))
      have hB : 0 ≤ B := le_max_left _ _
      refine ⟨2 ^ m * 2 * Real.sin ε ^ (-B), B, by
        have := Real.sin_pos_of_pos_of_lt_pi hε (by linarith); positivity, hB, fun X hX ↦ ?_⟩
      obtain ⟨-, hn, -, hs, hy, hy1, -⟩ := n77_pp_cone hε hε2 hX
      have hy0 : 0 < X.im := lt_of_lt_of_le (mul_pos hn hs) hy
      have hp1 : X.im ^ (a + m) ≤ X.im ^ (-B) := Real.rpow_le_rpow_of_exponent_ge hy0 hy1
        (by have := le_max_left (-(a + m)) (-(a - m)); have := le_max_right 0
              (max (-(a + m)) (-(a - m))); simp only [B]; linarith)
      have hp2 : X.im ^ (a - m) ≤ X.im ^ (-B) := Real.rpow_le_rpow_of_exponent_ge hy0 hy1
        (by have := le_max_right (-(a + m)) (-(a - m)); have := le_max_right 0
              (max (-(a + m)) (-(a - m))); simp only [B]; linarith)
      simp only [n77_pp_mono, Complex.norm_real, Real.norm_eq_abs]
      calc |X.im ^ a * Real.log X.im ^ m| ≤ 2 ^ m * (X.im ^ (a + m) + X.im ^ (a - m)) :=
            n77_pp_mono_le a m hy0
        _ ≤ 2 ^ m * (X.im ^ (-B) + X.im ^ (-B)) := by gcongr
        _ = 2 ^ m * 2 * X.im ^ (-B) := by ring
        _ ≤ 2 ^ m * 2 * (Real.sin ε ^ (-B) * ‖X‖ ^ (-B)) := by
            gcongr; exact n77_pp_y_rpow hε hε2 hB hX
        _ = _ := by ring
  | zero => exact ⟨0, 0, le_rfl, le_rfl, fun X hX ↦ by simp⟩
  | add K₁ K₂ _ _ h₁ h₂ =>
    obtain ⟨C₁, B₁, hC₁, hB₁, k₁⟩ := h₁
    obtain ⟨C₂, B₂, hC₂, hB₂, k₂⟩ := h₂
    refine ⟨C₁ + C₂, max B₁ B₂, by positivity, le_max_of_le_left hB₁, fun X hX ↦ ?_⟩
    obtain ⟨-, hn, h1, -⟩ := n77_pp_cone hε hε2 hX
    have e1 : ‖X‖ ^ (-B₁) ≤ ‖X‖ ^ (-max B₁ B₂) :=
      Real.rpow_le_rpow_of_exponent_ge hn h1 (by simp)
    have e2 : ‖X‖ ^ (-B₂) ≤ ‖X‖ ^ (-max B₁ B₂) :=
      Real.rpow_le_rpow_of_exponent_ge hn h1 (by simp)
    calc ‖(K₁ + K₂) (((α : ℝ) : ℂ) + X) X.im‖
        ≤ ‖K₁ (((α : ℝ) : ℂ) + X) X.im‖ + ‖K₂ (((α : ℝ) : ℂ) + X) X.im‖ := norm_add_le _ _
      _ ≤ C₁ * ‖X‖ ^ (-B₁) + C₂ * ‖X‖ ^ (-B₂) := add_le_add (k₁ X hX) (k₂ X hX)
      _ ≤ C₁ * ‖X‖ ^ (-max B₁ B₂) + C₂ * ‖X‖ ^ (-max B₁ B₂) := by gcongr
      _ = _ := by ring
  | smul c K _ h =>
    obtain ⟨C, B, hC, hB, k⟩ := h
    refine ⟨‖c‖ * C, B, by positivity, hB, fun X hX ↦ ?_⟩
    calc ‖(c • K) (((α : ℝ) : ℂ) + X) X.im‖ = ‖c‖ * ‖K (((α : ℝ) : ℂ) + X) X.im‖ := by
          simp
      _ ≤ ‖c‖ * (C * ‖X‖ ^ (-B)) := by gcongr; exact k X hX
      _ = _ := by ring

end MockTheta.N77

end
