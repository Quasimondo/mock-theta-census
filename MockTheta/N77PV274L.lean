module

public import MockTheta.N77PV274K
import Mathlib.Tactic

/-!
# v274 Theorem 305 (b): weakly holomorphic shadow factors, definitions and the cusp bound

* `n77_pp_WMF g r`: holomorphic on `ℍ`, `g(τ + h) = e^{2πiκ} g(τ)`, linear exponential growth at
  every cusp (`N77NThm19.n77_nn_cuspGrowth`): the properties of a component of a weakly
  holomorphic modular form used below.
* `n77_pp_Cusp0W g₀`: `g₀ = g − a₀` with `g` as above and `|g(τ) − a₀| ≤ C e^{−c Im τ}` for
  `Im τ ≥ A` (`g` holomorphic at `∞`, poles allowed at the finite cusps).
* `n77_pp_cI`, `n77_pp_cP`, `n77_pp_KEW`: the type (E) kernels as functions of a complex second
  variable `u` (`Re u > Im τ / 2`): `I_{g⁰,ℓ}[K](τ; u) = 2i ∫_0^∞ (u+s)^{−ℓ}
  \overline{g⁰(\overline{τ − 2i(u+s)})} K(τ; u+s) ds` and `P_ℓ[K]`.
* `n77_pp_wstrip`: `|g⁰(w)| ≤ C_δ e^{−c Im w}` for `Im w ≥ δ`.
* `n77_pp_gb`: the cusp bound `|g⁰(α + Z)| ≤ C |Z|^{−B} e^{D Im Z/|Z|²} e^{−c|Z|}` on the sector
  `ε ≤ arg Z ≤ π − ε`, with `D` independent of `ε` (claim (1)–(2) in the proof of 305 (b)).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-- Components of weakly holomorphic modular forms (the properties used). -/
def n77_pp_WMF (g : ℂ → ℂ) (r : ℝ) : Prop :=
  DifferentiableOn ℂ g {τ | 0 < τ.im} ∧
    (∃ h κ : ℝ, 0 < h ∧ ∀ τ : ℂ, 0 < τ.im → g (τ + h) = cexp (2 * π * I * κ) * g τ) ∧
    n77_nn_cuspGrowth r g

/-- `g⁰ = g − g(∞)` for `g` weakly holomorphic and holomorphic at `∞`. -/
def n77_pp_Cusp0W (g₀ : ℂ → ℂ) : Prop :=
  ∃ (g : ℂ → ℂ) (r : ℝ) (a₀ : ℂ) (C c A : ℝ), n77_pp_WMF g r ∧ 0 < c ∧
    (∀ z : ℂ, A ≤ z.im → ‖g z - a₀‖ ≤ C * Real.exp (-(c * z.im))) ∧ ∀ z, g₀ z = g z - a₀

/-- `\overline{g⁰(\overline{τ − 2iu})}`. -/
def n77_pp_gs (g₀ : ℂ → ℂ) (τ u : ℂ) : ℂ := conj (g₀ (conj (τ - 2 * I * u)))

/-- `u^a (log u)^m` for complex `u`. -/
def n77_pp_cmono (a : ℝ) (m : ℕ) : ℂ → ℂ → ℂ := fun _ u ↦ u ^ (a : ℂ) * Complex.log u ^ m

/-- `I_{g⁰,ℓ}[Φ](τ; u) = 2i ∫_0^∞ (u+s)^{−ℓ} g⁰^∨(τ − 2i(u+s)) Φ(τ; u+s) ds`. -/
def n77_pp_cI (g₀ : ℂ → ℂ) (ℓ : ℝ) (Φ : ℂ → ℂ → ℂ) : ℂ → ℂ → ℂ := fun τ u ↦
  2 * I * ∫ s in Ioi (0 : ℝ), (u + s) ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ (u + s) * Φ τ (u + s)

/-- `P_ℓ[Φ](τ; u) = 2i ∫_0^∞ (u+s)^{−ℓ} Φ(τ; u+s) ds`. -/
def n77_pp_cP (ℓ : ℝ) (Φ : ℂ → ℂ → ℂ) : ℂ → ℂ → ℂ := fun τ u ↦
  2 * I * ∫ s in Ioi (0 : ℝ), (u + s) ^ (-(ℓ : ℂ)) * Φ τ (u + s)

/-- The type (E) kernels with weakly holomorphic shadow factors. -/
inductive n77_pp_KEW : (ℂ → ℂ → ℂ) → Prop
  | Imono {g₀ : ℂ → ℂ} {ℓ a : ℝ} {m : ℕ} : n77_pp_Cusp0W g₀ →
      n77_pp_KEW (n77_pp_cI g₀ ℓ (n77_pp_cmono a m))
  | IE {g₀ : ℂ → ℂ} {ℓ : ℝ} {Φ : ℂ → ℂ → ℂ} : n77_pp_Cusp0W g₀ → n77_pp_KEW Φ →
      n77_pp_KEW (n77_pp_cI g₀ ℓ Φ)
  | PE {ℓ : ℝ} {Φ : ℂ → ℂ → ℂ} : n77_pp_KEW Φ → n77_pp_KEW (n77_pp_cP ℓ Φ)

/-- The kernels: real restrictions of the `n77_pp_KEW` and the monomials. -/
def n77_pp_KerW : Submodule ℂ (ℂ → ℝ → ℂ) :=
  Submodule.span ℂ ({K | ∃ Φ, n77_pp_KEW Φ ∧ K = fun τ (t : ℝ) ↦ Φ τ (t : ℂ)} ∪
    range fun p : ℝ × ℕ ↦ n77_pp_mono p.1 p.2)

/-! ### Bounds for `g⁰` -/

lemma n77_pp_wstrip_aux {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g {τ | 0 < τ.im}) {h κ : ℝ}
    (hh : 0 < h) (hper : ∀ τ : ℂ, 0 < τ.im → g (τ + h) = cexp (2 * π * I * κ) * g τ)
    {δ A : ℝ} (hδ : 0 < δ) : ∃ M, ∀ w : ℂ, δ ≤ w.im → w.im ≤ A → ‖g w‖ ≤ M := by
  have hn1 : ∀ z : ℂ, 0 < z.im → ‖g (z + h)‖ = ‖g z‖ := fun z hz ↦ by
    rw [hper z hz, norm_mul, show 2 * π * I * κ = ((2 * π * κ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have hn : ∀ n : ℕ, ∀ z : ℂ, 0 < z.im → ‖g (z + n * h)‖ = ‖g z‖ := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have : z + ((n + 1 : ℕ) : ℂ) * h = (z + n * h) + h := by push_cast; ring
      rw [this, hn1 _ (by simpa using hz), ih z hz]
  have hz : ∀ n : ℤ, ∀ z : ℂ, 0 < z.im → ‖g (z + n * h)‖ = ‖g z‖ := by
    intro n z hz
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact_mod_cast hn m z hz
    · have := hn m (z - m * h) (by simpa using hz)
      rw [sub_add_cancel] at this
      push_cast
      rw [show z + -(m : ℂ) * h = z - m * h by ring, this]
  set K := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) '' (Icc 0 h ×ˢ Icc δ A)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKH : K ⊆ {τ : ℂ | 0 < τ.im} := by
    rintro _ ⟨p, hp, rfl⟩
    change 0 < ((p.1 : ℂ) + p.2 * I).im
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add]
    exact lt_of_lt_of_le hδ (mem_prod.1 hp).2.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hKH)
  refine ⟨M, fun w hw1 hw2 ↦ ?_⟩
  set n := ⌊w.re / h⌋
  have hfl := Int.floor_le (w.re / h)
  have hfl2 := Int.lt_floor_add_one (w.re / h)
  set w' := w - n * h
  have hw'K : w' ∈ K := by
    refine ⟨(w'.re, w'.im), ⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp⟩
    · simp only [w', sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
        sub_zero]
      rw [le_div_iff₀ hh] at hfl; linarith
    · simp only [w', sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
        sub_zero]
      rw [div_lt_iff₀ hh] at hfl2; linarith
    · simpa [w'] using hw1
    · simpa [w'] using hw2
  have hw' : 0 < w'.im := by simp only [w']; simpa using lt_of_lt_of_le hδ hw1
  have := hz n w' hw'
  rw [(show w' + n * h = w by simp [w'])] at this
  rw [this]
  exact hM w' hw'K

/-- `|g⁰(w)| ≤ C_δ e^{−c Im w}` for `Im w ≥ δ`. -/
lemma n77_pp_wstrip {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, δ ≤ w.im →
      ‖g₀ w‖ ≤ C * Real.exp (-(c * w.im)) := by
  obtain ⟨g, r, a₀, C₁, c₁, A₀, ⟨hd, ⟨h, κ, hh, hper⟩, -⟩, hc₁, hdec, hg₀⟩ := hg
  refine ⟨c₁, hc₁, fun δ hδ ↦ ?_⟩
  obtain ⟨M, hM⟩ := n77_pp_wstrip_aux hd hh hper (A := A₀) hδ
  refine ⟨|C₁| + (|M| + ‖a₀‖) * Real.exp (c₁ * |A₀|), by positivity, fun w hw ↦ ?_⟩
  rw [hg₀]
  have hE := Real.exp_pos (-(c₁ * w.im))
  rcases le_total A₀ w.im with h | h
  · have := hdec w h
    have h2 : 0 ≤ (|M| + ‖a₀‖) * Real.exp (c₁ * |A₀|) * Real.exp (-(c₁ * w.im)) := by
      positivity
    nlinarith [le_abs_self C₁]
  · have h1 : ‖g w - a₀‖ ≤ |M| + ‖a₀‖ := by
      have := hM w hw h
      linarith [norm_sub_le (g w) a₀, le_abs_self M]
    have h2 : 1 ≤ Real.exp (c₁ * |A₀|) * Real.exp (-(c₁ * w.im)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [le_abs_self A₀]
    have h3 : 0 ≤ |C₁| * Real.exp (-(c₁ * w.im)) := by positivity
    nlinarith [norm_nonneg a₀, abs_nonneg M]

lemma n77_pp_cusp0W_diff {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) :
    DifferentiableOn ℂ g₀ {τ | 0 < τ.im} := by
  obtain ⟨g, r, a₀, -, -, -, ⟨hd, -, -⟩, -, -, hg₀⟩ := hg
  rw [show g₀ = fun z ↦ g z - a₀ from funext hg₀]
  exact hd.sub_const _

lemma n77_pp_sin_arg {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {Z : ℂ} (h1 : ε ≤ arg Z)
    (h2 : arg Z ≤ π - ε) : Real.sin ε ≤ Real.sin (arg Z) := by
  rcases le_total (arg Z) (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub (arg Z)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- **The cusp bound** for `g⁰` on a sector at `α` (claim (2) in the proof of Theorem 305 (b)). -/
lemma n77_pp_gb {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) (α : ℚ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∃ C B c : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < c ∧
      ∀ Z : ℂ, Z ≠ 0 → ε ≤ arg Z → arg Z ≤ π - ε →
        ‖g₀ (((α : ℝ) : ℂ) + Z)‖ ≤
          C * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) * Real.exp (-(c * ‖Z‖)) := by
  obtain ⟨cg, hcg, hst⟩ := n77_pp_wstrip hg
  obtain ⟨g, r, a₀, -, -, -, ⟨hd, -, hcusp⟩, -, -, hg₀⟩ := hg
  obtain ⟨D, hD, hmg⟩ := n77_pp_mg_of_cuspGrowth hd.continuousOn hcusp α
  refine ⟨D, hD, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C₁, B₁, hb₁⟩ := hmg ε hε hε2
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := hst (Real.sin ε) hs
  set B := max B₁ 0
  have hB : 0 ≤ B := le_max_right _ _
  set c := cg * Real.sin ε / 2
  have hc : 0 < c := by positivity
  obtain ⟨K, hK, hKb⟩ := n77_pp_rpow_exp_le hB hc
  refine ⟨(|C₁| + ‖a₀‖) * Real.exp c + C₂ * K, B, c, by positivity, hB, hc,
    fun Z hZ h1 h2 ↦ ?_⟩
  have hn : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  have him : Z.im = ‖Z‖ * Real.sin (arg Z) := (Complex.norm_mul_sin_arg Z).symm
  have hsa := n77_pp_sin_arg hε hε2 h1 h2
  have hE1 : 1 ≤ Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
    rw [Real.one_le_exp_iff]
    have : 0 ≤ Z.im := by rw [him]; nlinarith
    positivity
  have hP : 0 < ‖Z‖ ^ (-B) := Real.rpow_pos_of_pos hn _
  have hX0 : 0 ≤ Real.exp (-(c * ‖Z‖)) := (Real.exp_pos _).le
  rw [hg₀]
  rcases le_total ‖Z‖ 1 with hZ1 | hZ1
  · -- inside the cone: modular growth of `g`
    have hcone : Z ∈ n67_c_cone ε := ⟨hZ, h1, h2, hZ1⟩
    have hb := hb₁ Z hcone
    have hexp : Real.exp (D * Real.sin (arg Z) / ‖Z‖) = Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
      congr 1; rw [him]; field_simp
    rw [hexp] at hb
    have hpow : ‖Z‖ ^ (-B₁) ≤ ‖Z‖ ^ (-B) :=
      Real.rpow_le_rpow_of_exponent_ge hn hZ1 (by simp only [B]; linarith [le_max_left B₁ 0])
    have hP1 : 1 ≤ ‖Z‖ ^ (-B) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn hZ1 (by linarith)
    have hec : 1 ≤ Real.exp c * Real.exp (-(c * ‖Z‖)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    have h3 : ‖g (((α : ℝ) : ℂ) + Z) - a₀‖ ≤
        (|C₁| + ‖a₀‖) * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
      have e1 : C₁ * ‖Z‖ ^ (-B₁) * Real.exp (D * Z.im / ‖Z‖ ^ 2) ≤
          |C₁| * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
        gcongr
        · exact (le_abs_self _)
      have e2 : ‖a₀‖ ≤ ‖a₀‖ * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
        have : 1 ≤ ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by nlinarith
        nlinarith [norm_nonneg a₀]
      calc ‖g (((α : ℝ) : ℂ) + Z) - a₀‖ ≤ ‖g (((α : ℝ) : ℂ) + Z)‖ + ‖a₀‖ := norm_sub_le _ _
        _ ≤ _ := by nlinarith
    have hQ : 0 ≤ (|C₁| + ‖a₀‖) * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by positivity
    have hR : 0 ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) *
        Real.exp (-(c * ‖Z‖)) := by positivity
    calc ‖g (((α : ℝ) : ℂ) + Z) - a₀‖
        ≤ (|C₁| + ‖a₀‖) * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) *
          (Real.exp c * Real.exp (-(c * ‖Z‖))) := by nlinarith
      _ ≤ _ := by nlinarith
  · -- far from `α`: exponential decay
    have hIm : ‖Z‖ * Real.sin ε ≤ Z.im := by rw [him]; exact mul_le_mul_of_nonneg_left hsa hn.le
    have hIm1 : Real.sin ε ≤ (((α : ℝ) : ℂ) + Z).im := by
      simp only [add_im, ofReal_im, zero_add]; nlinarith
    have hb := hb₂ _ hIm1
    simp only [add_im, ofReal_im, zero_add, hg₀] at hb
    have hdec : Real.exp (-(cg * Z.im)) ≤ Real.exp (-(c * ‖Z‖)) * Real.exp (-(c * ‖Z‖)) := by
      rw [← Real.exp_add]
      gcongr
      simp only [c]
      nlinarith
    have hKZ : ‖Z‖ ^ B * Real.exp (-(c * ‖Z‖)) ≤ K := hKb _ hn
    have hBB : ‖Z‖ ^ B * ‖Z‖ ^ (-B) = 1 := by
      rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
    have h3 : ‖g (((α : ℝ) : ℂ) + Z) - a₀‖ ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖)) := by
      calc ‖g (((α : ℝ) : ℂ) + Z) - a₀‖ ≤ C₂ * Real.exp (-(cg * Z.im)) := hb
        _ ≤ C₂ * (Real.exp (-(c * ‖Z‖)) * Real.exp (-(c * ‖Z‖))) := by gcongr
        _ = C₂ * ((‖Z‖ ^ B * Real.exp (-(c * ‖Z‖))) * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖))) := by
            rw [mul_comm (‖Z‖ ^ B), mul_assoc, mul_assoc, ← mul_assoc (‖Z‖ ^ B), hBB, one_mul]
        _ ≤ C₂ * (K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖))) := by gcongr
        _ = _ := by ring
    have hQ : 0 ≤ (|C₁| + ‖a₀‖) * Real.exp c * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) *
        Real.exp (-(c * ‖Z‖)) := by positivity
    have hR : C₂ * K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖)) ≤
        C₂ * K * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) * Real.exp (-(c * ‖Z‖)) := by
      have : 0 ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖)) := by positivity
      nlinarith
    nlinarith

end MockTheta.N77

end
