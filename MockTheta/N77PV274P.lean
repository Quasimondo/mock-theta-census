module

public import MockTheta.N77PV274O
import Mathlib.Tactic

/-!
# v274 Theorem 305 (b), second part: depth 1 with arbitrary weakly holomorphic shadows

* `n77_pp_ShW`: the three properties of a shadow factor `g⁰` used in the radial argument
  (holomorphy on `ℍ`, exponential decay on every half-plane `Im w ≥ δ`, modular growth at every
  rational cusp); `n77_pp_cI_RBS` is the radial bound of `I_{g⁰,ℓ}` under them.
* `n77_pp_PoleW`: `g⁰ = g − P − a₀` for a weakly holomorphic `g` with a finite principal part
  `P(τ) = Σ_n a(n) e^{2πi(n+κ)τ/h}` (`n + κ < 0`) at `∞`; `n77_pp_poleW_shW`.
* `n77_pp_Kp`: the antiderivatives `e^{−2πiλτ} ∫_{t₀}^{t} u^{−ℓ} e^{−4πλu} du` (`λ < 0`) of the
  principal-part terms; they are bounded by `C |X|^{−|ℓ|}` on the cone (`n77_pp_Kp_mg`).
* `n77_pp_theorem305b_depth1`, `n77_pp_theorem305b_whole` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric QSeries.Analytic
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-- Properties of a shadow factor `g⁰` used in the radial argument. -/
def n77_pp_ShW (g₀ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g₀ {τ | 0 < τ.im} ∧
    (∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, δ ≤ w.im →
      ‖g₀ w‖ ≤ C * Real.exp (-(c * w.im))) ∧
    ∀ α : ℚ, n77_pp_MGat α g₀

lemma n77_pp_gbS {g₀ : ℂ → ℂ} (hg : n77_pp_ShW g₀) (α : ℚ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∃ C B c : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < c ∧
      ∀ Z : ℂ, Z ≠ 0 → ε ≤ arg Z → arg Z ≤ π - ε →
        ‖g₀ (((α : ℝ) : ℂ) + Z)‖ ≤
          C * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) * Real.exp (-(c * ‖Z‖)) := by
  obtain ⟨-, ⟨cg, hcg, hst⟩, hmg⟩ := hg
  obtain ⟨D, hD, hmg⟩ := hmg α
  refine ⟨D, hD, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C₁, B₁, hb₁⟩ := hmg ε hε hε2
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  obtain ⟨C₂, hC₂, hb₂⟩ := hst (Real.sin ε) hs
  set B := max B₁ 0
  have hB : 0 ≤ B := le_max_right _ _
  set c := cg * Real.sin ε / 2
  have hc : 0 < c := by positivity
  obtain ⟨K, hK, hKb⟩ := n77_pp_rpow_exp_le hB hc
  refine ⟨|C₁| * Real.exp c + C₂ * K, B, c, by positivity, hB, hc, fun Z hZ h1 h2 ↦ ?_⟩
  have hn : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  have him : Z.im = ‖Z‖ * Real.sin (arg Z) := (Complex.norm_mul_sin_arg Z).symm
  have hsa := n77_pp_sin_arg hε hε2 h1 h2
  have hE1 : 1 ≤ Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
    rw [Real.one_le_exp_iff]
    have : 0 ≤ Z.im := by rw [him]; nlinarith
    positivity
  have hP : 0 < ‖Z‖ ^ (-B) := Real.rpow_pos_of_pos hn _
  have hX0 : 0 ≤ Real.exp (-(c * ‖Z‖)) := (Real.exp_pos _).le
  rcases le_total ‖Z‖ 1 with hZ1 | hZ1
  · have hcone : Z ∈ n67_c_cone ε := ⟨hZ, h1, h2, hZ1⟩
    have hb := hb₁ Z hcone
    have hexp : Real.exp (D * Real.sin (arg Z) / ‖Z‖) = Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
      congr 1; rw [him]; field_simp
    simp only at hb
    rw [hexp] at hb
    have hpow : ‖Z‖ ^ (-B₁) ≤ ‖Z‖ ^ (-B) :=
      Real.rpow_le_rpow_of_exponent_ge hn hZ1 (by simp only [B]; linarith [le_max_left B₁ 0])
    have hec : 1 ≤ Real.exp c * Real.exp (-(c * ‖Z‖)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    have h3 : ‖g₀ (((α : ℝ) : ℂ) + Z)‖ ≤ |C₁| * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by
      refine hb.trans ?_
      gcongr
      exact le_abs_self _
    have hQ : 0 ≤ |C₁| * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) := by positivity
    have hR : 0 ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) *
        Real.exp (-(c * ‖Z‖)) := by positivity
    calc ‖g₀ (((α : ℝ) : ℂ) + Z)‖
        ≤ |C₁| * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) *
          (Real.exp c * Real.exp (-(c * ‖Z‖))) := by nlinarith
      _ ≤ _ := by nlinarith
  · have hIm : ‖Z‖ * Real.sin ε ≤ Z.im := by rw [him]; exact mul_le_mul_of_nonneg_left hsa hn.le
    have hIm1 : Real.sin ε ≤ (((α : ℝ) : ℂ) + Z).im := by
      simp only [add_im, ofReal_im, zero_add]; nlinarith
    have hb := hb₂ _ hIm1
    simp only [add_im, ofReal_im, zero_add] at hb
    have hdec : Real.exp (-(cg * Z.im)) ≤ Real.exp (-(c * ‖Z‖)) * Real.exp (-(c * ‖Z‖)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [c]; nlinarith)
    have hKZ : ‖Z‖ ^ B * Real.exp (-(c * ‖Z‖)) ≤ K := hKb _ hn
    have hBB : ‖Z‖ ^ B * ‖Z‖ ^ (-B) = 1 := by
      rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
    have h3 : ‖g₀ (((α : ℝ) : ℂ) + Z)‖ ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖)) := by
      calc ‖g₀ (((α : ℝ) : ℂ) + Z)‖ ≤ C₂ * Real.exp (-(cg * Z.im)) := hb
        _ ≤ C₂ * (Real.exp (-(c * ‖Z‖)) * Real.exp (-(c * ‖Z‖))) := by gcongr
        _ = C₂ * ((‖Z‖ ^ B * Real.exp (-(c * ‖Z‖))) * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖))) := by
            rw [mul_comm (‖Z‖ ^ B), mul_assoc, mul_assoc, ← mul_assoc (‖Z‖ ^ B), hBB, one_mul]
        _ ≤ C₂ * (K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖))) := by gcongr
        _ = _ := by ring
    have hQ : 0 ≤ |C₁| * Real.exp c * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) *
        Real.exp (-(c * ‖Z‖)) := by positivity
    calc ‖g₀ (((α : ℝ) : ℂ) + Z)‖ ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (-(c * ‖Z‖)) := h3
      _ ≤ C₂ * K * ‖Z‖ ^ (-B) * Real.exp (D * Z.im / ‖Z‖ ^ 2) * Real.exp (-(c * ‖Z‖)) := by
          have : 0 ≤ C₂ * K * ‖Z‖ ^ (-B) := by positivity
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right this hE1) hX0
      _ ≤ _ := by nlinarith

lemma n77_pp_gs_diffS {g₀ : ℂ → ℂ} (hg : n77_pp_ShW g₀) {τ : ℂ} :
    DifferentiableOn ℂ (n77_pp_gs g₀ τ) (n77_pp_Om τ) := by
  intro u hu
  have hw : 0 < (conj (τ - 2 * I * u)).im := by
    simp only [n77_pp_Om, mem_ofPred_eq] at hu
    simp; linarith
  have h1 : DifferentiableAt ℂ g₀ (conj (τ - 2 * I * u)) :=
    hg.1.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hw)
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  have h3 : DifferentiableAt ℂ (fun u : ℂ ↦ τ - 2 * I * u) u := by fun_prop
  exact (h2.comp u h3).differentiableWithinAt

lemma n77_pp_gs_boundS {g₀ : ℂ → ℂ} (hg : n77_pp_ShW g₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (τ : ℂ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ,
      τ.im + δ ≤ 2 * u.re → ‖n77_pp_gs g₀ τ u‖ ≤ C * Real.exp (-(c * (2 * u.re - τ.im))) := by
  obtain ⟨c, hc, hb⟩ := hg.2.1
  refine ⟨c, hc, fun τ δ hδ ↦ ?_⟩
  obtain ⟨C, hC, hCb⟩ := hb δ hδ
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have him : (conj (τ - 2 * I * u)).im = 2 * u.re - τ.im := by simp; ring
  rw [n77_pp_gs, Complex.norm_conj, ← him]
  exact hCb _ (by rw [him]; linarith)

lemma n77_pp_cI_integrandS {g₀ : ℂ → ℂ} (hg : n77_pp_ShW g₀) (ℓ : ℝ) {Φ : ℂ → ℂ → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hΦ : n77_pp_UG c Φ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ τ : ℂ, 0 < τ.im →
      DifferentiableOn ℂ (fun u ↦ u ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ u * Φ τ u) (n77_pp_Om τ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
        ‖u ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ u * Φ τ u‖ ≤
          C * (1 + ‖u‖) ^ A * Real.exp (-(κ * (2 * u.re - τ.im))) := by
  obtain ⟨cg, hcg, hgb⟩ := n77_pp_gs_boundS hg
  refine ⟨cg + c, by linarith, fun τ hτ ↦ ⟨((n77_pp_cpow_diff hτ _).mul
    (n77_pp_gs_diffS hg)).mul (hΦ.1 τ hτ), fun δ hδ ↦ ?_⟩⟩
  obtain ⟨Cg, hCg, hCgb⟩ := hgb τ δ hδ
  obtain ⟨C, A, hC, hA, hCb⟩ := hΦ.2 τ hτ δ hδ
  refine ⟨(1 + (δ / 2) ^ (-ℓ)) * Cg * C, |(-ℓ)| + A, by positivity, by positivity,
    fun u hu ↦ ?_⟩
  have h1 := n77_pp_cpow_bound hτ hδ (-ℓ) u hu
  push_cast at h1
  rw [norm_mul, norm_mul, Real.rpow_add (by positivity)]
  have he : Real.exp (-((cg + c) * (2 * u.re - τ.im))) =
      Real.exp (-(cg * (2 * u.re - τ.im))) * Real.exp (-(c * (2 * u.re - τ.im))) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  calc ‖u ^ (-(ℓ : ℂ))‖ * ‖n77_pp_gs g₀ τ u‖ * ‖Φ τ u‖
      ≤ ((1 + (δ / 2) ^ (-ℓ)) * (1 + ‖u‖) ^ |(-ℓ)|) *
        (Cg * Real.exp (-(cg * (2 * u.re - τ.im)))) *
        (C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))) := by
        gcongr
        · exact hCgb u hu
        · exact hCb u hu
    _ = _ := by ring

lemma n77_pp_cI_RBS {g₀ : ℂ → ℂ} (hg : n77_pp_ShW g₀) (ℓ : ℝ) (α : ℚ) {Φ : ℂ → ℂ → ℂ}
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hΦu : n77_pp_UG c₀ Φ) {P : Prop} (hΦr : n77_pp_RB α P Φ) :
    n77_pp_RB α True (n77_pp_cI g₀ ℓ Φ) := by
  obtain ⟨Dg, hDg, hgb⟩ := n77_pp_gbS hg α
  obtain ⟨D₀, hD₀, hr⟩ := hΦr
  obtain ⟨κ, hκ, hint⟩ := n77_pp_cI_integrandS hg ℓ hc₀ hΦu
  refine ⟨Dg + D₀, by positivity, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨Cg, Bg, cg, hCg, hBg, hcg, hgb'⟩ := hgb ε hε hε2
  obtain ⟨C₀, A₀, c0, hC₀, hA₀, hc0, -, hr'⟩ := hr ε hε hε2
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  set lam := Real.sin ε / 2
  have hl : 0 < lam := by positivity
  set A := |ℓ| + Bg + A₀
  have hA : 0 ≤ A := by positivity
  obtain ⟨Kint, hKint, hKb⟩ := n77_pp_ray_int_bound hA hcg
  refine ⟨2 * (lam ^ (-|ℓ|) * Cg * C₀ * 16) * Kint, A, cg, by positivity, hA, hcg.le,
    fun _ ↦ hcg, fun X hX R₀ hR₀ ↦ ?_⟩
  obtain ⟨hy0, hρ₀, hre, -, -, hvre, hvn, -⟩ := n77_pp_rad_facts hε hε2 hX hR₀ (α : ℝ)
  obtain ⟨hn, -⟩ := n67_c_cone_facts hε hε2 hX
  set τ : ℂ := ((α : ℝ) : ℂ) + X
  have hτ : 0 < τ.im := by simp [τ, hy0]
  have hτim : τ.im = X.im := by simp [τ]
  set v := n77_pp_v X
  set u₀ : ℂ := (X.im : ℂ) + R₀ * v
  set ρ₀ := ‖X‖ + 2 * R₀
  set F : ℂ → ℂ := fun u ↦ u ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ u * Φ τ u
  obtain ⟨hFd, hFb⟩ := hint τ hτ
  obtain ⟨hfi, hrot⟩ := n77_pp_rot hτ hκ hFd hFb (u₀ := u₀) (v := v) (by rw [hτim]; exact hre)
    hs (Real.sin_le_one ε) hvre hvn
  set q₀ := X.im / (‖X‖ * ρ₀)
  obtain ⟨M, hMdef⟩ : ∃ M, M = lam ^ (-|ℓ|) * Cg * C₀ * 16 * Real.exp ((Dg + D₀) * q₀) :=
    ⟨_, rfl⟩
  have hbound : ∀ r : ℝ, 0 < r → ‖F (u₀ + r * v) * v‖ ≤
      M * n77_pp_S A (ρ₀ + 2 * r) * Real.exp (-(cg * (ρ₀ + 2 * r))) := by
    intro r hr
    have hR : 0 ≤ R₀ + r := by linarith
    obtain ⟨-, hρ, -, hl1, hl2, -, -, Z, hZ, hZ0, hZn, hZ1, hZ2, hZq⟩ :=
      n77_pp_rad_facts hε hε2 hX hR (α : ℝ)
    have hu : u₀ + r * v = (X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v := by
      simp only [u₀]; push_cast; ring
    have hρe : ‖X‖ + 2 * (R₀ + r) = ρ₀ + 2 * r := by simp only [ρ₀]; ring
    rw [hρe] at hρ hl1 hl2 hZn hZq
    rw [norm_mul, hvn, mul_one, hu]
    simp only [F, norm_mul]
    -- the three factors
    have f1 : ‖((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v) ^ (-(ℓ : ℂ))‖ ≤
        lam ^ (-|ℓ|) * n77_pp_S |ℓ| (ρ₀ + 2 * r) := by
      rw [show -(ℓ : ℂ) = ((-ℓ : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
      have := n77_pp_pow_between (x := -ℓ) hl hρ hl1 hl2
      rwa [abs_neg] at this
    have f2 : ‖n77_pp_gs g₀ τ ((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v)‖ ≤
        Cg * n77_pp_S Bg (ρ₀ + 2 * r) * Real.exp (Dg * q₀) *
          Real.exp (-(cg * (ρ₀ + 2 * r))) := by
      rw [n77_pp_gs, Complex.norm_conj, hZ]
      refine (hgb' Z hZ0 hZ1 hZ2).trans ?_
      rw [mul_div_assoc, hZq, hZn]
      have hp : (ρ₀ + 2 * r) ^ (-Bg) ≤ n77_pp_S Bg (ρ₀ + 2 * r) :=
        n77_pp_rpow_le_S hρ (by rw [abs_neg, abs_of_nonneg hBg])
      have hq := n77_pp_exp_mono_q (q := X.im / (‖X‖ * (ρ₀ + 2 * r))) (q₀ := q₀) hDg
        (n77_pp_q_le hy0.le hn hρ₀ (by linarith))
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp hCg) hq
        (Real.exp_pos _).le (mul_nonneg hCg (n77_pp_S_nonneg hρ))) (Real.exp_pos _).le
    have f3 : ‖Φ τ ((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v)‖ ≤
        C₀ * n77_pp_S A₀ (ρ₀ + 2 * r) * Real.exp (D₀ * q₀) := by
      have h := hr' X hX (R₀ + r) hR
      rw [hρe] at h
      refine h.trans ?_
      have hq := n77_pp_exp_mono_q (q := X.im / (‖X‖ * (ρ₀ + 2 * r))) (q₀ := q₀) hD₀
        (n77_pp_q_le hy0.le hn hρ₀ (by linarith))
      have he : Real.exp (-(c0 * (R₀ + r))) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have hD0 : D₀ * X.im / (‖X‖ * (ρ₀ + 2 * r)) = D₀ * (X.im / (‖X‖ * (ρ₀ + 2 * r))) := by
        ring
      rw [hD0]
      have hS := n77_pp_S_nonneg (A := A₀) hρ
      calc C₀ * n77_pp_S A₀ (ρ₀ + 2 * r) * Real.exp (D₀ * (X.im / (‖X‖ * (ρ₀ + 2 * r)))) *
            Real.exp (-(c0 * (R₀ + r)))
          ≤ C₀ * n77_pp_S A₀ (ρ₀ + 2 * r) * Real.exp (D₀ * q₀) * 1 := by gcongr
        _ = _ := by ring
    have hS1 := n77_pp_S_mul (A := |ℓ|) (B := Bg) hρ (abs_nonneg _) hBg
    have hS2 := n77_pp_S_mul (A := |ℓ| + Bg) (B := A₀) hρ (by positivity) hA₀
    have hSl := n77_pp_S_nonneg (A := |ℓ|) hρ
    have hSB := n77_pp_S_nonneg (A := Bg) hρ
    have hSA := n77_pp_S_nonneg (A := A₀) hρ
    have hSlB := n77_pp_S_nonneg (A := |ℓ| + Bg) hρ
    have hexp : Real.exp ((Dg + D₀) * q₀) = Real.exp (Dg * q₀) * Real.exp (D₀ * q₀) := by
      rw [← Real.exp_add]; ring_nf
    have hS3 : n77_pp_S |ℓ| (ρ₀ + 2 * r) * n77_pp_S Bg (ρ₀ + 2 * r) *
        n77_pp_S A₀ (ρ₀ + 2 * r) ≤ 16 * n77_pp_S A (ρ₀ + 2 * r) := by
      calc n77_pp_S |ℓ| (ρ₀ + 2 * r) * n77_pp_S Bg (ρ₀ + 2 * r) * n77_pp_S A₀ (ρ₀ + 2 * r)
          ≤ (4 * n77_pp_S (|ℓ| + Bg) (ρ₀ + 2 * r)) * n77_pp_S A₀ (ρ₀ + 2 * r) :=
            mul_le_mul_of_nonneg_right hS1 hSA
        _ = 4 * (n77_pp_S (|ℓ| + Bg) (ρ₀ + 2 * r) * n77_pp_S A₀ (ρ₀ + 2 * r)) := by ring
        _ ≤ 4 * (4 * n77_pp_S A (ρ₀ + 2 * r)) := by linarith
        _ = _ := by ring
    calc ‖((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v) ^ (-(ℓ : ℂ))‖ *
          ‖n77_pp_gs g₀ τ ((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v)‖ *
          ‖Φ τ ((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v)‖
        ≤ (lam ^ (-|ℓ|) * n77_pp_S |ℓ| (ρ₀ + 2 * r)) *
          (Cg * n77_pp_S Bg (ρ₀ + 2 * r) * Real.exp (Dg * q₀) *
            Real.exp (-(cg * (ρ₀ + 2 * r)))) *
          (C₀ * n77_pp_S A₀ (ρ₀ + 2 * r) * Real.exp (D₀ * q₀)) := by gcongr
      _ = lam ^ (-|ℓ|) * Cg * C₀ * Real.exp (Dg * q₀) * Real.exp (D₀ * q₀) *
          (n77_pp_S |ℓ| (ρ₀ + 2 * r) * n77_pp_S Bg (ρ₀ + 2 * r) * n77_pp_S A₀ (ρ₀ + 2 * r)) *
          Real.exp (-(cg * (ρ₀ + 2 * r))) := by ring
      _ ≤ lam ^ (-|ℓ|) * Cg * C₀ * Real.exp (Dg * q₀) * Real.exp (D₀ * q₀) *
          (16 * n77_pp_S A (ρ₀ + 2 * r)) * Real.exp (-(cg * (ρ₀ + 2 * r))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 (by positivity))
            (Real.exp_pos _).le
      _ = _ := by rw [hMdef, hexp]; ring
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  have hI := hKb ρ₀ M (fun r ↦ F (u₀ + r * v) * v) hρ₀ hM hfi hbound
  have hval : n77_pp_cI g₀ ℓ Φ τ u₀ = 2 * I * ∫ r in Ioi (0 : ℝ), F (u₀ + r * v) * v := by
    rw [← hrot]; rfl
  rw [hval, norm_mul, norm_mul, Complex.norm_I, mul_one,
    show ‖(2 : ℂ)‖ = 2 by simp]
  have hexp2 : Real.exp (-(cg / 2 * ρ₀)) ≤ Real.exp (-(cg * R₀)) := by
    have : ρ₀ = ‖X‖ + 2 * R₀ := rfl
    exact Real.exp_le_exp.2 (by nlinarith [norm_nonneg X])
  have hSρ := n77_pp_S_nonneg (A := A) hρ₀
  have hq0 : Real.exp ((Dg + D₀) * q₀) = Real.exp ((Dg + D₀) * X.im / (‖X‖ * ρ₀)) := by
    simp only [q₀]; ring_nf
  calc 2 * ‖∫ r in Ioi (0 : ℝ), F (u₀ + r * v) * v‖
      ≤ 2 * (M * Kint * n77_pp_S A ρ₀ * Real.exp (-(cg / 2 * ρ₀))) := by gcongr
    _ ≤ 2 * (M * Kint * n77_pp_S A ρ₀ * Real.exp (-(cg * R₀))) := by gcongr
    _ = _ := by rw [hMdef, hq0]; ring


/-- A radial bound gives modular growth of the kernel at `u = Im τ`. -/
lemma n77_pp_RB_mg {α : ℚ} {P : Prop} {Φ : ℂ → ℂ → ℂ} (hr : n77_pp_RB α P Φ) :
    n77_pp_MGat α fun τ ↦ Φ τ (τ.im : ℂ) := by
  obtain ⟨D, hD, hr⟩ := hr
  refine ⟨D, hD, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C, A, c, hC, hA, -, -, hb⟩ := hr ε hε hε2
  refine ⟨2 * C, A, fun X hX ↦ ?_⟩
  obtain ⟨hn, h1, hs, hsa, him, hy, -⟩ := n67_c_cone_facts hε hε2 hX
  have h := hb X hX 0 le_rfl
  simp only [ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, Real.exp_zero,
    mul_one] at h
  have hτ : (((α : ℝ) : ℂ) + X).im = X.im := by simp
  change ‖Φ (((α : ℝ) : ℂ) + X) ((((α : ℝ) : ℂ) + X).im : ℂ)‖ ≤ _
  rw [hτ]
  refine h.trans ?_
  have hS : n77_pp_S A ‖X‖ ≤ 2 * ‖X‖ ^ (-A) := by
    simp only [n77_pp_S]
    have : ‖X‖ ^ A ≤ ‖X‖ ^ (-A) := Real.rpow_le_rpow_of_exponent_ge hn h1 (by linarith)
    linarith
  have he : D * X.im / (‖X‖ * ‖X‖) = D * Real.sin (arg X) / ‖X‖ := by
    rw [him]; field_simp
  rw [he]
  have hE := Real.exp_pos (D * Real.sin (arg X) / ‖X‖)
  calc C * n77_pp_S A ‖X‖ * Real.exp (D * Real.sin (arg X) / ‖X‖)
      ≤ C * (2 * ‖X‖ ^ (-A)) * Real.exp (D * Real.sin (arg X) / ‖X‖) := by gcongr
    _ = _ := by ring

/-- A function bounded on `{0 < Im X ≤ 1}` near `α` has modular growth at `α`. -/
lemma n77_pp_mg_bdd {α : ℝ} {f : ℂ → ℂ} {M : ℝ}
    (h : ∀ X : ℂ, 0 < X.im → X.im ≤ 1 → ‖f (α + X)‖ ≤ M) : n77_pp_MGat α f := by
  refine ⟨0, le_rfl, fun ε hε hε2 ↦ ⟨M, 0, fun X hX ↦ ?_⟩⟩
  obtain ⟨hn, -, hs, -, -, hy, hy1, -⟩ := n67_c_cone_facts hε hε2 hX
  have := h X (lt_of_lt_of_le (mul_pos hn hs) hy) hy1
  simpa using this

/-! ### Shadows with a pole at `∞` -/

/-- The principal part `Σ_{n ∈ S} a(n) e^{2πi(n+κ)τ/h}`. -/
def n77_pp_pp (S : Finset ℤ) (a : ℤ → ℂ) (h κ : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ S, a n * cexp (2 * π * I * (((n + κ) / h : ℝ) : ℂ) * z)

/-- `g⁰ = g − P − a₀` for a weakly holomorphic `g` (holomorphic on `ℍ`, periodic with a
character, linear exponential growth at every cusp) with principal part `P` at `∞`. -/
def n77_pp_PoleW (g₀ : ℂ → ℂ) : Prop :=
  ∃ (g : ℂ → ℂ) (r h κ : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (a₀ : ℂ) (C c A : ℝ),
    DifferentiableOn ℂ g {τ | 0 < τ.im} ∧ n77_nn_cuspGrowth r g ∧ 0 < h ∧
    (∀ τ : ℂ, 0 < τ.im → g (τ + h) = cexp (2 * π * I * κ) * g τ) ∧
    (∀ n ∈ S, (n : ℝ) + κ < 0) ∧ 0 < c ∧
    (∀ z : ℂ, A ≤ z.im → ‖g z - n77_pp_pp S a h κ z - a₀‖ ≤ C * Real.exp (-(c * z.im))) ∧
    ∀ z, g₀ z = g z - n77_pp_pp S a h κ z - a₀

lemma n77_pp_pp_bound {S : Finset ℤ} {a : ℤ → ℂ} {h κ : ℝ} (hh : 0 < h)
    (hS : ∀ n ∈ S, (n : ℝ) + κ < 0) {A : ℝ} :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ A → ‖n77_pp_pp S a h κ z‖ ≤ M := by
  refine ⟨∑ n ∈ S, ‖a n‖ * Real.exp (-(2 * π * ((n + κ) / h)) * A), fun z h0 hA' ↦ ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have hre : (2 * π * I * (((n + κ) / h : ℝ) : ℂ) * z).re = -(2 * π * ((n + κ) / h)) * z.im := by
    simp
  rw [hre]
  have : 0 ≤ -(2 * π * ((n + κ) / h)) := by
    have := div_neg_of_neg_of_pos (hS n hn) hh
    nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hA' this

lemma n77_pp_poleW_shW {g₀ : ℂ → ℂ} (hg : n77_pp_PoleW g₀) : n77_pp_ShW g₀ := by
  obtain ⟨g, r, h, κ, S, a, a₀, C₁, c₁, A₀, hd, hcusp, hh, hper, hS, hc₁, hdec, hg₀⟩ := hg
  have hgf : g₀ = fun z ↦ g z - n77_pp_pp S a h κ z - a₀ := funext hg₀
  have hpd : Differentiable ℂ (n77_pp_pp S a h κ) := by
    unfold n77_pp_pp; fun_prop
  refine ⟨?_, ?_, fun α ↦ ?_⟩
  · rw [hgf]; exact (hd.sub hpd.differentiableOn).sub_const _
  · refine ⟨c₁, hc₁, fun δ hδ ↦ ?_⟩
    obtain ⟨M, hM⟩ := n77_pp_wstrip_aux hd hh hper (A := A₀) hδ
    obtain ⟨Mp, hMp⟩ := n77_pp_pp_bound (a := a) (A := max A₀ 0) hh hS
    refine ⟨|C₁| + (|M| + |Mp| + ‖a₀‖) * Real.exp (c₁ * |A₀|), by positivity, fun w hw ↦ ?_⟩
    rw [hg₀]
    have hE := Real.exp_pos (-(c₁ * w.im))
    rcases le_total A₀ w.im with hA | hA
    · have := hdec w hA
      have : |C₁| * Real.exp (-(c₁ * w.im)) ≥ C₁ * Real.exp (-(c₁ * w.im)) := by
        gcongr; exact le_abs_self _
      have : 0 ≤ (|M| + |Mp| + ‖a₀‖) * Real.exp (c₁ * |A₀|) * Real.exp (-(c₁ * w.im)) := by
        positivity
      nlinarith
    · have hw0 : 0 < w.im := by linarith
      have h1 : ‖g w‖ ≤ |M| := (hM w hw hA).trans (le_abs_self _)
      have h2 : ‖n77_pp_pp S a h κ w‖ ≤ |Mp| :=
        (hMp w hw0.le (hA.trans (le_max_left _ _))).trans (le_abs_self _)
      have h3 : 1 ≤ Real.exp (c₁ * |A₀|) * Real.exp (-(c₁ * w.im)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [le_abs_self A₀]
      have h4 : ‖g w - n77_pp_pp S a h κ w - a₀‖ ≤ |M| + |Mp| + ‖a₀‖ := by
        calc _ ≤ ‖g w - n77_pp_pp S a h κ w‖ + ‖a₀‖ := norm_sub_le _ _
          _ ≤ ‖g w‖ + ‖n77_pp_pp S a h κ w‖ + ‖a₀‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ _ := by linarith
      have h5 : 0 ≤ |M| + |Mp| + ‖a₀‖ := by positivity
      have h6 : 0 ≤ |C₁| * Real.exp (-(c₁ * w.im)) := by positivity
      nlinarith
  · have h1 := n77_pp_mg_of_cuspGrowth hd.continuousOn hcusp α
    obtain ⟨Mp, hMp⟩ := n77_pp_pp_bound (a := a) (A := 1) hh hS
    have h2 : n77_pp_MGat α (n77_pp_pp S a h κ) := by
      refine n77_pp_mg_bdd (M := Mp) fun X hX hX1 ↦ hMp _ ?_ ?_ <;> simp [hX.le, hX1]
    have h3 : n77_pp_MGat α fun _ ↦ a₀ :=
      n77_pp_mg_bdd (M := ‖a₀‖) fun _ _ _ ↦ le_rfl
    rw [hgf]
    have := n67_c_mg_add (n67_c_mg_add h1 (n67_c_mg_neg h2)) (n67_c_mg_neg h3)
    simp only [sub_eq_add_neg]
    exact this

/-! ### The antiderivatives of the principal-part terms -/

/-- `e^{−2πiλτ} ∫_{t₀}^{t} u^{−ℓ} e^{−4πλu} du`: for `λ = (n + κ)/h < 0` this is the regularised
`τ̄`-antiderivative of `y^{−ℓ} \overline{e^{2πiλτ}}` (`∂_τ̄` of it at `t = y` is
`(i/2) y^{−ℓ} e^{−2πiλτ̄}`), up to a multiple of `e^{−2πiλτ}` fixed by `t₀`. -/
def n77_pp_Kp (lam ℓ t₀ : ℝ) : ℂ → ℝ → ℂ := fun τ t ↦
  cexp (-(2 * π * I * lam * τ)) * ((∫ u in t₀..t, u ^ (-ℓ) * Real.exp (-(4 * π * lam * u)) : ℝ) : ℂ)

lemma n77_pp_rpow_two_sided {ℓ m Mx u : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hMx : 1 ≤ Mx)
    (hu : m ≤ u) (hu2 : u ≤ Mx) : u ^ (-ℓ) ≤ m ^ (-|ℓ|) * Mx ^ |ℓ| := by
  have hu0 : 0 < u := lt_of_lt_of_le hm hu
  have hM1 : 1 ≤ Mx ^ |ℓ| := Real.one_le_rpow hMx (abs_nonneg _)
  have hm1' : 1 ≤ m ^ (-|ℓ|) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm hm1 (by linarith [abs_nonneg ℓ])
  rcases le_total 0 ℓ with hl | hl
  · have : u ^ (-ℓ) ≤ m ^ (-ℓ) := Real.rpow_le_rpow_of_nonpos hm hu (by linarith)
    rw [abs_of_nonneg hl]
    rw [abs_of_nonneg hl] at hM1
    have : 0 ≤ m ^ (-ℓ) := by positivity
    nlinarith
  · have : u ^ (-ℓ) ≤ Mx ^ (-ℓ) := Real.rpow_le_rpow hu0.le hu2 (by linarith)
    rw [abs_of_nonpos hl]
    rw [abs_of_nonpos hl] at hm1'
    have : 0 ≤ Mx ^ (-ℓ) := by positivity
    nlinarith

lemma n77_pp_Kp_mg {lam ℓ t₀ : ℝ} (hl : lam < 0) (ht₀ : 0 < t₀) (α : ℚ) :
    n77_pp_MGat α fun τ ↦ n77_pp_Kp lam ℓ t₀ τ τ.im := by
  refine ⟨0, le_rfl, fun ε hε hε2 ↦ ?_⟩
  set Mx := max 1 t₀
  have hMx : 1 ≤ Mx := le_max_left _ _
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  set E := Real.exp (-(4 * π * lam * Mx))
  refine ⟨Mx ^ |ℓ| * E * Mx * (Real.sin ε ^ (-|ℓ|) + t₀ ^ (-|ℓ|)), |ℓ|, fun X hX ↦ ?_⟩
  obtain ⟨hn, h1, -, -, -, hy, hy1, -⟩ := n67_c_cone_facts hε hε2 hX
  set y := X.im
  have hy0 : 0 < y := lt_of_lt_of_le (mul_pos hn hs) hy
  have hτ : (((α : ℝ) : ℂ) + X).im = y := by simp [y]
  simp only [n77_pp_Kp]
  rw [hτ, norm_mul, Complex.norm_exp, Complex.norm_real]
  have hre : (-(2 * π * I * lam * (((α : ℝ) : ℂ) + X))).re = 2 * π * lam * y := by
    simp [y]
  rw [hre]
  have he1 : Real.exp (2 * π * lam * y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_pos Real.pi_pos hy0
    nlinarith
  set m := min t₀ y
  have hm : 0 < m := lt_min ht₀ hy0
  have hm1 : m ≤ 1 := (min_le_right _ _).trans hy1
  have hbd : ∀ u ∈ Ι t₀ y, ‖u ^ (-ℓ) * Real.exp (-(4 * π * lam * u))‖ ≤
      m ^ (-|ℓ|) * Mx ^ |ℓ| * E := by
    intro u hu
    rw [Set.mem_uIoc] at hu
    have hmu : m ≤ u := by
      rcases hu with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (min_le_left _ _).trans h1.le
      · exact (min_le_right _ _).trans h1.le
    have huM : u ≤ Mx := by
      rcases hu with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2.trans (hy1.trans hMx)
      · exact h2.trans (le_max_right _ _)
    have hu0 : 0 < u := lt_of_lt_of_le hm hmu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 := n77_pp_rpow_two_sided (ℓ := ℓ) hm hm1 hMx hmu huM
    have h3 : Real.exp (-(4 * π * lam * u)) ≤ E :=
      Real.exp_le_exp.2 (by have := mul_pos Real.pi_pos (neg_pos.2 hl); nlinarith)
    exact mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |y - t₀| ≤ Mx := by
    rw [abs_le]; constructor <;> linarith [le_max_right 1 t₀]
  have hmX : m ^ (-|ℓ|) ≤ ‖X‖ ^ (-|ℓ|) * (Real.sin ε ^ (-|ℓ|) + t₀ ^ (-|ℓ|)) := by
    have hX1 : 1 ≤ ‖X‖ ^ (-|ℓ|) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn h1 (by linarith [abs_nonneg ℓ])
    have hA : 0 ≤ Real.sin ε ^ (-|ℓ|) := by positivity
    have hB : 0 ≤ t₀ ^ (-|ℓ|) := by positivity
    rcases le_total t₀ y with h | h
    · rw [show m = t₀ from min_eq_left h]
      nlinarith
    · rw [show m = y from min_eq_right h]
      have : y ^ (-|ℓ|) ≤ (‖X‖ * Real.sin ε) ^ (-|ℓ|) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith [abs_nonneg ℓ])
      rw [Real.mul_rpow hn.le hs.le] at this
      have : 0 ≤ ‖X‖ ^ (-|ℓ|) := by positivity
      nlinarith
  have hI0 := norm_nonneg (∫ u in t₀..y, u ^ (-ℓ) * Real.exp (-(4 * π * lam * u)))
  have hM0 : 0 ≤ m ^ (-|ℓ|) * Mx ^ |ℓ| * E := by positivity
  calc Real.exp (2 * π * lam * y) * ‖∫ u in t₀..y, u ^ (-ℓ) * Real.exp (-(4 * π * lam * u))‖
      ≤ 1 * (m ^ (-|ℓ|) * Mx ^ |ℓ| * E * Mx) := by
        refine mul_le_mul he1 (hI.trans ?_) hI0 zero_le_one
        exact mul_le_mul_of_nonneg_left hlen hM0
    _ = Mx ^ |ℓ| * E * Mx * m ^ (-|ℓ|) := by ring
    _ ≤ Mx ^ |ℓ| * E * Mx * (‖X‖ ^ (-|ℓ|) * (Real.sin ε ^ (-|ℓ|) + t₀ ^ (-|ℓ|))) :=
        mul_le_mul_of_nonneg_left hmX (by positivity)
    _ = _ := by simp only [zero_mul, zero_div, Real.exp_zero]; ring

/-! ### Depth one -/

/-- Depth-one kernels for arbitrary weakly holomorphic shadows: monomials, the integrals
`I_{g⁰,ℓ}[t^a (log t)^m]` with `g⁰ = g − P − a₀`, and the principal-part antiderivatives. -/
def n77_pp_KerPW : Submodule ℂ (ℂ → ℝ → ℂ) :=
  Submodule.span ℂ ((range (fun p : ℝ × ℕ ↦ n77_pp_mono p.1 p.2) ∪
    {K | ∃ (g₀ : ℂ → ℂ) (ℓ a : ℝ) (m : ℕ), n77_pp_PoleW g₀ ∧
      K = fun τ (t : ℝ) ↦ n77_pp_cI g₀ ℓ (n77_pp_cmono a m) τ (t : ℂ)}) ∪
    {K | ∃ lam ℓ t₀ : ℝ, lam < 0 ∧ 0 < t₀ ∧ K = n77_pp_Kp lam ℓ t₀})

lemma n77_pp_KerPW_mg {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_KerPW) (α : ℚ) :
    n77_pp_MGat α fun τ ↦ K τ τ.im := by
  induction hK using Submodule.span_induction with
  | mem K hK =>
    rcases hK with (⟨p, rfl⟩ | ⟨g₀, ℓ, a, m, hg, rfl⟩) | ⟨lam, ℓ, t₀, hl, ht, rfl⟩
    · exact n77_pp_ker_mg (Submodule.subset_span (Or.inr ⟨p, rfl⟩)) α
    · exact n77_pp_RB_mg (n77_pp_cI_RBS (n77_pp_poleW_shW hg) ℓ α le_rfl
        (n77_pp_cmono_UG a m) (n77_pp_cmono_RB α a m))
    · exact n77_pp_Kp_mg hl ht α
  | zero => exact n77_pp_mg_zero α
  | add K₁ K₂ _ _ h₁ h₂ => exact n67_c_mg_add h₁ h₂
  | smul a K _ h => exact n67_c_mg_mul (n77_pp_mg_const α a) h

/-- **Theorem 305 (b), depth one** (v274). Let `F̂ = f + Σ_ν h_ν K_ν(τ; y)` be a harmonic-type
completion of depth `1`, with `h_ν` of depth `0` and kernels `K_ν` built from completely
arbitrary weakly holomorphic shadows `g = P + a₀ + g⁰` (poles allowed at `∞` and at every finite
cusp). Then every holomorphic part `f` has modular growth at every rational cusp `α`.

Scope: `F̂` is continuous on `ℍ` with linear exponential growth at every cusp, the `h_ν` are
`n77_pp_MockDW 0`, the `K_ν` lie in `n77_pp_KerPW`. The kernels of the principal-part terms are
`n77_pp_Kp` with any lower limit `t₀ > 0`; changing `t₀` changes `f` by a multiple of
`e^{−2πiλτ}`, so the theorem covers every holomorphic part, as the addendum's precision says
(the canonical holomorphic part is not defined here).

[formalises: v274 Theorem 305 (b, second part, for every holomorphic part)] -/
theorem n77_pp_theorem305b_depth1 {f F : ℂ → ℂ} {k : ℝ} {M : ℕ} (h : Fin M → ℂ → ℂ)
    (K : Fin M → ℂ → ℝ → ℂ) (hc : ContinuousOn F {τ | 0 < τ.im}) (hg : n77_nn_cuspGrowth k F)
    (hh : ∀ i, n77_pp_MockDW 0 (h i)) (hK : ∀ i, K i ∈ n77_pp_KerPW)
    (hfx : ∀ τ : ℂ, 0 < τ.im → f τ = F τ - ∑ i, h i τ * K i τ τ.im) (α : ℚ) :
    n77_pp_MGat α f := by
  have h1 := n77_pp_mg_of_cuspGrowth hc hg α
  have h2 : n77_pp_MGat α fun τ ↦ ∑ i, h i τ * K i τ τ.im :=
    n77_pp_mg_sum fun i ↦ n67_c_mg_mul (n77_pp_theorem305b (hh i) α) (n77_pp_KerPW_mg (hK i) α)
  refine n67_c_mg_congr (n67_c_mg_add h1 (n67_c_mg_neg h2)) fun X hX ↦ ?_
  have : 0 < (((α : ℝ) : ℂ) + X).im := by simpa using hX
  simp only [hfx _ this, sub_eq_add_neg]

/-- **Theorem 305 (b)** (v274), both statements: modular growth at every rational cusp for every
finite depth when the shadow factors are holomorphic at `∞` (`n77_pp_theorem305b`), and in depth
`1` for arbitrary weakly holomorphic shadows (`n77_pp_theorem305b_depth1`, every holomorphic
part).

Scope: as in the two parts.

[formalises: v274 Theorem 305 (b)] -/
theorem n77_pp_theorem305b_whole :
    (∀ (d : ℕ) (f : ℂ → ℂ), n77_pp_MockDW d f → ∀ α : ℚ, n77_pp_MGat α f) ∧
    (∀ (f F : ℂ → ℂ) (k : ℝ) (M : ℕ) (h : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ),
      ContinuousOn F {τ | 0 < τ.im} → n77_nn_cuspGrowth k F → (∀ i, n77_pp_MockDW 0 (h i)) →
      (∀ i, K i ∈ n77_pp_KerPW) →
      (∀ τ : ℂ, 0 < τ.im → f τ = F τ - ∑ i, h i τ * K i τ τ.im) →
      ∀ α : ℚ, n77_pp_MGat α f) :=
  ⟨fun _ _ hf α ↦ n77_pp_theorem305b hf α,
    fun _ _ _ _ h K hc hg hh hK hfx α ↦ n77_pp_theorem305b_depth1 h K hc hg hh hK hfx α⟩

end MockTheta.N77

end
