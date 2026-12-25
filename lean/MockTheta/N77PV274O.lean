module

public import MockTheta.N77PV274N
import Mathlib.Tactic

/-!
# v274 Theorem 305 (b): modular growth with weakly holomorphic shadow factors

* `n77_pp_RB α P Φ`: the radial bound (II) of v274 §3:
  `|Φ(α + X; y + R v_X)| ≤ C S_A(ρ) e^{D Im X/(|X| ρ)} e^{−cR}` (`ρ = |X| + 2R`) on the cone `𝒞_ε`,
  `D` independent of `ε` (and `c > 0` if `P`).
* `n77_pp_cmono_RB`, `n77_pp_cI_RB`, `n77_pp_cP_RB`, `n77_pp_KEW_RB`: the induction; in the
  steps the vertical integral is rotated onto the radial ray (`n77_pp_rot`), where
  `Im(−1/W)` only decreases, and the cusp bound `n77_pp_gb` is used.
* `n77_pp_KerW_mg`: kernels at `t = Im τ` have modular growth at every rational cusp.
* `n77_pp_MockDW`, `n77_pp_theorem305b` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric QSeries.Analytic
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-- The radial bound. -/
def n77_pp_RB (α : ℚ) (P : Prop) (Φ : ℂ → ℂ → ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∃ C A c : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ c ∧
    (P → 0 < c) ∧ ∀ X ∈ n67_c_cone ε, ∀ R : ℝ, 0 ≤ R →
      ‖Φ (((α : ℝ) : ℂ) + X) ((X.im : ℂ) + R * n77_pp_v X)‖ ≤
        C * n77_pp_S A (‖X‖ + 2 * R) * Real.exp (D * X.im / (‖X‖ * (‖X‖ + 2 * R))) *
          Real.exp (-(c * R))

/-! ### Facts on the radial ray -/

lemma n77_pp_rad_facts {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {X : ℂ} (hX : X ∈ n67_c_cone ε)
    {R : ℝ} (hR : 0 ≤ R) (α : ℝ) :
    let u := (X.im : ℂ) + R * n77_pp_v X
    let ρ := ‖X‖ + 2 * R
    0 < X.im ∧ 0 < ρ ∧ X.im ≤ u.re ∧ Real.sin ε / 2 * ρ ≤ ‖u‖ ∧ ‖u‖ ≤ ρ ∧
      Real.sin ε ≤ (n77_pp_v X).re ∧ ‖n77_pp_v X‖ = 1 ∧
      ∃ Z : ℂ, conj ((((α : ℂ) + X)) - 2 * I * u) = (α : ℂ) + Z ∧ Z ≠ 0 ∧ ‖Z‖ = ρ ∧
        ε ≤ arg Z ∧ arg Z ≤ π - ε ∧ Z.im / ‖Z‖ ^ 2 = X.im / (‖X‖ * ρ) := by
  intro u ρ
  obtain ⟨hn, h1, hs, hsa, him, hy, hy1, -⟩ := n67_c_cone_facts hε hε2 hX
  have hX0 : X ≠ 0 := norm_pos_iff.1 hn
  have hy0 : 0 < X.im := lt_of_lt_of_le (mul_pos hn hs) hy
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  obtain ⟨hl, hu⟩ := n77_pp_rad_norm hε hε2 hX hR
  have hvre : Real.sin ε ≤ (n77_pp_v X).re := by
    rw [n77_pp_v_re, le_div_iff₀ hn]; linarith
  refine ⟨hy0, hρ, ?_, hl, hu, hvre, n77_pp_v_norm hX0, ?_⟩
  · simp only [u, n77_pp_rad_re]
    have : 0 ≤ R * (X.im / ‖X‖) := by positivity
    linarith
  · refine ⟨(((‖X‖ + 2 * R) / ‖X‖ : ℝ) : ℂ) * X, n77_pp_rad_conj α hX0 R, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_ne_zero (by exact_mod_cast (div_pos hρ hn).ne') hX0
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hρ hn).le]
      simp only [ρ]; field_simp
    · rw [arg_real_mul _ (div_pos hρ hn)]; exact hX.2.1
    · rw [arg_real_mul _ (div_pos hρ hn)]; exact hX.2.2.1
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hρ hn).le, im_ofReal_mul]
      simp only [ρ]; field_simp

lemma n77_pp_log_le_S {lam ρ : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) {u : ℂ} (h1 : lam * ρ ≤ ‖u‖)
    (h2 : ‖u‖ ≤ ρ) : ‖Complex.log u‖ ≤ (1 + lam⁻¹ + π) * n77_pp_S 1 ρ := by
  have hun : 0 < ‖u‖ := lt_of_lt_of_le (mul_pos hl hρ) h1
  have hlog : ‖Complex.log u‖ ≤ |Real.log ‖u‖| + π := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    gcongr
    exact abs_le.2 ⟨by linarith [Complex.neg_pi_lt_arg u], Complex.arg_le_pi u⟩
  have h3 := n77_pp_abs_log_le hun
  have h4 : ‖u‖⁻¹ ≤ lam⁻¹ * ρ⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hl hρ) h1
  have hS1 := n77_pp_one_le_S (A := 1) hρ zero_le_one
  have hSa : ρ ≤ n77_pp_S 1 ρ := by
    have := n77_pp_rpow_le_S (A := 1) (x := 1) hρ (by norm_num); simpa using this
  have hSb : ρ⁻¹ ≤ n77_pp_S 1 ρ := by
    have := n77_pp_rpow_le_S (A := 1) (x := -1) hρ (by norm_num)
    simpa [Real.rpow_neg_one] using this
  have hli : 0 ≤ lam⁻¹ := by positivity
  nlinarith [Real.pi_pos]

lemma n77_pp_cmono_RB (α : ℚ) (a : ℝ) (m : ℕ) : n77_pp_RB α False (n77_pp_cmono a m) := by
  refine ⟨0, le_rfl, fun ε hε hε2 ↦ ?_⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  set lam := Real.sin ε / 2
  have hl : 0 < lam := by positivity
  set K := 1 + lam⁻¹ + π
  refine ⟨lam ^ (-|a|) * K ^ m * 4 ^ m * 4, |a| + m, 0, by positivity, by positivity, le_rfl,
    False.elim, fun X hX R hR ↦ ?_⟩
  obtain ⟨-, hρ, -, hl1, hl2, -⟩ := n77_pp_rad_facts hε hε2 hX hR (α : ℝ)
  set u := (X.im : ℂ) + R * n77_pp_v X
  set ρ := ‖X‖ + 2 * R
  simp only [n77_pp_cmono, zero_mul, zero_div, Real.exp_zero, mul_one, neg_zero, norm_mul,
    norm_pow, Complex.norm_cpow_real]
  have h1 := n77_pp_pow_between (x := a) hl hρ hl1 hl2
  have h2 := n77_pp_log_le_S hl hρ hl1 hl2
  have h3 : ‖Complex.log u‖ ^ m ≤ K ^ m * (4 ^ m * n77_pp_S m ρ) := by
    calc ‖Complex.log u‖ ^ m ≤ (K * n77_pp_S 1 ρ) ^ m := pow_le_pow_left₀ (norm_nonneg _) h2 m
      _ = K ^ m * n77_pp_S 1 ρ ^ m := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact n77_pp_S_pow hρ m
  have h4 := n77_pp_S_mul (A := |a|) (B := m) hρ (abs_nonneg a) (by positivity)
  have hS0 := n77_pp_S_nonneg (A := |a|) hρ
  have hSm := n77_pp_S_nonneg (A := (m : ℝ)) hρ
  calc ‖u‖ ^ a * ‖Complex.log u‖ ^ m
      ≤ (lam ^ (-|a|) * n77_pp_S |a| ρ) * (K ^ m * (4 ^ m * n77_pp_S m ρ)) := by
        gcongr
    _ = lam ^ (-|a|) * K ^ m * 4 ^ m * (n77_pp_S |a| ρ * n77_pp_S m ρ) := by ring
    _ ≤ lam ^ (-|a|) * K ^ m * 4 ^ m * (4 * n77_pp_S (|a| + m) ρ) := by gcongr
    _ = _ := by ring

/-! ### The steps -/

lemma n77_pp_cI_integrand {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) (ℓ : ℝ) {Φ : ℂ → ℂ → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hΦ : n77_pp_UG c Φ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ τ : ℂ, 0 < τ.im →
      DifferentiableOn ℂ (fun u ↦ u ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ u * Φ τ u) (n77_pp_Om τ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
        ‖u ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ u * Φ τ u‖ ≤
          C * (1 + ‖u‖) ^ A * Real.exp (-(κ * (2 * u.re - τ.im))) := by
  obtain ⟨cg, hcg, hgb⟩ := n77_pp_gs_bound hg
  refine ⟨cg + c, by linarith, fun τ hτ ↦ ⟨((n77_pp_cpow_diff hτ _).mul
    (n77_pp_gs_diff hg)).mul (hΦ.1 τ hτ), fun δ hδ ↦ ?_⟩⟩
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

lemma n77_pp_cP_integrand (ℓ : ℝ) {Φ : ℂ → ℂ → ℂ} {c : ℝ} (hΦ : n77_pp_UG c Φ) :
    ∀ τ : ℂ, 0 < τ.im →
      DifferentiableOn ℂ (fun u ↦ u ^ (-(ℓ : ℂ)) * Φ τ u) (n77_pp_Om τ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
        ‖u ^ (-(ℓ : ℂ)) * Φ τ u‖ ≤ C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im))) := by
  intro τ hτ
  refine ⟨(n77_pp_cpow_diff hτ _).mul (hΦ.1 τ hτ), fun δ hδ ↦ ?_⟩
  obtain ⟨C, A, hC, hA, hCb⟩ := hΦ.2 τ hτ δ hδ
  refine ⟨(1 + (δ / 2) ^ (-ℓ)) * C, |(-ℓ)| + A, by positivity, by positivity, fun u hu ↦ ?_⟩
  have h1 := n77_pp_cpow_bound hτ hδ (-ℓ) u hu
  push_cast at h1
  rw [norm_mul, Real.rpow_add (by positivity)]
  calc ‖u ^ (-(ℓ : ℂ))‖ * ‖Φ τ u‖
      ≤ ((1 + (δ / 2) ^ (-ℓ)) * (1 + ‖u‖) ^ |(-ℓ)|) *
        (C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))) := by
        gcongr
        exact hCb u hu
    _ = _ := by ring

lemma n77_pp_exp_mono_q {D q q₀ : ℝ} (hD : 0 ≤ D) (h : q ≤ q₀) :
    Real.exp (D * q) ≤ Real.exp (D * q₀) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hD)

lemma n77_pp_q_le {X : ℂ} {ρ ρ₀ : ℝ} (hy : 0 ≤ X.im) (hn : 0 < ‖X‖) (hρ₀ : 0 < ρ₀)
    (h : ρ₀ ≤ ρ) : X.im / (‖X‖ * ρ) ≤ X.im / (‖X‖ * ρ₀) :=
  div_le_div_of_nonneg_left hy (by positivity) (by gcongr)

lemma n77_pp_cI_RB {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) (ℓ : ℝ) (α : ℚ) {Φ : ℂ → ℂ → ℂ}
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hΦu : n77_pp_UG c₀ Φ) {P : Prop} (hΦr : n77_pp_RB α P Φ) :
    n77_pp_RB α True (n77_pp_cI g₀ ℓ Φ) := by
  obtain ⟨Dg, hDg, hgb⟩ := n77_pp_gb hg α
  obtain ⟨D₀, hD₀, hr⟩ := hΦr
  obtain ⟨κ, hκ, hint⟩ := n77_pp_cI_integrand hg ℓ hc₀ hΦu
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

lemma n77_pp_cP_RB (ℓ : ℝ) (α : ℚ) {Φ : ℂ → ℂ → ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hΦu : n77_pp_UG c₀ Φ) (hΦr : n77_pp_RB α True Φ) :
    n77_pp_RB α True (n77_pp_cP ℓ Φ) := by
  obtain ⟨D₀, hD₀, hr⟩ := hΦr
  have hint := n77_pp_cP_integrand ℓ hΦu
  refine ⟨D₀, hD₀, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C₀, A₀, c0, hC₀, hA₀, -, hc0, hr'⟩ := hr ε hε hε2
  have hc0 := hc0 trivial
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  set lam := Real.sin ε / 2
  have hl : 0 < lam := by positivity
  set A := |ℓ| + A₀
  have hA : 0 ≤ A := by positivity
  obtain ⟨Kint, hKint, hKb⟩ := n77_pp_ray_int_bound hA (half_pos hc0)
  refine ⟨2 * (lam ^ (-|ℓ|) * C₀ * 4 * Real.exp (c0 / 2)) * Kint, A, c0 / 4, by positivity, hA,
    by positivity, fun _ ↦ by positivity, fun X hX R₀ hR₀ ↦ ?_⟩
  obtain ⟨hy0, hρ₀, hre, -, -, hvre, hvn, -⟩ := n77_pp_rad_facts hε hε2 hX hR₀ (α : ℝ)
  obtain ⟨hn, h1X, -⟩ := n67_c_cone_facts hε hε2 hX
  set τ : ℂ := ((α : ℝ) : ℂ) + X
  have hτ : 0 < τ.im := by simp [τ, hy0]
  have hτim : τ.im = X.im := by simp [τ]
  set v := n77_pp_v X
  set u₀ : ℂ := (X.im : ℂ) + R₀ * v
  set ρ₀ := ‖X‖ + 2 * R₀
  set F : ℂ → ℂ := fun u ↦ u ^ (-(ℓ : ℂ)) * Φ τ u
  obtain ⟨hFd, hFb⟩ := hint τ hτ
  obtain ⟨hfi, hrot⟩ := n77_pp_rot hτ hc₀ hFd hFb (u₀ := u₀) (v := v) (by rw [hτim]; exact hre)
    hs (Real.sin_le_one ε) hvre hvn
  set q₀ := X.im / (‖X‖ * ρ₀)
  obtain ⟨M, hMdef⟩ : ∃ M, M = lam ^ (-|ℓ|) * C₀ * 4 * Real.exp (c0 / 2) * Real.exp (D₀ * q₀) :=
    ⟨_, rfl⟩
  have hbound : ∀ r : ℝ, 0 < r → ‖F (u₀ + r * v) * v‖ ≤
      M * n77_pp_S A (ρ₀ + 2 * r) * Real.exp (-(c0 / 2 * (ρ₀ + 2 * r))) := by
    intro r hr
    have hR : 0 ≤ R₀ + r := by linarith
    obtain ⟨-, hρ, -, hl1, hl2, -⟩ := n77_pp_rad_facts hε hε2 hX hR (α : ℝ)
    have hu : u₀ + r * v = (X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v := by
      simp only [u₀]; push_cast; ring
    have hρe : ‖X‖ + 2 * (R₀ + r) = ρ₀ + 2 * r := by simp only [ρ₀]; ring
    rw [hρe] at hρ hl1 hl2
    rw [norm_mul, hvn, mul_one, hu]
    simp only [F, norm_mul]
    have f1 : ‖((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v) ^ (-(ℓ : ℂ))‖ ≤
        lam ^ (-|ℓ|) * n77_pp_S |ℓ| (ρ₀ + 2 * r) := by
      rw [show -(ℓ : ℂ) = ((-ℓ : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
      have := n77_pp_pow_between (x := -ℓ) hl hρ hl1 hl2
      rwa [abs_neg] at this
    have f3 : ‖Φ τ ((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v)‖ ≤
        C₀ * n77_pp_S A₀ (ρ₀ + 2 * r) * Real.exp (D₀ * q₀) *
          (Real.exp (c0 / 2) * Real.exp (-(c0 / 2 * (ρ₀ + 2 * r)))) := by
      have h := hr' X hX (R₀ + r) hR
      rw [hρe] at h
      refine h.trans ?_
      have hq := n77_pp_exp_mono_q (q := X.im / (‖X‖ * (ρ₀ + 2 * r))) (q₀ := q₀) hD₀
        (n77_pp_q_le hy0.le hn hρ₀ (by linarith))
      have he : Real.exp (-(c0 * (R₀ + r))) ≤
          Real.exp (c0 / 2) * Real.exp (-(c0 / 2 * (ρ₀ + 2 * r))) := by
        rw [← Real.exp_add]
        gcongr
        simp only [ρ₀]
        nlinarith
      have hD0 : D₀ * X.im / (‖X‖ * (ρ₀ + 2 * r)) = D₀ * (X.im / (‖X‖ * (ρ₀ + 2 * r))) := by
        ring
      rw [hD0]
      have hS0 := mul_nonneg hC₀ (n77_pp_S_nonneg (A := A₀) hρ)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq hS0) he (Real.exp_pos _).le
        (mul_nonneg hS0 (Real.exp_pos _).le)
    have hS1 := n77_pp_S_mul (A := |ℓ|) (B := A₀) hρ (abs_nonneg _) hA₀
    have hSl := n77_pp_S_nonneg (A := |ℓ|) hρ
    have hSA := n77_pp_S_nonneg (A := A₀) hρ
    calc ‖((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v) ^ (-(ℓ : ℂ))‖ *
          ‖Φ τ ((X.im : ℂ) + ((R₀ + r : ℝ) : ℂ) * v)‖
        ≤ (lam ^ (-|ℓ|) * n77_pp_S |ℓ| (ρ₀ + 2 * r)) *
          (C₀ * n77_pp_S A₀ (ρ₀ + 2 * r) * Real.exp (D₀ * q₀) *
            (Real.exp (c0 / 2) * Real.exp (-(c0 / 2 * (ρ₀ + 2 * r))))) := by gcongr
      _ = lam ^ (-|ℓ|) * C₀ * Real.exp (D₀ * q₀) * Real.exp (c0 / 2) *
          (n77_pp_S |ℓ| (ρ₀ + 2 * r) * n77_pp_S A₀ (ρ₀ + 2 * r)) *
          Real.exp (-(c0 / 2 * (ρ₀ + 2 * r))) := by ring
      _ ≤ lam ^ (-|ℓ|) * C₀ * Real.exp (D₀ * q₀) * Real.exp (c0 / 2) *
          (4 * n77_pp_S A (ρ₀ + 2 * r)) * Real.exp (-(c0 / 2 * (ρ₀ + 2 * r))) := by gcongr
      _ = _ := by rw [hMdef]; ring
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  have hI := hKb ρ₀ M (fun r ↦ F (u₀ + r * v) * v) hρ₀ hM hfi hbound
  have hval : n77_pp_cP ℓ Φ τ u₀ = 2 * I * ∫ r in Ioi (0 : ℝ), F (u₀ + r * v) * v := by
    rw [← hrot]; rfl
  rw [hval, norm_mul, norm_mul, Complex.norm_I, mul_one,
    show ‖(2 : ℂ)‖ = 2 by simp]
  have hexp2 : Real.exp (-(c0 / 2 / 2 * ρ₀)) ≤ Real.exp (-(c0 / 4 * R₀)) := by
    have : ρ₀ = ‖X‖ + 2 * R₀ := rfl
    exact Real.exp_le_exp.2 (by nlinarith [norm_nonneg X])
  have hSρ := n77_pp_S_nonneg (A := A) hρ₀
  have hq0 : Real.exp (D₀ * q₀) = Real.exp (D₀ * X.im / (‖X‖ * ρ₀)) := by
    simp only [q₀]; ring_nf
  calc 2 * ‖∫ r in Ioi (0 : ℝ), F (u₀ + r * v) * v‖
      ≤ 2 * (M * Kint * n77_pp_S A ρ₀ * Real.exp (-(c0 / 2 / 2 * ρ₀))) := by gcongr
    _ ≤ 2 * (M * Kint * n77_pp_S A ρ₀ * Real.exp (-(c0 / 4 * R₀))) := by gcongr
    _ = _ := by rw [hMdef, hq0]; ring

/-- The radial bound for every kernel `n77_pp_KEW`. -/
lemma n77_pp_KEW_RB {Φ : ℂ → ℂ → ℂ} (hΦ : n77_pp_KEW Φ) (α : ℚ) : n77_pp_RB α True Φ := by
  induction hΦ with
  | Imono hg => exact n77_pp_cI_RB hg _ α le_rfl (n77_pp_cmono_UG _ _) (n77_pp_cmono_RB α _ _)
  | IE hg hK ih =>
    obtain ⟨c, hc, hu⟩ := n77_pp_KEW_UG hK
    exact n77_pp_cI_RB hg _ α hc.le hu ih
  | PE hK ih =>
    obtain ⟨c, hc, hu⟩ := n77_pp_KEW_UG hK
    exact n77_pp_cP_RB _ α hc hu ih

/-! ### Modular growth -/

lemma n77_pp_mg_const (α : ℝ) (b : ℂ) : n77_pp_MGat α fun _ ↦ b :=
  ⟨0, le_rfl, fun _ _ _ ↦ ⟨‖b‖, 0, fun x _ ↦ by simp⟩⟩

/-- A kernel `n77_pp_KEW` at `u = Im τ` has modular growth at every rational cusp. -/
lemma n77_pp_KEW_mg {Φ : ℂ → ℂ → ℂ} (hΦ : n77_pp_KEW Φ) (α : ℚ) :
    n77_pp_MGat α fun τ ↦ Φ τ (τ.im : ℂ) := by
  obtain ⟨D, hD, hr⟩ := n77_pp_KEW_RB hΦ α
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

/-- The kernels `n77_pp_KerW` at `t = Im τ` have modular growth at every rational cusp. -/
lemma n77_pp_KerW_mg {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_KerW) (α : ℚ) :
    n77_pp_MGat α fun τ ↦ K τ τ.im := by
  induction hK using Submodule.span_induction with
  | mem K hK =>
    rcases hK with ⟨Φ, hΦ, rfl⟩ | ⟨p, rfl⟩
    · exact n77_pp_KEW_mg hΦ α
    · exact n77_pp_ker_mg (Submodule.subset_span (Or.inr ⟨p, rfl⟩)) α
  | zero => exact n77_pp_mg_zero α
  | add K₁ K₂ _ _ h₁ h₂ => exact n67_c_mg_add h₁ h₂
  | smul a K _ h => exact n67_c_mg_mul (n77_pp_mg_const α a) h

/-- Functions of the shape of Lemma P371 (i), depth `≤ d`, with weakly holomorphic shadow
factors (holomorphic at `∞`) in the kernels. -/
inductive n77_pp_MockDW : ℕ → (ℂ → ℂ) → Prop
  | zero {f : ℂ → ℂ} {k : ℝ} : ContinuousOn f {τ | 0 < τ.im} → n77_nn_cuspGrowth k f →
      n77_pp_MockDW 0 f
  | lift {d : ℕ} {f : ℂ → ℂ} : n77_pp_MockDW d f → n77_pp_MockDW (d + 1) f
  | step {d M : ℕ} {f F : ℂ → ℂ} {k : ℝ} (h : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ) :
      ContinuousOn F {τ | 0 < τ.im} → n77_nn_cuspGrowth k F → (∀ i, n77_pp_MockDW d (h i)) →
      (∀ i, K i ∈ n77_pp_KerW) →
      (∀ τ : ℂ, 0 < τ.im → f τ = F τ - ∑ i, h i τ * K i τ τ.im) → n77_pp_MockDW (d + 1) f

/-- **Theorem 305 (b)** (v274). Let the shadow factors `g_j` be weakly holomorphic modular forms
that are holomorphic at `∞` (poles allowed at every finite cusp). Then every function `f` of the
shape that Lemma P371 (i) gives for a canonical holomorphic part of depth `≤ d`,
`f(τ) = F̂(τ) − Σ_ν h_ν(τ) K_ν(τ; Im τ)` with `F̂` as in §1 (continuous on `ℍ`, linear
exponential growth at every cusp), `h_ν` of the same shape of depth `≤ d − 1` and `K_ν` kernels
built with such `g_j`, has modular growth at every rational cusp `α`, for every finite `d ≥ 0`.

Scope: the shadow factors are `n77_pp_Cusp0W` (holomorphic on `ℍ`, periodic with a character,
linear exponential growth at every cusp, `|g − g(∞)| ≤ C e^{−c Im τ}` near `∞`); the kernels are
`n77_pp_KerW` (monomials and the iterated integrals `I_{g⁰,ℓ}`, `P_ℓ` of type (E), as functions
of a complex second variable restricted to real `t`); the holomorphic parts are `n77_pp_MockDW`.
The second statement of (b), depth `1` with shadows having poles at `∞` as well, is not included.

[formalises: v274 Theorem 305 (b, first part, for holomorphic parts of the shape of P371 i)] -/
theorem n77_pp_theorem305b {d : ℕ} {f : ℂ → ℂ} (hf : n77_pp_MockDW d f) (α : ℚ) :
    n77_pp_MGat α f := by
  induction hf with
  | zero hc hg => exact n77_pp_mg_of_cuspGrowth hc hg α
  | lift _ ih => exact ih
  | step h K hc hg _ hK hfx ih =>
    have h1 := n77_pp_mg_of_cuspGrowth hc hg α
    have h2 : n77_pp_MGat α fun τ ↦ ∑ i, h i τ * K i τ τ.im :=
      n77_pp_mg_sum fun i ↦ n67_c_mg_mul (ih i) (n77_pp_KerW_mg (hK i) α)
    refine n67_c_mg_congr (n67_c_mg_add h1 (n67_c_mg_neg h2)) fun X hX ↦ ?_
    have : 0 < (((α : ℝ) : ℂ) + X).im := by simpa using hX
    simp only [hfx _ this, sub_eq_add_neg]

end MockTheta.N77

end
