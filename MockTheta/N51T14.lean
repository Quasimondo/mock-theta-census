module

public import MockTheta.N47T9
public import QSeries.Analytic.StolzDualPow
import Mathlib.Tactic

/-!
# v22 Theorem 14: `F(z)` at even roots of unity as three integrals

Notation of v22 §4: `X = 2M` even, `x₀ = 1/X`, `q₀ = e^{2πi/X}`, `b = x₀^{1/2}`, `z = e^{2πia}`,
`F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)_n` (`n21_F q z`), `P = n33_P x`, and `I`, `J` the integrals of
v12 over `e^{−iδ}ℝ`, `δ = 10°` (`n29_FI`, `n29_FJ`; with Faddeev's `Φ_b` at real `x`).

* `n51_T_path`: on the path `x = 1/X + iε` the dual parameter `T = p·e^{2πia/x}` is
  `p·e^{−2a·Log p}·z^X` (`Log` principal), so `𝒲(T)`, `𝒲(p²T)` are series in `p` alone;
* `n51_W_T_tendsto`: `𝒲(T) → 1`, `𝒲(p²T) → 1` and `p·T → z^X` along the path, for real `a ≤ 1`
  (`tendsto_stolz_sum_pow`: the coefficients have size `|p|^{(1−2a)k} ≤ |p|^{−k}`);
* `n51_thm14` (Theorem 14): `Σ_{n<X/2} zⁿq₀^{n(n+1)/2}(−q₀; q₀)_n =
  i·P·e^{−πia}·[J(a/b) − I((a−1)/b) + z^X·I(a/b)]` at `x = x₀`, for every even `X ≥ 2`.

The proof is that of Theorem 9 of v20 (`MockTheta/N47T9.lean`): the strip form of Theorem Z of
v18 along `x = 1/X + iε`, `ε → 0⁺`, Lemma R1 with the coefficients `zⁿ` (of modulus `1`), the
limits of the dual series, and Lemma R3 for the integrals.
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N47 QSeries.Modular

/-- `G(p) = p·e^{−2a·Log p}·ζ`: the dual parameter `T` as a function of `p` on the path. -/
def n51_G (a : ℝ) (ζ p : ℂ) : ℂ := p * cexp (-(2 * a * Complex.log p)) * ζ

lemma n51_key {M : ℕ} (hM : 0 < M) (ε : ℝ) :
    2 * π * I * (-1 / n47_xe (1 / (2 * M)) ε / 2) =
      ((-(π * ε * (2 * M) ^ 2 / (1 + ε ^ 2 * (2 * M) ^ 2)) : ℝ) : ℂ) +
        ((π * ε ^ 2 * (2 * M) ^ 3 / (1 + ε ^ 2 * (2 * M) ^ 2) : ℝ) : ℂ) * I +
        ((-(M : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set Xr : ℝ := 2 * M with hXr
  have hX0 : 0 < Xr := by positivity
  set D : ℝ := 1 + ε ^ 2 * Xr ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set x := n47_xe (1 / Xr) ε
  have hx0 : x ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [x, n47_xe_re, zero_re] at this
    have : 0 < 1 / Xr := by positivity
    linarith
  have e1 : 2 * π * I * (-1 / x / 2) = -(π * I) / x := by field_simp
  rw [e1, div_eq_iff hx0]
  push_cast
  apply Complex.ext
  · simp [x, n47_xe, pow_succ]
    field_simp
    rw [hD, hXr]; ring
  · simp [x, n47_xe, pow_succ]
    field_simp
    rw [hD, hXr]; ring

/-- **The dual parameter on the path**: for small `ε > 0`,
`p·e^{2πia/x} = p·e^{−2a·Log p}·e^{4πiaM}`. -/
lemma n51_T_path {M : ℕ} (hM : 0 < M) (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    n21_p (n47_xe (1 / (2 * M)) ε) * cexp (2 * π * I * a / n47_xe (1 / (2 * M)) ε) =
      n51_G a (cexp (4 * π * I * a * M)) (n21_p (n47_xe (1 / (2 * M)) ε)) := by
  have hpi := Real.pi_pos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have c1 : (0 : ℝ) < 1 / ((2 * M) ^ 3 + 1) := by positivity
  filter_upwards [n47_ev_pos, n47_ev_lt c1, n47_ev_lt one_pos] with ε hε h1 h2
  have hX0 : (0 : ℝ) < 2 * M := by positivity
  have hD1 : 1 ≤ 1 + ε ^ 2 * (2 * M) ^ 2 := by have := sq_nonneg (ε * (2 * M)); nlinarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = π * ε * (2 * M) ^ 2 / (1 + ε ^ 2 * (2 * M) ^ 2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = π * ε ^ 2 * (2 * M) ^ 3 / (1 + ε ^ 2 * (2 * M) ^ 2) :=
    ⟨_, rfl⟩
  have hp : n21_p (n47_xe (1 / (2 * M)) ε) = cexp (((-l : ℝ) : ℂ) + (φ : ℂ) * I) := by
    rw [n47_p_xe hM, hl, hφ]
  have hk := n51_key hM ε
  rw [← hl, ← hφ] at hk
  have hφ0 : 0 ≤ φ := by rw [hφ]; positivity
  have hφπ : φ < π := by
    have hX3 : ε * (2 * M) ^ 3 < 1 := by
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [pow_pos hX0 3]
    rw [hφ]
    calc π * ε ^ 2 * (2 * M) ^ 3 / (1 + ε ^ 2 * (2 * M) ^ 2) ≤ π * ε ^ 2 * (2 * M) ^ 3 / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos hD1
      _ = π * (ε * (ε * (2 * M) ^ 3)) := by ring
      _ < π * 1 := by
          apply mul_lt_mul_of_pos_left _ hpi
          calc ε * (ε * (2 * M) ^ 3) ≤ 1 * (ε * (2 * M) ^ 3) := by gcongr
            _ < 1 := by linarith
      _ = π := mul_one π
  have hlog : Complex.log (cexp (((-l : ℝ) : ℂ) + (φ : ℂ) * I)) = ((-l : ℝ) : ℂ) + (φ : ℂ) * I := by
    apply Complex.log_exp
    · simp; linarith
    · simp; linarith
  have hx0 : n47_xe (1 / (2 * M)) ε ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [n47_xe_re, zero_re] at this
    have : 0 < 1 / (2 * (M : ℝ)) := by positivity
    linarith
  have h2a : 2 * π * I * a / n47_xe (1 / (2 * M)) ε =
      -(2 * a) * (2 * π * I * (-1 / n47_xe (1 / (2 * M)) ε / 2)) := by
    field_simp
  rw [hp, n51_G, hlog, h2a, hk, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma n51_norm_G_mul_le {a : ℝ} (ha : a ≤ 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {p : ℂ} (hp : ‖p‖ < 1)
    (j : ℕ) :
    ‖p ^ j * n51_G a ζ p‖ * ‖p‖ ≤ 1 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hlog : Real.log ‖p‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hp.le
  rw [n51_G, norm_mul, norm_mul, norm_mul, hζ, mul_one, Complex.norm_exp, norm_pow]
  have hre : (-(2 * a * Complex.log p)).re = -(2 * a) * Real.log ‖p‖ := by
    rw [show -(2 * (a : ℂ) * Complex.log p) = ((-(2 * a) : ℝ) : ℂ) * Complex.log p by
      push_cast; ring, re_ofReal_mul, Complex.log_re]
  rw [hre]
  have e : ‖p‖ ^ j * (‖p‖ * Real.exp (-(2 * a) * Real.log ‖p‖)) * ‖p‖ =
      Real.exp ((j + 2 - 2 * a) * Real.log ‖p‖) := by
    have h1 : ‖p‖ = Real.exp (Real.log ‖p‖) := (Real.exp_log hpn).symm
    conv_lhs => rw [h1]
    simp only [Real.log_exp]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e]
  apply Real.exp_le_one_iff.2
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog

lemma n51_W_G_tendsto {a : ℝ} (ha : a ≤ 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (j : ℕ) :
    Tendsto (fun p ↦ n21_W p (p ^ j * n51_G a ζ p))
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) := by
  have hcont : ContinuousAt (fun p : ℂ ↦ p ^ j * n51_G a ζ p) 1 := by
    unfold n51_G
    have hl : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    exact (continuousAt_id.pow j).mul ((continuousAt_id.mul
      ((continuousAt_const.mul hl).neg.cexp)).mul continuousAt_const)
  have h := QSeries.Analytic.tendsto_stolz_sum_pow (fun k p ↦ (-(p ^ j * n51_G a ζ p)) ^ k)
    (fun k p hp ↦ by
      rw [norm_pow, norm_neg, ← mul_pow]
      exact pow_le_one₀ (by positivity) (n51_norm_G_mul_le ha hζ hp j))
    (fun p ↦ by simp) (fun k ↦ (hcont.neg).pow k)
  have hW : ∀ p : ℂ, n21_W p (p ^ j * n51_G a ζ p) = ∑' k, (-(p ^ j * n51_G a ζ p)) ^ k *
      p ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p ^ (2 * i + 1)) := fun p ↦ by
    simp only [n21_W, n47_poch_odd]
  simp only [hW]
  exact h

lemma n51_G_one (a : ℝ) (ζ : ℂ) : n51_G a ζ 1 = ζ := by simp [n51_G]

/-- **The dual series along the path**: `𝒲(T) → 1`, `𝒲(p²T) → 1`, `p·T → e^{4πiaM}`. -/
theorem n51_W_T_tendsto {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun ε ↦ n21_W (n21_p (n47_xe (1 / (2 * M)) ε))
        (n21_p (n47_xe (1 / (2 * M)) ε) * cexp (2 * π * I * a / n47_xe (1 / (2 * M)) ε)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε ↦ n21_W (n21_p (n47_xe (1 / (2 * M)) ε))
        (n21_p (n47_xe (1 / (2 * M)) ε) ^ 2 * (n21_p (n47_xe (1 / (2 * M)) ε) *
          cexp (2 * π * I * a / n47_xe (1 / (2 * M)) ε))))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε ↦ n21_p (n47_xe (1 / (2 * M)) ε) * (n21_p (n47_xe (1 / (2 * M)) ε) *
          cexp (2 * π * I * a / n47_xe (1 / (2 * M)) ε)))
      (𝓝[>] 0) (𝓝 (cexp (4 * π * I * a * M))) := by
  set ζ := cexp (4 * π * I * a * M)
  have hζ : ‖ζ‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hT := n51_T_path hM a
  have hp := n47_p_tendsto hM
  refine ⟨?_, ?_, ?_⟩
  · have h := (n51_W_G_tendsto ha hζ 0).comp hp
    refine h.congr' (hT.mono fun ε hε ↦ ?_)
    simp only [Function.comp_apply, pow_zero, one_mul]
    rw [hε]
  · have h := (n51_W_G_tendsto ha hζ 2).comp hp
    refine h.congr' (hT.mono fun ε hε ↦ ?_)
    simp only [Function.comp_apply]
    rw [hε]
  · have hc : ContinuousAt (fun p : ℂ ↦ p * n51_G a ζ p) 1 := by
      unfold n51_G
      have hl : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
      exact continuousAt_id.mul ((continuousAt_id.mul
        ((continuousAt_const.mul hl).neg.cexp)).mul continuousAt_const)
    have h := (hc.tendsto.comp (tendsto_nhdsWithin_iff.1 hp).1)
    simp only [n51_G_one, one_mul] at h
    refine h.congr' (hT.mono fun ε hε ↦ ?_)
    simp only [Function.comp_apply]
    rw [hε]

/-- Lemma R1 of v20 with the coefficients `zⁿ`, `|z| = 1`. -/
lemma n51_R1 {M : ℕ} (hM : 0 < M) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun ρ : ℝ ↦ n21_F (ρ * n47_q0 (2 * M)) z) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * z ^ n *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n)) := by
  have hζ := n47_isPrimitiveRoot hM
  have hX : Even (2 * M) := even_two_mul M
  have hX0 : 0 < 2 * M := by omega
  have hM2 : 2 * M / 2 = M := by omega
  have h := QSeries.Analytic.tendsto_radial_sum hζ hX hX0 (fun n _ ↦ z ^ n)
    (fun n q _ ↦ by rw [norm_pow, hz, one_pow]) (fun n ↦ continuousAt_const)
  rw [hM2] at h
  simp only [n21_F, n47_poch_neg]
  have e : ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * z ^ n *
      ∏ k ∈ range n, (1 + n47_q0 (2 * M) ^ (k + 1)) = ∑ n ∈ range M, z ^ n *
      n47_q0 (2 * M) ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + n47_q0 (2 * M) ^ (k + 1)) :=
    sum_congr rfl fun n _ ↦ by ring
  rw [e]
  refine h.congr fun ρ ↦ tsum_congr fun n ↦ ?_
  ring

/-- **Theorem 14** of v22 (`F(z)` at even roots of unity as three integrals). For every even
`X = 2M ≥ 2`, `x₀ = 1/X`, `q₀ = e^{2πi/X}`, `b = x₀^{1/2}`, `δ = 10°` and real `a ≤ 1`,
`z = e^{2πia}`:
`Σ_{n<X/2} zⁿq₀^{n(n+1)/2}(−q₀; q₀)_n = i·P·e^{−πia}·[J(a/b) − I((a−1)/b) + z^X·I(a/b)]`.

Scope: every even `X ≥ 2` (the text: `X ≥ 4`; v25: `X = 2`) and every real `a ≤ 1` (the text:
`0 < a < 1`); `P = n33_P x₀`, `I`, `J` at real `x₀` are `n29_FI (π/18)`, `n29_FJ (π/18)`, the
integrals over `e^{−iδ}ℝ` with Faddeev's `Φ_b` (Lemma R3 of v20). The left side is the finite
sum of Lemma R1, the radial limit of `F(z; q)` at `q₀`.
[formalises: v22 Theorem 14] -/
theorem n51_thm14 {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : a ≤ 1) :
    ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      I * n33_P (n47_x0 M) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) -
          n29_FI (π / 18) (n47_x0 M) ((a - 1) / z9_b (n47_x0 M)) +
          cexp (2 * π * I * a) ^ (2 * M) *
            n29_FI (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M))) := by
  have hpi := Real.pi_pos
  set z := cexp (2 * π * I * a) with hzdef
  have hz : ‖z‖ = 1 := by rw [hzdef, Complex.norm_exp]; simp
  have R3 := n47_lemmaR3 (n47_x0_pos hM)
  have hx := n47_xe_tendsto (1 / (2 * M))
  have hP := ((n33_differentiableAt_P (n47_x0_slit hM)).continuousAt.tendsto).comp hx
  have hbc := n47_b_cont (n47_x0_pos hM)
  have hbne := n47_b_ne (n47_x0_pos hM)
  have hu : ContinuousAt (fun x ↦ (a : ℂ) / z9_b x) (n47_x0 M) :=
    continuousAt_const.div hbc hbne
  have hv : ContinuousAt (fun x ↦ ((a : ℂ) - 1) / z9_b x) (n47_x0 M) :=
    continuousAt_const.div hbc hbne
  set xe := n47_xe (1 / (2 * M)) with hxe
  set Tf : ℝ → ℂ := fun ε ↦ n21_p (xe ε) * cexp (2 * π * I * a / xe ε) with hTf
  -- the pointwise identity on the path
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), n21_F (qOf (xe ε)) z =
      I * n33_P (xe ε) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (xe ε) (a / z9_b (xe ε)) -
          n29_FI (π / 18) (xe ε) ((a - 1) / z9_b (xe ε)) * n21_W (n21_p (xe ε)) (Tf ε) +
          n21_p (xe ε) * Tf ε * n29_FI (π / 18) (xe ε) (a / z9_b (xe ε)) *
            n21_W (n21_p (xe ε)) (n21_p (xe ε) ^ 2 * Tf ε)) := by
    filter_upwards [n47_ev_path hM] with ε ⟨him, hδ'⟩
    have hδ : (0 : ℝ) < π / 18 := by positivity
    have hPP : n21_P (xe ε) = n33_P (xe ε) := n21_m_P him
    simp only [n29_FI, n29_FJ, hxe, hTf, him, ↓reduceIte]
    rw [(n21_thmZ him hδ hδ' (a : ℂ)).2.2.1, hPP]
  obtain ⟨hW1, hW2, hpT⟩ := n51_W_T_tendsto hM ha
  have hJu := ((R3.1 _ hu).2.tendsto).comp hx
  have hIu := ((R3.1 _ hu).1.tendsto).comp hx
  have hIv := ((R3.1 _ hv).1.tendsto).comp hx
  have hR := ((hP.const_mul I).mul_const (cexp (-(π * I * a)))).mul
    ((hJu.sub (hIv.mul hW1)).add ((hpT.mul hIu).mul hW2))
  have hL := Tendsto.congr (f₂ := fun ε ↦ n21_F (qOf (xe ε)) z)
    (fun ε ↦ by simp only [Function.comp_apply, hxe, n47_qOf_xe]) ((n51_R1 hM hz).comp
      n47_rho_tendsto)
  have := tendsto_nhds_unique hL (hR.congr' (key.mono fun ε h ↦ by
    simp only [Function.comp_apply] at h ⊢; rw [h]))
  rw [this]
  have hzX : cexp (4 * π * I * a * M) = z ^ (2 * M) := by
    rw [hzdef, ← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [hzX]
  simp only [n47_x0]
  ring

end MockTheta.N51
