module

public import MockTheta.N74FCor13
public import MockTheta.N77L9Cor13
public import MockTheta.N74DC14
public import MockTheta.N77L9MBulk
import Mathlib.Tactic

/-!
# v121 Theorem 124, Step 1, on the ray `α = 9/10`: the head of `G(ε)`

Copy of `MockTheta.N74MHead` for the ray `x = ρ·e^{iε₁}` (`n77_l9_xr`), `ε = π/2 − 9/10`,
`p = −e^{πix}`, `exp(i·Cl₂/t) = n74_d_eC x`, `w = ½e^{−iπ/6}`, `𝔄_ε = n74_d_A ε`.

* `n77_l9_m_c_tendsto`: `c_r → 2^{−r}` as `x → 0` on the ray (`p → −1`);
* `n77_l9_m_a_tendsto`: `a_{−r−1}·exp(i·Cl₂/t) → L_r = ½(1 − (−1)^r·i)·κ·e^{−iπr/6}` (Corollary 13
  (iii) of v120 with `n = −r − 1`, on `arg x ≤ arctan(4/5)`: `n77_l9_cor13`);
* `n77_l9_m_head_tendsto`:
`Σ_{r<R} ε^r c_r a_{−r−1}·exp(i·Cl₂/t) → 𝔄_{ε,R} = Σ_{r<R} ε^r 2^{−r} L_r`;
* `n77_l9_m_AR_sub`: `|𝔄_ε − 𝔄_{ε,R}| ≤ 2κ·2^{−R}` for `ε = ±1`.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- `L_r = ½(1 − (−1)^r·i)·κ·e^{−iπr/6}`. -/
def n77_l9_m_L (r : ℕ) : ℂ := (1 - (-1) ^ r * I) / 2 * n74_d_κ * cexp (-(π * I * r / 6))

/-- `𝔄_{ε,R} = Σ_{r<R} ε^r·2^{−r}·L_r`. -/
def n77_l9_m_AR (ε : ℂ) (R : ℕ) : ℂ := ∑ r ∈ range R, ε ^ r * (1 / 2) ^ r * n77_l9_m_L r

lemma n77_l9_m_arg_xr {ρ : ℝ} (hρ : 0 < ρ) : arg (n77_l9_xr ρ) = n77_l9_eps :=
  n77_l9_arg_xr hρ

lemma n77_l9_m_norm_xr {ρ : ℝ} (hρ : 0 < ρ) : ‖n77_l9_xr ρ‖ = ρ := by
  rw [n77_l9_xr, n74_d_ray_norm hρ]

lemma n77_l9_m_continuous_p_xr : Continuous fun ρ : ℝ ↦ n74_d_p (n77_l9_xr ρ) := by
  unfold n74_d_p n77_l9_xr; fun_prop

lemma n77_l9_m_p_tendsto : Tendsto (fun ρ : ℝ ↦ n74_d_p (n77_l9_xr ρ)) (𝓝[>] 0) (𝓝 (-1)) := by
  have h := n77_l9_m_continuous_p_xr.tendsto 0
  have e : n74_d_p (n77_l9_xr 0) = -1 := by simp [n74_d_p, n77_l9_xr]
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma n77_l9_m_qp_continuous (r : ℕ) :
    Continuous fun p : ℂ ↦ qPochhammer (p ^ 3) (p ^ 2) r := by
  unfold qPochhammer; fun_prop

lemma n77_l9_m_qp_neg_one (r : ℕ) : qPochhammer ((-1 : ℂ) ^ 3) ((-1) ^ 2) r = 2 ^ r := by
  simp only [qPochhammer]
  norm_num

/-- `c_r → 2^{−r}` on the ray. -/
theorem n77_l9_m_c_tendsto (r : ℕ) :
    Tendsto (fun ρ : ℝ ↦ n74_d_c (n74_d_p (n77_l9_xr ρ)) r) (𝓝[>] 0) (𝓝 ((1 / 2) ^ r)) := by
  have hc : ContinuousAt (fun p : ℂ ↦ n74_d_c p r) (-1) := by
    unfold n74_d_c
    refine ContinuousAt.div (by fun_prop) (n77_l9_m_qp_continuous r).continuousAt ?_
    rw [n77_l9_m_qp_neg_one]; exact pow_ne_zero _ two_ne_zero
  have h := hc.tendsto.comp n77_l9_m_p_tendsto
  have e : n74_d_c (-1) r = (1 / 2) ^ r := by
    rw [n74_d_c, n77_l9_m_qp_neg_one, show r ^ 2 + r = 2 * ((r ^ 2 + r) / 2) by
      have : 2 ∣ r ^ 2 + r := by
        rw [show r ^ 2 + r = r * (r + 1) by ring]; exact (Nat.even_mul_succ_self r).two_dvd
      omega, pow_mul]
    simp
  rw [e] at h
  exact h

lemma n77_l9_m_fC_eC (x : ℂ) : n74_d_fC x * n74_d_eC x = 1 := by
  rw [n74_d_fC, n74_d_eC, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma n77_l9_m_L_eq (r : ℕ) : (1 - (-1) ^ ((-(r : ℤ) - 1) + 1) * I) / 2 * n74_d_κ *
    cexp (π * I * (((-(r : ℤ) - 1 : ℤ) : ℂ) + 1) / 6) = n77_l9_m_L r := by
  rw [n77_l9_m_L, show (-(r : ℤ) - 1) + 1 = -(r : ℤ) by ring, zpow_neg, zpow_natCast]
  have h : ((-1 : ℂ) ^ r)⁻¹ = (-1) ^ r := by
    rcases neg_one_pow_eq_or ℂ r with h | h <;> rw [h] <;> norm_num
  rw [h]
  congr 2
  push_cast; ring

/-- `a_{−r−1}·exp(i·Cl₂/t) → L_r` on the ray. -/
theorem n77_l9_m_a_tendsto (r : ℕ) :
    Tendsto (fun ρ : ℝ ↦ n74_d_a (n74_d_p (n77_l9_xr ρ)) (-(r : ℤ) - 1) * n74_d_eC (n77_l9_xr ρ))
      (𝓝[>] 0) (𝓝 (n77_l9_m_L r)) := by
  have hε₁ : 0 < n77_l9_eps := n77_l9_eps_pos
  obtain ⟨C, r₀, hC, hr₀, h⟩ := n77_l9_cor13.2.2 (-(r : ℤ) - 1) hε₁
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hpi := Real.pi_pos
  refine ⟨min r₀ (η / (2 * π * (C + 1))), lt_min hr₀ (by positivity), fun ρ hρ hρd ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ0] at hρd
  have hxn := n77_l9_m_norm_xr hρ0
  have hx0 : n77_l9_xr ρ ≠ 0 := n77_l9_xr_ne hρ0
  have harg := n77_l9_m_arg_xr hρ0
  have hρx : ‖n77_l9_xr ρ‖ ≤ r₀ := by rw [hxn]; exact hρd.le.trans (min_le_left _ _)
  have hb := h (n77_l9_xr ρ) hx0 harg.ge (harg.le.trans n77_l9_eps_le) hρx
  rw [n77_l9_m_L_eq] at hb
  set x := n77_l9_xr ρ
  rw [dist_eq_norm, n74_d_a]
  have e : cω (n74_d_p x) (n74_d_p x ^ ((-(r : ℤ) - 1) + 1)) * n74_d_eC x - n77_l9_m_L r =
      (cω (n74_d_p x) (n74_d_p x ^ ((-(r : ℤ) - 1) + 1)) - n77_l9_m_L r * n74_d_fC x) *
        n74_d_eC x := by
    rw [sub_mul, mul_assoc, n77_l9_m_fC_eC, mul_one]
  rw [e, norm_mul]
  have hfe : ‖n74_d_fC x‖ * ‖n74_d_eC x‖ = 1 := by rw [← norm_mul, n77_l9_m_fC_eC, norm_one]
  have ht : ‖n74_d_t x‖ = 2 * π * ρ := by rw [n74_d_t_norm, hxn]
  have hρη : ρ < η / (2 * π * (C + 1)) := hρd.trans_le (min_le_right _ _)
  calc _ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ * ‖n74_d_eC x‖ :=
        mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _)
    _ = C * (2 * π * ρ) := by rw [mul_assoc, hfe, mul_one, ht]
    _ ≤ (C + 1) * (2 * π * ρ) := by gcongr; linarith
    _ < η := by
        rw [lt_div_iff₀ (by positivity)] at hρη; linarith

/-- **Step 1**: the head converges to `𝔄_{ε,R}`. -/
theorem n77_l9_m_head_tendsto (ε : ℂ) (R : ℕ) :
    Tendsto (fun ρ : ℝ ↦ (∑ r ∈ range R, ε ^ r * n74_d_c (n74_d_p (n77_l9_xr ρ)) r *
      n74_d_a (n74_d_p (n77_l9_xr ρ)) (-(r : ℤ) - 1)) * n74_d_eC (n77_l9_xr ρ))
      (𝓝[>] 0) (𝓝 (n77_l9_m_AR ε R)) := by
  simp only [sum_mul, n77_l9_m_AR]
  refine tendsto_finsetSum _ fun r _ ↦ ?_
  have h := (tendsto_const_nhds (x := ε ^ r)).mul ((n77_l9_m_c_tendsto r).mul (n77_l9_m_a_tendsto
      r))
  rw [← mul_assoc] at h
  refine h.congr fun ρ ↦ ?_
  ring

lemma n77_l9_m_geom {z : ℂ} (h : 1 - z ≠ 0) (R : ℕ) :
    ∑ i ∈ range R, z ^ i = (1 - z ^ R) / (1 - z) := by
  have hz : z ≠ 1 := fun e ↦ h (by rw [e]; ring)
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  rw [geom_sum_eq hz, div_eq_div_iff hz' h]; ring

/-- `𝔄_ε − 𝔄_{ε,R} = (κ/2)·[(εw)^R/(1 − εw) − i(−εw)^R/(1 + εw)]`, so
`|𝔄_ε − 𝔄_{ε,R}| ≤ 2κ·2^{−R}` for `ε = ±1`. -/
theorem n77_l9_m_AR_sub {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (R : ℕ) :
    ‖n74_d_A ε - n77_l9_m_AR ε R‖ ≤ 2 * n74_d_κ * (1 / 2) ^ R := by
  have hκ := n74_d_κ_pos
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  set z := ε * n74_d_w with hz
  have hzn : ‖z‖ = 1 / 2 := by rw [hz, norm_mul, hεn, n74_d_w_norm, one_mul]
  have hzn' : ‖-z‖ = 1 / 2 := by rw [norm_neg, hzn]
  have h1 : (1 : ℂ) - z ≠ 0 := by
    intro h; have := congrArg norm (sub_eq_zero.1 h); rw [norm_one, hzn] at this
    norm_num at this
  have h2 : (1 : ℂ) + z ≠ 0 := by
    intro h; have := congrArg norm (neg_eq_of_add_eq_zero_right h)
    rw [norm_neg, norm_one, hzn] at this; norm_num at this
  have h2' : (1 : ℂ) - -z ≠ 0 := by rwa [sub_neg_eq_add]
  -- the terms
  have hterm : ∀ r : ℕ, ε ^ r * (1 / 2) ^ r * n77_l9_m_L r =
      n74_d_κ / 2 * (z ^ r - I * (-z) ^ r) := by
    intro r
    have hw : n74_d_w ^ r = cexp (-(π * I * r / 6)) * (1 / 2) ^ r := by
      rw [n74_d_w, div_pow, ← Complex.exp_nat_mul, div_eq_mul_one_div _ ((2 : ℂ) ^ r),
        one_div_pow, show (r : ℂ) * -(π * I / 6) = -(π * I * r / 6) by ring]
    simp only [hz, n77_l9_m_L, neg_pow (ε * n74_d_w) r, mul_pow, hw]
    ring
  have hAR : n77_l9_m_AR ε R = n74_d_κ / 2 * ((1 - z ^ R) / (1 - z) - I * ((1 - (-z) ^ R) /
      (1 - -z))) := by
    rw [n77_l9_m_AR]
    simp only [hterm]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum]
    rw [n77_l9_m_geom h1, n77_l9_m_geom h2']
  have hA : n74_d_A ε = n74_d_κ / 2 * (1 / (1 - z) - I / (1 + z)) := by rw [n74_d_A]
  rw [hA, hAR]
  have e : n74_d_κ / 2 * (1 / (1 - z) - I / (1 + z)) -
      n74_d_κ / 2 * ((1 - z ^ R) / (1 - z) - I * ((1 - (-z) ^ R) / (1 - -z))) =
      n74_d_κ / 2 * (z ^ R / (1 - z) - I * ((-z) ^ R / (1 + z))) := by
    rw [sub_neg_eq_add]; field_simp; ring
  rw [e, norm_mul]
  have hk : ‖(n74_d_κ : ℂ) / 2‖ = n74_d_κ / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hκ.le]; simp
  rw [hk]
  have hn1 : 1 / 2 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hzn] at this; linarith
  have hn2 : 1 / 2 ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z); rw [norm_one, hzn', sub_neg_eq_add] at this; linarith
  have t1 : ‖z ^ R / (1 - z)‖ ≤ 2 * (1 / 2) ^ R := by
    rw [norm_div, norm_pow, hzn, div_le_iff₀ (by linarith)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) R
    nlinarith
  have t2 : ‖I * ((-z) ^ R / (1 + z))‖ ≤ 2 * (1 / 2) ^ R := by
    rw [norm_mul, norm_I, one_mul, norm_div, norm_pow, hzn', div_le_iff₀ (by linarith)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) R
    nlinarith
  have := norm_sub_le (z ^ R / (1 - z)) (I * ((-z) ^ R / (1 + z)))
  calc n74_d_κ / 2 * ‖z ^ R / (1 - z) - I * ((-z) ^ R / (1 + z))‖
      ≤ n74_d_κ / 2 * (2 * (1 / 2) ^ R + 2 * (1 / 2) ^ R) := by gcongr; linarith
    _ = _ := by ring

end MockTheta.N77
