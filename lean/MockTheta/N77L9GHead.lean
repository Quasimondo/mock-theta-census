module

public import MockTheta.N77L9MT124
import Mathlib.Tactic

/-!
# v121 Theorem 124 with `O(|t|)` on the ray `α = 9/10`: the head of `G(ε)`

A copy of `MockTheta.N77GHead` for the ray `x = ρe^{iε}`, `ε = π/2 − 9/10` (`n77_l9_xr`),
`h = 2πρ = |t|`, `p = −e^{πix}`, `c_r`, `a_n = ω₀(p^{n+1})`, `L_r`, `𝔄_{ε,R}`.

The head `Σ_{r<R} ε^r c_r a_{−r−1}` is compared with `𝔄_{ε,R}` with an error `O(h)` uniform in
`R` as long as `(2R + 3)h ≤ 0.03` (`n77_l9_g_head`). Only `a_{−1}`, `a_{−2}` enter through
Corollary 13 (iii) of v120; the other blocks follow from the recurrence
`a_{−r−3} = a_{−r−1} + p^{−r−1}·a_{−r−2}` (Lemma P96 (iv) of v115, `cω_rec`), so that the errors
`e_r = a_{−r−1}·exp(i·Cl₂/t) − L_r` grow at most like `(9/5)^r·h` (`n77_l9_g_seq_e`), while
`|c_r| ≤ 0.53^r` and `|c_r − 2^{−r}| ≤ 300·h·0.6^r` (`n77_l9_g_seq_d`).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

/-! ### Two sequence lemmas -/

/-- Errors of a perturbed three-term recurrence grow at most like `(9/5)^r`. -/
theorem n77_l9_g_seq_e {e s g : ℕ → ℂ} {N : ℕ} {K h κ : ℝ} (hh : 0 ≤ h) (hκ : 0 ≤ κ)
    (hK : 5 * κ ≤ K)
    (hrec : ∀ r, r + 2 ≤ N → e (r + 2) = e r + s r * e (r + 1) + g r)
    (hs : ∀ r, r + 2 ≤ N → ‖s r‖ ≤ 1.1) (hg : ∀ r, r + 2 ≤ N → ‖g r‖ ≤ (r + 1) * h * κ)
    (h0 : ‖e 0‖ ≤ K * h) (h1 : ‖e 1‖ ≤ K * h) :
    ∀ r, r ≤ N → ‖e r‖ ≤ K * h * (9 / 5) ^ r := by
  have hK0 : 0 ≤ K := by linarith
  have key : ∀ r, r + 1 ≤ N → ‖e r‖ ≤ K * h * (9 / 5) ^ r ∧
      ‖e (r + 1)‖ ≤ K * h * (9 / 5) ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simpa using h0, ?_⟩
      simp only [zero_add, pow_one]; nlinarith [mul_nonneg hK0 hh, h1]
    | succ r ih =>
      intro hr
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨i2, ?_⟩
      rw [show r + 1 + 1 = r + 2 by ring, hrec r (by omega)]
      set M : ℝ := (9 / 5) ^ r with hM
      have hM1 : 1 + (r : ℝ) * (4 / 5) ≤ M := by
        have := one_add_mul_le_pow (a := (4 / 5 : ℝ)) (by norm_num) r
        rw [hM]; norm_num at this ⊢; linarith
      have hs' := hs r (by omega)
      have hg' := hg r (by omega)
      have hKh : 0 ≤ K * h := mul_nonneg hK0 hh
      have e1 : (9 / 5 : ℝ) ^ (r + 1) = 9 / 5 * M := by rw [pow_succ, hM]; ring
      have e2 : (9 / 5 : ℝ) ^ (r + 2) = 81 / 25 * M := by rw [pow_succ, pow_succ, hM]; ring
      rw [e1] at i2
      rw [e2]
      have t1 : ‖s r * e (r + 1)‖ ≤ 1.1 * (K * h * (9 / 5 * M)) := by
        rw [norm_mul]; exact mul_le_mul hs' i2 (norm_nonneg _) (by norm_num)
      have t2 : ((r : ℝ) + 1) * h * κ ≤ 13 / 50 * (K * h * M) := by
        have a1 : 5 * κ * h * M ≤ K * h * M := by
          have : 0 ≤ h * M := mul_nonneg hh (by linarith)
          nlinarith
        have a2 : ((r : ℝ) + 1) * (h * κ) ≤ 13 / 10 * (1 + (r : ℝ) * (4 / 5)) * (h * κ) := by
          have : 0 ≤ h * κ := mul_nonneg hh hκ
          have : 0 ≤ (r : ℝ) := r.cast_nonneg
          nlinarith
        have a3 : 13 / 10 * (1 + (r : ℝ) * (4 / 5)) * (h * κ) ≤ 13 / 10 * M * (h * κ) := by
          have : 0 ≤ h * κ := mul_nonneg hh hκ
          nlinarith
        nlinarith
      calc ‖e r + s r * e (r + 1) + g r‖ ≤ ‖e r‖ + ‖s r * e (r + 1)‖ + ‖g r‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ K * h * M + 1.1 * (K * h * (9 / 5 * M)) + 13 / 50 * (K * h * M) := by
            gcongr; exact hg'.trans t2
        _ = K * h * (81 / 25 * M) := by ring
  intro r hr
  rcases r with _ | r
  · simpa using h0
  · exact (key r hr).2

/-- `d_{r+1} = a_r d_r + (a_r − ½)·2^{−r}` with `|a_r| ≤ 0.53`, `|a_r − ½| ≤ (2r + 3)h`, `d₀ = 0`
gives `|d_r| ≤ 300·h·0.6^r`. -/
theorem n77_l9_g_seq_d {d a : ℕ → ℂ} {N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hrec : ∀ r, r + 1 ≤ N → d (r + 1) = a r * d r + (a r - 1 / 2) * (1 / 2) ^ r)
    (ha : ∀ r, r + 1 ≤ N → ‖a r‖ ≤ 0.53)
    (ha2 : ∀ r, r + 1 ≤ N → ‖a r - 1 / 2‖ ≤ (2 * r + 3) * h) (h0 : d 0 = 0) :
    ∀ r, r ≤ N → ‖d r‖ ≤ 300 * h * (0.6 : ℝ) ^ r := by
  intro r
  induction r with
  | zero => intro _; rw [h0, norm_zero]; positivity
  | succ r ih =>
    intro hr
    have i1 := ih (by omega)
    rw [hrec r hr]
    have hA := ha r hr
    have hA2 := ha2 r hr
    have e6 : (0.6 : ℝ) ^ r = (1 / 2) ^ r * (6 / 5) ^ r := by rw [← mul_pow]; norm_num
    have hb : 1 + (r : ℝ) * (1 / 5) ≤ (6 / 5 : ℝ) ^ r := by
      have := one_add_mul_le_pow (a := (1 / 5 : ℝ)) (by norm_num) r
      norm_num at this ⊢; linarith
    have hhalf : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
    have hn : ‖((1 : ℂ) / 2) ^ r‖ = (1 / 2) ^ r := by rw [norm_pow]; norm_num
    have t1 : ‖a r * d r‖ ≤ 0.53 * (300 * h * (0.6 : ℝ) ^ r) := by
      rw [norm_mul]; exact mul_le_mul hA i1 (norm_nonneg _) (by norm_num)
    have t2 : ‖(a r - 1 / 2) * (1 / 2) ^ r‖ ≤ (2 * r + 3) * h * (1 / 2) ^ r := by
      rw [norm_mul, hn]; exact mul_le_mul_of_nonneg_right hA2 hhalf
    have t3 : (2 * (r : ℝ) + 3) * h * (1 / 2) ^ r ≤ 21 * h * (0.6 : ℝ) ^ r := by
      rw [e6]
      have : 0 ≤ h * (1 / 2) ^ r := mul_nonneg hh hhalf
      have : (2 * (r : ℝ) + 3) ≤ 21 * (1 + (r : ℝ) * (1 / 5)) := by
        have := r.cast_nonneg (α := ℝ); linarith
      have : (2 * (r : ℝ) + 3) * (h * (1 / 2) ^ r) ≤ 21 * (6 / 5) ^ r * (h * (1 / 2) ^ r) := by
        have : 21 * (1 + (r : ℝ) * (1 / 5)) ≤ 21 * (6 / 5) ^ r := by linarith
        nlinarith
      nlinarith
    calc ‖a r * d r + (a r - 1 / 2) * (1 / 2) ^ r‖
        ≤ ‖a r * d r‖ + ‖(a r - 1 / 2) * (1 / 2) ^ r‖ := norm_add_le _ _
      _ ≤ 0.53 * (300 * h * (0.6 : ℝ) ^ r) + 21 * h * (0.6 : ℝ) ^ r := by
          gcongr; exact t2.trans t3
      _ = 300 * h * (0.6 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

/-! ### Powers of `p` near `−1` -/

lemma n77_l9_g_p_pow (x : ℂ) (m : ℕ) :
    n74_d_p x ^ m = (-1) ^ m * cexp (m * (π * I * x)) := by
  rw [n74_d_p, neg_pow, Complex.exp_nat_mul]

lemma n77_l9_g_norm_mz {x : ℂ} (m : ℕ) : ‖(m : ℂ) * (π * I * x)‖ = m * (2 * π * ‖x‖) / 2 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, norm_I,
    Real.norm_of_nonneg Real.pi_pos.le]
  ring

/-- `|p^m − (−1)^m| ≤ m·h` for `m·h ≤ 2` (`h = 2π|x|`). -/
lemma n77_l9_g_p_pow_sub {x : ℂ} {m : ℕ} (hm : m * (2 * π * ‖x‖) ≤ 2) :
    ‖n74_d_p x ^ m - (-1) ^ m‖ ≤ m * (2 * π * ‖x‖) := by
  rw [n77_l9_g_p_pow, show (-1 : ℂ) ^ m * cexp (m * (π * I * x)) - (-1) ^ m =
    (-1) ^ m * (cexp (m * (π * I * x)) - 1) by ring, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  have h1 : ‖(m : ℂ) * (π * I * x)‖ ≤ 1 := by rw [n77_l9_g_norm_mz]; linarith
  refine (Complex.norm_exp_sub_one_le h1).trans ?_
  rw [n77_l9_g_norm_mz]; linarith

/-- `|p^{−m} − (−1)^{−m}| ≤ m·h` for `m·h ≤ 2`. -/
lemma n77_l9_g_p_inv_sub {x : ℂ} {m : ℕ} (hm : m * (2 * π * ‖x‖) ≤ 2) :
    ‖(n74_d_p x ^ m)⁻¹ - ((-1 : ℂ) ^ m)⁻¹‖ ≤ m * (2 * π * ‖x‖) := by
  rw [n77_l9_g_p_pow, mul_inv, ← Complex.exp_neg, show ((-1 : ℂ) ^ m)⁻¹ * cexp (-(m * (π * I * x)))
    - ((-1) ^ m)⁻¹ = ((-1) ^ m)⁻¹ * (cexp (-(m * (π * I * x))) - 1) by ring, norm_mul, norm_inv,
    norm_pow, norm_neg, norm_one, one_pow, inv_one, one_mul]
  have h1 : ‖-((m : ℂ) * (π * I * x))‖ ≤ 1 := by rw [norm_neg, n77_l9_g_norm_mz]; linarith
  refine (Complex.norm_exp_sub_one_le h1).trans ?_
  rw [norm_neg, n77_l9_g_norm_mz]; linarith

lemma n77_l9_g_p_ne (x : ℂ) : n74_d_p x ≠ 0 := by
  rw [n74_d_p]; exact neg_ne_zero.2 (Complex.exp_ne_zero _)

/-! ### The blocks -/

/-- `b_r = a_{−r−1} = ω₀(p^{−r})`. -/
def n77_l9_g_b (p : ℂ) (r : ℕ) : ℂ := cω p ((p ^ r)⁻¹)

lemma n77_l9_g_a_eq (p : ℂ) (r : ℕ) : n74_d_a p (-(r : ℤ) - 1) = n77_l9_g_b p r := by
  rw [n74_d_a, n77_l9_g_b, show -(r : ℤ) - 1 + 1 = -(r : ℤ) by ring, zpow_neg, zpow_natCast]

/-- The recurrence `b_{r+2} = b_r + p^{−(r+1)}·b_{r+1}` (Lemma P96 (iv) of v115). -/
lemma n77_l9_g_b_rec {p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (r : ℕ) :
    n77_l9_g_b p (r + 2) = n77_l9_g_b p r + (p ^ (r + 1))⁻¹ * n77_l9_g_b p (r + 1) := by
  have h := cω_rec hp ((p ^ (r + 2))⁻¹)
  have e1 : p ^ 2 * (p ^ (r + 2))⁻¹ = (p ^ r)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (p ^ 2), mul_assoc, mul_inv_cancel₀
      (pow_ne_zero _ hp0), mul_one]
  have e2 : p * (p ^ (r + 2))⁻¹ = (p ^ (r + 1))⁻¹ := by
    rw [show r + 2 = (r + 1) + 1 by ring, pow_succ, mul_inv, ← mul_assoc, mul_comm p,
      mul_assoc, mul_inv_cancel₀ hp0, mul_one]
  rw [e1, e2] at h
  simpa [n77_l9_g_b] using h

lemma n77_l9_g_p_xr {ρ : ℝ} (hρ : 0 < ρ) : ‖n74_d_p (n77_l9_xr ρ)‖ < 1 := by
  rw [n77_l9_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
  have := n77_l9_k_s_pos; have := Real.pi_pos; positivity

lemma n77_l9_g_L_norm (r : ℕ) : ‖n77_l9_m_L r‖ ≤ n74_d_κ := by
  have hκ := n74_d_κ_pos
  rw [n77_l9_m_L, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  have h1 : ‖cexp (-(π * I * r / 6))‖ = 1 := by rw [Complex.norm_exp]; simp
  have h2 : ‖(1 - (-1) ^ r * I) / 2‖ ≤ 1 := by
    rw [norm_div]
    have : ‖1 - (-1 : ℂ) ^ r * I‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_I]; norm_num
    rw [div_le_one (by norm_num)]; simpa using this
  rw [h1, mul_one]
  nlinarith

/-- `b_r·exp(i·Cl₂/t) → L_r` on the ray. -/
lemma n77_l9_g_b_tendsto (r : ℕ) :
    Tendsto (fun ρ : ℝ ↦ n77_l9_g_b (n74_d_p (n77_l9_xr ρ)) r * n74_d_eC (n77_l9_xr ρ))
      (𝓝[>] 0) (𝓝 (n77_l9_m_L r)) :=
  (n77_l9_m_a_tendsto r).congr fun ρ ↦ by rw [n77_l9_g_a_eq]

/-- The limit recurrence `L_{r+2} = L_r + (−1)^{−(r+1)}·L_{r+1}`. -/
theorem n77_l9_g_L_rec (r : ℕ) :
    n77_l9_m_L (r + 2) = n77_l9_m_L r + ((-1 : ℂ) ^ (r + 1))⁻¹ * n77_l9_m_L (r + 1) := by
  have hs : Tendsto (fun ρ : ℝ ↦ (n74_d_p (n77_l9_xr ρ) ^ (r + 1))⁻¹) (𝓝[>] 0)
      (𝓝 (((-1 : ℂ) ^ (r + 1))⁻¹)) :=
    (n77_l9_m_p_tendsto.pow (r + 1)).inv₀ (pow_ne_zero _ (by norm_num))
  have h2 := ((n77_l9_g_b_tendsto r).add (hs.mul (n77_l9_g_b_tendsto (r + 1))))
  refine tendsto_nhds_unique (n77_l9_g_b_tendsto (r + 2)) (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [n77_l9_g_b_rec (n77_l9_g_p_xr hρ) (n77_l9_g_p_ne _)]
  ring

/-- `|b_r·exp(i·Cl₂/t) − L_r| ≤ C·h` on the ray, for each fixed `r` (Corollary 13 (iii)). -/
theorem n77_l9_g_e_base (r : ℕ) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
    ‖n77_l9_g_b (n74_d_p (n77_l9_xr ρ)) r * n74_d_eC (n77_l9_xr ρ) - n77_l9_m_L r‖ ≤
      C * (2 * π * ρ) := by
  have hε₁ : 0 < n77_l9_eps := n77_l9_eps_pos
  obtain ⟨C, r₀, hC, hr₀, h⟩ := n77_l9_cor13.2.2 (-(r : ℤ) - 1) hε₁
  refine ⟨C, r₀, hC, hr₀, fun ρ hρ0 hρ ↦ ?_⟩
  have hxn := n77_l9_m_norm_xr hρ0
  have hx0 : n77_l9_xr ρ ≠ 0 := n77_l9_xr_ne hρ0
  have harg := n77_l9_m_arg_xr hρ0
  have hb := h (n77_l9_xr ρ) hx0 harg.ge (harg.le.trans n77_l9_eps_le) (by rw [hxn]; exact hρ)
  rw [n77_l9_m_L_eq] at hb
  set x := n77_l9_xr ρ
  rw [← n77_l9_g_a_eq, n74_d_a]
  have e : cω (n74_d_p x) (n74_d_p x ^ ((-(r : ℤ) - 1) + 1)) * n74_d_eC x - n77_l9_m_L r =
      (cω (n74_d_p x) (n74_d_p x ^ ((-(r : ℤ) - 1) + 1)) - n77_l9_m_L r * n74_d_fC x) *
        n74_d_eC x := by
    rw [sub_mul, mul_assoc, n77_l9_m_fC_eC, mul_one]
  rw [e, norm_mul]
  have hfe : ‖n74_d_fC x‖ * ‖n74_d_eC x‖ = 1 := by rw [← norm_mul, n77_l9_m_fC_eC, norm_one]
  have ht : ‖n74_d_t x‖ = 2 * π * ρ := by rw [n74_d_t_norm, hxn]
  calc _ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ * ‖n74_d_eC x‖ :=
        mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _)
    _ = C * (2 * π * ρ) := by rw [mul_assoc, hfe, mul_one, ht]

/-! ### The coefficients `c_r` -/

/-- `c_{r+1} = c_r·p^{2r+2}/(1 − p^{2r+3})`. -/
lemma n77_l9_g_c_succ (p : ℂ) (r : ℕ) :
    n74_d_c p (r + 1) = n74_d_c p r * (p ^ (2 * r + 2) / (1 - p ^ (2 * r + 3))) := by
  rw [n74_d_c, n74_d_c, qPochhammer_succ', div_mul_div_comm, ← pow_add, ← pow_mul, ← pow_add]
  congr 2 <;> ring_nf

lemma n77_l9_g_c_zero (p : ℂ) : n74_d_c p 0 = 1 := by simp [n74_d_c, qPochhammer]

/-- For `(2r + 3)h ≤ 0.03`: `|p^{2r+2}/(1 − p^{2r+3}) − ½| ≤ (2r + 3)h` and the ratio is
at most `0.53`. -/
theorem n77_l9_g_ratio {x : ℂ} {r : ℕ} (hr : (2 * r + 3) * (2 * π * ‖x‖) ≤ 0.03) :
    ‖n74_d_p x ^ (2 * r + 2) / (1 - n74_d_p x ^ (2 * r + 3)) - 1 / 2‖ ≤
      (2 * r + 3) * (2 * π * ‖x‖) ∧
    ‖n74_d_p x ^ (2 * r + 2) / (1 - n74_d_p x ^ (2 * r + 3))‖ ≤ 0.53 := by
  set h := 2 * π * ‖x‖ with hh
  have hh0 : 0 ≤ h := by positivity
  set p := n74_d_p x
  have hN := n77_l9_g_p_pow_sub (x := x) (m := 2 * r + 2) (by push_cast; linarith)
  have hD := n77_l9_g_p_pow_sub (x := x) (m := 2 * r + 3) (by push_cast; linarith)
  rw [show (-1 : ℂ) ^ (2 * r + 2) = 1 by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num] at hN
  rw [show (-1 : ℂ) ^ (2 * r + 3) = -1 by
      rw [show 2 * r + 3 = 2 * (r + 1) + 1 by ring, pow_succ, pow_mul]; norm_num,
    sub_neg_eq_add] at hD
  push_cast at hN hD
  set D := 1 - p ^ (2 * r + 3) with hDdef
  have hD2 : ‖D - 2‖ ≤ (2 * r + 3) * h := by
    rw [show D - 2 = -(p ^ (2 * r + 3) + 1) by rw [hDdef]; ring, norm_neg]; exact hD
  have hDn : 1.97 ≤ ‖D‖ := by
    have h3 := norm_sub_norm_le (2 : ℂ) (2 - D)
    rw [show (2 : ℂ) - (2 - D) = D by ring, norm_sub_rev] at h3
    norm_num at h3
    linarith
  have hD0 : D ≠ 0 := by intro h0; rw [h0, norm_zero] at hDn; norm_num at hDn
  have e : p ^ (2 * r + 2) / D - 1 / 2 =
      (2 * (p ^ (2 * r + 2) - 1) - (D - 2)) / (2 * D) := by field_simp; ring
  have hnum : ‖2 * (p ^ (2 * r + 2) - 1) - (D - 2)‖ ≤ 3 * ((2 * r + 3) * h) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith
  have h1 : ‖p ^ (2 * r + 2) / D - 1 / 2‖ ≤ (2 * r + 3) * h := by
    rw [e, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by
      have := norm_nonneg D; linarith)]
    have : 0 ≤ (2 * (r : ℝ) + 3) * h := by positivity
    nlinarith
  refine ⟨h1, ?_⟩
  have := norm_le_norm_add_norm_sub' (p ^ (2 * r + 2) / D) (1 / 2 : ℂ)
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
  linarith

/-! ### The head -/

/-- **The head with `O(h)`**: for `ε` with `|ε| = 1` there are `K`, `ρ₁` such that on the ray,
for `0 < ρ ≤ ρ₁` and every `R` with `(2R + 3)h ≤ 0.03` (`h = 2πρ`),
`|Σ_{r<R} ε^r c_r a_{−r−1}·exp(i·Cl₂/t) − 𝔄_{ε,R}| ≤ K·h`. -/
theorem n77_l9_g_head {ε : ℂ} (hε : ‖ε‖ = 1) : ∃ K ρ₁ : ℝ, 0 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ →
    ρ ≤ ρ₁ → ∀ R : ℕ, (2 * R + 3) * (2 * π * ρ) ≤ 0.03 →
    ‖(∑ r ∈ range R, ε ^ r * n74_d_c (n74_d_p (n77_l9_xr ρ)) r *
      n74_d_a (n74_d_p (n77_l9_xr ρ)) (-(r : ℤ) - 1)) * n74_d_eC (n77_l9_xr ρ) - n77_l9_m_AR ε R‖ ≤
      K * (2 * π * ρ) := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨C₀, r₀, hC₀, hr₀, h0⟩ := n77_l9_g_e_base 0
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := n77_l9_g_e_base 1
  set Ke := C₀ + C₁ + 5 * n74_d_κ with hKe
  have hKe0 : 0 ≤ Ke := by positivity
  refine ⟨Ke * 22 + 750 * n74_d_κ, min r₀ r₁, by positivity, lt_min hr₀ hr₁,
    fun ρ hρ0 hρ R hR ↦ ?_⟩
  set x := n77_l9_xr ρ with hx
  set p := n74_d_p x with hpdef
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hxn : ‖x‖ = ρ := n77_l9_m_norm_xr hρ0
  have hp := n77_l9_g_p_xr hρ0
  have hp0 : p ≠ 0 := n77_l9_g_p_ne _
  set E := n74_d_eC x
  set e : ℕ → ℂ := fun r ↦ n77_l9_g_b p r * E - n77_l9_m_L r with he
  set s : ℕ → ℂ := fun r ↦ (p ^ (r + 1))⁻¹ with hs
  set g : ℕ → ℂ := fun r ↦ (s r - ((-1 : ℂ) ^ (r + 1))⁻¹) * n77_l9_m_L (r + 1) with hg
  have hRh : (R : ℝ) * h ≤ 0.015 := by nlinarith
  -- the errors of the blocks
  have hrec : ∀ r, r + 2 ≤ R → e (r + 2) = e r + s r * e (r + 1) + g r := by
    intro r _
    simp only [he, hs, hg]
    rw [n77_l9_g_b_rec hp hp0, n77_l9_g_L_rec]
    ring
  have hsg : ∀ r, r + 2 ≤ R → ‖s r - ((-1 : ℂ) ^ (r + 1))⁻¹‖ ≤ (r + 1) * h := by
    intro r hr
    have hr' : ((r + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast (by omega : r + 1 ≤ R)
    have := n77_l9_g_p_inv_sub (x := x) (m := r + 1) (by rw [hxn]; push_cast at hr' ⊢; nlinarith)
    rw [hxn] at this; push_cast at this; exact this
  have hs1 : ∀ r, r + 2 ≤ R → ‖s r‖ ≤ 1.1 := by
    intro r hr
    have h1 := hsg r hr
    have hr' : ((r : ℝ) + 1) ≤ R := by exact_mod_cast (by omega : r + 1 ≤ R)
    have h2 := norm_le_norm_add_norm_sub' (s r) (((-1 : ℂ) ^ (r + 1))⁻¹)
    have hσ : ‖((-1 : ℂ) ^ (r + 1))⁻¹‖ = 1 := by simp
    rw [hσ] at h2
    nlinarith
  have hg1 : ∀ r, r + 2 ≤ R → ‖g r‖ ≤ (r + 1) * h * n74_d_κ := by
    intro r hr
    simp only [hg]
    rw [norm_mul]
    exact mul_le_mul (hsg r hr) (n77_l9_g_L_norm _) (norm_nonneg _) (by positivity)
  have he0 : ‖e 0‖ ≤ Ke * h := (h0 ρ hρ0 (hρ.trans (min_le_left _ _))).trans
    (by gcongr; linarith)
  have he1 : ‖e 1‖ ≤ Ke * h := (h1 ρ hρ0 (hρ.trans (min_le_right _ _))).trans
    (by gcongr; linarith)
  have hE := n77_l9_g_seq_e hh0.le hκ.le (by linarith) hrec hs1 hg1 he0 he1
  -- the coefficients
  set a : ℕ → ℂ := fun r ↦ p ^ (2 * r + 2) / (1 - p ^ (2 * r + 3)) with ha
  set d : ℕ → ℂ := fun r ↦ n74_d_c p r - (1 / 2) ^ r with hd
  have hrat : ∀ r, r + 1 ≤ R → ‖a r - 1 / 2‖ ≤ (2 * r + 3) * h ∧ ‖a r‖ ≤ 0.53 := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have := n77_l9_g_ratio (x := x) (r := r) (by rw [hxn]; nlinarith)
    rw [hxn] at this; exact this
  have hD := n77_l9_g_seq_d (d := d) (a := a) (N := R) hh0.le
    (fun r _ ↦ by simp only [hd, ha]; rw [n77_l9_g_c_succ]; ring)
    (fun r hr ↦ (hrat r hr).2) (fun r hr ↦ (hrat r hr).1)
    (by simp only [hd]; rw [n77_l9_g_c_zero]; simp)
  have hC : ∀ r, r ≤ R → ‖n74_d_c p r‖ ≤ (0.53 : ℝ) ^ r := by
    intro r
    induction r with
    | zero => intro _; rw [n77_l9_g_c_zero]; simp
    | succ r ih =>
      intro hr
      rw [n77_l9_g_c_succ, norm_mul, pow_succ]
      exact mul_le_mul (ih (by omega)) (hrat r hr).2 (norm_nonneg _) (pow_nonneg (by norm_num) _)
  -- assemble
  have hsum : (∑ r ∈ range R, ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)) * E -
      n77_l9_m_AR ε R = ∑ r ∈ range R, ε ^ r * (n74_d_c p r * e r + d r * n77_l9_m_L r) := by
    rw [n77_l9_m_AR, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [he, hd]
    rw [n77_l9_g_a_eq]
    ring
  rw [hsum]
  have hterm : ∀ r ∈ range R, ‖ε ^ r * (n74_d_c p r * e r + d r * n77_l9_m_L r)‖ ≤
      Ke * h * (0.954 : ℝ) ^ r + 300 * h * n74_d_κ * (0.6 : ℝ) ^ r := by
    intro r hr
    have hr' : r ≤ R := (mem_range.1 hr).le
    rw [norm_mul, norm_pow, hε, one_pow, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 : ‖n74_d_c p r‖ * ‖e r‖ ≤ (0.53 : ℝ) ^ r * (Ke * h * (9 / 5) ^ r) :=
      mul_le_mul (hC r hr') (hE r hr') (norm_nonneg _) (pow_nonneg (by norm_num) _)
    have t2 : ‖d r‖ * ‖n77_l9_m_L r‖ ≤ 300 * h * (0.6 : ℝ) ^ r * n74_d_κ :=
      mul_le_mul (hD r hr') (n77_l9_g_L_norm r) (norm_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _))
    have e1 : (0.53 : ℝ) ^ r * (Ke * h * (9 / 5) ^ r) = Ke * h * (0.954 : ℝ) ^ r := by
      rw [show (0.954 : ℝ) = 0.53 * (9 / 5) by norm_num, mul_pow]; ring
    linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have g1 : ∑ i ∈ range R, (0.954 : ℝ) ^ i ≤ 22 := by
    rw [geom_sum_eq (by norm_num)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.954) R
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have g2 : ∑ i ∈ range R, (0.6 : ℝ) ^ i ≤ 2.5 := by
    rw [geom_sum_eq (by norm_num)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.6) R
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have hKh : 0 ≤ Ke * h := by positivity
  have hκh : 0 ≤ 300 * h * n74_d_κ := by positivity
  have := mul_le_mul_of_nonneg_left g1 hKh
  have := mul_le_mul_of_nonneg_left g2 hκh
  nlinarith

end MockTheta.N77
