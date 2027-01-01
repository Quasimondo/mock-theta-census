module

public import MockTheta.N76LT238a
public import MockTheta.N76JP292d
public import MockTheta.N76EP295
public import MockTheta.N76IT237c
import Mathlib.Tactic

/-!
# v228 Theorem 238 (b), part 1: the data of Laplace's method at the saddle `û = π/3`

Setting of `MockTheta.N76LT238a`. For complex `z` with `|z| ≤ 1/2` the point
`w(z) = π/3 + z·e^{iθ}` (`θ = π/12`) lies in the strip `0 < Re w < 2π`, where the continued
`Li₂(e^{iw})` and `(1 − e^{iw})^{−1/2}` are the principal ones. There:

* `𝔣(z) = Φ(u_s) − Φ(u_s + ze^{iθ})` (`n76_lv_f`, principal `Φ₀`) with `𝔣(0) = 𝔣′(0) = 0`,
  `𝔣″(0) = β = (√3/2)e^{iπ/3}` (`n76_lv_f_props`);
* the amplitudes `a_k = 𝔞·B_k`, `B₀ = 1`, `B_{k+1} = k!·E_k(w)` (`n76_lv_a`), holomorphic;
* `c₀·(2πτ/β)^{1/2} = e^{τ/8}·D₀` with `D₀` independent of `τ` (`n76_lv_cpow`);
* `n76_lv_local`: Lemma P295 applied on `[−1/4, 1/4]` with `𝒜 = 𝔞·𝔅_θ`, `κ = 0.05` (Lemma P293)
  and the expansion of `𝔅_θ` of Lemma P292 (d), uniformly on `𝒰`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-! ### The point `w(z)` -/

/-- `w(z) = π/3 + z·e^{iθ}`. -/
def n76_lv_w (z : ℂ) : ℂ := π / 3 + z * n76_gp_eth

lemma n76_lv_norm_eth : ‖n76_gp_eth‖ = 1 := norm_exp_ofReal_mul_I _

lemma n76_lv_w_mem {z : ℂ} (hz : ‖z‖ < 0.54) :
    n76_lv_w z ∈ n76_W ∧ n76_lv_w z ∈ ball ((π / 3 : ℝ) : ℂ) 0.54 := by
  have hpi := Real.pi_gt_three
  have hn : ‖z * n76_gp_eth‖ = ‖z‖ := by rw [norm_mul, n76_lv_norm_eth, mul_one]
  refine ⟨?_, ?_⟩
  · show |(n76_lv_w z).re - π| < π
    have h1 : (n76_lv_w z).re = π / 3 + (z * n76_gp_eth).re := by simp [n76_lv_w]
    have h2 := abs_le.1 ((abs_re_le_norm (z * n76_gp_eth)).trans hn.le)
    rw [h1, abs_lt]; constructor <;> linarith
  · rw [mem_ball, dist_eq_norm, show n76_lv_w z - ((π / 3 : ℝ) : ℂ) = z * n76_gp_eth by
      simp only [n76_lv_w]; push_cast; ring, hn]
    exact hz

lemma n76_lv_isOpen : IsOpen {z : ℂ | n76_lv_w z ∈ n76_W} :=
  (isOpen_lt (by fun_prop) continuous_const).preimage (by unfold n76_lv_w; fun_prop)

lemma n76_lv_arg (z : ℂ) : -(π / 6 : ℂ) + z * n76_gp_eth + π / 2 = n76_lv_w z := by
  simp only [n76_lv_w]; ring

/-! ### `Φ` near the saddle -/

/-- `Φ₀(u) = −u²/2 + Li₂(e^{iû})/2`, principal. -/
def n76_lv_P0 (u : ℂ) : ℂ := -u ^ 2 / 2 + n69_f_A1 (u + π / 2) / 2

/-- `Φ₀′(u) = −u + D₁(û)/2`. -/
def n76_lv_P1 (u : ℂ) : ℂ := -u + n69_f_D1 (u + π / 2) / 2

/-- `Φ₀″(u) = −1 + S(û)/2`. -/
def n76_lv_P2 (u : ℂ) : ℂ := -1 + n69_f_S (u + π / 2) / 2

lemma n76_lv_hasDerivAt_P0 {u : ℂ} (hu : u + π / 2 ∈ n76_W) :
    HasDerivAt n76_lv_P0 (n76_lv_P1 u) u := by
  have hA := (n69_f_hasDerivAt_A1 (n69_f_mem_of_strip hu)).comp u ((hasDerivAt_id u).add_const
    ((π : ℂ) / 2))
  have h := (((hasDerivAt_id u).pow 2).neg.div_const 2).add (hA.div_const 2)
  refine h.congr_deriv ?_
  simp only [n76_lv_P1, id]
  ring

lemma n76_lv_hasDerivAt_P1 {u : ℂ} (hu : u + π / 2 ∈ n76_W) :
    HasDerivAt n76_lv_P1 (n76_lv_P2 u) u := by
  have hD := (n69_f_hasDerivAt_D1 (n69_f_mem_of_strip hu)).comp u ((hasDerivAt_id u).add_const
    ((π : ℂ) / 2))
  have h := (hasDerivAt_id u).neg.add (hD.div_const 2)
  refine h.congr_deriv ?_
  simp only [n76_lv_P2, id]
  ring

/-- `𝔣(z) = Φ₀(u_s) − Φ₀(u_s + ze^{iθ})`. -/
def n76_lv_f (z : ℂ) : ℂ := n76_lv_P0 (-(π / 6)) - n76_lv_P0 (-(π / 6) + z * n76_gp_eth)

/-- `𝔣′(z) = −Φ₀′(u_s + ze^{iθ})e^{iθ}`. -/
def n76_lv_df (z : ℂ) : ℂ := -(n76_lv_P1 (-(π / 6) + z * n76_gp_eth) * n76_gp_eth)

lemma n76_lv_hasDerivAt_f {z : ℂ} (hz : n76_lv_w z ∈ n76_W) :
    HasDerivAt n76_lv_f (n76_lv_df z) z := by
  have hl : HasDerivAt (fun z : ℂ ↦ -(π / 6 : ℂ) + z * n76_gp_eth) n76_gp_eth z := by
    simpa using ((hasDerivAt_id z).mul_const n76_gp_eth).const_add (-(π / 6 : ℂ))
  have h := ((n76_lv_hasDerivAt_P0 (by rw [n76_lv_arg]; exact hz)).comp z hl).const_sub
    (n76_lv_P0 (-(π / 6)))
  exact h

lemma n76_lv_hasDerivAt_df {z : ℂ} (hz : n76_lv_w z ∈ n76_W) :
    HasDerivAt n76_lv_df (-(n76_lv_P2 (-(π / 6) + z * n76_gp_eth) * n76_gp_eth * n76_gp_eth))
      z := by
  have hl : HasDerivAt (fun z : ℂ ↦ -(π / 6 : ℂ) + z * n76_gp_eth) n76_gp_eth z := by
    simpa using ((hasDerivAt_id z).mul_const n76_gp_eth).const_add (-(π / 6 : ℂ))
  have h := (((n76_lv_hasDerivAt_P1 (by rw [n76_lv_arg]; exact hz)).comp z hl).mul_const
    n76_gp_eth).neg
  exact h

lemma n76_lv_zero_mem : n76_lv_w 0 ∈ n76_W := (n76_lv_w_mem (by simp; norm_num)).1

lemma n76_lv_one_sub : 1 - cexp (I * (π / 3)) = cexp (-(I * (π / 3))) := by
  have h0 : 1 - cexp (I * (π / 3)) ≠ 0 := by
    intro h
    have := n76_gp_log_s
    rw [h, Complex.log_zero] at this
    have h2 := congrArg Complex.im this
    simp at h2 <;> linarith [Real.pi_pos]
  rw [← n76_gp_log_s, Complex.exp_log h0]

/-- `ω = e^{iπ/6}` satisfies `ω² = √3·ω − 1`. -/
lemma n76_lv_omega : cexp (((π / 6 : ℝ) : ℂ) * I) ^ 2 =
    (Real.sqrt 3 : ℂ) * cexp (((π / 6 : ℝ) : ℂ) * I) - 1 := by
  have hω : cexp (((π / 6 : ℝ) : ℂ) * I) = (Real.sqrt 3 : ℂ) / 2 + I / 2 := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  rw [hω]
  linear_combination (-1 / 4 : ℂ) * h3 + (1 / 4 : ℂ) * I_sq

/-- `β = 𝔣″(0) = (√3/2)e^{iπ/3}`. -/
def n76_lv_beta : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)

lemma n76_lv_beta_ne : n76_lv_beta ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)

/-- `𝔣(0) = 0`, `𝔣′(0) = 0`, `𝔣″(0) = β`. -/
theorem n76_lv_f_props : n76_lv_f 0 = 0 ∧ deriv n76_lv_f 0 = 0 ∧
    deriv (deriv n76_lv_f) 0 = n76_lv_beta := by
  have hpi := Real.pi_pos
  have hd : deriv n76_lv_f =ᶠ[𝓝 0] n76_lv_df :=
    Filter.eventuallyEq_of_mem (n76_lv_isOpen.mem_nhds n76_lv_zero_mem)
      fun _ hz ↦ (n76_lv_hasDerivAt_f hz).deriv
  have hs : (-(π / 6 : ℂ) + 0 * n76_gp_eth) + π / 2 = π / 3 := by ring
  have hlog : n69_f_D1 (π / 3) = -(π / 3) := by
    rw [n69_f_D1, n76_gp_log_s]; linear_combination (π / 3 : ℂ) * I_sq
  have hS : n69_f_S (π / 3) = -cexp (((π / 6 : ℝ) : ℂ) * I) ^ 4 := by
    rw [n69_f_S, n76_lv_one_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_neg, neg_mul,
      ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  refine ⟨by simp [n76_lv_f], ?_, ?_⟩
  · rw [(n76_lv_hasDerivAt_f n76_lv_zero_mem).deriv, n76_lv_df, n76_lv_P1, hs, hlog]; ring
  · rw [hd.deriv_eq, (n76_lv_hasDerivAt_df n76_lv_zero_mem).deriv, n76_lv_P2, hs, hS]
    have he : n76_gp_eth * n76_gp_eth = cexp (((π / 6 : ℝ) : ℂ) * I) := by
      rw [n76_lp_eth, ← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : cexp (((π / 3 : ℝ) : ℂ) * I) = cexp (((π / 6 : ℝ) : ℂ) * I) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hω := n76_lv_omega
    rw [n76_lv_beta, h3]
    set ω := cexp (((π / 6 : ℝ) : ℂ) * I)
    rw [show -((-1 + -ω ^ 4 / 2) * n76_gp_eth * n76_gp_eth) = (1 + ω ^ 4 / 2) *
      (n76_gp_eth * n76_gp_eth) by ring, he]
    have h4 : ω ^ 4 = (Real.sqrt 3 : ℂ) * ω - 2 := by
      have h3' : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
      linear_combination (ω ^ 2 + (Real.sqrt 3 : ℂ) * ω + 2) * hω + ω ^ 2 * h3'
    rw [h4]; push_cast
    ring

/-! ### Holomorphy of the data -/

lemma n76_lv_ball {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) : ‖z‖ < 0.54 := by
  rw [mem_closedBall_zero_iff] at hz; linarith

lemma n76_lv_f_diff : DifferentiableOn ℂ n76_lv_f (closedBall 0 (1 / 2)) := fun z hz ↦
  (n76_lv_hasDerivAt_f (n76_lv_w_mem (n76_lv_ball hz)).1).differentiableAt.differentiableWithinAt

/-- The amplitude `𝔞(z) = e^{iu/2}(1 − e^{iû})^{−1/2}`, principal. -/
def n76_lv_amp (z : ℂ) : ℂ := cexp (I * (-(π / 6) + z * n76_gp_eth) / 2) * n76_sqA (n76_lv_w z)

/-- `B₀ = 1`, `B_{k+1}(z) = k!·E_k(w(z))`. -/
def n76_lv_B : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, z => (k.factorial : ℂ) * n76_jd_Ek k (n76_lv_w z)

/-- `a_k = 𝔞·B_k`. -/
def n76_lv_a (k : ℕ) (z : ℂ) : ℂ := n76_lv_amp z * n76_lv_B k z

lemma n76_lv_amp_diff : DifferentiableOn ℂ n76_lv_amp (closedBall 0 (1 / 2)) := fun z hz ↦ by
  have hW := (n76_lv_w_mem (n76_lv_ball hz)).1
  have h1 : DifferentiableAt ℂ n76_sqA (n76_lv_w z) :=
    (n76_sqA_diff (n76_lv_w z) (Or.inr hW)).differentiableAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hW |> fun h ↦
        Filter.mem_of_superset h fun x hx ↦ Or.inr hx)
  have h2 : DifferentiableAt ℂ (fun z ↦ n76_sqA (n76_lv_w z)) z :=
    h1.comp z (by unfold n76_lv_w; fun_prop)
  exact ((by fun_prop : DifferentiableAt ℂ
    (fun z : ℂ ↦ cexp (I * (-(π / 6) + z * n76_gp_eth) / 2)) z).mul h2).differentiableWithinAt

lemma n76_lv_a_diff (k : ℕ) : DifferentiableOn ℂ (n76_lv_a k) (closedBall 0 (1 / 2)) := by
  refine n76_lv_amp_diff.mul ?_
  cases k with
  | zero => exact differentiableOn_const 1
  | succ k =>
    intro z hz
    have hb := (n76_lv_w_mem (n76_lv_ball hz)).2
    have h1 : DifferentiableAt ℂ (n76_jd_Ek k) (n76_lv_w z) :=
      ((n76_jd_P292d (θ := π / 12) (by positivity) (by linarith [Real.pi_pos])).1 k
        (n76_lv_w z) hb).differentiableAt (isOpen_ball.mem_nhds hb)
    exact ((h1.comp z (by unfold n76_lv_w; fun_prop)).const_mul _).differentiableWithinAt

/-! ### The constant `c₀·(2πτ/β)^{1/2}` -/

/-- `D₀ = (2/√3)^{1/2}e^{−iπ/6}`. -/
def n76_lv_D0 : ℂ := cexp ((Real.log (2 / Real.sqrt 3) : ℂ) / 2 - (π / 3 : ℂ) * I / 2)

/-- `c₀·(2πτ/β)^{1/2} = e^{τ/8}·D₀` for `τ = ρe^{iφ}`, `π/12 ≤ φ < π/2`. -/
lemma n76_lv_cpow {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    n76_cz0 (ρ * cexp (φ * I)) * (2 * π * (ρ * cexp (φ * I)) / n76_lv_beta) ^ (1 / 2 : ℂ) =
      cexp (ρ * cexp (φ * I) / 8) * n76_lv_D0 := by
  have hpi := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e1 : 2 * π * (ρ * cexp (φ * I)) / n76_lv_beta =
      ((4 * π * ρ / Real.sqrt 3 : ℝ) : ℂ) * cexp ((φ - π / 3 : ℝ) * I) := by
    rw [n76_lv_beta]
    have hne : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I) ≠ 0 := n76_lv_beta_ne
    rw [div_eq_iff hne]
    have hx : cexp ((φ - π / 3 : ℝ) * I) * cexp (((π / 3 : ℝ) : ℂ) * I) = cexp (φ * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show ((4 * π * ρ / Real.sqrt 3 : ℝ) : ℂ) * cexp ((φ - π / 3 : ℝ) * I) *
        (((Real.sqrt 3 / 2 : ℝ) : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I)) =
        (((4 * π * ρ / Real.sqrt 3) * (Real.sqrt 3 / 2) : ℝ) : ℂ) *
          (cexp ((φ - π / 3 : ℝ) * I) * cexp (((π / 3 : ℝ) : ℂ) * I)) by push_cast; ring, hx,
      show (4 * π * ρ / Real.sqrt 3) * (Real.sqrt 3 / 2) = 2 * π * ρ by field_simp; ring]
    push_cast; ring
  have e2 : (2 * π * (ρ * cexp (φ * I)) : ℂ) = ((2 * π * ρ : ℝ) : ℂ) * cexp (φ * I) := by
    push_cast; ring
  rw [e1, n76_it_cpow (by positivity) (by linarith) (by linarith), n76_cz0, e2,
    n76_it_cpow (by positivity) (by linarith) (by linarith), n76_lv_D0]
  have hl : Real.log (4 * π * ρ / Real.sqrt 3) = Real.log (2 / Real.sqrt 3) +
      Real.log (2 * π * ρ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp; ring
  rw [hl, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### Laplace's method on `[−1/4, 1/4]` -/

lemma n76_lv_w_real (l : ℝ) : n76_lv_w l = π / 3 + l * cexp (((π / 12 : ℝ) : ℂ) * I) := rfl

lemma n76_lv_f_real {l : ℝ} (hl : |l| ≤ 1 / 2) : n76_lv_f l = n76_gp_f l := by
  have hW := (n76_lv_w_mem (z := l) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)).1
  have hW0 := n76_lv_zero_mem
  rw [n76_lv_f, n76_gp_f, n76_lv_P0, n76_lv_P0, n76_gp_Phi, n76_gp_Phi, n76_lv_arg, n76_L_eq_W hW]
  have h0 : (-(π / 6 : ℂ)) + π / 2 = n76_lv_w 0 := by simp only [n76_lv_w]; ring
  rw [h0, n76_L_eq_W hW0]
  rfl

lemma n76_lv_amp_real {l : ℝ} (hl : |l| ≤ 1 / 2) :
    n76_lv_amp l = cexp (I * (-(π / 6) + l * n76_gp_eth) / 2) *
      n76_sq (-(π / 6) + l * n76_gp_eth + π / 2) := by
  have hW := (n76_lv_w_mem (z := l) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)).1
  rw [n76_lv_amp, n76_lv_arg, n76_sq_eq_W hW]
  rfl

/-- `Σ_{k<K} a_k τ^k = 𝔞·(1 + Σ_{k<K−1} k!E_k(w)τ^{k+1})`. -/
lemma n76_lv_sum_a (K : ℕ) (z τ : ℂ) :
    ∑ k ∈ Finset.range (K + 1), n76_lv_a k z * τ ^ k = n76_lv_amp z *
      (1 + ∑ k ∈ Finset.range K, (k.factorial : ℂ) * n76_jd_Ek k (n76_lv_w z) * τ ^ (k + 1)) := by
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
  simp only [n76_lv_a, n76_lv_B, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `|𝔞| ≤ C` and `𝔅_θ` on `𝔏` with `|λ| ≤ 1/2`, uniformly on `𝒰`: the remainder of Lemma P292 (d)
is at most `C·|τ|^K`. -/
lemma n76_lv_approx (K : ℕ) (hK : 1 ≤ K) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∀ l : ℝ, |l| ≤ 1 / 2 →
      ‖n76_lv_amp l * n48_fB (ρ * cexp (φ * I)) (π / 12) (n76_lv_w l) -
        ∑ k ∈ Finset.range K, n76_lv_a k l * (ρ * cexp (φ * I)) ^ k‖ ≤
        C₀ * ‖(ρ * cexp (φ * I) : ℂ)‖ ^ K := by
  have hpi := Real.pi_pos
  have c5 : 0 < Real.cos (5 * π / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨-, -, hd⟩ := n76_jd_P292d (θ := π / 12) (by positivity) (by linarith)
  obtain ⟨Cd, hCd⟩ := hd K hK (2 * Real.cos (5 * π / 12)) (by positivity)
  obtain ⟨-, CA, hCA0, hCA⟩ := n76_T238a
  set C₀ := CA * |Cd| / Real.cos (5 * π / 12) ^ K
  refine ⟨C₀, by positivity, fun ρ φ hρ hρ2 hφ1 hφ2 l hl ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I)
  have hnτ : ‖τ‖ = ρ := n76_gc_norm_tau hρ rfl
  have ha : (cexp (((π / 12 : ℝ) : ℂ) * I) / τ).re = Real.cos (φ - π / 12) / ρ :=
    n76_re_exp_div hρ φ (π / 12)
  have hcos : Real.cos (5 * π / 12) ≤ Real.cos (φ - π / 12) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have ha0 : 2 * Real.cos (5 * π / 12) ≤ (cexp (((π / 12 : ℝ) : ℂ) * I) / τ).re := by
    rw [ha, le_div_iff₀ hρ]; nlinarith
  have h1 := hCd τ ha0 l hl
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [n76_lv_sum_a, ← mul_sub, norm_mul]
  have hamp : ‖n76_lv_amp l‖ ≤ CA := by
    rw [n76_lv_amp_real (by linarith)]; exact (hCA ρ φ hρ hρ2 hφ1 hφ2 l).1
  simp only [Nat.add_sub_cancel] at h1
  have h2 : ‖n48_fB τ (π / 12) (n76_lv_w l) - (1 + ∑ k ∈ Finset.range K',
      (k.factorial : ℂ) * n76_jd_Ek k (n76_lv_w l) * τ ^ (k + 1))‖ ≤
        |Cd| * (ρ / Real.cos (5 * π / 12)) ^ (K' + 1) := by
    refine h1.trans ?_
    rw [ha]
    have hcp : 0 < Real.cos (φ - π / 12) := c5.trans_le hcos
    have h3 : (Real.cos (φ - π / 12) / ρ)⁻¹ ≤ ρ / Real.cos (5 * π / 12) := by
      rw [inv_div]; exact div_le_div_of_nonneg_left hρ.le c5 hcos
    calc Cd * ((Real.cos (φ - π / 12) / ρ)⁻¹) ^ (K' + 1)
        ≤ |Cd| * ((Real.cos (φ - π / 12) / ρ)⁻¹) ^ (K' + 1) := by
          gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  calc ‖n76_lv_amp l‖ * ‖n48_fB τ (π / 12) (n76_lv_w l) - (1 + ∑ k ∈ Finset.range K',
        (k.factorial : ℂ) * n76_jd_Ek k (n76_lv_w l) * τ ^ (k + 1))‖
      ≤ CA * (|Cd| * (ρ / Real.cos (5 * π / 12)) ^ (K' + 1)) := by gcongr
    _ = C₀ * ‖τ‖ ^ (K' + 1) := by rw [hnτ, div_pow]; simp only [C₀]; field_simp

/-- **The local part**: for every `K ≥ 1` there are numbers `γ_j` and `C` with
`∫_{−1/4}^{1/4} 𝔞𝔅_θe^{−𝔣/τ} dλ = (2πτ/β)^{1/2}(Σ_{j<K} γ_jτ^j + r)`, `|r| ≤ C|τ|^K` on `𝒰`. -/
theorem n76_lv_local (K : ℕ) (hK : 1 ≤ K) :
    ∃ γ : ℕ → ℂ, ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ r : ℂ, (∫ l in (-(1 / 4 : ℝ))..(1 / 4), n76_lu_F (ρ * cexp (φ * I)) l) =
        (2 * π * (ρ * cexp (φ * I)) / n76_lv_beta) ^ (1 / 2 : ℂ) *
          (∑ j ∈ Finset.range K, γ j * (ρ * cexp (φ * I)) ^ j + r) ∧
        ‖r‖ ≤ C * ‖(ρ * cexp (φ * I) : ℂ)‖ ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hf0, hf1, hβ⟩ := n76_lv_f_props
  obtain ⟨γ, -, hγ⟩ := n76_P295 hK (by norm_num : (0 : ℝ) < 1 / 2) n76_lv_f_diff
    (fun k _ ↦ n76_lv_a_diff k) hf0 hf1 hβ n76_lv_beta_ne
  obtain ⟨C₀, hC₀, hC₀b⟩ := n76_lv_approx K hK
  obtain ⟨C, hC⟩ := hγ (1 / 4) (by norm_num) (by norm_num) 0.05 (by norm_num) C₀ hC₀
  refine ⟨γ, C, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hnτ : ‖τ‖ = ρ := n76_gc_norm_tau hρ hτ
  have hτ0 : τ ≠ 0 := by intro h; rw [h, norm_zero] at hnτ; linarith
  have h292 := n76_jb_P292b hρ (by positivity : (0 : ℝ) < π / 12) hφ1 hφ2
  -- continuity of `𝔞𝔅_θ` along `𝔏`
  have hline : Continuous (fun l : ℝ ↦ (-(π / 6 : ℂ) + l * n76_gp_eth + π / 2)) := by
    unfold n76_gp_eth; fun_prop
  have hcB : Continuous (fun l : ℝ ↦ n48_fB τ (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2)) :=
    h292.1.continuousOn.comp_continuous hline n76_lu_mem_S
  have hcS : Continuous (fun l : ℝ ↦ n76_sq (-(π / 6) + l * n76_gp_eth + π / 2)) :=
    n76_sq_diff.continuousOn.comp_continuous hline n76_lu_mem_S
  set A : ℝ → ℂ := fun l ↦ cexp (I * (-(π / 6) + l * n76_gp_eth) / 2) *
    n76_sq (-(π / 6) + l * n76_gp_eth + π / 2) *
    n48_fB τ (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2) with hA
  have hcA : Continuous A := ((by unfold n76_gp_eth; fun_prop : Continuous fun l : ℝ ↦
    cexp (I * (-(π / 6) + l * n76_gp_eth) / 2)).mul hcS).mul hcB
  obtain ⟨r, hr, hrb⟩ := hC τ hτ0 (by rw [hnτ]; linarith)
    (fun l hl ↦ by
      rw [n76_lv_f_real (by linarith), hnτ]
      have e1 : (n76_gp_f l / τ).re = n76_gp_h φ l / ρ := by
        rw [n76_gp_h, show n76_gp_f l / τ = ((1 / ρ : ℝ) : ℂ) * (cexp (-(φ * I)) * n76_gp_f l) by
          rw [hτ, Complex.exp_neg]; push_cast; field_simp, re_ofReal_mul]; ring
      rw [e1, div_le_div_iff_of_pos_right hρ]
      have h1 := n76_gp_P293 hφ1 hφ2.le l
      have h2 : l ^ 2 ≤ |l| := by
        rw [← sq_abs]; nlinarith [abs_nonneg l]
      rw [min_eq_left h2] at h1
      linarith)
    A hcA.continuousOn
    (fun l hl ↦ by
      have h := hC₀b ρ φ hρ hρ2 hφ1 hφ2 l (by linarith)
      rw [n76_lv_amp_real (by linarith)] at h
      simpa only [A, n76_lv_arg, ← mul_assoc] using h)
  refine ⟨r, ?_, hrb⟩
  rw [← hr]
  refine intervalIntegral.integral_congr fun l hl ↦ ?_
  rw [uIcc_of_le (by norm_num), mem_Icc] at hl
  have hl' : |l| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [n76_lu_F, A]
  rw [n76_lv_f_real hl']

end MockTheta.N76
