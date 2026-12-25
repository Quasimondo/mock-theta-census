module

public import MockTheta.N73DTheta
public import MockTheta.N55EP60
public import MockTheta.N55EP67
public import MockTheta.N20T90P51
import Mathlib.Tactic

/-!
# Tools for Theorem 89 of v88: lattice cosets, the poles of the sums, holomorphy in `a`

Notation of v88 (`MockTheta.N73EP57`): `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`,
`z = e^{2πia}`, `T = e^{πi(2a−1)/x}`, `E = e^{2πic₀}`, `w̃ = e^{2πic₀/x}`. New:

* `n73d_L x β = β + ℤ + xℤ` (a coset of the lattice of periods in the variable `a`); it is
  countable, its points are uniformly separated, and near every point there is no other point
  of it (`n73d_L_eventually`);
* `n73d_jQ_ne`, `n73d_jP_ne`: the theta functions in the denominators of the sums vanish only on
  such cosets;
* `n73d_g_diff`: the sums `g_ν` of Theorem 78 of v81 composed with a holomorphic map without
  zeros are holomorphic off the zeros of `θ₁(ν·)`;
* `n73d_j0_diff`, `n73d_i0_diff`, `n73d_i1_diff`: `j₀`, `i₀`, `i₁` are entire in `a`;
* `n73d_vanish`: an entire function of `a` with period `1` and `L_E·u = γ` vanishes and
  `γ = 0`, for `−E ∉ Q^ℤ` (Lemma P60 of v88 in the variable `a`);
* `n73d_eq_of_countable`: two continuous functions that agree off a countable set agree.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N27 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N55
  MockTheta.Z9 QSeries.AppellLerch

variable {x : ℂ}

/-! ### Lattice cosets -/

/-- The coset `β + ℤ + xℤ`. -/
def n73d_L (x β : ℂ) : Set ℂ := {a | ∃ m n : ℤ, a = β + m + n * x}

lemma n73d_L_countable (x β : ℂ) : (n73d_L x β).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ ↦ β + p.1 + p.2 * x)).mono ?_
  rintro a ⟨m, n, rfl⟩
  exact ⟨(m, n), rfl⟩

lemma n73d_mem_L {β a : ℂ} (m n : ℤ) : β + m + n * x ∈ n73d_L x β := ⟨m, n, rfl⟩

lemma n73d_L_shift {β a : ℂ} (m n : ℤ) (h : a ∉ n73d_L x β) : a + m + n * x ∉ n73d_L x β := by
  rintro ⟨m', n', h'⟩
  exact h ⟨m' - m, n' - n, by push_cast; linear_combination h'⟩

lemma n73d_L_add_one {β a : ℂ} (h : a ∉ n73d_L x β) : a + 1 ∉ n73d_L x β := by
  simpa using n73d_L_shift (x := x) 1 0 h

lemma n73d_L_add_x {β a : ℂ} (h : a ∉ n73d_L x β) : a + x ∉ n73d_L x β := by
  simpa using n73d_L_shift (x := x) 0 1 h

lemma n73d_L_add_two_x {β a : ℂ} (h : a ∉ n73d_L x β) : a + 2 * x ∉ n73d_L x β := by
  simpa using n73d_L_shift (x := x) 0 2 h

/-- Two points of a coset closer than `min 1 |Im x|` coincide. -/
lemma n73d_L_sep (hx : x.im ≠ 0) {β a b : ℂ} (ha : a ∈ n73d_L x β) (hb : b ∈ n73d_L x β)
    (hab : ‖a - b‖ < min 1 |x.im|) : a = b := by
  obtain ⟨m, n, rfl⟩ := ha
  obtain ⟨m', n', rfl⟩ := hb
  have him : |((m : ℂ) - m' + (n - n') * x).im| ≤ ‖((m : ℂ) - m' + (n - n') * x)‖ :=
    Complex.abs_im_le_norm _
  have e : β + m + n * x - (β + m' + n' * x) = (m : ℂ) - m' + (n - n') * x := by ring
  rw [e] at hab
  have hi : ((m : ℂ) - m' + (n - n') * x).im = (n - n' : ℝ) * x.im := by simp
  rw [hi] at him
  by_cases hn : n = n'
  · subst hn
    by_cases hm : m = m'
    · subst hm; rfl
    · exfalso
      have h1 : (1 : ℝ) ≤ ‖((m : ℂ) - m' + (n - n) * x)‖ := by
        rw [sub_self, zero_mul, add_zero, ← Int.cast_sub, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
      linarith [min_le_left 1 |x.im|]
  · exfalso
    have h1 : (1 : ℝ) ≤ |(n : ℝ) - n'| := by
      rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hn)
    have h2 : |x.im| ≤ |((n : ℝ) - n') * x.im| := by
      rw [abs_mul]; nlinarith [abs_nonneg x.im]
    linarith [min_le_right 1 |x.im|]

/-- Near every point there is no other point of a coset. -/
lemma n73d_L_eventually (hx : x.im ≠ 0) (β p : ℂ) : ∀ᶠ a in 𝓝[≠] p, a ∉ n73d_L x β := by
  set r := min 1 |x.im| / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min 1 |x.im| := lt_min one_pos (abs_pos.2 hx)
    linarith
  have huniq : ∀ a ∈ n73d_L x β, ∀ b ∈ n73d_L x β, ‖a - p‖ < r → ‖b - p‖ < r → a = b := by
    intro a ha b hb h1 h2
    refine n73d_L_sep hx ha hb ?_
    calc ‖a - b‖ = ‖(a - p) - (b - p)‖ := by ring_nf
      _ ≤ ‖a - p‖ + ‖b - p‖ := norm_sub_le _ _
      _ < min 1 |x.im| := by linarith
  by_cases hq : ∃ q ∈ n73d_L x β, q ≠ p ∧ ‖q - p‖ < r
  · obtain ⟨q, hq, hqp, hqr⟩ := hq
    have hd : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
    have hball : Metric.ball p ‖q - p‖ ∈ 𝓝 p := Metric.ball_mem_nhds p hd
    filter_upwards [nhdsWithin_le_nhds hball] with a ha haL
    have ha' : ‖a - p‖ < ‖q - p‖ := by rwa [Metric.mem_ball, dist_eq_norm] at ha
    have := huniq a haL q hq (by linarith) hqr
    subst this
    exact lt_irrefl _ ha'
  · push_neg at hq
    have hball : Metric.ball p r ∈ 𝓝 p := Metric.ball_mem_nhds p hr0
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with a ha hap haL
    rw [Metric.mem_ball, dist_eq_norm] at ha
    exact absurd ha (not_lt.2 (hq a haL hap))

lemma n73d_L_eventually_nhds (hx : x.im ≠ 0) {β p : ℂ} (hp : p ∉ n73d_L x β) :
    ∀ᶠ a in 𝓝 p, a ∉ n73d_L x β := by
  have h := eventually_nhdsWithin_iff.1 (n73d_L_eventually hx β p)
  filter_upwards [h] with a ha
  by_cases hap : a = p
  · rw [hap]; exact hp
  · exact ha hap

/-- Two continuous functions that agree off a countable set agree. -/
lemma n73d_eq_of_countable {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) {S : Set ℂ}
    (hS : S.Countable) (h : ∀ a, a ∉ S → f a = g a) : ∀ a, f a = g a := by
  have hd : Dense Sᶜ := hS.dense_compl ℂ
  intro a
  exact congrFun (hf.ext_on hd hg fun b hb ↦ h b hb) a

/-! ### Zeros of the theta functions -/

/-- `−e^{2πi(β + a)} ∉ Q^ℤ` off the coset `½ − β + ℤ + xℤ`. -/
lemma n73d_jQ_ne (hx : x.im < 0) {β a : ℂ} (h : a ∉ n73d_L x (1 / 2 - β)) :
    jTheta (n73e_Q x) (-cexp (2 * π * I * (β + a))) ≠ 0 := by
  refine jTheta_ne_zero (n73d_eQ_ne x) (n73d_norm_Q hx) (neg_ne_zero.2 (Complex.exp_ne_zero _))
    fun k hk ↦ h ?_
  have e1 : -cexp (2 * π * I * (β + a)) = cexp (2 * π * I * (β + a) + π * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e2 : n73e_Q x ^ k = cexp (k * (-(2 * π * I * x))) := by
    rw [n73e_Q, ← Complex.exp_int_mul]
  rw [e1, e2, Complex.exp_eq_exp_iff_exists_int] at hk
  obtain ⟨n, hn⟩ := hk
  refine ⟨n - 1, -k, ?_⟩
  push_cast
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ hpi
  linear_combination hn

/-- `e^{2πi(β + a − ½)/x}·P^{2k} ∉ P^{2ℤ}` off the coset `½ − β + ℤ + xℤ`. -/
lemma n73d_jP_ne (hx : x.im < 0) {β a : ℂ} (k : ℤ) (h : a ∉ n73d_L x (1 / 2 - β)) :
    jTheta (n73e_P x ^ 2) (cexp (2 * π * I * (β + a - 1 / 2) / x) * (n73e_P x ^ 2) ^ k) ≠ 0 := by
  have hx0 := n27_x_ne_zero hx
  refine jTheta_ne_zero (n73d_P2_ne x) (n73d_norm_P2 hx)
    (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (n73d_P2_ne x))) fun j hj ↦ h ?_
  have e2 : ∀ l : ℤ, (n73e_P x ^ 2) ^ l = cexp (l * (2 * π * I / x)) := fun l ↦ by
    rw [n73d_P2_eq, ← Complex.exp_int_mul]
  rw [e2, e2, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hj
  obtain ⟨n, hn⟩ := hj
  refine ⟨j - k, n, ?_⟩
  push_cast
  have hpi : (2 * π * I / x : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hx0]
  apply mul_left_cancel₀ hpi
  field_simp
  field_simp at hn
  linear_combination hn

/-- `μ = e^{2πiα} ∉ Q^ℤ` for `α ∉ ℤ + xℤ`. -/
lemma n73d_mu_ne (hx : x.im < 0) {α : ℂ} (h : α ∉ n73d_L x 0) (k : ℤ) :
    cexp (2 * π * I * α) ≠ n73e_Q x ^ k := by
  intro hk
  rw [n73e_Q, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int] at hk
  obtain ⟨n, hn⟩ := hk
  refine h ⟨n, -k, ?_⟩
  push_cast
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ hpi
  linear_combination hn

/-- `ν = e^{2πiα/x} ∉ P^{2ℤ}` for `α ∉ ℤ + xℤ`. -/
lemma n73d_nu_ne (hx : x.im < 0) {α : ℂ} (h : α ∉ n73d_L x 0) (k : ℤ) :
    cexp (2 * π * I * α / x) ≠ (n73e_P x ^ 2) ^ k := by
  have hx0 := n27_x_ne_zero hx
  intro hk
  rw [n73d_P2_eq, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int] at hk
  obtain ⟨n, hn⟩ := hk
  refine h ⟨k, n, ?_⟩
  have hpi : (2 * π * I / x : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hx0]
  apply mul_left_cancel₀ hpi
  field_simp
  field_simp at hn
  linear_combination hn

/-! ### Holomorphy in `a` -/

/-- `a ↦ g_ν(w(a))` is holomorphic where `θ₁(ν·w(a)) ≠ 0`, for `w` holomorphic without zeros. -/
lemma n73d_g_diff {B s ν : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) {w : ℂ → ℂ} {a : ℂ} (hw : DifferentiableAt ℂ w a)
    (hw0 : ∀ a', w a' ≠ 0) (hθ : n20_theta B (ν * w a) ≠ 0) :
    DifferentiableAt ℂ (fun a ↦ n20_g B s ν (w a)) a := by
  have e : (fun a ↦ n20_g B s ν (w a)) =
      fun a ↦ n20_gNum B s ν (w a) / (w a * n20_theta B (ν * w a)) :=
    funext fun a' ↦ n20_g_eq_div hB0 hB s hν0 hν (hw0 a')
  rw [e]
  have hN : DifferentiableAt ℂ (fun a ↦ n20_gNum B s ν (w a)) a :=
    ((n20_differentiableOn_gNum hB0 hB s hν0 hν).differentiableAt
      (isOpen_compl_singleton.mem_nhds (hw0 a))).comp a hw
  have hT : DifferentiableAt ℂ (fun a ↦ n20_theta B (ν * w a)) a := by
    unfold n20_theta
    have h0 : -(ν * w a) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hν0 (hw0 a))
    exact (differentiableAt_jTheta hB h0).comp a ((hw.const_mul ν).neg)
  exact hN.div (hw.mul hT) (mul_ne_zero (hw0 a) hθ)

lemma n73d_nu_diff (x c₀ : ℂ) : Differentiable ℂ fun a ↦ n39_nu x a c₀ := by
  unfold n39_nu
  fun_prop

lemma n73d_FI_diff (hx : x ∈ slitPlane) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun a ↦ n33_FI x (f a) := by
  have hd := n33_propE.2.1
  have ho : IsOpen (slitPlane ×ˢ (univ : Set ℂ)) := isOpen_slitPlane.prod isOpen_univ
  intro a
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (x, f a) :=
    hd.differentiableAt (ho.mem_nhds ⟨hx, mem_univ _⟩)
  exact h1.comp (f := fun a ↦ (x, f a)) a ((differentiableAt_const x).prodMk (hf a))

theorem n73d_j0_diff (hx : x ∈ slitPlane) {c₀ : ℂ} {δ h₀ : ℝ} (ha : n34_l_adm x c₀ 0 δ h₀) :
    Differentiable ℂ (n73e_j0 x c₀ δ h₀) := by
  have hd := n39_J_diff 0 δ h₀
  have ho := (n39_dom_open 0 δ h₀).prod (isOpen_univ (X := ℂ))
  intro a
  have h1 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ h₀ q.1.1 q.1.2 q.2)
      ((x, c₀), (a - c₀) / z9_b x) :=
    hd.differentiableAt (ho.mem_nhds ⟨⟨hx, ha⟩, mem_univ _⟩)
  have h2 : DifferentiableAt ℂ (fun a : ℂ ↦ ((x, c₀), (a - c₀) / z9_b x)) a := by
    fun_prop
  have h3 : DifferentiableAt ℂ (fun a ↦ n39_J δ h₀ x c₀ ((a - c₀) / z9_b x)) a :=
    h1.comp (f := fun a : ℂ ↦ ((x, c₀), (a - c₀) / z9_b x)) a h2
  show DifferentiableAt ℂ (fun a ↦ n39_nu x a c₀ * n39_J δ h₀ x c₀ ((a - c₀) / z9_b x)) a
  exact (n73d_nu_diff x c₀ a).mul h3

theorem n73d_i0_diff (hx : x ∈ slitPlane) (c₀ : ℂ) : Differentiable ℂ (n73e_i0 x c₀) := by
  have h := n73d_FI_diff hx (f := fun a ↦ (a - c₀ - 1) / z9_b x) (by fun_prop)
  unfold n73e_i0
  exact (((n73d_nu_diff x c₀).mul_const _).mul h).neg

theorem n73d_T_diff (x : ℂ) : Differentiable ℂ (n73e_T x) := by
  unfold n73e_T; fun_prop

theorem n73d_i1_diff (hx : x ∈ slitPlane) (c₀ : ℂ) : Differentiable ℂ (n73e_i1 x c₀) := by
  have h := n73d_FI_diff hx (f := fun a ↦ (a - c₀) / z9_b x) (by fun_prop)
  unfold n73e_i1
  exact ((((n73d_nu_diff x c₀).mul_const _).mul_const _).mul (n73d_T_diff x)).mul h

/-! ### Lemma P60 in the variable `a` -/

/-- An entire `u` with `u(a + 1) = u(a)` and `L_E·u = γ` vanishes, and `γ = 0`, for
`−E ∉ Q^ℤ`. -/
theorem n73d_vanish (hx : x.im < 0) {c₀ γ : ℂ} (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k)
    {u : ℂ → ℂ} (hu : Differentiable ℂ u) (h1 : ∀ a, u (a + 1) = u a)
    (hL : ∀ a, n73e_LE x c₀ u a = γ) : γ = 0 ∧ ∀ a, u a = 0 := by
  obtain ⟨G, hG, hGe⟩ := n55e_periodic_factor hu h1
  have hQ0 := n73d_eQ_ne x
  have hlog : ∀ z : ℂ, z ≠ 0 → cexp (2 * π * I * (Complex.log z / (2 * π * I))) = z := by
    intro z hz
    rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), Complex.exp_log hz]
  have hfe : ∀ z : ℂ, z ≠ 0 → G z - z / n73e_Q x * G (z / n73e_Q x) -
      n73e_E c₀ * (z / n73e_Q x ^ 2) * G (z / n73e_Q x ^ 2) = γ := by
    intro z hz
    obtain ⟨a, hz'⟩ : ∃ a, cexp (2 * π * I * a) = z := ⟨_, hlog z hz⟩
    have h := hL a
    unfold n73e_LE at h
    have hq : n73e_Q x * cexp (2 * π * I * x) = 1 := by
      rw [n73e_Q, ← Complex.exp_add]; simp
    have e1 : cexp (2 * π * I * (a + x)) = z / n73e_Q x := by
      rw [show 2 * π * I * (a + x) = 2 * π * I * a + 2 * π * I * x by ring, Complex.exp_add, hz',
        eq_div_iff hQ0]
      linear_combination z * hq
    have e2 : cexp (2 * π * I * (a + 2 * x)) = z / n73e_Q x ^ 2 := by
      rw [show 2 * π * I * (a + 2 * x) = 2 * π * I * a + 2 * π * I * x + 2 * π * I * x by ring,
        Complex.exp_add, Complex.exp_add, hz', eq_div_iff (pow_ne_zero 2 hQ0)]
      linear_combination z * (n73e_Q x * cexp (2 * π * I * x) + 1) * hq
    rw [← hGe a, ← hGe (a + x), ← hGe (a + 2 * x), hz', e1, e2] at h
    exact h
  obtain ⟨hγ, h0⟩ := n55e_lemmaP60 hQ0 (n73d_norm_Q hx) hE hG hfe
  exact ⟨hγ, fun a ↦ by rw [← hGe a]; exact h0 _ (Complex.exp_ne_zero _)⟩

end MockTheta.N73
