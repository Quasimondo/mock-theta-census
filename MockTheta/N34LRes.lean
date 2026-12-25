module

public import MockTheta.N34LIndep
import Mathlib.Tactic

/-!
# v35 Lemma L (iv): the difference of two strips is a sum of residues

For `Im x > 0`, `k ≤ k′` and lines of a common direction `δ` admissible for `k` and `k′`:

* `n34_l_res`: at a kernel pole `s_n` above the height of `−c_b`, `(y − s_n)f(y) → Res_{s_n}`,
  `Res_{s_n} = −(b/2π)·e^{−πis_n² + 2πvs_n}Ψ(s_n)` (`n34_l_R`);
* `n34_l_J_sub`: `J_k − J_{k′} = 2πi·Σ_{k ≤ n < k′} Res_{s_n}` (shift across the strips one at a
  time, `integral_line_sub_strip`);
* `n34_l_nu_res`: for `v = a₁/b` and `(pw̃; p²)_∞ ≠ 0`, `ν(a)·2πi·Res_{s_n} = t_n` with
  `t_n = zⁿq^{n(n+1)/2}(y; q)_n`, `(y; q)_n = (y; q)_∞/(yqⁿ; q)_∞` for all `n ∈ ℤ`
  (`n34_l_poch`: the finite product for `n ≥ 0`, its inverse at `yqⁿ` for `n < 0`).
  `ν` uses `Φ_b(iκ/b)` as a function holomorphic off its poles (`n34_l_Phi`), which is the
  product formula wherever its denominator `(pw̃; p²)_∞` does not vanish.
* `n34_l_lemmaL_iv`, `n34_l_lemmaL`: **Lemma L** (iv) and the whole lemma.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N33 QSeries.Analytic

variable {x : ℂ}

/-! ### The residue at a kernel pole -/

/-- The residue `Res_{s_n} = −(b/2π)·e^{−πis_n² + 2πvs_n}Ψ(s_n)` of the integrand of `J`. -/
def n34_l_R (x c₀ v : ℂ) (n : ℤ) : ℂ :=
  -(z9_b x / (2 * π)) * (cexp (-(π * I * n34_l_s x c₀ n ^ 2) + 2 * π * v * n34_l_s x c₀ n) *
    n34_l_Psi x (n34_l_s x c₀ n))

lemma n34_l_E_s (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) :
    cexp (2 * π * n34_l_s x c₀ n / z9_b x) / cexp (2 * π * I * c₀ / x) = -1 := by
  have hb := z9_b_ne_zero hx
  have e : 2 * π * n34_l_s x c₀ n / z9_b x =
      (n : ℂ) * (2 * π * I) + π * I + 2 * π * I * c₀ / x := by
    rw [n34_l_s]; field_simp
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  field_simp

/-- The residue of the integrand at a zero `s` of `1 + e^{2πy/b}/w̃` at which `Ψ` is
holomorphic. -/
lemma n34_l_res_gen (hx : 0 < x.im) (c₀ v s : ℂ)
    (hEs : cexp (2 * π * s / z9_b x) / cexp (2 * π * I * c₀ / x) = -1)
    (hΨ : DifferentiableAt ℂ (n34_l_Psi x) s) :
    Tendsto (fun y ↦ (y - s) * n34_l_f x c₀ v y) (𝓝[≠] s)
      (𝓝 (-(z9_b x / (2 * π)) * (cexp (-(π * I * s ^ 2) + 2 * π * v * s) *
        n34_l_Psi x s))) := by
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw := Complex.exp_ne_zero (2 * π * I * c₀ / x)
  have h1 : HasDerivAt (fun y : ℂ ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) s := by
    have := ((hasDerivAt_id s).const_mul ((2 : ℂ) * π)).div_const (z9_b x)
    simpa using this
  have hE : HasDerivAt (fun y ↦ cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x))
      (-(2 * π / z9_b x)) s := by
    have := (h1.cexp).div_const (cexp (2 * π * I * c₀ / x))
    have e : cexp (2 * π * s / z9_b x) * (2 * π / z9_b x) / cexp (2 * π * I * c₀ / x) =
        -(2 * π / z9_b x) := by rw [mul_div_right_comm, hEs]; ring
    rw [e] at this; exact this
  have hE' : -(2 * π / z9_b x) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (mul_ne_zero two_ne_zero hpi) hb)
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hE).inv₀ hE'
  have hF : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * v * y) * n34_l_Psi x y) s :=
    ((by fun_prop : Continuous fun y : ℂ ↦ cexp (-(π * I * y ^ 2) + 2 * π * v * y)).continuousAt.mul
      hΨ.continuousAt)
  have ht := (hF.tendsto.mono_left nhdsWithin_le_nhds).mul hsl
  have hlim : cexp (-(π * I * s ^ 2) + 2 * π * v * s) * n34_l_Psi x s * (-(2 * π / z9_b x))⁻¹ =
      -(z9_b x / (2 * π)) * (cexp (-(π * I * s ^ 2) + 2 * π * v * s) * n34_l_Psi x s) := by
    field_simp
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [n34_l_f, n33_m_ker, slope_def_field, hEs]
  rw [sub_neg_eq_add, add_comm _ (1 : ℂ), inv_div]
  ring

/-- **The residue at a kernel pole** above the height of `−c_b`. -/
theorem n34_l_res (hx : 0 < x.im) (c₀ v : ℂ) (n : ℤ)
    (hc : -(1 / 2) < z9_cM x (n34_l_s x c₀ n) ∨ -(1 / 2) < z9_cN x (n34_l_s x c₀ n)) :
    Tendsto (fun y ↦ (y - n34_l_s x c₀ n) * n34_l_f x c₀ v y) (𝓝[≠] (n34_l_s x c₀ n))
      (𝓝 (n34_l_R x c₀ v n)) :=
  n34_l_res_gen hx c₀ v _ (n34_l_E_s hx c₀ n) (n34_l_Psi_diff_coord hx hc)

/-! ### One strip -/

lemma n34_l_ht_cont (δ : ℝ) : Continuous fun y : ℂ ↦ n28_ht δ y := by
  unfold n28_ht; fun_prop

/-- Shifting a line admissible for `k` to one admissible for `k + 1` (same direction) picks up
`2πi·Res_{s_k}`. -/
theorem n34_l_J_sub_one (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ h₁ h₂ : ℝ}
    (h1 : n34_l_adm x c₀ k δ h₁) (h2 : n34_l_adm x c₀ (k + 1) δ h₂) :
    n34_l_J x c₀ δ h₁ v - n34_l_J x c₀ δ h₂ v = 2 * π * I * n34_l_R x c₀ v k := by
  set s := n34_l_s x c₀ k
  set e := cexp (-(δ * I))
  set g := n33_m_y0 δ h₁
  have hsk : n28_ht δ s < h₂ := by
    have := (n34_l_g_ht_s_side hx h2 k).1 (by omega); exact this
  have hsk1 : h₁ < n28_ht δ s := h1.2.2.2.2
  have h12 : h₁ < h₂ := hsk1.trans hsk
  set tp := n28_ht δ s - h₁
  set rp := (s * cexp (δ * I)).re
  have hp : g + (rp : ℂ) * e + (tp : ℂ) * (I * e) = s := by
    have h := n34_l_pt_line δ s
    rw [n34_l_y0_add δ h₁ (n28_ht δ s)] at h
    rw [h]; simp only [g, tp, rp, e]; ring
  have hcs : -(1 / 2) < z9_cM x s ∨ -(1 / 2) < z9_cN x s :=
    n34_l_coord_of_ht hx h1.1 h1.2.1 (h1.2.2.2.1.trans hsk1)
  obtain ⟨C, κ, L, R₀, hκ, hb⟩ := n34_l_strip_bound hx c₀ v h1.1 h1.2.1 g (I * e)
    (sub_nonneg.2 h12.le)
  -- holomorphy on the strip off `s`
  have hd : ∀ r : ℝ, ∀ t ∈ Icc 0 (h₂ - h₁), g + r * e + t * (I * e) ≠ g + rp * e + tp * (I * e) →
      DifferentiableAt ℂ (n34_l_f x c₀ v) (g + r * e + t * (I * e)) := by
    intro r t ht hne
    rw [hp] at hne
    have hh : n28_ht δ (g + r * e + t * (I * e)) = h₁ + t := n34_l_ht_strip δ h₁ r t
    refine n34_l_f_diff hx c₀ v (n34_l_coord_of_ht hx h1.1 h1.2.1 (by
      rw [hh]; linarith [h1.2.2.2.1, ht.1])) fun n hn ↦ ?_
    have s1 := n34_l_g_ht_s_side hx h1 n
    have s2 := n34_l_g_ht_s_side hx h2 n
    rw [← hn, hh] at s1 s2
    rcases lt_trichotomy n k with h | h | h
    · linarith [s1.1 (by omega), ht.1]
    · exact hne (by rw [hn, h])
    · linarith [s2.2 (by omega), ht.2]
  -- holomorphy near `s`
  have hloc : ∀ᶠ y in 𝓝[≠] (g + rp * e + tp * (I * e)), DifferentiableAt ℂ (n34_l_f x c₀ v) y := by
    rw [hp]
    have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 (z9_b_ne_zero hx)
    have ev1 : ∀ᶠ y in 𝓝 s, n28_ht δ (-n34_l_cb x) < n28_ht δ y :=
      continuousAt_const.eventually_lt (n34_l_ht_cont δ).continuousAt (h1.2.2.2.1.trans hsk1)
    filter_upwards [nhdsWithin_le_nhds ev1, nhdsWithin_le_nhds (ball_mem_nhds s hbn),
      self_mem_nhdsWithin] with y hy1 hy2 hy3
    refine n34_l_f_diff hx c₀ v (n34_l_coord_of_ht hx h1.1 h1.2.1 hy1) fun n hn ↦ ?_
    rw [hn] at hy2 hy3
    have hnk : n ≠ k := fun h ↦ hy3 (by rw [h]; exact Set.mem_singleton _)
    have e1 : n34_l_s x c₀ n - s = (((n : ℝ) - k : ℝ) : ℂ) * (I * z9_b x) := by
      rw [n34_l_g_s_sub x c₀ n k]; ring
    rw [mem_ball, dist_eq_norm, e1, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hy2
    have h3 : (1 : ℝ) ≤ |(n : ℝ) - k| := by
      have : (n : ℝ) - k = ((n - k : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hnk)
    nlinarith
  have hres : Tendsto (fun y ↦ (y - s) * n34_l_f x c₀ v y) (𝓝[≠] s)
      (𝓝 (n34_l_R x c₀ v k)) := n34_l_res hx c₀ v k hcs
  rw [← hp] at hres
  obtain ⟨-, -, h⟩ := integral_line_sub_strip (rp := rp) (tp := tp) (by
    rw [mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one, I_im]; norm_num)
    (by simp only [tp]; linarith) (by simp only [tp]; linarith) hκ hd hloc hres hb
  rw [n34_l_J, n34_l_J, n34_l_y0_add δ h₁ h₂]
  exact h

/-- `J_k − J_{k′} = 2πi·Σ_{k ≤ n < k′} Res_{s_n}` for lines of a common direction. -/
theorem n34_l_J_sub (hx : 0 < x.im) (c₀ v : ℂ) {k k' : ℤ} (hk : k ≤ k') {δ h h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ h') :
    n34_l_J x c₀ δ h v - n34_l_J x c₀ δ h' v =
      ∑ n ∈ Finset.Ico k k', 2 * π * I * n34_l_R x c₀ v n := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k' = k + j := ⟨(k' - k).toNat, by omega⟩
  induction j generalizing h' with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h2 ⊢
    rw [Finset.Ico_self, Finset.sum_empty, n34_l_J_shift hx c₀ v h1 h2, sub_self]
  | succ j ih =>
    have hm : k ≤ k + (j : ℤ) := by omega
    obtain ⟨hm', ham⟩ := n34_l_g_adm_mono hx h1 (k + j) hm
    have h2' : n34_l_adm x c₀ (k + j + 1) δ h' := by
      have e : k + ((j + 1 : ℕ) : ℤ) = k + j + 1 := by push_cast; ring
      rw [e] at h2; exact h2
    have e : k + ((j + 1 : ℕ) : ℤ) = k + j + 1 := by push_cast; ring
    have hI : Finset.Ico k (k + j + 1) = insert (k + j) (Finset.Ico k (k + j)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e, hI, Finset.sum_insert (by simp), ← ih (by omega) ham,
      ← n34_l_J_sub_one hx c₀ v ham h2']
    ring

/-! ### `ν`, `t_n` and the residues -/

/-- `Φ_b(y)` for `Im x > 0` as a function holomorphic off its poles: `K₀e^{πiy²}Ψ(−y)`
(inversion relation); it is the product formula `N(y)/D(y)` wherever `D(y) ≠ 0`
(`n34_l_Phi_eq`). -/
def n34_l_Phi (x y : ℂ) : ℂ := z9_K0 x * cexp (π * I * y ^ 2) * n34_l_Psi x (-y)

/-- `ν(a) = i·Φ_b(iκ/b)·e^{−πia}·e^{πic₀²/x − 2πiac₀/x}/(b·q^{1/8})`, `iκ/b = s₀`. -/
def n34_l_nu (x a c₀ : ℂ) : ℂ :=
  I * n34_l_Phi x (n34_l_s x c₀ 0) * cexp (-(π * I * a)) *
    cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) / (z9_b x * cexp (2 * π * I * x / 8))

/-- `y = −q·e^{2πic₀}`. -/
def n34_l_yv (x c₀ : ℂ) : ℂ := -z9_Q x * cexp (2 * π * I * c₀)

/-- `(y; q)_n = (y; q)_∞/(yqⁿ; q)_∞` for `n ∈ ℤ`: the finite product for `n ≥ 0` and
`1/(yqⁿ; q)_{−n}` for `n < 0`. -/
def n34_l_poch (y q : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then qPochhammer y q n.toNat else (qPochhammer (y * q ^ n) q (-n).toNat)⁻¹

/-- `t_n = zⁿq^{n(n+1)/2}(y; q)_n`, `z = e^{2πia}`, `q = e^{2πix}`. -/
def n34_l_t (x a c₀ : ℂ) (n : ℤ) : ℂ :=
  cexp (2 * π * I * a * n + π * I * x * n * (n + 1)) * n34_l_poch (n34_l_yv x c₀) (z9_Q x) n

lemma n34_l_Phi_eq (hx : 0 < x.im) {y : ℂ} (hD : z9_D x y ≠ 0) :
    n34_l_Phi x y = z9_Phi x y := by
  have hinv := z9_inversion hx y
  have hK := n33_K0_ne hx
  have hE : cexp (π * I * y ^ 2) * cexp (-(π * I * y ^ 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold n34_l_Phi z9_Phi
  by_cases hN : z9_N x (-y) ≠ 0
  · rw [n34_l_Psi_of_N hN]
    field_simp
    linear_combination -hinv
  · unfold n34_l_Psi
    rw [ite_eq_right_of_eq_false _ _ (eq_false hN), neg_neg, neg_sq]
    field_simp
    linear_combination z9_N x y * hE

lemma n34_l_two_pi_s_b (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) :
    2 * π * n34_l_s x c₀ n / z9_b x = (n : ℂ) * (2 * π * I) + π * I + 2 * π * I * c₀ / x := by
  have hb := z9_b_ne_zero hx
  rw [n34_l_s]; field_simp

lemma n34_l_aD_s (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) :
    z9_aD x (n34_l_s x c₀ n) = z9_aD x (n34_l_s x c₀ 0) := by
  simp only [z9_aD, n34_l_two_pi_s_b hx, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]

lemma n34_l_D_s (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) :
    z9_D x (n34_l_s x c₀ n) = z9_D x (n34_l_s x c₀ 0) := by
  rw [z9_D, z9_D, n34_l_aD_s hx]

/-- `D(s₀) = (pw̃; p²)_∞`, `p = e^{−πi/x}`, `w̃ = e^{2πic₀/x}`. -/
lemma n34_l_D_s0 (hx : 0 < x.im) (c₀ : ℂ) :
    z9_D x (n34_l_s x c₀ 0) =
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) := by
  rw [z9_D, z9_aD, n34_l_two_pi_s_b hx, Complex.exp_add, Complex.exp_add,
    Complex.exp_pi_mul_I]
  push_cast; simp

lemma n34_l_aN_s (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) :
    z9_aN x (n34_l_s x c₀ n) = n34_l_yv x c₀ * z9_Q x ^ n := by
  have hb := z9_b_ne_zero hx
  have e : 2 * π * z9_b x * n34_l_s x c₀ n = 2 * π * I * (c₀ + x / 2 + n * x) := by
    rw [n34_l_g_s_eq hx]; field_simp
  rw [z9_aN, e, n34_l_yv, z9_Q, ← Complex.exp_int_mul]
  rw [show -cexp (π * I * x) * cexp (2 * π * I * (c₀ + x / 2 + n * x)) =
    -(cexp (π * I * x + 2 * π * I * (c₀ + x / 2 + n * x))) by rw [Complex.exp_add]; ring,
    show -cexp (2 * π * I * x) * cexp (2 * π * I * c₀) * cexp (n * (2 * π * I * x)) =
    -(cexp (2 * π * I * x + 2 * π * I * c₀ + n * (2 * π * I * x))) by
      rw [Complex.exp_add, Complex.exp_add]; ring]
  congr 2; ring

lemma n34_l_N_s (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) :
    z9_N x (n34_l_s x c₀ n) = qPochhammerInf (n34_l_yv x c₀ * z9_Q x ^ n) (z9_Q x) := by
  rw [z9_N, n34_l_aN_s hx]

/-- `N(s₀)/N(s_n) = (y; q)_n` when `N(s_n) ≠ 0`. -/
lemma n34_l_N_ratio (hx : 0 < x.im) (c₀ : ℂ) (n : ℤ) (hN : z9_N x (n34_l_s x c₀ n) ≠ 0) :
    z9_N x (n34_l_s x c₀ 0) / z9_N x (n34_l_s x c₀ n) =
      n34_l_poch (n34_l_yv x c₀) (z9_Q x) n := by
  have hQ := z9_norm_Q_lt_one hx
  have hQ0 := z9_Q_ne_zero x
  rw [n34_l_N_s hx c₀ n] at hN ⊢
  rw [n34_l_N_s hx c₀ 0, zpow_zero, mul_one, n34_l_poch]
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rw [zpow_natCast] at hN ⊢
    rw [qPochhammerInf_eq_qPochhammer_mul _ hQ m, Int.toNat_natCast, mul_div_assoc,
      div_self hN, mul_one]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = m := ⟨(-n).toNat, by omega⟩
    have e : n34_l_yv x c₀ * z9_Q x ^ n * z9_Q x ^ m = n34_l_yv x c₀ := by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hQ0, ← hm, add_neg_cancel, zpow_zero, mul_one]
    have hsplit := qPochhammerInf_eq_qPochhammer_mul (n34_l_yv x c₀ * z9_Q x ^ n) hQ m
    rw [e] at hsplit
    rw [hm, Int.toNat_natCast]
    rw [hsplit] at hN ⊢
    have h1 : qPochhammer (n34_l_yv x c₀ * z9_Q x ^ n) (z9_Q x) m ≠ 0 := left_ne_zero_of_mul hN
    have h2 : qPochhammerInf (n34_l_yv x c₀) (z9_Q x) ≠ 0 := right_ne_zero_of_mul hN
    field_simp

/-- At a point that is not a pole of `Ψ`, `D ≠ 0` forces `N ≠ 0`. -/
lemma n34_l_N_ne (hx : 0 < x.im) {y : ℂ} (hc : -(1 / 2) < z9_cM x y ∨ -(1 / 2) < z9_cN x y)
    (hD : z9_D x y ≠ 0) : z9_N x y ≠ 0 := by
  intro h0
  have hM := n34_l_N_zero hx h0
  have hN : -(1 / 2) < z9_cN x y := hc.resolve_left (by linarith)
  have hD' : z9_D x (-y) ≠ 0 := fun h ↦ by linarith [n34_l_D_neg_zero hx h]
  have hinv := z9_inversion hx y
  rw [h0, zero_mul] at hinv
  exact mul_ne_zero (mul_ne_zero (n33_K0_ne hx) (Complex.exp_ne_zero _)) (mul_ne_zero hD hD')
    hinv.symm

lemma n34_l_expo (a c₀ b : ℂ) (n : ℤ) (hb : b ≠ 0) :
    -(π * I * a) + (π * I * c₀ ^ 2 / b ^ 2 - 2 * π * I * a * c₀ / b ^ 2) +
      (-(π * I * (I * (c₀ + b ^ 2 / 2 + n * b ^ 2) / b) ^ 2) +
        2 * π * ((a - c₀) / b) * (I * (c₀ + b ^ 2 / 2 + n * b ^ 2) / b)) =
      2 * π * I * a * n + π * I * b ^ 2 * n * (n + 1) + 2 * π * I * b ^ 2 / 8 := by
  rw [div_pow, mul_pow, I_sq]
  field_simp
  ring

/-- **The residue times `ν` is `t_n`**: for `v = a₁/b = (a − c₀)/b`, `D(s₀) ≠ 0` and
`N(s_n) ≠ 0`, `ν(a)·2πi·Res_{s_n} = t_n`. -/
theorem n34_l_nu_res (hx : 0 < x.im) (a c₀ : ℂ) (n : ℤ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hN : z9_N x (n34_l_s x c₀ n) ≠ 0) :
    n34_l_nu x a c₀ * (2 * π * I * n34_l_R x c₀ ((a - c₀) / z9_b x) n) = n34_l_t x a c₀ n := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set A := cexp (-(π * I * a))
  set B := cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x)
  set C := cexp (2 * π * I * x / 8)
  set G := cexp (-(π * I * n34_l_s x c₀ n ^ 2) + 2 * π * ((a - c₀) / z9_b x) * n34_l_s x c₀ n)
  set T := 2 * π * I * a * n + π * I * x * n * (n + 1)
  have hC : C ≠ 0 := Complex.exp_ne_zero _
  have hABG : A * B * G = cexp T * C := by
    have h := n34_l_expo a c₀ (z9_b x) n hb
    rw [hb2] at h
    simp only [A, B, G, C, T, ← Complex.exp_add, n34_l_g_s_eq hx c₀ n]
    congr 1
  have hI : I * (2 * π * I * -(z9_b x / (2 * π))) = z9_b x := by
    field_simp; rw [I_sq]; ring
  have hΦ : n34_l_Phi x (n34_l_s x c₀ 0) = z9_N x (n34_l_s x c₀ 0) / z9_D x (n34_l_s x c₀ 0) :=
    n34_l_Phi_eq hx hD
  have hΨ : n34_l_Psi x (n34_l_s x c₀ n) = z9_D x (n34_l_s x c₀ 0) / z9_N x (n34_l_s x c₀ n) := by
    rw [n34_l_Psi_of_N hN, n34_l_D_s hx]
  calc n34_l_nu x a c₀ * (2 * π * I * n34_l_R x c₀ ((a - c₀) / z9_b x) n)
      = (I * (2 * π * I * -(z9_b x / (2 * π)))) * n34_l_Phi x (n34_l_s x c₀ 0) *
          n34_l_Psi x (n34_l_s x c₀ n) * (A * B * G) / (z9_b x * C) := by
        simp only [n34_l_nu, n34_l_R]; ring
    _ = z9_N x (n34_l_s x c₀ 0) / z9_N x (n34_l_s x c₀ n) * cexp T := by
        rw [hI, hΦ, hΨ, hABG]; field_simp
    _ = _ := by rw [n34_l_N_ratio hx c₀ n hN, n34_l_t]; ring

/-! ### Lemma L (iv) and Lemma L -/

/-- **Lemma L (iv) of v35.** Let `Im x > 0`, `k ≤ k′`, and let the lines `e^{−iδ}(ih₀ + ℝ)` and
`e^{−iδ}(ih₀′ + ℝ)` of a common direction be admissible for the strips `k` and `k′`. Then
(a) for `k ≤ n < k′` the integrand has at `s_n` the residue
`Res_{s_n} = −(b/2π)·e^{−πis_n² + 2πvs_n}/Φ_b(s_n)` (`n34_l_R`, a limit of `(y − s_n)f(y)`);
(b) `J_k(v) − J_{k′}(v) = 2πi·Σ_{k≤n<k′} Res_{s_n}`;
(c) if `v = a₁/b` and `(pw̃; p²)_∞ = D(s₀) ≠ 0`, then `2πi·ν(a)·Res_{s_n} = t_n` for these `n`,
hence `ν(a)·(J_k(a₁/b) − J_{k′}(a₁/b)) = Σ_{k≤n<k′} t_n`, with
`t_n = zⁿq^{n(n+1)/2}(y; q)_n` and `(y; q)_n = (y; q)_∞/(yqⁿ; q)_∞` for all `n ∈ ℤ`.

Scope: `J_k` is `n33_m_Jup` (product formula, `Im x > 0`), `κ = c₀ + x/2`. In the residue
`1/Φ_b(s_n)` is `Ψ(s_n)` (`n34_l_Psi`), `1/Φ_b` holomorphic off its poles; `s_n` is not a pole
of `1/Φ_b` here. The text's `t_n/ν(a)` is read as `ν·2πi·Res = t_n`, stated where
`(pw̃; p²)_∞ ≠ 0`, i.e. where the product formula for `Φ_b(iκ/b)` in `ν` has a nonzero
denominator; `ν` may vanish there. At the remaining points (poles of `ν` and the removable points
of `Φ_b(iκ/b)`) the identity holds as a limit; that is Proposition M (i) (`n34_mc_*`), not this
theorem. `(y; q)_n` for `n < 0` is `1/(yqⁿ; q)_{−n}` (`n34_l_poch`), equal to the quotient of the
infinite products (`n34_l_N_ratio`).
[formalises: v35 Lemma L (iv)] -/
theorem n34_l_lemmaL_iv (hx : 0 < x.im) (c₀ v : ℂ) {k k' : ℤ} (hk : k ≤ k') {δ h h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ h') :
    (∀ n ∈ Finset.Ico k k', Tendsto (fun y ↦ (y - n34_l_s x c₀ n) * n34_l_f x c₀ v y)
      (𝓝[≠] (n34_l_s x c₀ n)) (𝓝 (n34_l_R x c₀ v n))) ∧
    n33_m_Jup x c₀ δ h v - n33_m_Jup x c₀ δ h' v =
      ∑ n ∈ Finset.Ico k k', 2 * π * I * n34_l_R x c₀ v n ∧
    ∀ a : ℂ, v = (a - c₀) / z9_b x → z9_D x (n34_l_s x c₀ 0) ≠ 0 →
      (∀ n ∈ Finset.Ico k k', n34_l_nu x a c₀ * (2 * π * I * n34_l_R x c₀ v n) =
        n34_l_t x a c₀ n) ∧
      n34_l_nu x a c₀ * (n33_m_Jup x c₀ δ h v - n33_m_Jup x c₀ δ h' v) =
        ∑ n ∈ Finset.Ico k k', n34_l_t x a c₀ n := by
  have hc : ∀ n ∈ Finset.Ico k k',
      -(1 / 2) < z9_cM x (n34_l_s x c₀ n) ∨ -(1 / 2) < z9_cN x (n34_l_s x c₀ n) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact n34_l_coord_of_ht hx h1.1 h1.2.1
      (h1.2.2.2.1.trans ((n34_l_g_ht_s_side hx h1 n).2 hn.1))
  have hJ : n33_m_Jup x c₀ δ h v - n33_m_Jup x c₀ δ h' v =
      ∑ n ∈ Finset.Ico k k', 2 * π * I * n34_l_R x c₀ v n := by
    rw [n34_l_Jup_eq hx, n34_l_Jup_eq hx]; exact n34_l_J_sub hx c₀ v hk h1 h2
  have ht : ∀ a : ℂ, v = (a - c₀) / z9_b x → z9_D x (n34_l_s x c₀ 0) ≠ 0 →
      ∀ n ∈ Finset.Ico k k', n34_l_nu x a c₀ * (2 * π * I * n34_l_R x c₀ v n) =
        n34_l_t x a c₀ n := by
    intro a hv hD n hn
    rw [hv]
    exact n34_l_nu_res hx a c₀ n hD (n34_l_N_ne hx (hc n hn) (by rwa [n34_l_D_s hx]))
  refine ⟨fun n hn ↦ n34_l_res hx c₀ v n (hc n hn), hJ, fun a hv hD ↦ ⟨ht a hv hD, ?_⟩⟩
  rw [hJ, Finset.mul_sum]
  exact Finset.sum_congr rfl (ht a hv hD)

/-- **Lemma L of v35** (all parts). For `Im x > 0` and `κ = c₀ + x/2`:
(i) a line admissible for the strip `k` exists iff `κ + kx ∉ Σ(x)`, i.e. `κ ∈ 𝒜_k`;
(ii) admissibility for `k` gives admissibility for `k + 1` in the same direction,
`𝒜_k ⊆ 𝒜_{k+1}`, and every `κ` lies in all `𝒜_k`, `k ≥ K`;
(iii) `J_k(v)` does not depend on the admissible line;
(iv) for `k ≤ k′`, `J_k(v) − J_{k′}(v) = 2πi·Σ_{k≤n<k′} Res_{s_n}`, and for `v = a₁/b`,
`(pw̃; p²)_∞ ≠ 0` this is `ν(a)·(J_k − J_{k′}) = Σ_{k≤n<k′} t_n`.

Scope: as in `n34_l_lemmaL_i`, `n34_l_lemmaL_ii`, `n34_l_lemmaL_iii`, `n34_l_lemmaL_iv`; in (iv)
both lines are admissible lines of one direction, which by (iii) is no restriction for the value
of `J_k`, `J_{k′}`.
[formalises: v35 Lemma L] -/
theorem n34_l_lemmaL (hx : 0 < x.im) (c₀ : ℂ) :
    (∀ k : ℤ, (∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀) ↔ c₀ + x / 2 ∈ n34_l_cA x k) ∧
    ((∀ k δ h₀, n34_l_adm x c₀ k δ h₀ → ∃ h₁, n34_l_adm x c₀ (k + 1) δ h₁) ∧
      (∀ k, n34_l_cA x k ⊆ n34_l_cA x (k + 1)) ∧
      (∀ κ, ∃ K : ℤ, ∀ k ≥ K, κ ∈ n34_l_cA x k)) ∧
    (∀ (v : ℂ) (k : ℤ) (δ₁ h₁ δ₂ h₂ : ℝ), n34_l_adm x c₀ k δ₁ h₁ → n34_l_adm x c₀ k δ₂ h₂ →
      n33_m_Jup x c₀ δ₁ h₁ v = n33_m_Jup x c₀ δ₂ h₂ v) ∧
    (∀ (v : ℂ) (k k' : ℤ) (δ h h' : ℝ), k ≤ k' → n34_l_adm x c₀ k δ h →
      n34_l_adm x c₀ k' δ h' →
      n33_m_Jup x c₀ δ h v - n33_m_Jup x c₀ δ h' v =
        ∑ n ∈ Finset.Ico k k', 2 * π * I * n34_l_R x c₀ v n ∧
      ∀ a : ℂ, v = (a - c₀) / z9_b x → z9_D x (n34_l_s x c₀ 0) ≠ 0 →
        n34_l_nu x a c₀ * (n33_m_Jup x c₀ δ h v - n33_m_Jup x c₀ δ h' v) =
          ∑ n ∈ Finset.Ico k k', n34_l_t x a c₀ n) :=
  ⟨fun k ↦ n34_l_lemmaL_i hx c₀ k, n34_l_lemmaL_ii hx c₀,
    fun v _ _ _ _ _ h1 h2 ↦ n34_l_lemmaL_iii hx c₀ v h1 h2,
    fun v _ _ _ _ _ hk h1 h2 ↦ ⟨(n34_l_lemmaL_iv hx c₀ v hk h1 h2).2.1,
      fun a hv hD ↦ ((n34_l_lemmaL_iv hx c₀ v hk h1 h2).2.2 a hv hD).2⟩⟩

end MockTheta.N34
