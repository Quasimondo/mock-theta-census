module

public import MockTheta.N21ABound
import Mathlib.Tactic

/-!
# v12: the state integral `I(u)` on lines parallel to `ib`, and the recursion (B1)

Notation of `MockTheta.N21Defs` and `MockTheta.N21ABound`. `L = e^{−iδ}ℝ`,
`0 < δ < π/2 − arg b`, has the direction `i(mb + n/b)` with `m < 0 < n`, `n² < |x|²m²`
(`n21_a_dir`).

* `n21_I_eq_Il`: `I(u) = ∫_L g_u` is the integral of `g_u` over every line
  `{i(Mb + ν/b) : M ∈ ℝ}`, `ν > −½` (direction `−ib`). The two rays of `L` are rotated about `0`
  onto the rays `∓ibℝ₊` (`n21_a_ray_rotate`), and the line `ν = 0` is translated
  (`n21_a_ray_translate`); the holomorphic integrand `n21_a_G` agrees with `n21_g` almost
  everywhere on each line.
* `n21_B1`: `I(u) = p⁻¹e^{2πiu/b}(I(u + 1/b) + p⁻¹I(u + 2/b))` and
  `I(u) = q^{1/2}e^{2πiub}(I(u + b) + q^{1/2}I(u + 2b))`, from
  `Φ_b(y + i/b) = Φ_b(y)/(1 + p⁻¹e^{2πy/b})` and `Φ_b(y + ib) = Φ_b(y)/(1 + q^{1/2}e^{2πby})` (in
  the form `n21_a_gh_shift_inv`, `n21_a_gh_shift_b` for `ĝ_u`): the shift by `i/b` moves the
  line `ν` to the line `ν + 1`, the shift by `ib` moves it into itself.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular

variable {x : ℂ} {δ : ℝ}

/-! ### The direction of `L` and the lines `N = ν` -/

lemma n21_a_pt_zero (x : ℂ) : z9_pt x 0 0 = 0 := by simp [z9_pt]

lemma n21_a_pt_one_ne (hx : 0 < x.im) : z9_pt x 1 0 ≠ 0 := by
  simp [z9_pt, z9_b_ne_zero hx]

lemma n21_a_neg_pt_neg_one (x : ℂ) : -z9_pt x (-1) 0 = z9_pt x 1 0 := by simp [z9_pt]

/-- The direction `e^{−iδ}` of `L` in the coordinates `i(mb + n/b)`. -/
lemma n21_a_dir (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    ∃ m n : ℝ, cexp (-(δ * I)) = z9_pt x m n ∧ m < 0 ∧ 0 < n ∧
      n ^ 2 < normSq x * m ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := z9_dir_c hx (θ := π - δ) (by linarith) (by linarith)
  have e : cexp (-(δ * I)) = -cexp (((π - δ : ℝ) : ℂ) * I) := by
    push_cast
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  refine ⟨-z9_cM x (cexp (((π - δ : ℝ) : ℂ) * I)), -z9_cN x (cexp (((π - δ : ℝ) : ℂ) * I)),
    ?_, by linarith, by linarith, by rw [neg_sq, neg_sq]; exact h3⟩
  rw [← z9_neg_pt, z9_pt_coord hx, e]

/-- The rays `i·ν/b ± ibℝ₊` of `G_u` in the strip `ν > −½`: integrable, and translated. -/
lemma n21_a_G_strip (hx : 0 < x.im) (u : ℂ) {ν₁ ν₂ σ : ℝ} (hν : -(1 / 2) < ν₁)
    (h12 : ν₁ ≤ ν₂) (hσ : σ = 1 ∨ σ = -1) :
    n21_a_rayI (n21_a_G x u) (z9_pt x 0 ν₁) (z9_pt x σ 0) ∧
      n21_a_rayI (n21_a_G x u) (z9_pt x 0 ν₂) (z9_pt x σ 0) ∧
      n21_a_ray (n21_a_G x u) (z9_pt x 0 ν₁) (z9_pt x σ 0) =
        segInt (n21_a_G x u) (z9_pt x 0 ν₁) (z9_pt x 0 ν₂) +
          n21_a_ray (n21_a_G x u) (z9_pt x 0 ν₂) (z9_pt x σ 0) := by
  have hlam := z9_lam_pos hx
  have hk : (0 : ℝ) ^ 2 < normSq x * σ ^ 2 := by
    rcases hσ with rfl | rfl <;> simp [normSq_pos.2 (z9_ne_zero hx)]
  have hd : ∀ a : ℝ, 0 ≤ a → ∀ c ∈ Icc 0 (ν₂ - ν₁),
      DifferentiableAt ℂ (n21_a_G x u) (z9_pt x (σ * a + 0) (0 * a + (ν₁ + c * 1))) :=
    fun a _ c hc ↦ n21_a_differentiableAt_G_pt hx u (Or.inr (by linarith [hc.1]))
  have e2 : ν₁ + (ν₂ - ν₁) * 1 = ν₂ := by ring
  rcases hσ with rfl | rfl
  · obtain ⟨C, hC, hG⟩ := n21_a_norm_G_le_I hx u ν₂
    have := n21_a_ray_translate (x := x) (u := u) (Q := z9_lam x / 2) (by positivity) hC
      (ν₀ := ν₁) (m := 1) (n := 0) (τ := 1) (h := ν₂ - ν₁) hk (by linarith) hd
      (by filter_upwards [eventually_ge_atTop 0] with R hR c hc
          exact hG _ _ (by linarith) (by linarith [hc.2]))
    rwa [e2] at this
  · obtain ⟨C, hC, hG⟩ := n21_a_norm_G_le_II hx u (η := ν₁ + 1 / 2) (by linarith)
    have := n21_a_ray_translate (x := x) (u := u) (Q := z9_lam x) hlam hC
      (ν₀ := ν₁) (m := -1) (n := 0) (τ := 1) (h := ν₂ - ν₁) hk (by linarith) hd
      (by filter_upwards [eventually_ge_atTop 0] with R hR c hc
          exact hG _ _ (by linarith) (by linarith [hc.1]))
    rwa [e2] at this

/-- The integral of `G_u` over the line `{i(Mb + ν/b)}` in the direction `−ib`, as the
difference of the outgoing and the incoming ray. -/
def n21_a_LG (x u : ℂ) (ν : ℝ) : ℂ :=
  n21_a_ray (n21_a_G x u) (z9_pt x 0 ν) (z9_pt x (-1) 0) -
    n21_a_ray (n21_a_G x u) (z9_pt x 0 ν) (z9_pt x 1 0)

/-- The line integral does not depend on `ν > −½`. -/
lemma n21_a_LG_const (hx : 0 < x.im) (u : ℂ) {ν₁ ν₂ : ℝ} (hν : -(1 / 2) < ν₁)
    (h12 : ν₁ ≤ ν₂) : n21_a_LG x u ν₁ = n21_a_LG x u ν₂ := by
  obtain ⟨-, -, h1⟩ := n21_a_G_strip hx u hν h12 (Or.inl rfl)
  obtain ⟨-, -, h2⟩ := n21_a_G_strip hx u hν h12 (Or.inr rfl)
  rw [n21_a_LG, n21_a_LG, h1, h2]; ring

lemma n21_a_LG_eq_zero (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : -(1 / 2) < ν) :
    n21_a_LG x u ν = n21_a_LG x u 0 := by
  rcases le_total 0 ν with h | h
  · exact (n21_a_LG_const hx u (by norm_num) h).symm
  · exact n21_a_LG_const hx u hν h

/-- A function with integrable rays `i·ν/b ± ibℝ₊` is integrable on the line
`{i(Mb + ν/b)}`, and `−ib` times its integral over `M ∈ ℝ` is the difference of the two ray
integrals. -/
lemma n21_a_lineM_of_rays (hx : 0 < x.im) {f : ℂ → ℂ} {ν : ℝ}
    (i1 : n21_a_rayI f (z9_pt x 0 ν) (z9_pt x 1 0))
    (i2 : n21_a_rayI f (z9_pt x 0 ν) (z9_pt x (-1) 0)) :
    Integrable (fun M : ℝ ↦ f (z9_pt x M ν)) ∧
      -(I * z9_b x) * ∫ M : ℝ, f (z9_pt x M ν) =
        n21_a_ray f (z9_pt x 0 ν) (z9_pt x (-1) 0) - n21_a_ray f (z9_pt x 0 ν) (z9_pt x 1 0) := by
  obtain ⟨hi, he⟩ := n21_a_line_of_rays (f := f) (y₀ := z9_pt x 0 ν)
    (v := z9_pt x (-1) 0) i2 (by rw [n21_a_neg_pt_neg_one]; exact i1)
  rw [n21_a_neg_pt_neg_one] at he
  have hpt : ∀ r : ℝ, z9_pt x 0 ν + r * z9_pt x (-1) 0 = z9_pt x (-r) ν := fun r ↦ by
    simp only [z9_pt]; push_cast; ring
  simp only [hpt] at hi he
  have hv : z9_pt x (-1) 0 = -(I * z9_b x) := by simp [z9_pt]
  have hv0 : z9_pt x (-1) 0 ≠ 0 := by
    rw [hv]; exact neg_ne_zero.2 (mul_ne_zero I_ne_zero (z9_b_ne_zero hx))
  have hi' : Integrable (fun r : ℝ ↦ f (z9_pt x (-r) ν)) := by
    refine (hi.mul_const (z9_pt x (-1) 0)⁻¹).congr (Eventually.of_forall fun r ↦ ?_)
    simp only [mul_assoc, mul_inv_cancel₀ hv0, mul_one]
  refine ⟨by simpa using hi'.comp_neg, ?_⟩
  rw [← he, integral_mul_const, ← integral_neg_eq_self (fun M : ℝ ↦ f (z9_pt x M ν)), hv]
  ring

/-- `M ↦ G_u(i(Mb + ν/b))` is integrable for `ν > −½`, and `−ib` times its integral is the
line integral `n21_a_LG`. -/
lemma n21_a_lineM (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : -(1 / 2) < ν) :
    Integrable (fun M : ℝ ↦ n21_a_G x u (z9_pt x M ν)) ∧
      -(I * z9_b x) * ∫ M : ℝ, n21_a_G x u (z9_pt x M ν) = n21_a_LG x u ν :=
  n21_a_lineM_of_rays hx (n21_a_G_strip hx u hν le_rfl (Or.inl rfl)).1
    (n21_a_G_strip hx u hν le_rfl (Or.inr rfl)).1

/-- `n21_Il` is the line integral of the holomorphic integrand. -/
lemma n21_a_Il_eq (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : -(1 / 2) < ν) :
    n21_Il x ν u = n21_a_LG x u ν := by
  rw [← (n21_a_lineM hx u hν).2, n21_Il]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [n21_a_ae_line hx u (z9_pt x 0 ν) (z9_pt x 1 0) (n21_a_pt_one_ne hx)] with r hr
  have e : z9_pt x 0 ν + r * z9_pt x 1 0 = z9_pt x r ν := by
    simp only [z9_pt]; push_cast; ring
  rwa [e] at hr

/-- The rays of `L` for `G_u`: integrable, and rotated onto `∓ibℝ₊`. -/
lemma n21_a_G_rot (hx : 0 < x.im) (u : ℂ) {m n : ℝ} (hm : m < 0) (hn : 0 < n)
    (hk : n ^ 2 < normSq x * m ^ 2) :
    n21_a_rayI (n21_a_G x u) 0 (z9_pt x m n) ∧ n21_a_rayI (n21_a_G x u) 0 (-z9_pt x m n) ∧
      n21_a_ray (n21_a_G x u) 0 (z9_pt x m n) - n21_a_ray (n21_a_G x u) 0 (-z9_pt x m n) =
        n21_a_LG x u 0 := by
  have hlam := z9_lam_pos hx
  obtain ⟨C₂, hC₂, hG₂⟩ := n21_a_norm_G_le_II hx u (η := 1 / 2) (by norm_num)
  obtain ⟨iv, -, ev⟩ := n21_a_ray_rotate hx (u := u) (f := n21_a_G x u) hlam hC₂ (ν₀ := 0)
    (m := m) (n := n) (σ := -1) (by norm_num) (by linarith) (by linarith) hk
    (fun M N hM hN ↦ n21_a_differentiableAt_G_pt hx u (Or.inr (by linarith)))
    (fun M N hM hN ↦ hG₂ M N (by linarith) (by linarith))
  obtain ⟨C₁, hC₁, hG₁⟩ := n21_a_norm_G_le_I hx u 0
  obtain ⟨iw, -, ew⟩ := n21_a_ray_rotate hx (u := u) (f := n21_a_G x u)
    (Q := z9_lam x / 2) (by positivity) hC₁ (ν₀ := 0) (m := -m) (n := -n) (σ := 1)
    (by norm_num) (by linarith) (by linarith) (by rw [neg_sq, neg_sq]; exact hk)
    (fun M N hM hN ↦ n21_a_differentiableAt_G_pt hx u (Or.inl (by linarith)))
    (fun M N hM hN ↦ hG₁ M N (by linarith) (by linarith))
  rw [n21_a_pt_zero] at iv ev iw ew
  rw [← z9_neg_pt] at iw ew
  exact ⟨iv, iw, by rw [n21_a_LG, n21_a_pt_zero, ev, ew]⟩

/-- `I(u)` is the line integral of the holomorphic integrand over `ν = 0`. -/
lemma n21_a_I_eq (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_I x δ u = n21_a_LG x u 0 := by
  obtain ⟨m, n, hd, hm, hn, hk⟩ := n21_a_dir hx hδ hδ'
  obtain ⟨iv, iw, e⟩ := n21_a_G_rot hx u hm hn hk
  rw [← hd] at iv iw e
  obtain ⟨-, he⟩ := n21_a_line_of_rays iv iw
  rw [← e, ← he, n21_I]
  refine integral_congr_ae ?_
  filter_upwards [n21_a_ae_line hx u 0 (cexp (-(δ * I))) (exp_ne_zero _)] with r hr
  simp only [zero_add] at hr ⊢
  rw [hr]

/-- **The state integral on lines** (v12 §2): `I(u) = ∫_L g_u` is the integral of `g_u` over
every line `{i(Mb + ν/b) : M ∈ ℝ}`, `ν > −½`, in the direction `−ib`. -/
theorem n21_I_eq_Il (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    {ν : ℝ} (hν : -(1 / 2) < ν) (u : ℂ) : n21_I x δ u = n21_Il x ν u := by
  rw [n21_a_I_eq hx hδ hδ', n21_a_Il_eq hx u hν, n21_a_LG_eq_zero hx u hν]

/-! ### The shifts of `ĝ_u` and (B1) -/

lemma n21_a_p_eq (x : ℂ) : n21_p x = cexp (-(π * I / x)) := by
  rw [n21_p, qOf]; congr 1; ring

lemma n21_a_p_ne_zero (x : ℂ) : n21_p x ≠ 0 := by
  rw [n21_a_p_eq]; exact exp_ne_zero _

lemma n21_a_exp_shift_inv (hx : 0 < x.im) (u y : ℂ) :
    -(2 * π * I * (y + I / z9_b x) ^ 2) + 2 * π * u * (y + I / z9_b x) =
      -(2 * π * I * y ^ 2) + 2 * π * u * y + 2 * (2 * π * y / z9_b x) + 2 * (π * I / x) +
        2 * π * I * u / z9_b x := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  generalize z9_b x = c at hb h2 ⊢
  subst h2
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

lemma n21_a_exp_shift_b (hx : 0 < x.im) (u y : ℂ) :
    -(2 * π * I * (y + I * z9_b x) ^ 2) + 2 * π * u * (y + I * z9_b x) =
      -(2 * π * I * y ^ 2) + 2 * π * u * y + 2 * (2 * π * z9_b x * y) + 2 * (π * I * x) +
        2 * π * I * u * z9_b x := by
  have h2 := z9_b_sq hx
  generalize z9_b x = c at h2 ⊢
  subst h2
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

/-- `ĝ_u(y + i/b) = p⁻¹e^{2πiu/b}(ĝ_{u+1/b}(y) + p⁻¹ĝ_{u+2/b}(y))` for `ν(y) > −½`: the
functional equation `Φ_b(y + i/b) = Φ_b(y)/(1 + p⁻¹e^{2πy/b})`. -/
lemma n21_a_gh_shift_inv (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hy : -(1 / 2) < z9_cN x y) :
    n21_a_gh x u (y + I / z9_b x) = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
      (n21_a_gh x (u + 1 / z9_b x) y + (n21_p x)⁻¹ * n21_a_gh x (u + 2 / z9_b x) y) := by
  have hb := z9_b_ne_zero hx
  have hQt := z9_norm_Qt_lt_one hx
  have eN : z9_N x (-(y + I / z9_b x)) = z9_N x (-y) := by
    rw [z9_N, z9_N, z9_aN, z9_aN]; congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; field_simp; ring⟩
  have eD : z9_D x (-y) = (1 - z9_aD x (-y)) * z9_D x (-(y + I / z9_b x)) := by
    rw [z9_D, z9_D, qPochhammerInf_eq_one_sub_mul _ hQt]
    congr 2
    have h2 := z9_b_sq hx
    rw [z9_aD, z9_aD, z9_Qt, mul_assoc, ← Complex.exp_add]; congr 2
    generalize z9_b x = c at hb h2 ⊢
    subst h2
    field_simp
    ring
  have hD := n21_a_D_neg_ne_zero hx hy
  have ha : 1 - z9_aD x (-y) ≠ 0 := fun h ↦ hD (by rw [eD, h, zero_mul])
  have hD' : z9_D x (-(y + I / z9_b x)) ≠ 0 := fun h ↦ hD (by rw [eD, h, mul_zero])
  have hK := n21_a_K0_ne_zero hx
  have hp := n21_a_p_ne_zero x
  have e0 : cexp (-(2 * π * I * (y + I / z9_b x) ^ 2) + 2 * π * u * (y + I / z9_b x)) =
      cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * cexp (2 * π * y / z9_b x) ^ 2 *
        (n21_p x)⁻¹ ^ 2 * cexp (2 * π * I * u / z9_b x) := by
    rw [n21_a_exp_shift_inv hx, n21_a_p_eq, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e1 : cexp (-(2 * π * I * y ^ 2) + 2 * π * (u + 1 / z9_b x) * y) =
      cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * cexp (2 * π * y / z9_b x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-(2 * π * I * y ^ 2) + 2 * π * (u + 2 / z9_b x) * y) =
      cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * cexp (2 * π * y / z9_b x) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have ea : z9_aD x (-y) = -(n21_p x * (cexp (2 * π * y / z9_b x))⁻¹) := by
    rw [z9_aD, n21_a_p_eq, ← Complex.exp_neg (2 * π * y / z9_b x), neg_mul]
    congr 3; ring
  have hw0 : cexp (2 * π * y / z9_b x) ≠ 0 := exp_ne_zero _
  rw [n21_a_gh, n21_a_gh, n21_a_gh, eN, e0, e1, e2, eD]
  rw [ea] at ha ⊢
  generalize cexp (2 * π * y / z9_b x) = w at ha hw0 ⊢
  generalize z9_D x (-(y + I / z9_b x)) = D' at hD' ⊢
  generalize z9_N x (-y) = N'
  generalize cexp (2 * π * I * u / z9_b x) = c
  generalize cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) = E
  have ha' : w + n21_p x ≠ 0 := by
    intro h; apply ha; field_simp; linear_combination h
  have ha'' : n21_p x + w ≠ 0 := by rwa [add_comm]
  rw [sub_neg_eq_add]
  field_simp
  ring

/-- `ĝ_u(y + ib) = q^{1/2}e^{2πiub}(ĝ_{u+b}(y) + q^{1/2}ĝ_{u+2b}(y))`: the functional equation
`Φ_b(y + ib) = Φ_b(y)/(1 + q^{1/2}e^{2πby})`. -/
lemma n21_a_gh_shift_b (hx : 0 < x.im) (u y : ℂ) :
    n21_a_gh x u (y + I * z9_b x) = qOf (x / 2) * cexp (2 * π * I * u * z9_b x) *
      (n21_a_gh x (u + z9_b x) y + qOf (x / 2) * n21_a_gh x (u + 2 * z9_b x) y) := by
  have hb := z9_b_ne_zero hx
  have hQ := z9_norm_Q_lt_one hx
  have h2 := z9_b_sq hx
  have eD : z9_D x (-(y + I * z9_b x)) = z9_D x (-y) := by
    rw [z9_D, z9_D, z9_aD, z9_aD]; congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; field_simp; ring⟩
  have hs : qOf (x / 2) = cexp (π * I * x) := by rw [qOf]; congr 1; ring
  have ea : z9_aN x (-(y + I * z9_b x)) =
      -(cexp (π * I * x) * cexp (2 * π * z9_b x * y))⁻¹ := by
    rw [z9_aN, ← Complex.exp_add, ← Complex.exp_neg, neg_mul, ← Complex.exp_add]
    congr 2
    generalize z9_b x = c at hb h2 ⊢
    subst h2
    ring
  have eN : z9_N x (-(y + I * z9_b x)) =
      (1 - z9_aN x (-(y + I * z9_b x))) * z9_N x (-y) := by
    rw [z9_N, z9_N, qPochhammerInf_eq_one_sub_mul _ hQ]
    congr 2
    rw [z9_aN, z9_aN, z9_Q, mul_assoc, ← Complex.exp_add]; congr 2
    generalize z9_b x = c at hb h2 ⊢
    subst h2
    ring
  have e0 : cexp (-(2 * π * I * (y + I * z9_b x) ^ 2) + 2 * π * u * (y + I * z9_b x)) =
      cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * cexp (2 * π * z9_b x * y) ^ 2 *
        cexp (π * I * x) ^ 2 * cexp (2 * π * I * u * z9_b x) := by
    rw [n21_a_exp_shift_b hx, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
  have e1 : cexp (-(2 * π * I * y ^ 2) + 2 * π * (u + z9_b x) * y) =
      cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * cexp (2 * π * z9_b x * y) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-(2 * π * I * y ^ 2) + 2 * π * (u + 2 * z9_b x) * y) =
      cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * cexp (2 * π * z9_b x * y) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hv0 : cexp (2 * π * z9_b x * y) ≠ 0 := exp_ne_zero _
  have hs0 : cexp (π * I * x) ≠ 0 := exp_ne_zero _
  rw [n21_a_gh, n21_a_gh, n21_a_gh, eD, eN, ea, e0, e1, e2, hs]
  simp only [mul_div_assoc]
  generalize z9_N x (-y) / (z9_K0 x * z9_D x (-y)) = T
  generalize cexp (2 * π * z9_b x * y) = v at hv0 ⊢
  generalize cexp (π * I * x) = s at hs0 ⊢
  field_simp
  ring

/-- (B1) on lines, the shift by `i/b`. -/
lemma n21_a_LG_shift_inv (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : -(1 / 2) < ν) :
    n21_a_LG x u (ν + 1) = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
      (n21_a_LG x (u + 1 / z9_b x) ν + (n21_p x)⁻¹ * n21_a_LG x (u + 2 / z9_b x) ν) := by
  obtain ⟨-, e0⟩ := n21_a_lineM hx u (ν := ν + 1) (by linarith)
  obtain ⟨i1, e1⟩ := n21_a_lineM hx (u + 1 / z9_b x) hν
  obtain ⟨i2, e2⟩ := n21_a_lineM hx (u + 2 / z9_b x) hν
  rw [← e0, ← e1, ← e2]
  have key : ∀ M : ℝ, n21_a_G x u (z9_pt x M (ν + 1)) =
      (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
        (n21_a_G x (u + 1 / z9_b x) (z9_pt x M ν) +
          (n21_p x)⁻¹ * n21_a_G x (u + 2 / z9_b x) (z9_pt x M ν)) := fun M ↦ by
    have hpt : z9_pt x M (ν + 1) = z9_pt x M ν + I / z9_b x := by
      simp only [z9_pt]; push_cast; ring
    have hc : -(1 / 2) < z9_cN x (z9_pt x M ν) := by rw [z9_cN_pt hx]; exact hν
    have hc' : -(1 / 2) < z9_cN x (z9_pt x M (ν + 1)) := by rw [z9_cN_pt hx]; linarith
    rw [n21_a_G_eq_gh x u hc', n21_a_G_eq_gh x _ hc, n21_a_G_eq_gh x _ hc, hpt,
      n21_a_gh_shift_inv hx u hc]
  simp_rw [key]
  rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul]
  ring

/-- (B1) on lines, the shift by `ib`. -/
lemma n21_a_LG_shift_b (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : -(1 / 2) < ν) :
    n21_a_LG x u ν = qOf (x / 2) * cexp (2 * π * I * u * z9_b x) *
      (n21_a_LG x (u + z9_b x) ν + qOf (x / 2) * n21_a_LG x (u + 2 * z9_b x) ν) := by
  obtain ⟨-, e0⟩ := n21_a_lineM hx u hν
  obtain ⟨i1, e1⟩ := n21_a_lineM hx (u + z9_b x) hν
  obtain ⟨i2, e2⟩ := n21_a_lineM hx (u + 2 * z9_b x) hν
  rw [← e0, ← e1, ← e2,
    ← integral_add_right_eq_self (fun M : ℝ ↦ n21_a_G x u (z9_pt x M ν)) 1]
  have key : ∀ M : ℝ, n21_a_G x u (z9_pt x (M + 1) ν) =
      qOf (x / 2) * cexp (2 * π * I * u * z9_b x) *
        (n21_a_G x (u + z9_b x) (z9_pt x M ν) +
          qOf (x / 2) * n21_a_G x (u + 2 * z9_b x) (z9_pt x M ν)) := fun M ↦ by
    have hpt : z9_pt x (M + 1) ν = z9_pt x M ν + I * z9_b x := by
      simp only [z9_pt]; push_cast; ring
    have hc : ∀ M' : ℝ, -(1 / 2) < z9_cN x (z9_pt x M' ν) := fun M' ↦ by
      rw [z9_cN_pt hx]; exact hν
    rw [n21_a_G_eq_gh x u (hc _), n21_a_G_eq_gh x _ (hc _), n21_a_G_eq_gh x _ (hc _), hpt,
      n21_a_gh_shift_b hx u]
  simp_rw [key]
  rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul]
  ring

/-- **(B1) of v12 Theorem B**: `I(u) = p⁻¹e^{2πiu/b}(I(u + 1/b) + p⁻¹I(u + 2/b))`, and
likewise `I(u) = q^{1/2}e^{2πiub}(I(u + b) + q^{1/2}I(u + 2b))`. -/
theorem n21_B1 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_I x δ u = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
        (n21_I x δ (u + 1 / z9_b x) + (n21_p x)⁻¹ * n21_I x δ (u + 2 / z9_b x)) ∧
    n21_I x δ u = qOf (x / 2) * cexp (2 * π * I * u * z9_b x) *
        (n21_I x δ (u + z9_b x) + qOf (x / 2) * n21_I x δ (u + 2 * z9_b x)) := by
  simp only [n21_a_I_eq hx hδ hδ']
  refine ⟨?_, n21_a_LG_shift_b hx u (by norm_num)⟩
  rw [← n21_a_LG_shift_inv hx u (ν := 0) (by norm_num), zero_add]
  exact n21_a_LG_const hx u (by norm_num) zero_le_one

end MockTheta.N21
