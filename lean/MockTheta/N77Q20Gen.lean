module

public import MockTheta.N77Q13JI
public import MockTheta.N77Q14Jh
public import MockTheta.N77Q19R
public import MockTheta.N77Q18L
import Mathlib.Tactic

/-!
# v280 Lemma P387: half-blocks, their contours and integrals

Notation: `t = −2πix`, `ε = arg x`, `w = 2πxs = its`, `E(θ) = e^{iθ}`; angles of half-blocks in
degrees.  A half-block (`n77_q20_HB`) is a straight ray `s = re^{−iγ}` (`r ≤ 0` on the left,
`r > 0` on the right), a one-bend left contour `L₁ ∪ L₂` (`w = −c r_cE(α₁) − uE(α₂)`) or a
one-bend right contour `R₁ ∪ R₂` (`w = c r_cE(ε − γ₀) + uE(ψ_R)`), `c ∈ [0, 1]`, `u ≥ 0`,
`u = 0 ∨ c = 1`, used for `ε ∈ [e₀°, e₁°]`.

* `n77_q20_I`: the integral over the contour formed by a left and a right half-block;
* `n77_q20_PB`: the conclusion of Lemma P387 on a patch (integrand bound `C_U e^{−κ|s|}` on every
  half-block, and `e^{t/8}∫ = F(a; x)` for every pair of half-blocks containing `ε`);
* `n77_q20_rayL`, `n77_q20_rayR`, `n77_q20_bentR`, `n77_q20_bentLJh`: bound and rotation to a
  straight contour for one half-block from Q9's certified descent inequalities;
* `n77_q20_PB_of`: the patch statement from the half-block statements.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- A half-block: a straight ray `Γ_γ`, a one-bend left contour `(α₁, r_c, α₂)` or a one-bend
right contour `(γ₀, r_c, ψ_R)`, with its `ε`-range `[e₀°, e₁°]` (degrees). -/
inductive n77_q20_HB : Type
  | ray (γ e0 e1 : ℝ)
  | bentL (α1 rc α2 e0 e1 : ℝ)
  | bentR (γ0 rc ψ e0 e1 : ℝ)

/-- The lower end of the `ε`-range (degrees). -/
def n77_q20_lo : n77_q20_HB → ℝ
  | .ray _ e0 _ => e0
  | .bentL _ _ _ e0 _ => e0
  | .bentR _ _ _ e0 _ => e0

/-- The upper end of the `ε`-range (degrees). -/
def n77_q20_hi : n77_q20_HB → ℝ
  | .ray _ _ e1 => e1
  | .bentL _ _ _ _ e1 => e1
  | .bentR _ _ _ _ e1 => e1

/-- `ε = arg x` lies in the range of the half-block. -/
def n77_q20_inR (b : n77_q20_HB) (x : ℂ) : Prop :=
  n77_q20_lo b * π / 180 ≤ arg x ∧ arg x ≤ n77_q20_hi b * π / 180

/-- `s` lies on the left half-block `b` at `x`. -/
def n77_q20_onL : n77_q20_HB → ℂ → ℂ → Prop
  | .ray γ _ _, _, s => ∃ r : ℝ, r ≤ 0 ∧ s = r * cexp (-(((γ * π / 180 : ℝ) : ℂ) * I))
  | .bentL α1 rc α2 _ _, x, s => ∃ c u : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ u ∧ (u = 0 ∨ c = 1) ∧
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E (α1 * π / 180) +
        ((-u : ℝ) : ℂ) * n77_q12_E (α2 * π / 180)
  | .bentR _ _ _ _ _, _, _ => False

/-- `s` lies on the right half-block `b` at `x`. -/
def n77_q20_onR : n77_q20_HB → ℂ → ℂ → Prop
  | .ray γ _ _, _, s => ∃ r : ℝ, 0 < r ∧ s = r * cexp (-(((γ * π / 180 : ℝ) : ℂ) * I))
  | .bentR γ0 rc ψ _ _, x, s => ∃ c u : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ u ∧ (u = 0 ∨ c = 1) ∧
      2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0 * π / 180) +
        (u : ℂ) * n77_q12_E (ψ * π / 180)
  | .bentL _ _ _ _ _, _, _ => False

/-- The integral over the right half of the straight contour `Γ_δ` (`γ = ε/2 + δ`). -/
def n77_q20_rR (f : ℂ → ℂ) (x : ℂ) (δ : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), f (r * n62_s_eg x δ) * n62_s_eg x δ

/-- The outward integral over the left half of `Γ_δ`. -/
def n77_q20_rL (f : ℂ → ℂ) (x : ℂ) (δ : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), f (r * (-n62_s_eg x δ)) * (-n62_s_eg x δ)

/-- The integral over a right half-block (outward). -/
def n77_q20_hR (f : ℂ → ℂ) (x : ℂ) : n77_q20_HB → ℂ
  | .ray γ _ _ => n77_q20_rR f x (γ * π / 180 - arg x / 2)
  | .bentR γ0 rc ψ _ _ => segInt f 0 (n77_q19_p x (γ0 * π / 180) rc) +
      ∫ r in Ioi (0 : ℝ), f (n77_q19_p x (γ0 * π / 180) rc + r * n77_q19_vs x (ψ * π / 180)) *
        n77_q19_vs x (ψ * π / 180)
  | .bentL _ _ _ _ _ => 0

/-- The outward integral over a left half-block. -/
def n77_q20_hL (f : ℂ → ℂ) (x : ℂ) : n77_q20_HB → ℂ
  | .ray γ _ _ => n77_q20_rL f x (γ * π / 180 - arg x / 2)
  | .bentL α1 rc α2 _ _ => segInt f 0 (n77_q18_p x (α1 * π / 180) rc) +
      ∫ r in Ioi (0 : ℝ), f (n77_q18_p x (α1 * π / 180) rc + r * n77_q18_vs x (α2 * π / 180)) *
        n77_q18_vs x (α2 * π / 180)
  | .bentR _ _ _ _ _ => 0

/-- The integral over the contour formed by the left half-block `L` and the right half-block `R`
(from `∞` on the left through `0` to `∞` on the right). -/
def n77_q20_I (f : ℂ → ℂ) (x : ℂ) (L R : n77_q20_HB) : ℂ :=
  n77_q20_hR f x R - n77_q20_hL f x L

/-- `δ` gives an admissible straight contour in the box `|α|, |γ| ≤ 88°`. -/
def n77_q20_adm (x : ℂ) (δ : ℝ) : Prop :=
  0 < δ ∧ |arg x / 2 - δ| ≤ n77_q10_A ∧ |arg x / 2 + δ| ≤ n77_q10_A

/-- **The conclusion of Lemma P387 on a patch**, with constants `C_U = C`, `t₀`: for `a ∈ S`,
`0 < |t| ≤ t₀`, `ε ∈ [e₁/2 °, e₂/2 °]`, the integrand `H_{c(a)}` obeys `|H| ≤ Ce^{−κ|s|}` on every
left and right half-block whose range contains `ε`, and for every such pair
`e^{t/8}∫_{L ∪ R} H_{c(a)} = F(a; x) = n77_q10_Fp P (c a) x`. -/
def n77_q20_PB (Ls Rs : List n77_q20_HB) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ)
    (e1 e2 : ℤ) (κ C t0 : ℝ) : Prop :=
  ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t0 → n77_q10_hd e1 ≤ arg x →
    arg x ≤ n77_q10_hd e2 →
    (∀ L ∈ Ls, n77_q20_inR L x → ∀ s : ℂ, n77_q20_onL L x s →
      ‖n77_m9_H x (c a) s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
    (∀ R ∈ Rs, n77_q20_inR R x → ∀ s : ℂ, n77_q20_onR R x s →
      ‖n77_m9_H x (c a) s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
    (∀ L ∈ Ls, ∀ R ∈ Rs, n77_q20_inR L x → n77_q20_inR R x →
      cexp (n62_s_t x / 8) * n77_q20_I (n77_m9_H x (c a)) x L R = n77_q10_Fp P (c a) x)

lemma n77_q20_PB_mono {Ls Rs : List n77_q20_HB} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    {c : ℝ → ℝ} {e1 e2 : ℤ} {κ C t0 C' t0' : ℝ} (h : n77_q20_PB Ls Rs P S c e1 e2 κ C t0)
    (hC : C ≤ C') (ht : t0' ≤ t0) : n77_q20_PB Ls Rs P S c e1 e2 κ C' t0' := by
  intro a ha x hx hxt h1 h2
  obtain ⟨hL, hR, hI⟩ := h a ha x hx (hxt.trans ht) h1 h2
  exact ⟨fun L hL' hx s hs ↦ (hL L hL' hx s hs).trans (by gcongr),
    fun R hR' hx s hs ↦ (hR R hR' hx s hs).trans (by gcongr), hI⟩

/-! ### Chains of half-blocks with overlaps -/

/-- The half-blocks, in order, cover `[e₁°, e₂°]`, consecutive ones overlapping by `≥ ½°`. -/
def n77_q20_chain : List n77_q20_HB → ℝ → ℝ → Prop
  | [], _, _ => False
  | [b], e1, e2 => n77_q20_lo b ≤ e1 ∧ e2 ≤ n77_q20_hi b
  | b :: b' :: l, e1, e2 => n77_q20_lo b ≤ e1 ∧ n77_q20_lo b' + 1 / 2 ≤ n77_q20_hi b ∧
      n77_q20_chain (b' :: l) (n77_q20_lo b') e2

/-- **A chain covers its interval.** -/
theorem n77_q20_chain_cover : ∀ (l : List n77_q20_HB) (e1 e2 : ℝ), n77_q20_chain l e1 e2 →
    ∀ ε : ℝ, e1 * π / 180 ≤ ε → ε ≤ e2 * π / 180 →
      ∃ b ∈ l, n77_q20_lo b * π / 180 ≤ ε ∧ ε ≤ n77_q20_hi b * π / 180
  | [], _, _, h => by simp [n77_q20_chain] at h
  | [b], e1, e2, h => fun ε h1 h2 ↦ by
      obtain ⟨b1, b2⟩ := h
      have hpi := Real.pi_pos
      refine ⟨b, List.mem_singleton_self b, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right b1 hpi.le; linarith [div_le_div_of_nonneg_right this
          (by norm_num : (0 : ℝ) ≤ 180)]
      · have := mul_le_mul_of_nonneg_right b2 hpi.le; linarith [div_le_div_of_nonneg_right this
          (by norm_num : (0 : ℝ) ≤ 180)]
  | b :: b' :: l, e1, e2, h => fun ε h1 h2 ↦ by
      obtain ⟨b1, b2, b3⟩ := h
      have hpi := Real.pi_pos
      by_cases hε : ε ≤ n77_q20_hi b * π / 180
      · refine ⟨b, List.mem_cons_self, ?_, hε⟩
        have := mul_le_mul_of_nonneg_right b1 hpi.le; linarith [div_le_div_of_nonneg_right this
          (by norm_num : (0 : ℝ) ≤ 180)]
      · push Not at hε
        have : n77_q20_lo b' * π / 180 ≤ ε := by
          have := mul_le_mul_of_nonneg_right b2 hpi.le
          have := div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 180)
          nlinarith
        obtain ⟨d, hd, hd'⟩ := n77_q20_chain_cover (b' :: l) _ e2 b3 ε this h2
        exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

/-! ### Rotation of straight halves and the patch function -/

lemma n77_q20_norm_ray (r θ : ℝ) : ‖(r : ℂ) * cexp (-((θ : ℂ) * I))‖ = |r| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma n77_q20_A_eq : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring

lemma n77_q20_E_eq : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring

/-- **Rotating straight halves** between admissible contours. -/
theorem n77_q20_rot {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {x : ℂ} (hx0 : x ≠ 0)
    (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ n77_q10_E) {δ₁ δ₂ : ℝ} (h1 : n77_q20_adm x δ₁)
    (h2 : n77_q20_adm x δ₂) (a : ℝ) :
    n77_q20_rR (n77_m9_H x a) x δ₁ = n77_q20_rR (n77_m9_H x a) x δ₂ ∧
      n77_q20_rL (n77_m9_H x a) x δ₁ = n77_q20_rL (n77_m9_H x a) x δ₂ := by
  obtain ⟨p1, p2, p3⟩ := h1
  obtain ⟨q1, q2, q3⟩ := h2
  obtain ⟨-, eR⟩ := n77_q10_rotate_half_any n77_q10_par hC0 hΦ hx0 hxs hε p1 q1 p2 q2 p3 q3 a 1
    (Or.inl rfl)
  obtain ⟨-, eL⟩ := n77_q10_rotate_half_any n77_q10_par hC0 hΦ hx0 hxs hε p1 q1 p2 q2 p3 q3 a
    (-1) (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, zero_add] at eR eL
  exact ⟨eR, eL⟩

/-- **The patch function on a straight block**: for a good block `(g, lo, hi)` of `P` containing
`ε`, `δ* = γ − ε/2` is admissible and `e^{t/8}(∫_{right} − ∫_{left}) = F(a; x)`. -/
theorem n77_q20_Fp {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {g lo hi : ℤ} (hb : (g, lo, hi) ∈ P)
    {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (h1 : n77_q10_hd lo ≤ arg x - n77_q10_hd g)
    (h2 : arg x - n77_q10_hd g ≤ n77_q10_hd hi) (a : ℝ) :
    n77_q20_adm x (n77_q10_hd g - arg x / 2) ∧ |arg x| ≤ n77_q10_E ∧
      cexp (n62_s_t x / 8) * (n77_q20_rR (n77_m9_H x a) x (n77_q10_hd g - arg x / 2) -
        n77_q20_rL (n77_m9_H x a) x (n77_q10_hd g - arg x / 2)) = n77_q10_Fp P a x := by
  obtain ⟨⟨hδ, -⟩, hε, hα, hγ, -⟩ := n77_q10_blk_geom (hok _ hb) h1 h2
  refine ⟨⟨hδ, hα, hγ⟩, hε, ?_⟩
  have e := n77_q10_IV_hom n77_q10_par hC0 hΦ hx0 hxs hε hδ hα hγ hδ hα hγ hδ hα hγ a
  have e' : n77_q20_rR (n77_m9_H x a) x (n77_q10_hd g - arg x / 2) -
      n77_q20_rL (n77_m9_H x a) x (n77_q10_hd g - arg x / 2) =
      n77_q10_IV (n77_m9_H x a) x (n77_q10_hd g - arg x / 2) (n77_q10_hd g - arg x / 2) := rfl
  rw [e', e, n77_q10_Fp_eq hC0 hΦ hok hb hx0 hxs h1 h2 a, n77_q10_heg]

/-- **The patch statement from the half-block statements.** -/
theorem n77_q20_PB_of {Ls Rs : List n77_q20_HB} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    {c : ℝ → ℝ} {e1 e2 : ℤ} {κ C t0 C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    (hok : ∀ b ∈ P, n77_q10_blkOK b) (hch : n77_q10_chain P e1 e2 = true)
    (ht0 : t0 ≤ 2 * π * x0)
    (hL : ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t0 → ∀ L ∈ Ls, n77_q20_inR L x →
      (∀ s : ℂ, n77_q20_onL L x s → ‖n77_m9_H x (c a) s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
      ∀ δ : ℝ, n77_q20_adm x δ →
        n77_q20_hL (n77_m9_H x (c a)) x L = n77_q20_rL (n77_m9_H x (c a)) x δ)
    (hR : ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t0 → ∀ R ∈ Rs, n77_q20_inR R x →
      (∀ s : ℂ, n77_q20_onR R x s → ‖n77_m9_H x (c a) s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
      ∀ δ : ℝ, n77_q20_adm x δ →
        n77_q20_hR (n77_m9_H x (c a)) x R = n77_q20_rR (n77_m9_H x (c a)) x δ) :
    n77_q20_PB Ls Rs P S c e1 e2 κ C t0 := by
  intro a ha x hx hxt h1 h2
  refine ⟨fun L hL' hxL ↦ (hL a ha x hx hxt L hL' hxL).1,
    fun R hR' hxR ↦ (hR a ha x hx hxt R hR' hxR).1, fun L hL' R hR' hxL hxR ↦ ?_⟩
  have hxs : ‖x‖ ≤ x0 := by
    rw [n62_s_norm_t] at hxt
    have := Real.pi_pos
    nlinarith
  obtain ⟨⟨g, lo, hi⟩, hb, hb1, hb2⟩ := n77_q10_chain_closed P e1 e2 hch (arg x) h1 h2
  obtain ⟨hadm, -, hF⟩ := n77_q20_Fp hC0 hΦ hok hb hx hxs hb1 hb2 (c a)
  rw [n77_q20_I, (hL a ha x hx hxt L hL' hxL).2 _ hadm, (hR a ha x hx hxt R hR' hxR).2 _ hadm,
    hF]

/-- The `ψ₀*` remark: `|e^{w}| ≤ e^{|t||s|} ≤ e^{κ|s|/2}` for `|t| ≤ κ/2`. -/
theorem n77_q20_psi0 {x : ℂ} {h : ℂ} {s : ℂ} {C κ : ℝ}
    (hb : ‖h‖ ≤ C * Real.exp (-(κ * ‖s‖))) (ht : ‖n62_s_t x‖ ≤ κ / 2) :
    ‖h * cexp (I * n62_s_t x * s)‖ ≤ C * Real.exp (-(κ / 2 * ‖s‖)) := by
  have hC : 0 ≤ C * Real.exp (-(κ * ‖s‖)) := (norm_nonneg _).trans hb
  have hC' : 0 ≤ C := by
    by_contra hn; push Not at hn
    have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-(κ * ‖s‖))); linarith
  rw [norm_mul, Complex.norm_exp]
  have hre : (I * n62_s_t x * s).re ≤ κ / 2 * ‖s‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  calc ‖h‖ * Real.exp (I * n62_s_t x * s).re
      ≤ C * Real.exp (-(κ * ‖s‖)) * Real.exp (κ / 2 * ‖s‖) :=
        mul_le_mul hb (Real.exp_le_exp.2 hre) (Real.exp_pos _).le hC
    _ = C * Real.exp (-(κ / 2 * ‖s‖)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Straight half-blocks -/

/-- `|s| ≤ (|A| + |B|)/|t|` for `2πxs = AE(θ₁) + BE(θ₂)`. -/
lemma n77_q20_s_le {x : ℂ} {s : ℂ} {A B θ1 θ2 : ℝ}
    (hs : 2 * π * x * s = (A : ℂ) * n77_q12_E θ1 + (B : ℂ) * n77_q12_E θ2) :
    ‖s‖ * ‖n62_s_t x‖ ≤ |A| + |B| := by
  have h1 : ‖2 * π * x * s‖ = ‖s‖ * ‖n62_s_t x‖ := by
    rw [n62_s_norm_t, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; ring
  rw [← h1, hs]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

/-- **A straight left half-block** `n77_q9_LRay γ e₀ e₁ c₀ κ`: the bound `C₀c_K e^{−κ|s|}` and the
rotation of its integral to any admissible `Γ_δ`. -/
theorem n77_q20_rayL {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {γ e0 e1 c0 κ : ℝ}
    (hL : n77_q9_LRay γ e0 e1 c0 κ) (h1 : -170 ≤ e0) (h2 : e1 ≤ 170) (h3 : e1 < 2 * γ)
    (h4 : -88 ≤ e0 - γ) (h5 : e1 - γ ≤ 88) (h6 : -88 ≤ γ) (h7 : γ ≤ 88) {c C : ℝ}
    (hc : c0 ≤ c) (hC : C0 * n77_m9_cK n77_q10_A ≤ C) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx : n77_q20_inR (.ray γ e0 e1) x) :
    (∀ s : ℂ, n77_q20_onL (.ray γ e0 e1) x s →
      ‖n77_m9_H x c s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
    ∀ δ : ℝ, n77_q20_adm x δ →
      n77_q20_hL (n77_m9_H x c) x (.ray γ e0 e1) = n77_q20_rL (n77_m9_H x c) x δ := by
  have hpi := Real.pi_pos
  simp only [n77_q20_inR, n77_q20_lo, n77_q20_hi] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have m1 := n77_q13_mono h1; have m2 := n77_q13_mono h2; have m3 := n77_q13_smono h3
  have m4 := n77_q13_mono h4; have m5 := n77_q13_mono h5; have m6 := n77_q13_mono h6
  have m7 := n77_q13_mono h7
  rw [show (2 * γ) * π / 180 = 2 * (γ * π / 180) by ring] at m3
  rw [show (e0 - γ) * π / 180 = e0 * π / 180 - γ * π / 180 by ring] at m4
  rw [show (e1 - γ) * π / 180 = e1 * π / 180 - γ * π / 180 by ring] at m5
  have hε : |arg x| ≤ n77_q10_E := by
    rw [n77_q20_E_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hδ : 0 < γ * π / 180 - arg x / 2 := by linarith
  have hα : |arg x - γ * π / 180| ≤ n77_q10_A := by
    rw [n77_q20_A_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hγ : |γ * π / 180| ≤ n77_q10_A := by
    rw [n77_q20_A_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, fun δ hδ' ↦ ?_⟩
  · rintro s ⟨r, hr, rfl⟩
    have h := n77_q13_HL hC0 hΦ hL hc hx0 hxs hx1 hx2 hε hδ hα hγ hr
    rw [n77_q10_heg] at h
    rw [n77_q20_norm_ray]
    exact h.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  · have had : n77_q20_adm x (γ * π / 180 - arg x / 2) :=
      ⟨hδ, by rwa [show arg x / 2 - (γ * π / 180 - arg x / 2) = arg x - γ * π / 180 by ring],
        by rwa [show arg x / 2 + (γ * π / 180 - arg x / 2) = γ * π / 180 by ring]⟩
    exact (n77_q20_rot hC0 hΦ hx0 hxs hε had hδ' c).2

/-- **A straight right half-block** `n77_q9_RRay γ e₀ e₁ c₀ κ` (`c₀ ≤ 1 − c`). -/
theorem n77_q20_rayR {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {γ e0 e1 c0 κ : ℝ}
    (hR : n77_q9_RRay γ e0 e1 c0 κ) (h1 : -170 ≤ e0) (h2 : e1 ≤ 170) (h3 : e1 < 2 * γ)
    (h4 : -88 ≤ e0 - γ) (h5 : e1 - γ ≤ 88) (h6 : -88 ≤ γ) (h7 : γ ≤ 88) {c C : ℝ}
    (hc : c0 ≤ 1 - c) (hC : C0 * n77_m9_cK n77_q10_A ≤ C) {x : ℂ} (hx0 : x ≠ 0)
    (hxs : ‖x‖ ≤ x0) (hx : n77_q20_inR (.ray γ e0 e1) x) :
    (∀ s : ℂ, n77_q20_onR (.ray γ e0 e1) x s →
      ‖n77_m9_H x c s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
    ∀ δ : ℝ, n77_q20_adm x δ →
      n77_q20_hR (n77_m9_H x c) x (.ray γ e0 e1) = n77_q20_rR (n77_m9_H x c) x δ := by
  have hpi := Real.pi_pos
  simp only [n77_q20_inR, n77_q20_lo, n77_q20_hi] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have m1 := n77_q13_mono h1; have m2 := n77_q13_mono h2; have m3 := n77_q13_smono h3
  have m4 := n77_q13_mono h4; have m5 := n77_q13_mono h5; have m6 := n77_q13_mono h6
  have m7 := n77_q13_mono h7
  rw [show (2 * γ) * π / 180 = 2 * (γ * π / 180) by ring] at m3
  rw [show (e0 - γ) * π / 180 = e0 * π / 180 - γ * π / 180 by ring] at m4
  rw [show (e1 - γ) * π / 180 = e1 * π / 180 - γ * π / 180 by ring] at m5
  have hε : |arg x| ≤ n77_q10_E := by
    rw [n77_q20_E_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hδ : 0 < γ * π / 180 - arg x / 2 := by linarith
  have hα : |arg x - γ * π / 180| ≤ n77_q10_A := by
    rw [n77_q20_A_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hγ : |γ * π / 180| ≤ n77_q10_A := by
    rw [n77_q20_A_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, fun δ hδ' ↦ ?_⟩
  · rintro s ⟨r, hr, rfl⟩
    have h := n77_q13_HR hC0 hΦ hR hc hx0 hxs hx1 hx2 hε hδ hα hγ hr
    rw [n77_q10_heg] at h
    rw [n77_q20_norm_ray]
    exact h.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  · have had : n77_q20_adm x (γ * π / 180 - arg x / 2) :=
      ⟨hδ, by rwa [show arg x / 2 - (γ * π / 180 - arg x / 2) = arg x - γ * π / 180 by ring],
        by rwa [show arg x / 2 + (γ * π / 180 - arg x / 2) = γ * π / 180 by ring]⟩
    exact (n77_q20_rot hC0 hΦ hx0 hxs hε had hδ' c).1

end MockTheta.N77
