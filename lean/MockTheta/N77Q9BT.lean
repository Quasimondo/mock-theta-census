module

public import MockTheta.N77Q9SB
import Mathlib.Tactic

/-!
# v280 Lemma P387: tools for bent contours

* `n77_q9_tchk2`: a box tree whose leaves use either of two engines (`n77_q9_tchk2_sound`);
* `n77_q9_f_GL_GR`: on the strip `|Im W| < π` the `G` form (`(q, σ) = (½, 1)`) and the `G₊` form
  (`(q, σ) = (1, −1)`) of `f` agree (inversion `Li₂(−e^w) + Li₂(−e^{−w}) = −π²/6 − w²/2`);
* `n77_q9_f_a_gen`: `f` is affine in `a` with slope `2π Re(W e^{−iε})`;
* `n77_q9_tail_gen`: a quadratic bound of `f` on `W = V + uA` (`k_A = 0`) for `σ Re W < 0`;
* `n77_q9_eB`: a ball containing `e^{iε}` for all `ε` in an interval.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 QSeries.Ball QSeries.Ball.CBall

/-! ### Two engines in one tree -/

/-- The tree check with two engines: a leaf's data `N′` selects `bl₁` (`N′` even) or `bl₂`
(`N′` odd) and passes `N′/2` to the leaf. -/
def n77_q9_tchk2 (b1 b2 : n77_q9_Blk) : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | f + 1, n, cs, n0, n1, p0, p1 =>
    if n % 3 = 0 then
      (if (if cs % n77_q9_B % 2 = 0 then n77_q9_leaf b1 else n77_q9_leaf b2) n0 n1 p0 p1
          (cs % n77_q9_B / 2)
          (n77_q9_dz (cs / n77_q9_B % n77_q9_B), n77_q9_dz (cs / n77_q9_B ^ 2 % n77_q9_B))
        then some (n / 3, cs / n77_q9_B ^ 3) else none)
    else if n % 3 = 1 then
      match n77_q9_tchk2 b1 b2 f (n / 3) cs n0 ((n0 + n1) / 2) p0 p1 with
      | some (m, cs') => n77_q9_tchk2 b1 b2 f m cs' ((n0 + n1) / 2) n1 p0 p1
      | none => none
    else
      match n77_q9_tchk2 b1 b2 f (n / 3) cs n0 n1 p0 ((p0 + p1) / 2) with
      | some (m, cs') => n77_q9_tchk2 b1 b2 f m cs' n0 n1 ((p0 + p1) / 2) p1
      | none => none

theorem n77_q9_tchk2_sound {b1 b2 : n77_q9_Blk} {Av Bv : ℂ} (hA1 : Mem Av b1.A)
    (hB1 : Mem Bv b1.B) (hA2 : Mem Av b2.A) (hB2 : Mem Bv b2.B)
    (htq1 : 0 < b1.tq) (hapd1 : 0 < b1.apd) (hkd1 : 0 < b1.kd)
    (htq2 : 0 < b2.tq) (hapd2 : 0 < b2.apd) (hkd2 : 0 < b2.kd) :
    ∀ (f n cs : ℕ) (n0 n1 p0 p1 : ℤ) (m : ℕ × ℕ),
    n77_q9_tchk2 b1 b2 f n cs n0 n1 p0 p1 = some m → ∀ ε p : ℝ, π * n0 / n77_q9_De ≤ ε →
      ε ≤ π * n1 / n77_q9_De → (p0 : ℝ) / n77_q9_Dp ≤ p → p ≤ (p1 : ℝ) / n77_q9_Dp →
      n77_q9_fB b1 Av Bv ε p < 0 ∨ n77_q9_fB b2 Av Bv ε p < 0 := by
  intro f
  induction f with
  | zero => intro n cs n0 n1 p0 p1 m h; simp [n77_q9_tchk2] at h
  | succ f ih =>
    intro n cs n0 n1 p0 p1 m h ε p he1 he2 hp1 hp2
    unfold n77_q9_tchk2 at h
    by_cases h0 : n % 3 = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hb : cs % n77_q9_B % 2 = 0
      · simp only [hb, ↓reduceIte] at h
        split at h
        · rename_i hl
          exact Or.inl (n77_q9_leaf_sound hA1 hB1 htq1 hapd1 hkd1 hl he1 he2 hp1 hp2)
        · simp at h
      · simp only [hb, ↓reduceIte] at h
        split at h
        · rename_i hl
          exact Or.inr (n77_q9_leaf_sound hA2 hB2 htq2 hapd2 hkd2 hl he1 he2 hp1 hp2)
        · simp at h
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : n % 3 = 1
      · simp only [h1, ↓reduceIte] at h
        split at h
        · rename_i m1 cs1 hm1
          rcases le_total ε (π * ((n0 + n1) / 2 : ℤ) / n77_q9_De) with hε | hε
          · exact ih _ _ _ _ _ _ _ hm1 ε p he1 hε hp1 hp2
          · exact ih _ _ _ _ _ _ _ h ε p hε he2 hp1 hp2
        · simp at h
      · simp only [h1, ↓reduceIte] at h
        split at h
        · rename_i m1 cs1 hm1
          rcases le_total p (((p0 + p1) / 2 : ℤ) / n77_q9_Dp : ℝ) with hp | hp
          · exact ih _ _ _ _ _ _ _ hm1 ε p he1 he2 hp1 hp
          · exact ih _ _ _ _ _ _ _ h ε p he1 he2 hp hp2
        · simp at h

/-! ### The two forms agree on the strip -/

/-- On `|Im W| < π` the `G` form and the `G₊` form of `f` agree. -/
theorem n77_q9_f_GL_GR {a κ off : ℝ} {A B : ℂ} {ka kb ε p : ℝ}
    (h : |(n77_q9_Wf A B ka kb ε p).im| < π) :
    n77_q9_f (1 / 2) 1 a κ off A B ka kb ε p = n77_q9_f 1 (-1) a κ off A B ka kb ε p := by
  have hr := n49_Li2c_reflect h
  unfold n77_q9_f n77_q9_K
  congr 3
  push_cast
  simp only [one_mul, neg_one_mul]
  linear_combination hr

/-! ### Affine dependence on `a` -/

/-- `f(a) = f(a₀) + 2π(a − a₀) Re(W e^{−iε})`. -/
theorem n77_q9_f_a_gen {q σ a a0 κ off : ℝ} {A B : ℂ} {ka kb ε p : ℝ} :
    n77_q9_f q σ a κ off A B ka kb ε p = n77_q9_f q σ a0 κ off A B ka kb ε p +
      2 * π * (a - a0) * (n77_q9_Wf A B ka kb ε p * cexp (-((ε : ℂ) * I))).re := by
  unfold n77_q9_f n77_q9_K
  set W := n77_q9_Wf A B ka kb ε p
  have e : I * cexp (-((ε : ℂ) * I)) * (-((q : ℂ) * W ^ 2) + (σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * W)) +
      (π : ℂ) ^ 2 / 12) - 2 * π * I * a * W) = I * cexp (-((ε : ℂ) * I)) * (-((q : ℂ) * W ^ 2) +
      (σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * W)) + (π : ℂ) ^ 2 / 12) - 2 * π * I * a0 * W) +
      ((2 * π * (a - a0) : ℝ) : ℂ) * (W * cexp (-((ε : ℂ) * I))) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-! ### Quadratic tail bound -/

/-- On `W = V + uA` with `σ Re W < 0`: `f ≤ −X₂u² + X₁u + X₀` with `X₂ = q Re(UA²)`,
`X₁ = −2q Re(UAV) + Re(U(−2πiaA)) + κ`, `X₀ = −q Re(UV²) + Re(U(−2πiaV)) + π²/4 + κ·off`,
`U = ie^{−iε}`. -/
theorem n77_q9_tail_gen {q σ a κ off : ℝ} {A B : ℂ} {kb ε u : ℝ} (hσ : σ ^ 2 = 1)
    (hre : σ * (n77_q9_Wf A B 0 kb ε u).re < 0) :
    n77_q9_f q σ a κ off A B 0 kb ε u ≤
      -(q * (I * cexp (-((ε : ℂ) * I)) * A ^ 2).re) * u ^ 2 +
      (-2 * q * (I * cexp (-((ε : ℂ) * I)) * A * (B * cexp (kb * ε * I))).re +
        (I * cexp (-((ε : ℂ) * I)) * (-2 * π * I * a * A)).re + κ) * u +
      (-q * (I * cexp (-((ε : ℂ) * I)) * (B * cexp (kb * ε * I)) ^ 2).re +
        (I * cexp (-((ε : ℂ) * I)) * (-2 * π * I * a * (B * cexp (kb * ε * I)))).re +
        π ^ 2 / 4 + κ * off) := by
  set U : ℂ := I * cexp (-((ε : ℂ) * I))
  set V : ℂ := B * cexp (kb * ε * I)
  have hW : n77_q9_Wf A B 0 kb ε u = V + u * A := by
    simp [n77_q9_Wf, V]; ring
  set W := n77_q9_Wf A B 0 kb ε u
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  have hUn : ‖U‖ = 1 := by
    simp only [U, norm_mul, Complex.norm_I, one_mul]; rw [Complex.norm_exp]; simp
  have hz : ‖-cexp ((σ : ℂ) * W)‖ < 1 := by
    rw [norm_neg, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hre
  have hz1 : -cexp ((σ : ℂ) * W) ≠ 1 := by
    intro h; rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have hL : ‖Li2c (-cexp ((σ : ℂ) * W))‖ ≤ π ^ 2 / 6 := by
    rw [Li2c_eq_Li2 hz.le hz1]; exact MockTheta.N48.n48_e_norm_Li2_le hz.le
  have hli : (U * ((σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * W)) + (π : ℂ) ^ 2 / 12))).re ≤ π ^ 2 / 4 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hUn, one_mul, norm_mul, hσn, one_mul]
    refine (norm_add_le _ _).trans ?_
    have : ‖(π : ℂ) ^ 2 / 12‖ = π ^ 2 / 12 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [this]; linarith
  have hf : n77_q9_f q σ a κ off A B 0 kb ε u =
      (U * (-((q : ℂ) * W ^ 2))).re + (U * ((σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * W)) +
        (π : ℂ) ^ 2 / 12))).re + (U * (-(2 * π * I * a * W))).re + κ * (u + off) := by
    simp only [n77_q9_f, n77_q9_K, U, W]
    rw [← Complex.add_re, ← Complex.add_re]
    congr 2
    ring
  have hq2 : (U * (-((q : ℂ) * W ^ 2))).re = -(q * (U * A ^ 2).re) * u ^ 2 +
      (-2 * q * (U * A * V).re) * u + (-q * (U * V ^ 2).re) := by
    rw [hW]
    have e : U * (-((q : ℂ) * (V + u * A) ^ 2)) = ((-(q * u ^ 2) : ℝ) : ℂ) * (U * A ^ 2) +
        ((-2 * q * u : ℝ) : ℂ) * (U * A * V) + ((-q : ℝ) : ℂ) * (U * V ^ 2) := by
      push_cast; ring
    rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  have hlin : (U * (-(2 * π * I * a * W))).re =
      (U * (-2 * π * I * a * A)).re * u + (U * (-2 * π * I * a * V)).re := by
    rw [hW]
    have e : U * (-(2 * π * I * a * (V + u * A))) = (u : ℂ) * (U * (-2 * π * I * a * A)) +
        U * (-2 * π * I * a * V) := by ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul]
    ring
  rw [hf, hq2, hlin]
  nlinarith

/-- The tail inequality: `−X₂u² + X₁u + X₀ ≤ 0` for `u ≥ u_*` if `X₂ ≥ 0`, `c₀ ≥ max(X₀, 0)` and
`−X₂u_* + X₁ + c₀/u_* ≤ 0`. -/
lemma n77_q9_quad_neg {X2 X1 X0 c0 us u : ℝ} (h2 : 0 ≤ X2) (hc0 : X0 ≤ c0) (hc00 : 0 ≤ c0)
    (hus : 0 < us) (hu : us ≤ u) (h : -X2 * us + X1 + c0 / us ≤ 0) :
    -X2 * u ^ 2 + X1 * u + X0 ≤ 0 := by
  have hu0 : 0 < u := hus.trans_le hu
  have h1 : c0 / u ≤ c0 / us := div_le_div_of_nonneg_left hc00 hus hu
  have h3 : -X2 * u ≤ -X2 * us := by nlinarith
  have h4 : -X2 * u + X1 + c0 / u ≤ 0 := by linarith
  have h5 : u * (-X2 * u + X1 + c0 / u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0.le h4
  have e : u * (-X2 * u + X1 + c0 / u) = -X2 * u ^ 2 + X1 * u + c0 := by
    field_simp
  linarith

/-! ### `e^{iε}` on an interval -/

/-- Widening of a ball by `r`. -/
def n77_q9_widen (x : CBall) (r : ℤ) : CBall := ⟨x.re, x.im, x.rad + r⟩

lemma n77_q9_mem_widen {z w : ℂ} {x : CBall} {r : ℤ} (hz : Mem z x)
    (h : ‖w - z‖ ≤ (r : ℝ) / S) : Mem w (n77_q9_widen x r) := by
  unfold Mem at *
  have e : (n77_q9_widen x r).c = x.c := by simp [n77_q9_widen, c]
  rw [e]
  calc ‖w - x.c‖ ≤ ‖w - z‖ + ‖z - x.c‖ := by
        rw [show w - x.c = (w - z) + (z - x.c) by ring]; exact norm_add_le _ _
    _ ≤ (r : ℝ) / S + (x.rad : ℝ) / S := add_le_add h hz
    _ = ((n77_q9_widen x r).rad : ℝ) / S := by
        simp only [n77_q9_widen]; push_cast; ring

/-- A ball containing `e^{iε}` for all `ε ∈ [πn₀/De, πn₁/De]`. -/
def n77_q9_eB (n0 n1 : ℤ) : Option CBall :=
  (expA (mulI (divInt (mul piB (ptB ((n0 + n1) * S) 0)) (2 * n77_q9_De)))).map
    fun e ↦ n77_q9_widen e ((n1 - n0) * S / 737280 + 1)

lemma n77_q9_mem_eB {n0 n1 : ℤ} {y : CBall} (h : n77_q9_eB n0 n1 = some y) (hn : n0 ≤ n1)
    {ε : ℝ} (he1 : π * n0 / n77_q9_De ≤ ε) (he2 : ε ≤ π * n1 / n77_q9_De) :
    Mem (cexp ((ε : ℂ) * I)) y := by
  unfold n77_q9_eB at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hDe : (0 : ℝ) < n77_q9_De := by norm_num [n77_q9_De]
  set ec : ℝ := π * ((n0 + n1 : ℤ) : ℝ) / ((2 * n77_q9_De : ℤ) : ℝ)
  have hecB : Mem (ec : ℂ) (divInt (mul piB (ptB ((n0 + n1) * S) 0)) (2 * n77_q9_De)) := by
    have := mem_divInt (mem_mul mem_pi (n77_q9_mem_ptS (n0 + n1))) (d := 2 * n77_q9_De)
      (by norm_num [n77_q9_De])
    refine n77_q9_mem_eq this ?_
    simp only [ec]; push_cast; ring
  have heC : Mem (cexp (I * ec)) e := mem_expA (mem_mulI hecB) he
  refine n77_q9_mem_widen heC ?_
  have hS := S_pos
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hdist : |ε - ec| ≤ π * (n1 - n0) / (2 * n77_q9_De) := by
    have e1 : π * n0 / n77_q9_De = ec - π * (n1 - n0) / (2 * n77_q9_De) := by
      simp only [ec]; push_cast; ring
    have e2 : π * n1 / n77_q9_De = ec + π * (n1 - n0) / (2 * n77_q9_De) := by
      simp only [ec]; push_cast; ring
    rw [e1] at he1; rw [e2] at he2
    rw [abs_le]; constructor <;> linarith
  have e1 : cexp ((ε : ℂ) * I) - cexp (I * ec) =
      cexp (I * ec) * (cexp (I * ((ε - ec : ℝ) : ℂ)) - 1) := by
    have : I * (ec : ℂ) + I * ((ε - ec : ℝ) : ℂ) = (ε : ℂ) * I := by push_cast; ring
    rw [mul_sub, mul_one, ← Complex.exp_add, this]
  rw [e1, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  refine hdist.trans ?_
  have hfl := Int.ediv_mul_le ((n1 - n0) * S) (by norm_num : (737280 : ℤ) ≠ 0)
  have hfl2 : ((n1 - n0) * S : ℝ) < ((((n1 - n0) * S / 737280 : ℤ) : ℝ) + 1) * 737280 := by
    have := Int.lt_ediv_add_one_mul_self ((n1 - n0) * S) (by norm_num : (0 : ℤ) < 737280)
    exact_mod_cast this
  have hn' : (0 : ℝ) ≤ n1 - n0 := by
    have : (n0 : ℝ) ≤ n1 := by exact_mod_cast hn
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  simp only [n77_q9_De]
  push_cast at hfl2 ⊢
  have := mul_le_mul_of_nonneg_right hpi4.le (mul_nonneg hn' hS.le)
  nlinarith

end MockTheta.N77
