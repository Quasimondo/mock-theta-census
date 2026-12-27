module

public import MockTheta.N77S10Env
public import MockTheta.N77R9K2
import Mathlib.Tactic

/-!
# v281 Theorem 320 (1): `|c_r| ≤ 2^{3/2}·e^{−(a²/2 + I₁(a))/T}` on the radius

On the radius `p = −e^{−T/2}` (`n77_r9_pk`), `T > 0`, `a = rT`:
`log(−p₀³; Q)_r = Σ_{j<r} ln(1 + e^{−(j + 3/2)T}) ≥ I₁(a)/T − (3/2) ln 2` (`n77_s10_sum_ge`, since
`u ↦ ln(1 + e^{−u})` decreases), hence
`|c_r| = p₀^{r² + r}/(−p₀³; Q)_r ≤ 2^{3/2}e^{−(a²/2 + I₁(a))/T}` (`n77_s10_c_le`).
-/

@[expose] public section

open Complex Finset Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N74

/-- A mean value inequality: `F(b) − F(a) ≤ (b − a)·f(a)` if `F′ = f ≤ f(a)` on `(a, b)`. -/
lemma n77_s10_step {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (f s) s) (hm : ∀ s ∈ Ioo a b, f s ≤ f a) :
    F b - F a ≤ (b - a) * f a := by
  have hanti : AntitoneOn (fun s ↦ F s - s * f a) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hc.sub (by fun_prop)) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      exact ((hd s hs).sub ((hasDerivAt_id s).mul_const (f a))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hD : HasDerivAt (fun s ↦ F s - s * f a) (f s - f a) s := by
        convert (hd s hs).sub ((hasDerivAt_id' s).mul_const (f a)) using 1; ring
      rw [hD.deriv]
      have := hm s hs
      linarith
  have := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

lemma n77_s10_Fc : ContinuousOn (fun u ↦ Li2R (-Real.exp (-u))) (Ici 0) := by
  refine continuousOn_Li2R.comp (by fun_prop) fun u hu ↦ ?_
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by simp at hu; linarith)
  have h2 := Real.exp_pos (-u)
  constructor <;> linarith

lemma n77_s10_Fmono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Li2R (-Real.exp (-u)) ≤ Li2R (-Real.exp (-v)) := by
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have h3 := Real.exp_pos (-v)
  exact n77_Li2_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

lemma n77_s10_fanti {u v : ℝ} (huv : u ≤ v) :
    Real.log (1 + Real.exp (-v)) ≤ Real.log (1 + Real.exp (-u)) :=
  Real.log_le_log (by positivity)
    (by have := Real.exp_le_exp.2 (show -v ≤ -u by linarith); linarith)

/-- `Σ_{j<r} ln(1 + e^{−(j + 3/2)T}) ≥ I₁(rT)/T − (3/2) ln 2`. -/
lemma n77_s10_sum_ge {T : ℝ} (hT : 0 < T) (r : ℕ) :
    n77_s10_I1 (r * T) / T - 3 / 2 * Real.log 2 ≤
      ∑ j ∈ range r, Real.log (1 + Real.exp (-((j + 3 / 2) * T))) := by
  set F : ℝ → ℝ := fun u ↦ Li2R (-Real.exp (-u)) with hF
  set f : ℝ → ℝ := fun u ↦ Real.log (1 + Real.exp (-u)) with hf
  have step : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → F b - F a ≤ (b - a) * f a := fun {a b} ha hab ↦
    n77_s10_step hab (n77_s10_Fc.mono fun s hs ↦ mem_Ici.2 (ha.trans hs.1))
      (fun s hs ↦ n77_hasDerivAt_Li2_neg (lt_of_le_of_lt ha hs.1))
      (fun s hs ↦ n77_s10_fanti hs.1.le)
  have htel : ∀ m : ℕ, F ((m + 3 / 2) * T) - F (3 / 2 * T) ≤
      T * ∑ j ∈ range m, f ((j + 3 / 2) * T) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have h := step (a := (m + 3 / 2) * T) (b := ((m + 1 : ℕ) + 3 / 2) * T) (by positivity)
        (by push_cast; nlinarith)
      have e : ((m + 1 : ℕ) + 3 / 2) * T - (m + 3 / 2) * T = T := by push_cast; ring
      rw [e] at h
      push_cast at h ⊢
      linarith
  have h0 := step (a := 0) (b := 3 / 2 * T) le_rfl (by positivity)
  simp only [hF, hf, neg_zero, Real.exp_zero, n77_Li2_neg_one] at h0
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h0
  have hm := n77_s10_Fmono (u := r * T) (v := (r + 3 / 2) * T) (by positivity) (by nlinarith)
  have ht := htel r
  simp only [hF, hf] at ht
  unfold n77_s10_I1
  rw [div_sub' (by positivity), div_le_iff₀ hT]
  nlinarith

/-- `p = −e^{−T/2}` at `x = iT/(2π)`. -/
lemma n77_s10_p_eq (T : ℝ) : n74_d_p (I * T / (2 * π)) = n77_r9_pk T := by
  rw [n74_d_p, n77_r9_pk]
  congr 2
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- **`|c_r| ≤ 2^{3/2}·e^{−(a²/2 + I₁(a))/T}`** on the radius, `a = rT`. -/
theorem n77_s10_c_le {T : ℝ} (hT : 0 < T) (r : ℕ) :
    ‖n74_d_c (n77_r9_pk T) r‖ ≤
      2 * √2 * Real.exp (-(((r : ℝ) * T) ^ 2 / 2 + n77_s10_I1 (r * T)) / T) := by
  have hp : ∀ n : ℕ, n77_r9_pk T ^ n = (-1) ^ n * ((Real.exp (-(n * T / 2)) : ℝ) : ℂ) := by
    intro n; rw [n77_r9_pk_pow]; push_cast; ring_nf
  have hnum : ‖n77_r9_pk T ^ (r ^ 2 + r)‖ = Real.exp (-((r ^ 2 + r : ℕ) * T / 2)) := by
    rw [hp, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hden : ‖qPochhammer (n77_r9_pk T ^ 3) (n77_r9_pk T ^ 2) r‖ =
      ∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T))) := by
    rw [qPochhammer, norm_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_add, hp]
    have hodd : (-1 : ℂ) ^ (3 + 2 * j) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hodd, show (1 : ℂ) - -1 * ((Real.exp (-(((3 + 2 * j : ℕ) : ℝ) * T / 2)) : ℝ) : ℂ) =
      ((1 + Real.exp (-(((3 + 2 * j : ℕ) : ℝ) * T / 2)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 3; push_cast; ring
  have hpos : 0 < ∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T))) :=
    prod_pos fun j _ ↦ by positivity
  have hlog : n77_s10_I1 (r * T) / T - 3 / 2 * Real.log 2 ≤
      Real.log (∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T)))) := by
    rw [Real.log_prod (fun j _ ↦ by positivity)]
    exact n77_s10_sum_ge hT r
  have hge : Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2) ≤
      ∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T))) := by
    have h := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hpos, Real.exp_sub] at h
    have e : Real.exp (3 / 2 * Real.log 2) = 2 * √2 := by
      rw [show 3 / 2 * Real.log 2 = Real.log 2 + Real.log 2 / 2 by ring, Real.exp_add,
        Real.exp_log (by norm_num), Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    rwa [e] at h
  rw [n74_d_c, norm_div, hnum, hden]
  have hs : 0 < 2 * √2 := by positivity
  rw [div_le_iff₀ hpos]
  calc Real.exp (-((r ^ 2 + r : ℕ) * T / 2)) ≤ Real.exp (-(((r : ℝ) * T) ^ 2 / 2 / T)) := by
        refine Real.exp_le_exp.2 ?_
        have : ((r : ℝ) * T) ^ 2 / 2 / T = (r : ℝ) ^ 2 * T / 2 := by field_simp
        rw [this]; push_cast; nlinarith [r.cast_nonneg (α := ℝ)]
    _ = 2 * √2 * Real.exp (-(((r : ℝ) * T) ^ 2 / 2 + n77_s10_I1 (r * T)) / T) *
          (Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2)) := by
        have e : 2 * √2 * Real.exp (-(((r : ℝ) * T) ^ 2 / 2 + n77_s10_I1 (r * T)) / T) *
            (Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2)) =
            Real.exp (-(((r : ℝ) * T) ^ 2 / 2 + n77_s10_I1 (r * T)) / T) *
              Real.exp (n77_s10_I1 (r * T) / T) := by field_simp
        rw [e, ← Real.exp_add]
        congr 1; field_simp; ring
    _ ≤ _ := by gcongr

end MockTheta.N77
