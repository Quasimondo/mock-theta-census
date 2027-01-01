module

public import MockTheta.N77CP362Defs
import Mathlib.Tactic

/-!
# Parameters for Lemmas P363 and P364 (b)

* `n77_c_cert_of_boxG`: a box with the channels `(1, n/d)`, `(−i, 0)` and a ball of `e^{−iε}` gives
  `n76_h_cert a (n/d) ε (n46_W a)` on the box (Lemma P363: `n/d = 1/50`);
* `n77_c_certW_of_box`: a box with the channels `(e^{−iε₁}, 1/20)`, `(e^{−iε₂}, 1/20)` and the
  ball of `e^{−iε₂}` gives `n76_h_certW a (1/20) ε₁ ε₂ (n46_W a)` (Lemma P364 (b));
* `n77_c_cert_mono`: a certificate for the angle `ε′` is one for every `ε ∈ [0, ε′]`
  (`ε′ ≤ π/2`), since `λ_ε(w) = Re(e^{−iε}(w − iπ))` grows with `ε` where `Re w ≤ 0 ≤ Im w − π`;
* `n77_c_eB`: balls of `e^{−iπp/q}`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-! ### Monotonicity in the angle -/

lemma n77_c_geo_mono {ε ε' : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ ε') (h2 : ε' ≤ π / 2) {w : ℂ}
    (h : n76_h_geo ε' w) : n76_h_geo ε w := by
  obtain ⟨g1, g2, g3⟩ := h
  refine ⟨g1, g2, fun hπ ↦ ?_⟩
  obtain ⟨hre, hl⟩ := g3 hπ
  refine ⟨hre, ?_⟩
  have e : ∀ t : ℝ, (cexp (-((t : ℂ) * I)) * (w - π * I)).re =
      Real.cos t * w.re + Real.sin t * (w.im - π) := fun t ↦ by
    rw [show -((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, sub_re, sub_im,
      add_im]
    simp [Real.cos_neg, Real.sin_neg]
  rw [e] at hl ⊢
  have hpi := Real.pi_pos
  have hc : Real.cos ε' ≤ Real.cos ε :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  have hs : Real.sin ε ≤ Real.sin ε' :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h1
  have hy : 0 ≤ w.im - π := by linarith
  nlinarith [mul_le_mul_of_nonpos_right hc hre, mul_le_mul_of_nonneg_right hs hy]

theorem n77_c_cert_mono {a c ε ε' : ℝ} {W : ℂ} (h0 : 0 ≤ ε) (h1 : ε ≤ ε') (h2 : ε' ≤ π / 2)
    (h : n76_h_cert a c ε' W) : n76_h_cert a c ε W := by
  obtain ⟨him, n, j, p, d, hsh, hpt⟩ := h
  exact ⟨him, n, j, p, d, hsh, fun w hw ↦ ⟨n77_c_geo_mono h0 h1 h2 (hpt w hw).1, (hpt w hw).2⟩⟩

/-! ### Balls of `e^{−iπp/q}` -/

/-- A ball of `e^{−iπp/q}` (`⟨0, 0, 0⟩` if `expC` fails). -/
def n77_c_eB (p q : ℤ) : CBall :=
  (expC (neg (mulI (divInt (mul piB ⟨p * S, 0, 0⟩) q)))).getD ⟨0, 0, 0⟩

lemma n77_c_mem_eB {p q : ℤ} (hq : 0 < q)
    (h : (expC (neg (mulI (divInt (mul piB ⟨p * S, 0, 0⟩) q)))).isSome = true) :
    Mem (cexp (-(((π * p / q : ℝ) : ℝ) : ℂ) * I)) (n77_c_eB p q) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  have hp : Mem ((p : ℝ) : ℂ) (⟨p * S, 0, 0⟩ : CBall) := by
    unfold Mem
    have : (⟨p * S, 0, 0⟩ : CBall).c = ((p : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c, S_pos.ne']
    rw [this, sub_self, norm_zero]; simp
  have hm := mem_expC (mem_neg (mem_mulI (mem_divInt (mem_mul mem_pi hp) hq))) hy
  unfold n77_c_eB
  rw [hy, Option.getD_some]
  convert hm using 2
  push_cast; ring

/-! ### Boxes to certificates -/

/-- The channels `(1, n/d)`, `(−i, 0)`. -/
def n77_c_parC (n d : ℤ) (eB : CBall) (N : ℕ) : n77_c_Par :=
  ⟨one, neg (mulI one), n, d, 0, 1, eB, N⟩

theorem n77_c_cert_of_boxG {n d : ℤ} {eB : CBall} {N : ℕ} {ε : ℝ}
    (he : Mem (cexp (-((ε : ℂ) * I))) eB) {cf : n77_c_Cfg}
    (h : n77_c_box (n77_c_parC n d eB N) cf = true) {a : ℝ}
    (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) :
    n76_h_cert a ((n : ℝ) / d) ε (n46_W a) := by
  have hu2 : Mem (-I) (neg (mulI one)) := by
    have := mem_neg (mem_mulI mem_one); rwa [mul_one] at this
  obtain ⟨him, k, j, p, dd, hsh, hpt⟩ :=
    n77_c_box_spec h (u1 := 1) (u2 := -I) mem_one hu2 he ha0 ha1
  refine ⟨him, k, j, p, dd, hsh, fun w hw ↦ ?_⟩
  obtain ⟨hg, h1, h2⟩ := hpt w hw
  refine ⟨hg, ?_, ?_⟩
  · rw [one_mul] at h1; exact h1
  · have e : (((n77_c_parC n d eB N).n2 : ℤ) : ℝ) / ((n77_c_parC n d eB N).d2 : ℤ) = 0 := by
      simp [n77_c_parC]
    rw [e, zero_mul] at h2
    have : (-I * n77_c_D a (Complex.log (n46_W a)) w).im =
        -(n51_gV a w - n51_gV a (Complex.log (n46_W a))).re := by
      simp [n77_c_D]
    linarith

/-- The window channels `(e^{−iε₁}, 1/20)`, `(e^{−iε₂}, 1/20)`. -/
def n77_c_parW (e1 e2 : CBall) (N : ℕ) : n77_c_Par := ⟨e1, e2, 1, 20, 1, 20, e2, N⟩

theorem n77_c_certW_of_box {e1 e2 : CBall} {N : ℕ} {ε₁ ε₂ : ℝ}
    (he1 : Mem (cexp (-((ε₁ : ℂ) * I))) e1) (he2 : Mem (cexp (-((ε₂ : ℂ) * I))) e2)
    {cf : n77_c_Cfg} (h : n77_c_box (n77_c_parW e1 e2 N) cf = true) {a : ℝ}
    (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) :
    n76_h_certW a (1 / 20) ε₁ ε₂ (n46_W a) := by
  obtain ⟨him, k, j, p, dd, hsh, hpt⟩ := n77_c_box_spec h he1 he2 he2 ha0 ha1
  refine ⟨him, k, j, p, dd, hsh, fun w hw ↦ ?_⟩
  obtain ⟨hg, h1, h2⟩ := hpt w hw
  have e : ((1 : ℤ) : ℝ) / ((20 : ℤ) : ℝ) = 1 / 20 := by norm_num
  simp only [n77_c_parW, e] at h1 h2
  exact ⟨hg, h1, h2⟩

end MockTheta.N77
