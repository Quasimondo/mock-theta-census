module

public import MockTheta.N77CBox
import Mathlib.Tactic

/-!
# The parameters of Lemma P362 and lists of boxes

`n77_c_P362`: the channels `(1, 1/20)` (`Im D ≥ m/20`) and `(−i, 0)` (`Re D ≤ 0`), the angle
`ε_m = π/3`; `n77_c_boxes`: the check of a list of consecutive boxes; `n77_c_boxes_spec`: a
passing list gives `n76_h_cert a (1/20) (π/3) (n46_W a)` on the union of its boxes.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- A ball of `e^{−iπ/3}` (the value of `expC` at a ball of `−iπ/3`). -/
def n77_c_eB60 : CBall := ⟨9223372036854775788, -15975348984942515102, 2452⟩

lemma n77_c_eB60_map : (expC (neg (mulI (divInt piB 3)))).map (fun x ↦ (x.re, x.im, x.rad)) =
    some (9223372036854775788, -15975348984942515102, 2452) := by
  decide +kernel

lemma n77_c_mem_eB60 : Mem (cexp (-(((π / 3 : ℝ) : ℂ) * I))) n77_c_eB60 := by
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 n77_c_eB60_map
  have hm := mem_expC (mem_neg (mem_mulI (mem_divInt mem_pi (d := 3) (by norm_num)))) hy
  have hy' : y = n77_c_eB60 := by
    obtain ⟨r, i, d⟩ := y
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl
  rw [hy'] at hm
  convert hm using 2
  push_cast; ring

/-- The parameters of Lemma P362. -/
def n77_c_P362 : n77_c_Par := ⟨one, neg (mulI one), 1, 20, 0, 1, n77_c_eB60, 40⟩

/-- One box of Lemma P362 gives the certificate at every `a` of the box. -/
theorem n77_c_cert_of_box {cf : n77_c_Cfg} (h : n77_c_box n77_c_P362 cf = true) {a : ℝ}
    (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) :
    n76_h_cert a (1 / 20) (π / 3) (n46_W a) := by
  have hu2 : Mem (-I) (neg (mulI one)) := by
    have := mem_neg (mem_mulI mem_one); rwa [mul_one] at this
  obtain ⟨him, n, j, p, d, hsh, hpt⟩ :=
    n77_c_box_spec h (u1 := 1) (u2 := -I) mem_one hu2 n77_c_mem_eB60 ha0 ha1
  refine ⟨him, n, j, p, d, hsh, fun w hw ↦ ?_⟩
  obtain ⟨hg, h1, h2⟩ := hpt w hw
  refine ⟨hg, ?_, ?_⟩
  · have e : ((n77_c_P362.n1 : ℤ) : ℝ) / (n77_c_P362.d1 : ℤ) = 1 / 20 := by
      simp [n77_c_P362]
    rw [e, one_mul] at h1
    exact h1
  · have e : ((n77_c_P362.n2 : ℤ) : ℝ) / (n77_c_P362.d2 : ℤ) = 0 := by simp [n77_c_P362]
    rw [e, zero_mul] at h2
    have : (-I * n77_c_D a (Complex.log (n46_W a)) w).im =
        -(n51_gV a w - n51_gV a (Complex.log (n46_W a))).re := by
      simp [n77_c_D]
    linarith

/-- Joining two intervals of `a`. -/
lemma n77_c_join {P : ℝ → Prop} {x y z : ℤ}
    (h1 : ∀ a : ℝ, (x : ℝ) ≤ a * S → a * S ≤ y → P a)
    (h2 : ∀ a : ℝ, (y : ℝ) ≤ a * S → a * S ≤ z → P a) :
    ∀ a : ℝ, (x : ℝ) ≤ a * S → a * S ≤ z → P a := fun a hx hz ↦ by
  rcases le_total (a * S) (y : ℝ) with h | h
  · exact h1 a hx h
  · exact h2 a h hz

/-- The check of a list of consecutive boxes. -/
def n77_c_boxes (P : n77_c_Par) : List n77_c_Cfg → Bool
  | [] => false
  | [cf] => n77_c_box P cf
  | cf :: cf' :: rest => n77_c_box P cf && decide (cf.x1 = cf'.x0) && n77_c_boxes P (cf' :: rest)

theorem n77_c_boxes_spec : ∀ (l : List n77_c_Cfg) (cf : n77_c_Cfg),
    n77_c_boxes n77_c_P362 (cf :: l) = true → ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S →
      a * S ≤ ((cf :: l).getLast (List.cons_ne_nil _ _)).x1 →
      n76_h_cert a (1 / 20) (π / 3) (n46_W a) := by
  intro l
  induction l with
  | nil => intro cf h a h0 h1; exact n77_c_cert_of_box h h0 h1
  | cons cf' rest ih =>
    intro cf h a h0 h1
    simp only [n77_c_boxes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, he⟩, hr⟩ := h
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1
    rcases le_total (a * S) (cf.x1 : ℝ) with h2 | h2
    · exact n77_c_cert_of_box hb h0 h2
    · exact ih cf' hr a (by rw [← he]; exact h2) h1

end MockTheta.N77
