module

public import MockTheta.N75SA
public import MockTheta.N75PM
import Mathlib.Tactic

/-!
# v179 Lemma P173 and v180 Lemma P175: the inequalities, without a grid

The cell computation of v179 §1 (`10⁶` cells) is replaced by closed-form bounds:
`R(U; π/5) ≤ 9π²/100 + 0.48133·U + U²/4` and, for `U ≥ 1/10`,
`R(U; π/5) ≤ 9π²/100 + 0.050633 + 0.5318·(U − 1/10)`; `R(U; π) ≤ π²/4 − U·log 2 + U²/4`
(`N75SR.lean`); `A(V) ≤ kV + Li₂(e^{−k})` and `A(V) ≥ V − V²/2` (`N75SA.lean`). On each of the at
most four pieces (`U, U′ ≤ 1/10` or `≥ 1/10`) the bound is a concave quadratic, whose maximum is
certified by two squares (`nlinarith`). Results: `W(3) ≤ −0.447`; `S_HH ≤ −0.940` for
`(1, ±1, 3)`, `(3, ±1, 1)`, `≤ −0.451`, `−0.523`, `−0.142` for `(3, −1, 3)`, `(3, 1, 3)`,
`(3, 2, 3)`; the `S` of v178 for `α = 3`: `≤ 0.359` (`b = −1`), `≤ 0.171` (`b = 1, 2`);
`S_F ≤ −0.446` for `α = 3`, `b = −1`, `a_g ≥ 1` (indeed `S_F ≤ W(3)`-bound, since
`UV − V²/2 − A(V) ≤ 0` for `U ≤ 1`).
-/

@[expose] public section

open Set
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N57 MockTheta.V189

lemma n75_s_pi2 : 9.8696 ≤ π ^ 2 ∧ π ^ 2 ≤ 9.86961 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

lemma n75_s_κ03 : n75_κ0 3 = -(7 * π ^ 2 / 50) := by
  unfold n75_κ0; rw [n75_s_Θ03]; push_cast; ring

/-! ### `W(3)` -/

lemma n75_s_W3_pt {U : ℝ} (hU : 0 ≤ U) :
    -(3 * U ^ 2 / 2) + n75_R U (π / 5) ≤ -0.447 + 7 * π ^ 2 / 50 := by
  have hπ := n75_s_pi2
  rcases le_total U (1 / 10) with hU1 | hU1
  · have h1 := n75_s_R5_quad hU
    nlinarith [sq_nonneg (U - 1 / 10), mul_nonneg hU (sub_nonneg.2 hU1)]
  · have h1 := n75_s_R5_lin hU1
    nlinarith [sq_nonneg (U - 2659 / 15000)]

/-- `W(3) ≤ −0.447` (v179 Lemma P173 (a)). -/
theorem n75_s_W3 : n75_Walpha 3 ≤ -0.447 := by
  unfold n75_Walpha
  rw [n75_s_κ03, n75_s_Θ03]
  have : sSup ((fun U : ℝ ↦ -(((3 : ℤ) : ℝ) * U ^ 2 / 2) + n75_R U (π / 5)) '' Ici 0) ≤
      -0.447 + 7 * π ^ 2 / 50 := by
    refine csSup_le ⟨_, ⟨0, mem_Ici.2 le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨U, hU, rfl⟩
    have := n75_s_W3_pt (mem_Ici.1 hU)
    push_cast; linarith
  linarith

lemma n75_s_W3_neg : n75_Walpha 3 < 0 := by linarith [n75_s_W3]

lemma n75_s_W1_neg : n75_Walpha 1 < 0 := by
  rw [n75_lemmaP173.2.2.2.2.2]; nlinarith [Real.pi_pos]

/-! ### `S_HH` for `(3, b, 3)` -/

lemma n75_s_Psi33 (b : ℤ) (U V : ℝ) : n75_p_Psi 3 b 3 U V =
    -(3 * U ^ 2 / 2) - b * U * V - 3 * V ^ 2 / 2 + n75_R U (π / 5) + n75_R V (π / 5) := by
  unfold n75_p_Psi; rw [n75_s_Θ03]; push_cast; ring

lemma n75_s_kHH33 (b : ℤ) : n75_p_kHH 3 b 3 = (2 * |(b : ℝ)| - 14) * π ^ 2 / 50 := by
  unfold n75_p_kHH; rw [n75_s_Θ03]; push_cast; ring

lemma n75_s_SHH_le {α b γ : ℤ} {T : ℝ}
    (h : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n75_p_Psi α b γ U V + n75_p_kHH α b γ ≤ T) :
    n75_p_SHH α b γ ≤ T := by
  unfold n75_p_SHH
  have : sSup ((fun p : ℝ × ℝ ↦ n75_p_Psi α b γ p.1 p.2) '' (Ici 0 ×ˢ Ici 0)) ≤
      T - n75_p_kHH α b γ := by
    refine csSup_le ⟨_, ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
    have := h U V hU hV
    simp only; linarith
  linarith

/-- `S_HH ≤ -0.451` for `(3, -1, 3)`. -/
theorem n75_s_SHH33m : n75_p_SHH 3 (-1) 3 ≤ -0.451 := by
  refine n75_s_SHH_le fun U V hU hV ↦ ?_
  rw [n75_s_Psi33, n75_s_kHH33]
  have hπ := n75_s_pi2
  norm_num
  rcases le_total U (1 / 10) with hU1 | hU1 <;> rcases le_total V (1 / 10) with hV1 | hV1
  · have h1 := n75_s_R5_quad hU
    have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (-2 / 5 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h1 := n75_s_R5_quad hU
    have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (-2 / 5 : ℝ) * (V - (1053 / 5000 : ℝ))),
      sq_nonneg (V - (1053 / 5000 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (1053 / 5000 : ℝ) + (-1 / 3 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (2659 / 10000 : ℝ) + (-1 / 3 : ℝ) * (V - (2659 / 10000 : ℝ))),
      sq_nonneg (V - (2659 / 10000 : ℝ))]

/-- `S_HH ≤ -0.523` for `(3, 1, 3)`. -/
theorem n75_s_SHH33p : n75_p_SHH 3 (1) 3 ≤ -0.523 := by
  refine n75_s_SHH_le fun U V hU hV ↦ ?_
  rw [n75_s_Psi33, n75_s_kHH33]
  have hπ := n75_s_pi2
  norm_num
  rcases le_total U (1 / 10) with hU1 | hU1 <;> rcases le_total V (1 / 10) with hV1 | hV1
  · have h1 := n75_s_R5_quad hU
    have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (2 / 5 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h1 := n75_s_R5_quad hU
    have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (2 / 5 : ℝ) * (V - (2159 / 15000 : ℝ))),
      sq_nonneg (V - (2159 / 15000 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (2159 / 15000 : ℝ) + (1 / 3 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (2659 / 20000 : ℝ) + (1 / 3 : ℝ) * (V - (2659 / 20000 : ℝ))),
      sq_nonneg (V - (2659 / 20000 : ℝ))]

/-- `S_HH ≤ -0.142` for `(3, 2, 3)`. -/
theorem n75_s_SHH33two : n75_p_SHH 3 (2) 3 ≤ -0.142 := by
  refine n75_s_SHH_le fun U V hU hV ↦ ?_
  rw [n75_s_Psi33, n75_s_kHH33]
  have hπ := n75_s_pi2
  norm_num
  rcases le_total U (1 / 10) with hU1 | hU1 <;> rcases le_total V (1 / 10) with hV1 | hV1
  · have h1 := n75_s_R5_quad hU
    have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (4 / 5 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h1 := n75_s_R5_quad hU
    have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (4 / 5 : ℝ) * (V - (553 / 5000 : ℝ))),
      sq_nonneg (V - (553 / 5000 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (553 / 5000 : ℝ) + (2 / 3 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (2659 / 25000 : ℝ) + (2 / 3 : ℝ) * (V - (2659 / 25000 : ℝ))),
      sq_nonneg (V - (2659 / 25000 : ℝ))]

/-! ### `S_HH` for `(1, ±1, 3)` and `(3, ±1, 1)` -/

lemma n75_s_Psi13 (b : ℤ) (U V : ℝ) : n75_p_Psi 1 b 3 U V =
    -(U ^ 2 / 2) - b * U * V - 3 * V ^ 2 / 2 + n75_R U π + n75_R V (π / 5) := by
  unfold n75_p_Psi; rw [n75_s_Θ03, n75_Θ0_one]; push_cast; ring

lemma n75_s_Psi31 (b : ℤ) (U V : ℝ) : n75_p_Psi 3 b 1 U V = n75_p_Psi 1 b 3 V U := by
  unfold n75_p_Psi; ring

lemma n75_s_kHH13 (b : ℤ) : n75_p_kHH 1 b 3 = (|(b : ℝ)| / 5 - 16 / 25) * π ^ 2 := by
  unfold n75_p_kHH; rw [n75_s_Θ03, n75_Θ0_one]; push_cast; ring

lemma n75_s_kHH31 (b : ℤ) : n75_p_kHH 3 b 1 = n75_p_kHH 1 b 3 := by
  unfold n75_p_kHH; ring

lemma n75_s_SHH13_pt {b : ℤ} (hb : b = 1 ∨ b = -1) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n75_p_Psi 1 b 3 U V + n75_p_kHH 1 b 3 ≤ -0.940 := by
  rw [n75_s_Psi13, n75_s_kHH13]
  have hπ := n75_s_pi2
  have h0 := n75_s_Rpi_quad hU
  rcases hb with rfl | rfl <;> norm_num <;>
    rcases le_total V (1 / 10) with hV1 | hV1
  · have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (0 : ℝ) + (2 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (0 : ℝ) + (2 : ℝ) * (V - (2659 / 15000 : ℝ))),
      sq_nonneg (V - (2659 / 15000 : ℝ))]
  · have h2 := n75_s_R5_quad hV
    nlinarith [sq_nonneg (U - (0 : ℝ) + (-2 : ℝ) * (V - (1 / 10 : ℝ))),
      sq_nonneg (V - (1 / 10 : ℝ))]
  · have h2 := n75_s_R5_lin hV1
    nlinarith [sq_nonneg (U - (0 : ℝ) + (-2 : ℝ) * (V - (2659 / 15000 : ℝ))),
      sq_nonneg (V - (2659 / 15000 : ℝ))]

/-- `S_HH ≤ −0.940` for `(1, ±1, 3)`. -/
theorem n75_s_SHH13 {b : ℤ} (hb : b = 1 ∨ b = -1) : n75_p_SHH 1 b 3 ≤ -0.940 :=
  n75_s_SHH_le fun _ _ hU hV ↦ n75_s_SHH13_pt hb hU hV

/-- `S_HH ≤ −0.940` for `(3, ±1, 1)`. -/
theorem n75_s_SHH31 {b : ℤ} (hb : b = 1 ∨ b = -1) : n75_p_SHH 3 b 1 ≤ -0.940 :=
  n75_s_SHH_le fun U V hU hV ↦ by
    rw [n75_s_Psi31, n75_s_kHH31]; exact n75_s_SHH13_pt hb hV hU

/-! ### `S° < 0` for the seven forms -/

/-- `S° < 0` for the seven forms of Lemma P173 (a) of v179. -/
theorem n75_s_Sdeg_neg {α b γ : ℤ} (h : (α, b, γ) ∈ n75_p_forms7) : n75_p_Sdeg α b γ < 0 := by
  simp only [n75_p_forms7, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  have w1 := n75_s_W1_neg
  have w3 := n75_s_W3_neg
  unfold n75_p_Sdeg
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have := n75_s_SHH13 (b := 1) (Or.inl rfl)
    exact max_lt (by linarith) (max_lt w1 w3)
  · have := n75_s_SHH13 (b := -1) (Or.inr rfl)
    exact max_lt (by linarith) (max_lt w1 w3)
  · have := n75_s_SHH31 (b := 1) (Or.inl rfl)
    exact max_lt (by linarith) (max_lt w3 w1)
  · have := n75_s_SHH31 (b := -1) (Or.inr rfl)
    exact max_lt (by linarith) (max_lt w3 w1)
  · have := n75_s_SHH33m
    exact max_lt (by linarith) (max_lt w3 w3)
  · have := n75_s_SHH33p
    exact max_lt (by linarith) (max_lt w3 w3)
  · have := n75_s_SHH33two
    exact max_lt (by linarith) (max_lt w3 w3)

/-! ### The `S` of v178 for `α = 3` -/

/-- `S ≤ 0.359` for `α = 3`, `b = −1` (the `S` of v178). -/
theorem n75_s_S178m : n75_m_Shyp 3 (-1) 0.359 := by
  intro U V hU hV
  rw [n75_s_κ03, n75_s_Θ03]
  have hπ := n75_s_pi2
  have hA := n75_s_A_tangent (k := 81 / 100) (by norm_num) hV
  have hL := n75_s_Li2R_81
  push_cast
  rcases le_total U (1 / 10) with hU1 | hU1
  · have h1 := n75_s_R5_quad hU
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (-2 / 5 : ℝ) * (V - (91 / 200 : ℝ))),
      sq_nonneg (V - (91 / 200 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    nlinarith [sq_nonneg (U - (1171 / 3125 : ℝ) + (-1 / 3 : ℝ) * (V - (14809 / 25000 : ℝ))),
      sq_nonneg (V - (14809 / 25000 : ℝ))]

/-- `S ≤ 0.171` for `α = 3`, `b = 1, 2` (the `S` of v178). -/
theorem n75_s_S178p {b : ℤ} (hb : b = 1 ∨ b = 2) : n75_m_Shyp 3 b 0.171 := by
  intro U V hU hV
  rw [n75_s_κ03, n75_s_Θ03]
  have hπ := n75_s_pi2
  have hA := n75_s_A_tangent (k := 24 / 25) (by norm_num) hV
  have hL := n75_s_Li2R_96
  rcases hb with rfl | rfl <;> push_cast <;> rcases le_total U (1 / 10) with hU1 | hU1
  · have h1 := n75_s_R5_quad hU
    nlinarith [sq_nonneg (U - (133 / 200000 : ℝ) + (2 / 5 : ℝ) * (V - (191867 / 400000 : ℝ))),
      sq_nonneg (V - (191867 / 400000 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (1 / 3 : ℝ) * (V - (43 / 100 : ℝ))),
      sq_nonneg (V - (43 / 100 : ℝ))]
  · have h1 := n75_s_R5_quad hU
    nlinarith [sq_nonneg (U - (0 : ℝ) + (4 / 5 : ℝ) * (V - (12 / 25 : ℝ))),
      sq_nonneg (V - (12 / 25 : ℝ))]
  · have h1 := n75_s_R5_lin hU1
    nlinarith [sq_nonneg (U - (1 / 10 : ℝ) + (2 / 3 : ℝ) * (V - (19 / 50 : ℝ))),
      sq_nonneg (V - (19 / 50 : ℝ))]

lemma n75_s_pi215 : (0.359 : ℝ) < π ^ 2 / 15 := by linarith [n75_s_pi2.1]

end MockTheta.N75
