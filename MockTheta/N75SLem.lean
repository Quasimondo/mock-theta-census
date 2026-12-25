module

public import MockTheta.N75SP173
import Mathlib.Tactic

/-!
# v179 Lemma P173 and v180 Lemma P175, complete

Lemma P175 for `α = 3`, `b = −1` (`S_F ≤ −0.446`, `a_g ≥ 1`): for `U ≤ 1`,
`UV − a_gV²/2 − A(V) ≤ (U − 1)V ≤ 0` by `A(V) ≥ V − V²/2`, so the function under the supremum is
at most the one of `W(3)`; for `U ≥ 1`, `UV − a_gV²/2 ≤ U²/2` and the bound is far below.
`S_F < 0` for the twelve forms `(a_g, b, α)` of case A of the census (and for `(2, −2, 3)`).
The combining theorems `n75_s_lemmaP173` and `n75_s_lemmaP175` carry the whole tags.
-/

@[expose] public section

open Set
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N57 MockTheta.V189

/-- The function under the supremum of `S_F` for `α = 3` is at most `−0.447` if `b ≥ 0` (and
`a_g ≥ 0`) or `b = −1` and `a_g ≥ 1`. -/
lemma n75_s_SF3_pt {ag b : ℤ} (hc : (0 ≤ b ∧ 0 ≤ ag) ∨ (b = -1 ∧ 1 ≤ ag)) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    -(((3 : ℤ) : ℝ) * U ^ 2 / 2) - b * U * V - ag * V ^ 2 / 2 - n57c_A V +
      n75_R U (n75_Θ0 3) + n75_κ0 3 ≤ -0.447 := by
  rw [n75_s_κ03, n75_s_Θ03]
  have hW := n75_s_W3_pt hU
  have hA0 := n75_A_nonneg hV
  rcases hc with ⟨hb, hag⟩ | ⟨rfl, hag⟩
  · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have hag' : (0 : ℝ) ≤ ag := by exact_mod_cast hag
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hb' hU) hV, mul_nonneg hag' (sq_nonneg V)]
  · have hag' : (1 : ℝ) ≤ ag := by exact_mod_cast hag
    have hsq : (0 : ℝ) ≤ ((ag : ℝ) - 1) * V ^ 2 := mul_nonneg (by linarith) (sq_nonneg V)
    push_cast
    rcases le_total U 1 with hU1 | hU1
    · have hA := n75_s_A_ge hV
      nlinarith [mul_nonneg (sub_nonneg.2 hU1) hV]
    · have hR := n75_s_R5_lin (U := U) (by linarith)
      have hπ := n75_s_pi2
      nlinarith [sq_nonneg (U - V), mul_nonneg (sub_nonneg.2 hU1) (sub_nonneg.2 hU1)]

/-- `S_F < 0` for `(a_g, b, α) = (a_g, −2, 3)`, `a_g ≥ 2` (bound `−0.3`). -/
lemma n75_s_SF3_two_pt {ag : ℤ} (hag : 2 ≤ ag) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    -(((3 : ℤ) : ℝ) * U ^ 2 / 2) - ((-2 : ℤ) : ℝ) * U * V - ag * V ^ 2 / 2 - n57c_A V +
      n75_R U (n75_Θ0 3) + n75_κ0 3 ≤ -0.3 := by
  rw [n75_s_κ03, n75_s_Θ03]
  have hW := n75_s_W3_pt hU
  have hA0 := n75_A_nonneg hV
  have hag' : (2 : ℝ) ≤ ag := by exact_mod_cast hag
  have hsq : (0 : ℝ) ≤ ((ag : ℝ) - 2) * V ^ 2 := mul_nonneg (by linarith) (sq_nonneg V)
  push_cast
  rcases le_total U (1 / 2) with hU1 | hU1
  · have hA := n75_s_A_ge hV
    nlinarith [mul_nonneg (sub_nonneg.2 hU1) hV]
  · have hR := n75_s_R5_lin (U := U) (by linarith)
    have hπ := n75_s_pi2
    nlinarith [sq_nonneg (U - V), sq_nonneg (U - 2659 / 5000)]

/-- The twelve forms `(a_g, b, α)` of case A of the census (v180, `truncating.py`, part 1). -/
def n75_s_formsA : Finset (ℤ × ℤ × ℤ) :=
  {(1, -1, 3), (1, 1, 3), (2, -1, 1), (2, -1, 3), (2, 1, 1), (2, 1, 3), (2, 2, 3), (3, -1, 1),
    (3, -1, 3), (3, 1, 1), (3, 1, 3), (3, 2, 3)}

lemma n75_s_SFneg3 {ag b : ℤ} (hc : (0 ≤ b ∧ 0 ≤ ag) ∨ (b = -1 ∧ 1 ≤ ag)) :
    n75_SFneg ag 3 b :=
  ⟨-0.447, by norm_num, fun _ _ hU hV ↦ n75_s_SF3_pt hc hU hV⟩

lemma n75_s_SFneg_two {ag : ℤ} (hag : 2 ≤ ag) : n75_SFneg ag 3 (-2) :=
  ⟨-0.3, by norm_num, fun _ _ hU hV ↦ n75_s_SF3_two_pt hag hU hV⟩

/-- `S_F < 0` for the twelve forms of case A. -/
theorem n75_s_formsA_SFneg {ag b α : ℤ} (h : (ag, b, α) ∈ n75_s_formsA) : n75_SFneg ag α b := by
  have key : (α = 3 ∧ ((0 ≤ b ∧ 0 ≤ ag) ∨ (b = -1 ∧ 1 ≤ ag))) ∨ (α = 1 ∧ b ^ 2 ≤ ag) := by
    simp only [n75_s_formsA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  rcases key with ⟨rfl, hc⟩ | ⟨rfl, hb⟩
  · exact n75_s_SFneg3 hc
  · exact (n75_lemmaP175.2 _ _ hb).2

lemma n75_s_formsA_mem {ag b α : ℤ} (h : (ag, b, α) ∈ n75_s_formsA) :
    0 < ag ∧ 1 ≤ α ∧ Odd α ∧ b ^ 2 < ag * α := by
  simp only [n75_s_formsA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- `S_F ≤ −0.446` for `α = 3`, `b = −1`, `a_g ≥ 1`. -/
theorem n75_s_SF3m {ag : ℤ} (hag : 1 ≤ ag) : n75_SF ag 3 (-1) ≤ -0.446 := by
  unfold n75_SF
  have : sSup ((fun p : ℝ × ℝ ↦ -(((3 : ℤ) : ℝ) * p.1 ^ 2 / 2) - ((-1 : ℤ) : ℝ) * p.1 * p.2 -
      ag * p.2 ^ 2 / 2 - n57c_A p.2 + n75_R p.1 (n75_Θ0 3)) '' (Ici 0 ×ˢ Ici 0)) ≤
      -0.447 - n75_κ0 3 := by
    refine csSup_le ⟨_, ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
    have := n75_s_SF3_pt (Or.inr ⟨rfl, hag⟩) hU hV
    simp only; linarith
  linarith

/-- **v179 Lemma P173.** The monotonicity part (`n75_lemmaP173`: `∂R/∂U`, `R(·; Θ)` increasing
for `cos Θ ≥ 1/2` and decreasing for `cos Θ ≤ 0`, `R(0; Θ)`, `R → π²/6`, `W(1) = −π²/4`) and the
inequalities: (a) `W(3) ≤ −0.447`; `S_HH ≤ −0.940` for `(1, ±1, 3)` and `(3, ±1, 1)`,
`S_HH ≤ −0.451`, `−0.523`, `−0.142` for `(3, −1, 3)`, `(3, 1, 3)`, `(3, 2, 3)`; so `S° < 0` for
the seven forms; (b) the `S` of v178 for `α = 3`: `S ≤ 0.359` for `b = −1`, `S ≤ 0.171` for
`b = 1, 2`, and `0.359 < π²/15`.

Scope: `S_HH` is `n75_p_SHH`, `S°` is `n75_p_Sdeg` (a maximum of suprema), `W` is `n75_Walpha`,
the bound `S ≤ s` of v178 is `n75_m_Shyp 3 b s` (pointwise). Hypotheses that differ: none; the
grid computation of the text is replaced by closed-form bounds for `R(U; π/5)`, `R(U; π)` and
the tangent bound `A(V) ≤ kV + Li₂(e^{−k})` (`k = 0.81`, `0.96`). Not formalised: nothing.
[formalises: v179 Lemma P173] -/
theorem n75_s_lemmaP173 :
    ((∀ U Θ : ℝ, 0 < U →
      HasDerivAt (fun U : ℝ ↦ n75_R U Θ) (-Real.log ‖1 - Complex.exp (-(U : ℂ) - Θ * Complex.I)‖)
        U) ∧
    (∀ Θ : ℝ, 1 / 2 ≤ Real.cos Θ → MonotoneOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0)) ∧
    (∀ Θ : ℝ, Real.cos Θ ≤ 0 → AntitoneOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0)) ∧
    (∀ Θ : ℝ, 0 ≤ Θ → Θ ≤ 2 * π → n75_R 0 Θ = π * Θ / 2 - Θ ^ 2 / 4) ∧
    (∀ Θ : ℝ, Filter.Tendsto (fun U : ℝ ↦ n75_R U Θ) Filter.atTop (nhds (π ^ 2 / 6))) ∧
    n75_Walpha 1 = -(π ^ 2 / 4)) ∧
    n75_Walpha 3 ≤ -0.447 ∧
    (n75_p_SHH 1 1 3 ≤ -0.940 ∧ n75_p_SHH 1 (-1) 3 ≤ -0.940 ∧ n75_p_SHH 3 1 1 ≤ -0.940 ∧
      n75_p_SHH 3 (-1) 1 ≤ -0.940) ∧
    n75_p_SHH 3 (-1) 3 ≤ -0.451 ∧ n75_p_SHH 3 1 3 ≤ -0.523 ∧ n75_p_SHH 3 2 3 ≤ -0.142 ∧
    (∀ α b γ : ℤ, (α, b, γ) ∈ n75_p_forms7 → n75_p_Sdeg α b γ < 0) ∧
    n75_m_Shyp 3 (-1) 0.359 ∧ n75_m_Shyp 3 1 0.171 ∧ n75_m_Shyp 3 2 0.171 ∧
    (0.359 : ℝ) < π ^ 2 / 15 :=
  ⟨n75_lemmaP173, n75_s_W3,
    ⟨n75_s_SHH13 (Or.inl rfl), n75_s_SHH13 (Or.inr rfl), n75_s_SHH31 (Or.inl rfl),
      n75_s_SHH31 (Or.inr rfl)⟩,
    n75_s_SHH33m, n75_s_SHH33p, n75_s_SHH33two, fun _ _ _ h ↦ n75_s_Sdeg_neg h,
    n75_s_S178m, n75_s_S178p (Or.inl rfl), n75_s_S178p (Or.inr rfl), n75_s_pi215⟩

/-- **v180 Lemma P175.** (a) If `b ≥ 0` (and `a_g, α ≥ 0`): `S_F = W(α)`; (b) if `α = 1` and
`a_g ≥ b²`: `S_F ≤ −π²/4`; (c) if `α = 3`, `b = −1` and `a_g ≥ 1` (the text: `a_g = 1, 2, 3`):
`S_F ≤ −0.446`; (d) `S_F < 0` in the pointwise form `n75_SFneg` for the twelve forms
`(a_g, b, α)` of case A of the census.

Scope: `S_F` and `W(α)` as suprema (`n75_SF`, `n75_Walpha`). Hypotheses that differ: (a) needs
`a_g, α ≥ 0` (true in the census); (c) holds for all `a_g ≥ 1`. Not formalised: that these are
the forms of the census (the list `n75_s_formsA` is taken from `truncating.py`, part 1).
[formalises: v180 Lemma P175] -/
theorem n75_s_lemmaP175 :
    (∀ ag α b : ℤ, 0 ≤ b → 0 ≤ ag → 0 ≤ α → n75_SF ag α b = n75_Walpha α) ∧
    (∀ ag b : ℤ, b ^ 2 ≤ ag → n75_SF ag 1 b ≤ -(π ^ 2 / 4)) ∧
    (∀ ag : ℤ, 1 ≤ ag → n75_SF ag 3 (-1) ≤ -0.446) ∧
    (∀ ag b α : ℤ, (ag, b, α) ∈ n75_s_formsA → n75_SFneg ag α b) :=
  ⟨n75_lemmaP175.1, fun ag b h ↦ (n75_lemmaP175.2 ag b h).1, fun _ h ↦ n75_s_SF3m h,
    fun _ _ _ h ↦ n75_s_formsA_SFneg h⟩

end MockTheta.N75
