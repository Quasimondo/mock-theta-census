module

public import MockTheta.N74BT170g
public import MockTheta.N74BT169a
public import MockTheta.N55CT163
import Mathlib.Tactic

/-!
# v181 Theorem 189, part 1: the maximiser of `H_odd` with two factors `(−q)`

`H_odd(U, V) = −Q(U, V) + B(U) + B(V)` (`n75_j_H`), `B(u) = Li₂(−e^{−u}) + π²/12`, `Q` positive
definite; `H_odd` is `H` of Lemma P167 of v174 at odd order with `ε₁ = ε₂ = −1` (`n75_j_H_eq`).
`B` is concave (`B′ = log(1 + e^{−u})` decreasing), so a maximiser `(U*, V*)` on the closed
quadrant exists and `H_odd(U, V) ≤ H_odd(U*, V*) − Q(U − U*, V − V*)` there (`n75_j_pstar_spec`),
hence it is unique (`n75_j_pstar_unique`); for `b ≤ 0` it is in the interior (`n75_j_pstar_pos`),
and in the interior `aU* + bV* = g(U*)`, `bU* + cV* = g(V*)` (`n75_j_pstar_stat`). For the form
`(2, −1, 2)`: `U* = V* = log φ` and `μ = π²/30` (`n75_j_gold`).
-/

@[expose] public section

open Finset Real Set Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N74

/-- `H_odd(U, V) = −Q(U, V) + B(U) + B(V)`. -/
def n75_j_H (a b c : ℤ) (U V : ℝ) : ℝ := -n74_b_Q a b c U V + n74_b_B U + n74_b_B V

lemma n75_j_H_eq {N : ℕ} (hN : Odd N) (a b c : ℤ) (U V : ℝ) :
    n74_b_H N a b c (-1) (-1) U V = n75_j_H a b c U V := by
  have hn : ¬ Even N := Nat.not_even_iff_odd.2 hN
  simp [n74_b_H, n74_b_w, hn, n75_j_H]

lemma n75_j_H_swap (a b c : ℤ) (U V : ℝ) : n75_j_H a b c U V = n75_j_H c b a V U := by
  unfold n75_j_H n74_b_Q; ring

lemma n75_j_B_cont : Continuous n74_b_B :=
  continuous_iff_continuousAt.2 fun x ↦ (n74_b_hasDerivAt_B x).continuousAt

lemma n75_j_H_cont (a b c : ℤ) : Continuous (fun p : ℝ × ℝ ↦ n75_j_H a b c p.1 p.2) := by
  unfold n75_j_H n74_b_Q
  exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
    -(((a : ℝ) * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) / 2)).add
    (n75_j_B_cont.comp continuous_fst)).add (n75_j_B_cont.comp continuous_snd)

/-- `g(u) = log(1 + e^{−u})` is antitone. -/
lemma n75_j_g_anti {x y : ℝ} (h : x ≤ y) :
    Real.log (1 + Real.exp (-y)) ≤ Real.log (1 + Real.exp (-x)) :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 (neg_le_neg h)])

lemma n75_j_B_concave : ConcaveOn ℝ univ n74_b_B := by
  refine AntitoneOn.concaveOn_of_deriv convex_univ n75_j_B_cont.continuousOn ?_ ?_
  · rw [interior_univ]
    exact fun x _ ↦ (n74_b_hasDerivAt_B x).differentiableAt.differentiableWithinAt
  · rw [interior_univ]
    intro x _ y _ hxy
    rw [(n74_b_hasDerivAt_B x).deriv, (n74_b_hasDerivAt_B y).deriv]
    exact n75_j_g_anti hxy

/-- The tangent line: `B(U) ≤ B(u₀) + g(u₀)(U − u₀)`. -/
lemma n75_j_B_tangent (u₀ U : ℝ) :
    n74_b_B U ≤ n74_b_B u₀ + Real.log (1 + Real.exp (-u₀)) * (U - u₀) := by
  rcases lt_trichotomy U u₀ with h | h | h
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope n74_b_B
      (fun x ↦ Real.log (1 + Real.exp (-x))) h n75_j_B_cont.continuousOn
      (fun x _ ↦ n74_b_hasDerivAt_B x)
    have hg := n75_j_g_anti hξ.2.le
    rw [eq_div_iff (by linarith)] at he
    nlinarith
  · subst h; simp
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope n74_b_B
      (fun x ↦ Real.log (1 + Real.exp (-x))) h n75_j_B_cont.continuousOn
      (fun x _ ↦ n74_b_hasDerivAt_B x)
    have hg := n75_j_g_anti hξ.1.le
    rw [eq_div_iff (by linarith)] at he
    nlinarith

/-- The quadratic bound below a maximiser on the quadrant. -/
lemma n75_j_H_quad {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) {U₀ V₀ : ℝ}
    (hU₀ : 0 ≤ U₀) (hV₀ : 0 ≤ V₀)
    (hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n75_j_H a b c U V ≤ n75_j_H a b c U₀ V₀)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n75_j_H a b c U V ≤ n75_j_H a b c U₀ V₀ - n74_b_Q a b c (U - U₀) (V - V₀) := by
  set Qh := n74_b_Q a b c (U - U₀) (V - V₀)
  have hQh : 0 ≤ Qh := n74_b_Q_nonneg ha hc hb _ _
  set D := n74_b_Q a b c U V - n74_b_Q a b c U₀ V₀ - Qh with hD
  set Y := n74_b_B U + n74_b_B V - n74_b_B U₀ - n74_b_B V₀ - D with hY
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → Y ≤ s * Qh := by
    intro s hs hs1
    have hQs : n74_b_Q a b c (U₀ + s * (U - U₀)) (V₀ + s * (V - V₀)) =
        n74_b_Q a b c U₀ V₀ + s * D + s ^ 2 * Qh := by
      simp only [hD, Qh, n74_b_Q]; ring
    have cU := n75_j_B_concave.2 (mem_univ U₀) (mem_univ U) (by linarith : 0 ≤ 1 - s) hs.le
      (by ring)
    have cV := n75_j_B_concave.2 (mem_univ V₀) (mem_univ V) (by linarith : 0 ≤ 1 - s) hs.le
      (by ring)
    simp only [smul_eq_mul] at cU cV
    have eU : (1 - s) * U₀ + s * U = U₀ + s * (U - U₀) := by ring
    have eV : (1 - s) * V₀ + s * V = V₀ + s * (V - V₀) := by ring
    rw [eU] at cU; rw [eV] at cV
    have hm := hmax (U₀ + s * (U - U₀)) (V₀ + s * (V - V₀)) (by nlinarith) (by nlinarith)
    unfold n75_j_H at hm
    rw [hQs] at hm
    have : s * Y ≤ s * (s * Qh) := by
      simp only [hY]; nlinarith
    exact le_of_mul_le_mul_left this hs
  have hY0 : Y ≤ 0 := by
    by_contra h
    push_neg at h
    set s := min 1 (Y / (Qh + 1))
    have hs : 0 < s := lt_min one_pos (by positivity)
    have h1 := key s hs (min_le_left _ _)
    have h2 : s ≤ Y / (Qh + 1) := min_le_right _ _
    have h3 : s * Qh ≤ Y / (Qh + 1) * Qh := mul_le_mul_of_nonneg_right h2 hQh
    have h4 : Y / (Qh + 1) * Qh < Y := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  unfold n75_j_H
  simp only [hY, hD] at hY0
  linarith

/-- Existence of a maximiser of `H_odd` on the closed quadrant. -/
lemma n75_j_exists_max {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    ∃ U₀ V₀ : ℝ, 0 ≤ U₀ ∧ 0 ≤ V₀ ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      n75_j_H a b c U V ≤ n75_j_H a b c U₀ V₀ - n74_b_Q a b c (U - U₀) (V - V₀) := by
  have hl := n74_b_lam_pos ha hc hb
  have hc0 : 0 < n74_b_c0 a b c := by
    unfold n74_b_c0; have := Real.pi_pos; positivity
  set R := n74_b_c0 a b c / n74_b_lam a b c + 1
  have hR : 0 < R := by positivity
  have hHle : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n75_j_H a b c U V ≤
      n74_b_c0 a b c - n74_b_lam a b c * (U ^ 2 + V ^ 2) := by
    intro U V hU hV
    have := n74_b_H_le (N := 1) ha hc hb (Or.inr rfl) (Or.inr rfl) hU hV
    rwa [n75_j_H_eq odd_one] at this
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.2 hR.le, left_mem_Icc.2 hR.le⟩⟩ (n75_j_H_cont a b c).continuousOn
  have hmax' := isMaxOn_iff.1 hmax
  have h00 : n75_j_H a b c 0 0 ≤ n75_j_H a b c p.1 p.2 :=
    hmax' (0, 0) (Set.mk_mem_prod (left_mem_Icc.2 hR.le) (left_mem_Icc.2 hR.le))
  have e00 : n75_j_H a b c 0 0 = 0 := by simp [n75_j_H, n74_b_Q, n74_b_B_zero]
  have hall : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n75_j_H a b c U V ≤ n75_j_H a b c p.1 p.2 := by
    intro U V hU hV
    by_cases hin : U ≤ R ∧ V ≤ R
    · exact hmax' (U, V) (Set.mk_mem_prod ⟨hU, hin.1⟩ ⟨hV, hin.2⟩)
    · have h1R : 1 ≤ R := by
        have : 0 ≤ n74_b_c0 a b c / n74_b_lam a b c := by positivity
        linarith
      have hbig : R ≤ U ^ 2 + V ^ 2 := by
        have hRR : R ≤ R ^ 2 := by nlinarith
        rcases not_and_or.1 hin with h | h
        · push_neg at h
          have : R ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hR.le h.le 2
          nlinarith [sq_nonneg V]
        · push_neg at h
          have : R ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hR.le h.le 2
          nlinarith [sq_nonneg U]
      have h1 := hHle U V hU hV
      have h2 : n74_b_c0 a b c < n74_b_lam a b c * R := by
        have : n74_b_lam a b c * (n74_b_c0 a b c / n74_b_lam a b c) = n74_b_c0 a b c := by
          field_simp
        have : n74_b_lam a b c * R = n74_b_c0 a b c + n74_b_lam a b c := by
          simp only [R]; rw [mul_add, this, mul_one]
        linarith
      have h3 : n74_b_lam a b c * R ≤ n74_b_lam a b c * (U ^ 2 + V ^ 2) :=
        mul_le_mul_of_nonneg_left hbig hl.le
      linarith
  exact ⟨p.1, p.2, hp.1.1, hp.2.1, fun U V hU hV ↦
    n75_j_H_quad ha hc hb hp.1.1 hp.2.1 hall hU hV⟩

/-- The maximiser `(U*, V*)` of `H_odd` on the closed quadrant (`(1, 1)` outside the
hypotheses). -/
def n75_j_pstar (a b c : ℤ) : ℝ × ℝ :=
  if h : 0 < a ∧ 0 < c ∧ b ^ 2 < a * c then
    (Classical.choose (n75_j_exists_max h.1 h.2.1 h.2.2),
      Classical.choose (Classical.choose_spec (n75_j_exists_max h.1 h.2.1 h.2.2)))
  else (1, 1)

lemma n75_j_pstar_spec {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    0 ≤ (n75_j_pstar a b c).1 ∧ 0 ≤ (n75_j_pstar a b c).2 ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      n75_j_H a b c U V ≤ n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 -
        n74_b_Q a b c (U - (n75_j_pstar a b c).1) (V - (n75_j_pstar a b c).2) := by
  have h : 0 < a ∧ 0 < c ∧ b ^ 2 < a * c := ⟨ha, hc, hb⟩
  simp only [n75_j_pstar, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (n75_j_exists_max h.1 h.2.1 h.2.2))

/-- `H_odd ≤ μ` on the quadrant. -/
lemma n75_j_H_le_mu {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n75_j_H a b c U V ≤ n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 := by
  have h := (n75_j_pstar_spec ha hc hb).2.2 U V hU hV
  have := n74_b_Q_nonneg ha hc hb (U - (n75_j_pstar a b c).1) (V - (n75_j_pstar a b c).2)
  linarith

/-- The maximiser is unique. -/
lemma n75_j_pstar_unique {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hm : n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 ≤ n75_j_H a b c U V) :
    (U, V) = n75_j_pstar a b c := by
  have h := (n75_j_pstar_spec ha hc hb).2.2 U V hU hV
  have hQ := n74_b_Q_ge_lam (b := b) ha hc (U - (n75_j_pstar a b c).1)
    (V - (n75_j_pstar a b c).2)
  have hl := n74_b_lam_pos ha hc hb
  have h0 : (U - (n75_j_pstar a b c).1) ^ 2 + (V - (n75_j_pstar a b c).2) ^ 2 ≤ 0 := by
    by_contra hc'
    push_neg at hc'
    nlinarith
  have h1 : (U - (n75_j_pstar a b c).1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (U - (n75_j_pstar a b c).1), sq_nonneg (V - (n75_j_pstar a b c).2)]
  have h2 : (V - (n75_j_pstar a b c).2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (U - (n75_j_pstar a b c).1), sq_nonneg (V - (n75_j_pstar a b c).2)]
  have e1 : U = (n75_j_pstar a b c).1 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h1]
  have e2 : V = (n75_j_pstar a b c).2 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2]
  exact Prod.ext e1 e2

/-- `max H_odd = H_odd(U*, V*)`. -/
lemma n75_j_Hmax_eq {N : ℕ} (hN : Odd N) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) :
    n74_b_Hmax N a b c (-1) (-1) =
      n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 := by
  obtain ⟨h1, h2, -⟩ := n75_j_pstar_spec ha hc hb
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨0, le_rfl, 0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨U, hU, V, hV, rfl⟩
    rw [n75_j_H_eq hN]
    exact n75_j_H_le_mu ha hc hb hU hV
  · rw [← n75_j_H_eq hN]
    exact n74_b_H_le_Hmax ha hc hb (Or.inr rfl) (Or.inr rfl) h1 h2

/-- A maximiser on the quadrant has `U* > 0` when `b ≤ 0`. -/
lemma n75_j_max_pos {a b c : ℤ} (ha : 0 < a) (hb0 : b ≤ 0) {U₀ V₀ : ℝ} (hU₀ : 0 ≤ U₀)
    (hV₀ : 0 ≤ V₀) (hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n75_j_H a b c U V ≤ n75_j_H a b c U₀ V₀) :
    0 < U₀ := by
  rcases hU₀.eq_or_lt with h | h
  swap; · exact h
  subst h
  exfalso
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
  set s : ℝ := 1 / (1 + 2 * a) with hs
  have hs0 : 0 < s := by positivity
  have hm := hmax s V₀ hs0.le hV₀
  have hB := n74_b_B_ge2 hs0.le
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  unfold n75_j_H n74_b_Q at hm
  rw [n74_b_B_zero] at hm
  have hsa : s * (1 / 4 + a / 2) = 1 / 4 := by rw [hs]; field_simp; ring
  have : 0 ≤ -(b : ℝ) * s * V₀ := by
    have := mul_nonneg (mul_nonneg (neg_nonneg.2 hb') hs0.le) hV₀; linarith
  nlinarith

/-- For `b ≤ 0` the maximiser is in the interior. -/
lemma n75_j_pstar_pos {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (hb0 : b ≤ 0) :
    0 < (n75_j_pstar a b c).1 ∧ 0 < (n75_j_pstar a b c).2 := by
  obtain ⟨h1, h2, -⟩ := n75_j_pstar_spec ha hc hb
  refine ⟨n75_j_max_pos ha hb0 h1 h2 fun U V hU hV ↦ n75_j_H_le_mu ha hc hb hU hV, ?_⟩
  refine n75_j_max_pos (b := b) (c := a) hc hb0 h2 h1 fun V U hV hU ↦ ?_
  rw [n75_j_H_swap c b a V U, n75_j_H_swap c b a]
  exact n75_j_H_le_mu ha hc hb hU hV

/-- At an interior maximiser: `aU* + bV* = log(1 + e^{−U*})`. -/
lemma n75_j_stat1 {a b c : ℤ} {U₀ V₀ : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 ≤ V₀)
    (hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n75_j_H a b c U V ≤ n75_j_H a b c U₀ V₀) :
    a * U₀ + b * V₀ = Real.log (1 + Real.exp (-U₀)) := by
  have hd : HasDerivAt (fun U ↦ n75_j_H a b c U V₀)
      (-(a * U₀ + b * V₀) + Real.log (1 + Real.exp (-U₀))) U₀ := by
    unfold n75_j_H n74_b_Q
    have h1 : HasDerivAt (fun U : ℝ ↦ -(((a : ℝ) * U ^ 2 + 2 * b * U * V₀ + c * V₀ ^ 2) / 2))
        (-(a * U₀ + b * V₀)) U₀ := by
      have := (((hasDerivAt_pow 2 U₀).const_mul (a : ℝ)).add
        (((hasDerivAt_id U₀).const_mul (2 * b : ℝ)).mul_const V₀)).add_const
        ((c : ℝ) * V₀ ^ 2)
      convert (this.div_const 2).neg using 1
      · ext U; simp
      · simp; ring
    exact (h1.add (n74_b_hasDerivAt_B U₀)).add_const _
  have hloc : IsLocalMax (fun U ↦ n75_j_H a b c U V₀) U₀ := by
    filter_upwards [Ioi_mem_nhds hU₀] with U hU
    exact hmax U V₀ (le_of_lt hU) hV₀
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- The stationarity equations at an interior maximiser. -/
lemma n75_j_pstar_stat {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (hU : 0 < (n75_j_pstar a b c).1) (hV : 0 < (n75_j_pstar a b c).2) :
    a * (n75_j_pstar a b c).1 + b * (n75_j_pstar a b c).2 =
        Real.log (1 + Real.exp (-(n75_j_pstar a b c).1)) ∧
      b * (n75_j_pstar a b c).1 + c * (n75_j_pstar a b c).2 =
        Real.log (1 + Real.exp (-(n75_j_pstar a b c).2)) := by
  refine ⟨n75_j_stat1 hU hV.le fun U V hU' hV' ↦ n75_j_H_le_mu ha hc hb hU' hV', ?_⟩
  have := n75_j_stat1 (a := c) (b := b) (c := a) hV hU.le fun V U hV' hU' ↦ by
    rw [n75_j_H_swap c b a V U, n75_j_H_swap c b a]
    exact n75_j_H_le_mu ha hc hb hU' hV'
  linarith

/-- `x₁ = e^{−U*/N}`. -/
def n75_j_x1 (N : ℕ) (a b c : ℤ) : ℝ := Real.exp (-((n75_j_pstar a b c).1 / N))

/-- `x₂ = e^{−V*/N}`. -/
def n75_j_x2 (N : ℕ) (a b c : ℤ) : ℝ := Real.exp (-((n75_j_pstar a b c).2 / N))

lemma n75_j_exp_zpow (x : ℝ) (n : ℤ) : Real.exp x ^ n = Real.exp (n * x) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, ← Real.exp_nat_mul]; push_cast; ring_nf
  · rw [zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf

/-- The equations `x₁^{aN}x₂^{bN}(1 + x₁^N) = 1`, `x₁^{bN}x₂^{cN}(1 + x₂^N) = 1`. -/
lemma n75_j_x_eqs {N : ℕ} (hN : 0 < N) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) (hU : 0 < (n75_j_pstar a b c).1) (hV : 0 < (n75_j_pstar a b c).2) :
    n75_j_x1 N a b c ^ (a * N) * n75_j_x2 N a b c ^ (b * N) * (1 + n75_j_x1 N a b c ^ N) = 1 ∧
      n75_j_x1 N a b c ^ (b * N) * n75_j_x2 N a b c ^ (c * N) *
        (1 + n75_j_x2 N a b c ^ N) = 1 := by
  obtain ⟨h1, h2⟩ := n75_j_pstar_stat ha hc hb hU hV
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hxN : ∀ X : ℝ, Real.exp (-(X / N)) ^ N = Real.exp (-X) := by
    intro X; rw [← Real.exp_nat_mul]; congr 1; field_simp
  unfold n75_j_x1 n75_j_x2
  rw [n75_j_exp_zpow, n75_j_exp_zpow, n75_j_exp_zpow, n75_j_exp_zpow, hxN, hxN,
    ← Real.exp_add, ← Real.exp_add]
  have e1 : ((a * N : ℤ) : ℝ) * -((n75_j_pstar a b c).1 / N) +
      ((b * N : ℤ) : ℝ) * -((n75_j_pstar a b c).2 / N) =
      -Real.log (1 + Real.exp (-(n75_j_pstar a b c).1)) := by
    rw [← h1]; push_cast; field_simp; ring
  have e2 : ((b * N : ℤ) : ℝ) * -((n75_j_pstar a b c).1 / N) +
      ((c * N : ℤ) : ℝ) * -((n75_j_pstar a b c).2 / N) =
      -Real.log (1 + Real.exp (-(n75_j_pstar a b c).2)) := by
    rw [← h2]; push_cast; field_simp; ring
  rw [e1, e2, Real.exp_neg (Real.log _), Real.exp_neg (Real.log _),
    Real.exp_log (by positivity), Real.exp_log (by positivity)]
  constructor <;> field_simp

/-! ### The form `(2, −1, 2)` -/

lemma n75_j_log_gold : Real.log (1 + Real.exp (-Real.log goldenRatio)) =
    Real.log goldenRatio := by
  rw [Real.exp_neg, Real.exp_log goldenRatio_pos]
  congr 1
  have h : goldenRatio * (goldenRatio - 1) = 1 := by nlinarith [goldenRatio_sq]
  rw [inv_eq_of_mul_eq_one_right h]
  ring

/-- For `(a, b, c) = (2, −1, 2)`: `U* = V* = log φ` and `μ = H_odd(U*, V*) = π²/30`. -/
lemma n75_j_gold : n75_j_pstar 2 (-1) 2 = (Real.log goldenRatio, Real.log goldenRatio) ∧
    n75_j_H 2 (-1) 2 (Real.log goldenRatio) (Real.log goldenRatio) = π ^ 2 / 30 := by
  set u₀ := Real.log goldenRatio with hu₀
  have hu₀0 : 0 < u₀ := Real.log_pos one_lt_goldenRatio
  have hmax : ∀ U V : ℝ, n75_j_H 2 (-1) 2 U V ≤ n75_j_H 2 (-1) 2 u₀ u₀ := by
    intro U V
    have t1 := n75_j_B_tangent u₀ U
    have t2 := n75_j_B_tangent u₀ V
    rw [n75_j_log_gold, ← hu₀] at t1 t2
    unfold n75_j_H n74_b_Q
    push_cast
    nlinarith [sq_nonneg (U - u₀), sq_nonneg (V - u₀), sq_nonneg (U - V)]
  have hval : n75_j_H 2 (-1) 2 u₀ u₀ = π ^ 2 / 30 := by
    unfold n75_j_H n74_b_Q
    rw [n74_b_B_eq hu₀0.le, Real.exp_neg, hu₀, Real.exp_log goldenRatio_pos,
      n55c_Li2R_neg_inv_gold]
    push_cast
    ring
  have hb : (-1 : ℤ) ^ 2 < 2 * 2 := by norm_num
  refine ⟨(n75_j_pstar_unique (by norm_num) (by norm_num) hb hu₀0.le hu₀0.le
    (hmax _ _)).symm, hval⟩

end MockTheta.N75
