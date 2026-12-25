module

public import MockTheta.N74BT168
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 1: the maximiser of `H_even` with two factors `1/(−q)`

`H_even(U, V) = −Q(U, V) + A(U) + A(V)`, `A(u) = π²/6 − Li₂(e^{−u})`, `Q` positive definite.
`A` is concave on `[0, ∞)` with `A′(u) = −log(1 − e^{−u}) → +∞` for `u → 0`. So `H_even` has a
maximiser `(U*, V*)` on the closed quadrant (it tends to `−∞`), it lies in the interior, and
`H_even(U, V) ≤ H_even(U*, V*) − Q(U − U*, V − V*)` on the quadrant (concavity of `A`, by moving
from the maximiser towards `(U, V)`).
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159

/-- `H_even` with two factors `1/(−q)`: `−Q(U, V) + A(U) + A(V)`. -/
def n74_b_He (a b c : ℤ) (U V : ℝ) : ℝ := -n74_b_Q a b c U V + n57c_A U + n57c_A V

lemma n74_b_H_even_eq {N : ℕ} (hev : Even N) (a b c : ℤ) (U V : ℝ) :
    n74_b_H N a b c 1 1 U V = n74_b_He a b c U V := by
  simp [n74_b_H, n74_b_w, hev, n74_b_He]

lemma n74_b_He_swap (a b c : ℤ) (U V : ℝ) : n74_b_He a b c U V = n74_b_He c b a V U := by
  unfold n74_b_He n74_b_Q; ring

/-- `g(u) = −log(1 − e^{−u})`, the derivative of `A`. -/
def n74_b_gA (u : ℝ) : ℝ := -Real.log (1 - Real.exp (-u))

lemma n74_b_hasDerivAt_A {u : ℝ} (hu : 0 < u) : HasDerivAt n57c_A (n74_b_gA u) u := by
  have := (n57c_hasDerivAt_LiM hu).const_sub (Real.pi ^ 2 / 6)
  exact this

lemma n74_b_A_contOn : ContinuousOn n57c_A (Ici 0) := by
  have hc : ContinuousOn (fun Y : ℝ ↦ Li2R (Real.exp (-Y))) (Ici 0) := by
    refine continuousOn_Li2R.comp (by fun_prop) fun Y hY ↦ ?_
    exact ⟨by linarith [Real.exp_pos (-Y)], Real.exp_le_one_iff.2 (by simp at hY; linarith)⟩
  exact continuousOn_const.sub hc

lemma n74_b_one_sub_exp_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) := by
  have := Real.exp_lt_one_iff.2 (show -u < 0 by linarith); linarith

lemma n74_b_gA_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : n74_b_gA v ≤ n74_b_gA u := by
  unfold n74_b_gA
  have h1 := n74_b_one_sub_exp_pos hu
  have h2 : 1 - Real.exp (-u) ≤ 1 - Real.exp (-v) := by
    have := Real.exp_le_exp.2 (show -v ≤ -u by linarith); linarith
  linarith [Real.log_le_log h1 h2]

lemma n74_b_gA_pos {u : ℝ} (hu : 0 < u) : 0 < n74_b_gA u := by
  unfold n74_b_gA
  have h1 := n74_b_one_sub_exp_pos hu
  have : Real.log (1 - Real.exp (-u)) < 0 :=
    Real.log_neg h1 (by linarith [Real.exp_pos (-u)])
  linarith

/-- `g(u) ≥ log(1/u)`, from `1 − e^{−u} ≤ u`. -/
lemma n74_b_gA_ge {u : ℝ} (hu : 0 < u) : -Real.log u ≤ n74_b_gA u := by
  unfold n74_b_gA
  have h1 := n74_b_one_sub_exp_pos hu
  have h2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  linarith [Real.log_le_log h1 h2]

lemma n74_b_A_mvt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ ξ, u < ξ ∧ ξ < v ∧ n57c_A v - n57c_A u = (v - u) * n74_b_gA ξ := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope n57c_A n74_b_gA huv
    (n74_b_A_contOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hu)))
    (fun x hx ↦ n74_b_hasDerivAt_A (hu.trans_lt hx.1))
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  rw [h]; field_simp [(sub_pos.2 huv).ne']

/-- `A(v) − A(u) ≤ (v − u)·g(u)` for `0 < u ≤ v`. -/
lemma n74_b_A_sub_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    n57c_A v - n57c_A u ≤ (v - u) * n74_b_gA u := by
  rcases huv.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨ξ, h1, h2, he⟩ := n74_b_A_mvt hu.le h
  rw [he]
  exact mul_le_mul_of_nonneg_left (n74_b_gA_anti hu h1.le) (by linarith)

/-- `A(v) − A(u) ≥ (v − u)·g(v)` for `0 ≤ u < v`. -/
lemma n74_b_A_sub_ge {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    (v - u) * n74_b_gA v ≤ n57c_A v - n57c_A u := by
  obtain ⟨ξ, h1, h2, he⟩ := n74_b_A_mvt hu huv
  rw [he]
  exact mul_le_mul_of_nonneg_left (n74_b_gA_anti (hu.trans_lt h1) h2.le) (by linarith)

lemma n74_b_A_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : n57c_A u ≤ n57c_A v := by
  rcases huv.eq_or_lt with h | h
  · rw [h]
  have := n74_b_A_sub_ge hu h
  have : 0 ≤ (v - u) * n74_b_gA v := mul_nonneg (by linarith) (n74_b_gA_pos (hu.trans_lt h)).le
  linarith

lemma n74_b_A_concave : ConcaveOn ℝ (Ici 0) n57c_A := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) n74_b_A_contOn ?_ ?_
  · rw [interior_Ici]
    exact fun x hx ↦ (n74_b_hasDerivAt_A hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(n74_b_hasDerivAt_A hx).deriv, (n74_b_hasDerivAt_A hy).deriv]
    exact n74_b_gA_anti hx hxy

/-- `Q(h) ≥ 2λ|h|²`. -/
lemma n74_b_Q_ge_lam {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (U V : ℝ) :
    2 * n74_b_lam a b c * (U ^ 2 + V ^ 2) ≤ n74_b_Q a b c U V := by
  have hQ := n74_b_Q_ge (b := b) ha hc U V
  have e : ((a * c - b ^ 2 : ℤ) : ℝ) / (a + c) * (U ^ 2 + V ^ 2) / 2 =
      2 * n74_b_lam a b c * (U ^ 2 + V ^ 2) := by unfold n74_b_lam; ring
  linarith

lemma n74_b_Q_nonneg {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (U V : ℝ) :
    0 ≤ n74_b_Q a b c U V := by
  have := n74_b_Q_ge_lam (b := b) ha hc U V
  have := n74_b_lam_pos ha hc hb
  have : 0 ≤ 2 * n74_b_lam a b c * (U ^ 2 + V ^ 2) := by positivity
  linarith

/-- The quadratic bound below a maximiser on the quadrant. -/
lemma n74_b_He_quad {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) {U₀ V₀ : ℝ}
    (hU₀ : 0 ≤ U₀) (hV₀ : 0 ≤ V₀)
    (hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He a b c U V ≤ n74_b_He a b c U₀ V₀)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n74_b_He a b c U V ≤ n74_b_He a b c U₀ V₀ - n74_b_Q a b c (U - U₀) (V - V₀) := by
  set Qh := n74_b_Q a b c (U - U₀) (V - V₀)
  have hQh : 0 ≤ Qh := n74_b_Q_nonneg ha hc hb _ _
  set D := n74_b_Q a b c U V - n74_b_Q a b c U₀ V₀ - Qh with hD
  set Y := n57c_A U + n57c_A V - n57c_A U₀ - n57c_A V₀ - D with hY
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → Y ≤ s * Qh := by
    intro s hs hs1
    have hQs : n74_b_Q a b c (U₀ + s * (U - U₀)) (V₀ + s * (V - V₀)) =
        n74_b_Q a b c U₀ V₀ + s * D + s ^ 2 * Qh := by
      simp only [hD, Qh, n74_b_Q]; ring
    have cU := n74_b_A_concave.2 (mem_Ici.2 hU₀) (mem_Ici.2 hU) (by linarith : 0 ≤ 1 - s) hs.le
      (by ring)
    have cV := n74_b_A_concave.2 (mem_Ici.2 hV₀) (mem_Ici.2 hV) (by linarith : 0 ≤ 1 - s) hs.le
      (by ring)
    simp only [smul_eq_mul] at cU cV
    have eU : (1 - s) * U₀ + s * U = U₀ + s * (U - U₀) := by ring
    have eV : (1 - s) * V₀ + s * V = V₀ + s * (V - V₀) := by ring
    rw [eU] at cU; rw [eV] at cV
    have hm := hmax (U₀ + s * (U - U₀)) (V₀ + s * (V - V₀)) (by nlinarith) (by nlinarith)
    unfold n74_b_He at hm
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
  unfold n74_b_He
  simp only [hY, hD] at hY0
  linarith

/-- A maximiser on the quadrant has `U* > 0`. -/
lemma n74_b_He_max_pos {a b c : ℤ} (ha : 0 < a) {U₀ V₀ : ℝ} (hU₀ : 0 ≤ U₀) (hV₀ : 0 ≤ V₀)
    (hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He a b c U V ≤ n74_b_He a b c U₀ V₀) :
    0 < U₀ := by
  rcases hU₀.eq_or_lt with h | h
  swap; · exact h
  subst h
  exfalso
  set K := (a : ℝ) / 2 + |(b : ℝ)| * V₀ + 1
  have hK : 0 ≤ K := by positivity
  set s := Real.exp (-K)
  have hs : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hg : K ≤ n74_b_gA s := by
    have := n74_b_gA_ge hs; rwa [Real.log_exp, neg_neg] at this
  have hA := n74_b_A_sub_ge le_rfl hs
  have hm := hmax s V₀ hs.le hV₀
  unfold n74_b_He n74_b_Q at hm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) * V₀ ≤ |(b : ℝ)| * V₀ := mul_le_mul_of_nonneg_right (le_abs_self _) hV₀
  have : s * ((a : ℝ) * s / 2 + b * V₀) < s * n74_b_gA s := by
    refine mul_lt_mul_of_pos_left ?_ hs
    have : (a : ℝ) * s / 2 ≤ a / 2 := by nlinarith
    have hKd : K = (a : ℝ) / 2 + |(b : ℝ)| * V₀ + 1 := rfl
    linarith
  have e1 : n57c_A s - n57c_A 0 - ((a : ℝ) * s ^ 2 + 2 * b * s * V₀) / 2 ≤ 0 := by
    have e2 : ((a : ℝ) * s ^ 2 + 2 * b * s * V₀ + c * V₀ ^ 2) / 2 =
        ((a : ℝ) * 0 ^ 2 + 2 * b * 0 * V₀ + c * V₀ ^ 2) / 2 +
          ((a : ℝ) * s ^ 2 + 2 * b * s * V₀) / 2 := by ring
    linarith
  have e3 : ((a : ℝ) * s ^ 2 + 2 * b * s * V₀) / 2 = s * ((a : ℝ) * s / 2 + b * V₀) := by ring
  linarith

/-- Existence of a maximiser of `H_even` on the closed quadrant. -/
lemma n74_b_He_exists_max {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    ∃ U₀ V₀ : ℝ, 0 ≤ U₀ ∧ 0 ≤ V₀ ∧
      ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He a b c U V ≤ n74_b_He a b c U₀ V₀ := by
  have hl := n74_b_lam_pos ha hc hb
  have hc0 : 0 < n74_b_c0 a b c := by
    unfold n74_b_c0; have := Real.pi_pos; positivity
  set R := n74_b_c0 a b c / n74_b_lam a b c + 1
  have hR : 0 < R := by positivity
  have hHle : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He a b c U V ≤
      n74_b_c0 a b c - n74_b_lam a b c * (U ^ 2 + V ^ 2) := by
    intro U V hU hV
    have := n74_b_H_le (N := 0) ha hc hb (Or.inl rfl) (Or.inl rfl) hU hV
    rwa [n74_b_H_even_eq (⟨0, rfl⟩ : Even 0)] at this
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ n74_b_He a b c p.1 p.2) (Icc 0 R ×ˢ Icc 0 R) := by
    unfold n74_b_He n74_b_Q
    refine ContinuousOn.add (ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_) ?_
    · exact n74_b_A_contOn.comp continuous_fst.continuousOn fun p hp ↦ hp.1.1
    · exact n74_b_A_contOn.comp continuous_snd.continuousOn fun p hp ↦ hp.2.1
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.2 hR.le, left_mem_Icc.2 hR.le⟩⟩ hcont
  refine ⟨p.1, p.2, hp.1.1, hp.2.1, fun U V hU hV ↦ ?_⟩
  have hmax' := isMaxOn_iff.1 hmax
  have h00 : n74_b_He a b c 0 0 ≤ n74_b_He a b c p.1 p.2 :=
    hmax' (0, 0) (Set.mk_mem_prod (left_mem_Icc.2 hR.le) (left_mem_Icc.2 hR.le))
  have e00 : n74_b_He a b c 0 0 = 0 := by
    have := n74_b_H_zero 0 a b c 1 1; rwa [n74_b_H_even_eq (⟨0, rfl⟩ : Even 0)] at this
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

/-- **The maximiser.** `H_even` has a maximiser `(U*, V*)` with `U*, V* > 0` and
`H_even(U, V) ≤ H_even(U*, V*) − Q(U − U*, V − V*)` on the closed quadrant. -/
theorem n74_b_He_max {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    ∃ U₀ V₀ : ℝ, 0 < U₀ ∧ 0 < V₀ ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      n74_b_He a b c U V ≤ n74_b_He a b c U₀ V₀ - n74_b_Q a b c (U - U₀) (V - V₀) := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hmax⟩ := n74_b_He_exists_max ha hc hb
  have hU := n74_b_He_max_pos ha hU₀ hV₀ hmax
  have hV : 0 < V₀ := by
    refine n74_b_He_max_pos (b := b) (c := a) hc hV₀ hU₀ fun V U hV hU ↦ ?_
    have := hmax U V hU hV
    rwa [n74_b_He_swap a b c U V, n74_b_He_swap a b c U₀ V₀] at this
  exact ⟨U₀, V₀, hU, hV, fun U V hU' hV' ↦ n74_b_He_quad ha hc hb hU₀ hV₀ hmax hU' hV'⟩

/-- The maximiser `(U*, V*)` (`(1, 1)` outside the hypotheses). -/
def n74_b_pstar (a b c : ℤ) : ℝ × ℝ :=
  if h : 0 < a ∧ 0 < c ∧ b ^ 2 < a * c then
    (Classical.choose (n74_b_He_max h.1 h.2.1 h.2.2),
      Classical.choose (Classical.choose_spec (n74_b_He_max h.1 h.2.1 h.2.2)))
  else (1, 1)

lemma n74_b_pstar_spec {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    0 < (n74_b_pstar a b c).1 ∧ 0 < (n74_b_pstar a b c).2 ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      n74_b_He a b c U V ≤ n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 -
        n74_b_Q a b c (U - (n74_b_pstar a b c).1) (V - (n74_b_pstar a b c).2) := by
  have h : 0 < a ∧ 0 < c ∧ b ^ 2 < a * c := ⟨ha, hc, hb⟩
  simp only [n74_b_pstar, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (n74_b_He_max h.1 h.2.1 h.2.2))

/-- `μ = H_even(U*, V*) = max H_even`. -/
lemma n74_b_Hmax_eq {N : ℕ} (hev : Even N) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) :
    n74_b_Hmax N a b c 1 1 = n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 := by
  obtain ⟨h1, h2, h3⟩ := n74_b_pstar_spec ha hc hb
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨0, le_rfl, 0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨U, hU, V, hV, rfl⟩
    rw [n74_b_H_even_eq hev]
    have := h3 U V hU hV
    have := n74_b_Q_nonneg ha hc hb (U - (n74_b_pstar a b c).1) (V - (n74_b_pstar a b c).2)
    linarith
  · rw [← n74_b_H_even_eq hev]
    exact n74_b_H_le_Hmax ha hc hb (Or.inl rfl) (Or.inl rfl) h1.le h2.le

end MockTheta.N74
