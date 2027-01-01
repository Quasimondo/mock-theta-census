module

public import MockTheta.N74KCell
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# The cell checks of v122 Lemma P103 over tables and trees

Tables of entries `(n, k, N, lo, hi)`: the ball computation of `MockTheta.N74KBall` at the point
`n/U` with parameters `k`, `N` gives an enclosure in `[lo, hi]/S` (`n74_k_ok1`, `n74_k_ok2`,
`n74_k_okI`); for `D` the check `n74_k_okD` instead certifies `−log(s·n/U) ≤ lo/S` and
`lo/S + s·n/(2U) ≤ hi/S`, which bounds `D` by `n74_k_D_le_log`. The lemmas `n74_k_ok1_spec` etc.
give the real statements.

`n74_k_chkL T1 T2 TD TI M A B H t` runs the cell bound of `n74_k_leafL_real` /
`n74_k_leafL0_real` over the quadtree `t` of cells with corner `(A, B)/U` and side `H/U`;
`n74_k_chkJ` runs that of `n74_k_leafJ_real` (and of the first cell) over a binary tree.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball
open scoped Real

noncomputable section

namespace MockTheta.N74

/-- An entry `(n, k, N, lo, hi)`. -/
abbrev n74_k_Ent := ℕ × ℕ × ℕ × ℤ × ℤ

/-- The bounds `(lo, hi)` of the first entry with point `n`. -/
def n74_k_look (L : List n74_k_Ent) (n : ℕ) : Option (ℤ × ℤ) :=
  (L.find? fun e ↦ e.1 == n).map fun e ↦ (e.2.2.2.1, e.2.2.2.2)

lemma n74_k_look_mem {L : List n74_k_Ent} {n : ℕ} {lo hi : ℤ}
    (h : n74_k_look L n = some (lo, hi)) : ∃ k N, (n, k, N, lo, hi) ∈ L := by
  unfold n74_k_look at h
  obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some he
  have hn := List.find?_some he
  simp only [beq_iff_eq] at hn
  obtain ⟨n', k, N, lo', hi'⟩ := e
  simp only [Prod.mk.injEq] at he2 hn
  obtain ⟨rfl, rfl⟩ := he2
  exact ⟨k, N, by rw [← hn]; exact hm⟩

/-- `x = n/U` as a real. -/
def n74_k_pt (n : ℕ) : ℝ := (n : ℝ) / n74_k_U

/-! ### Validity of the tables -/

/-- Every entry encloses `g₁`. -/
def n74_k_V1 (L : List n74_k_Ent) : Prop :=
  ∀ e ∈ L, (e.2.2.2.1 : ℝ) / S ≤ n74_k_g1 n74_k_z (n74_k_pt e.1) ∧
    n74_k_g1 n74_k_z (n74_k_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- Every entry encloses `g₂`. -/
def n74_k_V2 (L : List n74_k_Ent) : Prop :=
  ∀ e ∈ L, (e.2.2.2.1 : ℝ) / S ≤ n74_k_g2 n74_k_z (n74_k_pt e.1) ∧
    n74_k_g2 n74_k_z (n74_k_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- Every entry bounds `D` from above. -/
def n74_k_VD (L : List n74_k_Ent) : Prop :=
  ∀ e ∈ L, n74_k_D n74_k_s (n74_k_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- Every entry bounds `I` from above. -/
def n74_k_VI (L : List n74_k_Ent) : Prop :=
  ∀ e ∈ L, n74_k_I (n74_k_pt e.1) ≤ (e.2.2.2.2 : ℝ) / S

/-- The check of a `g₁` table. -/
def n74_k_ok1 (L : List n74_k_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.2.1) && n74_k_inB (n74_k_g1B e.1 e.2.1 e.2.2.1) e.2.2.2.1 e.2.2.2.2

/-- The check of a `g₂` table. -/
def n74_k_ok2 (L : List n74_k_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.2.1) && n74_k_inB (n74_k_g2B e.1 e.2.1 e.2.2.1) e.2.2.2.1 e.2.2.2.2

/-- The check of a `D` table: `−log(s·n/U) ≤ lo/S` (`n74_k_Lok`) and
`lo + (sR + 1)·n/(2U) ≤ hi`, so that `D(n/U) ≤ hi/S` by `n74_k_D_le_log`. -/
def n74_k_okD (L : List n74_k_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.1) && n74_k_Lok e.1 e.2.2.2.1 &&
    decide ((e.2.2.2.1 : ℚ) + ((n74_k_sR : ℚ) + 1) * e.1 / (2 * 20480) ≤ e.2.2.2.2)

/-- The check of an `I` table. -/
def n74_k_okI (L : List n74_k_Ent) : Bool :=
  L.all fun e ↦ decide (0 < e.2.1) && n74_k_inB (n74_k_IB e.1 e.2.1 e.2.2.1) e.2.2.2.1 e.2.2.2.2

lemma n74_k_ok1_spec {L : List n74_k_Ent} (h : n74_k_ok1 L = true) : n74_k_V1 L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact n74_k_g1B_spec this.1 this.2

lemma n74_k_ok2_spec {L : List n74_k_Ent} (h : n74_k_ok2 L = true) : n74_k_V2 L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact n74_k_g2B_spec this.1 this.2

/-- `D(u) ≤ −log(su) + su/2`, from `1 − e^{−x} ≥ x·e^{−x/2}` (`2 sinh(x/2) ≥ x`). -/
lemma n74_k_D_le_log {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    n74_k_D s u ≤ -Real.log (s * u) + s * u / 2 := by
  set x := s * u
  have hx : 0 < x := mul_pos hs hu
  have hsh := Real.self_le_sinh_iff.2 (by linarith : (0 : ℝ) ≤ x / 2)
  rw [Real.sinh_eq] at hsh
  have e1 : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < x * Real.exp (-(x / 2)) := mul_pos hx (Real.exp_pos _)
  have key : x * Real.exp (-(x / 2)) ≤ 1 - Real.exp (-x) := by
    have h2 : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by linarith
    have h3 : 0 < Real.exp (x / 2) := Real.exp_pos _
    have e2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(x / 2))).le]
  have hl := Real.log_le_log hpos key
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  unfold n74_k_D
  linarith

lemma n74_k_okD_spec {L : List n74_k_Ent} (h : n74_k_okD L = true) : n74_k_VD L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hn, hL⟩, hq⟩ := this
  have hS := S_pos
  have hU : (n74_k_U : ℝ) = 20480 := by norm_num [n74_k_U]
  have hu : 0 < n74_k_pt e.1 := div_pos (by exact_mod_cast hn) (by exact_mod_cast n74_k_U_pos)
  have h1 := n74_k_D_le_log n74_k_s_pos hu
  have h2 := n74_k_Lok_spec hn hL
  have h3 : n74_k_s * n74_k_pt e.1 / 2 ≤ ((n74_k_sR : ℝ) + 1) / S * n74_k_pt e.1 / 2 := by
    have := mul_le_mul_of_nonneg_right n74_k_s_bounds.2 hu.le
    linarith
  have h4 : ((e.2.2.2.1 : ℝ) + ((n74_k_sR : ℝ) + 1) * e.1 / (2 * 20480)) ≤ e.2.2.2.2 := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this
    exact this
  have h5 : (e.2.2.2.1 : ℝ) / S + ((n74_k_sR : ℝ) + 1) / S * n74_k_pt e.1 / 2 ≤
      (e.2.2.2.2 : ℝ) / S := by
    rw [n74_k_pt, hU]
    have : (e.2.2.2.1 : ℝ) / S + ((n74_k_sR : ℝ) + 1) / S * ((e.1 : ℝ) / 20480) / 2 =
        ((e.2.2.2.1 : ℝ) + ((n74_k_sR : ℝ) + 1) * e.1 / (2 * 20480)) / S := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h4 hS.le
  unfold n74_k_pt at h1 h2 h3 h5 ⊢
  linarith

lemma n74_k_okI_spec {L : List n74_k_Ent} (h : n74_k_okI L = true) : n74_k_VI L := by
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact n74_k_IB_spec this.1 this.2

lemma n74_k_V1_append {L L' : List n74_k_Ent} (h : n74_k_V1 L) (h' : n74_k_V1 L') :
    n74_k_V1 (L ++ L') := fun e he ↦ (List.mem_append.1 he).elim (h e) (h' e)

lemma n74_k_V2_append {L L' : List n74_k_Ent} (h : n74_k_V2 L) (h' : n74_k_V2 L') :
    n74_k_V2 (L ++ L') := fun e he ↦ (List.mem_append.1 he).elim (h e) (h' e)

lemma n74_k_VD_append {L L' : List n74_k_Ent} (h : n74_k_VD L) (h' : n74_k_VD L') :
    n74_k_VD (L ++ L') := fun e he ↦ (List.mem_append.1 he).elim (h e) (h' e)

lemma n74_k_VI_append {L L' : List n74_k_Ent} (h : n74_k_VI L) (h' : n74_k_VI L') :
    n74_k_VI (L ++ L') := fun e he ↦ (List.mem_append.1 he).elim (h e) (h' e)

lemma n74_k_V1_nil : n74_k_V1 [] := fun _ h ↦ absurd h List.not_mem_nil

lemma n74_k_V1_cons {e : n74_k_Ent} {L : List n74_k_Ent} (h : n74_k_V1 [e])
    (h' : n74_k_V1 L) : n74_k_V1 (e :: L) := fun x hx ↦
  (List.mem_cons.1 hx).elim (fun hx ↦ h x (hx ▸ List.mem_singleton_self e)) (h' x)

lemma n74_k_V2_nil : n74_k_V2 [] := fun _ h ↦ absurd h List.not_mem_nil

lemma n74_k_V2_cons {e : n74_k_Ent} {L : List n74_k_Ent} (h : n74_k_V2 [e])
    (h' : n74_k_V2 L) : n74_k_V2 (e :: L) := fun x hx ↦
  (List.mem_cons.1 hx).elim (fun hx ↦ h x (hx ▸ List.mem_singleton_self e)) (h' x)

lemma n74_k_VD_nil : n74_k_VD [] := fun _ h ↦ absurd h List.not_mem_nil

lemma n74_k_VD_cons {e : n74_k_Ent} {L : List n74_k_Ent} (h : n74_k_VD [e])
    (h' : n74_k_VD L) : n74_k_VD (e :: L) := fun x hx ↦
  (List.mem_cons.1 hx).elim (fun hx ↦ h x (hx ▸ List.mem_singleton_self e)) (h' x)

lemma n74_k_VI_nil : n74_k_VI [] := fun _ h ↦ absurd h List.not_mem_nil

lemma n74_k_VI_cons {e : n74_k_Ent} {L : List n74_k_Ent} (h : n74_k_VI [e])
    (h' : n74_k_VI L) : n74_k_VI (e :: L) := fun x hx ↦
  (List.mem_cons.1 hx).elim (fun hx ↦ h x (hx ▸ List.mem_singleton_self e)) (h' x)

/-! ### Rational arithmetic -/

/-- `S` in `ℚ`. -/
def n74_k_qS : ℚ := 18446744073709551616

/-- The lower bound `sR/S` of `s`. -/
def n74_k_sl : ℚ := 8249634742471189717 / n74_k_qS

/-- The upper bound `(sR + 1)/S` of `s`. -/
def n74_k_sh : ℚ := 8249634742471189718 / n74_k_qS

/-- `U` in `ℚ`. -/
def n74_k_qU : ℚ := 20480

lemma n74_k_qS_cast : ((n74_k_qS : ℚ) : ℝ) = (S : ℝ) := by
  simp [n74_k_qS, S]

lemma n74_k_qU_cast : ((n74_k_qU : ℚ) : ℝ) = (n74_k_U : ℝ) := by
  simp [n74_k_qU, n74_k_U]

lemma n74_k_sl_le : ((n74_k_sl : ℚ) : ℝ) ≤ n74_k_s := by
  have := n74_k_s_bounds.1
  simp only [n74_k_sl, n74_k_sR, S, n74_k_qS] at this ⊢
  push_cast at this ⊢; linarith

lemma n74_k_sh_ge : n74_k_s ≤ ((n74_k_sh : ℚ) : ℝ) := by
  have := n74_k_s_bounds.2
  simp only [n74_k_sh, n74_k_sR, S, n74_k_qS] at this ⊢
  push_cast at this ⊢; linarith

/-- `nhs` in `ℚ`. -/
def n74_k_nhsQ (X : ℚ) : ℚ := if 0 ≤ X then -(n74_k_sl / 2) * X else -(n74_k_sh / 2) * X

lemma n74_k_nhsQ_cast (X : ℚ) :
    ((n74_k_nhsQ X : ℚ) : ℝ) = n74_k_nhsR n74_k_sl n74_k_sh (X : ℝ) := by
  unfold n74_k_nhsQ n74_k_nhsR
  by_cases h : 0 ≤ X
  · have h' : (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
    simp only [h, h', ↓reduceIte]; push_cast; ring
  · have h' : ¬ (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
    simp only [h, h', ↓reduceIte]; push_cast; ring

/-- A value `v/S`. -/
def n74_k_v (v : ℤ) : ℚ := v / n74_k_qS

/-- A point `n/U`. -/
def n74_k_p (n : ℕ) : ℚ := n / n74_k_qU

lemma n74_k_v_cast (v : ℤ) : ((n74_k_v v : ℚ) : ℝ) = (v : ℝ) / S := by
  simp [n74_k_v, n74_k_qS_cast]

lemma n74_k_p_cast (n : ℕ) : ((n74_k_p n : ℚ) : ℝ) = n74_k_pt n := by
  simp [n74_k_p, n74_k_pt, n74_k_qU_cast]

/-! ### The cells of `Λ` -/

/-- The bound for the cell `[A, A + H] × [B, B + H]` (over `U`) is at most `M`. -/
def n74_k_leafL (T1 T2 TD TI : List n74_k_Ent) (M : ℚ) (A B H : ℕ) : Bool :=
  match n74_k_look T2 A, n74_k_look TD A with
  | some (_, g2), some (_, dA) =>
    decide (0 < A) &&
    (if B = 0 then
      match n74_k_look TI H with
      | some (_, iH) =>
        decide (-(n74_k_sl / 2) * n74_k_p A ^ 2 + n74_k_v g2 +
          n74_k_p H * max 0 (n74_k_nhsQ (2 * n74_k_p A - n74_k_p H) + n74_k_v dA) +
          n74_k_sh / 2 * n74_k_p A * n74_k_p H + n74_k_v iH ≤ M)
      | none => false
    else
      match n74_k_look T1 B, n74_k_look TD B with
      | some (_, g1), some (_, dB) =>
        decide (-(n74_k_sl / 2) * (n74_k_p A ^ 2 - n74_k_p A * n74_k_p B + n74_k_p B ^ 2 / 2) +
          n74_k_v g2 + n74_k_v g1 +
          n74_k_p H * max 0 (n74_k_nhsQ (2 * n74_k_p A - (n74_k_p B + n74_k_p H)) +
            n74_k_v dA) +
          n74_k_p H * max 0 (n74_k_nhsQ (n74_k_p B - n74_k_p A) + n74_k_v dB) ≤ M)
      | _, _ => false)
  | _, _ => false

lemma n74_k_pt_nonneg (n : ℕ) : 0 ≤ n74_k_pt n :=
  div_nonneg (Nat.cast_nonneg n) (by exact_mod_cast n74_k_U_pos.le)

lemma n74_k_pt_add (m n : ℕ) : n74_k_pt (m + n) = n74_k_pt m + n74_k_pt n := by
  simp [n74_k_pt, add_div]

lemma n74_k_pt_pos {n : ℕ} (h : 0 < n) : 0 < n74_k_pt n :=
  div_pos (by exact_mod_cast h) (by exact_mod_cast n74_k_U_pos)

theorem n74_k_leafL_spec {T1 T2 TD TI : List n74_k_Ent} (h1 : n74_k_V1 T1) (h2 : n74_k_V2 T2)
    (hD : n74_k_VD TD) (hI : n74_k_VI TI) {M : ℚ} {A B H : ℕ}
    (h : n74_k_leafL T1 T2 TD TI M A B H = true) {a b : ℝ} (ha1 : n74_k_pt A ≤ a)
    (ha2 : a ≤ n74_k_pt (A + H)) (hb1 : n74_k_pt B ≤ b) (hb2 : b ≤ n74_k_pt (B + H)) :
    n74_k_Lam a b ≤ M := by
  rw [n74_k_pt_add] at ha2 hb2
  unfold n74_k_leafL at h
  split at h
  · rename_i lo2 g2 loD dA e2 eD
    obtain ⟨k2, N2, m2⟩ := n74_k_look_mem e2
    obtain ⟨kD, ND, mD⟩ := n74_k_look_mem eD
    have hg2 := (h2 _ m2).2
    have hdA := hD _ mD
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hA, h⟩ := h
    have hA' := n74_k_pt_pos hA
    split_ifs at h with hB
    · split at h
      · rename_i loI iH eI
        obtain ⟨kI, NI, mI⟩ := n74_k_look_mem eI
        have hiH := hI _ mI
        simp only [decide_eq_true_eq] at h
        have hR := (Rat.cast_le (K := ℝ)).2 h
        push_cast [n74_k_nhsQ_cast, n74_k_v_cast, n74_k_p_cast] at hR
        subst hB
        simp only [Nat.cast_zero, n74_k_pt, zero_div] at hb1
        refine n74_k_leafL0_real n74_k_sl_le n74_k_sh_ge hA' (n74_k_pt_nonneg H) hg2 hdA hiH
          hR ha1 ha2 (by simpa using hb1) ?_
        simpa [n74_k_pt] using hb2
      · simp at h
    · split at h
      · rename_i lo1 g1 loD' dB e1 eD'
        obtain ⟨k1, N1, m1⟩ := n74_k_look_mem e1
        obtain ⟨kD', ND', mD'⟩ := n74_k_look_mem eD'
        have hg1 := (h1 _ m1).2
        have hdB := hD _ mD'
        simp only [decide_eq_true_eq] at h
        have hR := (Rat.cast_le (K := ℝ)).2 h
        push_cast [n74_k_nhsQ_cast, n74_k_v_cast, n74_k_p_cast] at hR
        exact n74_k_leafL_real n74_k_sl_le n74_k_sh_ge hA' (n74_k_pt_pos (Nat.pos_of_ne_zero hB))
          hg2 hg1 hdA hdB hR ha1 ha2 hb1 hb2
      · simp at h
  · simp at h

/-- A quadtree of cells. -/
inductive n74_k_QT
  | leaf
  | node (t₁ t₂ t₃ t₄ : n74_k_QT)

/-- The check over a quadtree: the four children of `[A, A + H] × [B, B + H]` have side `H/2`. -/
def n74_k_chkL (T1 T2 TD TI : List n74_k_Ent) (M : ℚ) : ℕ → ℕ → ℕ → n74_k_QT → Bool
  | A, B, H, .leaf => n74_k_leafL T1 T2 TD TI M A B H
  | A, B, H, .node t₁ t₂ t₃ t₄ =>
    (H % 2 == 0) && n74_k_chkL T1 T2 TD TI M A B (H / 2) t₁ &&
      n74_k_chkL T1 T2 TD TI M (A + H / 2) B (H / 2) t₂ &&
      n74_k_chkL T1 T2 TD TI M A (B + H / 2) (H / 2) t₃ &&
      n74_k_chkL T1 T2 TD TI M (A + H / 2) (B + H / 2) (H / 2) t₄

lemma n74_k_split {x : ℝ} {A H : ℕ} (hH : H % 2 = 0) (h1 : n74_k_pt A ≤ x)
    (h2 : x ≤ n74_k_pt (A + H)) :
    (n74_k_pt A ≤ x ∧ x ≤ n74_k_pt (A + H / 2)) ∨
      (n74_k_pt (A + H / 2) ≤ x ∧ x ≤ n74_k_pt (A + H / 2 + H / 2)) := by
  have e : A + H / 2 + H / 2 = A + H := by omega
  rw [e]
  rcases le_total x (n74_k_pt (A + H / 2)) with h | h
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr ⟨h, h2⟩

theorem n74_k_chkL_spec {T1 T2 TD TI : List n74_k_Ent} (h1 : n74_k_V1 T1) (h2 : n74_k_V2 T2)
    (hD : n74_k_VD TD) (hI : n74_k_VI TI) {M : ℚ} (t : n74_k_QT) :
    ∀ {A B H : ℕ}, n74_k_chkL T1 T2 TD TI M A B H t = true → ∀ {a b : ℝ},
      n74_k_pt A ≤ a → a ≤ n74_k_pt (A + H) → n74_k_pt B ≤ b → b ≤ n74_k_pt (B + H) →
      n74_k_Lam a b ≤ M := by
  induction t with
  | leaf => intro A B H h a b; exact n74_k_leafL_spec h1 h2 hD hI h
  | node t₁ t₂ t₃ t₄ i₁ i₂ i₃ i₄ =>
    intro A B H h a b ha1 ha2 hb1 hb2
    simp only [n74_k_chkL, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hH, c₁⟩, c₂⟩, c₃⟩, c₄⟩ := h
    rcases n74_k_split hH ha1 ha2 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
      rcases n74_k_split hH hb1 hb2 with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact i₁ c₁ x1 x2 y1 y2
    · exact i₃ c₃ x1 x2 y1 y2
    · exact i₂ c₂ x1 x2 y1 y2
    · exact i₄ c₄ x1 x2 y1 y2

/-! ### The cells of `J₁`, `J₂` -/

/-- `J₁` (`j2 = false`) or `J₂` (`j2 = true`). -/
def n74_k_Jsel (j2 : Bool) (a : ℝ) : ℝ := if j2 then n74_k_J2 a else n74_k_J1 a

/-- The bound for the cell `[A, A + H]` (over `U`) of `J₁` or `J₂` is at most `M`. -/
def n74_k_leafJ (j2 : Bool) (T1 T2 TD TI : List n74_k_Ent) (M : ℚ) (A H : ℕ) : Bool :=
  if A = 0 then
    match n74_k_look TI (2 * H) with
    | some (_, iH) => decide ((if j2 then n74_k_p H * (6932 / 10000) else 0) + n74_k_v iH ≤ M)
    | none => false
  else
    match n74_k_look (if j2 then T2 else T1) A, n74_k_look T1 (2 * A), n74_k_look TD A,
      n74_k_look TD (2 * A) with
    | some (lo, _), some (_, g1), some (_, dA), some (_, d2A) =>
      decide (-(n74_k_sl / 2) * n74_k_p A ^ 2 - n74_k_v lo + n74_k_v g1 +
        n74_k_p H * max 0 (-(n74_k_sl * n74_k_p A) + n74_k_v dA + 2 * n74_k_v d2A) ≤ M)
    | _, _, _, _ => false

lemma n74_k_pt_two (n : ℕ) : n74_k_pt (2 * n) = 2 * n74_k_pt n := by
  simp [n74_k_pt]; ring

lemma n74_k_first_aux {TI : List n74_k_Ent} (hI : n74_k_VI TI) {H : ℕ} {lo iH : ℤ}
    (eI : n74_k_look TI (2 * H) = some (lo, iH)) :
    n74_k_I (2 * n74_k_pt H) ≤ (iH : ℝ) / S := by
  obtain ⟨kI, NI, mI⟩ := n74_k_look_mem eI
  have hiH := hI _ mI
  rwa [n74_k_pt_two] at hiH

theorem n74_k_leafJ_spec {j2 : Bool} {T1 T2 TD TI : List n74_k_Ent} (h1 : n74_k_V1 T1)
    (h2 : n74_k_V2 T2) (hD : n74_k_VD TD) (hI : n74_k_VI TI) {M : ℚ} {A H : ℕ}
    (h : n74_k_leafJ j2 T1 T2 TD TI M A H = true) {a : ℝ} (ha1 : n74_k_pt A ≤ a)
    (ha2 : a ≤ n74_k_pt (A + H)) : n74_k_Jsel j2 a ≤ M := by
  rw [n74_k_pt_add] at ha2
  by_cases hA : A = 0
  · subst hA
    have e0 : n74_k_pt 0 = 0 := by simp [n74_k_pt]
    rw [e0, zero_add] at ha2
    rw [e0] at ha1
    simp only [n74_k_leafJ, ↓reduceIte] at h
    split at h
    · rename_i loI iH eI
      have hiH := n74_k_first_aux hI eI
      simp only [decide_eq_true_eq] at h
      have hR := (Rat.cast_le (K := ℝ)).2 h
      cases j2
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, n74_k_v_cast] at hR
        simp only [n74_k_Jsel, Bool.false_eq_true, ↓reduceIte]
        have := n74_k_J1_first ha1 ha2
        linarith
      · simp only [↓reduceIte] at hR
        push_cast [n74_k_v_cast, n74_k_p_cast] at hR
        simp only [n74_k_Jsel, ↓reduceIte]
        have := n74_k_J2_first ha1 ha2
        have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        have hH := n74_k_pt_nonneg H
        have : n74_k_pt H * Real.log 2 ≤ n74_k_pt H * (6932 / 10000) :=
          mul_le_mul_of_nonneg_left (by norm_num at hl ⊢; linarith) hH
        linarith
    · simp at h
  · have hA' := n74_k_pt_pos (Nat.pos_of_ne_zero hA)
    cases j2
    · simp only [n74_k_leafJ, hA, ↓reduceIte, Bool.false_eq_true] at h
      split at h
      · rename_i lo x1 x2 g1 x3 dA x4 d2A eL e1 eD eD2
        obtain ⟨k1, N1, m1⟩ := n74_k_look_mem e1
        obtain ⟨kD, ND, mD⟩ := n74_k_look_mem eD
        obtain ⟨kD2, ND2, mD2⟩ := n74_k_look_mem eD2
        obtain ⟨kL, NL, mL⟩ := n74_k_look_mem eL
        have hg1 := (h1 _ m1).2
        have hdA := hD _ mD
        have hd2A := hD _ mD2
        simp only [n74_k_pt_two] at hg1 hd2A
        simp only [decide_eq_true_eq] at h
        have hR := (Rat.cast_le (K := ℝ)).2 h
        push_cast [n74_k_v_cast, n74_k_p_cast] at hR
        have hlo := (h1 _ mL).1
        rw [n74_k_g1_eq'] at hlo
        have := n74_k_leafJ_real (η := 1) (by simp) n74_k_sl_le hA' hlo hg1 hdA hd2A hR ha1 ha2
        simp only [n74_k_Jsel, Bool.false_eq_true, ↓reduceIte, n74_k_J1]
        rw [n74_k_g1_eq'] at this ⊢; exact this
      · simp at h
    · simp only [n74_k_leafJ, hA, ↓reduceIte] at h
      split at h
      · rename_i lo x1 x2 g1 x3 dA x4 d2A eL e1 eD eD2
        obtain ⟨k1, N1, m1⟩ := n74_k_look_mem e1
        obtain ⟨kD, ND, mD⟩ := n74_k_look_mem eD
        obtain ⟨kD2, ND2, mD2⟩ := n74_k_look_mem eD2
        obtain ⟨kL, NL, mL⟩ := n74_k_look_mem eL
        have hg1 := (h1 _ m1).2
        have hdA := hD _ mD
        have hd2A := hD _ mD2
        simp only [n74_k_pt_two] at hg1 hd2A
        simp only [decide_eq_true_eq] at h
        have hR := (Rat.cast_le (K := ℝ)).2 h
        push_cast [n74_k_v_cast, n74_k_p_cast] at hR
        have hlo := (h2 _ mL).1
        rw [n74_k_g2_eq'] at hlo
        have := n74_k_leafJ_real (η := -1) (by simp) n74_k_sl_le hA' hlo hg1 hdA hd2A hR ha1 ha2
        simp only [n74_k_Jsel, ↓reduceIte, n74_k_J2]
        rw [n74_k_g2_eq']; exact this
      · simp at h

/-- A binary tree of cells. -/
inductive n74_k_BT
  | leaf
  | node (l r : n74_k_BT)

/-- The check over a binary tree: the two children of `[A, A + H]` have length `H/2`. -/
def n74_k_chkJ (j2 : Bool) (T1 T2 TD TI : List n74_k_Ent) (M : ℚ) : ℕ → ℕ → n74_k_BT → Bool
  | A, H, .leaf => n74_k_leafJ j2 T1 T2 TD TI M A H
  | A, H, .node l r =>
    (H % 2 == 0) && n74_k_chkJ j2 T1 T2 TD TI M A (H / 2) l &&
      n74_k_chkJ j2 T1 T2 TD TI M (A + H / 2) (H / 2) r

theorem n74_k_chkJ_spec {j2 : Bool} {T1 T2 TD TI : List n74_k_Ent} (h1 : n74_k_V1 T1)
    (h2 : n74_k_V2 T2) (hD : n74_k_VD TD) (hI : n74_k_VI TI) {M : ℚ} (t : n74_k_BT) :
    ∀ {A H : ℕ}, n74_k_chkJ j2 T1 T2 TD TI M A H t = true → ∀ {a : ℝ},
      n74_k_pt A ≤ a → a ≤ n74_k_pt (A + H) → n74_k_Jsel j2 a ≤ M := by
  induction t with
  | leaf => intro A H h a; exact n74_k_leafJ_spec h1 h2 hD hI h
  | node l r il ir =>
    intro A H h a ha1 ha2
    simp only [n74_k_chkJ, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hH, cl⟩, cr⟩ := h
    rcases n74_k_split hH ha1 ha2 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact il cl x1 x2
    · exact ir cr x1 x2

end MockTheta.N74
