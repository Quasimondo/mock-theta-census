module

public import MockTheta.N77QRNum
public import MockTheta.N77QRAsm
import Mathlib.Tactic

/-!
# The kernel check of an interval certificate

An interval is given by integers (`n77_qr_Dat`): `u₀ = U₀/D`, `u₁ = U₁/D`, `y_j = Y_j/D`,
`D = 2⁴⁸`. The Boolean `n77_qr_Dat.check k` computes, with the balls of
`MockTheta.N77.n77_qr_phiLogB`, balls of the slopes and intercepts of the tangent planes and an
upper bound for the exponent `E` of `n77_qr_Ivl.Etot` (the maxima by the upper ends of the balls);
`n77_qr_Dat.check_sound`: if the check passes, the interval certifies the rate `−1/1000`.
`n77_qr_chain` checks that a list of intervals covers `[a/D, 6]` (`n77_qr_chain_cover`).
-/

@[expose] public section

open Real QSeries.Ball QSeries.Ball.CBall QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ## The recursion on balls -/

/-- Balls of the coefficients of `n77_qr_Coef`. -/
structure n77_qr_CoefB where
  t : ℕ → CBall
  a : ℕ → CBall
  γ : ℕ → CBall
  w : ℕ → CBall
  tg : CBall
  ag : CBall
  γg : CBall

/-- The upper end of a ball (scaled). -/
def n77_qr_hi (B : CBall) : ℤ := B.re + B.rad

namespace n77_qr_CoefB

variable (κ : n77_qr_CoefB)

/-- Balls of `n77_qr_Coef.Mf`. -/
def MfB : ℕ → ℕ → CBall
  | 0, _ => κ.γg
  | r + 1, i => add (κ.γ i) (MfB r (i + 1))

/-- Balls of `n77_qr_Coef.Af`. -/
def AfB : ℕ → ℕ → CBall
  | 0, _ => κ.ag
  | _ + 1, i => κ.a i

/-- Balls of `n77_qr_Coef.sv`. -/
def svB (r i : ℕ) : CBall :=
  add (add (add (κ.a i) (neg (κ.AfB r (i + 1)))) (neg (κ.w i)))
    (add (κ.MfB r (i + 1)) (κ.MfB r (i + 1)))

/-- An upper bound for `n77_qr_Coef.Ev` (scaled). -/
def EvU : ℕ → ℕ → ℤ
  | 0, _ => n77_qr_hi (add κ.tg κ.ag)
  | r + 1, i => n77_qr_hi (κ.t i) + max (n77_qr_hi (κ.svB r i)) 0 + EvU r (i + 1)

end n77_qr_CoefB

lemma n77_qr_le_hi' {x : ℝ} {B : CBall} (h : Mem (x : ℂ) B) :
    x ≤ (n77_qr_hi B : ℝ) / S := n77_qr_le_hi h

lemma n77_qr_max_le_hi {x : ℝ} {B : CBall} (h : Mem (x : ℂ) B) :
    max x 0 ≤ (max (n77_qr_hi B) 0 : ℤ) / S := by
  have hS := S_pos
  have h1 := n77_qr_le_hi' h
  rcases le_total (n77_qr_hi B) 0 with h0 | h0
  · rw [max_eq_right h0]
    have : (n77_qr_hi B : ℝ) / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0) hS.le
    simp only [Int.cast_zero, zero_div]
    exact max_le (h1.trans this) le_rfl
  · rw [max_eq_left h0]
    exact max_le h1 (div_nonneg (by exact_mod_cast h0) hS.le)

/-- **Soundness of the recursion on balls.** -/
theorem n77_qr_CoefB_sound (κ : n77_qr_Coef) (κB : n77_qr_CoefB) (R : ℕ)
    (ht : ∀ i, 1 ≤ i → i ≤ R → Mem (κ.t i : ℂ) (κB.t i))
    (ha : ∀ i, 1 ≤ i → i ≤ R → Mem (κ.a i : ℂ) (κB.a i))
    (hγ : ∀ i, 1 ≤ i → i ≤ R → Mem (κ.γ i : ℂ) (κB.γ i))
    (hw : ∀ i, 1 ≤ i → i ≤ R → Mem (κ.w i : ℂ) (κB.w i))
    (htg : Mem (κ.tg : ℂ) κB.tg) (hag : Mem (κ.ag : ℂ) κB.ag) (hγg : Mem (κ.γg : ℂ) κB.γg) :
    ∀ r i, 1 ≤ i → i + r ≤ R + 1 → Mem (κ.Mf r i : ℂ) (κB.MfB r i) ∧
      Mem (κ.Af r i : ℂ) (κB.AfB r i) ∧ κ.Ev r i ≤ (κB.EvU r i : ℝ) / S := by
  intro r
  induction r with
  | zero =>
    intro i _ _
    refine ⟨hγg, hag, ?_⟩
    have hm : Mem ((κ.tg + κ.ag : ℝ) : ℂ) (add κB.tg κB.ag) :=
      n77_qr_mem_congr (mem_add htg hag) (by push_cast; rfl)
    simp only [n77_qr_Coef.Ev, n77_qr_CoefB.EvU]
    exact n77_qr_le_hi' hm
  | succ r ih =>
    intro i hi hiR
    obtain ⟨hM, hA, hE⟩ := ih (i + 1) (by omega) (by omega)
    refine ⟨n77_qr_mem_congr (mem_add (hγ i hi (by omega)) hM) (by
        simp only [n77_qr_Coef.Mf]; push_cast; rfl), ha i hi (by omega), ?_⟩
    have hsv : Mem (κ.sv r i : ℂ) (κB.svB r i) := by
      refine n77_qr_mem_congr (mem_add (mem_add (mem_add (ha i hi (by omega)) (mem_neg hA))
        (mem_neg (hw i hi (by omega)))) (mem_add hM hM)) ?_
      simp only [n77_qr_Coef.sv]; push_cast; ring
    have h1 := n77_qr_le_hi' (ht i hi (by omega))
    have h2 := n77_qr_max_le_hi hsv
    simp only [n77_qr_Coef.Ev, n77_qr_CoefB.EvU]
    rw [Int.cast_add, Int.cast_add, add_div, add_div]
    linarith

/-! ## The data of an interval -/

/-- The denominator `2⁴⁸`. -/
def n77_qr_D : ℕ := 2 ^ 48

/-- An interval in integers: `u₀ = U₀/D`, `u₁ = U₁/D`, `y_j = Y_j/D` (`Y` lists `Y₁, …`). -/
structure n77_qr_Dat where
  U0 : ℕ
  U1 : ℕ
  Y : List ℕ

namespace n77_qr_Dat

variable (k : ℕ) (d : n77_qr_Dat)

/-- `Y_j` with `Y_k = D`. -/
def Yk (j : ℕ) : ℕ := if k ≤ j then n77_qr_D else d.Y.getD (j - 1) 0

/-- `D·a*_j`. -/
def An (j : ℕ) : ℕ := d.Yk k (j + 1) - d.Yk k j

/-- `D·c*_j = 2(Y₁ + ⋯ + Y_j)`. -/
def Cn : ℕ → ℕ
  | 0 => 0
  | j + 1 => Cn j + 2 * d.Y.getD j 0

/-- The real interval. -/
def toIvl : n77_qr_Ivl where
  u0 := (d.U0 : ℝ) / n77_qr_D
  u1 := (d.U1 : ℝ) / n77_qr_D
  y j := if j = 0 then 0 else (d.Y.getD (j - 1) 0 : ℝ) / n77_qr_D

/-- Balls of `Φ` and `qdLog` at `u₁(a* + c*)`, `u₀a*`, `u₀c*`, combined to balls of
`G(a*, c*)`, `G_a`, `G_c` at step `j`. -/
def gB (j : ℕ) : Option (CBall × CBall × CBall) :=
  match n77_qr_phiLogB (d.U1 * (d.An k j + d.Cn j)) (n77_qr_D * n77_qr_D),
    n77_qr_phiLogB (d.U0 * d.An k j) (n77_qr_D * n77_qr_D),
    n77_qr_phiLogB (d.U0 * d.Cn j) (n77_qr_D * n77_qr_D) with
  | some (P1, L1), some (P2, L2), some (P3, L3) =>
    some (add (add (mul P1 (ofRat n77_qr_D d.U1)) (neg (mul P2 (ofRat n77_qr_D d.U0))))
      (neg (mul P3 (ofRat n77_qr_D d.U0))), add L1 (neg L2), add L1 (neg L3))
  | _, _, _ => none

/-- `gB` with a default. -/
def gT (j : ℕ) : CBall × CBall × CBall := (d.gB k j).getD (zero, zero, zero)

/-- A ball of the intercept `tt j`. -/
def ttB (j : ℕ) : CBall :=
  add (add (d.gT k j).1 (neg (mul (d.gT k j).2.1 (ofRat (d.An k j) n77_qr_D))))
    (neg (mul (d.gT k j).2.2 (ofRat (d.Cn j) n77_qr_D)))

/-- The balls of the coefficients. -/
def kapB : n77_qr_CoefB where
  t i := add (d.ttB k i) (ofRat (d.U0 * d.Y.getD i 0 ^ 2) (n77_qr_D ^ 3))
  a i := (d.gT k i).2.1
  γ i := (d.gT k i).2.2
  w i := ofRat (2 * d.U0 * d.Y.getD i 0) (n77_qr_D ^ 2)
  tg := d.ttB k (k - 1)
  ag := (d.gT k (k - 1)).2.1
  γg := (d.gT k (k - 1)).2.2

/-- A ball of `n77_qr_Ivl.stop`. -/
def stopB : CBall :=
  add (add (neg (ofRat (2 * d.U0 * d.Y.getD 0 0) (n77_qr_D ^ 2)))
    (neg ((d.kapB k).AfB (k - 2) 1))) (add ((d.kapB k).MfB (k - 2) 1) ((d.kapB k).MfB (k - 2) 1))

/-- A ball of `−u₀/2 + Φ(u₁)/u₁ + u₀y₁²`. -/
def headB : CBall :=
  add (add (neg (ofRat d.U0 (2 * n77_qr_D)))
    (mul ((n77_qr_phiLogB d.U1 n77_qr_D).getD (zero, zero)).1 (ofRat n77_qr_D d.U1)))
    (ofRat (d.U0 * d.Y.getD 0 0 ^ 2) (n77_qr_D ^ 3))

/-- The upper bound of `n77_qr_Ivl.Etot` (scaled). -/
def EtotU : ℤ :=
  n77_qr_hi (d.headB) + (d.kapB k).EvU (k - 2) 1 + max (n77_qr_hi (d.stopB k)) 0

/-- **The check of an interval**: positivity, the balls exist, and `1000·E + 1 ≤ 0`. -/
def check : Bool :=
  decide (0 < d.U0) && decide (d.U0 ≤ d.U1) && decide (0 < d.Y.getD 0 0) &&
  (List.range (k - 1)).all (fun j ↦ decide (d.Yk k (j + 1) < d.Yk k (j + 2)) &&
    (d.gB k (j + 1)).isSome) &&
  (n77_qr_phiLogB d.U1 n77_qr_D).isSome && decide (1000 * d.EtotU k + S ≤ 0)

end n77_qr_Dat

/-- The intervals cover `[a/D, 6]`. -/
def n77_qr_chain : ℕ → List n77_qr_Dat → Bool
  | _, [] => false
  | a, d :: L => decide (d.U0 ≤ a) && (decide (6 * n77_qr_D ≤ d.U1) || n77_qr_chain d.U1 L)

theorem n77_qr_chain_cover : ∀ (L : List n77_qr_Dat) (a : ℕ), n77_qr_chain a L = true →
    ∀ u : ℝ, (a : ℝ) / n77_qr_D ≤ u → u ≤ 6 →
      ∃ d ∈ L.map n77_qr_Dat.toIvl, d.u0 ≤ u ∧ u ≤ d.u1
  | [], _, h, _, _, _ => by simp [n77_qr_chain] at h
  | d :: L, a, h, u, hu0, hu1 => by
    have hD : (0 : ℝ) < n77_qr_D := by norm_num [n77_qr_D]
    simp only [n77_qr_chain, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hd0 : d.toIvl.u0 ≤ u := by
      refine le_trans ?_ hu0
      simp only [n77_qr_Dat.toIvl]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hD.le
    by_cases hu : u ≤ d.toIvl.u1
    · exact ⟨d.toIvl, List.mem_map_of_mem (List.mem_cons_self ..), hd0, hu⟩
    push Not at hu
    rcases h2 with h2 | h2
    · exfalso
      have : (6 : ℝ) ≤ d.toIvl.u1 := by
        simp only [n77_qr_Dat.toIvl]
        rw [le_div_iff₀ hD]; exact_mod_cast h2
      linarith
    · obtain ⟨d', hd', h3⟩ := n77_qr_chain_cover L d.U1 h2 u hu.le hu1
      exact ⟨d', List.mem_cons_of_mem _ hd', h3⟩

/-! ## Soundness of the check -/

lemma n77_qr_memQ (p q : ℕ) (hq : 0 < q) : Mem ((((p : ℝ) / q : ℝ)) : ℂ) (ofRat p q) :=
  n77_qr_mem_congr (mem_ofRat (p : ℤ) (q := q) (by exact_mod_cast hq)) (by push_cast; rfl)

lemma n77_qr_D_pos : (0 : ℝ) < n77_qr_D := by norm_num [n77_qr_D]

namespace n77_qr_Dat

variable {k : ℕ} {d : n77_qr_Dat}

lemma toIvl_yk {j : ℕ} (hj : 1 ≤ j) :
    d.toIvl.yk k j = (d.Yk k j : ℝ) / n77_qr_D := by
  unfold n77_qr_Ivl.yk Yk
  by_cases h : k ≤ j
  · rw [ite_eq_left h, ite_eq_left h, div_self n77_qr_D_pos.ne']
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [toIvl, ite_eq_right (show j ≠ 0 by omega)]

lemma Cn_one_le (i : ℕ) : d.Cn 1 ≤ d.Cn (i + 1) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (Nat.le_add_right _ _)

lemma Cn_one : d.Cn 1 = 2 * d.Y.getD 0 0 := by simp [Cn]

lemma toIvl_as {j : ℕ} (hj : 1 ≤ j) (h : d.Yk k j < d.Yk k (j + 1)) :
    d.toIvl.as k j = (d.An k j : ℝ) / n77_qr_D := by
  unfold n77_qr_Ivl.as An
  rw [toIvl_yk hj, toIvl_yk (by omega), Nat.cast_sub h.le, sub_div]

lemma toIvl_cst (j : ℕ) : d.toIvl.cst j = (d.Cn j : ℝ) / n77_qr_D := by
  induction j with
  | zero => simp [n77_qr_Ivl.cst, Cn]
  | succ j ih =>
    unfold n77_qr_Ivl.cst at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    simp only [Cn, toIvl, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero j)]
    push_cast; ring

/-- The balls of `G`, `G_a`, `G_c` at a step. -/
lemma gB_sound {j : ℕ} (hU0 : 0 < d.U0) (hU01 : d.U0 ≤ d.U1) (hj : 1 ≤ j)
    (hY : d.Yk k j < d.Yk k (j + 1)) (hC : 0 < d.Cn j) {G A C : CBall}
    (h : d.gB k j = some (G, A, C)) :
    Mem ((qdG d.toIvl.u0 d.toIvl.u1 (d.toIvl.as k j) (d.toIvl.cst j) : ℝ) : ℂ) G ∧
      Mem ((d.toIvl.ga k j : ℝ) : ℂ) A ∧ Mem ((d.toIvl.gc k j : ℝ) : ℂ) C := by
  have hA : 0 < d.An k j := by unfold An; omega
  have hD := n77_qr_D_pos
  have hDD : 0 < n77_qr_D * n77_qr_D := by norm_num [n77_qr_D]
  unfold gB at h
  split at h
  next P1 L1 P2 L2 P3 L3 h1 h2 h3 =>
    cases h
    have m1 := n77_qr_mem_phiLogB (Nat.mul_pos (by omega) (by omega)) hDD h1
    have m2 := n77_qr_mem_phiLogB (Nat.mul_pos hU0 hA) hDD h2
    have m3 := n77_qr_mem_phiLogB (Nat.mul_pos hU0 hC) hDD h3
    have e1 : (((d.U1 * (d.An k j + d.Cn j) : ℕ) : ℝ) / ((n77_qr_D * n77_qr_D : ℕ) : ℝ)) =
        d.toIvl.u1 * (d.toIvl.as k j + d.toIvl.cst j) := by
      rw [toIvl_as hj hY, toIvl_cst]; simp only [toIvl]; push_cast; field_simp
    have e2 : (((d.U0 * d.An k j : ℕ) : ℝ) / ((n77_qr_D * n77_qr_D : ℕ) : ℝ)) =
        d.toIvl.u0 * d.toIvl.as k j := by
      rw [toIvl_as hj hY]; simp only [toIvl]; push_cast; field_simp
    have e3 : (((d.U0 * d.Cn j : ℕ) : ℝ) / ((n77_qr_D * n77_qr_D : ℕ) : ℝ)) =
        d.toIvl.u0 * d.toIvl.cst j := by
      rw [toIvl_cst]; simp only [toIvl]; push_cast; field_simp
    rw [e1] at m1; rw [e2] at m2; rw [e3] at m3
    have q1 := n77_qr_memQ n77_qr_D d.U1 (by omega)
    have q0 := n77_qr_memQ n77_qr_D d.U0 hU0
    have hu1 : ((n77_qr_D : ℝ) / d.U1) = 1 / d.toIvl.u1 := by simp only [toIvl]; field_simp
    have hu0 : ((n77_qr_D : ℝ) / d.U0) = 1 / d.toIvl.u0 := by simp only [toIvl]; field_simp
    rw [hu1] at q1; rw [hu0] at q0
    refine ⟨?_, ?_, ?_⟩
    · refine n77_qr_mem_congr (mem_add (mem_add (mem_mul m1.1 q1) (mem_neg (mem_mul m2.1 q0)))
        (mem_neg (mem_mul m3.1 q0))) ?_
      simp only [qdG]; push_cast; ring
    · refine n77_qr_mem_congr (mem_add m1.2 (mem_neg m2.2)) ?_
      simp only [n77_qr_Ivl.ga, qdGa]; push_cast; ring
    · refine n77_qr_mem_congr (mem_add m1.2 (mem_neg m3.2)) ?_
      simp only [n77_qr_Ivl.gc, qdGc]; push_cast; ring
  next => simp at h

/-- **Soundness of the check.** -/
theorem check_sound (hk : 2 ≤ k) (h : d.check k = true) : d.toIvl.Valid k (1 / 1000) := by
  have hD := n77_qr_D_pos
  have hS := S_pos
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨hU0, hU01⟩, hY1⟩, hall⟩, ⟨⟨P, L⟩, hP⟩⟩, hE⟩ := h
  have hstep : ∀ j, 1 ≤ j → j ≤ k - 1 → d.Yk k j < d.Yk k (j + 1) ∧ 0 < d.Cn j ∧
      ∃ G A C, d.gB k j = some (G, A, C) := by
    intro j hj1 hj2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨h1, ⟨⟨G, A, C⟩, h2⟩⟩ := hall i (by omega)
    refine ⟨h1, ?_, G, A, C, h2⟩
    have := Cn_one_le (d := d) i
    rw [Cn_one] at this
    omega
  have hg : ∀ j, 1 ≤ j → j ≤ k - 1 →
      Mem ((qdG d.toIvl.u0 d.toIvl.u1 (d.toIvl.as k j) (d.toIvl.cst j) : ℝ) : ℂ)
        (d.gT k j).1 ∧ Mem ((d.toIvl.ga k j : ℝ) : ℂ) (d.gT k j).2.1 ∧
        Mem ((d.toIvl.gc k j : ℝ) : ℂ) (d.gT k j).2.2 := by
    intro j hj1 hj2
    obtain ⟨h1, h2, G, A, C, h3⟩ := hstep j hj1 hj2
    simp only [gT, h3, Option.getD_some]
    exact gB_sound hU0 hU01 hj1 h1 h2 h3
  have hasq : ∀ j, 1 ≤ j → j ≤ k - 1 → d.toIvl.as k j = (d.An k j : ℝ) / n77_qr_D :=
    fun j hj1 hj2 ↦ toIvl_as hj1 (hstep j hj1 hj2).1
  have htt : ∀ j, 1 ≤ j → j ≤ k - 1 → Mem ((d.toIvl.tt k j : ℝ) : ℂ) (d.ttB k j) := by
    intro j hj1 hj2
    obtain ⟨g1, g2, g3⟩ := hg j hj1 hj2
    refine n77_qr_mem_congr (mem_add (mem_add g1 (mem_neg (mem_mul g2
      (n77_qr_memQ (d.An k j) n77_qr_D (by norm_num [n77_qr_D]))))) (mem_neg (mem_mul g3
      (n77_qr_memQ (d.Cn j) n77_qr_D (by norm_num [n77_qr_D]))))) ?_
    simp only [n77_qr_Ivl.tt]; rw [hasq j hj1 hj2, toIvl_cst]; push_cast; ring
  have hsound := n77_qr_CoefB_sound (d.toIvl.kap k) (d.kapB k) (k - 2)
    (fun i hi1 hi2 ↦ n77_qr_mem_congr (mem_add (htt i hi1 (by omega))
      (n77_qr_memQ (d.U0 * d.Y.getD i 0 ^ 2) (n77_qr_D ^ 3) (by norm_num [n77_qr_D]))) (by
        simp only [n77_qr_Ivl.kap, toIvl]; push_cast; field_simp))
    (fun i hi1 hi2 ↦ (hg i hi1 (by omega)).2.1)
    (fun i hi1 hi2 ↦ (hg i hi1 (by omega)).2.2)
    (fun i hi1 hi2 ↦ n77_qr_mem_congr
      (n77_qr_memQ (2 * d.U0 * d.Y.getD i 0) (n77_qr_D ^ 2) (by norm_num [n77_qr_D])) (by
        simp only [n77_qr_Ivl.kap, toIvl]; push_cast; field_simp))
    (htt (k - 1) (by omega) le_rfl) (hg (k - 1) (by omega) le_rfl).2.1
    (hg (k - 1) (by omega) le_rfl).2.2
  obtain ⟨hM, hA, hEv⟩ := hsound (k - 2) 1 le_rfl (by omega)
  have hstop : Mem ((d.toIvl.stop k : ℝ) : ℂ) (d.stopB k) := by
    refine n77_qr_mem_congr (mem_add (mem_add (mem_neg
      (n77_qr_memQ (2 * d.U0 * d.Y.getD 0 0) (n77_qr_D ^ 2) (by norm_num [n77_qr_D])))
      (mem_neg hA)) (mem_add hM hM)) ?_
    simp only [n77_qr_Ivl.stop, toIvl]; push_cast; field_simp; ring
  have hu1pos : (0 : ℝ) < d.toIvl.u1 := by
    simp only [toIvl]; have : (0 : ℝ) < d.U1 := by exact_mod_cast (by omega : 0 < d.U1)
    positivity
  have hhead : Mem ((-(d.toIvl.u0 / 2) + qdPhi d.toIvl.u1 / d.toIvl.u1 +
      d.toIvl.u0 * d.toIvl.y 1 ^ 2 : ℝ) : ℂ) d.headB := by
    have m := n77_qr_mem_phiLogB (by omega) (by norm_num [n77_qr_D]) hP
    have hq := n77_qr_memQ n77_qr_D d.U1 (by omega)
    have hgd : (n77_qr_phiLogB d.U1 n77_qr_D).getD (zero, zero) = (P, L) := by rw [hP]; rfl
    unfold headB; rw [hgd]
    refine n77_qr_mem_congr (mem_add (mem_add (mem_neg
      (n77_qr_memQ d.U0 (2 * n77_qr_D) (by norm_num [n77_qr_D]))) (mem_mul m.1 hq))
      (n77_qr_memQ (d.U0 * d.Y.getD 0 0 ^ 2) (n77_qr_D ^ 3) (by norm_num [n77_qr_D]))) ?_
    simp only [toIvl]; push_cast; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [toIvl]; have : (0 : ℝ) < d.U0 := by exact_mod_cast hU0
    positivity
  · simp only [toIvl]; exact div_le_div_of_nonneg_right (by exact_mod_cast hU01) hD.le
  · intro j hj1 hj2
    obtain ⟨h1, h2, -⟩ := hstep j hj1 hj2
    rw [hasq j hj1 hj2, toIvl_cst]
    have : 0 < d.An k j := by unfold An; omega
    exact ⟨by positivity, by positivity⟩
  · have h1 := n77_qr_le_hi' hhead
    have h2 := n77_qr_max_le_hi hstop
    have h3 : (EtotU k d : ℝ) / S ≤ -(1 / 1000) := by
      have : (1000 * EtotU k d + S : ℝ) ≤ 0 := by exact_mod_cast hE
      rw [div_le_iff₀ hS]; linarith
    unfold EtotU at h3
    push_cast at h3 h2
    rw [add_div, add_div] at h3
    unfold n77_qr_Ivl.Etot
    linarith

end n77_qr_Dat

/-- **(R) from integer certificates**: if every interval of `L` passes the check, the chain
of `L` starts at `a/D ≤ 2^{−k²}` and reaches `6`, and `k ≤ 6`, then (R) holds for `F₁(k, ℓ)`
and `F₃(k, ℓ)`. -/
theorem n77_qr_R_of_dat {r : ℕ} (hr : r ≤ 4) (L : List n77_qr_Dat)
    (hL : L.all (n77_qr_Dat.check (r + 2)) = true) (a : ℕ)
    (ha : a * 2 ^ ((r + 2) ^ 2) ≤ n77_qr_D) (hc : n77_qr_chain a L = true) (ℓ : ℕ) :
    n77_xx_R1 (r + 2) ℓ ∧ n77_xx_R3 (r + 2) ℓ := by
  have hD := n77_qr_D_pos
  refine n77_qr_R_of_cert (δ := 1 / 1000) (U := 6) (by norm_num) (by norm_num)
    (L.map n77_qr_Dat.toIvl) ?_ (by norm_num) ?_ ?_ ℓ
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact n77_qr_Dat.check_sound (by omega) (List.all_eq_true.1 hL d' hd')
  · have hπ : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
    have : ((r : ℝ) + 1) ≤ 5 := by
      have : (r : ℝ) ≤ 4 := by exact_mod_cast hr
      linarith
    have h0 : 0 ≤ π ^ 2 / 6 / 6 := by positivity
    have h1 : ((r : ℝ) + 1) * (π ^ 2 / 6 / 6) ≤ 5 * (10 / 6 / 6) := by
      apply mul_le_mul this (by linarith) h0 (by norm_num)
    linarith
  · intro u hu1 hu2
    refine n77_qr_chain_cover L a hc u (le_trans ?_ hu1) hu2
    rw [div_le_iff₀ hD, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast ha

end MockTheta.N77
