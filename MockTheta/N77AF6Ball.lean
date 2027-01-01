module

public import MockTheta.N77AF6Line
public import MockTheta.N46G0
import Mathlib.Tactic

/-!
# v290 Lemma P414: ball enclosures and checkers for `h` on a general line

Parameters of one direction (`n77_af6_Par`): balls of `m`, `x₀`, `F_m(x₀)`, `e^{iθ}`, `e^{−iφ}`
(`n77_af6_ParOK`). Ball evaluations: `h(λ)` (`n77_af6_hB`, through `li2eB`) and `h″` on an interval
(`n77_af6_H2B`). Checkers (all for `κ = kn/kd`, interval ends scaled by `D`):

* `n77_af6_chain2`: `h″ ≥ 2κ` on a chain of intervals (so `h ≥ κλ²` near `0`);
* `n77_af6_chainC`: on each interval `[a, b]` of a chain, the chord bound
  `min(h(a), h(b)) − M(b − a)²/8 ≥ κ·min(t², t)`, `t = max(|a|, |b|)`, `M ≥ h″` on `[a, b]`;
* `n77_af6_tailOK`: for `|λ| ≥ λ_T`, `h(λ) ≥ Aλ² + B|λ| + C − π²/12` (the explicit quadratic part
  of `h`, the dilogarithm bounded by `π²/6`) and `Aλ² + B|λ| + C − π²/12 ≥ κ|λ|`.

`n77_af6_dir`: the certificates give `κ·min(λ², |λ|) ≤ h(λ)` for all real `λ`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N69 MockTheta.N76 MockTheta.N52 QSeries.Ball QSeries.Ball.CBall

/-- The balls of one direction: `m`, `x₀`, `F_m(x₀)`, `e^{iθ}`, `e^{−iφ}`. -/
structure n77_af6_Par where
  mB : CBall
  x0 : CBall
  F0 : CBall
  e : CBall
  em : CBall

/-- The balls of a direction are correct. -/
def n77_af6_ParOK (m x₀ θ φ : ℝ) (P : n77_af6_Par) : Prop :=
  Mem (m : ℂ) P.mB ∧ Mem (x₀ : ℂ) P.x0 ∧ Mem (n77_af6_F m x₀) P.F0 ∧ Mem (cexp (θ * I)) P.e ∧
    Mem (cexp (-(φ * I))) P.em

/-! ### Ball evaluations -/

/-- `w = x₀ + Λe^{iθ}`. -/
def n77_af6_wB (P : n77_af6_Par) (Λ : CBall) : CBall := add P.x0 (mulH Λ P.e)

/-- `F_m(w)` from balls of `w` and `L(w)`. -/
def n77_af6_FB (P : n77_af6_Par) (w L : CBall) : CBall :=
  add (add (neg (divInt (mulH (add w (neg (divInt piB 2))) (add w (neg (divInt piB 2)))) 2))
    (divInt L 2)) (mulH P.mB (add w (neg piB)))

/-- `e^{−iφ}(F_m(x₀) − F_m(w))` on the ball `Λ` of `λ`. -/
def n77_af6_hB (P : n77_af6_Par) (Λ : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (li2eB (n77_af6_wB P Λ) ρ N).map fun L ↦
    mulH P.em (add P.F0 (neg (n77_af6_FB P (n77_af6_wB P Λ) L)))

/-- `e^{−iφ}e^{2iθ}(1 − S/2)` on the ball `Λ`, `S = −z/(1 − z)`, `z = e^{iw}`. -/
def n77_af6_H2B (P : n77_af6_Par) (Λ : CBall) : Option CBall :=
  (expA (mulI (n77_af6_wB P Λ))).bind fun z ↦ (invB (add one (neg z))).map fun q ↦
    mulH (mulH P.em (mulH P.e P.e)) (add one (neg (divInt (neg (mulH z q)) 2)))

section mem

variable {m x₀ θ φ : ℝ} {P : n77_af6_Par}

lemma n77_af6_mem_pidiv (d : ℤ) (hd : 0 < d) : Mem (((π / d : ℝ) : ℂ)) (divInt piB d) := by
  have := mem_divInt mem_pi hd
  convert this using 1; push_cast; ring

lemma n77_af6_mem_w (hP : n77_af6_ParOK m x₀ θ φ P) {l : ℝ} {Λ : CBall} (hl : Mem (l : ℂ) Λ) :
    Mem (n77_af6_w x₀ θ l) (n77_af6_wB P Λ) := by
  have := mem_add hP.2.1 (mem_mulH hl hP.2.2.2.1)
  simpa [n77_af6_w, n77_af6_wB] using this

lemma n77_af6_mem_FB (hP : n77_af6_ParOK m x₀ θ φ P) {w L : ℂ} {wB LB : CBall} (hw : Mem w wB)
    (hL : Mem L LB) : Mem (-(w - π / 2) ^ 2 / 2 + L / 2 + m * (w - π)) (n77_af6_FB P wB LB) := by
  have hu := mem_add hw (mem_neg (n77_af6_mem_pidiv 2 (by norm_num)))
  have := mem_add (mem_add (mem_neg (mem_divInt (mem_mulH hu hu) (d := 2) (by norm_num)))
    (mem_divInt hL (d := 2) (by norm_num))) (mem_mulH hP.1 (mem_add hw (mem_neg mem_pi)))
  unfold n77_af6_FB
  convert this using 1
  push_cast; ring

lemma n77_af6_mem_hB (hP : n77_af6_ParOK m x₀ θ φ P) {l : ℝ} {Λ y : CBall}
    (hl : Mem (l : ℂ) Λ) {ρ : ℤ} {N : ℕ} (h : n77_af6_hB P Λ ρ N = some y) :
    Mem (cexp (-(φ * I)) * (n77_af6_F m x₀ - n77_af6_F m (n77_af6_w x₀ θ l))) y := by
  unfold n77_af6_hB at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := n77_af6_mem_w hP hl
  have hLm := mem_li2eB hw hL
  rw [n76_gd_li2e_eq] at hLm
  have := mem_mulH hP.2.2.2.2 (mem_add hP.2.2.1 (mem_neg (n77_af6_mem_FB hP hw hLm)))
  convert this using 2
  simp only [n77_af6_F]; ring

lemma n77_af6_mem_H2B (hP : n77_af6_ParOK m x₀ θ φ P) {l : ℝ} {Λ y : CBall}
    (hl : Mem (l : ℂ) Λ) (h : n77_af6_H2B P Λ = some y) :
    Mem (cexp (-(φ * I)) * cexp (θ * I) ^ 2 * (1 - n69_f_S (n77_af6_w x₀ θ l) / 2)) y := by
  unfold n77_af6_H2B at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := n77_af6_mem_w hP hl
  have mz := mem_expA (mem_mulI hw) hz
  have m1 : Mem (1 - cexp (I * n77_af6_w x₀ θ l)) (add one (neg z)) := by
    rw [sub_eq_add_neg]; exact mem_add mem_one (mem_neg mz)
  obtain ⟨mq, -⟩ := mem_invB m1 hq
  have := mem_mulH (mem_mulH hP.2.2.2.2 (mem_mulH hP.2.2.2.1 hP.2.2.2.1)) (mem_add mem_one
    (mem_neg (mem_divInt (mem_neg (mem_mulH mz mq)) (d := 2) (by norm_num))))
  convert this using 1
  rw [n69_f_S]; ring

end mem

/-! ### Near `0`: `h″ ≥ 2κ` -/

/-- `h″ ≥ 2κ` on `[A/D, B/D]`, `κ = kn/kd`. -/
def n77_af6_box2OK (P : n77_af6_Par) (A B D kn kd : ℤ) : Bool :=
  match n77_af6_H2B P (n52_cb_ivB A B D) with
  | some y => decide (2 * S * kn ≤ kd * (y.re - y.rad))
  | none => false

/-- A chain of intervals for `n77_af6_box2OK`. -/
def n77_af6_chain2 (P : n77_af6_Par) (D kn kd : ℤ) : ℤ → List ℤ → Bool
  | _, [] => true
  | a, b :: t => decide (a ≤ b) && n77_af6_box2OK P a b D kn kd && n77_af6_chain2 P D kn kd b t

/-- The right end of a chain of `n77_af6_chain2`. -/
def n77_af6_last2 : ℤ → List ℤ → ℤ
  | a, [] => a
  | _, b :: t => n77_af6_last2 b t

section sound

variable {m x₀ θ φ : ℝ} {P : n77_af6_Par}

lemma n77_af6_box2OK_sound (hP : n77_af6_ParOK m x₀ θ φ P) {A B D kn kd : ℤ} (hD : 0 < D)
    (hkd : 0 < kd) (h : n77_af6_box2OK P A B D kn kd = true) {l : ℝ} (h1 : (A : ℝ) / D ≤ l)
    (h2 : l ≤ (B : ℝ) / D) : 2 * ((kn : ℝ) / kd) ≤ n77_af6_H2 x₀ θ φ l := by
  unfold n77_af6_box2OK at h
  split at h
  · next y hy =>
    have hre := n76_gp_re_ge (n77_af6_mem_H2B hP (n52_cb_mem_ivB hD h1 h2) hy)
    simp only [decide_eq_true_eq] at h
    have hS := S_pos
    have h' : ((2 * S * kn : ℤ) : ℝ) ≤ ((kd * (y.re - y.rad) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hre h'
    have hkd' : (0 : ℝ) < kd := by exact_mod_cast hkd
    unfold n77_af6_H2
    refine le_trans ?_ hre
    rw [le_div_iff₀ hS, show 2 * ((kn : ℝ) / kd) * S = 2 * S * kn / kd by field_simp,
      div_le_iff₀ hkd']
    linarith
  · cases h

lemma n77_af6_chain2_sound (hP : n77_af6_ParOK m x₀ θ φ P) {D kn kd : ℤ} (hD : 0 < D)
    (hkd : 0 < kd) : ∀ (L : List ℤ) (a b : ℤ), n77_af6_chain2 P D kn kd a (b :: L) = true →
    ∀ l : ℝ, (a : ℝ) / D ≤ l → l ≤ (n77_af6_last2 a (b :: L) : ℝ) / D →
      2 * ((kn : ℝ) / kd) ≤ n77_af6_H2 x₀ θ φ l
  | [], a, b, h, l, h1, h2 => by
    simp only [n77_af6_chain2, Bool.and_eq_true, decide_eq_true_eq] at h
    exact n77_af6_box2OK_sound hP hD hkd h.1.2 h1 (by simpa [n77_af6_last2] using h2)
  | c :: t, a, b, h, l, h1, h2 => by
    simp only [n77_af6_chain2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hbox⟩, hc, ht⟩ := h
    rcases le_or_gt l ((b : ℝ) / D) with hl | hl
    · exact n77_af6_box2OK_sound hP hD hkd hbox h1 hl
    · refine n77_af6_chain2_sound hP hD hkd t b c ?_ l hl.le
        (by simpa [n77_af6_last2] using h2)
      simp only [n77_af6_chain2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, ht⟩

end sound

/-! ### The chord checks -/

/-- The chord check on `[A/D, B/D]` with balls `ya`, `yb` of `h` at the ends and `M` of `h″`. -/
def n77_af6_cOK (ya yb M : CBall) (A B D kn kd : ℤ) : Bool :=
  decide (8 * S * kn * min (max (nab A) (nab B) * max (nab A) (nab B))
      (max (nab A) (nab B) * D) + kd * ((B - A) * (B - A)) * max (M.re + M.rad) 0 ≤
    8 * D * D * kd * min (ya.re - ya.rad) (yb.re - yb.rad))

/-- A chain of chord checks; the points carry their `ρ`, `N` for `li2eB`. -/
def n77_af6_chainC (P : n77_af6_Par) (D kn kd : ℤ) : ℤ → CBall → List (ℤ × ℤ × ℕ) → Bool
  | _, _, [] => true
  | a, ya, (b, ρ, N) :: t =>
    match n77_af6_hB P (n52_cb_ivB b b D) ρ N, n77_af6_H2B P (n52_cb_ivB a b D) with
    | some yb, some M => decide (a ≤ b) && n77_af6_cOK ya yb M a b D kn kd &&
        n77_af6_chainC P D kn kd b yb t
    | _, _ => false

/-- The chain with its first point. -/
def n77_af6_startC (P : n77_af6_Par) (D kn kd a ρ : ℤ) (N : ℕ) (L : List (ℤ × ℤ × ℕ)) : Bool :=
  match n77_af6_hB P (n52_cb_ivB a a D) ρ N with
  | some ya => n77_af6_chainC P D kn kd a ya L
  | none => false

/-- The right end of a chord chain. -/
def n77_af6_lastC : ℤ → List (ℤ × ℤ × ℕ) → ℤ
  | a, [] => a
  | _, (b, _, _) :: t => n77_af6_lastC b t

section sound

variable {m x₀ θ φ : ℝ} {P : n77_af6_Par}

lemma n77_af6_absb {A B D : ℤ} (hD : (0 : ℝ) < D) {l : ℝ} (h1 : (A : ℝ) / D ≤ l)
    (h2 : l ≤ (B : ℝ) / D) : |l| ≤ ((max (nab A) (nab B) : ℤ) : ℝ) / D := by
  set bb : ℤ := max (nab A) (nab B)
  have hA : |(A : ℝ)| ≤ bb := by rw [← nab_cast]; exact_mod_cast le_max_left _ _
  have hB : |(B : ℝ)| ≤ bb := by rw [← nab_cast]; exact_mod_cast le_max_right _ _
  rw [abs_le]
  constructor
  · have : -((bb : ℝ) / D) ≤ (A : ℝ) / D := by
      rw [neg_div', div_le_div_iff_of_pos_right hD]; linarith [neg_abs_le (A : ℝ)]
    linarith
  · have : (B : ℝ) / D ≤ (bb : ℝ) / D := by
      rw [div_le_div_iff_of_pos_right hD]; linarith [le_abs_self (B : ℝ)]
    linarith

lemma n77_af6_cOK_sound (hx : |x₀ - π| < π) (hs : 0 < Real.sin θ)
    (hP : n77_af6_ParOK m x₀ θ φ P) {A B D kn kd : ℤ} (hD : 0 < D) (hkd : 0 < kd)
    (hkn : 0 ≤ kn) {ya yb M : CBall} {ρa ρb : ℤ} {Na Nb : ℕ}
    (hya : n77_af6_hB P (n52_cb_ivB A A D) ρa Na = some ya)
    (hyb : n77_af6_hB P (n52_cb_ivB B B D) ρb Nb = some yb)
    (hM : n77_af6_H2B P (n52_cb_ivB A B D) = some M) (hab : A ≤ B)
    (h : n77_af6_cOK ya yb M A B D kn kd = true) {l : ℝ} (h1 : (A : ℝ) / D ≤ l)
    (h2 : l ≤ (B : ℝ) / D) : (kn : ℝ) / kd * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ l := by
  have hS := S_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hkd' : (0 : ℝ) < kd := by exact_mod_cast hkd
  have hkn' : (0 : ℝ) ≤ kn := by exact_mod_cast hkn
  have hAB : (A : ℝ) / D ≤ (B : ℝ) / D := by
    rw [div_le_div_iff_of_pos_right hD']; exact_mod_cast hab
  -- values at the ends
  have ha := n76_gp_re_ge (n77_af6_mem_hB hP (n52_cb_mem_ivB hD le_rfl le_rfl) hya)
  have hb := n76_gp_re_ge (n77_af6_mem_hB hP (n52_cb_mem_ivB hD le_rfl le_rfl) hyb)
  -- the bound on `h″`
  set Mh : ℤ := max (M.re + M.rad) 0
  have hMh : ∀ x ∈ Icc ((A : ℝ) / D) ((B : ℝ) / D), n77_af6_H2 x₀ θ φ x ≤ (Mh : ℝ) / S := by
    intro x hx'
    have := n76_gp_re_le (n77_af6_mem_H2B hP (n52_cb_mem_ivB hD hx'.1 hx'.2) hM)
    unfold n77_af6_H2
    refine this.trans ?_
    gcongr
    exact_mod_cast le_max_left _ _
  have hMh0 : (0 : ℝ) ≤ (Mh : ℝ) / S := div_nonneg (by exact_mod_cast le_max_right _ _) hS.le
  have hch := n77_af6_chord (n77_af6_hasDerivAt_h (m := m) (φ := φ) hx hs)
    (n77_af6_hasDerivAt_dh (m := m) (φ := φ) hx hs) hMh0 hMh ⟨h1, h2⟩
  -- the target
  set bb : ℤ := max (nab A) (nab B)
  have hbb := n77_af6_absb hD' h1 h2
  have hmin := n76_gp_min_mono hbb
  have emin : min (((bb : ℝ) / D) ^ 2) ((bb : ℝ) / D) =
      min ((bb : ℝ) * bb) (bb * D) / (D * D) := by
    rw [div_pow, show ((bb : ℝ) / D) = (bb * D) / (D * D) by field_simp, ← min_div_div_right
      (by positivity)]
    ring_nf
  simp only [n77_af6_cOK, decide_eq_true_eq] at h
  have h' : ((8 * S * kn * min (bb * bb) (bb * D) + kd * ((B - A) * (B - A)) * Mh : ℤ) : ℝ) ≤
      ((8 * D * D * kd * min (ya.re - ya.rad) (yb.re - yb.rad) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h' ha hb
  set m0 : ℝ := min ((ya.re : ℝ) - ya.rad) ((yb.re : ℝ) - yb.rad)
  have hm0 : m0 / S ≤
      min (n77_af6_h m x₀ θ φ ((A : ℝ) / D)) (n77_af6_h m x₀ θ φ ((B : ℝ) / D)) := by
    have e1 : m0 / S = min (((ya.re : ℝ) - ya.rad) / S) (((yb.re : ℝ) - yb.rad) / S) := by
      rw [min_div_div_right hS.le]
    rw [e1]
    exact min_le_min ha hb
  -- combine
  have key : (kn : ℝ) / kd * (min ((bb : ℝ) * bb) (bb * D) / (D * D)) +
      (Mh : ℝ) / S * ((B : ℝ) / D - A / D) ^ 2 / 8 ≤ m0 / S := by
    rw [show (B : ℝ) / D - A / D = (B - A) / D by ring]
    have e : (kn : ℝ) / kd * (min ((bb : ℝ) * bb) (bb * D) / (D * D)) +
        (Mh : ℝ) / S * (((B : ℝ) - A) / D) ^ 2 / 8 =
        (8 * S * kn * min ((bb : ℝ) * bb) (bb * D) + kd * ((B - A) * (B - A)) * Mh) /
          (8 * D * D * kd * S) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hS]
    have := mul_le_mul_of_nonneg_right h' hS.le
    nlinarith
  calc (kn : ℝ) / kd * min (l ^ 2) |l| ≤ (kn : ℝ) / kd * min (((bb : ℝ) / D) ^ 2) ((bb : ℝ) / D) :=
        by gcongr
    _ = (kn : ℝ) / kd * (min ((bb : ℝ) * bb) (bb * D) / (D * D)) := by rw [emin]
    _ ≤ m0 / S - (Mh : ℝ) / S * ((B : ℝ) / D - A / D) ^ 2 / 8 := by linarith
    _ ≤ _ := by linarith

lemma n77_af6_chainC_sound (hx : |x₀ - π| < π) (hs : 0 < Real.sin θ)
    (hP : n77_af6_ParOK m x₀ θ φ P) {D kn kd : ℤ} (hD : 0 < D) (hkd : 0 < kd) (hkn : 0 ≤ kn)
    (L : List (ℤ × ℤ × ℕ)) : ∀ (a : ℤ) (ya : CBall) (ρa : ℤ) (Na : ℕ) (b ρ : ℤ) (N : ℕ),
    n77_af6_hB P (n52_cb_ivB a a D) ρa Na = some ya →
    n77_af6_chainC P D kn kd a ya ((b, ρ, N) :: L) = true →
    ∀ l : ℝ, (a : ℝ) / D ≤ l → l ≤ (n77_af6_lastC a ((b, ρ, N) :: L) : ℝ) / D →
      (kn : ℝ) / kd * min (l ^ 2) |l| ≤ n77_af6_h m x₀ θ φ l := by
  induction L with
  | nil =>
    intro a ya ρa Na b ρ N hya h l h1 h2
    unfold n77_af6_chainC at h
    split at h
    · next yb M hyb hM =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hc⟩, -⟩ := h
      exact n77_af6_cOK_sound hx hs hP hD hkd hkn hya hyb hM hab hc h1
        (by simpa [n77_af6_lastC] using h2)
    · cases h
  | cons p t ih =>
    intro a ya ρa Na b ρ N hya h l h1 h2
    obtain ⟨c, ρ', N'⟩ := p
    unfold n77_af6_chainC at h
    split at h
    · next yb M hyb hM =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hc⟩, ht⟩ := h
      rcases le_or_gt l ((b : ℝ) / D) with hl | hl
      · exact n77_af6_cOK_sound hx hs hP hD hkd hkn hya hyb hM hab hc h1 hl
      · exact ih b yb ρ N c ρ' N' hyb ht l hl.le (by simpa [n77_af6_lastC] using h2)
    · cases h

end sound

end MockTheta.N77
