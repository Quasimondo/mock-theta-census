module

public import MockTheta.N77Q9BP
import Mathlib.Tactic

/-!
# v280 Lemma P387: offset pieces of bent contours

An offset piece (`n77_q9_TD`) is `W = B_v e^{ik_Bε} + uA_v` with `κ(u + off)`; on `[p₀, p₁]` it is
checked by a box tree (both engines if `mixed`, which needs `|Im W| < π` on the piece), and on
`u ≥ p₁` by the quadratic tail bound if `tail` (`n77_q9_tOK_f`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 QSeries.Ball QSeries.Ball.CBall

/-- An offset piece. -/
structure n77_q9_TD where
  negA : Bool
  gA : ℤ
  negB : Bool
  gB : ℤ
  A : CBall
  B : CBall
  kb : Bool
  gl : Bool
  mixed : Bool
  tail : Bool
  n0 : ℤ
  n1 : ℤ
  an : ℤ
  ad : ℤ
  kn : ℤ
  kd : ℤ
  off : ℤ
  p0 : ℤ
  p1 : ℤ
  c0 : ℤ
  tr : ℕ
  da : ℕ

/-- The engine block of an offset piece. -/
def n77_q9_TD.blk (d : n77_q9_TD) (gl : Bool) : n77_q9_Blk :=
  ⟨d.A, d.B, false, d.kb, if gl then 1 else 2, gl, d.an, d.ad, d.kn, d.kd, d.off⟩

/-- The ball of `V = B e^{ik_Bε}`. -/
def n77_q9_TD.vB (d : n77_q9_TD) (e : CBall) : CBall := if d.kb then mul d.B e else d.B

/-- The ball of `V + (p/Dp)A`. -/
def n77_q9_TD.wB (d : n77_q9_TD) (e : CBall) (p : ℤ) : CBall :=
  add (d.vB e) (mul (ptB (p * n77_q9_So) 0) d.A)

/-- `|Im| < π` for a ball (`π > 3.14159`). -/
def n77_q9_stripB (X : CBall) : Prop := 100000 * (nab X.im + X.rad) < 314159 * S

instance (X : CBall) : Decidable (n77_q9_stripB X) := by unfold n77_q9_stripB; infer_instance

/-- The tail balls `X₂`, `X₁`, `X₀` (`U = ie^{−iε}`). -/
def n77_q9_TD.x2B (d : n77_q9_TD) (e : CBall) : CBall :=
  mul (ofRat (if d.gl then 1 else 2) 2) (n77_q9_reB (mul (mulI (conjB e)) (mul d.A d.A)))

/-- `X₁`. -/
def n77_q9_TD.x1B (d : n77_q9_TD) (e : CBall) : CBall :=
  add (neg (mul (ofRat (if d.gl then 2 else 4) 2)
    (n77_q9_reB (mul (mul (mulI (conjB e)) d.A) (d.vB e)))))
    (add (n77_q9_reB (mul (mulI (conjB e)) (mul (mulI (mul (mul (ofRat (-2) 1) piB)
      (ofRat d.an d.ad))) d.A))) (ofRat d.kn d.kd))

/-- `X₀`. -/
def n77_q9_TD.x0B (d : n77_q9_TD) (e : CBall) : CBall :=
  add (neg (mul (ofRat (if d.gl then 1 else 2) 2)
    (n77_q9_reB (mul (mulI (conjB e)) (mul (d.vB e) (d.vB e))))))
    (add (n77_q9_reB (mul (mulI (conjB e)) (mul (mulI (mul (mul (ofRat (-2) 1) piB)
      (ofRat d.an d.ad))) (d.vB e))))
      (add (divInt (mul piB piB) 4) (mul (ofRat d.kn d.kd) (ptB (d.off * n77_q9_So) 0))))

/-- `σ·x < 0` for the real part of a ball, `σ = 1` (`gl`) or `−1`. -/
def n77_q9_sgnNeg (gl : Bool) (X : CBall) (strict : Bool) : Prop :=
  if gl then (if strict then X.re + X.rad < 0 else X.re + X.rad ≤ 0)
  else (if strict then 0 < X.re - X.rad else 0 ≤ X.re - X.rad)

instance (gl : Bool) (X : CBall) (b : Bool) : Decidable (n77_q9_sgnNeg gl X b) := by
  unfold n77_q9_sgnNeg; split_ifs <;> infer_instance

/-- The tail check. -/
def n77_q9_TD.tailOK (d : n77_q9_TD) (e : CBall) : Prop :=
  0 ≤ (d.x2B e).re - (d.x2B e).rad ∧ 0 ≤ d.c0 ∧ (d.x0B e).re + (d.x0B e).rad ≤ d.c0 ∧
    -((d.x2B e).re - (d.x2B e).rad) * d.p1 ^ 2 + ((d.x1B e).re + (d.x1B e).rad) * d.p1 *
      n77_q9_Dp + d.c0 * n77_q9_Dp ^ 2 ≤ 0 ∧
    n77_q9_sgnNeg d.gl d.A false ∧ n77_q9_sgnNeg d.gl (d.wB e d.p1) true

instance (d : n77_q9_TD) (e : CBall) : Decidable (d.tailOK e) := by
  unfold n77_q9_TD.tailOK; infer_instance

/-- The integer conditions. -/
def n77_q9_TD.ints (d : n77_q9_TD) : Prop :=
  0 < d.ad ∧ 0 < d.kd ∧ 0 ≤ d.p0 ∧ d.p0 ≤ d.p1 ∧ 0 < d.p1 ∧ d.n0 ≤ d.n1

instance (d : n77_q9_TD) : Decidable d.ints := by unfold n77_q9_TD.ints; infer_instance

/-- `B ∋ (r/D_p)·(±e^{−iπg/360})`. -/
def n77_q9_Bok (neg' : Bool) (g r : ℤ) (B : CBall) : Bool :=
  (expA (neg (mulI (n77_q9_gB g)))).any
    fun y ↦ n77_q9_sub (mul (ptB (r * n77_q9_So) 0) (if neg' then neg y else y)) B

/-- The check of an offset piece. -/
def n77_q9_tOK (d : n77_q9_TD) : Bool :=
  n77_q9_Aok2 d.negA d.gA d.A && n77_q9_Bok d.negB d.gB d.off d.B && decide d.ints &&
  (match n77_q9_eB d.n0 d.n1 with
    | some e =>
      (!d.mixed || decide (n77_q9_stripB (d.wB e d.p0) ∧ n77_q9_stripB (d.wB e d.p1))) &&
      (!d.tail || decide (d.tailOK e))
    | none => false) &&
  (if d.mixed then (n77_q9_tchk2 (d.blk true) (d.blk false) 60 d.tr d.da d.n0 d.n1 d.p0 d.p1).isSome
   else (n77_q9_tchk (d.blk d.gl) 60 d.tr d.da d.n0 d.n1 d.p0 d.p1).isSome)

lemma n77_q9_re_ge_lo {z : ℂ} {X : CBall} (h : Mem z X) :
    ((X.re - X.rad : ℤ) : ℝ) / S ≤ z.re := by
  have := n77_q9_re_le_up (mem_neg h)
  simp only [neg, Complex.neg_re] at this
  push_cast at this ⊢
  have e : ((X.re : ℝ) - X.rad) / S = -((-(X.re : ℝ) + X.rad) / S) := by ring
  rw [e]; linarith

lemma n77_q9_abs_im_le {z : ℂ} {X : CBall} (h : Mem z X) :
    |z.im| ≤ ((nab X.im + X.rad : ℤ) : ℝ) / S := by
  have := n77_q9_abs_re_le_aup (mem_mulI (mem_neg h))
  simpa [mulI, neg, Complex.mul_re] using this

lemma n77_q9_strip_of {z : ℂ} {X : CBall} (h : Mem z X) (hX : n77_q9_stripB X) : |z.im| < π := by
  have h1 := n77_q9_abs_im_le h
  have hS := S_pos
  have h2 : (100000 : ℝ) * ((nab X.im + X.rad : ℤ) : ℝ) < 314159 * S := by
    unfold n77_q9_stripB at hX; exact_mod_cast hX
  have := Real.pi_gt_d6
  have h3 : ((nab X.im + X.rad : ℤ) : ℝ) / S < 3.14159 := by
    rw [div_lt_iff₀ hS]; linarith
  linarith

lemma n77_q9_mem_pDp (p : ℤ) : Mem (((p : ℝ) / n77_q9_Dp : ℝ) : ℂ) (ptB (p * n77_q9_So) 0) := by
  have := n77_q9_mem_pt (p * n77_q9_So)
  refine n77_q9_mem_eq this ?_
  simp only [n77_q9_So, n77_q9_Dp, S]; push_cast; ring

lemma n77_q9_TD.mem_vB {d : n77_q9_TD} {e : CBall} {Bv : ℂ} {ε : ℝ} (hB : Mem Bv d.B)
    (he : Mem (cexp ((ε : ℂ) * I)) e) :
    Mem (Bv * cexp (((if d.kb then 1 else 0 : ℝ) : ℂ) * ε * I)) (d.vB e) := by
  unfold n77_q9_TD.vB
  cases d.kb
  · simpa using hB
  · simpa using mem_mul hB he

/-- **Soundness of an offset piece**, given `A_v ∈ A`, `B_v ∈ B`. -/
theorem n77_q9_tOK_f0 {d : n77_q9_TD} (hI : d.ints)
    (hE : (match n77_q9_eB d.n0 d.n1 with
      | some e =>
        (!d.mixed || decide (n77_q9_stripB (d.wB e d.p0) ∧ n77_q9_stripB (d.wB e d.p1))) &&
        (!d.tail || decide (d.tailOK e))
      | none => false) = true)
    (htr : (if d.mixed then
        (n77_q9_tchk2 (d.blk true) (d.blk false) 60 d.tr d.da d.n0 d.n1 d.p0 d.p1).isSome
       else (n77_q9_tchk (d.blk d.gl) 60 d.tr d.da d.n0 d.n1 d.p0 d.p1).isSome) = true)
    {Av Bv : ℂ} (hA : Mem Av d.A) (hB : Mem Bv d.B) {ε u : ℝ} (he0 : π * d.n0 / n77_q9_De ≤ ε)
    (he1 : ε ≤ π * d.n1 / n77_q9_De)
    (hu0 : (d.p0 : ℝ) / n77_q9_Dp ≤ u) (hu1 : u ≤ (d.p1 : ℝ) / n77_q9_Dp ∨ d.tail = true) :
    n77_q9_f (n77_q9_qE d.gl) (n77_q9_σE d.gl) (d.an / d.ad) (d.kn / d.kd) (d.off / n77_q9_Dp)
      Av Bv 0 (if d.kb then 1 else 0) ε u ≤ 0 := by
  obtain ⟨had, hkd, hp0, hp01, hp1, hn01⟩ := hI
  have hS := S_pos
  have hpi := Real.pi_pos
  have hDp : (0 : ℝ) < n77_q9_Dp := by norm_num [n77_q9_Dp]
  split at hE
  swap
  · simp at hE
  rename_i e heq
  rw [Bool.and_eq_true] at hE
  obtain ⟨hmix, htl⟩ := hE
  have heB := n77_q9_mem_eB heq hn01 he0 he1
  set kB : ℝ := if d.kb then 1 else 0
  set V : ℂ := Bv * cexp ((kB : ℂ) * ε * I)
  have hV : Mem V (d.vB e) := n77_q9_TD.mem_vB hB heB
  have hWe : ∀ x : ℝ, n77_q9_Wf Av Bv 0 kB ε x = V + x * Av := by
    intro x; simp [n77_q9_Wf, V]; ring
  have hwB : ∀ p : ℤ, Mem (V + (((p : ℝ) / n77_q9_Dp : ℝ) : ℂ) * Av) (d.wB e p) :=
    fun p ↦ mem_add hV (mem_mul (n77_q9_mem_pDp p) hA)
  rcases le_or_gt u ((d.p1 : ℝ) / n77_q9_Dp) with hle | hgt
  · -- the box tree
    have hb : ∀ gl, Mem Av (d.blk gl).A ∧ Mem Bv (d.blk gl).B ∧ 0 < (d.blk gl).tq ∧
        0 < (d.blk gl).apd ∧ 0 < (d.blk gl).kd := by
      intro gl; refine ⟨hA, hB, ?_, had, hkd⟩; unfold n77_q9_TD.blk; split_ifs <;> norm_num
    have hfB : ∀ gl, n77_q9_fB (d.blk gl) Av Bv ε u = n77_q9_f (n77_q9_qE gl) (n77_q9_σE gl)
        (d.an / d.ad) (d.kn / d.kd) (d.off / n77_q9_Dp) Av Bv 0 kB ε u := by
      intro gl; unfold n77_q9_fB n77_q9_TD.blk n77_q9_qE n77_q9_σE
      cases gl <;> simp only [Bool.false_eq_true, ↓reduceIte, kB] <;> norm_num
    split_ifs at htr with hm
    · -- both engines: the piece lies in the strip
      rw [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmix
      obtain ⟨hs0, hs1⟩ := hmix
      have h0 := n77_q9_strip_of (hwB d.p0) hs0
      have h1 := n77_q9_strip_of (hwB d.p1) hs1
      have hstrip : |(n77_q9_Wf Av Bv 0 kB ε u).im| < π := by
        rw [hWe]
        set x0 : ℝ := (d.p0 : ℝ) / n77_q9_Dp
        set x1 : ℝ := (d.p1 : ℝ) / n77_q9_Dp
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] at h0 h1 ⊢
        rw [abs_lt] at h0 h1 ⊢
        rcases eq_or_lt_of_le (hu0.trans hle) with hx | hx
        · have : u = x0 := by linarith
          subst this; exact h0
        · have ht : u = x0 + (u - x0) / (x1 - x0) * (x1 - x0) := by field_simp; ring
          set τ := (u - x0) / (x1 - x0)
          have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
          have hτ1 : τ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          have e : V.im + u * Av.im = (1 - τ) * (V.im + x0 * Av.im) +
              τ * (V.im + x1 * Av.im) := by
            rw [ht]; ring
          rw [e]
          rcases le_total (V.im + x0 * Av.im) (V.im + x1 * Av.im) with hab | hab
          · constructor <;> nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hab),
              mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 hab)]
          · constructor <;> nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hab),
              mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 hab)]
      obtain ⟨hA1, hB1, ht1, ha1, hk1⟩ := hb true
      obtain ⟨hA2, hB2, ht2, ha2, hk2⟩ := hb false
      obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 htr
      have := n77_q9_tchk2_sound hA1 hB1 hA2 hB2 ht1 ha1 hk1 ht2 ha2 hk2 _ _ _ _ _ _ _ _ hm' ε u
        he0 he1 hu0 hle
      rw [hfB, hfB] at this
      have hGG := n77_q9_f_GL_GR (a := d.an / d.ad) (κ := d.kn / d.kd)
        (off := d.off / n77_q9_Dp) hstrip
      simp only [n77_q9_qE, n77_q9_σE, ite_true, Bool.false_eq_true, ite_false] at this
      cases hg : d.gl <;> simp only [n77_q9_qE, n77_q9_σE, ite_true, Bool.false_eq_true,
        ite_false] <;> rcases this with h | h <;> linarith
    · obtain ⟨hA1, hB1, ht1, ha1, hk1⟩ := hb d.gl
      have := n77_q9_tree_sound hA1 hB1 ht1 ha1 hk1 htr he0 he1 hu0 hle
      rw [hfB] at this
      exact this.le
  · -- the tail
    have htail : d.tail = true := by
      rcases hu1 with h | h
      · exact absurd h (not_le.2 hgt)
      · exact h
    rw [htail, Bool.not_true, Bool.false_or, decide_eq_true_eq] at htl
    obtain ⟨hX2, hc0, hX0, hT, hsA, hsW⟩ := htl
    set us : ℝ := (d.p1 : ℝ) / n77_q9_Dp
    have hus : 0 < us := by
      have : (0 : ℝ) < d.p1 := by exact_mod_cast hp1
      positivity
    set σ := n77_q9_σE d.gl
    have hσ : σ ^ 2 = 1 := by simp only [σ, n77_q9_σE]; split_ifs <;> norm_num
    -- `σ Re W < 0`
    have hre : σ * (n77_q9_Wf Av Bv 0 kB ε u).re < 0 := by
      rw [hWe]
      have hA' := n77_q9_re_le_up hA
      have hA'' := n77_q9_re_ge_lo hA
      have hw' := n77_q9_re_le_up (hwB d.p1)
      have hw'' := n77_q9_re_ge_lo (hwB d.p1)
      have eq1 : (V + (u : ℂ) * Av).re = (V + ((us : ℝ) : ℂ) * Av).re + (u - us) * Av.re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]; ring
      rw [eq1]
      have hu' : 0 ≤ u - us := by linarith
      simp only [σ, n77_q9_σE]
      unfold n77_q9_sgnNeg at hsA hsW
      cases hg : d.gl <;> simp only [hg, ite_true, Bool.false_eq_true, ite_false] at hsA hsW ⊢
      · have h1 : (0 : ℝ) ≤ ((d.A.re - d.A.rad : ℤ) : ℝ) := by exact_mod_cast hsA
        have h2 : (0 : ℝ) < (((d.wB e d.p1).re - (d.wB e d.p1).rad : ℤ) : ℝ) := by
          exact_mod_cast hsW
        have h3 : 0 ≤ Av.re := le_trans (div_nonneg h1 hS.le) hA''
        have h4 : 0 < (V + ((us : ℝ) : ℂ) * Av).re := lt_of_lt_of_le (div_pos h2 hS) hw''
        nlinarith
      · have h1 : ((d.A.re + d.A.rad : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hsA
        have h2 : (((d.wB e d.p1).re + (d.wB e d.p1).rad : ℤ) : ℝ) < 0 := by exact_mod_cast hsW
        have h3 : Av.re ≤ 0 := hA'.trans (div_nonpos_of_nonpos_of_nonneg h1 hS.le)
        have h4 : (V + ((us : ℝ) : ℂ) * Av).re < 0 :=
          lt_of_le_of_lt hw' (div_neg_of_neg_of_pos h2 hS)
        nlinarith
    have hT0 := n77_q9_tail_gen (q := n77_q9_qE d.gl) (a := d.an / d.ad) (κ := d.kn / d.kd)
      (off := d.off / n77_q9_Dp) hσ hre
    refine hT0.trans ?_
    -- the ball values
    set U : ℂ := I * cexp (-((ε : ℂ) * I))
    have hU : Mem U (mulI (conjB e)) := by
      refine n77_q9_mem_eq (mem_mulI (mem_conj heB)) ?_
      simp only [U]; rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
    have hq2 : Mem ((n77_q9_qE d.gl : ℝ) : ℂ) (ofRat (if d.gl then 1 else 2) 2) := by
      have := n77_q9_mem_ofRat (if d.gl then 1 else 2) (q := 2) (by norm_num)
      refine n77_q9_mem_eq this ?_
      simp only [n77_q9_qE]; split_ifs <;> push_cast <;> norm_num
    have h2q : Mem ((2 * n77_q9_qE d.gl : ℝ) : ℂ) (ofRat (if d.gl then 2 else 4) 2) := by
      have := n77_q9_mem_ofRat (if d.gl then 2 else 4) (q := 2) (by norm_num)
      refine n77_q9_mem_eq this ?_
      simp only [n77_q9_qE]; split_ifs <;> push_cast <;> norm_num
    have hpa : Mem (I * (-2 * π * (d.an / d.ad : ℝ) : ℂ)) (mulI (mul (mul (ofRat (-2) 1) piB)
        (ofRat d.an d.ad))) := by
      refine n77_q9_mem_eq (mem_mulI (mem_mul (mem_mul (n77_q9_mem_ofRat (-2) one_pos) mem_pi)
        (n77_q9_mem_ofRat d.an had))) ?_
      push_cast; ring
    have hX2B : Mem ((n77_q9_qE d.gl * (U * Av ^ 2).re : ℝ) : ℂ) (d.x2B e) := by
      refine n77_q9_mem_eq (mem_mul hq2 (n77_q9_mem_reB (mem_mul hU (mem_mul hA hA)))) ?_
      push_cast; ring_nf
    have hX1B : Mem ((-2 * n77_q9_qE d.gl * (U * Av * V).re +
        (U * (-2 * π * I * (d.an / d.ad : ℝ) * Av)).re + d.kn / d.kd : ℝ) : ℂ) (d.x1B e) := by
      refine n77_q9_mem_eq (mem_add (mem_neg (mem_mul h2q (n77_q9_mem_reB (mem_mul (mem_mul hU hA)
        hV)))) (mem_add (n77_q9_mem_reB (mem_mul hU (mem_mul hpa hA)))
        (n77_q9_mem_ofRat d.kn hkd))) ?_
      push_cast; ring_nf
    have hX0B : Mem ((-n77_q9_qE d.gl * (U * V ^ 2).re +
        (U * (-2 * π * I * (d.an / d.ad : ℝ) * V)).re + π ^ 2 / 4 +
        d.kn / d.kd * (d.off / n77_q9_Dp) : ℝ) : ℂ) (d.x0B e) := by
      refine n77_q9_mem_eq (mem_add (mem_neg (mem_mul hq2 (n77_q9_mem_reB (mem_mul hU
        (mem_mul hV hV))))) (mem_add (n77_q9_mem_reB (mem_mul hU (mem_mul hpa hV)))
        (mem_add (mem_divInt (mem_mul mem_pi mem_pi) (by norm_num))
        (mem_mul (n77_q9_mem_ofRat d.kn hkd) (n77_q9_mem_pDp d.off))))) ?_
      push_cast; ring_nf
    have l2 := n77_q9_re_ge_lo hX2B
    have u1 := n77_q9_re_le_up hX1B
    have u0 := n77_q9_re_le_up hX0B
    simp only [Complex.ofReal_re] at l2 u1 u0
    set X2l : ℝ := (((d.x2B e).re - (d.x2B e).rad : ℤ) : ℝ)
    set X1u : ℝ := (((d.x1B e).re + (d.x1B e).rad : ℤ) : ℝ)
    have hX2l : (0 : ℝ) ≤ X2l := by simp only [X2l]; exact_mod_cast hX2
    have hc0' : (0 : ℝ) ≤ d.c0 := by exact_mod_cast hc0
    have hX0' : (((d.x0B e).re + (d.x0B e).rad : ℤ) : ℝ) ≤ d.c0 := by exact_mod_cast hX0
    have hT' : -X2l * (d.p1 : ℝ) ^ 2 + X1u * d.p1 * n77_q9_Dp + d.c0 * (n77_q9_Dp : ℝ) ^ 2 ≤ 0 := by
      simp only [X2l, X1u]; exact_mod_cast hT
    refine n77_q9_quad_neg (X2 := n77_q9_qE d.gl * (U * Av ^ 2).re) (c0 := d.c0 / S) (us := us)
      (le_trans (div_nonneg hX2l hS.le) l2) (u0.trans (div_le_div_of_nonneg_right hX0' hS.le))
      (div_nonneg hc0' hS.le) hus hgt.le ?_
    have hp1' : (0 : ℝ) < d.p1 := by exact_mod_cast hp1
    have key : -(X2l / S) * us + X1u / S + d.c0 / S / us ≤ 0 := by
      have e : -(X2l / S) * us + X1u / S + d.c0 / S / us =
          (-X2l * (d.p1 : ℝ) ^ 2 + X1u * d.p1 * n77_q9_Dp + d.c0 * (n77_q9_Dp : ℝ) ^ 2) /
            (S * d.p1 * n77_q9_Dp) := by
        simp only [us]; field_simp
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg hT' (by positivity)
    have h1 : -(n77_q9_qE d.gl * (U * Av ^ 2).re) * us ≤ -(X2l / S) * us := by nlinarith
    linarith

lemma n77_q9_Bok_sound {neg' : Bool} {g r : ℤ} {B : CBall} (h : n77_q9_Bok neg' g r B = true) :
    Mem ((((r : ℝ) / n77_q9_Dp : ℝ) : ℂ) * n77_q9_Ag neg' g) B := by
  unfold n77_q9_Bok at h
  obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).1 h
  have hm := mem_expA (mem_neg (mem_mulI (n77_q9_mem_gB g))) hy
  rw [show -(I * ((π * g / 360 : ℝ) : ℂ)) = -(((π * g / 360 : ℝ) : ℂ) * I) by ring] at hm
  unfold n77_q9_Ag
  cases neg'
  · have := n77_q9_mem_sub (mem_mul (n77_q9_mem_pDp r) hm) h
    simpa using this
  · have := n77_q9_mem_sub (mem_mul (n77_q9_mem_pDp r) (mem_neg hm)) h
    refine n77_q9_mem_eq this ?_
    simp

/-- **Soundness of an offset piece**: with `A_v = ±e^{−iπg_A/360}` and
`B_v = (off/D_p)·(±e^{−iπg_B/360})`, `f ≤ 0` on `[πn₀/De, πn₁/De] × [p₀/D_p, p₁/D_p]`, and on
`[p₀/D_p, ∞)` if `tail`. -/
theorem n77_q9_tOK_f {d : n77_q9_TD} (h : n77_q9_tOK d = true) {ε u : ℝ}
    (he0 : π * d.n0 / n77_q9_De ≤ ε) (he1 : ε ≤ π * d.n1 / n77_q9_De)
    (hu0 : (d.p0 : ℝ) / n77_q9_Dp ≤ u) (hu1 : u ≤ (d.p1 : ℝ) / n77_q9_Dp ∨ d.tail = true) :
    n77_q9_f (n77_q9_qE d.gl) (n77_q9_σE d.gl) (d.an / d.ad) (d.kn / d.kd) (d.off / n77_q9_Dp)
      (n77_q9_Ag d.negA d.gA) ((((d.off : ℝ) / n77_q9_Dp : ℝ) : ℂ) * n77_q9_Ag d.negB d.gB) 0
      (if d.kb then 1 else 0) ε u ≤ 0 := by
  unfold n77_q9_tOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hB⟩, hI⟩, hE⟩, htr⟩ := h
  exact n77_q9_tOK_f0 hI hE htr (n77_q9_Aok2_sound hA) (n77_q9_Bok_sound hB) he0 he1 hu0 hu1

end MockTheta.N77
