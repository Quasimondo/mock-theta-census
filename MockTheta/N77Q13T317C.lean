module

public import MockTheta.N77Q13T317
import Mathlib.Tactic

/-!
# v280 Theorem 317 (2) on `C_R(θ₋) ∩ C_R(θ₊)`

The jump `𝒮_{θ₋}[B₋](t) − 𝒮_{θ₊}[B₊](t)` equals, for every `t ∈ C_R(θ₋) ∩ C_R(θ₊)`, the value
`D(t) = F_J(a; x) − F_{J−I}(a; x)` (`x = it/2π`) of a function holomorphic on the overlap which
is `iPe^{−πia}I(a/b)` on the real axis (`x > 0`); so `D` is the continuation of
`iPe^{−πia}I(a/b)` to the overlap (`C_R(θ₋) ∩ C_R(θ₊)` is convex and meets the real axis).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- The overlap `C_R(θ₋) ∩ C_R(θ₊)`. -/
def n77_q13_ovl (R θm θp : ℝ) : Set ℂ :=
  {t : ℂ | cexp (-(θm * I)) * t ∈ borelDisc R ∧ cexp (-(θp * I)) * t ∈ borelDisc R}

/-- The jump on the overlap: a holomorphic `D` on `C_R(θ₋) ∩ C_R(θ₊)`, equal to
`iPe^{−πia}I(a/b)` at real `x > 0`, with `𝒮_{θ₋}[B₋] − 𝒮_{θ₊}[B₊] = D` on the overlap for all
Borel continuations `B_±` along `θ_±`. -/
def n77_q13_JumpC (a θm θp : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ D : ℂ → ℂ, DifferentiableOn ℂ D (n77_q13_ovl R θm θp) ∧
    (∀ x : ℝ, 0 < x → n62_s_t x ∈ n77_q13_ovl R θm θp →
      D (n62_s_t x) = I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a : ℂ) / z9_b x)) ∧
    ∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
    DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(θm * I)) * ξ ∈ borelStrip ρ} →
    DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(θp * I)) * ξ ∈ borelStrip ρ} →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bm ξ)) →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bp ξ)) →
    ∀ t ∈ n77_q13_ovl R θm θp, borelSum θm Bm t - borelSum θp Bp t = D t

lemma n77_q13_disc_mono {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') {u : ℂ} (hu : u ∈ borelDisc R) :
    u ∈ borelDisc R' := by
  rw [mem_borelDisc_iff] at hu ⊢
  have : 1 / R' ≤ 1 / R := one_div_le_one_div_of_le hR h
  linarith

/-- A Borel continuation along `θ` has the same Borel sum as the one of `n77_q10_T308F`. -/
lemma n77_q13_bs_eq {θ σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {Θ : Set ℝ} (hθ : θ ∈ Θ) {a : ℝ}
    {B0 B : ℂ → ℂ}
    (hB0 : DifferentiableOn ℂ B0 {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹})
    (hs0 : ∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (B0 ξ))
    (hB : DifferentiableOn ℂ B {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ})
    (hs : ∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (B ξ)) (t : ℂ) : borelSum θ B t = borelSum θ B0 t := by
  refine n77_m9_borelSum_unique (ρ := min ρ σ⁻¹) (lt_min hρ (inv_pos.2 hσ))
    (hB.mono fun ξ hξ ↦ ?_) (hB0.mono fun ξ hξ ↦ ⟨_, hθ, ?_⟩) (fun ξ hξ ↦ ?_) _
  · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_left _ _)⟩
  · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_right _ _)⟩
  · have h1 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_left _ _))
    have h2 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _))
    exact (hs ξ h1).unique (hs0 ξ h2)

/-- **The jump on the overlap** from Theorems 307 (3) and 308 for a `J` and a `J − I` patch. -/
theorem n77_q13_jumpC_of {P Q : List (ℤ × ℤ × ℤ)} {SP SQ : Set ℝ} {e1 e2 e3 e4 : ℤ}
    {θ1 θ2 θ3 θ4 : ℝ} (hP7 : n77_q10_T307F P SP (fun a ↦ a) n77_m9_tgtJ e1 e2)
    (hQ7 : n77_q10_T307F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI e3 e4)
    (hP : n77_q10_T308F P SP (fun a ↦ a) n77_m9_tgtJ θ1 θ2)
    (hQ : n77_q10_T308F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI θ3 θ4)
    (he1 : -360 ≤ e1) (he2 : e2 ≤ 360) (he3 : -360 ≤ e3) (he4 : e4 ≤ 360)
    {a : ℝ} (haP : a ∈ SP) (haQ : a ∈ SQ) {θm θp : ℝ} (hm : θm ∈ Icc θ1 θ2)
    (hp : θp ∈ Icc θ3 θ4) (hm1 : n77_q10_hd e1 ≤ θm) (hm2 : θm + π ≤ n77_q10_hd e2)
    (hp1 : n77_q10_hd e3 ≤ θp) (hp2 : θp + π ≤ n77_q10_hd e4) :
    n77_q13_JumpC a θm θp := by
  have hpi := Real.pi_pos
  obtain ⟨x1, A1, B1c, t1, hx1, -, -, -, -, hF⟩ := hP7
  obtain ⟨x2, A2, B2c, t2, hx2, -, -, -, -, hG⟩ := hQ7
  obtain ⟨hFd, hFr, -, -⟩ := hF a haP
  obtain ⟨hGd, hGr, -, -⟩ := hG a haQ
  obtain ⟨Aa, σ1, R1, -, hσ1, hR1, hA⟩ := hP
  obtain ⟨Ab, σ2, R2, -, hσ2, hR2, hB⟩ := hQ
  obtain ⟨B1, hB1d, hB1s, -, hB1e, -⟩ := hA a haP
  obtain ⟨B2, hB2d, hB2s, -, hB2e, -⟩ := hB a haQ
  set R := min (min R1 R2) (min (2 * π * x1) (2 * π * x2))
  have hR : 0 < R := lt_min (lt_min hR1 hR2) (lt_min (by positivity) (by positivity))
  set D : ℂ → ℂ := fun t ↦ n77_q10_Fp P a (I * t / (2 * π)) -
    n77_q10_Fp Q (a + 1) (I * t / (2 * π))
  have hsecP : ∀ t ∈ n77_q13_ovl R θm θp, I * t / (2 * π) ∈ n77_q10_sec x1 e1 e2 :=
    fun t ht ↦ n77_q10_disc_sec he1 he2 hR ((min_le_right _ _).trans (min_le_left _ _)) hm1 hm2
      ht.1
  have hsecQ : ∀ t ∈ n77_q13_ovl R θm θp, I * t / (2 * π) ∈ n77_q10_sec x2 e3 e4 :=
    fun t ht ↦ n77_q10_disc_sec he3 he4 hR ((min_le_right _ _).trans (min_le_right _ _)) hp1 hp2
      ht.2
  have hL : Differentiable ℂ (fun t : ℂ ↦ I * t / (2 * π)) := by fun_prop
  refine ⟨R, hR, D, ?_, ?_, ?_⟩
  · exact (hFd.comp hL.differentiableOn hsecP).sub (hGd.comp hL.differentiableOn hsecQ)
  · intro x hx ht
    have hP1 := hsecP _ ht
    have hQ1 := hsecQ _ ht
    rw [n77_q10_it_t] at hP1 hQ1
    have n1 := hP1.2.1; have n2 := hQ1.2.1
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le] at n1 n2
    simp only [D, n77_q10_it_t]
    rw [hFr x hx n1, hGr x hx n2, n77_m9_tgtJ, n77_m9_tgtJI]
    ring
  · intro ρ hρ Bm Bp hBm hBp hsm hsp t ht
    have dm : cexp (-(θm * I)) * t ∈ borelDisc R1 :=
      n77_q13_disc_mono hR ((min_le_left _ _).trans (min_le_left _ _)) ht.1
    have dp : cexp (-(θp * I)) * t ∈ borelDisc R2 :=
      n77_q13_disc_mono hR ((min_le_left _ _).trans (min_le_right _ _)) ht.2
    rw [n77_q13_bs_eq hσ1 hρ hm hB1d hB1s hBm hsm, n77_q13_bs_eq hσ2 hρ hp hB2d hB2s hBp hsp,
      ← hB1e θm hm t dm, ← hB2e θp hp t dp]

/-- The conclusion of Theorem 317 (2) at `a` for `(θ₋, θ₊)`: the jump on the overlap,
`I(a/b) ≠ 0` at small real `x > 0`, and the singularity in the closed sector. -/
def n77_q13_T317C (a θm θp : ℝ) : Prop :=
  n77_q13_JumpC a θm θp ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ → n29_FI (π / 18) x ((a : ℂ) / z9_b x) ≠ 0) ∧
    n77_q13_NoCont a θm θp

lemma n77_q13_T317C_hd {P Q : List (ℤ × ℤ × ℤ)} {SP SQ : Set ℝ} {e1 e2 e3 e4 u1 u2 u3 u4 m c p : ℤ}
    (hP7 : n77_q10_T307F P SP (fun a ↦ a) n77_m9_tgtJ e1 e2)
    (hQ7 : n77_q10_T307F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI e3 e4)
    (hP : n77_q10_T308F P SP (fun a ↦ a) n77_m9_tgtJ (n77_q10_hd u1) (n77_q10_hd u2))
    (hQ : n77_q10_T308F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI (n77_q10_hd u3) (n77_q10_hd u4))
    (he1 : -360 ≤ e1) (he2 : e2 ≤ 360) (he3 : -360 ≤ e3) (he4 : e4 ≤ 360)
    {a : ℝ} (haP : a ∈ SP) (haQ : a ∈ SQ) (ha0 : 0 < a) (ha1 : a < 1) (hm1 : u1 ≤ m)
    (hm2 : m ≤ u2) (hp1 : u3 ≤ p) (hp2 : p ≤ u4) (h0 : -360 < m) (h1 : m ≤ c) (h2 : c ≤ p)
    (h3 : p < 0) (h4 : c - m ≤ 180) (h5 : p - c ≤ 180) (k1 : e1 ≤ m) (k2 : m + 360 ≤ e2)
    (k3 : e3 ≤ p) (k4 : p + 360 ≤ e4) :
    n77_q13_T317C a (n77_q10_hd m) (n77_q10_hd p) := by
  obtain ⟨-, hI, hS⟩ := n77_q13_T317_hd hP hQ haP haQ ha0 ha1 hm1 hm2 hp1 hp2 h0 h1 h2 h3 h4 h5
  refine ⟨n77_q13_jumpC_of hP7 hQ7 hP hQ he1 he2 he3 he4 haP haQ
    ⟨n77_q10_hd_le hm1, n77_q10_hd_le hm2⟩ ⟨n77_q10_hd_le hp1, n77_q10_hd_le hp2⟩
    (n77_q10_hd_le k1) ?_ (n77_q10_hd_le k3) ?_, hI, hS⟩
  · rw [← n77_q10_hd_360, ← n77_q10_hd_add]; exact n77_q10_hd_le k2
  · rw [← n77_q10_hd_360, ← n77_q10_hd_add]; exact n77_q10_hd_le k4

/-- **v280 Theorem 317 (2)**: for every `a ∈ [0.05, 0.55]`, with `(θ₋, θ₊) = (−150°, −25°)` on
`[0.05, 0.12]`, `(−110°, −20°)` on `[0.12, 0.22]`, `(−70°, −15°)` on `[0.20, 0.40]` and
`(−45°, −13°)` on `[0.35, 0.55]`, there is `R > 0` such that for every `t ∈ C_R(θ₋) ∩ C_R(θ₊)`
and all Borel continuations `B_±` of `Σ c_k(z)ξᵏ/k!` along `θ_±`,
`𝒮_{θ₋}[B₋](t) − 𝒮_{θ₊}[B₊](t) = D(t)`, where `D` is holomorphic on the overlap and equals
`iPe^{−πia}I(a/b)` at real `x > 0`; `I(a/b) ≠ 0` for small real `x > 0`; and `B(z; ·)` has no
continuation of exponential type to a neighbourhood of the closed sector `θ₋ ≤ arg ξ ≤ θ₊`.
Scope: `iPe^{−πia}I(a/b)` off the real axis is its continuation `D = F_J − F_{J−I}` (patch
functions of Theorem 316 (2)); the corrected pair `(−45°, −13°)` is used; "at least one
singularity in the open sector" is the non-existence of a continuation of exponential type to a
neighbourhood of the closed sector; supersedes `n77_q13_thm317_two` (small real `x` only).
[formalises: v280 Theorem 317 (2)] -/
theorem n77_q13_thm317_twoC :
    (∀ a : ℝ, 1 / 20 ≤ a → a ≤ 3 / 25 →
      n77_q13_T317C a (n77_m9_deg (-150)) (n77_m9_deg (-25))) ∧
    (∀ a : ℝ, 3 / 25 ≤ a → a ≤ 11 / 50 →
      n77_q13_T317C a (n77_m9_deg (-110)) (n77_m9_deg (-20))) ∧
    (∀ a : ℝ, 1 / 5 ≤ a → a ≤ 2 / 5 → n77_q13_T317C a (n77_m9_deg (-70)) (n77_m9_deg (-15))) ∧
    (∀ a : ℝ, 7 / 20 ≤ a → a ≤ 11 / 20 →
      n77_q13_T317C a (n77_m9_deg (-45)) (n77_m9_deg (-13))) := by
  have hJ1 := n77_q10_T308FJ1; have hJ2 := n77_q10_T308FJ2
  have hJ3 := n77_q10_T308FJ3; have hJ4 := n77_q10_T308FJ4
  have hI1 := n77_q13_T308FJI1; have hI2 := n77_q13_T308FJI2
  have hI3 := n77_q13_T308FJI3; have hI4 := n77_q13_T308FJI4
  simp only [← n77_q10_hd_deg] at hJ1 hJ2 hJ3 hJ4 hI1 hI2 hI3 hI4 ⊢
  refine ⟨fun a h1 h2 ↦ ?_, fun a h1 h2 ↦ ?_, fun a h1 h2 ↦ ?_, fun a h1 h2 ↦ ?_⟩
  · exact n77_q13_T317C_hd (c := -175) n77_q10_T307FJ1 n77_q13_T307FJI1 hJ1 hI1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨h1, h2⟩
      ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact n77_q13_T317C_hd (c := 2 * -20) n77_q10_T307FJ2 n77_q13_T307FJI2 hJ2 hI2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by linarith, h2⟩
      ⟨h1, by linarith⟩ (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases le_total a (3 / 10) with ha | ha
    · exact n77_q13_T317C_hd (c := 2 * -15) n77_q10_T307FJ3 n77_q13_T307FJI2 hJ3 hI2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨h1, h2⟩
        ⟨by linarith, ha⟩ (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact n77_q13_T317C_hd (c := 2 * -15) n77_q10_T307FJ3 n77_q13_T307FJI3 hJ3 hI3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨h1, h2⟩
        ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases le_total a (11 / 25) with ha | ha
    · exact n77_q13_T317C_hd (c := 2 * -13) n77_q10_T307FJ4 n77_q13_T307FJI3 hJ4 hI3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨h1, by linarith⟩
        ⟨by linarith, ha⟩ (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact n77_q13_T317C_hd (c := 2 * -13) n77_q10_T307FJ4 n77_q13_T307FJI4 hJ4 hI4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨h1, by linarith⟩
        ⟨by linarith, h2⟩ (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MockTheta.N77
