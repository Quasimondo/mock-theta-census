module

public import MockTheta.N73DNuOne
import Mathlib.Tactic

/-!
# The constants `κ_y`, `κ`, `κ♮` of Lemmas P59, P50, P55 (v83, v87, v88, v91)

The proof of Theorem 89 (`n73d_T89_core`) shows, for any constant `κ` with
`𝒦_y[n_P] = κ·n_Q`, that `λ = xκ(−E; Q)∞/(w̃P; P²)∞` equals `1` (step 4: `L_E·C = −(1 − λ)` and
Lemma P60). `n73d_lam_one` repeats that argument and keeps the conclusion `λ = 1`; so
`κ_y = (w̃P; P²)∞/(x·(−E; Q)∞)` (the closed form of v91, `n73d_kappa_y`). At `c₀ = 0` and
`c₀ = −x/2` the forms of v83 and v87 follow by Jacobi's imaginary transformation of `j(−1; Q)`,
`j(−R; Q)` (`n73d_jt`) and of the eta function (`n73d_eta`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x c₀ : ℂ} {δ h₀ : ℝ}

/-- **`λ = 1`** (step 4 of the proof of Theorem 89 of v88): if `𝒦_y[n_P] = κ·n_Q` off the two
cosets, then `x·κ·(−E; Q)∞ = (w̃P; P²)∞`. -/
theorem n73d_lam_one (hx : x.im < 0) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k)
    (hs : ∀ n : ℕ, 1 + -(n73e_wt x c₀ * n73e_P x) * (n73e_P x ^ 2) ^ n ≠ 0) {κ : ℂ}
    (hK : ∀ a, a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)))
    {α : ℂ} (hα : α ∉ n73d_L x 0) :
    x * κ * qPochhammerInf (-n73e_E c₀) (n73e_Q x) =
      qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) := by
  have hx' : x.im ≠ 0 := hx.ne
  obtain ⟨t, ht, hα'⟩ := n73d_other_dir hx α
  set α' := α + t
  set lam := x * κ * qPochhammerInf (-n73e_E c₀) (n73e_Q x) /
    qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2)
  set S := n73d_L x (1 / 2 - α)
  set S' := n73d_L x (1 / 2 - α')
  have hSS : ∀ p, p ∈ S → p ∉ S' := by
    rintro p ⟨m, n, hm⟩ ⟨m', n', hm'⟩
    have hd : α' = α + t := rfl
    exact ht ⟨m' - m, n' - n, by push_cast; linear_combination hm' - hm - hd⟩
  set C : ℂ → ℂ := fun a ↦ n73d_D x c₀ δ h₀ α a - (1 - lam) * n73d_F x c₀ α a
  set C' : ℂ → ℂ := fun a ↦ n73d_D x c₀ δ h₀ α' a - (1 - lam) * n73d_F x c₀ α' a
  have hCd : ∀ a, a ∉ S → DifferentiableAt ℂ C a := fun a h ↦
    (n73d_D_diff hx ha hα h).sub ((n73d_F_diff hx hα h).const_mul _)
  have hCd' : ∀ a, a ∉ S' → DifferentiableAt ℂ C' a := fun a h ↦
    (n73d_D_diff hx ha hα' h).sub ((n73d_F_diff hx hα' h).const_mul _)
  have hCC : ∀ a, a ∉ S → a ∉ S' → a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      C a = C' a := by
    intro a h1 h2 h3 h4
    have := n73d_D_sub (δ := δ) (h₀ := h₀) hx hE hs hK hα hα' h1 h2 h3 h4
    simp only [C, C']
    linear_combination this
  -- the extension
  classical
  set Ch : ℂ → ℂ := fun a ↦ if a ∈ S then C' a else C a
  have hChd : Differentiable ℂ Ch := by
    intro p
    by_cases hp : p ∈ S
    · have hp' := hSS p hp
      have hev : Ch =ᶠ[𝓝 p] C' := by
        have h1 := n73d_L_eventually hx' (1 / 2 - α) p
        have h2 := n73d_L_eventually hx' (1 / 2 - α') p
        have h3 := n73d_L_eventually hx' (1 / 2) p
        have h4 := n73d_L_eventually hx' (c₀ + 1 / 2) p
        have h5 := eventually_nhdsWithin_iff.1 (h1.and (h2.and (h3.and h4)))
        filter_upwards [h5] with a ha
        by_cases hap : a = p
        · rw [hap]
          change (if p ∈ S then C' p else C p) = C' p
          rw [ite_cond_eq_true _ _ (eq_true hp)]
        · obtain ⟨a1, a2, a3, a4⟩ := ha hap
          change (if a ∈ S then C' a else C a) = C' a
          rw [ite_cond_eq_false _ _ (eq_false a1)]
          exact hCC a a1 a2 a3 a4
      exact (hCd' p hp').congr_of_eventuallyEq hev
    · have hev : Ch =ᶠ[𝓝 p] C := by
        filter_upwards [n73d_L_eventually_nhds hx' hp] with a ha
        change (if a ∈ S then C' a else C a) = C a
        rw [ite_cond_eq_false _ _ (eq_false ha)]
      exact (hCd p hp).congr_of_eventuallyEq hev
  have hChS : ∀ a, a ∉ S → Ch a = C a := fun a h ↦ by
    change (if a ∈ S then C' a else C a) = C a
    rw [ite_cond_eq_false _ _ (eq_false h)]
  -- the period
  have hper : ∀ a, Ch (a + 1) = Ch a := by
    refine n73d_eq_of_countable (hChd.continuous.comp (continuous_id.add continuous_const))
      hChd.continuous
      (n73d_L_countable x (1 / 2 - α)) fun a h ↦ ?_
    simp only [hChS _ h, hChS _ (n73d_L_add_one h)]
    simp only [C, n73d_D, n73d_F, n73d_exp_add_one]
    rw [n73d_Phi_period hx ha hs hα h]
  -- the equation
  have hL : ∀ a, n73e_LE x c₀ Ch a = -(1 - lam) := by
    have hcont : Continuous fun a ↦ n73e_LE x c₀ Ch a := by
      unfold n73e_LE
      have := hChd.continuous
      fun_prop
    refine n73d_eq_of_countable hcont continuous_const (n73d_L_countable x (1 / 2 - α))
      fun a h ↦ ?_
    have hF := n73d_LE_F (c₀ := c₀) hx hE hα h
    have hPh := n73d_LE_Phi hx ha hP (n73d_g x c₀ (cexp (2 * π * I * α / x))) a
    unfold n73e_LE at hF hPh ⊢
    rw [hChS _ h, hChS _ (n73d_L_add_x h), hChS _ (n73d_L_add_two_x h)]
    simp only [C, n73d_D]
    linear_combination (1 - (1 - lam)) * hF - hPh
  obtain ⟨hγ, h0⟩ := n73d_vanish hx hE hChd hper hL
  have hlam : 1 - lam = 0 := by linear_combination -hγ
  have hW := n73d_PW_ne hx hs
  have : lam = 1 := by linear_combination -hlam
  simp only [lam] at this
  field_simp at this
  linear_combination this

/-- `j(−1; Q) = 2(−Q; Q)∞²·(Q; Q)∞`. -/
lemma n73d_j_neg_one (hx : x.im < 0) :
    jTheta (n73e_Q x) (-1) = 2 * qPochhammerInf (-n73e_Q x) (n73e_Q x) ^ 2 *
      qPochhammerInf (n73e_Q x) (n73e_Q x) := by
  rw [jTheta, QSeries.Analytic.qPochhammerInf_eq_one_sub_mul (-1) (n73d_norm_Q hx),
    show n73e_Q x / -1 = -n73e_Q x by ring, show (-1 : ℂ) * n73e_Q x = -n73e_Q x by ring]
  ring

/-- `j(P; P²) = (P; P²)∞²·(P²; P²)∞`. -/
lemma n73d_j_P (x : ℂ) :
    jTheta (n73e_P x ^ 2) (n73e_P x) = qPochhammerInf (n73e_P x) (n73e_P x ^ 2) ^ 2 *
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) := by
  rw [jTheta, show n73e_P x ^ 2 / n73e_P x = n73e_P x by field_simp [n73e_P_ne]]
  ring

/-- **The constant of Lemma P50** (v83): `(P; P²)∞/(x·(−1; Q)∞) = x·κ₊·(−Q; Q)∞·J_Q³/(Π·J_B³)`,
`J_Q = (Q; Q)∞`, `J_B = (P²; P²)∞`, `Π = (P; P²)∞`; by `j(−1; Q) = (ix)^{−1/2}e^{πix/4}j(P; P²)`
and the eta transformation. -/
theorem n73d_kap0_eq (hx : x.im < 0) :
    qPochhammerInf (n73e_P x) (n73e_P x ^ 2) / (x * qPochhammerInf (-1) (n73e_Q x)) =
      x * n27_kapP x * qPochhammerInf (-n73e_Q x) (n73e_Q x) *
        qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
        (qPochhammerInf (n73e_P x) (n73e_P x ^ 2) *
          qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  have hP : ‖n73e_P x‖ < 1 := by
    rw [norm_pow] at hP2; nlinarith [norm_nonneg (n73e_P x)]
  have hjt := n73d_jt hx (1 / 2)
  rw [show cexp (2 * π * I * (1 / 2)) = -1 by
      rw [show 2 * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I],
    show cexp (2 * π * I * (1 / 2) / x) = n73e_P x by rw [n73e_P]; congr 1; ring,
    n73d_j_neg_one hx, n73d_j_P, n73d_eta hx] at hjt
  have hsr := n73d_cr hx0
  have hr2 := n73d_r2 x
  have hm1 : qPochhammerInf (-1) (n73e_Q x) = 2 * qPochhammerInf (-n73e_Q x) (n73e_Q x) := by
    rw [QSeries.Analytic.qPochhammerInf_eq_one_sub_mul (-1) hQ,
      show (-1 : ℂ) * n73e_Q x = -n73e_Q x by ring]
    ring
  have hg : cexp (π * I * (1 / 2 - 1 / 2 + x / 2) ^ 2 / x) * n27_Qp x (5 / 24) *
      n27_Pp x (-(1 / 6)) = cexp (-(π * I / (12 * x))) ^ 2 * cexp (-(π * I * x / 12)) ^ 2 := by
    unfold n27_Qp n27_Pp
    simp only [← Complex.exp_add, sq]
    congr 1; field_simp; ring
  have hPi := n20c_Pinf_ne_zero hP2 hP
  have hJB := qPochhammerInf_self_ne_zero hP2
  have hQm : qPochhammerInf (-n73e_Q x) (n73e_Q x) ≠ 0 :=
    n20c_Pinf_ne_zero hQ (by rwa [norm_neg])
  rw [hm1, div_eq_div_iff (mul_ne_zero hx0 (mul_ne_zero two_ne_zero hQm))
    (mul_ne_zero hPi (pow_ne_zero 3 hJB)), n73d_eta hx, n27_kapP]
  set s := (I * x) ^ (-(1 / 2) : ℂ)
  set r := (I * x) ^ (1 / 2 : ℂ)
  set g := cexp (π * I * (1 / 2 - 1 / 2 + x / 2) ^ 2 / x)
  set e1 := cexp (-(π * I / (12 * x)))
  set e2 := cexp (-(π * I * x / 12))
  set Qp := n27_Qp x (5 / 24)
  set Pp := n27_Pp x (-(1 / 6))
  set Pi := qPochhammerInf (n73e_P x) (n73e_P x ^ 2)
  set PQ := qPochhammerInf (-n73e_Q x) (n73e_Q x)
  set JQ := qPochhammerInf (n73e_Q x) (n73e_Q x)
  have key : r ^ 2 + x ^ 2 * s ^ 2 = 0 := by
    linear_combination (1 + I * x * s ^ 2) * hr2 - I * x * (1 + s * r) * hsr + x ^ 2 * s ^ 2 * I_sq
  linear_combination (x ^ 2 * s * Qp * Pp * JQ ^ 2) * hjt +
    (Pi ^ 2 * r * e1 * e2 * JQ ^ 3 * x ^ 2 * s ^ 2) * hg +
    Pi ^ 2 * r * e1 * e2 * JQ ^ 3 * e1 ^ 2 * e2 ^ 2 * key

/-- **`κ_y` in closed form** (Lemma P59 of v88 with the value of v91): for `Im x < 0`,
`κ̂ > −½` and `y ∉ q^ℕ`, `𝒦_y[n_P] = κ_y·n_Q` off `½ + ℤ + xℤ` with
`κ_y = (w̃P; P²)∞/(x·(−E; Q)∞)`. -/
theorem n73d_kappa_y (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) :
    ∀ a, a ∉ n73d_L x (1 / 2) → n73e_K x c₀ (n73d_nP x c₀) a =
      qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) /
        (x * qPochhammerInf (-n73e_E c₀) (n73e_Q x)) * n73d_nQ x c₀ (cexp (2 * π * I * a)) := by
  obtain ⟨κ, h⟩ := n73d_K_nQ hx c₀
  obtain ⟨δ, h₀, ha⟩ := n73e_adm_of_kh hx c₀ hk
  have hE := n73d_hE_of hx hk hy
  have hl := n73d_lam_one hx ha (n73d_hP_of hy) hE (n73d_hs_of hx hk hy)
    (fun a h1 _ ↦ h a h1) (n73d_half_notMem_L hx)
  have hPE := n73d_PE_ne hx hE
  have hx0 := n27_x_ne_zero hx
  have hκ : κ = qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) /
      (x * qPochhammerInf (-n73e_E c₀) (n73e_Q x)) := by
    rw [eq_div_iff (mul_ne_zero hx0 hPE)]; linear_combination hl
  intro a ha'
  rw [h a ha', hκ]

/-- `j(−R; Q) = (−R; Q)∞²·(Q; Q)∞`, `R = e^{−πix}`, `Q = R²`. -/
lemma n73d_j_negR (x : ℂ) :
    jTheta (n73e_Q x) (-cexp (-(π * I * x))) =
      qPochhammerInf (-cexp (-(π * I * x))) (n73e_Q x) ^ 2 *
        qPochhammerInf (n73e_Q x) (n73e_Q x) := by
  rw [jTheta, show n73e_Q x / -cexp (-(π * I * x)) = -cexp (-(π * I * x)) by
    rw [n73e_Q, div_neg, neg_inj, div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
    congr 1; ring]
  ring

/-- `j(−P; P²) = (−P; P²)∞²·(P²; P²)∞`. -/
lemma n73d_j_negP (x : ℂ) :
    jTheta (n73e_P x ^ 2) (-n73e_P x) = qPochhammerInf (-n73e_P x) (n73e_P x ^ 2) ^ 2 *
      qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) := by
  rw [jTheta, show n73e_P x ^ 2 / -n73e_P x = -n73e_P x by field_simp [n73e_P_ne]]
  ring

/-- **The constant of Lemma P55** (v87): `(−P; P²)∞/(x·(−R; Q)∞) = x·ρ₊·Π_R·J_Q³/(Π_P·J_{P²}³)`,
`R = e^{−πix}`, `Π_R = (−R; Q)∞`, `Π_P = (−P; P²)∞`, `ρ₊ = −(ix)^{−1/2}(R/P)^{1/6}`
(`n26_t84_rho (−x)`, `u = −x`); by `j(−R; Q) = (ix)^{−1/2}j(−P; P²)` and the eta
transformation. -/
theorem n73d_kapN_eq (hx : x.im < 0) :
    qPochhammerInf (-n73e_P x) (n73e_P x ^ 2) /
        (x * qPochhammerInf (-cexp (-(π * I * x))) (n73e_Q x)) =
      x * N26.n26_t84_rho (-x) * qPochhammerInf (-cexp (-(π * I * x))) (n73e_Q x) *
        qPochhammerInf (n73e_Q x) (n73e_Q x) ^ 3 /
        (qPochhammerInf (-n73e_P x) (n73e_P x ^ 2) *
          qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) ^ 3) := by
  have hx0 := n27_x_ne_zero hx
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  have hP : ‖n73e_P x‖ < 1 := by
    rw [norm_pow] at hP2; nlinarith [norm_nonneg (n73e_P x)]
  have hR : ‖cexp (-(π * I * x))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp only [neg_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_im]
    nlinarith [Real.pi_pos]
  have hjt := n73d_jt hx (1 / 2 - x / 2)
  rw [show cexp (2 * π * I * (1 / 2 - x / 2)) = -cexp (-(π * I * x)) by
      rw [show 2 * π * I * (1 / 2 - x / 2) = π * I + -(π * I * x) by ring, Complex.exp_add,
        Complex.exp_pi_mul_I]; ring,
    show cexp (2 * π * I * (1 / 2 - x / 2) / x) = -n73e_P x by
      rw [n73e_P, show 2 * π * I * (1 / 2 - x / 2) / x = π * I / x + -(π * I) by field_simp; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring,
    n73d_j_negR, n73d_j_negP, n73d_eta hx,
    show (1 / 2 - x / 2 - 1 / 2 + x / 2 : ℂ) = 0 by ring] at hjt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at hjt
  have hsr := n73d_cr hx0
  have hr2 := n73d_r2 x
  have hg : cexp (π * I * (-x + 1 / -x) / 6) =
      cexp (-(π * I / (12 * x))) ^ 2 * cexp (-(π * I * x / 12)) ^ 2 := by
    simp only [← Complex.exp_add, sq]
    congr 1; field_simp; ring
  have hPi := n20c_Pinf_ne_zero (a := -n73e_P x) hP2 (by rwa [norm_neg])
  have hJB := qPochhammerInf_self_ne_zero hP2
  have hQm : qPochhammerInf (-cexp (-(π * I * x))) (n73e_Q x) ≠ 0 :=
    n20c_Pinf_ne_zero hQ (by rwa [norm_neg])
  rw [div_eq_div_iff (mul_ne_zero hx0 hQm) (mul_ne_zero hPi (pow_ne_zero 3 hJB)), n73d_eta hx,
    N26.n26_t84_rho, show -I * -x = I * x by ring]
  set s := (I * x) ^ (-(1 / 2) : ℂ)
  set r := (I * x) ^ (1 / 2 : ℂ)
  set h := cexp (π * I * (-x + 1 / -x) / 6)
  set e1 := cexp (-(π * I / (12 * x)))
  set e2 := cexp (-(π * I * x / 12))
  set Pi := qPochhammerInf (-n73e_P x) (n73e_P x ^ 2)
  set PQ := qPochhammerInf (-cexp (-(π * I * x))) (n73e_Q x)
  set JQ := qPochhammerInf (n73e_Q x) (n73e_Q x)
  have key : r ^ 2 + x ^ 2 * s ^ 2 = 0 := by
    linear_combination (1 + I * x * s ^ 2) * hr2 - I * x * (1 + s * r) * hsr + x ^ 2 * s ^ 2 * I_sq
  linear_combination (x ^ 2 * s * h * JQ ^ 2) * hjt +
    (Pi ^ 2 * r * e1 * e2 * JQ ^ 3 * x ^ 2 * s ^ 2) * hg +
    Pi ^ 2 * r * e1 * e2 * JQ ^ 3 * e1 ^ 2 * e2 ^ 2 * key

end MockTheta.N73
