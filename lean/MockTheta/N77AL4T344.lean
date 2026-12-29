module

public import MockTheta.N77AL4Ser
public import MockTheta.N77AL4Cont
public import MockTheta.N77AL4Alg
import Mathlib.Tactic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Theorem 344 (ii), (iii) of v293: the fixed point `y = −q^{1/2}`

Notation of v293 §0, §4 and of `MockTheta.N77AL4Ser`: `c₀ = −x/2` (`w̃ = −1`), `a₁ = 1`,
`h = Q^{1/2}`, `L`, `G`, `H`, `A`, `B`, `U₀`, `U₁` (`n77_al4_U0`, `n77_al4_U1`),
`λ(τ) = e^{−3πiτ/8}·L(−e^{−πiτ})` (`n77_al4_lam`), `c(x) = e^{πi/4}x^{−1/2}` (`eichlerC`), the
kernel integrals `J₀(·) = J(·; −1)` of v56 (`N27.n27_J x (−1) η`).

* `n77_al4_iii_ball`: the first equality of (iii) at `h = Q^{1/2}` for `x` in a ball around `1`
  below the axis (Corollary 162 (b), the kernel integrals continued below the axis,
  `N77.n77_al4_cont`, Theorem 344 (i), Theorem 342 at `q = −P` and the `η`-identities);
* `n77_al4_F_zero`, `n77_al4_theorem344_iii`: **Theorem 344 (iii)** on the unit disc (identity
  theorem in `h`);
* `n77_al4_theorem344_ii`: **Theorem 344 (ii)**, for all `Im x < 0` and all lines `η ∈ (−½, 0)`;
* `n77_al4_theorem344`: **Theorem 344**, all three parts.
-/

@[expose] public section

open Complex Set Filter Topology Metric Matrix
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N26 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N60
  MockTheta.N73 QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-- `λ(τ) = e^{−3πiτ/8}·L(−e^{−πiτ})` (v293, Theorem 344 (ii)). -/
def n77_al4_lam (τ : ℂ) : ℂ := cexp (-(3 * π * I * τ / 8)) * n77_al2_L (-cexp (-(π * I * τ)))

lemma n77_al4_lam_x (x : ℂ) :
    n77_al4_lam x = n27_Qp x (3 / 16) * n77_al2_L (-n27_Qp x (1 / 2)) := by
  rw [n77_al4_lam, n27_Qp, n27_Qp]
  congr 3 <;> ring_nf

lemma n77_al4_lam_inv (hx0 : x ≠ 0) :
    n77_al4_lam (-1 / x) = n27_Pp x (3 / 8) * n77_al2_L (-n27_P x) := by
  rw [n77_al4_lam, n27_Pp, n27_P]
  congr 3
  · field_simp
  · field_simp

/-- The data of Corollary 162 (b) at `a₁ = 1`, `c₀ = −x/2` on the line `η ∈ (−½, 0)`:
`Q^{1/2}H·J₀(1/b) − G·J₀((1 + x)/b) = b·[r̂₀𝒜 + C_{−1}(1)·Q^{3/8}(Q; Q)_∞]`. -/
lemma n77_al4_cor (hx : x.im < 0) {η : ℝ} (hη : -(1 / 2) < η) (hη2 : η < 0) :
    n27_Qp x (1 / 2) * n77_al2_H (n27_Q x) * n27_J x (-1) η (1 / n27_b x) -
        n77_al2_G (n27_Q x) * n27_J x (-1) η ((1 + x) / n27_b x) =
      n27_b x * (n27_rhat x (-x / 2) 1 * n77_al1_calA x (-x / 2) 1 +
        n27_Cof x (n27_rho x (-1)) 1 * (n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞)) := by
  have him : (-x / 2).im / x.im = -(1 / 2) := by
    rw [show (-x / 2).im = -(x.im / 2) by simp only [neg_div, neg_im, div_ofNat_im]]
    field_simp [hx.ne]
  have hω : ∀ k : ℕ, cexp (2 * π * I * (-x / 2) / x) * n27_P x ^ (2 * k + 1) ≠ 1 := by
    intro k h
    rw [n28_exp_half hx] at h
    have hn : ‖-1 * n27_P x ^ (2 * k + 1)‖ < 1 := by
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (n27_red_norm_P_lt_one hx) (by omega)
    rw [h, norm_one] at hn
    exact lt_irrefl _ hn
  have hcor := n77_al1_cor162b hx 1 (-x / 2) (η := η) (by linarith) (by linarith)
    (by rw [him]; linarith) (by rw [him]; linarith) hω
  have e1 : cexp (-(2 * π * I * 1)) = 1 := by
    rw [show -(2 * π * I * 1) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  have e2 : cexp (-(π * I * 1)) = -1 := by
    rw [mul_one, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e3 : cexp (-(2 * π * I * (1 + x))) = n27_Q x := by
    rw [n77_al1_exp_shift, e1, mul_one]
  rw [n28_exp_half hx, e1, e2, e3, n77_al2_NQ_one, n77_al2_NQ_Q] at hcor
  linear_combination hcor

/-- **The first equality of Theorem 344 (iii) near `x = 1`**: for `x` in a ball around `1` with
`Im x < 0`, `𝔣(Q^{1/2}) = 0`. -/
theorem n77_al4_iii_ball : ∃ ε > 0, ∀ x ∈ ball (1 : ℂ) ε, x.im < 0 →
    n77_al4_F (n27_Qp x (1 / 2)) = 0 := by
  obtain ⟨ε, hε, hJ⟩ := n77_al4_cont
  refine ⟨ε, hε, fun x hxb hx ↦ ?_⟩
  obtain ⟨hJ1, hJ2⟩ := hJ x hxb hx
  have hx0 := n27_x_ne_zero hx
  have hxp : 0 < (1 / x).im := by
    rw [one_div, Complex.inv_im, neg_div, lt_neg, neg_zero]
    exact div_neg_of_neg_of_pos hx (Complex.normSq_pos.2 hx0)
  set w := n27_Qp x (1 / 240) with hw
  set v := n27_Pp x (1 / 240) with hv
  have qp : ∀ (k : ℕ) (c : ℂ), c = k / 240 → n27_Qp x c = w ^ k := fun k c hc ↦
    n77_al2_Qp_pow x k hc
  have pp : ∀ (k : ℕ) (c : ℂ), c = k / 240 → n27_Pp x c = v ^ k := fun k c hc ↦
    n77_al2_Pp_pow x k hc
  set k : ℂ := ((2 / √5 : ℝ) : ℂ) with hk
  set s1 : ℂ := ((Real.sin (π / 5) : ℝ) : ℂ) with hs1
  set s2 : ℂ := ((Real.sin (2 * π / 5) : ℝ) : ℂ) with hs2
  set gp := rrG (1 / x) with hgp
  set hp := rrH (1 / x) with hhp
  -- the S-law of the Rogers–Ramanujan pair at `τ = 1/x` (as in `n77_al2_rel_ball`)
  have hRG := rrG_S hxp
  have hRH := rrH_S hxp
  rw [show -1 / (1 / x) = -x by field_simp, n77_al2_cos_tenth, n77_al2_cos_three_tenth]
    at hRG hRH
  rw [← hs1, ← hs2, ← hgp, ← hhp] at hRG hRH
  have hk' : k = 2 / ((√5 : ℝ) : ℂ) := by rw [hk]; push_cast; ring
  have eG : rrG (-x) = cexp (-(2 * π * I * -x / 60)) * n77_al2_G (n27_Q x) := by
    rw [rrG, n77_al2_qOf_negx]; rfl
  have eH : rrH (-x) = cexp (2 * π * I * (11 * -x) / 60) * n77_al2_H (n27_Q x) := by
    rw [rrH, n77_al2_qOf_negx]; rfl
  have eg : gp = cexp (-(2 * π * I * (1 / x) / 60)) * n77_al2_G (n27_P x ^ 2) := by
    rw [hgp, rrG, n77_al2_qOf_inv hx0]; rfl
  have eh : hp = cexp (2 * π * I * (11 * (1 / x)) / 60) * n77_al2_H (n27_P x ^ 2) := by
    rw [hhp, rrH, n77_al2_qOf_inv hx0]; rfl
  have hG : n77_al2_G (n27_Q x) = w ^ 4 * (k * (s2 * gp + s1 * hp)) := by
    have e : w ^ 4 * cexp (-(2 * π * I * -x / 60)) = 1 := by
      rw [← qp 4 (1 / 60) (by norm_num), n27_Qp, ← Complex.exp_add]
      convert Complex.exp_zero using 2; ring
    calc n77_al2_G (n27_Q x) = (w ^ 4 * cexp (-(2 * π * I * -x / 60))) * n77_al2_G (n27_Q x) := by
          rw [e, one_mul]
      _ = w ^ 4 * rrG (-x) := by rw [eG]; ring
      _ = _ := by rw [hRG, hk']
  have hH : w ^ 44 * n77_al2_H (n27_Q x) = k * (s1 * gp - s2 * hp) := by
    have e : w ^ 44 = cexp (2 * π * I * (11 * -x) / 60) := by
      rw [← qp 44 (11 / 60) (by norm_num), n27_Qp]; congr 1; ring
    rw [e, ← eH, hRH, hk']
  have hgp' : v ^ 8 * gp = n77_al2_G (n27_P x ^ 2) := by
    have e : v ^ 8 * cexp (-(2 * π * I * (1 / x) / 60)) = 1 := by
      rw [← pp 8 (1 / 30) (by norm_num), n27_Pp, ← Complex.exp_add]
      convert Complex.exp_zero using 2; field_simp; ring
    rw [eg, ← mul_assoc, e, one_mul]
  have hhp' : hp = v ^ 88 * n77_al2_H (n27_P x ^ 2) := by
    have e : v ^ 88 = cexp (2 * π * I * (11 * (1 / x)) / 60) := by
      rw [← pp 88 (11 / 30) (by norm_num), n27_Pp]; congr 1; field_simp; ring
    rw [eh, e]
  have hsin : k ^ 2 * (s1 ^ 2 + s2 ^ 2) = 1 := by
    have h := MockTheta.N65.n65b_sin_sq
    have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h5' : ((√5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
    have hc : (s1 ^ 2 + s2 ^ 2 : ℂ) = 5 / 4 := by
      have h' := congrArg (fun r : ℝ ↦ (r : ℂ)) h
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_ofNat] at h'
      rw [hs1, hs2]; exact h'
    rw [hc, hk']; field_simp; rw [h5]; norm_num
  -- the kernel integrals
  have hneg := n77_al2_Qp_neg x (1 / 60)
  have hneg19 := n77_al2_Qp_neg x (19 / 60)
  rw [qp 4 (1 / 60) (by norm_num)] at hneg
  rw [qp 76 (19 / 60) (by norm_num)] at hneg19
  rw [pp 10 (1 / 24) (by norm_num)] at hJ1 hJ2
  have hJ1' : I * v ^ 10 * n27_J x (-1) (-(1 / 4)) (1 / n27_b x) =
      n27_b x * w ^ 4 * eichlerP n60a_g n60a_kappa x 0 := by
    linear_combination w ^ 4 * hJ1 - (I * v ^ 10 * n27_J x (-1) (-(1 / 4)) (1 / n27_b x)) * hneg
  have hJ2' : I * v ^ 10 * n27_J x (-1) (-(1 / 4)) ((1 + x) / n27_b x) =
      n27_b x * w ^ 76 * eichlerP n60a_g n60a_kappa x 1 := by
    linear_combination w ^ 76 * hJ2 -
      (I * v ^ 10 * n27_J x (-1) (-(1 / 4)) ((1 + x) / n27_b x)) * hneg19
  have hP0 := n77_al4_P0_below hx
  have hP1 := n77_al4_P1_below hx
  rw [pp 2 (1 / 120) (by norm_num), pp 98 (49 / 120) (by norm_num)] at hP0 hP1
  rw [qp 49 (49 / 240) (by norm_num)] at hP1
  -- Corollary 162 (b), `r̂₀𝒜`, the `η`-quotient
  have hcor := n77_al4_cor hx (η := -(1 / 4)) (by norm_num) (by norm_num)
  rw [qp 90 (3 / 8) (by norm_num)] at hcor
  have hrA := n77_al4_rA hx
  rw [← n77_al1_Q_eq] at hrA
  have hDX := n77_al4_eta hx
  rw [← n77_al1_Q_eq, qp 5 (1 / 48) (by norm_num), pp 10 (1 / 24) (by norm_num)] at hDX
  -- `C_{−1}(1)`, `(Q; Q)_∞`, `(ix)^{−1/2}`, Theorem 342 at `−P`
  have hC : n27_Cof x (n27_rho x (-1)) 1 * (n27_P x ^ 2; n27_P x ^ 2)_∞ =
      v ^ 60 * n77_al2_L (-n27_P x) := by
    rw [n77_al2_theorem344_i hx0, div_mul_cancel₀ _ (n77_al2_PP2_ne hx),
      pp 60 (1 / 4) (by norm_num)]
  have hcp := n77_al2_cpow_I_mul hx
  have hQQ : w ^ 10 * (n27_Q x; n27_Q x)_∞ =
      (I * x) ^ (-(1 / 2) : ℂ) * v ^ 20 * (n27_P x ^ 2; n27_P x ^ 2)_∞ := by
    rw [← qp 10 (1 / 24) (by norm_num), ← pp 20 (1 / 12) (by norm_num)]
    linear_combination (-(I * x) ^ (-(1 / 2) : ℂ)) * n77_al2_eta2 hx -
      (n27_Qp x (1 / 24) * (n27_Q x; n27_Q x)_∞) * hcp
  have hiy : (I * x) ^ (-(1 / 2) : ℂ) = -(I * eichlerC x) := by
    rw [n27_e_cpow_I_mul hx, n27_cc, eichlerC]; ring
  have hL : (n77_al2_H (n27_P x ^ 2) * n73a_falseA (-n27_P x) +
      n77_al2_G (n27_P x ^ 2) * n73a_falseB (-n27_P x)) / 2 = n77_al2_L (-n27_P x) := by
    have h := n77_al2_theorem342 (-n27_P x) (by rw [norm_neg]; exact n27_red_norm_P_lt_one hx)
    rw [neg_sq] at h
    exact h.symm
  have hb : n27_b x ≠ 0 := by rw [n77_al2_b_lower hx]; exact n33_b_ne (n33_lower_slit hx)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have alg := n77_al4_alg hb hw0 (n77_al4_negPP_ne hx) (qp 120 (1 / 2) (by norm_num)) hcor hrA
    hJ1' hJ2' (Ah := n73a_falseA (-n27_Qp x (1 / 2))) (Bh := n73a_falseB (-n27_Qp x (1 / 2)))
    (by linear_combination 2 * hP0) (by linear_combination 2 * hP1) hG hH hgp' hhp'
    hsin hDX hC hQQ hiy hL
  unfold n77_al4_F
  rw [← n77_al1_Q_eq, alg, sub_self]

lemma n77_al4_Qh_deriv (x₀ : ℂ) :
    HasDerivAt (fun y : ℂ ↦ n27_Qp y (1 / 2)) (n27_Qp x₀ (1 / 2) * (-(π * I))) x₀ := by
  have h := ((hasDerivAt_id x₀).const_mul (-(π * I))).cexp
  have e : (fun y : ℂ ↦ n27_Qp y (1 / 2)) = fun y ↦ cexp (-(π * I) * id y) := by
    funext y; rw [n27_Qp]; congr 1; simp only [id]; ring
  rw [e]
  convert h using 1
  rw [n27_Qp]; simp only [id, mul_one]; congr 2; ring

/-- `𝔣 = 0` on the unit disc (identity theorem in `h = Q^{1/2}`). -/
theorem n77_al4_F_zero (h : ℂ) (hh : ‖h‖ < 1) : n77_al4_F h = 0 := by
  obtain ⟨ε, hε, hball⟩ := n77_al4_iii_ball
  set x₀ : ℂ := 1 - ((ε / 2 : ℝ) : ℂ) * I
  have hx₀b : x₀ ∈ ball (1 : ℂ) ε := by
    rw [mem_ball, dist_eq, show x₀ - 1 = -(((ε / 2 : ℝ) : ℂ) * I) by ring, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₀i : x₀.im < 0 := by simp only [x₀, sub_im, one_im, mul_im, ofReal_re, I_im,
    mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_sub, neg_lt_zero]; positivity
  set g : ℂ → ℂ := fun y ↦ n27_Qp y (1 / 2) with hg
  have hev : ∀ᶠ y in 𝓝 x₀, n77_al4_F (g y) = 0 := by
    have ho : IsOpen (ball (1 : ℂ) ε ∩ {y : ℂ | y.im < 0}) :=
      isOpen_ball.inter (isOpen_lt continuous_im continuous_const)
    filter_upwards [ho.mem_nhds ⟨hx₀b, hx₀i⟩] with y hy
    exact hball y hy.1 hy.2
  have hga : AnalyticAt ℂ g x₀ := by
    have : Differentiable ℂ g := by intro y; exact (n77_al4_Qh_deriv y).differentiableAt
    exact this.analyticAt x₀
  have hnc : ¬ ∀ᶠ y in 𝓝 x₀, g y = g x₀ := by
    intro hc
    have h1 : deriv g x₀ = deriv (fun _ : ℂ ↦ g x₀) x₀ :=
      Filter.EventuallyEq.deriv_eq (f := fun _ : ℂ ↦ g x₀) hc
    rw [deriv_const, (n77_al4_Qh_deriv x₀).deriv] at h1
    have h2 : n27_Qp x₀ (1 / 2) ≠ 0 := Complex.exp_ne_zero _
    have h3 : -((π : ℂ) * I) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast
      Real.pi_ne_zero) I_ne_zero)
    exact mul_ne_zero h2 h3 h1
  have hle := (AnalyticAt.eventually_constant_or_nhds_le_map_nhds hga).resolve_left hnc
  have hF0 : n77_al4_F =ᶠ[𝓝 (g x₀)] 0 := hle hev
  have hgx : g x₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (n77_al1_norm_t hx₀i)
  exact (n77_al4_F_diff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hgx hF0 (mem_ball_zero_iff.2 hh)

/-- **Theorem 344 (iii)** (v293): for `|h| < 1` (`h = Q^{1/2}`),
`(−Q; Q)_∞·(Q^{1/2}; Q)_∞·[G(Q)H(Q) + Q^{1/2}G(Q)U₁ − H(Q)U₀] = ½[H(Q)A(−Q^{1/2}) + G(Q)B(−Q^{1/2})]
= L(−Q^{1/2})`, with `Q = h²`.

Scope: the statement of the text in the variable `h = Q^{1/2}` on the unit disc (`Q = h²`,
`U₀`, `U₁` the series `n77_al4_U0 h`, `n77_al4_U1 h` in `h`); the first equality is proved as in
v293 §4 (Corollary 162 (b) with the kernel integrals continued below the axis near `x = 1`,
Theorem 344 (i), Theorem 342 at `q = −P`, then the identity theorem in `h`), the second is
Theorem 342 at `q = −h` (`n77_al2_theorem344_iii_rhs`).
[formalises: v293 Theorem 344 (iii)] -/
theorem n77_al4_theorem344_iii (h : ℂ) (hh : ‖h‖ < 1) :
    (-(h ^ 2); h ^ 2)_∞ * (h; h ^ 2)_∞ * (n77_al2_G (h ^ 2) * n77_al2_H (h ^ 2) +
        h * n77_al2_G (h ^ 2) * n77_al4_U1 h - n77_al2_H (h ^ 2) * n77_al4_U0 h) =
      (n77_al2_H (h ^ 2) * n73a_falseA (-h) + n77_al2_G (h ^ 2) * n73a_falseB (-h)) / 2 ∧
    (n77_al2_H (h ^ 2) * n73a_falseA (-h) + n77_al2_G (h ^ 2) * n73a_falseB (-h)) / 2 =
      n77_al2_L (-h) := by
  refine ⟨?_, n77_al2_theorem344_iii_rhs h hh⟩
  have := n77_al4_F_zero h hh
  rw [n77_al4_F, sub_eq_zero] at this
  exact this

/-- **Theorem 344 (ii)** (v293): for `Im x < 0` and the kernel integrals `J₀ = J(·; −1)` on any
line `b·(L* + iη)`, `−½ < η < 0`,
`[Q^{1/2}H(Q)·J₀(1/b) − G(Q)·J₀(b + 1/b)]/b = −i·P^{−1/24}Q^{1/3}·[λ(x) + c(x)·λ(−1/x)]`, and the
term with `λ(−1/x)` is `C_{−1}(1)·ℬ`, `ℬ = Q^{3/8}(Q; Q)_∞`.

Scope: the statement of the text, with `b + 1/b` written `(1 + x)/b`, `J₀` the kernel integral
`N27.n27_J x (−1) η` of v56 at `w̃ = −1` (`c₀ = −x/2`; the conditions of Theorem 38 hold for
`−½ < η < 0`), `c(x) = eichlerC x`, `P^α = n27_Pp x α`, `Q^α = n27_Qp x α`; it is derived from
Corollary 162 (b), Theorem 344 (iii) (`n77_al4_theorem344_iii`) and (i), and Theorem 342 at
`q = −P`, so it holds for all `Im x < 0`.
[formalises: v293 Theorem 344 (ii)] -/
theorem n77_al4_theorem344_ii (hx : x.im < 0) {η : ℝ} (hη : -(1 / 2) < η) (hη2 : η < 0) :
    (n27_Qp x (1 / 2) * n77_al2_H (n27_Q x) * n27_J x (-1) η (1 / n27_b x) -
        n77_al2_G (n27_Q x) * n27_J x (-1) η ((1 + x) / n27_b x)) / n27_b x =
      -I * n27_Pp x (-(1 / 24)) * n27_Qp x (1 / 3) *
        (n77_al4_lam x + eichlerC x * n77_al4_lam (-1 / x)) ∧
    n27_Cof x (n27_rho x (-1)) 1 * (n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞) =
      -I * n27_Pp x (-(1 / 24)) * n27_Qp x (1 / 3) * (eichlerC x * n77_al4_lam (-1 / x)) := by
  have hx0 := n27_x_ne_zero hx
  set w := n27_Qp x (1 / 240) with hw
  set v := n27_Pp x (1 / 240) with hv
  have qp : ∀ (k : ℕ) (c : ℂ), c = k / 240 → n27_Qp x c = w ^ k := fun k c hc ↦
    n77_al2_Qp_pow x k hc
  have pp : ∀ (k : ℕ) (c : ℂ), c = k / 240 → n27_Pp x c = v ^ k := fun k c hc ↦
    n77_al2_Pp_pow x k hc
  have hcor := n77_al4_cor hx hη hη2
  rw [qp 90 (3 / 8) (by norm_num)] at hcor
  have hrA := n77_al4_rA hx
  rw [← n77_al1_Q_eq] at hrA
  have hDX := n77_al4_eta hx
  rw [← n77_al1_Q_eq, qp 5 (1 / 48) (by norm_num), pp 10 (1 / 24) (by norm_num)] at hDX
  have hXY := (n77_al4_theorem344_iii (n27_Qp x (1 / 2)) (n77_al1_norm_t hx)).1
  rw [← n77_al1_Q_eq] at hXY
  have hR := (n77_al4_theorem344_iii (n27_Qp x (1 / 2)) (n77_al1_norm_t hx)).2
  rw [← n77_al1_Q_eq] at hR
  have hvn := n77_al2_Pp_neg x (1 / 24)
  rw [pp 10 (1 / 24) (by norm_num)] at hvn
  have hlx : n77_al4_lam x = w ^ 45 * ((n77_al2_H (n27_Q x) * n73a_falseA (-n27_Qp x (1 / 2)) +
      n77_al2_G (n27_Q x) * n73a_falseB (-n27_Qp x (1 / 2))) / 2) := by
    rw [n77_al4_lam_x, hR, qp 45 (3 / 16) (by norm_num)]
  have hlP : n77_al4_lam (-1 / x) = v ^ 90 * n77_al2_L (-n27_P x) := by
    rw [n77_al4_lam_inv hx0, pp 90 (3 / 8) (by norm_num)]
  have hC : n27_Cof x (n27_rho x (-1)) 1 * (n27_P x ^ 2; n27_P x ^ 2)_∞ =
      v ^ 60 * n77_al2_L (-n27_P x) := by
    rw [n77_al2_theorem344_i hx0, div_mul_cancel₀ _ (n77_al2_PP2_ne hx),
      pp 60 (1 / 4) (by norm_num)]
  have hcp := n77_al2_cpow_I_mul hx
  have hQQ : w ^ 10 * (n27_Q x; n27_Q x)_∞ =
      (I * x) ^ (-(1 / 2) : ℂ) * v ^ 20 * (n27_P x ^ 2; n27_P x ^ 2)_∞ := by
    rw [← qp 10 (1 / 24) (by norm_num), ← pp 20 (1 / 12) (by norm_num)]
    linear_combination (-(I * x) ^ (-(1 / 2) : ℂ)) * n77_al2_eta2 hx -
      (n27_Qp x (1 / 24) * (n27_Q x; n27_Q x)_∞) * hcp
  have hiy : (I * x) ^ (-(1 / 2) : ℂ) = -(I * eichlerC x) := by
    rw [n27_e_cpow_I_mul hx, n27_cc, eichlerC]; ring
  have hb : n27_b x ≠ 0 := by rw [n77_al2_b_lower hx]; exact n33_b_ne (n33_lower_slit hx)
  rw [qp 80 (1 / 3) (by norm_num), qp 90 (3 / 8) (by norm_num)]
  exact n77_al4_alg2 hb (qp 120 (1 / 2) (by norm_num)) hcor hrA hXY hDX hvn hlx hlP hC hQQ hiy

/-- **Theorem 344** (v293), all parts: (i) `C_{−1}(1) = P^{1/4}L(−P)/(P²; P²)_∞`; (ii) the
relation of the kernel integrals at the fixed point `c₀ = −x/2`, with the term `C_{−1}(1)·ℬ`;
(iii) the formula for `L(−Q^{1/2})`.

Scope: as in `n77_al2_theorem344_i` (for `x ≠ 0`), `n77_al4_theorem344_ii` (for `Im x < 0`
and lines `−½ < η < 0`) and `n77_al4_theorem344_iii` (for `|Q^{1/2}| < 1`); no hypotheses beyond
the text's: Theorem 38 of v56, Theorem 33 and Lemma P3 of v51 and Theorem 342 are all used in
their formalised forms.
[formalises: v293 Theorem 344] -/
theorem n77_al4_theorem344 :
    (∀ x : ℂ, x ≠ 0 → n27_Cof x (n27_rho x (-1)) 1 =
      n27_Pp x (1 / 4) * n77_al2_L (-n27_P x) / (n27_P x ^ 2; n27_P x ^ 2)_∞) ∧
    (∀ x : ℂ, x.im < 0 → ∀ η : ℝ, -(1 / 2) < η → η < 0 →
      (n27_Qp x (1 / 2) * n77_al2_H (n27_Q x) * n27_J x (-1) η (1 / n27_b x) -
          n77_al2_G (n27_Q x) * n27_J x (-1) η ((1 + x) / n27_b x)) / n27_b x =
        -I * n27_Pp x (-(1 / 24)) * n27_Qp x (1 / 3) *
          (n77_al4_lam x + eichlerC x * n77_al4_lam (-1 / x)) ∧
      n27_Cof x (n27_rho x (-1)) 1 * (n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞) =
        -I * n27_Pp x (-(1 / 24)) * n27_Qp x (1 / 3) * (eichlerC x * n77_al4_lam (-1 / x))) ∧
    (∀ h : ℂ, ‖h‖ < 1 →
      (-(h ^ 2); h ^ 2)_∞ * (h; h ^ 2)_∞ * (n77_al2_G (h ^ 2) * n77_al2_H (h ^ 2) +
          h * n77_al2_G (h ^ 2) * n77_al4_U1 h - n77_al2_H (h ^ 2) * n77_al4_U0 h) =
        (n77_al2_H (h ^ 2) * n73a_falseA (-h) + n77_al2_G (h ^ 2) * n73a_falseB (-h)) / 2 ∧
      (n77_al2_H (h ^ 2) * n73a_falseA (-h) + n77_al2_G (h ^ 2) * n73a_falseB (-h)) / 2 =
        n77_al2_L (-h)) :=
  ⟨fun _ hx0 ↦ n77_al2_theorem344_i hx0, fun _ hx _ hη hη2 ↦ n77_al4_theorem344_ii hx hη hη2,
    n77_al4_theorem344_iii⟩

end MockTheta.N77
