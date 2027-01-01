module

public import MockTheta.N77AL2Cont
public import MockTheta.N77AL2Ser
public import MockTheta.N77AL2Alg
public import MockTheta.N77AL1Elim
public import MockTheta.N73AThm35
public import MockTheta.N27ETheorem49
public import QSeries.Modular.RogersRamanujanTheta
public import QSeries.Modular.EtaDual
public import QSeries.Modular.HalfWeightCuspVanish
import Mathlib.Tactic

/-!
# Theorem 342 and Corollary 161 of v292

Notation of v292 §0, §4 and of `MockTheta.N77AL2Ser`: `𝔡` (`n77_al2_D`), `𝔎` (`n77_al2_K`),
`L`, `G`, `H`, `U₀ = Q^{1/2}T₀`, `U₁ = Q^{1/2}T₁`, `A`, `B`.

* `n77_al2_rel_ball`: for `x` in a ball around `1` with `Im x < 0`,
  `𝔡(Q) = −√2·e^{πi/4}·x^{−1/2}·P^{3/8}·𝔎(P)` (v292 §4: `Ψ = (i/√2)𝔡 = e^{−πi/4}x^{−1/2}P^{3/8}𝔎`),
  from Lemma P417 (a) (`N77.n77_al1_lemmaP417`), Lemma P418 (`N77.n77_al1_lemmaP418`), the
  kernel integrals below the axis (`N77.n77_al2_cont`), the `S`-law of the Rogers–Ramanujan pair
  (`QSeries.Modular.rrG_S`, `rrH_S`), the `η`-identities (`QSeries.Modular.EtaDual`), the
  explicit `C(1)` (`N27.n27_Cof_rho_one_eq`) and the algebra `N77.n77_al2_alg`;
* `n77_al2_rel`: the same for all `Im x < 0` (identity theorem in `x`);
* `n77_al2_theorem342`, `n77_al2_cor161`: `𝔎 = 0` and `𝔡 = 0` on the unit disc, by
  `QSeries.Modular.eq_zero_of_halfWeight_cusp` (the valence bound for `Γ₀(2)`).
-/

@[expose] public section

open Complex Set Filter Topology Metric Matrix Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N26 MockTheta.N27 MockTheta.N33 MockTheta.N73 QSeries.Analytic
  QSeries.Modular

variable {x : ℂ}

/-! ### Powers of `Q` and `P` -/

lemma n77_al2_Qp_pow (x : ℂ) (k : ℕ) {c : ℂ} (hc : c = k / 240) :
    n27_Qp x c = n27_Qp x (1 / 240) ^ k := by
  rw [hc, n27_Qp, n27_Qp, ← Complex.exp_nat_mul]; congr 1; ring

lemma n77_al2_Pp_pow (x : ℂ) (k : ℕ) {c : ℂ} (hc : c = k / 240) :
    n27_Pp x c = n27_Pp x (1 / 240) ^ k := by
  rw [hc, n27_Pp, n27_Pp, ← Complex.exp_nat_mul]; congr 1; ring

lemma n77_al2_Pp_neg (x c : ℂ) : n27_Pp x (-c) * n27_Pp x c = 1 := by
  rw [n27_Pp, n27_Pp, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero

lemma n77_al2_Qp_neg (x c : ℂ) : n27_Qp x (-c) * n27_Qp x c = 1 := by
  rw [n27_Qp, n27_Qp, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero

lemma n77_al2_qOf_negx (x : ℂ) : qOf (-x) = n27_Q x := by
  rw [qOf, n27_Q]; congr 1; ring

lemma n77_al2_qOf_inv (hx0 : x ≠ 0) : qOf (1 / x) = n27_P x ^ 2 := by
  rw [qOf, n27_P, ← Complex.exp_nat_mul]; congr 1; field_simp; push_cast; ring

lemma n77_al2_norm_mul_pow_lt {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (i : ℕ) :
    ‖a * q ^ i‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc ‖a‖ * ‖q‖ ^ i ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact ha

lemma n77_al2_PP2_ne (hx : x.im < 0) : (n27_P x ^ 2; n27_P x ^ 2)_∞ ≠ 0 := by
  have hP := n27_red_norm_P_lt_one hx
  have h2 : ‖n27_P x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hP two_ne_zero
  refine qPochhammerInf_ne_zero _ h2 fun i h ↦ ?_
  have := n77_al2_norm_mul_pow_lt h2 h2 i
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n77_al2_PP_ne (hx : x.im < 0) : (n27_P x; n27_P x ^ 2)_∞ ≠ 0 := by
  have hP := n27_red_norm_P_lt_one hx
  have h2 : ‖n27_P x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hP two_ne_zero
  refine qPochhammerInf_ne_zero _ h2 fun i h ↦ ?_
  have := n77_al2_norm_mul_pow_lt hP h2 i
  rw [h, norm_one] at this; exact lt_irrefl _ this

/-! ### The series of v292 §0 at `Q` -/

lemma n77_al2_NQ_one (x : ℂ) : n27_NQ x 1 = n77_al2_G (n27_Q x) := by
  rw [n27_NQ, n77_al2_G]; simp

lemma n77_al2_NQ_Q (x : ℂ) : n27_NQ x (n27_Q x) = n77_al2_H (n27_Q x) := by
  rw [n27_NQ, n77_al2_H]; refine tsum_congr fun j ↦ ?_; rw [pow_add]

lemma n77_al2_cone_exp {j m : ℕ} (hm : m < j) :
    m ^ 2 + m ≤ j ^ 2 + 2 * j * m + j := by nlinarith

lemma n77_al2_cone_even {j m : ℕ} (hm : m < j) : Even (j ^ 2 + 2 * j * m + j - m ^ 2 - m) := by
  have h1 : j ^ 2 + 2 * j * m + j - m ^ 2 - m = (j * (j + 1) + 2 * (j * m)) - m * (m + 1) := by
    rw [Nat.sub_sub]; congr 1 <;> ring
  rw [h1]
  obtain ⟨u, hu⟩ := Nat.even_mul_succ_self j
  obtain ⟨v, hv⟩ := Nat.even_mul_succ_self m
  have hle : m * (m + 1) ≤ j * (j + 1) + 2 * (j * m) := by nlinarith
  generalize j * (j + 1) = A at hu hle ⊢
  generalize m * (m + 1) = B at hv hle ⊢
  generalize j * m = C at hle ⊢
  exact ⟨u + C - v, by omega⟩

/-- `Q^{1/2}·Q^{e(j,m)} = Q^{(j²+2jm+j−m²−m)/2}`. -/
lemma n77_al2_cone_term (x : ℂ) {j m : ℕ} (hm : m < j) :
    n27_Qp x (1 / 2) * n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2) =
      n27_Q x ^ ((j ^ 2 + 2 * j * m + j - m ^ 2 - m) / 2) := by
  set N := j ^ 2 + 2 * j * m + j - m ^ 2 - m with hN
  have hle := n77_al2_cone_exp hm
  obtain ⟨r, hr⟩ := n77_al2_cone_even hm
  rw [← hN] at hr
  have hN2 : N / 2 = r := by omega
  have hc : ((N : ℕ) : ℂ) = (j : ℂ) ^ 2 + 2 * j * m + j - m ^ 2 - m := by
    rw [hN, Nat.sub_sub, Nat.cast_sub hle]; push_cast; ring
  rw [n77_al1_Qp_add, show (1 / 2 : ℂ) + ((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2 =
    ((N : ℕ) : ℂ) / 2 by rw [hc]; ring, n77_al1_Qp_nat, hN2, n77_al1_Q_eq, ← pow_mul]
  congr 1; omega

lemma n77_al2_U0_eq (x : ℂ) : n77_al2_U0 (n27_Q x) = n27_Qp x (1 / 2) * n77_al1_T0 x := by
  rw [n77_al2_U0, n77_al1_T0, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [← n77_al2_cone_term x (mem_range.1 hm)]; ring

lemma n77_al2_U1_eq (x : ℂ) : n77_al2_U1 (n27_Q x) = n27_Qp x (1 / 2) * n77_al1_T1 x := by
  rw [n77_al2_U1, n77_al1_T1, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' : n27_Qp x (m : ℂ) = n27_Q x ^ m := by
    rw [n27_Qp, n27_Q, ← Complex.exp_nat_mul]; congr 1; ring
  rw [pow_add, ← n77_al2_cone_term x (mem_range.1 hm), ← hm', ← n77_al1_Qp_add]; ring

/-! ### `C(1)` and the `η`-identities -/

lemma n77_al2_C_one (hx : x.im < 0) :
    n27_Cof x (n27_rho x 1) 1 * (n27_P x ^ 2; n27_P x ^ 2)_∞ =
      -(n27_Pp x (1 / 4) * n77_al2_L (n27_P x)) := by
  have hx0 := n27_x_ne_zero hx
  have hPP := n77_al2_PP2_ne hx
  rw [n27_Cof_rho_one_eq, n77_al2_L]
  have hs : ∀ k : ℕ, n27_P x ^ (2 * k ^ 2 + 4 * k) * cexp (-(2 * π * I * 1 * k / x)) =
      n27_P x ^ (2 * k ^ 2 + 2 * k) := by
    intro k
    rw [show 2 * k ^ 2 + 4 * k = (2 * k ^ 2 + 2 * k) + 2 * k by ring, pow_add, mul_assoc]
    convert mul_one _ using 2
    rw [n27_P, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2; push_cast; field_simp; ring
  have he : n27_Pp x (5 / 4) * cexp (-(π * I * 1 / x)) = n27_Pp x (1 / 4) := by
    rw [n27_Pp, n27_Pp, ← Complex.exp_add]; congr 1; field_simp; ring
  have hsum : ∑' k : ℕ, n27_P x ^ (2 * k ^ 2 + 4 * k) * cexp (-(2 * π * I * 1 * k / x)) /
      ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1))) =
      ∑' k : ℕ, n27_P x ^ (2 * k ^ 2 + 2 * k) /
        ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1))) :=
    tsum_congr fun k ↦ by rw [hs k]
  rw [hsum, ← he]
  field_simp

lemma n77_al2_eta1 (hx : x.im < 0) :
    (-n27_Q x; n27_Q x)_∞ * (((√2 : ℝ) : ℂ) * n27_Qp x (1 / 24) * n27_Pp x (1 / 24)) =
      (n27_P x; n27_P x ^ 2)_∞ := by
  have hx0 := n27_x_ne_zero hx
  have hy : 0 < (-x).im := by simp; linarith
  have h := qPochhammerInf_neg_self_dual hy
  have e1 : qOf (-(-x) / 24) * n27_Qp x (1 / 24) = 1 := by
    rw [qOf, n27_Qp, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have e2 : qOf (1 / -x / 48) * n27_Pp x (1 / 24) = 1 := by
    rw [qOf, n27_Pp, ← Complex.exp_add]; convert Complex.exp_zero using 2; field_simp; ring
  have e3 : qOf (-1 / -x / 2) = n27_P x := by rw [qOf, n27_P]; congr 1; field_simp
  rw [n77_al2_qOf_negx, e3] at h
  rw [h]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  calc qOf (-(-x) / 24) * qOf (1 / -x / 48) / ((√2 : ℝ) : ℂ) * (n27_P x; n27_P x ^ 2)_∞ *
        (((√2 : ℝ) : ℂ) * n27_Qp x (1 / 24) * n27_Pp x (1 / 24)) =
        (qOf (-(-x) / 24) * n27_Qp x (1 / 24)) * (qOf (1 / -x / 48) * n27_Pp x (1 / 24)) *
          (n27_P x; n27_P x ^ 2)_∞ * (((√2 : ℝ) : ℂ) / ((√2 : ℝ) : ℂ)) := by ring
    _ = _ := by rw [e1, e2, div_self h2]; ring

lemma n77_al2_eta2 (hx : x.im < 0) :
    n27_Pp x (1 / 12) * (n27_P x ^ 2; n27_P x ^ 2)_∞ =
      (I * x) ^ (1 / 2 : ℂ) * (n27_Qp x (1 / 24) * (n27_Q x; n27_Q x)_∞) := by
  have hx0 := n27_x_ne_zero hx
  have hy : 0 < (-x).im := by simp; linarith
  have h := qPochhammerInf_self_dual hy
  have e1 : qOf (-1 / -x / 24) = n27_Pp x (1 / 12) := by
    rw [qOf, n27_Pp]; congr 1; field_simp; ring
  have e2 : qOf (-1 / -x) = n27_P x ^ 2 := by
    rw [show -1 / -x = 1 / x by field_simp, n77_al2_qOf_inv hx0]
  have e3 : qOf (-x / 24) = n27_Qp x (1 / 24) := by rw [qOf, n27_Qp]; congr 1; ring
  rw [e1, e2, e3, n77_al2_qOf_negx, show -I * -x = I * x by ring] at h
  exact h

/-! ### Powers -/

lemma n77_al2_cpow_two_mul :
    (2 * x) ^ (-(1 / 2) : ℂ) * ((√2 : ℝ) : ℂ) = x ^ (-(1 / 2) : ℂ) := by
  have h2 : ((2 : ℝ) : ℂ).arg + x.arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_ofReal_of_nonneg (by norm_num), zero_add]
    exact Complex.arg_mem_Ioc _
  rw [show (2 : ℂ) * x = ((2 : ℝ) : ℂ) * x by push_cast; ring, Complex.mul_cpow h2]
  have h3 : ((2 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) * ((√2 : ℝ) : ℂ) = 1 := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_mul, Real.sqrt_eq_rpow,
      ← Real.rpow_add (by norm_num)]
    norm_num
  linear_combination x ^ (-(1 / 2) : ℂ) * h3

lemma n77_al2_cpow_I_mul (hx : x.im < 0) :
    (I * x) ^ (-(1 / 2) : ℂ) * (I * x) ^ (1 / 2 : ℂ) = 1 := by
  have hx0 := n27_x_ne_zero hx
  rw [Complex.cpow_neg, inv_mul_cancel₀]
  exact (Complex.cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero I_ne_zero hx0)))

/-! ### The relation `𝔡(Q) = κ·x^{−1/2}·P^{3/8}·𝔎(P)` -/

lemma n77_al2_cos_tenth : Real.cos (π / 10) = Real.sin (2 * π / 5) := by
  rw [← Real.sin_pi_div_two_sub]; congr 1; ring

lemma n77_al2_cos_three_tenth : Real.cos (3 * π / 10) = Real.sin (π / 5) := by
  rw [← Real.sin_pi_div_two_sub]; congr 1; ring

lemma n77_al2_sqrt2_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **The relation near `x = 1`** (v292 §4, the two forms of `Ψ`): for `x` in a ball around `1`
with `Im x < 0`, `𝔡(Q) = −√2·e^{πi/4}·x^{−1/2}·P^{3/8}·𝔎(P)`. -/
theorem n77_al2_rel_ball : ∃ ε > 0, ∀ x ∈ ball (1 : ℂ) ε, x.im < 0 →
    n77_al2_D (n27_Q x) = -(((√2 : ℝ) : ℂ) * cexp (π * I / 4)) * x ^ (-(1 / 2) : ℂ) *
      n27_Pp x (3 / 8) * n77_al2_K (n27_P x) := by
  obtain ⟨ε, hε, hJ⟩ := n77_al2_cont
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
  -- the S-law of the Rogers–Ramanujan pair at `τ = 1/x`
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
  -- the components of `M` below the axis
  have q1 : qOf (-(4 * x) / 240) = w ^ 4 := by
    rw [← qp 4 (1 / 60) (by norm_num), qOf, n27_Qp]; congr 1; ring
  have q2 : qOf (-(4 * x) / 2) = n27_Q x ^ 2 := by
    rw [qOf, n27_Q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have q3 : qOf (-49 * (4 * x) / 240) = w ^ 196 := by
    rw [← qp 196 (49 / 60) (by norm_num), qOf, n27_Qp]; congr 1; ring
  have q4 : qOf (-(-1 / x) / 240) = v ^ 2 := by
    rw [← pp 2 (1 / 120) (by norm_num), qOf, n27_Pp]; congr 1; field_simp; ring
  have q5 : qOf (-(-1 / x) / 2) = n27_P x := by
    rw [qOf, n27_P]; congr 1; field_simp
  have q6 : qOf (-49 * (-1 / x) / 240) = v ^ 98 := by
    rw [← pp 98 (49 / 120) (by norm_num), qOf, n27_Pp]; congr 1; field_simp; ring
  have hFb := n77_al2_F_below hx
  rw [n73a_ThetaAB_AB, n73a_ThetaAB_AB, q1, q2, q3, q4, q5, q6] at hFb
  have hF0 : n77_al2_F x 0 = w ^ 196 * n73a_falseB (n27_Q x ^ 2) +
      eichlerC (2 * x) * (k * (s2 * (v ^ 2 * n73a_falseA (n27_P x)) -
        s1 * (v ^ 98 * n73a_falseB (n27_P x)))) := by
    rw [hFb]
    simp [n26_p4_J0, n26_p4_S, hk, hs1, hs2]
    ring
  have hF1 : n77_al2_F x 1 = w ^ 4 * n73a_falseA (n27_Q x ^ 2) +
      eichlerC (2 * x) * (k * (s1 * (v ^ 2 * n73a_falseA (n27_P x)) +
        s2 * (v ^ 98 * n73a_falseB (n27_P x)))) := by
    rw [hFb]
    simp [n26_p4_J0, n26_p4_S, hk, hs1, hs2]
    ring
  -- the kernel integrals
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hsI : ((√2 : ℝ) : ℂ) * (I / ((√2 : ℝ) : ℂ)) = I := by field_simp
  have hv10 : v ^ 10 * n27_Pp x (-(1 / 24)) = 1 := by
    rw [← pp 10 (1 / 24) (by norm_num), mul_comm]; exact n77_al2_Pp_neg x _
  have hJ1' : ((√2 : ℝ) : ℂ) * v ^ 10 * n27_J x 1 0 (1 / n27_b x) =
      -(I * n27_b x * w ^ 4 * n77_al2_F x 0) := by
    rw [hJ1, qp 4 (1 / 60) (by norm_num)]
    linear_combination (-(v ^ 10 * n27_Pp x (-(1 / 24)) * n27_b x * w ^ 4 * n77_al2_F x 0)) * hsI -
      (I * n27_b x * w ^ 4 * n77_al2_F x 0) * hv10
  have hJ2' : ((√2 : ℝ) : ℂ) * v ^ 10 * n27_J x 1 0 ((1 + x) / n27_b x) =
      -(I * n27_b x * w ^ 76 * n77_al2_F x 1) := by
    rw [hJ2, qp 76 (19 / 60) (by norm_num)]
    linear_combination (-(v ^ 10 * n27_Pp x (-(1 / 24)) * n27_b x * w ^ 76 * n77_al2_F x 1)) *
      hsI - (I * n27_b x * w ^ 76 * n77_al2_F x 1) * hv10
  -- Lemma P417 (a) with Lemma P418
  have h417 := (n77_al1_lemmaP417 hx).1
  rw [(n77_al1_lemmaP418 hx).1, n77_al2_NQ_one, n77_al2_NQ_Q] at h417
  have h417' : w ^ 120 * n77_al2_H (n27_Q x) * n27_J x 1 0 (1 / n27_b x) -
      n77_al2_G (n27_Q x) * n27_J x 1 0 ((1 + x) / n27_b x) =
      n27_b x * (1 / (n27_P x; n27_P x ^ 2)_∞ * (I * w ^ 90 *
        (-(n77_al2_U0 (n27_Q x) * n77_al2_H (n27_Q x)) +
          n77_al2_G (n27_Q x) * n77_al2_H (n27_Q x) +
          n77_al2_G (n27_Q x) * n77_al2_U1 (n27_Q x))) +
        n27_Cof x (n27_rho x 1) 1 * (w ^ 90 * (n27_Q x; n27_Q x)_∞)) := by
    rw [n77_al2_U0_eq, n77_al2_U1_eq, ← qp 120 (1 / 2) (by norm_num),
      ← qp 90 (3 / 8) (by norm_num)]
    linear_combination h417
  -- the η-identities and `C(1)`
  have hr : 1 / (n27_P x; n27_P x ^ 2)_∞ *
      (((√2 : ℝ) : ℂ) * v ^ 10 * w ^ 10 * (-n27_Q x; n27_Q x)_∞) = 1 := by
    have hne : (-n27_Q x; n27_Q x)_∞ * (((√2 : ℝ) : ℂ) * n27_Qp x (1 / 24) *
        n27_Pp x (1 / 24)) ≠ 0 := by rw [n77_al2_eta1 hx]; exact n77_al2_PP_ne hx
    rw [← qp 10 (1 / 24) (by norm_num), ← pp 10 (1 / 24) (by norm_num), ← n77_al2_eta1 hx,
      one_div_mul_eq_div, div_eq_one_iff_eq hne]
    ring
  have hC : n27_Cof x (n27_rho x 1) 1 * (n27_P x ^ 2; n27_P x ^ 2)_∞ =
      -(v ^ 60 * n77_al2_L (n27_P x)) := by
    rw [n77_al2_C_one hx, pp 60 (1 / 4) (by norm_num)]
  have hcp := n77_al2_cpow_I_mul hx
  have hQQ : w ^ 10 * (n27_Q x; n27_Q x)_∞ =
      (I * x) ^ (-(1 / 2) : ℂ) * v ^ 20 * (n27_P x ^ 2; n27_P x ^ 2)_∞ := by
    rw [← qp 10 (1 / 24) (by norm_num), ← pp 20 (1 / 12) (by norm_num)]
    linear_combination (-(I * x) ^ (-(1 / 2) : ℂ)) * n77_al2_eta2 hx -
      (n27_Qp x (1 / 24) * (n27_Q x; n27_Q x)_∞) * hcp
  have hc : eichlerC (2 * x) * ((√2 : ℝ) : ℂ) = cexp (π * I / 4) * x ^ (-(1 / 2) : ℂ) := by
    rw [eichlerC]; linear_combination cexp (π * I / 4) * n77_al2_cpow_two_mul (x := x)
  have hiy : (I * x) ^ (-(1 / 2) : ℂ) = -(I * cexp (π * I / 4) * x ^ (-(1 / 2) : ℂ)) := by
    rw [n27_e_cpow_I_mul hx, n27_cc]; ring
  have hb : n27_b x ≠ 0 := by rw [n77_al2_b_lower hx]; exact n33_b_ne (n33_lower_slit hx)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hNQ := qPochhammerInf_neg_ne_zero (n27_red_norm_Q_lt_one hx)
  have alg := n77_al2_alg hb hw0 hNQ h417' hJ1' hJ2' hF0 hF1 hG hH hgp' hhp' hsin hr hC hQQ hc
    hiy n77_al2_sqrt2_sq
  have hQ : n27_Q x = w ^ 240 := by
    rw [← qp 240 1 (by norm_num), n27_Q, n27_Qp, mul_one]
  rw [n77_al2_D, n77_al2_K, pp 90 (3 / 8) (by norm_num)]
  rw [hQ] at alg ⊢
  linear_combination alg

/-- **The relation for all `Im x < 0`**: `𝔡(Q) = −√2·e^{πi/4}·x^{−1/2}·P^{3/8}·𝔎(P)`, with
`Q = e^{−2πix}`, `P = e^{πi/x}`, `P^{3/8} = e^{3πi/(8x)}` and the principal `x^{−1/2}`. -/
theorem n77_al2_rel (x : ℂ) (hx : x.im < 0) :
    n77_al2_D (cexp (-(2 * π * I * x))) = -(((√2 : ℝ) : ℂ) * cexp (π * I / 4)) *
      x ^ (-(1 / 2) : ℂ) * cexp (3 * π * I / (8 * x)) * n77_al2_K (cexp (π * I / x)) := by
  obtain ⟨ε, hε, hrel⟩ := n77_al2_rel_ball
  set U : Set ℂ := {x : ℂ | x.im < 0} with hU
  have hUo : IsOpen U := isOpen_lt continuous_im continuous_const
  set κ : ℂ := -(((√2 : ℝ) : ℂ) * cexp (π * I / 4))
  set f : ℂ → ℂ := fun x ↦ n77_al2_D (cexp (-(2 * π * I * x))) with hf
  set g : ℂ → ℂ := fun x ↦ κ * x ^ (-(1 / 2) : ℂ) * cexp (3 * π * I / (8 * x)) *
    n77_al2_K (cexp (π * I / x)) with hg
  have hQb : ∀ x ∈ U, cexp (-(2 * π * I * x)) ∈ ball (0 : ℂ) 1 := fun x hx ↦
    mem_ball_zero_iff.2 (n27_red_norm_Q_lt_one hx)
  have hPb : ∀ x ∈ U, cexp (π * I / x) ∈ ball (0 : ℂ) 1 := fun x hx ↦
    mem_ball_zero_iff.2 (n27_red_norm_P_lt_one hx)
  have hfd : DifferentiableOn ℂ f U :=
    n77_al2_D_diff.comp (by fun_prop : Differentiable ℂ fun x : ℂ ↦
      cexp (-(2 * π * I * x))).differentiableOn hQb
  have hgd : DifferentiableOn ℂ g U := by
    intro x hx
    have hx0 : x ≠ 0 := n27_x_ne_zero hx
    have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ x ^ (-(1 / 2) : ℂ)) x :=
      DifferentiableAt.cpow_const (f := fun x : ℂ ↦ x) differentiableAt_id (n33_lower_slit hx)
    have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ cexp (3 * π * I / (8 * x))) x := by
      fun_prop (disch := simpa using hx0)
    have h3 : DifferentiableAt ℂ (fun x : ℂ ↦ n77_al2_K (cexp (π * I / x))) x := by
      have hK := (n77_al2_K_diff.differentiableAt (isOpen_ball.mem_nhds (hPb x hx)))
      exact DifferentiableAt.comp (g := n77_al2_K) (f := fun x : ℂ ↦ cexp (π * I / x)) x hK
        (by fun_prop (disch := exact hx0))
    exact (((differentiableAt_const κ).mul h1).mul h2 |>.mul h3).differentiableWithinAt
  set x₀ : ℂ := 1 - ((ε / 2 : ℝ) : ℂ) * I
  have hx₀b : x₀ ∈ ball (1 : ℂ) ε := by
    rw [mem_ball, dist_eq, show x₀ - 1 = -(((ε / 2 : ℝ) : ℂ) * I) by ring, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₀U : x₀ ∈ U := by
    change x₀.im < 0
    simp [x₀]; positivity
  have hev : f =ᶠ[𝓝 x₀] g := by
    filter_upwards [(isOpen_ball.inter hUo).mem_nhds ⟨hx₀b, hx₀U⟩] with y hy
    have h := hrel y hy.1 hy.2
    have e : n27_Pp y (3 / 8) = cexp (3 * π * I / (8 * y)) := by
      rw [n27_Pp]; congr 1; field_simp [n27_x_ne_zero hy.2]
    simp only [hf, hg]
    rw [← e]
    exact h
  have heq := (hfd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hgd.analyticOnNhd hUo) (convex_halfSpace_im_lt 0).isPreconnected hx₀U hev
  exact heq hx

/-- **Theorem 342** (v292; the identity (★) of v55). For `|q| < 1`,
`Σ_{k≥0} q^{2k²+2k}/((q²; q²)_k(1 − q^{2k+1})) = ½·[H(q²)·A(q) + G(q²)·B(q)]`.

Scope: the statement of the text, with `A`, `B` the false theta functions `N73.n73a_falseA`,
`N73.n73a_falseB` and `G`, `H` the Rogers–Ramanujan sums; the proof is the analytic one of v292
§4 (Lemmas P417, P418 formalised in `N77AL1Elim`, `N77AL1Cas`; Lemma P6 of v53 and Theorem 34 of
v52 in `N73AThm34`; the valence bound for `Γ₀(2)` in `QSeries.Modular.HalfWeightCuspVanish`); no
hypotheses beyond the text's.
[formalises: v292 Theorem 342] -/
theorem n77_al2_theorem342 (q : ℂ) (hq : ‖q‖ < 1) :
    n77_al2_L q = (n77_al2_H (q ^ 2) * n73a_falseA q + n77_al2_G (q ^ 2) * n73a_falseB q) / 2 := by
  have hκ : -(((√2 : ℝ) : ℂ) * cexp (π * I / 4)) ≠ 0 := by
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    exact neg_ne_zero.2 (mul_ne_zero h2 (Complex.exp_ne_zero _))
  have h := (eq_zero_of_halfWeight_cusp hκ n77_al2_D_diff n77_al2_K_diff n77_al2_rel q hq).1
  rw [n77_al2_K] at h
  linear_combination h

/-- **Corollary 161** (v292). For `|Q| < 1`,
`−U₀H(Q) + G(Q)H(Q) + G(Q)U₁ = (−Q; Q)_∞·[G(Q)·A(Q²) − Q·H(Q)·B(Q²)]`, where
`U₀ = Q^{1/2}T₀`, `U₁ = Q^{1/2}T₁` (`n77_al2_U0`, `n77_al2_U1`).

Scope: the statement of the text, with the half-integral powers `Q^{1/2}T₀`, `Q^{1/2}T₁` written
as the power series `U₀`, `U₁` in `Q` (for `Q = e^{−2πix}` this is `n77_al2_cor161_x`); proof as
in v292 §4.
[formalises: v292 Corollary 161] -/
theorem n77_al2_cor161 (q : ℂ) (hq : ‖q‖ < 1) :
    -(n77_al2_U0 q * n77_al2_H q) + n77_al2_G q * n77_al2_H q + n77_al2_G q * n77_al2_U1 q =
      (-q; q)_∞ * (n77_al2_G q * n73a_falseA (q ^ 2) - q * n77_al2_H q * n73a_falseB (q ^ 2)) := by
  have hκ : -(((√2 : ℝ) : ℂ) * cexp (π * I / 4)) ≠ 0 := by
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    exact neg_ne_zero.2 (mul_ne_zero h2 (Complex.exp_ne_zero _))
  have h := (eq_zero_of_halfWeight_cusp hκ n77_al2_D_diff n77_al2_K_diff n77_al2_rel q hq).2
  have hN := qPochhammerInf_neg_ne_zero hq
  rw [n77_al2_D] at h
  have h2 : (-(n77_al2_U0 q * n77_al2_H q) + n77_al2_G q * n77_al2_H q +
      n77_al2_G q * n77_al2_U1 q) / (-q; q)_∞ =
      n77_al2_G q * n73a_falseA (q ^ 2) - q * n77_al2_H q * n73a_falseB (q ^ 2) := by
    linear_combination h
  rw [div_eq_iff hN] at h2
  linear_combination h2

/-- Corollary 161 in the variable `x` (`Im x < 0`), with the double sums `T₀`, `T₁` of v292 §0:
`−Q^{1/2}H·T₀ + G·H + Q^{1/2}G·T₁ = (−Q; Q)_∞·[G·A(Q²) − Q·H·B(Q²)]`. -/
theorem n77_al2_cor161_x {x : ℂ} (hx : x.im < 0) :
    -(n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n77_al1_T0 x) + n27_NQ x 1 * n27_NQ x (n27_Q x) +
        n27_Qp x (1 / 2) * n27_NQ x 1 * n77_al1_T1 x =
      (-n27_Q x; n27_Q x)_∞ * (n27_NQ x 1 * n73a_falseA (n27_Q x ^ 2) -
        n27_Q x * n27_NQ x (n27_Q x) * n73a_falseB (n27_Q x ^ 2)) := by
  have h := n77_al2_cor161 (n27_Q x) (n27_red_norm_Q_lt_one hx)
  rw [n77_al2_U0_eq, n77_al2_U1_eq] at h
  rw [n77_al2_NQ_one, n77_al2_NQ_Q]
  linear_combination h

end MockTheta.N77
