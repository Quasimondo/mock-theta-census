module

public import MockTheta.N27T38
public import QSeries.Analytic.ConeCasoratian
import Mathlib.Tactic

/-!
# Theorem 343 of v293 (the Casoratian of the Rogers–Ramanujan sum and the cone sum) and
# Lemma P418 of v292 (the first Hecke-type identity)

Notation of v292 §0, v293 §0: `Im x < 0`, `Q = e^{−2πix}`, `Q^α = e^{−2πiαx}` (`N27.n27_Qp`),
`N(u) = Σ_j Q^{j²}uʲ/(Q; Q)_j` (`N27.n27_NQ x u`; `G = N(1)`, `H = N(Q)`), and
`s(u) = Σ_{j>m≥0} (−1)^{j+m}uᵐQ^{e(j,m)}/(Q; Q)_j`, `e(j, m) = (j² + 2jm − m² + j − m − 1)/2`
(`n77_al1_s x u`). The sums of v292 are `S₀ = s(1)`, `S₁ = s(Q)`, and
`𝒬₁(a) = −Q^{3/8}e^{−πia}·s(1/z)` (`n77_al1_Q1_eq`).

* `n77_al1_theorem343`: Theorem 343 for every `Q` with `|Q| < 1`, every square root `t` of `Q`
  (in the role of `Q^{1/2}`) and every `u`; the proof is the elementary one of
  `QSeries.Analytic.rrSq_coneSum_casoratian` (a recursion for `s` and Euler's series), not the
  Mordell-integral proof of the text;
* `n77_al1_casoratian`: the same in the notation `Q = e^{−2πix}`;
* `n77_al1_calB`: the combination `ℬ(a)` of the proof of Corollary 162 of v293,
  `(Q^{1/2}/z)N(Q/z)𝒬₁(a) − Q^{3/8}e^{−πia}N(1/z)N(Q/z) + N(1/z)𝒬₁(a + x) =
  −e^{−πia}Q^{3/8}(Q; Q)_∞`;
* `n77_al1_lemmaP418`: Lemma P418 of v292.
-/

@[expose] public section

open Complex Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N27 QSeries.Analytic

/-- `N(u) = Σ_j Q^{j²}uʲ/(Q; Q)_j` for a general `Q`. -/
def n77_al1_N (Q u : ℂ) : ℂ := ∑' j : ℕ, Q ^ (j ^ 2) * u ^ j / (Q; Q)_j

/-- `s(u) = Σ_{j>m≥0} (−1)^{j+m}uᵐQ^{(j²+2jm−m²+j−m−1)/2}/(Q; Q)_j`, `Q = e^{−2πix}`. -/
def n77_al1_s (x u : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j, (-1) ^ (j + m) * u ^ m *
    n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2) / (n27_Q x; n27_Q x)_j

lemma n77_al1_Qp_add (x α β : ℂ) : n27_Qp x α * n27_Qp x β = n27_Qp x (α + β) := by
  rw [n27_Qp, n27_Qp, n27_Qp, ← Complex.exp_add]; ring_nf

lemma n77_al1_Qp_nat (x : ℂ) (n : ℕ) : n27_Qp x ((n : ℂ) / 2) = n27_Qp x (1 / 2) ^ n := by
  rw [n27_Qp, n27_Qp, ← Complex.exp_nat_mul]; ring_nf

lemma n77_al1_Q_eq (x : ℂ) : n27_Q x = n27_Qp x (1 / 2) ^ 2 := by
  rw [n27_Q, n27_Qp, ← Complex.exp_nat_mul]; push_cast; ring_nf

lemma n77_al1_norm_t {x : ℂ} (hx : x.im < 0) : ‖n27_Qp x (1 / 2)‖ < 1 := by
  rw [n27_Qp, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
  have e : (-(2 * (π : ℂ) * I * (1 / 2) * x)).re = π * x.im := by
    simp only [one_div, neg_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
      sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one, sub_self, inv_re, normSq_ofNat,
      div_self_mul_self', inv_im, neg_zero, zero_div, zero_add, zero_sub, neg_neg,
      mul_eq_mul_right_iff]
    left; ring
  rw [e]
  nlinarith [Real.pi_pos]

/-- `N(u) = rrSq t u` with `t = Q^{1/2}`. -/
lemma n77_al1_NQ_eq (x u : ℂ) : n27_NQ x u = rrSq (n27_Qp x (1 / 2)) u := by
  rw [n27_NQ, rrSq, n77_al1_Q_eq]
  refine tsum_congr fun j ↦ ?_
  rw [← pow_mul]

/-- `s(u) = coneSum t u` with `t = Q^{1/2}`. -/
lemma n77_al1_s_eq (x u : ℂ) : n77_al1_s x u = coneSum (n27_Qp x (1 / 2)) u := by
  rw [n77_al1_s, coneSum, n77_al1_Q_eq]
  refine tsum_congr fun j ↦ sum_congr rfl fun m hm ↦ ?_
  have h := coneExp_le (mem_range.1 hm)
  obtain ⟨k, hk⟩ : ∃ k, j ^ 2 + 2 * j * m + j = k + (m ^ 2 + m + 1) :=
    ⟨j ^ 2 + 2 * j * m + j - (m ^ 2 + m + 1), by omega⟩
  have e1 : j ^ 2 + 2 * j * m + j - m ^ 2 - m - 1 = k := by omega
  have e2 : ((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) = (k : ℂ) := by
    have := congrArg (fun n : ℕ ↦ (n : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [e1, e2, n77_al1_Qp_nat]

/-- `𝒬₁(a) = −Q^{3/8}e^{−πia}·s(1/z)`, `1/z = e^{−2πia}`. -/
lemma n77_al1_Q1_eq (x a : ℂ) :
    n27_Q1 x a =
      -(n27_Qp x (3 / 8) * cexp (-(π * I * a))) * n77_al1_s x (cexp (-(2 * π * I * a))) := by
  rw [n27_Q1, n77_al1_s]
  congr 1
  refine tsum_congr fun j ↦ sum_congr rfl fun m _ ↦ ?_
  have e1 : cexp (-(2 * π * I * a * m)) = cexp (-(2 * π * I * a)) ^ m := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have e2 : n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2) =
      n27_Qp x ((j : ℂ) ^ 2 / 2) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
    rw [n77_al1_Qp_add]; ring_nf
  rw [n27_c, e1, e2, pow_add]
  ring

/-- **Theorem 343** (v293): for `|Q| < 1`, `t² = Q` and every `u ∈ ℂ`,
`N(u)·N(uQ) + t·[N(u)·s(uQ) + u·N(uQ)·s(u)] = (Q; Q)_∞`, with `N(u) = Σ Q^{j²}uʲ/(Q; Q)_j` and
`s(u) = Σ_{j>m≥0} (−1)^{j+m}uᵐQ^{e(j,m)}/(Q; Q)_j`, `Q^{e(j,m)} = t^{2e(j,m)}`.

Scope: the statement of the text for every `|Q| < 1`, with `Q^{1/2}` any square root `t` of `Q`
(the half-integral powers in `s` are the powers of `t`, `coneSum t u`). The proof is elementary
(a recursion for `s`, `QSeries.Analytic.coneSum_shift`, and Euler's series) and does not go
through the Mordell integrals of the text.
[formalises: v293 Theorem 343] -/
theorem n77_al1_theorem343 {Q t : ℂ} (hQ : ‖Q‖ < 1) (ht : t ^ 2 = Q) (u : ℂ) :
    n77_al1_N Q u * n77_al1_N Q (u * Q) +
        t * (n77_al1_N Q u * coneSum t (u * Q) + u * n77_al1_N Q (u * Q) * coneSum t u) =
      (Q; Q)_∞ := by
  subst ht
  have ht1 : ‖t‖ < 1 := by
    rw [norm_pow] at hQ
    by_contra h
    push Not at h
    nlinarith [norm_nonneg t]
  have hN : ∀ v, n77_al1_N (t ^ 2) v = rrSq t v := fun v ↦
    tsum_congr fun j ↦ by rw [← pow_mul]
  simp only [hN, mul_comm u (t ^ 2)]
  exact rrSq_coneSum_casoratian ht1 u

/-- Theorem 343 of v293 in the notation `Q = e^{−2πix}`, `Im x < 0`:
`N(u)N(uQ) + Q^{1/2}[N(u)s(uQ) + uN(uQ)s(u)] = (Q; Q)_∞`. -/
theorem n77_al1_casoratian {x : ℂ} (hx : x.im < 0) (u : ℂ) :
    n27_NQ x u * n27_NQ x (n27_Q x * u) + n27_Qp x (1 / 2) *
        (n27_NQ x u * n77_al1_s x (n27_Q x * u) + u * n27_NQ x (n27_Q x * u) * n77_al1_s x u) =
      (n27_Q x; n27_Q x)_∞ := by
  simp only [n77_al1_NQ_eq, n77_al1_s_eq]
  rw [n77_al1_Q_eq]
  exact rrSq_coneSum_casoratian (n77_al1_norm_t hx) u

lemma n77_al1_exp_shift (x a : ℂ) :
    cexp (-(2 * π * I * (a + x))) = n27_Q x * cexp (-(2 * π * I * a)) := by
  rw [n27_Q, ← Complex.exp_add]; ring_nf

lemma n77_al1_exp_shift_half (x a : ℂ) :
    cexp (-(π * I * (a + x))) = n27_Qp x (1 / 2) * cexp (-(π * I * a)) := by
  rw [n27_Qp, ← Complex.exp_add]; ring_nf

/-- The combination `ℬ(a)` of the proof of Corollary 162 of v293 (`u = 1/z = e^{−2πia}`):
`(Q^{1/2}/z)·N(Q/z)·𝒬₁(a) − Q^{3/8}e^{−πia}·N(1/z)·N(Q/z) + N(1/z)·𝒬₁(a + x) =
−e^{−πia}·Q^{3/8}·(Q; Q)_∞`. -/
theorem n77_al1_calB {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    n27_Qp x (1 / 2) * cexp (-(2 * π * I * a)) * n27_NQ x (cexp (-(2 * π * I * (a + x)))) *
          n27_Q1 x a -
        n27_Qp x (3 / 8) * cexp (-(π * I * a)) * n27_NQ x (cexp (-(2 * π * I * a))) *
          n27_NQ x (cexp (-(2 * π * I * (a + x)))) +
        n27_NQ x (cexp (-(2 * π * I * a))) * n27_Q1 x (a + x) =
      -(cexp (-(π * I * a)) * n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞) := by
  have h := n77_al1_casoratian hx (cexp (-(2 * π * I * a)))
  rw [n77_al1_Q1_eq, n77_al1_Q1_eq, n77_al1_exp_shift, n77_al1_exp_shift_half]
  rw [← h]
  ring

/-- **Lemma P418** (v292): `ℬ(Q) = Q^{3/8}·(Q; Q)_∞`, that is
`Q^{1/2}H(Q)·S₀ + G(Q)·H(Q) + Q^{1/2}G(Q)·S₁ = (Q; Q)_∞`; in the form used in Lemma P417 (b),
`Q^{1/2}H·𝒬₁(1) + G·H·Q^{3/8} + G·𝒬₁(1 + x) = Q^{3/8}(Q; Q)_∞`.

Scope: the setting of the text (`Im x < 0`, i.e. every `0 < |Q| < 1`); `G = N(1)`, `H = N(Q)`,
`S₀ = s(1)`, `S₁ = s(Q)`. The proof is that of v293 §3 Remark 1 (Theorem 343 at `u = 1`),
without Proposition M of v24 and Lemma P417 (b), which the text's own proof uses.
[formalises: v292 Lemma P418] -/
theorem n77_al1_lemmaP418 {x : ℂ} (hx : x.im < 0) :
    n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n77_al1_s x 1 + n27_NQ x 1 * n27_NQ x (n27_Q x) +
        n27_Qp x (1 / 2) * n27_NQ x 1 * n77_al1_s x (n27_Q x) = (n27_Q x; n27_Q x)_∞ ∧
    n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n27_Q1 x 1 +
        n27_NQ x 1 * n27_NQ x (n27_Q x) * n27_Qp x (3 / 8) + n27_NQ x 1 * n27_Q1 x (1 + x) =
      n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞ := by
  have h := n77_al1_casoratian hx 1
  have hB := n77_al1_calB hx 1
  have e1 : cexp (-(2 * π * I * 1)) = 1 := by
    rw [show -(2 * π * I * 1) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  have e2 : cexp (-(π * I * 1)) = -1 := by
    rw [show -(π * I * 1) = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e3 : cexp (-(2 * π * I * (1 + x))) = n27_Q x := by
    rw [n77_al1_exp_shift, e1, mul_one]
  rw [e1, e2, e3] at hB
  rw [mul_one] at h
  constructor
  · linear_combination h
  · linear_combination hB

end MockTheta.N77
