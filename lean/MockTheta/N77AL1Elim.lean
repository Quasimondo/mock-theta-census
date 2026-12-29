module

public import MockTheta.N77AL1Cas
import Mathlib.Tactic

/-!
# Corollary 162 of v293 and Lemma P417 of v292: the elimination between `a` and `a + x`

Notation of v55 §3, v56 §1, v292 §0, v293 §0 (`MockTheta.N27Defs`): `Im x < 0`, `b = √x`,
`Q = e^{−2πix}`, `z = e^{2πia}`, `z₁ = e^{2πia₁}`, `w̃ = e^{2πic₀/x}`, `ϵ = e^{2πic₀}`,
`N(u) = N_Q(u)` (`n27_NQ`). Between the points `a₁` and `a₁ + x` the Mordell integrals and the
sums `E` of Theorems 37, 38 of v55, v56 cancel:

* `n77_al1_cor162a`: `(Q^{1/2}/z)N(Q/z)I(a/b) − N(1/z)I((a + x)/b) =
  −b·C″(a)·e^{−πia}·Q^{3/8}(Q; Q)_∞`;
* `n77_al1_cor162b`: `(Q^{1/2}/z₁)N(Q/z₁)J₀(a₁/b) − N(1/z₁)J₀((a₁ + x)/b) =
  b·[r̂₀·𝒜 − C_{w̃}(a₁)·e^{−πia₁}·Q^{3/8}(Q; Q)_∞]` with `𝒜` of the text (`n77_al1_calA`);
* `n77_al1_lemmaP417`: the case `a = 1`, `c₀ = 0` (Lemma P417 of v292), with `𝒜(Q)`, `ℬ(Q)` of
  v292 §0 written with the double sums `S₀, S₁, T₀, T₁`.

The shift rules are those of v292 §2: `C(a + x) = −C(a)`, `E(a + x) = (Q^{1/2}/z)E(a)`,
`r̂₀(a₁ + x) = ϵ·r̂₀(a₁)`, and (M2). The value of the combination `ℬ` is Theorem 343
(`N77.n77_al1_calB`).
-/

@[expose] public section

open Complex Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N27 QSeries.Analytic

variable {x : ℂ}

lemma n77_al1_exp_k_shift (hx0 : x ≠ 0) (a : ℂ) (k : ℕ) :
    cexp (-(2 * π * I * (a + x) * (k + 1 / 2) / x)) =
      -cexp (-(2 * π * I * a * (k + 1 / 2) / x)) := by
  have e : -(2 * π * I * (a + x) * (k + 1 / 2) / x) =
      -(2 * π * I * a * (k + 1 / 2) / x) + ((2 * k + 1 : ℕ) : ℂ) * (-(π * I)) := by
    field_simp; push_cast; ring
  rw [e, Complex.exp_add, n27_red_exp_nat_mul_neg_pi_I, pow_succ, pow_mul]
  norm_num

lemma n77_al1_exp_sub_half (c : ℂ) (n : ℕ) :
    cexp (-(2 * π * I * (c - 1 / 2 - n))) = -cexp (-(2 * π * I * c)) := by
  have e : -(2 * π * I * (c - 1 / 2 - n)) = -(2 * π * I * c) + ((2 * n + 1 : ℕ) : ℂ) * (π * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, n27_red_exp_nat_mul_pi_I, pow_succ, pow_mul]
  norm_num

/-- `γ(c + x) = γ(c)·e^{−2πic}·Q^{1/2}`. -/
lemma n77_al1_gam_add_x (hx0 : x ≠ 0) (c : ℂ) :
    n27_gam x (c + x) = n27_gam x c * cexp (-(2 * π * I * c)) * n27_Qp x (1 / 2) := by
  simp only [n27_gam, n27_Qp, mul_assoc, ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- `C[r](a + x) = −C[r](a)`. -/
lemma n77_al1_Cof_add_x (hx : x.im < 0) (r : ℕ → ℂ) (a : ℂ) :
    n27_Cof x r (a + x) = -n27_Cof x r a := by
  rw [n27_Cof, n27_Cof, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [n77_al1_exp_k_shift (n27_x_ne_zero hx)]
  ring

/-- `E[r](a + x) = Q^{1/2}e^{−2πia}·E[r](a)`. -/
lemma n77_al1_Eof_add_x (hx : x.im < 0) (r : ℕ → ℂ) (a : ℂ) :
    n27_Eof x r (a + x) = n27_Qp x (1 / 2) * cexp (-(2 * π * I * a)) * n27_Eof x r a := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_Eof, n27_Eof, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [n77_al1_exp_k_shift hx0]
  have hs : ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a + x - 1 / 2 - i) =
      -(n27_Qp x (1 / 2) * cexp (-(2 * π * I * a))) *
        ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a - 1 / 2 - i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show a + x - 1 / 2 - (i : ℂ) = (a - 1 / 2 - i) + x by ring, n77_al1_gam_add_x hx0,
      n77_al1_exp_sub_half]
    ring
  rw [hs]
  ring

/-- `r̂₀(a₁ + x) = e^{2πic₀}·r̂₀(a₁)`. -/
lemma n77_al1_rhat_add_x (hx : x.im < 0) (c₀ a₁ : ℂ) :
    n27_rhat x c₀ (a₁ + x) = cexp (2 * π * I * c₀) * n27_rhat x c₀ a₁ := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_rhat, n27_rhat, mul_div_assoc', ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- `𝒜` of Corollary 162 (b) of v293:
`(Q^{1/2}/z₁)N(Q/z₁)𝒬₀^{c₀}(a) − iϵQ^{3/8}e^{−πia}N(1/z₁)N(Q/z₁) − ϵN(1/z₁)𝒬₀^{c₀}(a + x)`,
`a = a₁ + c₀`, `ϵ = e^{2πic₀}`. -/
def n77_al1_calA (x c₀ a₁ : ℂ) : ℂ :=
  n27_Qp x (1 / 2) * cexp (-(2 * π * I * a₁)) * n27_NQ x (cexp (-(2 * π * I * (a₁ + x)))) *
      n27_Q0 x c₀ (a₁ + c₀) -
    I * cexp (2 * π * I * c₀) * n27_Qp x (3 / 8) * cexp (-(π * I * (a₁ + c₀))) *
      n27_NQ x (cexp (-(2 * π * I * a₁))) * n27_NQ x (cexp (-(2 * π * I * (a₁ + x)))) -
    cexp (2 * π * I * c₀) * n27_NQ x (cexp (-(2 * π * I * a₁))) * n27_Q0 x c₀ (a₁ + x + c₀)

/-- **Corollary 162 (a)** (v293), the state integral: for `Im x < 0`, every `a` and every line
`b·(L* + iη)`, `−½ < η < ½`,
`(Q^{1/2}/z)·N(Q/z)·I(a/b) − N(1/z)·I((a + x)/b) = −b·C″(a)·e^{−πia}·Q^{3/8}·(Q; Q)_∞`.

Scope: the statement of the text, for the integral `n27_I x η` on every line `η ∈ (−½, ½)`
(the text: the line of Theorem 37); `1/z = e^{−2πia}`, `Q/z = e^{−2πi(a + x)}`.
[formalises: v293 Corollary 162 (a)] -/
theorem n77_al1_cor162a (hx : x.im < 0) (a : ℂ) {η : ℝ} (hη : -(1 / 2) < η) (hη2 : η < 1 / 2) :
    n27_Qp x (1 / 2) * cexp (-(2 * π * I * a)) * n27_NQ x (cexp (-(2 * π * I * (a + x)))) *
        n27_I x η (a / n27_b x) -
      n27_NQ x (cexp (-(2 * π * I * a))) * n27_I x η ((a + x) / n27_b x) =
    -(n27_b x * n27_Cof x (n27_rho2 x) a * cexp (-(π * I * a)) * n27_Qp x (3 / 8) *
      (n27_Q x; n27_Q x)_∞) := by
  rw [n27_I_eq_T37I hx a hη hη2, n27_I_eq_T37I hx (a + x) hη hη2, n27_T37I, n27_T37I,
    n77_al1_Cof_add_x hx, n77_al1_Eof_add_x hx,
    show a + x - 1 / 2 = (a - 1 / 2) + x by ring, n27_mu_add_x hx]
  have hB := n77_al1_calB hx a
  have g2 := n77_al1_exp_sub_half a 0
  have g3 : cexp (-(π * I * (a - 1 / 2))) = I * cexp (-(π * I * a)) := by
    rw [show -(π * I * (a - 1 / 2)) = -(π * I * a) + π * I / 2 by ring, Complex.exp_add,
      show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp
    ring
  simp only [Nat.cast_zero, sub_zero] at g2
  set C := n27_Cof x (n27_rho2 x) a
  set N := n27_NQ x (cexp (-(2 * π * I * a)))
  set N' := n27_NQ x (cexp (-(2 * π * I * (a + x))))
  linear_combination (n27_b x * N * N' * C * n27_Qp x (1 / 2) * n27_mu x (a - 1 / 2)) * g2 +
    (n27_b x * N * N' * C * I * n27_Qp x (3 / 8)) * g3 + (n27_b x * C) * hB +
    (n27_b x * N * N' * C * n27_Qp x (3 / 8) * cexp (-(π * I * a))) * Complex.I_sq

/-- **Corollary 162 (b)** (v293), the kernel integral: for `Im x < 0`, `c₀ ∈ ℂ` with the
conditions of Theorem 38 of v56 (on the line `b·(L* + iη)`), every `a₁` and `a = a₁ + c₀`,
`(Q^{1/2}/z₁)·N(Q/z₁)·J₀(a₁/b) − N(1/z₁)·J₀((a₁ + x)/b) =
b·[r̂₀·𝒜 − C_{w̃}(a₁)·e^{−πia₁}·Q^{3/8}·(Q; Q)_∞]`.

Scope: the statement of the text, with the hypotheses of `N27.n27_theorem38` (they do not
depend on `a₁`, so they hold at `a₁` and `a₁ + x` together); `1/z₁ = e^{−2πia₁}`,
`Q/z₁ = e^{−2πi(a₁ + x)}`.
[formalises: v293 Corollary 162 (b)] -/
theorem n77_al1_cor162b (hx : x.im < 0) (a₁ c₀ : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (hc : -(1 / 2) < η - c₀.im / x.im) (hc2 : η - c₀.im / x.im < 1 / 2)
    (hω : ∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) :
    n27_Qp x (1 / 2) * cexp (-(2 * π * I * a₁)) * n27_NQ x (cexp (-(2 * π * I * (a₁ + x)))) *
        n27_J x (cexp (2 * π * I * c₀ / x)) η (a₁ / n27_b x) -
      n27_NQ x (cexp (-(2 * π * I * a₁))) *
        n27_J x (cexp (2 * π * I * c₀ / x)) η ((a₁ + x) / n27_b x) =
    n27_b x * (n27_rhat x c₀ a₁ * n77_al1_calA x c₀ a₁ -
      n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ * cexp (-(π * I * a₁)) *
        n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞) := by
  have hm1 : n27_mu x (a₁ + x + c₀) = n27_Qp x (1 / 2) * cexp (-(2 * π * I * (a₁ + c₀))) *
      n27_mu x (a₁ + c₀) + I * n27_Qp x (3 / 8) * cexp (-(π * I * (a₁ + c₀))) := by
    rw [show a₁ + x + c₀ = (a₁ + c₀) + x by ring, n27_mu_add_x hx]
  have hm2 : n27_mu x (a₁ + x - 1 / 2) = n27_Qp x (1 / 2) * cexp (-(2 * π * I * (a₁ - 1 / 2))) *
      n27_mu x (a₁ - 1 / 2) + I * n27_Qp x (3 / 8) * cexp (-(π * I * (a₁ - 1 / 2))) := by
    rw [show a₁ + x - 1 / 2 = (a₁ - 1 / 2) + x by ring, n27_mu_add_x hx]
  rw [n27_theorem38 hx a₁ c₀ hη hη2 hc hc2 hω, n27_theorem38 hx (a₁ + x) c₀ hη hη2 hc hc2 hω,
    n27_T38, n27_T38, n77_al1_Cof_add_x hx, n77_al1_Eof_add_x hx, n77_al1_rhat_add_x hx, hm1, hm2]
  have hB := n77_al1_calB hx a₁
  have g1 : cexp (2 * π * I * c₀) * cexp (-(2 * π * I * (a₁ + c₀))) = cexp (-(2 * π * I * a₁)) := by
    rw [← Complex.exp_add]; ring_nf
  have g2 := n77_al1_exp_sub_half a₁ 0
  have g3 : cexp (-(π * I * (a₁ - 1 / 2))) = I * cexp (-(π * I * a₁)) := by
    rw [show -(π * I * (a₁ - 1 / 2)) = -(π * I * a₁) + π * I / 2 by ring, Complex.exp_add,
      show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp
    ring
  simp only [Nat.cast_zero, sub_zero] at g2
  rw [n77_al1_calA]
  set C := n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁
  set N := n27_NQ x (cexp (-(2 * π * I * a₁)))
  set N' := n27_NQ x (cexp (-(2 * π * I * (a₁ + x))))
  set r := n27_rhat x c₀ a₁
  linear_combination (-(n27_b x * N * N' * r * n27_Qp x (1 / 2) * n27_mu x (a₁ + c₀))) * g1 +
    (n27_b x * N * N' * C * n27_Qp x (1 / 2) * n27_mu x (a₁ - 1 / 2)) * g2 +
    (n27_b x * N * N' * C * I * n27_Qp x (3 / 8)) * g3 + (n27_b x * C) * hB +
    (n27_b x * N * N' * C * n27_Qp x (3 / 8) * cexp (-(π * I * a₁))) * Complex.I_sq

/-- **Corollary 162** (v293), both parts: under the hypotheses of Theorem 38 of v56 at `c₀`
(on the line `b·(L* + iη)`), the eliminations (a) for `I` (at every `a`) and (b) for `J₀` (at
every `a₁`) hold; see `n77_al1_cor162a`, `n77_al1_cor162b`.

Scope: as in `n77_al1_cor162a` and `n77_al1_cor162b`; (a) holds on every line `η ∈ (−½, ½)`.
[formalises: v293 Corollary 162] -/
theorem n77_al1_cor162 (hx : x.im < 0) (a a₁ c₀ : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (hc : -(1 / 2) < η - c₀.im / x.im) (hc2 : η - c₀.im / x.im < 1 / 2)
    (hω : ∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) :
    (n27_Qp x (1 / 2) * cexp (-(2 * π * I * a)) * n27_NQ x (cexp (-(2 * π * I * (a + x)))) *
        n27_I x η (a / n27_b x) -
      n27_NQ x (cexp (-(2 * π * I * a))) * n27_I x η ((a + x) / n27_b x) =
    -(n27_b x * n27_Cof x (n27_rho2 x) a * cexp (-(π * I * a)) * n27_Qp x (3 / 8) *
      (n27_Q x; n27_Q x)_∞)) ∧
    (n27_Qp x (1 / 2) * cexp (-(2 * π * I * a₁)) * n27_NQ x (cexp (-(2 * π * I * (a₁ + x)))) *
        n27_J x (cexp (2 * π * I * c₀ / x)) η (a₁ / n27_b x) -
      n27_NQ x (cexp (-(2 * π * I * a₁))) *
        n27_J x (cexp (2 * π * I * c₀ / x)) η ((a₁ + x) / n27_b x) =
    n27_b x * (n27_rhat x c₀ a₁ * n77_al1_calA x c₀ a₁ -
      n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ * cexp (-(π * I * a₁)) *
        n27_Qp x (3 / 8) * (n27_Q x; n27_Q x)_∞)) :=
  ⟨n77_al1_cor162a hx a hη hη2, n77_al1_cor162b hx a₁ c₀ hη hη2 hc hc2 hω⟩

/-- `T₀ = Σ_{j>m≥0} Q^{e(j,m)}/(Q; Q)_j` (v292 §0). -/
def n77_al1_T0 (x : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j,
    n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2) / (n27_Q x; n27_Q x)_j

/-- `T₁ = Σ_{j>m≥0} Q^{e(j,m)+m}/(Q; Q)_j` (v292 §0). -/
def n77_al1_T1 (x : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j,
    n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2 + m) / (n27_Q x; n27_Q x)_j

lemma n77_al1_exp_int (m : ℕ) : cexp (-(2 * π * I * 1 * m)) = 1 := by
  rw [show -(2 * π * I * 1 * m) = ((-(m : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- `𝒬₀(1) = −iQ^{3/8}T₀`. -/
lemma n77_al1_Q0_one (x : ℂ) : n27_Q0 x 0 1 = -(I * n27_Qp x (3 / 8) * n77_al1_T0 x) := by
  have e2 : cexp (-(π * I * 1)) = -1 := by
    rw [mul_one, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [n27_Q0, n77_al1_T0, e2]
  have : ∀ j : ℕ, ∀ m : ℕ, n27_c x j * cexp (2 * π * I * j * 0) * cexp (-(2 * π * I * 1 * m)) *
      n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2) / (n27_Q x; n27_Q x)_j := by
    intro j m
    have h : n27_Qp x ((j : ℂ) ^ 2 / 2) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
        n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2) := by
      rw [n77_al1_Qp_add]; ring_nf
    rw [n77_al1_exp_int, mul_zero, Complex.exp_zero, n27_c, ← h]
    ring
  simp only [this]
  ring

/-- `𝒬₀(1 + x) = −iQ^{3/8}Q^{1/2}T₁`. -/
lemma n77_al1_Q0_one_add (x : ℂ) :
    n27_Q0 x 0 (1 + x) = -(I * n27_Qp x (3 / 8) * n27_Qp x (1 / 2) * n77_al1_T1 x) := by
  have e2 : cexp (-(π * I * (1 + x))) = -n27_Qp x (1 / 2) := by
    rw [show (1 : ℂ) + x = 1 + x from rfl, n77_al1_exp_shift_half, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I]; norm_num
  rw [n27_Q0, n77_al1_T1, e2]
  have : ∀ j : ℕ, ∀ m : ℕ, n27_c x j * cexp (2 * π * I * j * 0) *
      cexp (-(2 * π * I * (1 + x) * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2 + m) /
        (n27_Q x; n27_Q x)_j := by
    intro j m
    have h1 : cexp (-(2 * π * I * (1 + x) * m)) = n27_Qp x m := by
      rw [show -(2 * π * I * (1 + x) * m) = -(2 * π * I * 1 * m) + -(2 * π * I * m * x) by ring,
        Complex.exp_add, n77_al1_exp_int, one_mul, n27_Qp]
    have h : n27_Qp x ((j : ℂ) ^ 2 / 2) * n27_Qp x m *
        n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
        n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m - m ^ 2 + j - m - 1) / 2 + m) := by
      rw [n77_al1_Qp_add, n77_al1_Qp_add]; ring_nf
    rw [h1, mul_zero, Complex.exp_zero, n27_c, ← h]
    ring
  simp only [this]
  ring

/-- **Lemma P417** (v292), the elimination between the two classical points: for `Im x < 0`,

* (a) `Q^{1/2}H(Q)·J(1/b) − G(Q)·J(b + 1/b) = b·[r₀·𝒜(Q) + C(1)·ℬ(Q)]`;
* (b) `Q^{1/2}H(Q)·I(1/b) − G(Q)·I(b + 1/b) = b·C″(1)·ℬ(Q)`,

with `ℬ(Q) = Q^{3/8}[Q^{1/2}H·S₀ + G·H + Q^{1/2}G·S₁]`,
`𝒜(Q) = iQ^{3/8}[−Q^{1/2}H·T₀ + G·H + Q^{1/2}G·T₁]`, `r₀ = 1/(P; P²)_∞`.

Scope: the statement of the text for the integrals of Theorem 37 of v55 along `b·L*`
(`n27_J x 1 0`, `n27_I x 0`), with `b + 1/b` written `(1 + x)/b`; `G = N(1)`, `H = N(Q)`,
`C(1) = C[ρ](1)`, `C″(1) = C[ρ″](1)`. It is the case `a = 1`, `c₀ = 0` of Corollary 162 of v293.
[formalises: v292 Lemma P417] -/
theorem n77_al1_lemmaP417 (hx : x.im < 0) :
    n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n27_J x 1 0 (1 / n27_b x) -
        n27_NQ x 1 * n27_J x 1 0 ((1 + x) / n27_b x) =
      n27_b x * (1 / (n27_P x; n27_P x ^ 2)_∞ *
          (I * n27_Qp x (3 / 8) * (-(n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n77_al1_T0 x) +
            n27_NQ x 1 * n27_NQ x (n27_Q x) + n27_Qp x (1 / 2) * n27_NQ x 1 * n77_al1_T1 x)) +
        n27_Cof x (n27_rho x 1) 1 * (n27_Qp x (3 / 8) *
          (n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n77_al1_s x 1 +
            n27_NQ x 1 * n27_NQ x (n27_Q x) +
            n27_Qp x (1 / 2) * n27_NQ x 1 * n77_al1_s x (n27_Q x)))) ∧
    n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n27_I x 0 (1 / n27_b x) -
        n27_NQ x 1 * n27_I x 0 ((1 + x) / n27_b x) =
      n27_b x * n27_Cof x (n27_rho2 x) 1 * (n27_Qp x (3 / 8) *
          (n27_Qp x (1 / 2) * n27_NQ x (n27_Q x) * n77_al1_s x 1 +
            n27_NQ x 1 * n27_NQ x (n27_Q x) +
            n27_Qp x (1 / 2) * n27_NQ x 1 * n77_al1_s x (n27_Q x))) := by
  have e1 : cexp (-(2 * π * I * 1)) = 1 := by
    rw [show -(2 * π * I * 1) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  have e2 : cexp (-(π * I * 1)) = -1 := by
    rw [mul_one, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e3 : cexp (-(2 * π * I * (1 + x))) = n27_Q x := by
    rw [n77_al1_exp_shift, e1, mul_one]
  have hP := (n77_al1_lemmaP418 hx).1
  simp only [one_div] at hP
  constructor
  · have h := n77_al1_cor162b hx 1 0 (η := 0) (by norm_num) (by norm_num) (by simp) (by simp)
      (by simpa using n27_P_pow_ne_one hx)
    have hr : n27_rhat x 0 1 = 1 / (n27_P x; n27_P x ^ 2)_∞ := by simp [n27_rhat]
    rw [n77_al1_calA, hr] at h
    simp only [add_zero, mul_zero, zero_div, Complex.exp_zero, e1, e2, e3,
      n77_al1_Q0_one, n77_al1_Q0_one_add] at h
    simp only [one_div] at h ⊢
    linear_combination h - (n27_b x * n27_Cof x (n27_rho x 1) 1 * n27_Qp x (3 / 8)) * hP
  · have h := n77_al1_cor162a hx 1 (η := 0) (by norm_num) (by norm_num)
    simp only [e1, e2, e3, one_div] at h ⊢
    linear_combination h - (n27_b x * n27_Cof x (n27_rho2 x) 1 * n27_Qp x (3 / 8)) * hP

end MockTheta.N77
