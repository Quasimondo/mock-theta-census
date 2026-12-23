module

public import MockTheta.LemmaP252f
import Mathlib.Tactic

/-!
# v213 Lemma P252 for general `A`, `B`, part 1: part (a), the phase and the summand

`F_s(q) = Σ_m s^m·q^{Am²/2 + Bm}/(q; q)_m` at `q = e^{−h}`. Part (a) of the lemma: every term is at
most `exp(Ψ(hm)/h − Bhm)`, with `Ψ(μ) = μ·log s − Aμ²/2 + π²/6 − Li₂(e^{−μ})` (any real `A`, `B`,
`s > 0`), from `h·(−log(1 − e^{−hj})) ≤ Li₂(e^{−h(j−1)}) − Li₂(e^{−hj})` termwise in the series of
`Li₂`. For part (b) the parameters are `A ≥ 0`, `B` and the saddle variable `X ∈ (0, 1)`
(`Prm`), with `s = (1 − X)/X^A`; the summand is `T_m = (h/2π)^{1/2}e^{Ψ(hm)/h}𝒢(hm, h)` as in the
case `A = ½`, `B = ¼` (`MockTheta/LemmaP252a.lean`), and `Ψ(μ* + v) ≤ Ψ(μ*) − Av²/2 − X·E(v)`,
`E(v) = e^{−v} − 1 + v`, `μ* = −log X`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.Z5.P252

open MockTheta.V190 MockTheta.V213
open MockTheta.V213.P252 (Pq Pq_eq Pq_ne norm_expneg_lt norm_Qpow_lt inv_pochQ_eq eta_formula Qt
  norm_inv_Qt_le summable_Li2R)

/-! ### Part (a) -/

/-- `Ψ(μ) = μ·log s − Aμ²/2 + π²/6 − Li₂(e^{−μ})`. -/
def PsiA (A s μ : ℝ) : ℝ := μ * Real.log s - A * μ ^ 2 / 2 + π ^ 2 / 6 - V189.Li2R (Real.exp (-μ))

/-- `(q; q)_m` at `q = e^{−h}`. -/
def pochR (h : ℝ) (m : ℕ) : ℝ := ∏ j ∈ Finset.range m, (1 - Real.exp (-(h * (j + 1))))

/-- The term `s^m·q^{Am²/2 + Bm}/(q; q)_m` at `q = e^{−h}`. -/
def termA (A B s h : ℝ) (m : ℕ) : ℝ :=
  s ^ m * Real.exp (-(h * (A * m ^ 2 / 2 + B * m))) / pochR h m

/-- `F_s(e^{−h}) = Σ_m s^m·e^{−h(Am²/2 + Bm)}/(e^{−h}; e^{−h})_m`. -/
def Fs (A B s h : ℝ) : ℝ := ∑' m : ℕ, termA A B s h m

lemma pochR_pos {h : ℝ} (hh : 0 < h) (m : ℕ) : 0 < pochR h m :=
  Finset.prod_pos fun j _ ↦ by
    have : Real.exp (-(h * (j + 1))) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < h * ((j : ℝ) + 1) := by positivity
      linarith)
    linarith

/-- `h·(−log(1 − u)) ≤ Li₂(ue^h) − Li₂(u)` for `0 ≤ u`, `ue^h ≤ 1`. -/
lemma log_step {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (hu1 : u * Real.exp h ≤ 1) :
    h * -Real.log (1 - u) ≤ V189.Li2R (u * Real.exp h) - V189.Li2R u := by
  have he : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hu1' : u ≤ 1 := by nlinarith
  have hult : u < 1 ∨ u = 1 := lt_or_eq_of_le hu1'
  rcases hult with hlt | heq
  swap
  · -- `u = 1` forces `h = 0`
    have : Real.exp h = 1 := by rw [heq] at hu1; linarith
    have h0 : h = 0 := by simpa using this
    simp [h0]
  have h1 := (summable_Li2R (by positivity) hu1).hasSum
  have h2 := (summable_Li2R hu hu1').hasSum
  have h3 := (Real.hasSum_pow_div_log_of_abs_lt_one (show |u| < 1 by
    rw [abs_of_nonneg hu]; exact hlt)).mul_left h
  have hterm : ∀ n : ℕ, h * (u ^ (n + 1) / ((n : ℝ) + 1)) ≤
      (u * Real.exp h) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx := Real.add_one_le_exp (h * ((n : ℝ) + 1))
    have e : (u * Real.exp h) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 =
        u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 * (Real.exp (h * ((n : ℝ) + 1)) - 1) := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    have e2 : h * (u ^ (n + 1) / ((n : ℝ) + 1)) =
        u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 * (h * ((n : ℝ) + 1)) := by field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have := hasSum_le hterm h3 (h1.sub h2)
  rw [← V189.Li2R_eq_tsum, ← V189.Li2R_eq_tsum] at this
  linarith

/-- `1/(q; q)_m ≤ exp((π²/6 − Li₂(e^{−hm}))/h)`. -/
lemma pochR_ge {h : ℝ} (hh : 0 < h) (m : ℕ) :
    Real.exp (-((π ^ 2 / 6 - V189.Li2R (Real.exp (-(h * m)))) / h)) ≤ pochR h m := by
  induction m with
  | zero => simp [pochR, V189.Li2R_one]
  | succ m ih =>
    rw [pochR, Finset.prod_range_succ, ← pochR]
    set u := Real.exp (-(h * ((m : ℝ) + 1)))
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < h * ((m : ℝ) + 1) := by positivity
      linarith)
    have hue : u * Real.exp h = Real.exp (-(h * m)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep := log_step hh.le hu0.le (by rw [hue]; exact Real.exp_le_one_iff.2 (by
      have : 0 ≤ h * (m : ℝ) := by positivity
      linarith))
    rw [hue] at hstep
    have hlog : Real.exp (-((V189.Li2R (Real.exp (-(h * m))) - V189.Li2R u) / h)) ≤ 1 - u := by
      rw [← Real.exp_log (show 0 < 1 - u by linarith)]
      apply Real.exp_le_exp.2
      have : -Real.log (1 - u) ≤ (V189.Li2R (Real.exp (-(h * m))) - V189.Li2R u) / h := by
        rw [le_div_iff₀ hh]; linarith
      linarith
    have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast, show Real.exp (-(h * ((m : ℝ) + 1))) = u from rfl]
    have e : -((π ^ 2 / 6 - V189.Li2R u) / h) = -((π ^ 2 / 6 -
        V189.Li2R (Real.exp (-(h * m)))) / h) +
        -((V189.Li2R (Real.exp (-(h * m))) - V189.Li2R u) / h) := by ring
    rw [e, Real.exp_add]
    exact mul_le_mul ih hlog (Real.exp_pos _).le (pochR_pos hh m).le

/-- **Lemma P252 (a)**: `s^m·Q^{Am²/2 + Bm}/(Q; Q)_m ≤ exp(Ψ(hm)/h − B·hm)`. -/
lemma termA_le {A B s h : ℝ} (hs : 0 < s) (hh : 0 < h) (m : ℕ) :
    termA A B s h m ≤ Real.exp (PsiA A s (h * m) / h - B * (h * m)) := by
  have hp := pochR_pos hh m
  rw [termA, div_le_iff₀ hp]
  have hsm : s ^ m = Real.exp (m * Real.log s) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hs m)]
  set a := m * Real.log s + -(h * (A * m ^ 2 / 2 + B * m))
  rw [hsm, show Real.exp (m * Real.log s) * Real.exp (-(h * (A * m ^ 2 / 2 + B * m))) =
    Real.exp a from (Real.exp_add _ _).symm]
  set c := (π ^ 2 / 6 - V189.Li2R (Real.exp (-(h * m)))) / h
  have e : PsiA A s (h * m) / h - B * (h * m) = a + c := by
    simp only [a, c]; rw [PsiA]; field_simp; ring
  rw [e, Real.exp_add a c]
  have := pochR_ge hh m
  have h2 : 1 ≤ Real.exp c * pochR h m := by
    have h3 := mul_le_mul_of_nonneg_left this (Real.exp_pos c).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  have hE := Real.exp_pos a
  calc Real.exp a = Real.exp a * 1 := (mul_one _).symm
    _ ≤ Real.exp a * (Real.exp c * pochR h m) := mul_le_mul_of_nonneg_left h2 hE.le
    _ = _ := by ring

/-! ### The parameters of part (b) -/

/-- The parameters: `A ≥ 0`, `B` real, and `X ∈ (0, 1)`; then `s = (1 − X)/X^A`. -/
structure Prm where
  /-- `A`. -/
  A : ℝ
  /-- `B`. -/
  B : ℝ
  /-- `X = e^{−μ*}`. -/
  X : ℝ
  hA : 0 ≤ A
  hX0 : 0 < X
  hX1 : X < 1

variable (P : Prm)

/-- `μ* = −log X`. -/
def mu : ℝ := -Real.log P.X

lemma mu_pos : 0 < mu P := by
  rw [mu, neg_pos]; exact Real.log_neg P.hX0 P.hX1

lemma exp_neg_mu : Real.exp (-mu P) = P.X := by
  rw [mu, neg_neg, Real.exp_log P.hX0]

/-- `log s = log(1 − X) + Aμ*`. -/
def ls : ℝ := Real.log (1 - P.X) + P.A * mu P

/-- `s = (1 − X)·e^{Aμ*}`. -/
def sP : ℝ := Real.exp (ls P)

lemma sP_pos : 0 < sP P := Real.exp_pos _

lemma log_sP : Real.log (sP P) = ls P := Real.log_exp _

/-- `1 − X = s·X^A`. -/
lemma one_sub_X_eq : 1 - P.X = sP P * P.X ^ P.A := by
  have hX := P.hX0
  rw [sP, ls, Real.exp_add, Real.exp_log (by linarith [P.hX1]), Real.rpow_def_of_pos hX, mu]
  rw [mul_assoc, ← Real.exp_add]
  have : P.A * -Real.log P.X + Real.log P.X * P.A = 0 := by ring
  rw [this, Real.exp_zero, mul_one]

/-- `Ψ(μ) = μ·log s − Aμ²/2 + π²/6 − Li₂(e^{−μ})`, complex `μ`. -/
def PsiQ (μ : ℂ) : ℂ := μ * ls P - P.A * μ ^ 2 / 2 + π ^ 2 / 6 - V210.Li2 (cexp (-μ))

/-- The amplitude `𝒢(μ, h) = e^{−Bμ}(1 − x)^{−1/2}e^{−R(x, h/2) − h/24}/(Q̃; Q̃)_∞`,
`x = e^{−μ}`. -/
def Gq (h : ℝ) (μ : ℂ) : ℂ :=
  cexp (-P.B * μ - Complex.log (1 - cexp (-μ)) - V210.logPoch (cexp (-μ)) (h / 2) +
    V210.Li2 (cexp (-μ)) / h - h / 24) / Qt h

/-- `F(μ, h) = (h/2π)^{1/2}·e^{Ψ(μ)/h}·𝒢(μ, h)`. -/
def Fq (h : ℝ) (μ : ℂ) : ℂ :=
  (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (PsiQ P μ / h) * Gq P h μ

/-- The summand `T_m = s^m·e^{−h(Am²/2 + Bm)}/(Q; Q)_m`. -/
def Tm (h : ℝ) (m : ℕ) : ℂ :=
  ((sP P : ℝ) : ℂ) ^ m * cexp (-(h : ℂ) * (P.A * (m : ℂ) ^ 2 / 2 + P.B * m)) /
    V189.pochQ (cexp (-h)) m

lemma pochQ_eq (h : ℝ) (m : ℕ) : V189.pochQ (cexp (-h)) m = ((pochR h m : ℝ) : ℂ) := by
  rw [V189.pochQ, pochR]; push_cast
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring

lemma Tm_eq (h : ℝ) (m : ℕ) : Tm P h m = ((termA P.A P.B (sP P) h m : ℝ) : ℂ) := by
  rw [Tm, termA, pochQ_eq]; push_cast; rw [neg_mul]

/-- **The summand**: `T_m = F(hm, h)` for `m ≥ 1`. -/
lemma term_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : m ≠ 0) : Tm P h m = Fq P h (h * m) := by
  have hx : cexp (-(h : ℂ)) ^ m = cexp (-(h * m)) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have hxn : ‖cexp (-((h : ℂ) * m))‖ < 1 := by rw [← hx]; exact norm_Qpow_lt hh hm
  have h1x : 1 - cexp (-((h : ℂ) * m)) ≠ 0 := fun h0 ↦ by
    rw [show cexp (-((h : ℂ) * m)) = 1 by linear_combination -h0, norm_one] at hxn
    exact lt_irrefl _ hxn
  have hsm : ((sP P : ℝ) : ℂ) ^ m = cexp (m * ls P) := by
    rw [sP, ← ofReal_pow, ← Real.exp_nat_mul, ofReal_exp]; push_cast; ring_nf
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hAR :
      (((2 * π / h) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity),
      show 2 * π / h * (h / (2 * π)) = 1 by field_simp, Real.one_rpow, ofReal_one]
  rw [Tm, div_eq_mul_inv, inv_pochQ_eq hh hm, Pq_eq hh (norm_Qpow_lt hh hm), eta_formula hh, hx,
    hsm]
  rw [← Complex.exp_log h1x]
  simp only [Fq, Gq, PsiQ]
  rw [show Pq (4 * π ^ 2 / h) (cexp (-(4 * π ^ 2 / h : ℝ))) = Qt h from rfl,
    eq_inv_of_mul_eq_one_right hAR]
  set x := cexp (-((h : ℂ) * m))
  have key : cexp (m * ls P) * cexp (-(h : ℂ) * (P.A * (m : ℂ) ^ 2 / 2 + P.B * m)) *
      cexp (-V210.logPoch x (h / 2)) =
      cexp (Complex.log (1 - x)) * cexp (-(π ^ 2 / (6 * h)) + h / 24) *
      (cexp ((h * m * ls P - P.A * (h * m) ^ 2 / 2 + π ^ 2 / 6 - V210.Li2 x) / h) *
        cexp (-P.B * (h * m) - Complex.log (1 - x) -
          V210.logPoch x (h / 2) + V210.Li2 x / h - h / 24)) := by
    simp only [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hE : cexp (Complex.log (1 - x)) * cexp (-(π ^ 2 / (6 * h)) + h / 24) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  set A : ℂ := (((2 * π / h) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set eLD := cexp (Complex.log (1 - x)) * cexp (-(π ^ 2 / (6 * h)) + h / 24)
  set E1 := cexp ((h * m * ls P - P.A * (h * m) ^ 2 / 2 + π ^ 2 / 6 - V210.Li2 x) / h)
  set E2 := cexp (-P.B * (h * m) - Complex.log (1 - x) -
    V210.logPoch x (h / 2) + V210.Li2 x / h - h / 24)
  set Xa := cexp (m * ls P) * cexp (-(h : ℂ) * (P.A * (m : ℂ) ^ 2 / 2 + P.B * m))
  set Y := cexp (-V210.logPoch x (h / 2))
  calc Xa * (Y / (cexp (Complex.log (1 - x)) *
        (A * cexp (-(π ^ 2 / (6 * h)) + h / 24) * Qt h)))
      = Xa * Y / eLD / A / Qt h := by simp only [eLD]; ring
    _ = A⁻¹ * E1 * (E2 / Qt h) := by rw [key, mul_div_cancel_left₀ _ hE]; ring

/-! ### The real phase -/

/-- `Ψ` on the real axis. -/
def PsiR (μ : ℝ) : ℝ := PsiA P.A (sP P) μ

lemma PsiR_eq (μ : ℝ) :
    PsiR P μ = μ * ls P - P.A * μ ^ 2 / 2 + π ^ 2 / 6 - V189.Li2R (Real.exp (-μ)) := by
  rw [PsiR, PsiA, log_sP]

lemma PsiQ_ofReal (μ : ℝ) : PsiQ P μ = PsiR P μ := by
  rw [PsiQ, PsiR_eq, show cexp (-(μ : ℂ)) = ((Real.exp (-μ) : ℝ) : ℂ) by push_cast; rfl,
    P251.Li2_ofReal']
  push_cast; ring

/-- `E(v) = e^{−v} − 1 + v ≥ 0`. -/
def Ef (v : ℝ) : ℝ := Real.exp (-v) - 1 + v

lemma Ef_nonneg (v : ℝ) : 0 ≤ Ef v := by
  have := Real.add_one_le_exp (-v); unfold Ef; linarith

lemma Ef_pos {v : ℝ} (hv : v ≠ 0) : 0 < Ef v := by
  have := Real.add_one_lt_exp (show -v ≠ 0 by simpa using hv); unfold Ef; linarith

/-- `Ψ(μ* + v) ≤ Ψ(μ*) − Av²/2 − X·E(v)` for `v ≥ −μ*`: termwise `e^{−nv} ≥ 1 − nv` in the series
of `Li₂`, keeping the first term. -/
lemma PsiR_le {v : ℝ} (hv : -mu P ≤ v) :
    PsiR P (mu P + v) ≤ PsiR P (mu P) - P.A * v ^ 2 / 2 - P.X * Ef v := by
  set X := P.X with hXdef
  have hX0 : 0 < X := P.hX0
  have hX1 : X < 1 := P.hX1
  have hx : Real.exp (-(mu P + v)) = X * Real.exp (-v) := by
    rw [neg_add, Real.exp_add, exp_neg_mu]
  have hx1 : X * Real.exp (-v) ≤ 1 := by
    rw [← hx]; exact Real.exp_le_one_iff.2 (by linarith)
  have hx0 : 0 ≤ X * Real.exp (-v) := by positivity
  have h1 := (summable_Li2R hx0 hx1).hasSum
  have h2 := (summable_Li2R hX0.le hX1.le).hasSum
  have h3 := Real.hasSum_pow_div_log_of_abs_lt_one (show |X| < 1 by rw [abs_of_pos hX0]; exact hX1)
  have hterm : ∀ n : ℕ, 0 ≤ (X * Real.exp (-v)) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
      X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + v * (X ^ (n + 1) / ((n : ℝ) + 1)) := fun n ↦ by
    have he := Real.add_one_le_exp (((n : ℝ) + 1) * -v)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : (X * Real.exp (-v)) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
        X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + v * (X ^ (n + 1) / ((n : ℝ) + 1)) =
        X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 *
          (Real.exp (((n : ℝ) + 1) * -v) - 1 + ((n : ℝ) + 1) * v) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      field_simp
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)
  have hs := le_hasSum ((h1.sub h2).add (h3.mul_left v)) 0 (fun j _ ↦ hterm j)
  simp only [zero_add, pow_one, Nat.cast_zero, one_pow, div_one] at hs
  rw [← V189.Li2R_eq_tsum, ← V189.Li2R_eq_tsum] at hs
  simp only [PsiR_eq]
  rw [hx, exp_neg_mu, ls]
  have hE : X * Real.exp (-v) - X + v * X = X * Ef v := by unfold Ef; ring
  rw [hE] at hs
  nlinarith [hs]

/-- `Ψ* = Ψ(μ*)`. -/
def Pst : ℝ := PsiR P (mu P)

lemma PsiR_le_Pst {x : ℝ} (hx : 0 ≤ x) : PsiR P x ≤ Pst P := by
  have := PsiR_le P (v := x - mu P) (by linarith)
  rw [add_sub_cancel] at this
  have := Ef_nonneg (x - mu P)
  have := P.hA
  have := P.hX0
  unfold Pst
  nlinarith [sq_nonneg (x - mu P), mul_nonneg P.hX0.le (Ef_nonneg (x - mu P))]

/-! ### Bounds for the amplitude and the summand -/

/-- The constant of the bound of `𝒢` for `a ≤ Re μ ≤ 2μ*`. -/
def CG (a : ℝ) : ℝ :=
  Real.exp (|P.B| * (2 * mu P) - Real.log (1 - Real.exp (-a)) / 2 + 16 / 3 + 2)

lemma CG_pos (a : ℝ) : 0 < CG P a := Real.exp_pos _

lemma norm_Gq_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {a : ℝ} (ha : 0 < a) (hha : h ≤ 4 * a)
    {μ : ℂ} (hμ : a ≤ μ.re) (hμ2 : μ.re ≤ 2 * mu P) : ‖Gq P h μ‖ ≤ CG P a := by
  set x := cexp (-μ)
  have hxn : ‖x‖ = Real.exp (-μ.re) := by rw [Complex.norm_exp]; simp
  have hxa : ‖x‖ ≤ Real.exp (-a) := by rw [hxn]; exact Real.exp_le_exp.2 (by linarith)
  have hea : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hxa hea
  have hτ : ((h : ℂ) / 2) ∈ V189.Sec := by
    have e1 : ((h : ℂ) / 2).re = h / 2 := by rw [Complex.div_ofNat_re, ofReal_re]
    have e2 : ((h : ℂ) / 2).im = 0 := by rw [Complex.div_ofNat_im, ofReal_im, zero_div]
    refine ⟨?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1, e2, abs_zero]; positivity
  have hR : ‖V189.Rrem x ((h : ℂ) / 2)‖ ≤ 16 / 3 := V189.norm_Rrem_le_const hτ (by
    refine hxa.trans (Real.exp_le_exp.2 ?_); simp; linarith)
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hE : -P.B * μ - Complex.log (1 - x) - V210.logPoch x (h / 2) + V210.Li2 x / h - h / 24 =
      -P.B * μ - Complex.log (1 - x) / 2 - V189.Rrem x ((h : ℂ) / 2) - h / 24 := by
    rw [V189.logPoch_formula hτ hx1]; field_simp; ring
  have h1x : 1 - Real.exp (-a) ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x; rw [norm_one] at this; linarith
  have hlog : Real.log (1 - Real.exp (-a)) ≤ Real.log ‖1 - x‖ :=
    Real.log_le_log (by linarith) h1x
  have hre : (-P.B * μ - Complex.log (1 - x) / 2 - V189.Rrem x ((h : ℂ) / 2) - h / 24).re ≤
      |P.B| * (2 * mu P) - Real.log (1 - Real.exp (-a)) / 2 + 16 / 3 := by
    have h1 : (-(P.B : ℂ) * μ).re = -P.B * μ.re := by simp
    have h2 : (Complex.log (1 - x) / 2).re = Real.log ‖1 - x‖ / 2 := by simp [Complex.log_re]
    have h3 : ((h : ℂ) / 24).re = h / 24 := by simp
    have h4 : -(V189.Rrem x ((h : ℂ) / 2)).re ≤ 16 / 3 := by
      have := Complex.re_le_norm (-V189.Rrem x ((h : ℂ) / 2))
      rw [norm_neg, Complex.neg_re] at this; linarith
    have h5 : -P.B * μ.re ≤ |P.B| * (2 * mu P) := by
      have : -P.B * μ.re ≤ |P.B| * μ.re := by
        have := neg_abs_le P.B
        nlinarith
      have : |P.B| * μ.re ≤ |P.B| * (2 * mu P) :=
        mul_le_mul_of_nonneg_left hμ2 (abs_nonneg _)
      linarith
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, h1, h2, h3]
    linarith
  rw [Gq, hE, div_eq_mul_inv, norm_mul, Complex.norm_exp, CG, Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.2 hre) (norm_inv_Qt_le hh hh1) (norm_nonneg _)
    (Real.exp_pos _).le

lemma norm_Fq_real_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {a : ℝ} (ha : 0 < a) (hha : h ≤ 4 * a)
    {μ : ℝ} (hμ : a ≤ μ) (hμ2 : μ ≤ 2 * mu P) :
    ‖Fq P h μ‖ ≤ CG P a * Real.exp (PsiR P μ / h) := by
  have hR : (h / (2 * π)) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three])
      (by norm_num)
  rw [Fq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    PsiQ_ofReal, Complex.norm_exp, show ((PsiR P μ : ℂ) / h).re = PsiR P μ / h by
      rw [← ofReal_div, ofReal_re]]
  calc (h / (2 * π)) ^ (1 / 2 : ℝ) * Real.exp (PsiR P μ / h) * ‖Gq P h μ‖
      ≤ 1 * Real.exp (PsiR P μ / h) * CG P a := by
        gcongr
        exact norm_Gq_le P hh hh1 ha hha (by simpa using hμ) (by simpa using hμ2)
    _ = _ := by ring

/-- Part (a) for the summand: `|T_m| ≤ exp(Ψ(hm)/h − B·hm)`. -/
lemma norm_Tm_le {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ‖Tm P h m‖ ≤ Real.exp (PsiR P (h * m) / h - P.B * (h * m)) := by
  rw [Tm_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    rw [termA]; have := pochR_pos hh m; have := sP_pos P; positivity)]
  exact termA_le (sP_pos P) hh m

end MockTheta.Z5.P252
