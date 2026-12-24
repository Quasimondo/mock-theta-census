module

public import MockTheta.LemmaP237c
import Mathlib.Tactic

/-!
# v99 Lemma P79: Zwegers' indefinite theta function for `A = diag(p, −p′)`, `p = 2k + 3`,
`p′ = 2k + 1`

Notation of v99: `Q(r) = (p r₁² − p′ r₂²)/2`, `B(r, s) = p r₁s₁ − p′ r₂s₂` (`n60f_Q`, `n60f_B`, the
forms `Qf`, `Bf` of `MockTheta.ZwegersS` with `P = p`, `P′ = p′`), `b = (1/(2p), 1/(2p′))`
(`n60f_b`), `c_ℓ = ((−1)^ℓ p′, p)/√(pp′)` (`n60f_c1`, `n60f_c2`; `M = 2k + 2`, `M ± 1 = p, p′`).

* (i) `n60_lemmaP79_i`: `Q(c_ℓ) = −1`, `B(c₁, c₂) < 0`, `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)`;
  `ρ_A(r) = ½(1 − sgn(B(r, c₁)B(r, c₂)))` is `1, ½, 0` for `|r₁| >, =, < |r₂|` and `ρ_A^⊥` is
  `1, ½, 0` for `|p r₁| <, =, > |p′ r₂|`; `e(B(r, b)) = (−1)^{n+ν} e((a₁ − a₂)/2)`; the hyperbola
  `c(x) = (√(2/p) sinh x, √(2/p′) cosh x)` runs from `c(−T) = c₁` to `c(T) = c₂`, `T > 0`.
* (ii) `n60_lemmaP79_ii`: `û_a = e(−(a₁ − a₂)/2)·Φ̂_{a,b}` (`n60f_Uh`, `Φ̂` of (2.7), i.e.
  `MockTheta.ZwegersS.Phihat`, along any continuous symmetric path on `Q(c) = −1`,
  `n60f_ZPath`): `û_{a+λ} = (−1)^{λ₁+λ₂}û_a`, `û_{−a} = û_a`, `û_{a*} = û_a`, and `û_a = 0` for
  `a₁ ∈ ½ + ℤ` or `a₂ ∈ ½ + ℤ`. The proofs follow `MockTheta.Theorem219Analytic` (v209).
* (iii) `n60_lemmaP79_iii`: Zwegers' `Φ_{a,b}` (`n60f_Phi`, the `K₀`-series with the weights
  `ρ_A`, `ρ_A^⊥`, `K₀` by its integral, `MockTheta.V209.K0`) and `u_{α,β} = e(−B(a, b))Φ_{a,b}`
  (`n60f_u`): the series with `(−1)^{n+ν}w(r)`, `w` in `X = 2pn + α`, `Y = 2p′ν + β`; the tie
  `p′|X| = p|Y|` does not occur; `Q(r) ∈ Q(a) + ℤ`, `Q(a) = α²/(8p) − β²/(8p′)`, `Q(r) ≠ 0`, in
  fact `|Q(r)| ≥ 1/(4pp′)`; absolute convergence (with a majorant uniform on `Im τ ≥ v₀`), the
  number of terms of a frequency `m` is at most `4√(8|m|) + 2`, `|u(τ)| ≤ C e^{−πv/(2pp′)}` for
  `v ≥ 1`, and `u(τ + 1) = e(Q(a))u(τ)`. With `Φ̂_{a,b} = Φ_{a,b}` (assumed, as in the text) the
  same holds for `û_a`.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.N60

open MockTheta.ZwegersS

/-! ### The lattice -/

/-- `p = 2k + 3`. -/
def n60f_N1 (k : ℕ) : ℕ := 2 * k + 3
/-- `p′ = 2k + 1`. -/
def n60f_N2 (k : ℕ) : ℕ := 2 * k + 1

lemma n60f_N1_eq (k : ℕ) : (n60f_N1 k : ℝ) = 2 * k + 3 := by simp [n60f_N1]
lemma n60f_N2_eq (k : ℕ) : (n60f_N2 k : ℝ) = 2 * k + 1 := by simp [n60f_N2]
lemma n60f_N1_pos (k : ℕ) : (0 : ℝ) < n60f_N1 k := by rw [n60f_N1_eq]; positivity
lemma n60f_N2_pos (k : ℕ) : (0 : ℝ) < n60f_N2 k := by rw [n60f_N2_eq]; positivity

/-- `Q(r) = (p r₁² − p′ r₂²)/2`. -/
abbrev n60f_Q (k : ℕ) (r : ℝ × ℝ) : ℝ := Qf (n60f_N1 k) (n60f_N2 k) r
/-- `B(r, s) = p r₁s₁ − p′ r₂s₂`. -/
abbrev n60f_B (k : ℕ) (r s : ℝ × ℝ) : ℝ := Bf (n60f_N1 k) (n60f_N2 k) r s

lemma n60f_Q_eq (k : ℕ) (r : ℝ × ℝ) :
    n60f_Q k r = ((2 * k + 3) * r.1 ^ 2 - (2 * k + 1) * r.2 ^ 2) / 2 := by
  simp only [Qf, n60f_N1_eq, n60f_N2_eq]

lemma n60f_B_eq (k : ℕ) (r s : ℝ × ℝ) :
    n60f_B k r s = (2 * k + 3) * r.1 * s.1 - (2 * k + 1) * r.2 * s.2 := by
  simp only [Bf, n60f_N1_eq, n60f_N2_eq]

/-- `b = (1/(2p), 1/(2p′))`. -/
def n60f_b (k : ℕ) : ℝ × ℝ := (1 / (2 * n60f_N1 k), 1 / (2 * n60f_N2 k))

/-- `r = a + (n, ν)`. -/
abbrev n60f_pt (a : ℝ × ℝ) (n : ℤ × ℤ) : ℝ × ℝ := a + ((n.1 : ℝ), (n.2 : ℝ))

lemma n60f_B_b (k : ℕ) (r : ℝ × ℝ) : n60f_B k r (n60f_b k) = (r.1 - r.2) / 2 := by
  simp only [Bf, n60f_b]
  field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne']

/-! ### (i): the vectors `c_ℓ`, `c_ℓ^⊥`, the weights and the phase -/

/-- `√(pp′)`. -/
def n60f_s (k : ℕ) : ℝ := √((n60f_N1 k : ℝ) * n60f_N2 k)

lemma n60f_s_pos (k : ℕ) : 0 < n60f_s k :=
  Real.sqrt_pos.2 (mul_pos (n60f_N1_pos k) (n60f_N2_pos k))

lemma n60f_s_sq (k : ℕ) : n60f_s k ^ 2 = (n60f_N1 k : ℝ) * n60f_N2 k :=
  Real.sq_sqrt (mul_pos (n60f_N1_pos k) (n60f_N2_pos k)).le

/-- `c₁ = (−p′, p)/√(pp′)`. -/
def n60f_c1 (k : ℕ) : ℝ × ℝ := (-(n60f_N2 k : ℝ) / n60f_s k, (n60f_N1 k : ℝ) / n60f_s k)
/-- `c₂ = (p′, p)/√(pp′)`. -/
def n60f_c2 (k : ℕ) : ℝ × ℝ := ((n60f_N2 k : ℝ) / n60f_s k, (n60f_N1 k : ℝ) / n60f_s k)

/-- `ρ_A(r) = ½(1 − sgn(B(r, c₁)B(r, c₂)))`. -/
def n60f_rhoA (k : ℕ) (r : ℝ × ℝ) : ℝ :=
  (1 - V209.sgn (n60f_B k r (n60f_c1 k) * n60f_B k r (n60f_c2 k))) / 2

/-- `ρ_A^⊥(r) = ½(1 − sgn(B(r, c₁^⊥)B(r, c₂^⊥)))`, `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)`. -/
def n60f_rhoP (k : ℕ) (r : ℝ × ℝ) : ℝ :=
  (1 - V209.sgn (n60f_B k r (1, -1) * n60f_B k r (1, 1))) / 2

lemma n60f_Bc_prod (k : ℕ) (r : ℝ × ℝ) : n60f_B k r (n60f_c1 k) * n60f_B k r (n60f_c2 k) =
    ((n60f_N1 k : ℝ) * n60f_N2 k) * (r.2 ^ 2 - r.1 ^ 2) := by
  have hs := n60f_s_pos k
  have h2 := n60f_s_sq k
  simp only [Bf, n60f_c1, n60f_c2]
  field_simp
  rw [h2]; ring

lemma n60f_Bperp_prod (k : ℕ) (r : ℝ × ℝ) : n60f_B k r (1, -1) * n60f_B k r (1, 1) =
    ((n60f_N1 k : ℝ) * r.1) ^ 2 - ((n60f_N2 k : ℝ) * r.2) ^ 2 := by
  simp only [Bf]; ring

lemma n60f_half3_sq (a b : ℝ) : V209.half3 (a ^ 2 - b ^ 2) 0 = V209.half3 |a| |b| := by
  refine V209.half3_congr ?_ ?_
  · rw [sub_neg, sq_lt_sq]
  · rw [sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

/-- `ρ_A(r) = 1, ½, 0` for `|r₁| >, =, < |r₂|`. -/
lemma n60f_rhoA_eq (k : ℕ) (r : ℝ × ℝ) : n60f_rhoA k r = V209.half3 |r.2| |r.1| := by
  rw [n60f_rhoA, n60f_Bc_prod, V209.sgn_half,
    V209.half3_cmul (mul_pos (n60f_N1_pos k) (n60f_N2_pos k)), n60f_half3_sq]

/-- `ρ_A^⊥(r) = 1, ½, 0` for `|p r₁| <, =, > |p′ r₂|`. -/
lemma n60f_rhoP_eq (k : ℕ) (r : ℝ × ℝ) :
    n60f_rhoP k r = V209.half3 |(n60f_N1 k : ℝ) * r.1| |(n60f_N2 k : ℝ) * r.2| := by
  rw [n60f_rhoP, n60f_Bperp_prod, V209.sgn_half, n60f_half3_sq]

lemma n60f_cexp_pi_int (m : ℤ) : cexp (π * I * m) = (-1) ^ m := by
  rw [show (π : ℂ) * I * m = m * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma n60f_negpow_add (m n : ℤ) : ((-1 : ℂ) ^ (m + n)) = (-1) ^ (m - n) := by
  rw [show m + n = (m - n) + 2 * n by ring, zpow_add₀ (by norm_num), zpow_mul]
  simp

/-- `e(B(r, b)) = (−1)^{n+ν}·e((a₁ − a₂)/2)` for `r = a + (n, ν)`. -/
lemma n60f_phase (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) :
    cexp (2 * π * I * n60f_B k (n60f_pt a n) (n60f_b k)) =
      (-1) ^ (n.1 + n.2) * cexp (2 * π * I * ((a.1 - a.2) / 2 : ℝ)) := by
  rw [n60f_B_b, n60f_negpow_add, ← n60f_cexp_pi_int, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast; ring

/-! ### Paths for (2.7) -/

/-- A path for (2.7): continuous, on `Q(c) = −1` over `[−T, T]`, with `c(−x) = c(x)*`. -/
structure n60f_ZPath (k : ℕ) where
  /-- the path -/
  c : ℝ → ℝ × ℝ
  /-- the end point parameter -/
  T : ℝ
  cont : Continuous c
  onQ : ∀ x ∈ Set.uIcc (-T) T, (n60f_N1 k : ℝ) * (c x).1 ^ 2 - n60f_N2 k * (c x).2 ^ 2 = -2
  symm : ∀ x, c (-x) = star' (c x)

/-- The hyperbola `c(x) = (√(2/p) sinh x, √(2/p′) cosh x)`. -/
def n60f_hypc (k : ℕ) (x : ℝ) : ℝ × ℝ :=
  (√(2 / (n60f_N1 k : ℝ)) * Real.sinh x, √(2 / (n60f_N2 k : ℝ)) * Real.cosh x)

/-- `T = arsinh √(p′/2)`. -/
def n60f_T (k : ℕ) : ℝ := Real.arsinh √((n60f_N2 k : ℝ) / 2)

/-- The hyperbola as a path for (2.7). -/
def n60f_hyp (k : ℕ) : n60f_ZPath k where
  c := n60f_hypc k
  T := n60f_T k
  cont := by unfold n60f_hypc; fun_prop
  onQ := fun x _ ↦ by
    have h1 := n60f_N1_pos k
    have h2 := n60f_N2_pos k
    simp only [n60f_hypc, mul_pow, Real.sq_sqrt (div_pos two_pos h1).le,
      Real.sq_sqrt (div_pos two_pos h2).le]
    field_simp
    nlinarith [Real.cosh_sq x]
  symm := fun x ↦ by simp [n60f_hypc, star', Real.sinh_neg, Real.cosh_neg]

lemma n60f_hypc_T (k : ℕ) : n60f_hypc k (n60f_T k) = n60f_c2 k := by
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  have hs := n60f_s_pos k
  have hsh : Real.sinh (n60f_T k) = √((n60f_N2 k : ℝ) / 2) := Real.sinh_arsinh _
  have hch : Real.cosh (n60f_T k) = √((n60f_N1 k : ℝ) / 2) := by
    rw [n60f_T, Real.cosh_arsinh, Real.sq_sqrt (by positivity)]
    congr 1
    rw [n60f_N1_eq, n60f_N2_eq]; ring
  simp only [n60f_hypc, n60f_c2, hsh, hch, n60f_s]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  refine Prod.ext ?_ ?_
  · simp only
    rw [eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity)]
    rw [show 2 / (n60f_N1 k : ℝ) * (n60f_N2 k / 2) * (n60f_N1 k * n60f_N2 k) =
      (n60f_N2 k : ℝ) ^ 2 by field_simp, Real.sqrt_sq h2.le]
  · simp only
    rw [eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity)]
    rw [show 2 / (n60f_N2 k : ℝ) * (n60f_N1 k / 2) * (n60f_N1 k * n60f_N2 k) =
      (n60f_N1 k : ℝ) ^ 2 by field_simp, Real.sqrt_sq h1.le]

lemma n60f_hypc_negT (k : ℕ) : n60f_hypc k (-n60f_T k) = n60f_c1 k := by
  have := (n60f_hyp k).symm (n60f_T k)
  simp only [n60f_hyp] at this
  rw [this, n60f_hypc_T]
  simp [star', n60f_c1, n60f_c2, neg_div]

lemma n60f_T_pos (k : ℕ) : 0 < n60f_T k := by
  rw [n60f_T, Real.arsinh_pos_iff]
  exact Real.sqrt_pos.2 (by have := n60f_N2_pos k; positivity)

/-- **Lemma P79 (i)** of v99: for `A = diag(p, −p′)`, `c_ℓ = ((−1)^ℓ p′, p)/√(pp′)`:
`Q(c_ℓ) = −1`, `B(c₁, c₂) < 0`, `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)` (`B(c_ℓ, c_ℓ^⊥) = 0`,
`Q(c_ℓ^⊥) = 1`); `ρ_A(r) = 1, ½, 0` for `|r₁| >, =, < |r₂|`; `ρ_A^⊥(r) = 1, ½, 0` for
`|p r₁| <, =, > |p′ r₂|`; `e(B(r, b)) = (−1)^{n+ν}e((a₁ − a₂)/2)` for `r = a + (n, ν)`.

Scope: every `k ≥ 0`, `p = 2k + 3`, `p′ = 2k + 1`, `a ∈ ℝ²`; `[x < y] + ½[x = y]` is
`V209.half3 x y`; in addition the hyperbola `n60f_hypc` on `Q(c) = −1` has `c(−T) = c₁`,
`c(T) = c₂` with `T > 0` (the parametrisation `t₂ = −t₁ > 0` of the text).

[formalises: v99 Lemma P79 (i)] -/
theorem n60_lemmaP79_i (k : ℕ) :
    n60f_Q k (n60f_c1 k) = -1 ∧ n60f_Q k (n60f_c2 k) = -1 ∧
    n60f_B k (n60f_c1 k) (n60f_c2 k) < 0 ∧
    n60f_B k (n60f_c1 k) (1, -1) = 0 ∧ n60f_B k (n60f_c2 k) (1, 1) = 0 ∧
    n60f_Q k (1, -1) = 1 ∧ n60f_Q k (1, 1) = 1 ∧
    (∀ r : ℝ × ℝ, n60f_rhoA k r = V209.half3 |r.2| |r.1|) ∧
    (∀ r : ℝ × ℝ,
      n60f_rhoP k r = V209.half3 |(n60f_N1 k : ℝ) * r.1| |(n60f_N2 k : ℝ) * r.2|) ∧
    (∀ (a : ℝ × ℝ) (n : ℤ × ℤ), cexp (2 * π * I * n60f_B k (n60f_pt a n) (n60f_b k)) =
      (-1) ^ (n.1 + n.2) * cexp (2 * π * I * ((a.1 - a.2) / 2 : ℝ))) ∧
    0 < n60f_T k ∧ n60f_hypc k (-n60f_T k) = n60f_c1 k ∧ n60f_hypc k (n60f_T k) = n60f_c2 k := by
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  have hs := n60f_s_pos k
  have hs2 := n60f_s_sq k
  have e12 : (n60f_N1 k : ℝ) = n60f_N2 k + 2 := by rw [n60f_N1_eq, n60f_N2_eq]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, n60f_rhoA_eq k, n60f_rhoP_eq k, n60f_phase k,
    n60f_T_pos k, n60f_hypc_negT k, n60f_hypc_T k⟩
  · simp only [Qf, n60f_c1]; field_simp; rw [hs2, e12]; ring
  · simp only [Qf, n60f_c2]; field_simp; rw [hs2, e12]; ring
  · simp only [Bf, n60f_c1, n60f_c2]
    rw [show (n60f_N1 k : ℝ) * (-(n60f_N2 k) / n60f_s k) * (n60f_N2 k / n60f_s k) -
      n60f_N2 k * (n60f_N1 k / n60f_s k) * (n60f_N1 k / n60f_s k) =
        -((n60f_N1 k : ℝ) * n60f_N2 k * (n60f_N1 k + n60f_N2 k)) / n60f_s k ^ 2 by ring]
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos h1 h2]) (by positivity)
  · simp only [Bf, n60f_c1]; field_simp; ring
  · simp only [Bf, n60f_c2]; field_simp; ring
  · simp only [Qf]; rw [e12]; ring
  · simp only [Qf]; rw [e12]; ring

/-! ### (ii): the symmetries of `û` -/

/-- `û_a = e(−B(a, b))·Φ̂_{a,b}` with `Φ̂` of (2.7) along `γ`; `B(a, b) = (a₁ − a₂)/2`. -/
def n60f_Uh {k : ℕ} (γ : n60f_ZPath k) (a : ℝ × ℝ) (τ : ℂ) : ℂ :=
  cexp (-(2 * π * I * n60f_B k a (n60f_b k))) *
    Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T a (n60f_b k) τ

section Sym

variable {k : ℕ} (γ : n60f_ZPath k)

lemma n60f_B_int_dual (α β : ℤ) :
    ∀ n : ℤ × ℤ, ∃ z : ℤ, n60f_B k ((n.1 : ℝ), (n.2 : ℝ)) ((α : ℝ) / n60f_N1 k,
      (β : ℝ) / n60f_N2 k) = z :=
  fun n ↦ ⟨n.1 * α - n.2 * β, by
    simp only [Bf]; push_cast; field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne']⟩

lemma n60f_Uh_add_int (a : ℝ × ℝ) (l : ℤ × ℤ) (τ : ℂ) :
    n60f_Uh γ (a + ((l.1 : ℝ), (l.2 : ℝ))) τ = (-1) ^ (l.1 + l.2) * n60f_Uh γ a τ := by
  simp only [n60f_Uh, Phihat_add_int]
  have hB : n60f_B k (a + ((l.1 : ℝ), (l.2 : ℝ))) (n60f_b k) =
      n60f_B k a (n60f_b k) + ((l.1 - l.2 : ℤ) : ℝ) / 2 := by
    rw [n60f_B_b, n60f_B_b]; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  have hE : cexp (-(2 * π * I * ((n60f_B k a (n60f_b k) + ((l.1 - l.2 : ℤ) : ℝ) / 2 : ℝ) : ℂ))) =
      (-1) ^ (l.1 + l.2) * cexp (-(2 * π * I * n60f_B k a (n60f_b k))) := by
    rw [n60f_negpow_add, show l.1 - l.2 = -(l.2 - l.1) by ring, zpow_neg,
      show ((-1 : ℂ) ^ (l.2 - l.1))⁻¹ = (-1) ^ (l.2 - l.1) by
        rw [← zpow_neg, show -(l.2 - l.1) = (l.2 - l.1) - 2 * (l.2 - l.1) by ring,
          zpow_sub₀ (by norm_num), zpow_mul]; simp,
      ← n60f_cexp_pi_int, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hB, hE, mul_assoc]

lemma n60f_Uh_neg (a : ℝ × ℝ) (τ : ℂ) : n60f_Uh γ (-a) τ = n60f_Uh γ a τ := by
  have h1 : Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T (-a) (n60f_b k) τ =
      Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T a (-n60f_b k) τ := by
    conv_lhs => rw [show n60f_b k = -(-n60f_b k) by simp]
    exact Phihat_neg _ _ _ _ _ _ _ _
  have h2 : -n60f_b k = n60f_b k + (((-1 : ℤ) : ℝ) / n60f_N1 k, ((-1 : ℤ) : ℝ) / n60f_N2 k) := by
    simp only [n60f_b]; ext <;> simp <;>
      field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne'] <;> ring
  have h3 := Phihat_shift_snd (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T a (n60f_b k) _
    (n60f_B_int_dual (-1) (-1)) τ
  simp only [n60f_Uh]
  rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
  have hμ : Bf (n60f_N1 k) (n60f_N2 k) a (((-1 : ℤ) : ℝ) / n60f_N1 k, ((-1 : ℤ) : ℝ) / n60f_N2 k)
      = -a.1 + a.2 := by
    simp only [Bf]; field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne']; push_cast; ring
  congr 2
  rw [n60f_B_b, n60f_B_b, hμ]
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

lemma n60f_Uh_star (a : ℝ × ℝ) (τ : ℂ) : n60f_Uh γ (star' a) τ = n60f_Uh γ a τ := by
  have h1 : Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T (star' a) (n60f_b k) τ =
      Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T a (star' (n60f_b k)) τ := by
    conv_lhs => rw [show n60f_b k = star' (star' (n60f_b k)) by simp [star']]
    exact Phihat_star _ _ γ.symm _ _ _ _
  have h2 : star' (n60f_b k) =
      n60f_b k + (((-1 : ℤ) : ℝ) / n60f_N1 k, ((0 : ℤ) : ℝ) / n60f_N2 k) := by
    simp only [n60f_b, star']; ext <;> simp; field_simp [(n60f_N1_pos k).ne']; ring
  have h3 := Phihat_shift_snd (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T a (n60f_b k) _
    (n60f_B_int_dual (-1) 0) τ
  simp only [n60f_Uh]
  rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
  have hμ : Bf (n60f_N1 k) (n60f_N2 k) a (((-1 : ℤ) : ℝ) / n60f_N1 k, ((0 : ℤ) : ℝ) / n60f_N2 k)
      = -a.1 := by
    simp only [Bf]; field_simp [(n60f_N1_pos k).ne', (n60f_N2_pos k).ne']; push_cast; ring
  congr 2
  rw [n60f_B_b, n60f_B_b, hμ]
  simp only [star']
  push_cast
  ring

lemma n60f_Uh_half_fst (a : ℝ × ℝ) (m : ℤ) (ha : a.1 = 1 / 2 + m) (τ : ℂ) :
    n60f_Uh γ a τ = 0 := by
  have e : star' a = a + (((-1 - 2 * m : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
    simp only [star']; ext <;> simp [ha]; ring
  have := n60f_Uh_star γ a τ
  rw [e, n60f_Uh_add_int γ a (-1 - 2 * m, 0)] at this
  have h2 : ((-1 : ℂ) ^ ((-1 - 2 * m) + 0)) = -1 := by
    rw [add_zero, show -1 - 2 * m = -1 + 2 * (-m) by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  simp only at this
  rw [h2] at this
  linear_combination -this / 2

lemma n60f_Uh_half_snd (a : ℝ × ℝ) (m : ℤ) (ha : a.2 = 1 / 2 + m) (τ : ℂ) :
    n60f_Uh γ a τ = 0 := by
  have e : -star' a = a + (((0 : ℤ) : ℝ), ((-1 - 2 * m : ℤ) : ℝ)) := by
    simp only [star']; ext <;> simp [ha]; ring
  have := (n60f_Uh_neg γ (star' a) τ).trans (n60f_Uh_star γ a τ)
  rw [e, n60f_Uh_add_int γ a (0, -1 - 2 * m)] at this
  have h2 : ((-1 : ℂ) ^ (0 + (-1 - 2 * m))) = -1 := by
    rw [zero_add, show -1 - 2 * m = -1 + 2 * (-m) by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  simp only at this
  rw [h2] at this
  linear_combination -this / 2

end Sym

/-- **Lemma P79 (ii)** of v99: for `û_a = e(−(a₁ − a₂)/2)·Φ̂_{a,b}`:
`û_{a+λ} = (−1)^{λ₁+λ₂}û_a` (`λ ∈ ℤ²`), `û_{−a} = û_a`, `û_{a*} = û_a`, so `û` is even in `a₁`
and in `a₂`, and `û_a = 0` if `a₁ ∈ ½ + ℤ` or `a₂ ∈ ½ + ℤ`.

Scope: every `k ≥ 0` and `a ∈ ℝ²`, `τ ∈ ℂ` arbitrary; `Φ̂_{a,b}` is (2.7)
(`MockTheta.ZwegersS.Phihat`) along any continuous path on `Q(c) = −1` over `[−T, T]` with
`c(−x) = c(x)*` (`n60f_ZPath`; `n60f_hyp` is the hyperbola).

[formalises: v99 Lemma P79 (ii)] -/
theorem n60_lemmaP79_ii (k : ℕ) (γ : n60f_ZPath k) :
    (∀ (a : ℝ × ℝ) (l : ℤ × ℤ) (τ : ℂ),
      n60f_Uh γ (a + ((l.1 : ℝ), (l.2 : ℝ))) τ = (-1) ^ (l.1 + l.2) * n60f_Uh γ a τ) ∧
    (∀ (a : ℝ × ℝ) (τ : ℂ), n60f_Uh γ (-a) τ = n60f_Uh γ a τ) ∧
    (∀ (a : ℝ × ℝ) (τ : ℂ), n60f_Uh γ (star' a) τ = n60f_Uh γ a τ) ∧
    (∀ (a : ℝ × ℝ) (τ : ℂ), n60f_Uh γ (a.1, -a.2) τ = n60f_Uh γ a τ) ∧
    (∀ (a : ℝ × ℝ) (m : ℤ) (τ : ℂ), a.1 = 1 / 2 + m → n60f_Uh γ a τ = 0) ∧
    (∀ (a : ℝ × ℝ) (m : ℤ) (τ : ℂ), a.2 = 1 / 2 + m → n60f_Uh γ a τ = 0) := by
  refine ⟨n60f_Uh_add_int γ, n60f_Uh_neg γ, n60f_Uh_star γ, fun a τ ↦ ?_,
    fun a m τ h ↦ n60f_Uh_half_fst γ a m h τ, fun a m τ h ↦ n60f_Uh_half_snd γ a m h τ⟩
  have e : ((a.1, -a.2) : ℝ × ℝ) = -star' a := by simp [star']
  rw [e, n60f_Uh_neg, n60f_Uh_star]

/-! ### (iii): Zwegers' `Φ` as a `K₀`-series -/

/-- Zwegers' `Φ_{a,b}` for `A = diag(p, −p′)`, `c₁`, `c₂` as above (`sgn(t₂ − t₁) = 1`):
`√v·Σ_r e(Q(r)u + B(r, b))·(ρ_A(r)K₀(2πQ(r)v) + ρ_A^⊥(r)K₀(−2πQ(r)v))`. -/
def n60f_Phi (k : ℕ) (a b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  (√τ.im : ℂ) * ∑' n : ℤ × ℤ, cexp (2 * π * I * n60f_Q k (n60f_pt a n) * τ.re) *
    cexp (2 * π * I * n60f_B k (n60f_pt a n) b) *
      ((n60f_rhoA k (n60f_pt a n) * V209.K0 (2 * π * n60f_Q k (n60f_pt a n) * τ.im) +
        n60f_rhoP k (n60f_pt a n) * V209.K0 (-(2 * π * n60f_Q k (n60f_pt a n) * τ.im)) : ℝ) : ℂ)

/-- The class `a = (α/(2p), β/(2p′))`. -/
def n60f_ev (k : ℕ) (α β : ℤ) : ℝ × ℝ := ((α : ℝ) / (2 * n60f_N1 k), (β : ℝ) / (2 * n60f_N2 k))

/-- `u_a = e(−B(a, b))·Φ_{a,b}`; for `a = (α/(2p), β/(2p′))` this is `u_{α,β}`. -/
def n60f_u (k : ℕ) (a : ℝ × ℝ) (τ : ℂ) : ℂ :=
  cexp (-(2 * π * I * n60f_B k a (n60f_b k))) * n60f_Phi k a (n60f_b k) τ

/-- `X = 2p·r₁`. -/
def n60f_X (k : ℕ) (r : ℝ × ℝ) : ℝ := 2 * n60f_N1 k * r.1
/-- `Y = 2p′·r₂`. -/
def n60f_Y (k : ℕ) (r : ℝ × ℝ) : ℝ := 2 * n60f_N2 k * r.2

/-- `w = [p′|X| > p|Y|] + ½[p′|X| = p|Y|] + [|X| < |Y|] + ½[|X| = |Y|]`. -/
def n60f_w (k : ℕ) (X Y : ℝ) : ℝ :=
  V209.half3 (n60f_N1 k * |Y|) (n60f_N2 k * |X|) + V209.half3 |X| |Y|

/-- The term `w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)` of `u_a`, `r = a + (n, ν)`. -/
def n60f_term (k : ℕ) (a : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ℂ :=
  (n60f_w k (n60f_X k (n60f_pt a n)) (n60f_Y k (n60f_pt a n)) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) *
    (V209.K0 (2 * π * |n60f_Q k (n60f_pt a n)| * τ.im) : ℂ) *
      cexp (2 * π * I * n60f_Q k (n60f_pt a n) * τ.re)

section Series

variable {k : ℕ}

lemma n60f_half3_mul {c : ℝ} (hc : 0 < c) (a b : ℝ) : V209.half3 (c * a) (c * b) = V209.half3 a b :=
  V209.half3_congr (mul_lt_mul_iff_right₀ hc) (mul_right_inj' hc.ne')

lemma n60f_rho_eq_w (r : ℝ × ℝ) :
    n60f_rhoA k r + n60f_rhoP k r = n60f_w k (n60f_X k r) (n60f_Y k r) := by
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  have eX : |n60f_X k r| = 2 * n60f_N1 k * |r.1| := by
    rw [n60f_X, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n60f_N1 k)]
  have eY : |n60f_Y k r| = 2 * n60f_N2 k * |r.2| := by
    rw [n60f_Y, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n60f_N2 k)]
  rw [n60f_rhoA_eq, n60f_rhoP_eq, n60f_w, eX, eY, abs_mul (n60f_N1 k : ℝ), abs_mul (n60f_N2 k : ℝ),
    abs_of_pos h1, abs_of_pos h2]
  congr 1
  · rw [show (n60f_N1 k : ℝ) * (2 * n60f_N2 k * |r.2|) =
        (2 * n60f_N1 k * n60f_N2 k) * |r.2| by ring,
      show (n60f_N2 k : ℝ) * (2 * n60f_N1 k * |r.1|) = (2 * n60f_N1 k * n60f_N2 k) * |r.1| by ring,
      n60f_half3_mul (by positivity)]
  · rw [show 2 * (n60f_N1 k : ℝ) * |r.1| = 2 * (n60f_N1 k * |r.1|) by ring,
      show 2 * (n60f_N2 k : ℝ) * |r.2| = 2 * (n60f_N2 k * |r.2|) by ring, n60f_half3_mul two_pos]

lemma n60f_half3_ne_zero {a b : ℝ} (h : V209.half3 a b ≠ 0) : a ≤ b := V209.half3_ne_zero h

lemma n60f_Q_nonneg_of_rhoA (r : ℝ × ℝ) (h : n60f_rhoA k r ≠ 0) : 0 ≤ n60f_Q k r := by
  rw [n60f_rhoA_eq] at h
  have h3 : r.2 ^ 2 ≤ r.1 ^ 2 := sq_le_sq.2 (n60f_half3_ne_zero h)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [n60f_Q_eq]; nlinarith [sq_nonneg r.2]

lemma n60f_Q_nonpos_of_rhoP (r : ℝ × ℝ) (h : n60f_rhoP k r ≠ 0) : n60f_Q k r ≤ 0 := by
  rw [n60f_rhoP_eq] at h
  have h3 := sq_le_sq.2 (n60f_half3_ne_zero h)
  rw [mul_pow, mul_pow, n60f_N1_eq, n60f_N2_eq] at h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [n60f_Q_eq]
  nlinarith [sq_nonneg r.1, sq_nonneg r.2]

lemma n60f_rho_K0 (r : ℝ × ℝ) (v : ℝ) :
    n60f_rhoA k r * V209.K0 (2 * π * n60f_Q k r * v) +
      n60f_rhoP k r * V209.K0 (-(2 * π * n60f_Q k r * v)) =
    (n60f_rhoA k r + n60f_rhoP k r) * V209.K0 (2 * π * |n60f_Q k r| * v) := by
  rcases lt_trichotomy (n60f_Q k r) 0 with h | h | h
  · have hA : n60f_rhoA k r = 0 := by
      by_contra hA; exact absurd (n60f_Q_nonneg_of_rhoA r hA) (not_le.2 h)
    rw [hA, abs_of_neg h]; ring_nf
  · rw [h]; simp only [mul_zero, zero_mul, neg_zero, abs_zero]; ring
  · have hP : n60f_rhoP k r = 0 := by
      by_contra hP; exact absurd (n60f_Q_nonpos_of_rhoP r hP) (not_le.2 h)
    rw [hP, abs_of_pos h]; ring

lemma n60f_w_nonneg (r : ℝ × ℝ) : 0 ≤ n60f_rhoA k r + n60f_rhoP k r := by
  rw [n60f_rhoA_eq, n60f_rhoP_eq]; exact add_nonneg (V209.half3_nonneg _ _) (V209.half3_nonneg _ _)

lemma n60f_w_le_two (r : ℝ × ℝ) : n60f_rhoA k r + n60f_rhoP k r ≤ 2 := by
  rw [n60f_rhoA_eq, n60f_rhoP_eq]
  linarith [V209.half3_le_one |r.2| |r.1|,
    V209.half3_le_one |(n60f_N1 k : ℝ) * r.1| |(n60f_N2 k : ℝ) * r.2|]

/-- On the support of `w`: `|Q(r)| ≥ |r|²/8`. -/
lemma n60f_Q_ge_of_w (r : ℝ × ℝ) (hw : n60f_rhoA k r + n60f_rhoP k r ≠ 0) :
    (r.1 ^ 2 + r.2 ^ 2) / 8 ≤ |n60f_Q k r| := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hA : n60f_rhoA k r = 0
  · rw [hA, zero_add] at hw
    have hQ := n60f_Q_nonpos_of_rhoP r hw
    rw [n60f_rhoP_eq] at hw
    have h3 := sq_le_sq.2 (n60f_half3_ne_zero hw)
    rw [mul_pow, mul_pow, n60f_N1_eq, n60f_N2_eq] at h3
    rw [abs_of_nonpos hQ, n60f_Q_eq]
    rw [n60f_Q_eq] at hQ
    have h4 : r.1 ^ 2 ≤ r.2 ^ 2 := by nlinarith [sq_nonneg r.1, sq_nonneg r.2]
    nlinarith [sq_nonneg r.1, sq_nonneg r.2, mul_nonneg hk (sq_nonneg r.2)]
  · have hQ := n60f_Q_nonneg_of_rhoA r hA
    rw [n60f_rhoA_eq] at hA
    have h3 : r.2 ^ 2 ≤ r.1 ^ 2 := sq_le_sq.2 (n60f_half3_ne_zero hA)
    rw [abs_of_nonneg hQ, n60f_Q_eq]
    nlinarith [sq_nonneg r.2, mul_nonneg hk (sq_nonneg r.2)]

/-- The series: `u_a = √v·Σ w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)`. -/
lemma n60f_u_eq (a : ℝ × ℝ) (τ : ℂ) :
    n60f_u k a τ = (√τ.im : ℂ) * ∑' n, n60f_term k a τ n := by
  rw [n60f_u, n60f_Phi, ← mul_assoc, mul_comm (cexp _), mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [n60f_rho_K0, n60f_rho_eq_w, n60f_phase, n60f_term, n60f_B_b]
  have hE : cexp (-(2 * π * I * (((a.1 - a.2) / 2 : ℝ) : ℂ))) *
      cexp (2 * π * I * (((a.1 - a.2) / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  push_cast at hE ⊢
  linear_combination (↑(n60f_w k (n60f_X k (n60f_pt a n)) (n60f_Y k (n60f_pt a n))) *
    (-1 : ℂ) ^ (n.1 + n.2) * ↑(V209.K0 (2 * π * |n60f_Q k (n60f_pt a n)| * τ.im)) *
      cexp (2 * π * I * n60f_Q k (n60f_pt a n) * τ.re)) * hE

lemma n60f_norm_cexp_freq (Q u : ℝ) : ‖cexp (2 * π * I * Q * u)‖ = 1 := by
  rw [show (2 * π * I * Q * u : ℂ) = ((2 * π * Q * u : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n60f_norm_term (a : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ‖n60f_term k a τ n‖ =
    (n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n)) *
      V209.K0 (2 * π * |n60f_Q k (n60f_pt a n)| * τ.im) := by
  rw [n60f_term, norm_mul, norm_mul, norm_mul, n60f_norm_cexp_freq, norm_zpow, norm_neg, norm_one,
    one_zpow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← n60f_rho_eq_w,
    abs_of_nonneg (n60f_w_nonneg _), abs_of_nonneg (V209.K0_nonneg _)]; ring

/-- One term: `w(r)K₀(2π|Q(r)|v) ≤ (μv)^{−1/2}e^{−(πv/4)|r|²}` if `|Q(r)| ≥ μ > 0`. -/
lemma n60f_term_le {μ v : ℝ} (hμ : 0 < μ) (hv : 0 < v) (r : ℝ × ℝ) (hr : μ ≤ |n60f_Q k r|) :
    (n60f_rhoA k r + n60f_rhoP k r) * V209.K0 (2 * π * |n60f_Q k r| * v) ≤
      √(1 / (μ * v)) * Real.exp (-π * (v / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
  by_cases hw : n60f_rhoA k r + n60f_rhoP k r = 0
  · rw [hw, zero_mul]; positivity
  have hQ := n60f_Q_ge_of_w r hw
  have hQ0 : 0 < |n60f_Q k r| := lt_of_lt_of_le hμ hr
  have ht : 0 < 2 * π * |n60f_Q k r| * v := by positivity
  have hK := V209.K0_le ht
  have h1 : √(π / (2 * π * |n60f_Q k r| * v / 2)) ≤ √(1 / (μ * v)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [show 2 * π * |n60f_Q k r| * v / 2 = π * (|n60f_Q k r| * v) by ring, ← div_div,
      div_self Real.pi_ne_zero]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hr hv.le)
  have h2 : Real.exp (-(2 * π * |n60f_Q k r| * v)) ≤
      Real.exp (-π * (v / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π * v)
    nlinarith
  calc (n60f_rhoA k r + n60f_rhoP k r) * V209.K0 (2 * π * |n60f_Q k r| * v)
      ≤ 2 * (√(π / (2 * π * |n60f_Q k r| * v / 2)) / 2 *
          Real.exp (-(2 * π * |n60f_Q k r| * v))) :=
        mul_le_mul (n60f_w_le_two r) hK (V209.K0_nonneg _) (by norm_num)
    _ ≤ √(1 / (μ * v)) * Real.exp (-π * (v / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
        have := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.sqrt_nonneg _)
        linarith

lemma n60f_pt_sq (a : ℝ × ℝ) (n : ℤ × ℤ) : (n60f_pt a n).1 ^ 2 + (n60f_pt a n).2 ^ 2 =
    (1 * (n.1 : ℝ) + a.1) ^ 2 + (1 * (n.2 : ℝ) + a.2) ^ 2 := by
  simp only [Prod.fst_add, Prod.snd_add]; ring

/-- A majorant uniform on `Im τ ≥ v₀`, if `|Q| ≥ μ > 0` on the coset. -/
lemma n60f_majorant {a : ℝ × ℝ} {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|)
    {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ M : ℤ × ℤ → ℝ, Summable M ∧
      ∀ τ : ℂ, v₀ ≤ τ.im → ∀ n, ‖n60f_term k a τ n‖ ≤ M n := by
  refine ⟨fun n ↦ √(1 / (μ * v₀)) * Real.exp (-π * (v₀ / 4) *
      ((n60f_pt a n).1 ^ 2 + (n60f_pt a n).2 ^ 2)), ?_, fun τ hτ n ↦ ?_⟩
  · simp only [n60f_pt_sq]
    exact (summable_gauss2 (δ := v₀ / 4) (by positivity) one_ne_zero one_ne_zero
      a.1 a.2).mul_left _
  · have hv : 0 < τ.im := lt_of_lt_of_le hv₀ hτ
    rw [n60f_norm_term]
    refine (n60f_term_le hμ hv _ (ha n)).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (Real.sqrt_nonneg _))
    · exact Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hτ hμ.le))
    · refine Real.exp_le_exp.2 ?_
      have : 0 ≤ (n60f_pt a n).1 ^ 2 + (n60f_pt a n).2 ^ 2 := by positivity
      have := mul_nonneg (mul_nonneg Real.pi_pos.le this) (sub_nonneg.2 hτ)
      nlinarith

lemma n60f_summable {a : ℝ × ℝ} {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|)
    {τ : ℂ} (hτ : 0 < τ.im) : Summable fun n ↦ ‖n60f_term k a τ n‖ := by
  obtain ⟨M, hM, hle⟩ := n60f_majorant hμ ha hτ
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle τ le_rfl) hM

/-- With `√v`, for `v ≥ 1`. -/
lemma n60f_term_le_decay {μ v : ℝ} (hμ : 0 < μ) (hv : 1 ≤ v) (r : ℝ × ℝ)
    (hr : μ ≤ |n60f_Q k r|) :
    √v * ((n60f_rhoA k r + n60f_rhoP k r) * V209.K0 (2 * π * |n60f_Q k r| * v)) ≤
      Real.exp (-(2 * π * μ * (v - 1))) *
        (1 / √μ * Real.exp (-π * (1 / 4) * (r.1 ^ 2 + r.2 ^ 2))) := by
  have hv0 : 0 < v := by linarith
  by_cases hw : n60f_rhoA k r + n60f_rhoP k r = 0
  · rw [hw, zero_mul, mul_zero]; positivity
  have hQ := n60f_Q_ge_of_w r hw
  have hQ0 : 0 < |n60f_Q k r| := lt_of_lt_of_le hμ hr
  have ht : 0 < 2 * π * |n60f_Q k r| * v := by positivity
  have hK := V209.K0_le ht
  have hs : √v * √(π / (2 * π * |n60f_Q k r| * v / 2)) = 1 / √|n60f_Q k r| := by
    rw [← Real.sqrt_mul hv0.le, show v * (π / (2 * π * |n60f_Q k r| * v / 2)) =
      1 / |n60f_Q k r| by field_simp, Real.sqrt_div' _ hQ0.le, Real.sqrt_one]
  have h1 : 1 / √|n60f_Q k r| ≤ 1 / √μ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hμ) (Real.sqrt_le_sqrt hr)
  have h2 : Real.exp (-(2 * π * |n60f_Q k r| * v)) ≤ Real.exp (-(2 * π * μ * (v - 1))) *
      Real.exp (-π * (1 / 4) * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 := mul_le_mul_of_nonneg_left hr
      (by nlinarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * π * (v - 1))
    have e2 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π)
    nlinarith
  calc √v * ((n60f_rhoA k r + n60f_rhoP k r) * V209.K0 (2 * π * |n60f_Q k r| * v))
      ≤ √v * (2 * (√(π / (2 * π * |n60f_Q k r| * v / 2)) / 2 *
          Real.exp (-(2 * π * |n60f_Q k r| * v)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (n60f_w_le_two r) hK (V209.K0_nonneg _)
          (by norm_num)) (Real.sqrt_nonneg _)
    _ = 1 / √|n60f_Q k r| * Real.exp (-(2 * π * |n60f_Q k r| * v)) := by rw [← hs]; ring
    _ ≤ 1 / √μ * (Real.exp (-(2 * π * μ * (v - 1))) *
          Real.exp (-π * (1 / 4) * (r.1 ^ 2 + r.2 ^ 2))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Exponential decay: `|u_a(τ)| ≤ C·e^{−2πμv}` for `v ≥ 1`, if `|Q| ≥ μ > 0` on the coset. -/
lemma n60f_decay {a : ℝ × ℝ} {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|) :
    ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖n60f_u k a τ‖ ≤ C * Real.exp (-(2 * π * μ) * τ.im) := by
  set G : ℤ × ℤ → ℝ := fun n ↦ 1 / √μ * Real.exp (-π * (1 / 4) *
    ((n60f_pt a n).1 ^ 2 + (n60f_pt a n).2 ^ 2))
  have hG : Summable G := by
    have := (summable_gauss2 (δ := 1 / 4) (by norm_num) one_ne_zero one_ne_zero a.1 a.2).mul_left
      (1 / √μ)
    refine this.congr fun n ↦ ?_
    simp only [G, n60f_pt_sq]
  refine ⟨Real.exp (2 * π * μ) * ∑' n, G n, fun τ hτ ↦ ?_⟩
  have hv0 : 0 < τ.im := by linarith
  have hs := n60f_summable hμ ha hv0
  rw [n60f_u_eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc √τ.im * ‖∑' n, n60f_term k a τ n‖ ≤ √τ.im * ∑' n, ‖n60f_term k a τ n‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (Real.sqrt_nonneg _)
    _ = ∑' n, √τ.im * ‖n60f_term k a τ n‖ := (tsum_mul_left).symm
    _ ≤ ∑' n, Real.exp (-(2 * π * μ * (τ.im - 1))) * G n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (hs.mul_left _) (hG.mul_left _)
        rw [n60f_norm_term]; exact n60f_term_le_decay hμ hτ _ (ha n)
    _ = _ := by
        rw [tsum_mul_left, show -(2 * π * μ * (τ.im - 1)) = 2 * π * μ + -(2 * π * μ) * τ.im by
          ring, Real.exp_add]; ring

/-- The terms of frequency `m` in the support of `w`. -/
def n60f_freqSet (k : ℕ) (a : ℝ × ℝ) (m : ℝ) : Set (ℤ × ℤ) :=
  {n | n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n) ≠ 0 ∧ n60f_Q k (n60f_pt a n) = m}

lemma n60f_freqSet_card (a : ℝ × ℝ) (m : ℝ) :
    (n60f_freqSet k a m).Finite ∧ ((n60f_freqSet k a m).ncard : ℝ) ≤ 4 * √(8 * |m|) + 2 := by
  set R := √(8 * |m|)
  set lo : ℤ := ⌈-R - a.1⌉
  set hi : ℤ := ⌊R - a.1⌋
  let T : Finset (ℤ × Bool) := Finset.Icc lo hi ×ˢ Finset.univ
  let f : ℤ × ℤ → ℤ × Bool := fun n ↦ (n.1, decide (0 ≤ (n60f_pt a n).2))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmaps : ∀ n ∈ n60f_freqSet k a m, f n ∈ (T : Set (ℤ × Bool)) := by
    rintro n ⟨hw, hm⟩
    have hQ := n60f_Q_ge_of_w _ hw
    rw [hm] at hQ
    have h1 : |(n60f_pt a n).1| ≤ R :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (n60f_pt a n).2])
    have h1' := abs_le.1 h1
    simp only [Prod.fst_add] at h1'
    simp only [T, f, Finset.coe_product, Finset.coe_Icc, Finset.coe_univ, Set.mem_prod,
      Set.mem_Icc, Set.mem_univ, and_true]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have hinj : InjOn f (n60f_freqSet k a m) := by
    rintro n ⟨_, hm⟩ n' ⟨_, hm'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨h1, h2⟩ := he
    have e1 : (n60f_pt a n).1 = (n60f_pt a n').1 := by simp only [Prod.fst_add, h1]
    have e2 : (n60f_pt a n).2 ^ 2 = (n60f_pt a n').2 ^ 2 := by
      have := hm.trans hm'.symm
      rw [n60f_Q_eq, n60f_Q_eq, e1] at this
      have h0 : (0 : ℝ) < 2 * k + 1 := by positivity
      nlinarith
    have e3 : (n60f_pt a n).2 = (n60f_pt a n').2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
      · exact h
      · by_cases hp : 0 ≤ (n60f_pt a n).2
        · have := h2.1 hp; linarith
        · have : ¬ 0 ≤ (n60f_pt a n').2 := fun h' ↦ hp (h2.2 h'); linarith
    simp only [Prod.snd_add] at e3
    exact Prod.ext h1 (by exact_mod_cast add_left_cancel e3)
  have hfin : (T : Set (ℤ × Bool)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_injOn hmaps hinj hfin, ?_⟩
  have hc := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Finset.card_univ,
    Fintype.card_bool] at hc
  have hab : ((hi + 1 - lo : ℤ) : ℝ) ≤ 2 * R + 1 := by
    push_cast
    have := Int.floor_le (R - a.1); have := Int.le_ceil (-R - a.1); linarith
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ht : (((hi + 1 - lo).toNat : ℕ) : ℝ) ≤ 2 * R + 1 := by
    rcases le_or_gt 0 (hi + 1 - lo) with h | h
    · rw [show (((hi + 1 - lo).toNat : ℕ) : ℝ) = (((hi + 1 - lo).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg h]; exact hab
    · rw [Int.toNat_of_nonpos h.le]; push_cast; linarith
  calc ((n60f_freqSet k a m).ncard : ℝ) ≤ (((hi + 1 - lo).toNat * 2 : ℕ) : ℝ) := by
        exact_mod_cast hc
    _ ≤ 4 * R + 2 := by push_cast; linarith

/-- The law under `τ ↦ τ + 1`, if `Q ∈ κ + ℤ` on the coset. -/
lemma n60f_u_T {a : ℝ × ℝ} {κ : ℝ} (ha : ∀ n, ∃ z : ℤ, n60f_Q k (n60f_pt a n) = κ + z)
    (τ : ℂ) : n60f_u k a (τ + 1) = cexp (2 * π * I * κ) * n60f_u k a τ := by
  have him : (τ + 1).im = τ.im := by simp
  have hre : (τ + 1).re = τ.re + 1 := by simp
  rw [n60f_u_eq, n60f_u_eq, him, mul_left_comm,
    ← tsum_mul_left (a := cexp (2 * π * I * κ))]
  congr 1
  refine tsum_congr fun n ↦ ?_
  obtain ⟨z, hz⟩ := ha n
  simp only [n60f_term, him, hre]
  have : cexp (2 * π * I * (n60f_Q k (n60f_pt a n) : ℂ) * ((τ.re + 1 : ℝ) : ℂ)) =
      cexp (2 * π * I * κ) * cexp (2 * π * I * n60f_Q k (n60f_pt a n) * τ.re) := by
    rw [← Complex.exp_add, hz]
    rw [show 2 * π * I * (((κ + z : ℝ)) : ℂ) * ((τ.re + 1 : ℝ) : ℂ) =
      2 * π * I * κ + 2 * π * I * ((κ + z : ℝ) : ℂ) * τ.re + 2 * π * I * z by push_cast; ring,
      Complex.exp_add, cexp_int, mul_one]
  rw [this]; ring

end Series

/-! ### The classes `a = (α/(2p), β/(2p′))` -/

section Classes

variable {k : ℕ}

lemma n60f_X_ev (α β : ℤ) (n : ℤ × ℤ) :
    n60f_X k (n60f_pt (n60f_ev k α β) n) = ((α + 2 * (2 * k + 3) * n.1 : ℤ) : ℝ) := by
  simp only [n60f_X, n60f_ev, Prod.fst_add]
  have := n60f_N1_pos k
  field_simp; push_cast; rw [n60f_N1_eq]

lemma n60f_Y_ev (α β : ℤ) (n : ℤ × ℤ) :
    n60f_Y k (n60f_pt (n60f_ev k α β) n) = ((β + 2 * (2 * k + 1) * n.2 : ℤ) : ℝ) := by
  simp only [n60f_Y, n60f_ev, Prod.snd_add]
  have := n60f_N2_pos k
  field_simp; push_cast; rw [n60f_N2_eq]

/-- `8pp′·Q(r) = p′X² − pY²`. -/
lemma n60f_Q_XY (r : ℝ × ℝ) : 8 * (n60f_N1 k : ℝ) * n60f_N2 k * n60f_Q k r =
    n60f_N2 k * n60f_X k r ^ 2 - n60f_N1 k * n60f_Y k r ^ 2 := by
  simp only [Qf, n60f_X, n60f_Y]; ring

lemma n60f_odd_sq {X : ℤ} (hX : Odd X) : ∃ t : ℤ, X ^ 2 = 8 * t + 1 := by
  obtain ⟨s, rfl⟩ := hX
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self s
  exact ⟨t, by linear_combination 4 * ht⟩

lemma n60f_odd_add {α : ℤ} (hα : Odd α) (N m : ℤ) : Odd (α + 2 * N * m) := by
  rw [mul_assoc]; exact hα.add_even (even_two_mul _)

/-- `|Q(r)| ≥ 1/(4pp′)` on the coset of `(α/(2p), β/(2p′))`, `α`, `β` odd. -/
lemma n60f_Q_ge (α β : ℤ) (hα : Odd α) (hβ : Odd β) (n : ℤ × ℤ) :
    1 / (4 * (n60f_N1 k : ℝ) * n60f_N2 k) ≤ |n60f_Q k (n60f_pt (n60f_ev k α β) n)| := by
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  have hQ := n60f_Q_XY (k := k) (n60f_pt (n60f_ev k α β) n)
  rw [n60f_X_ev, n60f_Y_ev] at hQ
  obtain ⟨t, ht⟩ := n60f_odd_sq (n60f_odd_add hα (2 * k + 3) n.1)
  obtain ⟨t', ht'⟩ := n60f_odd_sq (n60f_odd_add hβ (2 * k + 1) n.2)
  generalize α + 2 * (2 * (k : ℤ) + 3) * n.1 = X at hQ ht
  generalize β + 2 * (2 * (k : ℤ) + 1) * n.2 = Y at hQ ht'
  have hm2 : (2 : ℝ) ≤ |(((2 * k + 1) * X ^ 2 - (2 * k + 3) * Y ^ 2 : ℤ) : ℝ)| := by
    have : 2 ≤ |(2 * (k : ℤ) + 1) * X ^ 2 - (2 * k + 3) * Y ^ 2| := by
      rw [ht, ht']
      have e : (2 * (k : ℤ) + 1) * (8 * t + 1) - (2 * k + 3) * (8 * t' + 1) =
          8 * ((2 * k + 1) * t - (2 * k + 3) * t') - 2 := by ring
      rw [e]
      generalize (2 * (k : ℤ) + 1) * t - (2 * k + 3) * t' = j
      rcases abs_cases (8 * j - 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact_mod_cast this
  have hQm : n60f_Q k (n60f_pt (n60f_ev k α β) n) =
      (((2 * k + 1) * X ^ 2 - (2 * k + 3) * Y ^ 2 : ℤ) : ℝ) / (8 * n60f_N1 k * n60f_N2 k) := by
    rw [eq_div_iff (by positivity)]
    have e : ((((2 * k + 1) * X ^ 2 - (2 * k + 3) * Y ^ 2 : ℤ) : ℝ)) =
        n60f_N2 k * (X : ℝ) ^ 2 - n60f_N1 k * (Y : ℝ) ^ 2 := by
      rw [n60f_N1_eq, n60f_N2_eq]; push_cast; ring
    linear_combination hQ - e
  rw [hQm, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * n60f_N1 k * n60f_N2 k),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos h1 h2]

lemma n60f_Q_ev (α β : ℤ) :
    n60f_Q k (n60f_ev k α β) =
      (α : ℝ) ^ 2 / (8 * (2 * k + 3)) - (β : ℝ) ^ 2 / (8 * (2 * k + 1)) := by
  rw [n60f_Q_eq]; simp only [n60f_ev, n60f_N1_eq, n60f_N2_eq]; field_simp; ring

lemma n60f_even_prod {α : ℤ} (hα : Odd α) (N : ℤ) (hN : Odd N) (n : ℤ) :
    Even (n * (α + N * n)) := by
  rcases Int.even_or_odd n with h | h
  · exact h.mul_right _
  · exact (hα.add_odd (hN.mul h)).mul_left n

/-- `Q(r) ∈ Q(a) + ℤ`. -/
lemma n60f_Q_int (α β : ℤ) (hα : Odd α) (hβ : Odd β) (n : ℤ × ℤ) :
    ∃ z : ℤ, n60f_Q k (n60f_pt (n60f_ev k α β) n) = n60f_Q k (n60f_ev k α β) + z := by
  obtain ⟨z1, h1⟩ := n60f_even_prod hα (2 * k + 3) ⟨k + 1, by ring⟩ n.1
  obtain ⟨z2, h2⟩ := n60f_even_prod hβ (2 * k + 1) ⟨k, by ring⟩ n.2
  refine ⟨z1 - z2, ?_⟩
  have h1' : ((n.1 : ℝ) * (α + (2 * k + 3) * n.1)) = 2 * z1 := by
    have := congrArg (fun x : ℤ ↦ (x : ℝ)) h1; push_cast at this; linarith
  have h2' : ((n.2 : ℝ) * (β + (2 * k + 1) * n.2)) = 2 * z2 := by
    have := congrArg (fun x : ℤ ↦ (x : ℝ)) h2; push_cast at this; linarith
  have hk1 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hk2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have key : n60f_Q k (n60f_pt (n60f_ev k α β) n) = n60f_Q k (n60f_ev k α β) +
      ((n.1 : ℝ) * (α + (2 * k + 3) * n.1) - (n.2 : ℝ) * (β + (2 * k + 1) * n.2)) / 2 := by
    rw [n60f_Q_eq, n60f_Q_eq]
    simp only [n60f_ev, Prod.fst_add, Prod.snd_add, n60f_N1_eq, n60f_N2_eq]
    field_simp
    ring
  rw [key, h1', h2']; push_cast; ring

/-- The tie `p′|X| = p|Y|` does not occur when `p ∤ α`. -/
lemma n60f_no_tie (α β : ℤ) (hα : ¬ (2 * (k : ℤ) + 3) ∣ α) (n : ℤ × ℤ) :
    (n60f_N2 k : ℝ) * |n60f_X k (n60f_pt (n60f_ev k α β) n)| ≠
      n60f_N1 k * |n60f_Y k (n60f_pt (n60f_ev k α β) n)| := by
  rw [n60f_X_ev, n60f_Y_ev, n60f_N1_eq, n60f_N2_eq]
  intro h
  set X : ℤ := α + 2 * (2 * k + 3) * n.1
  set Y : ℤ := β + 2 * (2 * k + 1) * n.2
  have hZ : (2 * (k : ℤ) + 1) * |X| = (2 * k + 3) * |Y| := by
    have : ((2 * (k : ℤ) + 1) * |X| : ℤ) = (((2 * k + 3) * |Y| : ℤ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this
  have hd : (2 * (k : ℤ) + 3) ∣ 2 * |X| :=
    ⟨|X| - |Y|, by linear_combination -hZ⟩
  have hc : IsCoprime (2 * (k : ℤ) + 3) 2 := ⟨1, -(k + 1), by ring⟩
  have hX : (2 * (k : ℤ) + 3) ∣ X := (dvd_abs _ _).1 (hc.dvd_of_dvd_mul_left hd)
  exact hα ((dvd_add_left ⟨2 * n.1, by ring⟩).1 hX)

end Classes

/-- **Lemma P79 (iii)** of v99: for `a = (α/(2p), β/(2p′))`, if `Φ̂_{a,b} = Φ_{a,b}` then
`û_a = u_{α,β} = √v·Σ w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)` with `w` as in §0 item 1; all
`Q(r)` lie in `Q(a) + ℤ`, `Q(a) = α²/(8p) − β²/(8p′)`, and are not `0`; the series converges
absolutely, the coefficient of `e(mu)` is `O(√|m|)`, and `u_{α,β}` decays exponentially.

Scope: every `k ≥ 0`; `α`, `β` odd with `p ∤ α` (weaker than `(α, β) ∈ 𝒜_k`); `Φ` is the
`K₀`-series of the quoted definition (`n60f_Phi`, `K₀` by its integral), the hypothesis
`Φ̂ = Φ` is taken pointwise as in the text; `w` is `n60f_w` and the tie `p′|X| = p|Y|` is shown
not to occur; sharper: `|Q(r)| ≥ 1/(4pp′)`, decay `O(e^{−πv/(2pp′)})` for `v ≥ 1`, a majorant
uniform on `Im τ ≥ v₀`, and `u(τ + 1) = e(Q(a))u(τ)`; the `O(√|m|)` is the bound
`4√(8|m|) + 2` on the number of terms of frequency `m` (each `|w| ≤ 2`), the regrouping of the
series by frequencies is not stated.

[formalises: v99 Lemma P79 (iii)] -/
theorem n60_lemmaP79_iii (k : ℕ) (α β : ℤ) (hα : Odd α) (hβ : Odd β)
    (hp : ¬ (2 * (k : ℤ) + 3) ∣ α) :
    (∀ (γ : n60f_ZPath k) (τ : ℂ),
      Phihat (n60f_N1 k) (n60f_N2 k) γ.c (-γ.T) γ.T (n60f_ev k α β) (n60f_b k) τ =
        n60f_Phi k (n60f_ev k α β) (n60f_b k) τ →
      n60f_Uh γ (n60f_ev k α β) τ = (√τ.im : ℂ) * ∑' n, n60f_term k (n60f_ev k α β) τ n) ∧
    (∀ τ : ℂ, n60f_u k (n60f_ev k α β) τ =
      (√τ.im : ℂ) * ∑' n, n60f_term k (n60f_ev k α β) τ n) ∧
    (∀ n : ℤ × ℤ, n60f_X k (n60f_pt (n60f_ev k α β) n) = ((α + 2 * (2 * k + 3) * n.1 : ℤ) : ℝ) ∧
      n60f_Y k (n60f_pt (n60f_ev k α β) n) = ((β + 2 * (2 * k + 1) * n.2 : ℤ) : ℝ) ∧
      (n60f_N2 k : ℝ) * |n60f_X k (n60f_pt (n60f_ev k α β) n)| ≠
        n60f_N1 k * |n60f_Y k (n60f_pt (n60f_ev k α β) n)|) ∧
    n60f_Q k (n60f_ev k α β) =
      (α : ℝ) ^ 2 / (8 * (2 * k + 3)) - (β : ℝ) ^ 2 / (8 * (2 * k + 1)) ∧
    (∀ n : ℤ × ℤ, ∃ z : ℤ,
      n60f_Q k (n60f_pt (n60f_ev k α β) n) = n60f_Q k (n60f_ev k α β) + z) ∧
    (∀ n : ℤ × ℤ, 1 / (4 * (n60f_N1 k : ℝ) * n60f_N2 k) ≤
      |n60f_Q k (n60f_pt (n60f_ev k α β) n)|) ∧
    (∀ τ : ℂ, 0 < τ.im → Summable fun n ↦ ‖n60f_term k (n60f_ev k α β) τ n‖) ∧
    (∀ v₀ : ℝ, 0 < v₀ → ∃ M : ℤ × ℤ → ℝ, Summable M ∧
      ∀ τ : ℂ, v₀ ≤ τ.im → ∀ n, ‖n60f_term k (n60f_ev k α β) τ n‖ ≤ M n) ∧
    (∀ m : ℝ, (n60f_freqSet k (n60f_ev k α β) m).Finite ∧
      ((n60f_freqSet k (n60f_ev k α β) m).ncard : ℝ) ≤ 4 * √(8 * |m|) + 2) ∧
    (∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖n60f_u k (n60f_ev k α β) τ‖ ≤
      C * Real.exp (-(π / (2 * n60f_N1 k * n60f_N2 k)) * τ.im)) ∧
    (∀ τ : ℂ, n60f_u k (n60f_ev k α β) (τ + 1) =
      cexp (2 * π * I * n60f_Q k (n60f_ev k α β)) * n60f_u k (n60f_ev k α β) τ) := by
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  have hμ : (0 : ℝ) < 1 / (4 * (n60f_N1 k : ℝ) * n60f_N2 k) := by positivity
  have hQ := n60f_Q_ge (k := k) α β hα hβ
  refine ⟨fun γ τ h ↦ ?_, n60f_u_eq _, fun n ↦ ⟨n60f_X_ev α β n, n60f_Y_ev α β n,
    n60f_no_tie α β hp n⟩, n60f_Q_ev α β, n60f_Q_int α β hα hβ, hQ,
    fun τ hτ ↦ n60f_summable hμ hQ hτ, fun v₀ hv₀ ↦ n60f_majorant hμ hQ hv₀,
    n60f_freqSet_card _, ?_, n60f_u_T (n60f_Q_int α β hα hβ)⟩
  · rw [n60f_Uh, h, ← n60f_u, n60f_u_eq]
  · obtain ⟨C, hC⟩ := n60f_decay hμ hQ
    refine ⟨C, fun τ hτ ↦ (hC τ hτ).trans_eq ?_⟩
    congr 3
    ring

/-- **Lemma P79** of v99, (i)–(iii).

Scope: as in its parts `n60_lemmaP79_i`, `n60_lemmaP79_ii` (for the hyperbola path
`n60f_hyp k`) and `n60_lemmaP79_iii`, for every `k ≥ 0`.

[formalises: v99 Lemma P79] -/
theorem n60_lemmaP79 (k : ℕ) (α β : ℤ) (hα : Odd α) (hβ : Odd β)
    (hp : ¬ (2 * (k : ℤ) + 3) ∣ α) :
    type_of% (n60_lemmaP79_i k) ∧ type_of% (n60_lemmaP79_ii k (n60f_hyp k)) ∧
      type_of% (n60_lemmaP79_iii k α β hα hβ hp) :=
  ⟨n60_lemmaP79_i k, n60_lemmaP79_ii k _, n60_lemmaP79_iii k α β hα hβ hp⟩

end MockTheta.N60

end
