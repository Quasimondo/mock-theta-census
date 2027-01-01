module

public import MockTheta.N60FLemmaP79
import Mathlib.Tactic

/-!
# v95 Lemma P74: the two Maass forms for `M = 4`

The case `k = 1` (`p = 5`, `p′ = 3`, `A = diag(5, −3)`, `b = (1/10, 1/6)`) of
`MockTheta.N60.n60_lemmaP79` (v99 Lemma P79), with `u₁ = u_{(3/10, 1/6)}`, `u₃ = u_{(−1/10, 1/6)}`
(`n60f_u1`, `n60f_u3`).

* (i) the vectors, weights and the phase (`n60_lemmaP79_i` at `k = 1`);
* (ii) the `K₀`-series, `X = 10n + 3` resp. `10n − 1`, `Y = 6ν + 1`, `Q(r) = (3X² − 5Y²)/120` in
  `11/60 + ℤ` resp. `59/60 + ℤ`, and the weights of the cones `3|X| > 5|Y|`, `|X| ≤ |Y|`;
* (iv) the negative halves: with `Q = e(z)` and `Q^s = e(sz)`, the series
  `Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|}` (`n60f_Nminus`) equals `Q^{−11/60}·P₁(Q)` resp.
  `Q^{1/60}·P₃(Q)`, with the cone sums `P₁` (v85) and `P₃` (v93) from their definitions
  (`n60f_P1`, `n60f_P3`); this is an identity of the series term by term (after `n ↦ −n` for
  `P₃`), for every `z`;
* (v) absolute and locally uniform convergence, `u_j(τ + 1) = e(κ_j)u_j(τ)`,
  `κ = (11/60, 59/60)`, `u_j = O(e^{−πv/30})`, the number of terms of frequency `m` is
  `O(√|m|)`.

Not formalised: (iii) (the positive halves, `q^{11/60}𝒢(−1; q)` and `q^{59/60}𝒢(−q; q)`; a
literature result), and in (v) that `u_j` is an eigenfunction of `Δ` with eigenvalue `¼`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N60

open MockTheta.ZwegersS

/-- `a = (3/10, 1/6)`. -/
abbrev n60f_a1 : ℝ × ℝ := n60f_ev 1 3 1
/-- `a = (−1/10, 1/6)`. -/
abbrev n60f_a3 : ℝ × ℝ := n60f_ev 1 (-1) 1

/-- `u₁ = e(−B(a, b))Φ_{a,b}`, `a = (3/10, 1/6)`. -/
def n60f_u1 (τ : ℂ) : ℂ := n60f_u 1 n60f_a1 τ
/-- `u₃ = e(−B(a, b))Φ_{a,b}`, `a = (−1/10, 1/6)`. -/
def n60f_u3 (τ : ℂ) : ℂ := n60f_u 1 n60f_a3 τ

lemma n60f_a1_eq : n60f_a1 = (3 / 10, 1 / 6) := by
  simp only [n60f_ev, n60f_N1_eq, n60f_N2_eq]; norm_num

lemma n60f_a3_eq : n60f_a3 = (-1 / 10, 1 / 6) := by
  simp only [n60f_ev, n60f_N1_eq, n60f_N2_eq]; norm_num

lemma n60f_N1_one : (n60f_N1 1 : ℝ) = 5 := by rw [n60f_N1_eq]; norm_num
lemma n60f_N2_one : (n60f_N2 1 : ℝ) = 3 := by rw [n60f_N2_eq]; norm_num

lemma n60f_odd3 : Odd (3 : ℤ) := ⟨1, by norm_num⟩
lemma n60f_oddm1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
lemma n60f_odd1 : Odd (1 : ℤ) := ⟨0, by norm_num⟩
lemma n60f_nd3 : ¬ (2 * ((1 : ℕ) : ℤ) + 3) ∣ 3 := by decide
lemma n60f_ndm1 : ¬ (2 * ((1 : ℕ) : ℤ) + 3) ∣ -1 := by decide

/-- `8pp′Q(r) = p′X² − pY²` at `k = 1`: `Q(r) = (3X² − 5Y²)/120`. -/
lemma n60f_Q_120 (r : ℝ × ℝ) :
    n60f_Q 1 r = (3 * n60f_X 1 r ^ 2 - 5 * n60f_Y 1 r ^ 2) / 120 := by
  have h := n60f_Q_XY (k := 1) r
  rw [n60f_N1_one, n60f_N2_one] at h
  linarith

lemma n60f_Q_int_shift (a : ℝ × ℝ) (κ c : ℝ) (z0 : ℤ) (hc : c = κ + z0)
    (h : ∀ n, ∃ z : ℤ, n60f_Q 1 (n60f_pt a n) = c + z) :
    ∀ n, ∃ z : ℤ, n60f_Q 1 (n60f_pt a n) = κ + z := fun n ↦ by
  obtain ⟨z, hz⟩ := h n
  exact ⟨z0 + z, by rw [hz, hc]; push_cast; ring⟩

lemma n60f_Q_a1 : n60f_Q 1 n60f_a1 = 11 / 60 := by
  rw [n60f_Q_ev]; norm_num

lemma n60f_Q_a3 : n60f_Q 1 n60f_a3 = 59 / 60 + ((-1 : ℤ) : ℝ) := by
  rw [n60f_Q_ev]; norm_num

lemma n60f_Q1_int : ∀ n, ∃ z : ℤ, n60f_Q 1 (n60f_pt n60f_a1 n) = 11 / 60 + z :=
  n60f_Q_int_shift _ _ _ 0 (by rw [n60f_Q_a1]; simp) (n60f_Q_int 3 1 n60f_odd3 n60f_odd1)

lemma n60f_Q3_int : ∀ n, ∃ z : ℤ, n60f_Q 1 (n60f_pt n60f_a3 n) = 59 / 60 + z :=
  n60f_Q_int_shift _ _ _ (-1) n60f_Q_a3 (n60f_Q_int (-1) 1 n60f_oddm1 n60f_odd1)

lemma n60f_Q1_ge (n : ℤ × ℤ) : 1 / 60 ≤ |n60f_Q 1 (n60f_pt n60f_a1 n)| := by
  have := n60f_Q_ge (k := 1) 3 1 n60f_odd3 n60f_odd1 n
  rw [n60f_N1_one, n60f_N2_one] at this; norm_num at this ⊢; exact this

lemma n60f_Q3_ge (n : ℤ × ℤ) : 1 / 60 ≤ |n60f_Q 1 (n60f_pt n60f_a3 n)| := by
  have := n60f_Q_ge (k := 1) (-1) 1 n60f_oddm1 n60f_odd1 n
  rw [n60f_N1_one, n60f_N2_one] at this; norm_num at this ⊢; exact this

/-- **Lemma P74 (i)** of v95: `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)`; `ρ_A(r) = 1, 0` for
`|r₁| >, < |r₂|`; `ρ_A^⊥(r) = 1, ½, 0` for `|5r₁| <, =, > |3r₂|`;
`e(B(r, b)) = (−1)^{n+ν}·e((a₁ − a₂)/2)`.

Scope: `A = diag(5, −3)`, `b = (1/10, 1/6)`, `c_ℓ = ((−1)^ℓ·3, 5)/√15`, the case `k = 1` of
`n60_lemmaP79_i` (also `ρ_A = ½` on `|r₁| = |r₂|`); `a ∈ ℝ²` arbitrary.

[formalises: v95 Lemma P74 (i)] -/
theorem n60_lemmaP74_i :
    n60f_Q 1 (n60f_c1 1) = -1 ∧ n60f_Q 1 (n60f_c2 1) = -1 ∧
    n60f_B 1 (n60f_c1 1) (1, -1) = 0 ∧ n60f_B 1 (n60f_c2 1) (1, 1) = 0 ∧
    n60f_Q 1 (1, -1) = 1 ∧ n60f_Q 1 (1, 1) = 1 ∧
    (∀ r : ℝ × ℝ, n60f_rhoA 1 r = V209.half3 |r.2| |r.1|) ∧
    (∀ r : ℝ × ℝ, n60f_rhoP 1 r = V209.half3 |5 * r.1| |3 * r.2|) ∧
    (∀ (a : ℝ × ℝ) (n : ℤ × ℤ), cexp (2 * π * I * n60f_B 1 (n60f_pt a n) (n60f_b 1)) =
      (-1) ^ (n.1 + n.2) * cexp (2 * π * I * ((a.1 - a.2) / 2 : ℝ))) := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, -⟩ := n60_lemmaP79_i 1
  refine ⟨h1, h2, h4, h5, h6, h7, h8, fun r ↦ ?_, h10⟩
  rw [h9, n60f_N1_one, n60f_N2_one]

/-- The weights `ρ_A + ρ_A^⊥` at `k = 1`: `[3|X| > 5|Y|] + ½[3|X| = 5|Y|] + [|X| < |Y|] +
½[|X| = |Y|]`. -/
lemma n60f_w_one (X Y : ℝ) :
    n60f_w 1 X Y = V209.half3 (5 * |Y|) (3 * |X|) + V209.half3 |X| |Y| := by
  rw [n60f_w, n60f_N1_one, n60f_N2_one]

/-- **Lemma P74 (ii)** of v95: for `a = (3/10, 1/6)`, `(−1/10, 1/6)`, if `Φ̂_{a,b} = Φ_{a,b}`
then `u_j = û_a = √v·Σ w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)` with `w = ρ_A` for `Q > 0`,
`ρ_A^⊥` for `Q < 0`; with `X = 10n + 3` resp. `10n − 1`, `Y = 6ν + 1`: `Q(r) = (3X² − 5Y²)/120`,
in `11/60 + ℤ` resp. `59/60 + ℤ`; the weights are those of `|X| > (5/3)|Y|` and `|X| ≤ |Y|`.

Scope: `Φ` is the `K₀`-series of the quoted definition (`n60f_Phi`), `Φ̂` is (2.7) along any
path `γ : n60f_ZPath 1`, the hypothesis `Φ̂ = Φ` is pointwise as in the text; the weight is
`n60f_w`, `= [3|X| > 5|Y|] + [|X| < |Y|] + ½[|X| = |Y|]` since `3|X| = 5|Y|` does not occur.

[formalises: v95 Lemma P74 (ii)] -/
theorem n60_lemmaP74_ii :
    n60f_a1 = (3 / 10, 1 / 6) ∧ n60f_a3 = (-1 / 10, 1 / 6) ∧
    (∀ (γ : n60f_ZPath 1) (τ : ℂ),
      Phihat (n60f_N1 1) (n60f_N2 1) γ.c (-γ.T) γ.T n60f_a1 (n60f_b 1) τ =
        n60f_Phi 1 n60f_a1 (n60f_b 1) τ →
      n60f_Uh γ n60f_a1 τ = n60f_u1 τ) ∧
    (∀ (γ : n60f_ZPath 1) (τ : ℂ),
      Phihat (n60f_N1 1) (n60f_N2 1) γ.c (-γ.T) γ.T n60f_a3 (n60f_b 1) τ =
        n60f_Phi 1 n60f_a3 (n60f_b 1) τ →
      n60f_Uh γ n60f_a3 τ = n60f_u3 τ) ∧
    (∀ τ : ℂ, n60f_u1 τ = (√τ.im : ℂ) * ∑' n, n60f_term 1 n60f_a1 τ n) ∧
    (∀ τ : ℂ, n60f_u3 τ = (√τ.im : ℂ) * ∑' n, n60f_term 1 n60f_a3 τ n) ∧
    (∀ n : ℤ × ℤ, n60f_X 1 (n60f_pt n60f_a1 n) = ((10 * n.1 + 3 : ℤ) : ℝ) ∧
      n60f_X 1 (n60f_pt n60f_a3 n) = ((10 * n.1 - 1 : ℤ) : ℝ) ∧
      n60f_Y 1 (n60f_pt n60f_a1 n) = ((6 * n.2 + 1 : ℤ) : ℝ) ∧
      n60f_Y 1 (n60f_pt n60f_a3 n) = ((6 * n.2 + 1 : ℤ) : ℝ)) ∧
    (∀ r : ℝ × ℝ, n60f_Q 1 r = (3 * n60f_X 1 r ^ 2 - 5 * n60f_Y 1 r ^ 2) / 120) ∧
    (∀ n : ℤ × ℤ, ∃ z : ℤ, n60f_Q 1 (n60f_pt n60f_a1 n) = 11 / 60 + z) ∧
    (∀ n : ℤ × ℤ, ∃ z : ℤ, n60f_Q 1 (n60f_pt n60f_a3 n) = 59 / 60 + z) ∧
    (∀ X Y : ℝ, n60f_w 1 X Y = V209.half3 (5 * |Y|) (3 * |X|) + V209.half3 |X| |Y|) ∧
    (∀ n : ℤ × ℤ,
      3 * |n60f_X 1 (n60f_pt n60f_a1 n)| ≠ 5 * |n60f_Y 1 (n60f_pt n60f_a1 n)| ∧
      3 * |n60f_X 1 (n60f_pt n60f_a3 n)| ≠ 5 * |n60f_Y 1 (n60f_pt n60f_a3 n)|) := by
  obtain ⟨A1, B1, C1, -⟩ := n60_lemmaP79_iii 1 3 1 n60f_odd3 n60f_odd1 n60f_nd3
  obtain ⟨A3, B3, C3, -⟩ := n60_lemmaP79_iii 1 (-1) 1 n60f_oddm1 n60f_odd1 n60f_ndm1
  refine ⟨n60f_a1_eq, n60f_a3_eq, fun γ τ h ↦ ?_, fun γ τ h ↦ ?_, B1, B3, fun n ↦ ?_,
    n60f_Q_120, n60f_Q1_int, n60f_Q3_int, n60f_w_one, fun n ↦ ?_⟩
  · rw [A1 γ τ h, n60f_u1, B1]
  · rw [A3 γ τ h, n60f_u3, B3]
  · obtain ⟨x1, y1, -⟩ := C1 n
    obtain ⟨x3, y3, -⟩ := C3 n
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [x1]; push_cast; ring
    · rw [x3]; push_cast; ring
    · rw [y1]; push_cast; ring
    · rw [y3]; push_cast; ring
  · obtain ⟨-, -, t1⟩ := C1 n
    obtain ⟨-, -, t3⟩ := C3 n
    rw [n60f_N1_one, n60f_N2_one] at t1 t3
    exact ⟨t1, t3⟩

/-! ### (iv): the negative halves -/

/-- `Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|}` with `Q = e(z)`, `Q^s = e(sz)`. -/
def n60f_Nminus (a : ℝ × ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, ((if n60f_Q 1 (n60f_pt a n) < 0 then
      n60f_rhoA 1 (n60f_pt a n) + n60f_rhoP 1 (n60f_pt a n) else 0 : ℝ) : ℂ) *
    (-1 : ℂ) ^ (n.1 + n.2) * cexp (2 * π * I * z * |n60f_Q 1 (n60f_pt a n)|)

/-- `P₁(Q) = Σ w(−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}`, `w = 1, ½, 0` for
`|10n + 3| <, =, > |6ν + 1|` (v85), with `Q = e(z)`. -/
def n60f_P1 (z : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, (V209.half3 |(10 * n.1 + 3 : ℝ)| |(6 * n.2 + 1 : ℝ)| : ℂ) *
    (-1 : ℂ) ^ (n.1 + n.2) *
      cexp (2 * π * I * z * (((3 * n.2 ^ 2 + n.2) - (5 * n.1 ^ 2 + 3 * n.1) : ℝ) / 2))

/-- `P₃(Q) = Σ w(−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+n)/2}`, `w = 1, ½, 0` for
`|10n + 1| <, =, > |6ν + 1|` (v93), with `Q = e(z)`. -/
def n60f_P3 (z : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, (V209.half3 |(10 * n.1 + 1 : ℝ)| |(6 * n.2 + 1 : ℝ)| : ℂ) *
    (-1 : ℂ) ^ (n.1 + n.2) *
      cexp (2 * π * I * z * (((3 * n.2 ^ 2 + n.2) - (5 * n.1 ^ 2 + n.1) : ℝ) / 2))

/-- The term of the negative half, given `ρ_A^⊥ = h` and `|Q| = e − c` when `Q < 0`. -/
lemma n60f_neg_term (a : ℝ × ℝ) (n : ℤ × ℤ) (z sg : ℂ) (h e c : ℝ)
    (hQ0 : 1 / 60 ≤ |n60f_Q 1 (n60f_pt a n)|) (hh : n60f_rhoP 1 (n60f_pt a n) = h)
    (he : n60f_Q 1 (n60f_pt a n) = c - e) :
    ((if n60f_Q 1 (n60f_pt a n) < 0 then
      n60f_rhoA 1 (n60f_pt a n) + n60f_rhoP 1 (n60f_pt a n) else 0 : ℝ) : ℂ) *
      sg * cexp (2 * π * I * z * |n60f_Q 1 (n60f_pt a n)|) =
    cexp (2 * π * I * z * (-c)) * ((h : ℂ) * sg * cexp (2 * π * I * z * e)) := by
  set r := n60f_pt a n
  split_ifs with hneg
  · have hA : n60f_rhoA 1 r = 0 := by
      by_contra hA; exact absurd (n60f_Q_nonneg_of_rhoA r hA) (not_le.2 hneg)
    rw [hA, zero_add, hh, abs_of_neg hneg, he]
    have : cexp (2 * π * I * z * ((-(c - e) : ℝ) : ℂ)) =
        cexp (2 * π * I * z * (-c)) * cexp (2 * π * I * z * e) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  · have hpos : 0 < n60f_Q 1 r := by
      rcases lt_or_eq_of_le (not_lt.1 hneg) with h' | h'
      · exact h'
      · rw [← h', abs_zero] at hQ0; norm_num at hQ0
    have hP : h = 0 := by
      rw [← hh]; by_contra hP; exact absurd (n60f_Q_nonpos_of_rhoP r hP) (not_le.2 hpos)
    rw [hP]; simp

lemma n60f_half3_half (a b : ℝ) : V209.half3 |a / 2| |b / 2| = V209.half3 |a| |b| := by
  rw [abs_div, abs_div, abs_two, div_eq_mul_inv, div_eq_mul_inv, mul_comm |a|, mul_comm |b|,
    n60f_half3_mul (by norm_num)]

lemma n60f_negpow_neg (m n : ℤ) : ((-1 : ℂ) ^ (-m + n)) = (-1) ^ (m + n) := by
  rw [show -m + n = (m + n) - 2 * m by ring, zpow_sub₀ (by norm_num), zpow_mul]
  simp

/-- **Lemma P74 (iv)** of v95: `Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|} = Q^{−11/60}·P₁(Q)` for
`j = 1` and `Q^{1/60}·P₃(Q)` for `j = 3`.

Scope: `Q = e(z)` for any `z ∈ ℂ` and `Q^s = e(sz)`; `P₁`, `P₃` are the cone sums of v85, v93
from their definitions (`n60f_P1`, `n60f_P3`), and the identity holds term by term (with
`n ↦ −n` for `P₃`), so no convergence is needed (both sides converge for `Im z > 0`).

[formalises: v95 Lemma P74 (iv)] -/
theorem n60_lemmaP74_iv (z : ℂ) :
    n60f_Nminus n60f_a1 z = cexp (2 * π * I * z * (-(11 / 60))) * n60f_P1 z ∧
    n60f_Nminus n60f_a3 z = cexp (2 * π * I * z * (1 / 60)) * n60f_P3 z := by
  constructor
  · rw [n60f_Nminus, n60f_P1, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hr : n60f_pt n60f_a1 n = ((3 / 10 + n.1 : ℝ), (1 / 6 + n.2 : ℝ)) := by
      rw [n60f_a1_eq]; rfl
    refine (n60f_neg_term _ n z _ (V209.half3 |(10 * n.1 + 3 : ℝ)| |(6 * n.2 + 1 : ℝ)|)
      (((3 * n.2 ^ 2 + n.2) - (5 * n.1 ^ 2 + 3 * n.1) : ℝ) / 2) (11 / 60)
      (n60f_Q1_ge n) ?_ ?_).trans ?_
    · rw [n60f_rhoP_eq, hr, n60f_N1_one, n60f_N2_one, ← n60f_half3_half (10 * (n.1 : ℝ) + 3)]
      congr 2 <;> ring
    · rw [n60f_Q_eq, hr]; push_cast; ring
    · push_cast; ring_nf
  · have key : ∀ g : ℤ × ℤ → ℂ, ∑' n, g n = ∑' n : ℤ × ℤ, g (-n.1, n.2) := fun g ↦
      (((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).tsum_eq g).symm
    rw [n60f_Nminus, n60f_P3, key, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hr : n60f_pt n60f_a3 (-n.1, n.2) = ((-1 / 10 - n.1 : ℝ), (1 / 6 + n.2 : ℝ)) := by
      rw [n60f_a3_eq]; simp only [Prod.mk_add_mk, Int.cast_neg]; ring_nf
    refine (n60f_neg_term _ (-n.1, n.2) z _
      (V209.half3 |(10 * n.1 + 1 : ℝ)| |(6 * n.2 + 1 : ℝ)|)
      (((3 * n.2 ^ 2 + n.2) - (5 * n.1 ^ 2 + n.1) : ℝ) / 2) (-(1 / 60))
      (n60f_Q3_ge _) ?_ ?_).trans ?_
    · rw [n60f_rhoP_eq, hr, n60f_N1_one, n60f_N2_one, ← n60f_half3_half (10 * (n.1 : ℝ) + 1),
        ← abs_neg]
      congr 2 <;> ring
    · rw [n60f_Q_eq, hr]; ring
    · rw [n60f_negpow_neg]; push_cast; ring_nf

/-- **Lemma P74 (v)** of v95, except the Laplace equation: the series converge absolutely and
uniformly on `Im τ ≥ v₀ > 0`; `u_j(τ + 1) = e(κ_j)u_j(τ)`, `κ = (11/60, 59/60)`;
`u_j = O(e^{−πv/30})` as `v → ∞`; the coefficients of `e(mu)` are `O(√|m|)`.

Scope: `u_j` are the `K₀`-series `n60f_u1`, `n60f_u3` (equal to `û_a` given `Φ̂ = Φ`, part
(ii)); "locally uniformly" is a summable majorant uniform on `Im τ ≥ v₀`; the decay is for
`v ≥ 1`; `O(√|m|)` is the bound `4√(8|m|) + 2` on the number of terms of frequency `m`, each
with `|w| ≤ 2`. Not formalised: that `u_j` is an eigenfunction of `Δ` with eigenvalue `¼`.

[formalises: v95 Lemma P74 (v, without the eigenvalue equation)] -/
theorem n60_lemmaP74_v :
    (∀ τ : ℂ, 0 < τ.im → Summable (fun n ↦ ‖n60f_term 1 n60f_a1 τ n‖) ∧
      Summable (fun n ↦ ‖n60f_term 1 n60f_a3 τ n‖)) ∧
    (∀ v₀ : ℝ, 0 < v₀ → ∃ M : ℤ × ℤ → ℝ, Summable M ∧ ∀ τ : ℂ, v₀ ≤ τ.im → ∀ n,
      ‖n60f_term 1 n60f_a1 τ n‖ ≤ M n ∧ ‖n60f_term 1 n60f_a3 τ n‖ ≤ M n) ∧
    (∀ τ : ℂ, n60f_u1 (τ + 1) = cexp (2 * π * I * (11 / 60 : ℝ)) * n60f_u1 τ ∧
      n60f_u3 (τ + 1) = cexp (2 * π * I * (59 / 60 : ℝ)) * n60f_u3 τ) ∧
    (∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖n60f_u1 τ‖ ≤ C * Real.exp (-(π / 30) * τ.im) ∧
      ‖n60f_u3 τ‖ ≤ C * Real.exp (-(π / 30) * τ.im)) ∧
    (∀ m : ℝ, (n60f_freqSet 1 n60f_a1 m).Finite ∧
      ((n60f_freqSet 1 n60f_a1 m).ncard : ℝ) ≤ 4 * √(8 * |m|) + 2 ∧
      (n60f_freqSet 1 n60f_a3 m).Finite ∧
      ((n60f_freqSet 1 n60f_a3 m).ncard : ℝ) ≤ 4 * √(8 * |m|) + 2) := by
  have hμ : (0 : ℝ) < 1 / 60 := by norm_num
  refine ⟨fun τ hτ ↦ ⟨n60f_summable hμ n60f_Q1_ge hτ, n60f_summable hμ n60f_Q3_ge hτ⟩,
    fun v₀ hv₀ ↦ ?_, fun τ ↦ ⟨n60f_u_T n60f_Q1_int τ, n60f_u_T n60f_Q3_int τ⟩, ?_,
    fun m ↦ ⟨(n60f_freqSet_card _ m).1, (n60f_freqSet_card _ m).2,
      (n60f_freqSet_card _ m).1, (n60f_freqSet_card _ m).2⟩⟩
  · obtain ⟨M1, hM1, h1⟩ := n60f_majorant hμ n60f_Q1_ge hv₀
    obtain ⟨M3, hM3, h3⟩ := n60f_majorant hμ n60f_Q3_ge hv₀
    refine ⟨fun n ↦ M1 n + M3 n, hM1.add hM3, fun τ hτ n ↦ ⟨?_, ?_⟩⟩
    · have := h3 τ hτ n; have := norm_nonneg (n60f_term 1 n60f_a3 τ n)
      linarith [h1 τ hτ n]
    · have := h1 τ hτ n; have := norm_nonneg (n60f_term 1 n60f_a1 τ n)
      linarith [h3 τ hτ n]
  · obtain ⟨C1, hC1⟩ := n60f_decay hμ n60f_Q1_ge
    obtain ⟨C3, hC3⟩ := n60f_decay hμ n60f_Q3_ge
    have e : -(2 * π * (1 / 60 : ℝ)) = -(π / 30) := by ring
    refine ⟨max C1 C3, fun τ hτ ↦ ⟨?_, ?_⟩⟩
    · refine (hC1 τ hτ).trans ?_
      rw [e]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · refine (hC3 τ hτ).trans ?_
      rw [e]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Lemma P74** of v95, parts (i), (ii), (iv), and (v) without the eigenvalue equation.

Scope: as in `n60_lemmaP74_i`, `n60_lemmaP74_ii`, `n60_lemmaP74_iv`, `n60_lemmaP74_v`; part
(iii) (the positive halves via Bailey's lemma, literature) and the eigenvalue `¼` in (v) are not
formalised.

[formalises: v95 Lemma P74 (i, ii, iv and v without the eigenvalue equation)] -/
theorem n60_lemmaP74 :
    type_of% n60_lemmaP74_i ∧ type_of% n60_lemmaP74_ii ∧ (∀ z, type_of% (n60_lemmaP74_iv z)) ∧
      type_of% n60_lemmaP74_v :=
  ⟨n60_lemmaP74_i, n60_lemmaP74_ii, n60_lemmaP74_iv, n60_lemmaP74_v⟩

end MockTheta.N60

end
