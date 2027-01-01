module

public import MockTheta.LemmaP237c
import Mathlib.Tactic

/-!
# v204 Lemma P225: the components `u_{α,β}` of the second family

For `p = 2k + 2`, `p′ = 2k + 1`, `A = diag(2p, −2p′)`, `b = (1/(4p), 1/(4p′))` and the pairs
`a = (α/(2p), β/(2p′))` with `α` even in `[0, 2k]` and `β` odd in `[1, 2k − 1]`: the weights
`ρ_A`, `ρ_A^⊥` of the lattice points `r = a + (n, ν)` as conditions on `X = 2pn + α`,
`Y = 2p′ν + β`, the absence of edge points, `Q(r) ≠ 0`, `e(B(r, b)) = (−1)^{n+ν}e(B(a, b))`;
`u_{α,β} = e(−B(a, b))·Φ_{a,b}` as the signed `K₀`-series, `Q(r) ∈ Q(a) + 2ℤ` and the two halves as
cone sums; the hypotheses of the criterion for `Φ̂ = Φ` and `Φ̂ = Φ` itself. Everything is a
specialisation of the general class computations of v209 Lemma P237 (`MockTheta.LemmaP237e`,
`MockTheta.LemmaP237c`) to the even classes of v204.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section
namespace MockTheta.N64
open MockTheta.ZwegersS MockTheta.V209

variable {k : ℕ}

/-- `X = 2pn + α` for the lattice point `r = a + n`, `a = (α/(2p), β/(2p′))`. -/
def n64_X (k : ℕ) (α : ℤ) (n : ℤ × ℤ) : ℤ := (4 * k + 4) * n.1 + α

/-- `Y = 2p′ν + β` for the lattice point `r = a + n`, `n = (n, ν)`. -/
def n64_Y (k : ℕ) (β : ℤ) (n : ℤ × ℤ) : ℤ := (4 * k + 2) * n.2 + β

/-- `e = (Q(r) − Q(a))/2 = (n(pn + α) − ν(p′ν + β))/2`, an integer for `α` even, `β` odd. -/
def n64_E (k : ℕ) (α β : ℤ) (n : ℤ × ℤ) : ℤ :=
  (n.1 * ((2 * k + 2) * n.1 + α) - n.2 * ((2 * k + 1) * n.2 + β)) / 2

/-- The positive cone sum `𝒩⁺_{(α,β)}(Q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν}·Q^e` (v196, v204), with `Q^e`
an integer power (`Q ≠ 0`). -/
def n64_Nplus (k : ℕ) (α β : ℤ) (Q : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, if (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n| then
    (-1 : ℂ) ^ (n.1 + n.2) * Q ^ n64_E k α β n else 0

/-- The negative cone sum `𝒩⁻_{(α,β)}(Q) = Σ_{|X| < |Y|} (−1)^{n+ν}·Q^{−e}`. -/
def n64_Nminus (k : ℕ) (α β : ℤ) (Q : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, if |n64_X k α n| < |n64_Y k β n| then
    (-1 : ℂ) ^ (n.1 + n.2) * Q ^ (-n64_E k α β n) else 0

/-- `Q(a) = α²/(4p) − β²/(4p′)`. -/
def n64_Qa (k : ℕ) (α β : ℤ) : ℝ :=
  (α : ℝ) ^ 2 / (4 * (2 * k + 2)) - (β : ℝ) ^ 2 / (4 * (2 * k + 1))

/-- The matrix `γ_M = [M, M − 1; M + 1, M]`, `M = 4k + 3`, acting on `ℝ²`. -/
def n64_gM (k : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((4 * k + 3) * x.1 + (4 * k + 2) * x.2, (4 * k + 4) * x.1 + (4 * k + 3) * x.2)

/-! ### The coordinates `X`, `Y` -/

lemma n64_pt_fst (α β : ℤ) (n : ℤ × ℤ) :
    (pt (ev k α β) n).1 = (n64_X k α n : ℝ) / (4 * k + 4) := by
  simp only [pt, ev, n64_X, N1_eq, Prod.fst_add]; push_cast; field_simp; ring

lemma n64_pt_snd (α β : ℤ) (n : ℤ × ℤ) :
    (pt (ev k α β) n).2 = (n64_Y k β n : ℝ) / (4 * k + 2) := by
  simp only [pt, ev, n64_Y, N2_eq, Prod.snd_add]; push_cast; field_simp; ring

lemma n64_Xr (α β : ℤ) (n : ℤ × ℤ) : Xr k (pt (ev k α β) n) = 2 * (n64_X k α n : ℝ) := by
  rw [ev_eq_od, pt_od, Xr_od, n64_X]; push_cast; ring

lemma n64_Yr (α β : ℤ) (n : ℤ × ℤ) : Yr k (pt (ev k α β) n) = 2 * (n64_Y k β n : ℝ) := by
  rw [ev_eq_od, pt_od, Yr_od, n64_Y]; push_cast; ring

lemma n64_QQ (α β : ℤ) (n : ℤ × ℤ) :
    QQ k (pt (ev k α β) n) = ((2 * k + 1) * (n64_X k α n : ℝ) ^ 2 -
      (2 * k + 2) * (n64_Y k β n : ℝ) ^ 2) / (4 * (2 * k + 2) * (2 * k + 1)) := by
  simp only [Qf]
  rw [n64_pt_fst, n64_pt_snd, N1_eq, N2_eq]
  field_simp; ring

lemma n64_Y_odd {β : ℤ} (hβ : Odd β) (n : ℤ × ℤ) : Odd (n64_Y k β n) := by
  rw [n64_Y]; exact (even_iff_two_dvd.2 ⟨(2 * k + 1) * n.2, by ring⟩).add_odd hβ

lemma n64_X_even {α : ℤ} (hα : Even α) (n : ℤ × ℤ) : Even (n64_X k α n) := by
  rw [n64_X]; exact (even_iff_two_dvd.2 ⟨(2 * k + 2) * n.1, by ring⟩).add hα

lemma n64_absX_ne_absY {α β : ℤ} (hα : Even α) (hβ : Odd β) (n : ℤ × ℤ) :
    |n64_X k α n| ≠ |n64_Y k β n| := by
  intro h
  have h1 : Even |n64_X k α n| := (even_abs).2 (n64_X_even hα n)
  have h2 : Odd |n64_Y k β n| := (odd_abs).2 (n64_Y_odd hβ n)
  rw [h] at h1
  exact (Int.not_even_iff_odd.2 h2) h1

lemma n64_no_edge {α β : ℤ} (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k + 1) (n : ℤ × ℤ) :
    (2 * k + 1) * |n64_X k α n| ≠ (2 * k + 2) * |n64_Y k β n| := by
  intro h
  apply even_no_tie (k := k) α β hβ h0 h1 n
  rw [n64_Xr, n64_Yr, abs_mul, abs_mul, abs_two, ← Int.cast_abs, ← Int.cast_abs]
  have h' : ((2 * k + 1) * |n64_X k α n| : ℤ) = (2 * k + 2) * |n64_Y k β n| := h
  have h'' : ((2 * k + 1 : ℝ) * (|n64_X k α n| : ℤ)) = (2 * k + 2) * (|n64_Y k β n| : ℤ) := by
    exact_mod_cast h'
  linear_combination -2 * h''

/-- `w(r) ≠ 0` only at `r ≠ 0`: the pairs are away from `0`. -/
lemma n64_not_dvd {α β : ℤ} (hβ : Odd β) :
    ¬ ((8 * k + 8 : ℤ) ∣ 2 * α ∧ (8 * k + 4 : ℤ) ∣ 2 * β) := by
  rintro ⟨-, ⟨c, hc⟩⟩
  obtain ⟨b, rfl⟩ := hβ
  have : 2 * (2 * b + 1) = 4 * ((2 * k + 1) * c) := by rw [hc]; ring
  omega

lemma n64_QQ_ne {α β : ℤ} (hβ : Odd β) (n : ℤ × ℤ) : QQ k (pt (ev k α β) n) ≠ 0 := by
  rw [ev_eq_od]; exact QQ_ne_cls _ _ (n64_not_dvd hβ) n

lemma n64_pt_ne {α β : ℤ} (hβ : Odd β) (n : ℤ × ℤ) : pt (ev k α β) n ≠ 0 := by
  intro h
  apply n64_QQ_ne (k := k) hβ n
  rw [h]; simp [Qf]

/-! ### The weights -/

lemma half3_of_ne {a b : ℝ} (h : a ≠ b) : half3 a b = if a < b then 1 else 0 := by
  unfold half3; split_ifs <;> simp_all

lemma n64_rhoA {α β : ℤ} (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k + 1) (n : ℤ × ℤ) :
    rhoA k (pt (ev k α β) n) =
      if (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n| then 1 else 0 := by
  rw [rhoA_eq, half3_of_ne (even_no_tie α β hβ h0 h1 n), n64_Xr, n64_Yr]
  congr 1
  apply propext
  rw [abs_mul, abs_mul, abs_two, ← Int.cast_abs, ← Int.cast_abs]
  constructor
  · intro h
    have : ((2 * k + 2) * |n64_Y k β n| : ℤ) < (2 * k + 1) * |n64_X k α n| := by
      have h' : ((2 * k + 2 : ℝ) * (|n64_Y k β n| : ℤ)) < (2 * k + 1) * (|n64_X k α n| : ℤ) := by
        linarith
      exact_mod_cast h'
    exact this
  · intro h
    have h' : ((2 * k + 2 : ℝ) * (|n64_Y k β n| : ℤ)) < (2 * k + 1) * (|n64_X k α n| : ℤ) := by
      exact_mod_cast h
    linarith

lemma n64_rhoP {α β : ℤ} (hα : Even α) (hβ : Odd β) (n : ℤ × ℤ) :
    rhoP k (pt (ev k α β) n) = if |n64_X k α n| < |n64_Y k β n| then 1 else 0 := by
  have hne : |Xr k (pt (ev k α β) n)| ≠ |Yr k (pt (ev k α β) n)| := by
    intro h
    have := even_tie_parity α β n h
    exact (Int.not_even_iff_odd.2 (hα.sub_odd hβ)) this
  rw [rhoP_eq, half3_of_ne hne, n64_Xr, n64_Yr]
  congr 1
  apply propext
  rw [abs_mul, abs_mul, abs_two, ← Int.cast_abs, ← Int.cast_abs]
  constructor
  · intro h
    have h' : ((|n64_X k α n| : ℤ) : ℝ) < (|n64_Y k β n| : ℤ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : ((|n64_X k α n| : ℤ) : ℝ) < (|n64_Y k β n| : ℤ) := by exact_mod_cast h
    linarith

/-- The cone `p′|X| > p|Y|` lies in `|X| > |Y|`. -/
lemma n64_cone_absX {α β : ℤ} {n : ℤ × ℤ}
    (h : (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n|) :
    |n64_Y k β n| < |n64_X k α n| := by
  have := abs_nonneg (n64_Y k β n)
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  nlinarith

/-- On the cone `p′|X| > p|Y|`: `Q(r) > 0`. -/
lemma n64_QQ_pos {α β : ℤ} {n : ℤ × ℤ}
    (h : (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n|) :
    0 < QQ k (pt (ev k α β) n) := by
  rw [n64_QQ]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h' : ((2 * k + 2 : ℝ) * (|n64_Y k β n| : ℤ)) < (2 * k + 1) * (|n64_X k α n| : ℤ) := by
    exact_mod_cast h
  push_cast at h'
  have hy := abs_nonneg (n64_Y k β n : ℝ)
  have e1 : (n64_X k α n : ℝ) ^ 2 = |(n64_X k α n : ℝ)| ^ 2 := (sq_abs _).symm
  have e2 : (n64_Y k β n : ℝ) ^ 2 = |(n64_Y k β n : ℝ)| ^ 2 := (sq_abs _).symm
  apply div_pos _ (by positivity)
  rw [e1, e2]
  have hs := mul_self_lt_mul_self (by positivity) h'
  nlinarith

/-- On `|X| < |Y|`: `Q(r) < 0`. -/
lemma n64_QQ_neg {α β : ℤ} {n : ℤ × ℤ} (h : |n64_X k α n| < |n64_Y k β n|) :
    QQ k (pt (ev k α β) n) < 0 := by
  rw [n64_QQ]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h' : ((|n64_X k α n| : ℤ) : ℝ) < (|n64_Y k β n| : ℤ) := by exact_mod_cast h
  push_cast at h'
  have hx := abs_nonneg (n64_X k α n : ℝ)
  have e1 : (n64_X k α n : ℝ) ^ 2 = |(n64_X k α n : ℝ)| ^ 2 := (sq_abs _).symm
  have e2 : (n64_Y k β n : ℝ) ^ 2 = |(n64_Y k β n : ℝ)| ^ 2 := (sq_abs _).symm
  apply div_neg_of_neg_of_pos _ (by positivity)
  rw [e1, e2]
  have hs := mul_self_lt_mul_self hx h'
  nlinarith

/-! ### `Q(r) ∈ Q(a) + 2ℤ` -/

lemma n64_two_E {α β : ℤ} (hα : Even α) (hβ : Odd β) (n : ℤ × ℤ) :
    2 * n64_E k α β n = n.1 * ((2 * k + 2) * n.1 + α) - n.2 * ((2 * k + 1) * n.2 + β) := by
  rw [n64_E]
  refine Int.mul_ediv_cancel' ?_
  obtain ⟨a, rfl⟩ := hα
  obtain ⟨b, rfl⟩ := hβ
  rcases Int.even_or_odd n.2 with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨n.1 * ((k + 1) * n.1 + a) - c * ((2 * k + 1) * n.2 + (2 * b + 1)), by rw [hc]; ring⟩
  · exact ⟨n.1 * ((k + 1) * n.1 + a) - n.2 * ((2 * k + 1) * c + k + 1 + b), by rw [hc]; ring⟩

lemma n64_QQ_E {α β : ℤ} (hα : Even α) (hβ : Odd β) (n : ℤ × ℤ) :
    QQ k (pt (ev k α β) n) =
      n64_Qa k α β + 2 * n64_E k α β n := by
  have h := n64_two_E (k := k) hα hβ n
  have h' : (2 * (n64_E k α β n : ℝ)) =
      n.1 * ((2 * k + 2) * n.1 + α) - n.2 * ((2 * k + 1) * n.2 + β) := by exact_mod_cast h
  rw [n64_QQ, n64_X, n64_Y, n64_Qa, h']
  push_cast
  field_simp
  ring

lemma n64_E_eq {α β : ℤ} (hα : Even α) (hβ : Odd β) (n : ℤ × ℤ) :
    8 * (2 * k + 2) * (2 * k + 1) * n64_E k α β n = (2 * k + 1) * n64_X k α n ^ 2 -
      (2 * k + 2) * n64_Y k β n ^ 2 - (2 * k + 1) * α ^ 2 + (2 * k + 2) * β ^ 2 := by
  have h := n64_two_E (k := k) hα hβ n
  rw [n64_X, n64_Y]
  linear_combination (4 * (2 * (k : ℤ) + 2) * (2 * k + 1)) * h

/-! ### The character `e(B(r, b))` and the `K₀`-series -/

lemma n64_eB (α β : ℤ) (n : ℤ × ℤ) :
    cexp (2 * π * I * BB k (pt (ev k α β) n) (b0 k)) =
      (-1) ^ (n.1 + n.2) * cexp (2 * π * I * BB k (ev k α β) (b0 k)) := by
  have hB : BB k (pt (ev k α β) n) (b0 k) = BB k (ev k α β) (b0 k) + ((n.1 - n.2 : ℤ) : ℝ) / 2 := by
    rw [pt, Bf_add_left', BB_b0_int]
  have hm : ((-1 : ℂ) ^ (n.1 + n.2) = (-1) ^ (n.1 - n.2)) := by
    rw [show n.1 + n.2 = (n.1 - n.2) + 2 * n.2 by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  rw [hB, hm, ← cexp_pi_int, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n64_Phi {α β : ℤ} (hβ : Odd β) (τ : ℂ) :
    cexp (-(2 * π * I * BB k (ev k α β) (b0 k))) * Phi k (ev k α β) (b0 k) τ =
      Uk k (ev k α β) τ := by
  rw [Phi, Uk, ← mul_assoc, mul_comm (cexp _), mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [wt_eq _ (n64_pt_ne hβ n), n64_eB]
  have h1 : cexp (-(2 * π * I * BB k (ev k α β) (b0 k))) *
      cexp (2 * π * I * BB k (ev k α β) (b0 k)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [show (2 * π * I * (τ.re : ℂ) * (QQ k (pt (ev k α β) n) : ℂ)) =
    2 * π * I * QQ k (pt (ev k α β) n) * τ.re by ring]
  linear_combination ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) *
    cexp (2 * π * I * QQ k (pt (ev k α β) n) * τ.re) * (-1) ^ (n.1 + n.2) *
      (K0 (2 * π * |QQ k (pt (ev k α β) n)| * τ.im) : ℂ) * h1

/-! ### The two halves -/

lemma n64_cexp_E (x : ℂ) (E : ℤ) (τ : ℂ) :
    cexp (2 * π * I * (x + 2 * E) * τ) = cexp (2 * π * I * x * τ) * (cexp (2 * π * I * τ) ^ 2) ^ E
      := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n64_QQ_E_c {α β : ℤ} (hα : Even α) (hβ : Odd β) (n : ℤ × ℤ) :
    (QQ k (pt (ev k α β) n) : ℂ) = (n64_Qa k α β : ℂ) + 2 * (n64_E k α β n : ℂ) := by
  rw [n64_QQ_E hα hβ n]; push_cast; ring

/-- The positive half: `Σ_{Q(r)>0} w(r)(−1)^{n+ν}q^{Q(r)} = q^{Q(a)}·𝒩⁺(q²)`, `q^x = e(xτ)`. -/
lemma n64_pos_half {α β : ℤ} (hα : Even α) (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k + 1)
    (τ : ℂ) :
    ∑' n : ℤ × ℤ, (if 0 < QQ k (pt (ev k α β) n) then
      ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2) *
        cexp (2 * π * I * QQ k (pt (ev k α β) n) * τ) else 0) =
      cexp (2 * π * I * n64_Qa k α β * τ) * n64_Nplus k α β (cexp (2 * π * I * τ) ^ 2) := by
  rw [n64_Nplus, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [n64_rhoA hβ h0 h1, n64_rhoP hα hβ]
  by_cases hc : (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n|
  · have hn : ¬ |n64_X k α n| < |n64_Y k β n| := not_lt.2 (n64_cone_absX hc).le
    rw [ite_eq_left (n64_QQ_pos hc), ite_eq_left hc, ite_eq_left hc, ite_eq_right hn,
      n64_QQ_E_c hα hβ, n64_cexp_E]
    push_cast; ring
  · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    split_ifs with hq hp
    · exact absurd hq (not_lt.2 (n64_QQ_neg hp).le)
    · push_cast; ring
    · rfl

/-- The negative half: `Σ_{Q(r)<0} w(r)(−1)^{n+ν}𝔔^{|Q(r)|} = 𝔔^{−Q(a)}·𝒩⁻(𝔔²)`, `𝔔^x = e(xσ)`. -/
lemma n64_neg_half {α β : ℤ} (hα : Even α) (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k + 1)
    (σ : ℂ) :
    ∑' n : ℤ × ℤ, (if QQ k (pt (ev k α β) n) < 0 then
      ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2) *
        cexp (2 * π * I * |QQ k (pt (ev k α β) n)| * σ) else 0) =
      cexp (-(2 * π * I * n64_Qa k α β * σ)) * n64_Nminus k α β (cexp (2 * π * I * σ) ^ 2) := by
  rw [n64_Nminus, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [n64_rhoA hβ h0 h1, n64_rhoP hα hβ]
  by_cases hc : |n64_X k α n| < |n64_Y k β n|
  · have hq := n64_QQ_neg (k := k) hc
    have hn : ¬ (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n| :=
      fun h ↦ absurd (n64_cone_absX h) (not_lt.2 hc.le)
    rw [ite_eq_left hq, ite_eq_left hc, ite_eq_left hc, ite_eq_right hn, abs_of_neg hq]
    have e : ((-QQ k (pt (ev k α β) n) : ℝ) : ℂ) =
        (-n64_Qa k α β : ℂ) + 2 * ((-n64_E k α β n : ℤ) : ℂ) := by
      rw [ofReal_neg, n64_QQ_E_c hα hβ]; push_cast; ring
    rw [e, n64_cexp_E]
    push_cast; ring_nf
  · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    split_ifs with hq hp
    · exact absurd hq (not_lt.2 (n64_QQ_pos hp).le)
    · push_cast; ring
    · rfl

/-- The terms of both halves are absolutely summable for `Im τ > 0`. -/
lemma n64_summable_half {x : ℝ × ℝ} {v : ℝ} (hv : 0 < v) :
    Summable fun n : ℤ × ℤ ↦
      (rhoA k (pt x n) + rhoP k (pt x n)) * Real.exp (-(2 * π * |QQ k (pt x n)| * v)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (w_nonneg _) (Real.exp_pos _).le)
    (fun n ↦ ?_) ((summable_gauss2 (δ := v / 4) (by positivity) one_ne_zero one_ne_zero
      x.1 x.2).mul_left 2)
  by_cases hw : rhoA k (pt x n) + rhoP k (pt x n) = 0
  · rw [hw, zero_mul]; positivity
  have hQ := QQ_ge_of_w (pt x n) hw
  rw [pt_sq] at hQ
  refine mul_le_mul (w_le_two _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
  have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π * v)
  nlinarith [Real.pi_pos]

lemma n64_norm_term (x : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) (y : ℝ) :
    ‖((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) *
      cexp (2 * π * I * y * τ)‖ = (rhoA k (pt x n) + rhoP k (pt x n)) *
        Real.exp (-(2 * π * y * τ.im)) := by
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (w_nonneg _), Complex.norm_exp]
  congr 2
  simp [Complex.mul_im, Complex.mul_re]

/-! ### Lemma P225 (iii): the hypotheses of the criterion -/

lemma n64_gM_ev (α β : ℤ) : n64_gM k (ev k α β) =
    star' (ev k α β) + ((((α + β : ℤ)) : ℝ), (((α + β : ℤ)) : ℝ)) := by
  simp only [n64_gM, ev, star', N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma n64_gM_star (α β : ℤ) : n64_gM k (star' (ev k α β)) =
    ev k α β + ((((β - α : ℤ)) : ℝ), (((β - α : ℤ)) : ℝ)) := by
  simp only [n64_gM, ev, star', N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma n64_gM_b0 : n64_gM k (b0 k) = star' (b0 k) + ((((1 : ℤ)) : ℝ), (((1 : ℤ)) : ℝ)) := by
  simp only [n64_gM, b0, star', N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma n64_gM_star_b0 : n64_gM k (star' (b0 k)) = b0 k + ((((0 : ℤ)) : ℝ), (((0 : ℤ)) : ℝ)) := by
  simp only [n64_gM, b0, star', N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma n64_B11 (α β : ℤ) : BB k (ev k α β) (1, 1) = ((α - β : ℤ) : ℝ) ∧
    BB k (star' (ev k α β)) (1, 1) = ((-α - β : ℤ) : ℝ) := by
  constructor <;>
  · simp only [Bf, ev, star', N1_eq, N2_eq]; push_cast
    field_simp

lemma n64_ev_ne {α β : ℤ} (hβ : Odd β) : ev k α β ≠ 0 := by
  have := n64_pt_ne (k := k) (α := α) hβ (0, 0)
  simpa [pt, Prod.mk_zero_zero] using this

/-- `a₁ ± a₂ ∉ ℤ` for `α` in `[0, 2k]` and `β` odd in `[1, 2k − 1]`. -/
lemma n64_ev_sum_ne {α β : ℤ} (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k) (hβ1 : 1 ≤ β)
    (hβ2 : β ≤ 2 * k - 1) (s : ℤ) (hs : s = 1 ∨ s = -1) (z : ℤ) :
    (ev k α β).1 + s * (ev k α β).2 ≠ z := by
  intro h
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hI : (2 * k + 1) * α + s * ((2 * k + 2) * β) = z * (4 * (k + 1) * (2 * k + 1)) := by
    have h' : ((2 * k + 1 : ℤ) * α + s * ((2 * k + 2) * β) : ℤ) =
        ((z * (4 * (k + 1) * (2 * k + 1)) : ℤ) : ℝ) := by
      simp only [ev, N1_eq, N2_eq] at h
      push_cast
      field_simp at h
      linear_combination h / 2
    exact_mod_cast h'
  have hz : z = 0 := by
    rcases hs with rfl | rfl
    · have : 0 < (2 * k + 1) * α + 1 * ((2 * k + 2) * β) := by nlinarith
      have : (2 * k + 1) * α + 1 * ((2 * k + 2) * β) < 4 * (k + 1) * (2 * k + 1) := by nlinarith
      rcases lt_trichotomy z 0 with hz | hz | hz
      · nlinarith
      · exact hz
      · nlinarith
    · have : -(4 * (k + 1) * (2 * k + 1)) < (2 * k + 1) * α + -1 * ((2 * k + 2) * β) := by
        nlinarith
      have : (2 * k + 1) * α + -1 * ((2 * k + 2) * β) < 4 * (k + 1) * (2 * k + 1) := by nlinarith
      rcases lt_trichotomy z 0 with hz | hz | hz
      · nlinarith
      · exact hz
      · nlinarith
  rw [hz, zero_mul] at hI
  have hcop : IsCoprime (2 * (k : ℤ) + 2) (2 * k + 1) := ⟨1, -1, by ring⟩
  have hd : (2 * (k : ℤ) + 2) ∣ α :=
    hcop.dvd_of_dvd_mul_left ⟨-(s * β), by linear_combination hI⟩
  obtain ⟨c, hc⟩ := hd
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hc, hc0, mul_zero, mul_zero, zero_add] at hI
  have : β = 0 := by
    rcases hs with rfl | rfl
    · nlinarith
    · nlinarith
  rw [this] at hβ
  exact absurd hβ (by decide)

lemma n64_Phihat {α β : ℤ} (hβ : Odd β) {τ : ℂ} (hτ : 0 < τ.im) :
    Ph (hypPath k) (ev k α β) (b0 k) τ = Phi k (ev k α β) (b0 k) τ := by
  refine Phihat_eq_Phi hτ _ _ (crit_ev α β hβ _ ⟨(-1, 1), sig_b0, -(α + β), ?_⟩) ?_
  · simp only [Bf, ev, N1_eq, N2_eq]; push_cast
    field_simp [(N1_pos k).ne', (N2_pos k).ne']; ring
  · rw [star_ev]
    exact crit_ev (-α) β hβ _ ⟨(0, 0), sig_star_b0, BB_zero' _⟩

lemma n64_perp : BB k (hypc k (Th k)) (1, -1) = 0 ∧ BB k (hypc k (-Th k)) (1, 1) = 0 ∧
    QQ k (1, -1) = 1 ∧ QQ k (1, 1) = 1 := by
  have h1 := sqp k
  have h2 := sqp' k
  have p1 := sqp_pos k
  have p2 := sqp'_pos k
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Bf, hypc, sinh_Th, cosh_Th, N1_eq, N2_eq]
    generalize √(2 * k + 2 : ℝ) = a at *
    generalize √(2 * k + 1 : ℝ) = b at *
    field_simp
    linear_combination (4 * (k : ℝ) + 4) * h2 - (4 * k + 2) * h1
  · simp only [Bf, hypc, Real.sinh_neg, Real.cosh_neg, sinh_Th, cosh_Th, N1_eq, N2_eq]
    generalize √(2 * k + 2 : ℝ) = a at *
    generalize √(2 * k + 1 : ℝ) = b at *
    field_simp
    linear_combination -(4 * (k : ℝ) + 4) * h2 + (4 * k + 2) * h1
  · simp only [Qf, N1_eq, N2_eq]; ring
  · simp only [Qf, N1_eq, N2_eq]; ring

/-! ### Lemma P225 -/

/-- **Lemma P225** (v204): for the pairs `a = (α/(2p), β/(2p′))`, `α` even in `[0, 2k]`, `β` odd in
`[1, 2k − 1]`, `b = (1/(4p), 1/(4p′))`, `r = a + (n, ν)`, `X = 2pn + α`, `Y = 2p′ν + β`:
(i) `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)` (`B(c(±T), c^⊥) = 0`, `Q(c^⊥) = 1`);
`ρ_A(r) = [p′|X| > p|Y|]`, `ρ_A^⊥(r) = [|X| < |Y|]`, no edge points,
`Q(r) = (p′X² − pY²)/(4pp′) ≠ 0`, `e(B(r, b)) = (−1)^{n+ν}e(B(a, b))`;
(ii) `u_{α,β} = e(−B(a, b))Φ_{a,b}` is the signed `K₀`-series, `Q(r) = Q(a) + 2e` with
`8pp′e = p′X² − pY² − p′α² + pβ²`, absolute convergence, and the two halves are `q^{Q(a)}𝒩⁺(q²)`
and `𝔔^{−Q(a)}𝒩⁻(𝔔²)`; (iii) the hypotheses of the criterion and `Φ̂ = Φ`.

Scope: `k ∈ ℕ` (`k ≥ 1` follows from `1 ≤ β ≤ 2k − 1`); `Φ = V209.Phi` is the `K₀`-series of
Zwegers' function with `w = ρ_A + ρ_A^⊥`, `ρ_A` from `c₁ = c(T)`, `c₂ = c(−T)` on the hyperbola
`hypPath k` and `ρ_A^⊥` from `(1, −1)`, `(1, 1)`; `Φ̂ = Ph (hypPath k)`, `K₀` by its integral. The
halves are stated for every `τ`, `σ` with `q^x = e(xτ)`, `𝔔^x = e(xσ)` and `𝒩^±` with integer
powers (`n64_Nplus`, `n64_Nminus`); the terms `w(r)(−1)^{n+ν}e(|Q(r)|τ)` of both are summable
for `Im τ > 0`. In (iii) `Φ̂ = Φ` is proved (`Phihat_eq_Phi`), not taken from the paper's
criterion. Nothing is left out.
[formalises: v204 Lemma P225] -/
theorem n64_lemmaP225 {α β : ℤ} (hα : Even α) (hβ : Odd β) (h0 : 0 ≤ α) (h1 : α ≤ 2 * k)
    (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * k - 1) :
    (BB k (hypc k (Th k)) (1, -1) = 0 ∧ BB k (hypc k (-Th k)) (1, 1) = 0 ∧
      QQ k (1, -1) = 1 ∧ QQ k (1, 1) = 1) ∧
    (∀ n : ℤ × ℤ,
      rhoA k (pt (ev k α β) n) =
        (if (2 * k + 2) * |n64_Y k β n| < (2 * k + 1) * |n64_X k α n| then 1 else 0) ∧
      rhoP k (pt (ev k α β) n) = (if |n64_X k α n| < |n64_Y k β n| then 1 else 0) ∧
      (2 * k + 1) * |n64_X k α n| ≠ (2 * k + 2) * |n64_Y k β n| ∧
      |n64_X k α n| ≠ |n64_Y k β n| ∧
      QQ k (pt (ev k α β) n) = ((2 * k + 1) * (n64_X k α n : ℝ) ^ 2 -
        (2 * k + 2) * (n64_Y k β n : ℝ) ^ 2) / (4 * (2 * k + 2) * (2 * k + 1)) ∧
      QQ k (pt (ev k α β) n) ≠ 0 ∧
      cexp (2 * π * I * BB k (pt (ev k α β) n) (b0 k)) =
        (-1) ^ (n.1 + n.2) * cexp (2 * π * I * BB k (ev k α β) (b0 k))) ∧
    (∀ τ : ℂ, cexp (-(2 * π * I * BB k (ev k α β) (b0 k))) * Phi k (ev k α β) (b0 k) τ =
      (√τ.im : ℂ) * ∑' n : ℤ × ℤ,
        ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) *
          (K0 (2 * π * |QQ k (pt (ev k α β) n)| * τ.im) : ℂ) *
            cexp (2 * π * I * QQ k (pt (ev k α β) n) * τ.re)) ∧
    (∀ n : ℤ × ℤ, QQ k (pt (ev k α β) n) = n64_Qa k α β + 2 * n64_E k α β n ∧
      8 * (2 * k + 2) * (2 * k + 1) * n64_E k α β n = (2 * k + 1) * n64_X k α n ^ 2 -
        (2 * k + 2) * n64_Y k β n ^ 2 - (2 * k + 1) * α ^ 2 + (2 * k + 2) * β ^ 2) ∧
    (∀ τ : ℂ, 0 < τ.im → Summable fun n ↦ ‖uTerm k (ev k α β) τ n‖) ∧
    (∀ τ : ℂ, ∑' n : ℤ × ℤ, (if 0 < QQ k (pt (ev k α β) n) then
      ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2) *
        cexp (2 * π * I * QQ k (pt (ev k α β) n) * τ) else 0) =
      cexp (2 * π * I * n64_Qa k α β * τ) * n64_Nplus k α β (cexp (2 * π * I * τ) ^ 2)) ∧
    (∀ σ : ℂ, ∑' n : ℤ × ℤ, (if QQ k (pt (ev k α β) n) < 0 then
      ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2) *
        cexp (2 * π * I * |QQ k (pt (ev k α β) n)| * σ) else 0) =
      cexp (-(2 * π * I * n64_Qa k α β * σ)) * n64_Nminus k α β (cexp (2 * π * I * σ) ^ 2)) ∧
    (∀ τ : ℂ, 0 < τ.im → Summable fun n : ℤ × ℤ ↦
      ‖((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2) *
        cexp (2 * π * I * |QQ k (pt (ev k α β) n)| * τ)‖) ∧
    (∃ m : ℤ × ℤ, n64_gM k (ev k α β) = star' (ev k α β) + ((m.1 : ℝ), (m.2 : ℝ))) ∧
    (∃ m : ℤ × ℤ, n64_gM k (star' (ev k α β)) = ev k α β + ((m.1 : ℝ), (m.2 : ℝ))) ∧
    (∃ m : ℤ × ℤ, n64_gM k (b0 k) = star' (b0 k) + ((m.1 : ℝ), (m.2 : ℝ))) ∧
    (∃ m : ℤ × ℤ, n64_gM k (star' (b0 k)) = b0 k + ((m.1 : ℝ), (m.2 : ℝ))) ∧
    (∃ z : ℤ, BB k (ev k α β) (1, 1) = z) ∧ (∃ z : ℤ, BB k (star' (ev k α β)) (1, 1) = z) ∧
    ev k α β ≠ 0 ∧
    (∀ z : ℤ, (ev k α β).1 + (ev k α β).2 ≠ z ∧ (ev k α β).1 - (ev k α β).2 ≠ z) ∧
    (∀ τ : ℂ, 0 < τ.im → Ph (hypPath k) (ev k α β) (b0 k) τ = Phi k (ev k α β) (b0 k) τ) := by
  have h1' : α ≤ 2 * k + 1 := by linarith
  refine ⟨n64_perp, fun n ↦ ⟨n64_rhoA hβ h0 h1' n, n64_rhoP hα hβ n, n64_no_edge hβ h0 h1' n,
    n64_absX_ne_absY hα hβ n, n64_QQ α β n, n64_QQ_ne hβ n, n64_eB α β n⟩,
    fun τ ↦ (n64_Phi hβ τ).trans rfl, fun n ↦ ⟨n64_QQ_E hα hβ n, n64_E_eq hα hβ n⟩,
    fun τ hτ ↦ ?_, n64_pos_half hα hβ h0 h1', n64_neg_half hα hβ h0 h1', fun τ hτ ↦ ?_,
    ⟨(α + β, α + β), n64_gM_ev α β⟩, ⟨(β - α, β - α), n64_gM_star α β⟩,
    ⟨(1, 1), n64_gM_b0⟩, ⟨(0, 0), n64_gM_star_b0⟩,
    ⟨_, (n64_B11 α β).1⟩, ⟨_, (n64_B11 α β).2⟩, n64_ev_ne hβ,
    fun z ↦ ⟨?_, ?_⟩, fun τ hτ ↦ n64_Phihat hβ hτ⟩
  · simp only [norm_uTerm]
    rw [ev_eq_od]
    exact summable_w (by positivity) hτ (cls_eps _ _ (n64_not_dvd hβ))
  · refine (n64_summable_half (k := k) (x := ev k α β) hτ).congr fun n ↦ ?_
    rw [n64_norm_term]
  · simpa using n64_ev_sum_ne hβ h0 h1 hβ1 hβ2 1 (Or.inl rfl) z
  · simpa [sub_eq_add_neg] using n64_ev_sum_ne hβ h0 h1 hβ1 hβ2 (-1) (Or.inr rfl) z

end MockTheta.N64
