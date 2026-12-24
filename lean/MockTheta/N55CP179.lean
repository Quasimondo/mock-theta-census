module

public import MockTheta.N49Li2
import Mathlib.Tactic

/-!
# v184 Lemma P178 and v185 Lemma P179: the mirror `x ↦ 1/x` of the saddles of the two forms

A saddle of the odd form (v184 §0 item 1) is a pair `ℓ₁, ℓ₂` (`x_i = e^{ℓ_i}`) with
`−2π < Im ℓ_i < 0`, `Im ℓ_i ≠ −π` and
`aℓ₁ + bℓ₂ − Log(1 + x₁) = 2πi·m`, `bℓ₁ + cℓ₂ − Log(1 + x₂) = 2πi·n`,
`m ∈ ℤ + (1 − s₁)/4`, `n ∈ ℤ + (1 − s₂)/4`; one of the even form has `a − 1`, `c − 1` and `+Log`.
`ρ_i = 1` if `Im ℓ_i < −π`, else `0`; `ρ̄ = 1 − ρ`. The mirror is `ℓ′ = −ℓ − 2πi` (`x′ = 1/x`).

With `L = ℓ + 2πiρ = Log x` (`n55c_log_exp`), the two classical facts used are
`Log(1 + 1/x) = Log(1 + x) − Log x` (`N49.n49_log_one_add_exp`) and
`Li₂(−x) + Li₂(−1/x) = −π²/6 − ½Log²x` (`N49.n49_Li2c_reflect`), for `x` off the negative axis.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N55

open MockTheta.V189 MockTheta.N49

/-- The range of the arguments: `−2π < Im ℓ < 0`, `Im ℓ ≠ −π`. -/
def n55c_inR (ℓ : ℂ) : Prop := -(2 * π) < ℓ.im ∧ ℓ.im < 0 ∧ ℓ.im ≠ -π

/-- `ρ = 1` if the argument is beyond `π` (`Im ℓ < −π`), else `0`. -/
def n55c_rho (ℓ : ℂ) : ℕ := if ℓ.im < -π then 1 else 0

/-- The mirror `ℓ′ = −ℓ − 2πi`, so `e^{ℓ′} = 1/e^{ℓ}`. -/
def n55c_mir (ℓ : ℂ) : ℂ := -ℓ - 2 * π * I

/-- `m ∈ ℤ + (1 − s)/4`. -/
def n55c_cls (s : ℤ) (m : ℂ) : Prop := ∃ k : ℤ, m = k + (1 - s) / 4

/-- The saddles of the odd form, with their `m, n`. -/
def n55c_oddS (a b c s₁ s₂ : ℤ) (ℓ₁ ℓ₂ m n : ℂ) : Prop :=
  n55c_inR ℓ₁ ∧ n55c_inR ℓ₂ ∧ n55c_cls s₁ m ∧ n55c_cls s₂ n ∧
    a * ℓ₁ + b * ℓ₂ - Complex.log (1 + cexp ℓ₁) = 2 * π * I * m ∧
    b * ℓ₁ + c * ℓ₂ - Complex.log (1 + cexp ℓ₂) = 2 * π * I * n

/-- The saddles of the even form, with their `m, n`. -/
def n55c_evenS (a b c s₁ s₂ : ℤ) (ℓ₁ ℓ₂ m n : ℂ) : Prop :=
  n55c_inR ℓ₁ ∧ n55c_inR ℓ₂ ∧ n55c_cls s₁ m ∧ n55c_cls s₂ n ∧
    (a - 1) * ℓ₁ + b * ℓ₂ + Complex.log (1 + cexp ℓ₁) = 2 * π * I * m ∧
    b * ℓ₁ + (c - 1) * ℓ₂ + Complex.log (1 + cexp ℓ₂) = 2 * π * I * n

/-- `ν′ = −ν − Aρ − (A − 1)ρ̄`, first component. -/
def n55c_mp (a b : ℤ) (m : ℂ) (ρ₁ ρ₂ : ℕ) : ℂ :=
  -m - a * ρ₁ - b * ρ₂ - (a - 1) * (1 - (ρ₁ : ℂ)) - b * (1 - (ρ₂ : ℂ))

/-- The matrix `H` of the odd form (the diagonal entries; the off-diagonal entry is `b`). -/
def n55c_Hodd (a : ℤ) (x : ℂ) : ℂ := a - x / (1 + x)

/-- The matrix `H♭` of the even form (the diagonal entries; the off-diagonal entry is `b`). -/
def n55c_Hev (a : ℤ) (x : ℂ) : ℂ := a - 1 + x / (1 + x)

/-- `Φ = ½ℓᵀAℓ + Li₂(−x₁) + Li₂(−x₂) + π²/6 − 2πi(mℓ₁ + nℓ₂)`. -/
def n55c_Phi (a b c : ℤ) (ℓ₁ ℓ₂ m n : ℂ) : ℂ :=
  a * ℓ₁ ^ 2 / 2 + b * ℓ₁ * ℓ₂ + c * ℓ₂ ^ 2 / 2 + Li2c (-cexp ℓ₁) + Li2c (-cexp ℓ₂) +
    (π : ℂ) ^ 2 / 6 - 2 * π * I * (m * ℓ₁ + n * ℓ₂)

/-- `Φ♭ = ½ℓᵀ(A − 1)ℓ − Li₂(−x₁) − Li₂(−x₂) − π²/6 − 2πi(mℓ₁ + nℓ₂)`. -/
def n55c_Phib (a b c : ℤ) (ℓ₁ ℓ₂ m n : ℂ) : ℂ :=
  (a - 1) * ℓ₁ ^ 2 / 2 + b * ℓ₁ * ℓ₂ + (c - 1) * ℓ₂ ^ 2 / 2 - Li2c (-cexp ℓ₁) -
    Li2c (-cexp ℓ₂) - (π : ℂ) ^ 2 / 6 - 2 * π * I * (m * ℓ₁ + n * ℓ₂)

/-- `λ = iΦ/(2π)`. -/
def n55c_lam (a b c : ℤ) (ℓ₁ ℓ₂ m n : ℂ) : ℂ := I * n55c_Phi a b c ℓ₁ ℓ₂ m n / (2 * π)

/-- `λ♭ = iΦ♭/(2π)`. -/
def n55c_lamb (a b c : ℤ) (ℓ₁ ℓ₂ m n : ℂ) : ℂ := I * n55c_Phib a b c ℓ₁ ℓ₂ m n / (2 * π)

/-- `√z = e^{Log z/2}`, the principal square root (for `z ≠ 0`). -/
def n55c_sqrt (z : ℂ) : ℂ := cexp (Complex.log z / 2)

/-- `G = x₁^{d/2}x₂^{e/2}·2/(√(1 + x₁)√(1 + x₂)·S)`, `x^{d/2} = e^{dℓ/2}`, `S = √μ₁√μ₂`. -/
def n55c_Gs (d e : ℤ) (S ℓ₁ ℓ₂ : ℂ) : ℂ :=
  cexp (d * ℓ₁ / 2) * cexp (e * ℓ₂ / 2) * 2 /
    (n55c_sqrt (1 + cexp ℓ₁) * n55c_sqrt (1 + cexp ℓ₂) * S)

/-- `G♭ = x₁^{−(d−1)/2}x₂^{−(e−1)/2}/(2·√(1 + x₁)√(1 + x₂)·S)`. -/
def n55c_Gbs (d e : ℤ) (S ℓ₁ ℓ₂ : ℂ) : ℂ :=
  cexp (-((d - 1) * ℓ₁ / 2)) * cexp (-((e - 1) * ℓ₂ / 2)) /
    (2 * n55c_sqrt (1 + cexp ℓ₁) * n55c_sqrt (1 + cexp ℓ₂) * S)

/-! ### One variable -/

lemma n55c_rho_le (ℓ : ℂ) : n55c_rho ℓ ≤ 1 := by unfold n55c_rho; split_ifs <;> simp

/-- `L = ℓ + 2πiρ` has `|Im L| < π`. -/
lemma n55c_abs_im_L {ℓ : ℂ} (h : n55c_inR ℓ) : |(ℓ + 2 * π * I * n55c_rho ℓ).im| < π := by
  obtain ⟨h1, h2, h3⟩ := h
  have him : ∀ k : ℕ, (ℓ + 2 * π * I * k).im = ℓ.im + 2 * π * k := fun k ↦ by simp
  rw [him]
  unfold n55c_rho
  split_ifs with hc
  · simp only [Nat.cast_one, mul_one]
    rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]
  · have : -π < ℓ.im := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm h3)
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [abs_lt]; constructor <;> linarith

lemma n55c_exp_L (ℓ : ℂ) (k : ℕ) : cexp (ℓ + 2 * π * I * k) = cexp ℓ := by
  rw [Complex.exp_add, show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `Log x = ℓ + 2πiρ`. -/
lemma n55c_log_exp {ℓ : ℂ} (h : n55c_inR ℓ) :
    Complex.log (cexp ℓ) = ℓ + 2 * π * I * n55c_rho ℓ := by
  have hL := n55c_abs_im_L h
  rw [← n55c_exp_L ℓ (n55c_rho ℓ), Complex.log_exp (by linarith [(abs_lt.1 hL).1])
    (by linarith [(abs_lt.1 hL).2])]

lemma n55c_exp_mir (ℓ : ℂ) : cexp (n55c_mir ℓ) = cexp (-(ℓ + 2 * π * I * n55c_rho ℓ)) := by
  rw [neg_add, Complex.exp_add, n55c_mir, sub_eq_add_neg, Complex.exp_add]
  congr 1
  have h1 : cexp (-(2 * π * I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have h2 : ∀ k : ℕ, cexp (-(2 * π * I * k)) = 1 := fun k ↦ by
    rw [Complex.exp_neg, show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  rw [h1, h2]

/-- **v185 Lemma P179 (a)** for one variable: the mirror stays in the range, and `ρ′ = ρ̄`. -/
lemma n55c_mir_inR {ℓ : ℂ} (h : n55c_inR ℓ) :
    n55c_inR (n55c_mir ℓ) ∧ n55c_rho (n55c_mir ℓ) = 1 - n55c_rho ℓ := by
  obtain ⟨h1, h2, h3⟩ := h
  have him : (n55c_mir ℓ).im = -ℓ.im - 2 * π := by simp [n55c_mir]
  refine ⟨⟨by rw [him]; linarith, by rw [him]; linarith, by rw [him]; intro e; apply h3; linarith⟩,
    ?_⟩
  unfold n55c_rho
  rw [him]
  split_ifs with ha hb hb <;> first | rfl | (exfalso; linarith) |
    (exfalso; exact h3 (by linarith [not_lt.1 ha, not_lt.1 hb]))

lemma n55c_mir_mir (ℓ : ℂ) : n55c_mir (n55c_mir ℓ) = ℓ := by simp [n55c_mir]

/-- `Log(1 + x′) = Log(1 + x) − L`. -/
lemma n55c_log_one_add_mir {ℓ : ℂ} (h : n55c_inR ℓ) :
    Complex.log (1 + cexp (n55c_mir ℓ)) =
      Complex.log (1 + cexp ℓ) - (ℓ + 2 * π * I * n55c_rho ℓ) := by
  have := n49_log_one_add_exp (n55c_abs_im_L h)
  rw [n55c_exp_L] at this
  rw [n55c_exp_mir, this]; ring

/-- `Li₂(−x) + Li₂(−x′) = −π²/6 − L²/2`. -/
lemma n55c_Li2_mir {ℓ : ℂ} (h : n55c_inR ℓ) :
    Li2c (-cexp ℓ) + Li2c (-cexp (n55c_mir ℓ)) =
      -((π : ℂ) ^ 2 / 6) - (ℓ + 2 * π * I * n55c_rho ℓ) ^ 2 / 2 := by
  have := n49_Li2c_reflect (n55c_abs_im_L h)
  rw [n55c_exp_L] at this
  rw [n55c_exp_mir, this]

lemma n55c_one_add_exp_ne {ℓ : ℂ} (h : n55c_inR ℓ) : 1 + cexp ℓ ≠ 0 := by
  intro e
  have hL := n55c_abs_im_L h
  have h1 : cexp (ℓ + 2 * π * I * n55c_rho ℓ) = -1 := by rw [n55c_exp_L]; linear_combination e
  have h2 := congrArg Complex.log h1
  rw [Complex.log_exp (by linarith [(abs_lt.1 hL).1]) (by linarith [(abs_lt.1 hL).2]),
    Complex.log_neg_one] at h2
  have := congrArg Complex.im h2
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im] at this
  rw [this] at hL
  simp at hL

/-! ### The two saddle equations -/

/-- The identity behind (b): `(A − 1)ℓ′ + Log(1 + x′) = −(Aℓ − Log(1 + x)) − 2πi(Aρ + (A − 1)ρ̄)`
in the first component. -/
lemma n55c_eq_mir (a b : ℤ) {ℓ₁ : ℂ} (ℓ₂ : ℂ) (h₁ : n55c_inR ℓ₁) :
    (a - 1) * n55c_mir ℓ₁ + b * n55c_mir ℓ₂ + Complex.log (1 + cexp (n55c_mir ℓ₁)) =
      -(a * ℓ₁ + b * ℓ₂ - Complex.log (1 + cexp ℓ₁)) - 2 * π * I *
        (a * n55c_rho ℓ₁ + b * n55c_rho ℓ₂ + (a - 1) * (1 - (n55c_rho ℓ₁ : ℂ)) +
          b * (1 - (n55c_rho ℓ₂ : ℂ))) := by
  rw [n55c_log_one_add_mir h₁]
  simp only [n55c_mir]
  ring

lemma n55c_cls_mp {s a b : ℤ} (hs : s = 1 ∨ s = -1) {m : ℂ} (hm : n55c_cls s m) (ρ₁ ρ₂ : ℕ) :
    n55c_cls s (n55c_mp a b m ρ₁ ρ₂) := by
  obtain ⟨k, rfl⟩ := hm
  rcases hs with rfl | rfl
  · refine ⟨-k - a * ρ₁ - b * ρ₂ - (a - 1) * (1 - ρ₁) - b * (1 - ρ₂), ?_⟩
    simp only [n55c_mp]; push_cast; ring
  · refine ⟨-k - a * ρ₁ - b * ρ₂ - (a - 1) * (1 - ρ₁) - b * (1 - ρ₂) - 1, ?_⟩
    simp only [n55c_mp]; push_cast; ring

lemma n55c_rho_cases (ℓ : ℂ) : n55c_rho ℓ = 0 ∨ n55c_rho ℓ = 1 := by
  unfold n55c_rho; split_ifs <;> simp

/-- `e^{dℓ/2} = (−1)^ρ·e^{−(d−1)ℓ′/2}·e^{L/2}` for odd `d`. -/
lemma n55c_exp_d (d : ℤ) (hd : Odd d) (ℓ : ℂ) :
    cexp (d * ℓ / 2) = (-1) ^ n55c_rho ℓ * cexp (-((d - 1) * n55c_mir ℓ / 2)) *
      cexp ((ℓ + 2 * π * I * n55c_rho ℓ) / 2) := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_assoc, ← Complex.exp_add]
  rcases n55c_rho_cases ℓ with h | h <;> rw [h]
  · rw [pow_zero, one_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by simp [n55c_mir]; ring⟩
  · rw [show ((-1 : ℂ)) ^ 1 = cexp (π * I) by simp [Complex.exp_pi_mul_I], ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k - 1, by simp [n55c_mir]; ring⟩

/-- `√(1 + x′) = √(1 + x)·e^{−L/2}`. -/
lemma n55c_sqrt_mir {ℓ : ℂ} (h : n55c_inR ℓ) :
    n55c_sqrt (1 + cexp (n55c_mir ℓ)) =
      n55c_sqrt (1 + cexp ℓ) * cexp (-((ℓ + 2 * π * I * n55c_rho ℓ) / 2)) := by
  rw [n55c_sqrt, n55c_sqrt, n55c_log_one_add_mir h, ← Complex.exp_add]
  congr 1; ring

/-- [formalises: v185 Lemma P179]

The mirror of a saddle of the odd form: for a saddle `σ = (ℓ₁, ℓ₂; m, n)` of the odd form,
`ρ_i = n55c_rho ℓ_i`, `ρ̄ = 1 − ρ`, `ℓ′ = −ℓ − 2πi`, `(m′, n′) = −(m, n) − Aρ − (A − 1)ρ̄`:
(a) `ℓ′_i` is in the range and `ρ′ = ρ̄`; (b) `(ℓ′; m′, n′)` is a saddle of the even form;
(c) `λ − λ♭ = −πi·K`, `K = a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂`; (d) `G = 4·(−1)^{ρ₁+ρ₂}·G♭` for odd
`d`, `e`; and for `ρ = (1, 1)`: `λ − λ♭ = −πi(a + 2b + c + 2m + 2n)` and `G = 4G♭`.

Scope: `Li₂` is the principal `V189.Li2c`, `Log` the principal `Complex.log`, `√z = e^{Log z/2}`,
`x^{d/2} = e^{dℓ/2}` with the saddle's own `ℓ`; `s_i = ±1`. The common factor `√μ₁√μ₂` of `G` and
`G♭` (the eigenvalues of `iH`, the same `H` for both by Lemma P178 (ii)) is an arbitrary
parameter `S`. `K ∈ ℤ` is not restated (`2m`, `2n` are integers by `n55c_cls`). -/
theorem n55c_lemmaP179 {a b c s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {ℓ₁ ℓ₂ m n : ℂ} (hσ : n55c_oddS a b c s₁ s₂ ℓ₁ ℓ₂ m n) :
    let ρ₁ := n55c_rho ℓ₁
    let ρ₂ := n55c_rho ℓ₂
    let m' := n55c_mp a b m ρ₁ ρ₂
    let n' := n55c_mp c b n ρ₂ ρ₁
    (n55c_rho (n55c_mir ℓ₁) = 1 - ρ₁ ∧ n55c_rho (n55c_mir ℓ₂) = 1 - ρ₂) ∧
    n55c_evenS a b c s₁ s₂ (n55c_mir ℓ₁) (n55c_mir ℓ₂) m' n' ∧
    n55c_lam a b c ℓ₁ ℓ₂ m n - n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂) m' n' =
      -(π * I * (a + 2 * b + c + 2 * m + 2 * n - (1 - (ρ₁ : ℂ)) - (1 - (ρ₂ : ℂ)))) ∧
    (∀ d e : ℤ, Odd d → Odd e → ∀ S : ℂ, n55c_Gs d e S ℓ₁ ℓ₂ =
      4 * (-1) ^ (ρ₁ + ρ₂) * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂)) ∧
    (ρ₁ = 1 → ρ₂ = 1 →
      n55c_lam a b c ℓ₁ ℓ₂ m n - n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂) m' n' =
        -(π * I * (a + 2 * b + c + 2 * m + 2 * n)) ∧
      ∀ d e : ℤ, Odd d → Odd e → ∀ S : ℂ, n55c_Gs d e S ℓ₁ ℓ₂ =
        4 * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂)) := by
  intro ρ₁ ρ₂ m' n'
  obtain ⟨h₁, h₂, hm, hn, e₁, e₂⟩ := hσ
  -- (c)
  have hc : n55c_lam a b c ℓ₁ ℓ₂ m n - n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂) m' n' =
      -(π * I * (a + 2 * b + c + 2 * m + 2 * n - (1 - (ρ₁ : ℂ)) - (1 - (ρ₂ : ℂ)))) := by
    have hL1 := n55c_Li2_mir h₁
    have hL2 := n55c_Li2_mir h₂
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [n55c_lam, n55c_lamb, n55c_Phi, n55c_Phib, m', n', n55c_mp, ρ₁, ρ₂]
    rw [div_sub_div_same, div_eq_iff (by simp)]
    rcases n55c_rho_cases ℓ₁ with r1 | r1 <;> rcases n55c_rho_cases ℓ₂ with r2 | r2 <;>
      rw [r1] at hL1 ⊢ <;> rw [r2] at hL2 ⊢ <;> simp only [n55c_mir] at hL1 hL2 ⊢ <;>
      push_cast at hL1 hL2 ⊢ <;>
      linear_combination (norm := ring_nf) I * hL1 + I * hL2 <;> simp only [I_pow_three] <;> ring
  -- (d)
  have hd : ∀ d e : ℤ, Odd d → Odd e → ∀ S : ℂ, n55c_Gs d e S ℓ₁ ℓ₂ =
      4 * (-1) ^ (ρ₁ + ρ₂) * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂) := by
    intro d e hd he S
    simp only [n55c_Gs, n55c_Gbs, n55c_sqrt_mir h₁, n55c_sqrt_mir h₂, n55c_exp_d d hd ℓ₁,
      n55c_exp_d e he ℓ₂, ρ₁, ρ₂]
    set E1 := cexp ((ℓ₁ + 2 * π * I * n55c_rho ℓ₁) / 2)
    set E2 := cexp ((ℓ₂ + 2 * π * I * n55c_rho ℓ₂) / 2)
    have hE1 : cexp (-((ℓ₁ + 2 * π * I * n55c_rho ℓ₁) / 2)) = E1⁻¹ := Complex.exp_neg _
    have hE2 : cexp (-((ℓ₂ + 2 * π * I * n55c_rho ℓ₂) / 2)) = E2⁻¹ := Complex.exp_neg _
    rw [hE1, hE2]
    have h1 : E1 ≠ 0 := Complex.exp_ne_zero _
    have h2 : E2 ≠ 0 := Complex.exp_ne_zero _
    have h3 : n55c_sqrt (1 + cexp ℓ₁) ≠ 0 := Complex.exp_ne_zero _
    have h4 : n55c_sqrt (1 + cexp ℓ₂) ≠ 0 := Complex.exp_ne_zero _
    rcases eq_or_ne S 0 with hS | hS
    · simp [hS]
    field_simp
    ring
  refine ⟨⟨(n55c_mir_inR h₁).2, (n55c_mir_inR h₂).2⟩, ⟨(n55c_mir_inR h₁).1, (n55c_mir_inR h₂).1,
    n55c_cls_mp hs₁ hm ρ₁ ρ₂, n55c_cls_mp hs₂ hn ρ₂ ρ₁, ?_, ?_⟩, hc, hd, fun r1 r2 ↦ ⟨?_, ?_⟩⟩
  · rw [n55c_eq_mir a b ℓ₂ h₁, e₁]
    simp only [m', n55c_mp, ρ₁, ρ₂]; ring
  · have := n55c_eq_mir c b ℓ₁ h₂
    simp only [n', n55c_mp, ρ₁, ρ₂]
    linear_combination this - e₂
  · rw [hc, r1, r2]; push_cast; ring
  · intro d e hd' he S
    rw [hd d e hd' he S, r1, r2]; norm_num

lemma n55c_exp_mir_inv (ℓ : ℂ) : cexp (n55c_mir ℓ) = (cexp ℓ)⁻¹ := by
  rw [n55c_mir, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- [formalises: v184 Lemma P178]

The saddles of the two forms (`a, b, c` integers, `s_i = ±1`): (i) `ℓ ↦ ℓ′ = −ℓ − 2πi`
(`x ↦ 1/x`) maps the saddles of the odd form into those of the even form, and every saddle of
the even form is the image of one of the odd form; (ii) the two have the same matrix `H`:
`a − 1 + x′/(1 + x′) = a − x/(1 + x)` on the diagonal (the off-diagonal entry is `b` in both);
(iii) `G² = 16·G♭²`; (iv) `λ − λ♭ = −πi(a + 2b + c + 2m + 2n + ρ₁ + ρ₂ − 2)` and
`G = 4(−1)^{ρ₁+ρ₂}G♭`.

Scope: as in `n55c_lemmaP179` (principal `Li₂`, `Log`, `√`; `x^{d/2} = e^{dℓ/2}`; `d`, `e` odd;
the common factor `√μ₁√μ₂` is a parameter `S`). In (i) the mirror saddle's `(m′, n′)` is the
explicit `n55c_mp` of Lemma P179 (b); (iii) is derived from (iv) (Lemma P179 (d)), not by the
text's direct computation. -/
theorem n55c_lemmaP178 {a b c s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (∀ ℓ₁ ℓ₂ m n : ℂ, n55c_oddS a b c s₁ s₂ ℓ₁ ℓ₂ m n →
      n55c_evenS a b c s₁ s₂ (n55c_mir ℓ₁) (n55c_mir ℓ₂)
        (n55c_mp a b m (n55c_rho ℓ₁) (n55c_rho ℓ₂)) (n55c_mp c b n (n55c_rho ℓ₂) (n55c_rho ℓ₁))) ∧
    (∀ ℓ₁ ℓ₂ m n : ℂ, n55c_evenS a b c s₁ s₂ ℓ₁ ℓ₂ m n → ∃ m₀ n₀ : ℂ,
      n55c_oddS a b c s₁ s₂ (n55c_mir ℓ₁) (n55c_mir ℓ₂) m₀ n₀ ∧
        n55c_mir (n55c_mir ℓ₁) = ℓ₁ ∧ n55c_mir (n55c_mir ℓ₂) = ℓ₂) ∧
    (∀ ℓ : ℂ, n55c_inR ℓ → ∀ a₀ : ℤ, n55c_Hev a₀ (cexp (n55c_mir ℓ)) = n55c_Hodd a₀ (cexp ℓ)) ∧
    (∀ ℓ₁ ℓ₂ m n : ℂ, n55c_oddS a b c s₁ s₂ ℓ₁ ℓ₂ m n →
      ∀ d e : ℤ, Odd d → Odd e → ∀ S : ℂ,
        n55c_Gs d e S ℓ₁ ℓ₂ ^ 2 = 16 * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂) ^ 2) ∧
    (∀ ℓ₁ ℓ₂ m n : ℂ, n55c_oddS a b c s₁ s₂ ℓ₁ ℓ₂ m n →
      n55c_lam a b c ℓ₁ ℓ₂ m n - n55c_lamb a b c (n55c_mir ℓ₁) (n55c_mir ℓ₂)
          (n55c_mp a b m (n55c_rho ℓ₁) (n55c_rho ℓ₂)) (n55c_mp c b n (n55c_rho ℓ₂) (n55c_rho ℓ₁)) =
        -(π * I * (a + 2 * b + c + 2 * m + 2 * n + n55c_rho ℓ₁ + n55c_rho ℓ₂ - 2)) ∧
      ∀ d e : ℤ, Odd d → Odd e → ∀ S : ℂ, n55c_Gs d e S ℓ₁ ℓ₂ =
        4 * (-1) ^ (n55c_rho ℓ₁ + n55c_rho ℓ₂) * n55c_Gbs d e S (n55c_mir ℓ₁) (n55c_mir ℓ₂)) := by
  refine ⟨fun ℓ₁ ℓ₂ m n hσ ↦ (n55c_lemmaP179 hs₁ hs₂ hσ).2.1, ?_, ?_, ?_, ?_⟩
  · intro ℓ₁ ℓ₂ m n hσ
    obtain ⟨h₁, h₂, hm, hn, e₁, e₂⟩ := hσ
    obtain ⟨k₁, r₁⟩ := n55c_mir_inR h₁
    obtain ⟨k₂, r₂⟩ := n55c_mir_inR h₂
    set μ₁ := n55c_mir ℓ₁
    set μ₂ := n55c_mir ℓ₂
    have hmm₁ : n55c_mir μ₁ = ℓ₁ := n55c_mir_mir ℓ₁
    have hmm₂ : n55c_mir μ₂ = ℓ₂ := n55c_mir_mir ℓ₂
    refine ⟨n55c_mp a b m (n55c_rho μ₁) (n55c_rho μ₂), n55c_mp c b n (n55c_rho μ₂) (n55c_rho μ₁),
      ⟨k₁, k₂, n55c_cls_mp hs₁ hm _ _, n55c_cls_mp hs₂ hn _ _, ?_, ?_⟩, hmm₁, hmm₂⟩
    · have := n55c_eq_mir a b μ₂ k₁
      rw [hmm₁, hmm₂] at this
      simp only [n55c_mp]
      linear_combination this - e₁
    · have := n55c_eq_mir c b μ₁ k₂
      rw [hmm₁, hmm₂] at this
      simp only [n55c_mp]
      linear_combination this - e₂
  · intro ℓ h a₀
    have hx := n55c_one_add_exp_ne h
    have h0 := Complex.exp_ne_zero ℓ
    rw [n55c_Hev, n55c_Hodd, n55c_exp_mir_inv]
    have e : (cexp ℓ)⁻¹ / (1 + (cexp ℓ)⁻¹) = 1 - cexp ℓ / (1 + cexp ℓ) := by
      have hx' : cexp ℓ + 1 ≠ 0 := by rwa [add_comm]
      field_simp
      ring
    rw [e]; ring
  · intro ℓ₁ ℓ₂ m n hσ d e hd he S
    rw [(n55c_lemmaP179 hs₁ hs₂ hσ).2.2.2.1 d e hd he S, mul_pow, mul_pow, ← pow_mul,
      show (-1 : ℂ) ^ ((n55c_rho ℓ₁ + n55c_rho ℓ₂) * 2) = 1 by
        rw [pow_mul']; simp]
    ring
  · intro ℓ₁ ℓ₂ m n hσ
    obtain ⟨-, -, hc, hd, -⟩ := n55c_lemmaP179 hs₁ hs₂ hσ
    exact ⟨by rw [hc]; ring, hd⟩

end MockTheta.N55
