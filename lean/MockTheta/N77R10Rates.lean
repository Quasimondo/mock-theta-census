module

public import MockTheta.N77R9HEta
public import MockTheta.N77R9M21An
public import QSeries.Modular.CuspPair
import Mathlib.Tactic

/-!
# v281 Theorem 318 (2): rates of `α₊`, `β₊`, `ℋ(±1)`, `ℋ(±1/p)` at the cusp `h/k`

At `p = e(h/k)e^{−t}` (`QSeries.Modular.cuspQ`), `Re t → 0` in sectors, every factor is a product
of theta pairs `(p^a; p^M)_∞(p^{M−a}; p^M)_∞` and Euler products `E_d`, whose `CuspRate`s
(`log‖·‖ = x·Re(1/t) + b·log‖t‖ + O(1)`) are `QSeries.Modular.cuspRate_pairProd`,
`cuspRate_euler`. This file gives the rates of `E_d` (`n77_r10_E_rate`), `α₊`
(`n77_r10_alpha_rate`),
`β₊` (`n77_r10_beta_rate`), `1 − p` (`n77_r10_one_sub_rate`, `n77_r10_one_sub_rate_one`) and
`ℋ(1)`, `ℋ(1/p)`, `ℋ(−1/p)` (`n77_r10_H1_rate`, `n77_r10_H1p_rate`, `n77_r10_Hm_rate`) with
symbolic exponents (gcds and `B₂` of fractional parts); `N77R10Exp` evaluates them.
-/

open Complex Finset QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

/-- The rate of the pair `(p^a; p^M)_∞(p^{M−a}; p^M)_∞` at the cusp `h/k`. -/
def n77_r10_rp (h : ℤ) (k M a : ℕ) : ℝ :=
  -(2 * π ^ 2 * ((Int.gcd (h * M) k : ℕ) : ℝ) ^ 2 *
    bernTwo (Int.fract ((h * a : ℤ) / ((Int.gcd (h * M) k : ℕ) : ℝ))) / (M * k ^ 2))

/-- The rate of `E_d` at the cusp `h/k`. -/
def n77_r10_re (h : ℤ) (k d : ℕ) : ℝ :=
  -(π ^ 2 * ((Int.gcd (h * d) k : ℕ) : ℝ) ^ 2 / (6 * k ^ 2)) / d

lemma n77_r10_norm_lt {h : ℤ} {k : ℕ} {t : ℂ} (ht : 0 < t.re) : ‖cuspQ h k t‖ < 1 :=
  norm_cuspQ_lt_one h k ht

lemma n77_r10_ne {h : ℤ} {k : ℕ} {t : ℂ} : cuspQ h k t ≠ 0 :=
  mul_ne_zero (qOf_ne_zero _) (Complex.exp_ne_zero _)

/-- `E_d` at the cusp `h/k`: rate `(−π²gcd(hd, k)²/(6k²d), −1/2)`. -/
theorem n77_r10_E_rate (h : ℤ) {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    CuspRate (fun t ↦ n77_r9_E (cuspQ h k t) d) (n77_r10_re h k d) (-(1 / 2)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  refine ((cuspRate_euler (h * d) hk).comp_mul hdr).congr fun t _ ↦ ?_
  have e : cuspQ (h * d) k ((d : ℝ) * t) = cuspQ h k t ^ d := by
    rw [cuspQ_pow, qOf_div_pow, cuspQ]; push_cast; ring_nf
  rw [e, n77_r9_E]

/-- The pair at the cusp in the notation of this file. -/
lemma n77_r10_pair_rate (h : ℤ) {k M a : ℕ} (hk : 0 < k) (ha0 : 0 < a) (haM : a < M) :
    CuspRate (fun t ↦ (cuspQ h k t ^ a; cuspQ h k t ^ M)_∞ *
      (cuspQ h k t ^ (M - a); cuspQ h k t ^ M)_∞) (n77_r10_rp h k M a) 0 :=
  cuspRate_pairProd h hk ha0 haM

/-- `(p^{M/2}; p^M)_∞` (`M = 2a`): half the pair rate. -/
lemma n77_r10_half_rate (h : ℤ) {k M a : ℕ} (hk : 0 < k) (ha0 : 0 < a) (hM : M = 2 * a) :
    CuspRate (fun t ↦ (cuspQ h k t ^ a; cuspQ h k t ^ M)_∞)
      (n77_r10_rp h k M a / 2) 0 := by
  have key : ∀ t : ℂ, 0 < t.re → (cuspQ h k t ^ a; cuspQ h k t ^ M)_∞ *
      (cuspQ h k t ^ (M - a); cuspQ h k t ^ M)_∞ = (cuspQ h k t ^ a; cuspQ h k t ^ M)_∞ ^ 2 :=
    fun t _ ↦ by rw [show M - a = a by omega, sq]
  have h2 := (n77_r10_pair_rate h hk ha0 (by omega : a < M)).congr key
  simpa using h2.of_pow (n := 2) two_pos

/-- `1 − p` at `k ≥ 2` (`h` coprime to `k`): rate `(0, 0)`. -/
theorem n77_r10_one_sub_rate {h : ℤ} {k : ℕ} (hk : 2 ≤ k) (hcop : Int.gcd h k = 1) :
    CuspRate (fun t ↦ 1 - cuspQ h k t) 0 0 := by
  have hζ : qOf ((h : ℂ) / k) ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := exists_int_of_qOf_eq_one h1
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have : h = n * k := by
      rw [div_eq_iff hk'] at hn; exact_mod_cast hn
    have hd : (k : ℤ) ∣ h := ⟨n, by rw [this]; ring⟩
    have : (k : ℕ) ∣ Int.gcd h k := Int.dvd_gcd hd dvd_rfl |> fun h ↦ by
      exact_mod_cast h
    rw [hcop] at this
    have := Nat.le_of_dvd one_pos this; omega
  exact (CuspRate.one_sub_mul_cexp hζ).congr fun t _ ↦ by rw [cuspQ]

/-- `1 − p` at `k = 1`: rate `(0, 1)`. -/
theorem n77_r10_one_sub_rate_one (h : ℤ) : CuspRate (fun t ↦ 1 - cuspQ h 1 t) 0 1 := by
  refine (CuspRate.one_sub_cexp (l := 1) one_pos).congr fun t _ ↦ ?_
  rw [cuspQ, show ((h : ℂ) / ((1 : ℕ) : ℂ)) = (h : ℂ) by simp, qOf_int]; push_cast; ring_nf

/-- **`α₊` at the cusp `h/k`.** -/
theorem n77_r10_alpha_rate (h : ℤ) {k : ℕ} (hk : 0 < k) :
    CuspRate (fun t ↦ n74_n_α 1 (cuspQ h k t))
      (n77_r10_rp h k 28 14 / 2 - (n77_r10_rp h k 28 3 + n77_r10_rp h k 28 4 +
        n77_r10_rp h k 28 5 + n77_r10_rp h k 28 7 + n77_r10_rp h k 28 8 +
        n77_r10_rp h k 28 9 + n77_r10_rp h k 28 11)) 0 := by
  set P : ℕ → ℂ → ℂ := fun a t ↦ (cuspQ h k t ^ a; cuspQ h k t ^ 28)_∞ with hP
  have hpr : ∀ a, 0 < a → a < 28 → CuspRate (fun t ↦ P a t * P (28 - a) t)
      (n77_r10_rp h k 28 a) 0 := fun a ha0 ha1 ↦ n77_r10_pair_rate h hk ha0 ha1
  have hD := (((((((hpr 3 (by norm_num) (by norm_num)).mul (hpr 4 (by norm_num) (by norm_num))).mul
    (hpr 5 (by norm_num) (by norm_num))).mul (hpr 7 (by norm_num) (by norm_num))).mul
    (hpr 8 (by norm_num) (by norm_num))).mul (hpr 9 (by norm_num) (by norm_num))).mul
    (hpr 11 (by norm_num) (by norm_num)))
  have hN := n77_r10_half_rate h hk (M := 28) (a := 14) (by norm_num) (by norm_num)
  have key : ∀ t : ℂ, 0 < t.re → P 14 t = n74_n_α 1 (cuspQ h k t) *
      (((((((P 3 t * P (28 - 3) t) * (P 4 t * P (28 - 4) t)) * (P 5 t * P (28 - 5) t)) *
        (P 7 t * P (28 - 7) t)) * (P 8 t * P (28 - 8) t)) * (P 9 t * P (28 - 9) t)) *
        (P 11 t * P (28 - 11) t)) := by
    intro t ht
    have hm := (n77_r9_M21_analytic (n77_r10_norm_lt (h := h) (k := k) ht)).1
    simp only [hP]
    rw [← hm]
    norm_num
    exact Or.inl (by ring)
  have hαD := hN.congr key
  exact (hαD.cancel_right hD).of_eq (by ring) (by ring)

/-- **`β₊` at the cusp `h/k`.** -/
theorem n77_r10_beta_rate (h : ℤ) {k : ℕ} (hk : 0 < k) :
    CuspRate (fun t ↦ n74_n_β 1 (cuspQ h k t))
      (-(n77_r10_rp h k 28 2 + n77_r10_rp h k 28 4 + n77_r10_rp h k 28 6 +
        n77_r10_rp h k 28 10 + n77_r10_rp h k 28 12 + n77_r10_rp h k 28 14 / 2 +
        n77_r10_rp h k 28 10)) 0 := by
  set P : ℕ → ℂ → ℂ := fun a t ↦ (cuspQ h k t ^ a; cuspQ h k t ^ 28)_∞ with hP
  have hpr : ∀ a, 0 < a → a < 28 → CuspRate (fun t ↦ P a t * P (28 - a) t)
      (n77_r10_rp h k 28 a) 0 := fun a ha0 ha1 ↦ n77_r10_pair_rate h hk ha0 ha1
  have hN := n77_r10_half_rate h hk (M := 28) (a := 14) (by norm_num) (by norm_num)
  have hD := ((((((hpr 2 (by norm_num) (by norm_num)).mul (hpr 4 (by norm_num) (by norm_num))).mul
    (hpr 6 (by norm_num) (by norm_num))).mul (hpr 10 (by norm_num) (by norm_num))).mul
    (hpr 12 (by norm_num) (by norm_num))).mul hN).mul (hpr 10 (by norm_num) (by norm_num))
  have hp : CuspRate (fun t ↦ cuspQ h k t) 0 0 := by
    refine ((CuspRate.of_onePlusO (OnePlusO.cexp_mul (-1))).const_mul
      (qOf_ne_zero ((h : ℂ) / k))).congr fun t _ ↦ ?_
    rw [cuspQ, neg_one_mul]
  have key : ∀ t : ℂ, 0 < t.re → cuspQ h k t = n74_n_β 1 (cuspQ h k t) *
      (((((((P 2 t * P (28 - 2) t) * (P 4 t * P (28 - 4) t)) * (P 6 t * P (28 - 6) t)) *
        (P 10 t * P (28 - 10) t)) * (P 12 t * P (28 - 12) t)) *
        P 14 t) * (P 10 t * P (28 - 10) t)) := by
    intro t ht
    have hm := (n77_r9_M21_analytic (n77_r10_norm_lt (h := h) (k := k) ht)).2.1
    rw [show (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10) =
      {1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13} by decide] at hm
    conv_lhs => rw [← hm]
    simp only [hP, ← pow_mul]
    norm_num
    ring
  have hβD := hp.congr key
  exact (hβD.cancel_right hD).of_eq (by ring) (by ring)

/-- `ℋ(1) = 2(1 − p)E₄³/E₂²` at the cusp: rate `(3r₄ − 2r₂, b₁ − 1/2)` if `1 − p` has rate
`(0, b₁)`. -/
theorem n77_r10_H1_rate (h : ℤ) {k : ℕ} (hk : 0 < k) {b₁ : ℝ}
    (h1 : CuspRate (fun t ↦ 1 - cuspQ h k t) 0 b₁) :
    CuspRate (fun t ↦ n74_n_H (cuspQ h k t) 1)
      (3 * n77_r10_re h k 4 - 2 * n77_r10_re h k 2) (b₁ - 1 / 2) := by
  have hE2 := n77_r10_E_rate h hk (d := 2) two_pos
  have hE4 := n77_r10_E_rate h hk (d := 4) (by norm_num)
  have hR := (((CuspRate.const (two_ne_zero (α := ℂ))).mul h1).mul (hE4.pow 3)).congr
    (g := fun t ↦ n74_n_H (cuspQ h k t) 1 * n77_r9_E (cuspQ h k t) 2 ^ 2) fun t ht ↦ by
      rw [(n77_r9_H_eta n77_r10_ne (n77_r10_norm_lt ht)).1]
  exact (hR.cancel_right (hE2.pow 2)).of_eq (by push_cast; ring) (by push_cast; ring)

/-- `ℋ(1/p) = (1 − p)E₂⁷/(E₁³E₄³)` at the cusp. -/
theorem n77_r10_H1p_rate (h : ℤ) {k : ℕ} (hk : 0 < k) {b₁ : ℝ}
    (h1 : CuspRate (fun t ↦ 1 - cuspQ h k t) 0 b₁) :
    CuspRate (fun t ↦ n74_n_H (cuspQ h k t) (1 / cuspQ h k t))
      (7 * n77_r10_re h k 2 - 3 * n77_r10_re h k 1 - 3 * n77_r10_re h k 4) (b₁ - 1 / 2) := by
  have hE1 := n77_r10_E_rate h hk (d := 1) one_pos
  have hE2 := n77_r10_E_rate h hk (d := 2) two_pos
  have hE4 := n77_r10_E_rate h hk (d := 4) (by norm_num)
  have hR := (h1.mul (hE2.pow 7)).congr
    (g := fun t ↦ n74_n_H (cuspQ h k t) (1 / cuspQ h k t) *
      (n77_r9_E (cuspQ h k t) 1 ^ 3 * n77_r9_E (cuspQ h k t) 4 ^ 3)) fun t ht ↦ by
      rw [(n77_r9_H_eta n77_r10_ne (n77_r10_norm_lt ht)).2.1]
  exact (hR.cancel_right ((hE1.pow 3).mul (hE4.pow 3))).of_eq (by push_cast; ring)
    (by push_cast; ring)

/-- `ℋ(−1/p) = (1 − p)E₁/E₂` at the cusp. -/
theorem n77_r10_Hm_rate (h : ℤ) {k : ℕ} (hk : 0 < k) {b₁ : ℝ}
    (h1 : CuspRate (fun t ↦ 1 - cuspQ h k t) 0 b₁) :
    CuspRate (fun t ↦ n74_n_H (cuspQ h k t) (-1 / cuspQ h k t))
      (n77_r10_re h k 1 - n77_r10_re h k 2) b₁ := by
  have hE1 := n77_r10_E_rate h hk (d := 1) one_pos
  have hE2 := n77_r10_E_rate h hk (d := 2) two_pos
  have hR := (h1.mul hE1).congr
    (g := fun t ↦ n74_n_H (cuspQ h k t) (-1 / cuspQ h k t) * n77_r9_E (cuspQ h k t) 2)
    fun t ht ↦ by rw [(n77_r9_H_eta n77_r10_ne (n77_r10_norm_lt ht)).2.2.2.2]
  exact (hR.cancel_right hE2).of_eq (by ring) (by ring)

end MockTheta.N77
