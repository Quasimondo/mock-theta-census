module

public import MockTheta.N77R10Rates
import Mathlib.Tactic

/-!
# v281 Theorem 318 (2b), (2c): the exponents at the cusps `h/k`

Evaluation of the symbolic rates of `N77R10Rates` at `p = e(h/k)e^{−t}`, `gcd(h, k) = 1`: in units
`π²/(6k²)` (so `log‖·‖ = x·π²Re(1/t)/(6k²) + b·log‖t‖ + O(1)`), the rates of `α₊ℋ(+1)` and
`β₊ℋ(+1/p)` depend only on `k mod 28` and `h mod 28`; `ℋ(−1/p)` has exponent `1` at even `k` and
`−1/2` at odd `k`.
-/

open Complex Finset QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

lemma n77_r10_gcd {h : ℤ} {k : ℕ} (hcop : Int.gcd h k = 1) (d : ℕ) :
    Int.gcd (h * (d : ℤ)) k = Nat.gcd d k := by
  rw [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.Coprime.gcd_mul_left_cancel d (by simpa [Int.gcd] using hcop)

lemma n77_r10_mod {h r g : ℤ} (hr : h % g = r) (a : ℤ) : h * a % g = r * a % g := by
  subst hr; conv_rhs => rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

lemma n77_r10_odd {h : ℤ} {k : ℕ} (hcop : Int.gcd h k = 1) (hk : 2 ∣ k) : h % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one h with h0 | h1
  · exfalso
    have h2 : (2 : ℤ) ∣ (Int.gcd h k : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero h0) (by exact_mod_cast hk)
    rw [hcop] at h2; norm_num at h2
  · exact h1

/-- The rates of `α₊ℋ(+1)` and `β₊ℋ(+1/p)` at `k ≥ 2`, symbolically. -/
theorem n77_r10_plus_generic (h : ℤ) {k : ℕ} (hk : 2 ≤ k) (hcop : Int.gcd h k = 1) :
    CuspRate (fun t ↦ n74_n_α 1 (cuspQ h k t) * n74_n_H (cuspQ h k t) 1)
      ((n77_r10_rp h k 28 14 / 2 - (n77_r10_rp h k 28 3 + n77_r10_rp h k 28 4 +
        n77_r10_rp h k 28 5 + n77_r10_rp h k 28 7 + n77_r10_rp h k 28 8 +
        n77_r10_rp h k 28 9 + n77_r10_rp h k 28 11)) +
        (3 * n77_r10_re h k 4 - 2 * n77_r10_re h k 2)) (-(1 / 2)) ∧
    CuspRate (fun t ↦ n74_n_β 1 (cuspQ h k t) * n74_n_H (cuspQ h k t) (1 / cuspQ h k t))
      (-(n77_r10_rp h k 28 2 + n77_r10_rp h k 28 4 + n77_r10_rp h k 28 6 +
        n77_r10_rp h k 28 10 + n77_r10_rp h k 28 12 + n77_r10_rp h k 28 14 / 2 +
        n77_r10_rp h k 28 10) +
        (7 * n77_r10_re h k 2 - 3 * n77_r10_re h k 1 - 3 * n77_r10_re h k 4)) (-(1 / 2)) := by
  have hk0 : 0 < k := by omega
  have h1 := n77_r10_one_sub_rate hk hcop
  exact ⟨((n77_r10_alpha_rate h hk0).mul (n77_r10_H1_rate h hk0 h1)).of_eq rfl (by ring),
    ((n77_r10_beta_rate h hk0).mul (n77_r10_H1p_rate h hk0 h1)).of_eq rfl (by ring)⟩

/-- Evaluation of the symbolic exponents once `gcd(d, k)` and `h mod gcd(28, k)` are known. -/
lemma n77_r10_eval_rp {h : ℤ} {k : ℕ} (hcop : Int.gcd h k = 1) {G : ℕ} (hG : Nat.gcd 28 k = G)
    {r : ℤ} (hr : h % (G : ℤ) = r) (a : ℕ) :
    n77_r10_rp h k 28 a = -(2 * π ^ 2 * (G : ℝ) ^ 2 *
      bernTwo ((((r * a) % G : ℤ) : ℝ) / G) / (28 * k ^ 2)) := by
  simp only [n77_r10_rp]
  rw [n77_r10_gcd hcop, hG, Int.fract_div_intCast_eq_div_intCast_mod, n77_r10_mod hr]
  push_cast; ring

lemma n77_r10_eval_re {h : ℤ} {k : ℕ} (hcop : Int.gcd h k = 1) {d G : ℕ} (hG : Nat.gcd d k = G) :
    n77_r10_re h k d = -(π ^ 2 * (G : ℝ) ^ 2 / (6 * k ^ 2)) / d := by
  simp only [n77_r10_re]; rw [n77_r10_gcd hcop, hG]

/-- `α₊ℋ(+1)` at the cusp `h/k`. -/
abbrev n77_r10_AH (h : ℤ) (k : ℕ) (t : ℂ) : ℂ :=
  n74_n_α 1 (cuspQ h k t) * n74_n_H (cuspQ h k t) 1

/-- `β₊ℋ(+1/p)` at the cusp `h/k`. -/
abbrev n77_r10_BH (h : ℤ) (k : ℕ) (t : ℂ) : ℂ :=
  n74_n_β 1 (cuspQ h k t) * n74_n_H (cuspQ h k t) (1 / cuspQ h k t)

/-- `k ≡ 2 (mod 4)`, `7 ∤ k`: exponents `(5/7, −43/7)`. -/
theorem n77_r10_case_A (h : ℤ) {k : ℕ} (hk4 : k % 4 = 2) (h7 : ¬ 7 ∣ k)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 2 := by
    rw [Nat.gcd_rec]
    have : k % 28 = 2 ∨ k % 28 = 6 ∨ k % 28 = 10 ∨ k % 28 = 18 ∨ k % 28 = 22 ∨
      k % 28 = 26 := by omega
    rcases this with e | e | e | e | e | e <;> rw [e] <;> norm_num
  have g4 : Nat.gcd 4 k = 2 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hr : h % ((2 : ℕ) : ℤ) = 1 := by push_cast; exact n77_r10_odd hcop (by omega)
  obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
  simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
    n77_r10_eval_re hcop g1] at hA hB
  refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 0 (mod 4)`, `7 ∤ k`: exponents `(−43/7, 5/7)`. -/
theorem n77_r10_case_B (h : ℤ) {k : ℕ} (hk4 : k % 4 = 0) (hk0 : 0 < k)
    (h7 : ¬ 7 ∣ k) (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 4 := by
    rw [Nat.gcd_rec]
    have : k % 28 = 4 ∨ k % 28 = 8 ∨ k % 28 = 12 ∨ k % 28 = 16 ∨ k % 28 = 20 ∨
      k % 28 = 24 := by omega
    rcases this with e | e | e | e | e | e <;> rw [e] <;> norm_num
  have g4 : Nat.gcd 4 k = 4 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 4 = 1 ∨ h % 4 = 3 := by omega
  rcases this with e | e <;>
  · have hr : h % ((4 : ℕ) : ℤ) = h % 4 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 2 (mod 4)`, `7 ∣ k`, `h ≡ ±2 (mod 7)`: exponents `(5/7, −163/7)`. -/
theorem n77_r10_case_C2 (h : ℤ) {k : ℕ} (hk4 : k % 4 = 2) (h7 : 7 ∣ k) (hh : h % 7 = 2 ∨ h % 7 = 5)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-163 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 14 := by
    rw [Nat.gcd_rec, (by omega : k % 28 = 14)]; norm_num
  have g4 : Nat.gcd 4 k = 2 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 14 = 9 ∨ h % 14 = 5 := by omega
  rcases this with e | e <;>
  · have hr : h % ((14 : ℕ) : ℤ) = h % 14 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 2 (mod 4)`, `7 ∣ k`, `h ≡ ±1 (mod 7)`: exponents `(−235/7, −67/7)`. -/
theorem n77_r10_case_C1 (h : ℤ) {k : ℕ} (hk4 : k % 4 = 2) (h7 : 7 ∣ k) (hh : h % 7 = 1 ∨ h % 7 = 6)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-235 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-67 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 14 := by
    rw [Nat.gcd_rec, (by omega : k % 28 = 14)]; norm_num
  have g4 : Nat.gcd 4 k = 2 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 14 = 1 ∨ h % 14 = 13 := by omega
  rcases this with e | e <;>
  · have hr : h % ((14 : ℕ) : ℤ) = h % 14 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 2 (mod 4)`, `7 ∣ k`, `h ≡ ±3 (mod 7)`: exponents `(−43/7, −43/7)`. -/
theorem n77_r10_case_C3 (h : ℤ) {k : ℕ} (hk4 : k % 4 = 2) (h7 : 7 ∣ k) (hh : h % 7 = 3 ∨ h % 7 = 4)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 14 := by
    rw [Nat.gcd_rec, (by omega : k % 28 = 14)]; norm_num
  have g4 : Nat.gcd 4 k = 2 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 14 = 3 ∨ h % 14 = 11 := by omega
  rcases this with e | e <;>
  · have hr : h % ((14 : ℕ) : ℤ) = h % 14 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 0 (mod 4)`, `7 ∣ k`, `h ≡ ±2 (mod 7)`: exponents `(−163/7, 5/7)`. -/
theorem n77_r10_case_D2 (h : ℤ) {k : ℕ} (hk4 : k % 4 = 0) (hk0 : 0 < k) (h7 : 7 ∣ k)
    (hh : h % 7 = 2 ∨ h % 7 = 5)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-163 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 28 := by
    rw [Nat.gcd_rec, (by omega : k % 28 = 0)]; norm_num
  have g4 : Nat.gcd 4 k = 4 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 28 = 9 ∨ h % 28 = 23 ∨ h % 28 = 5 ∨ h % 28 = 19 := by omega
  rcases this with e | e | e | e <;>
  · have hr : h % ((28 : ℕ) : ℤ) = h % 28 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 0 (mod 4)`, `7 ∣ k`, `h ≡ ±1 (mod 7)`: exponents `(−67/7, −235/7)`. -/
theorem n77_r10_case_D1 (h : ℤ) {k : ℕ} (hk4 : k % 4 = 0) (hk0 : 0 < k) (h7 : 7 ∣ k)
    (hh : h % 7 = 1 ∨ h % 7 = 6)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-67 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-235 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 28 := by
    rw [Nat.gcd_rec, (by omega : k % 28 = 0)]; norm_num
  have g4 : Nat.gcd 4 k = 4 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 28 = 1 ∨ h % 28 = 15 ∨ h % 28 = 13 ∨ h % 28 = 27 := by omega
  rcases this with e | e | e | e <;>
  · have hr : h % ((28 : ℕ) : ℤ) = h % 28 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `k ≡ 0 (mod 4)`, `7 ∣ k`, `h ≡ ±3 (mod 7)`: exponents `(−43/7, −43/7)`. -/
theorem n77_r10_case_D3 (h : ℤ) {k : ℕ} (hk4 : k % 4 = 0) (hk0 : 0 < k) (h7 : 7 ∣ k)
    (hh : h % 7 = 3 ∨ h % 7 = 4)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) := by
  have hk : 2 ≤ k := by omega
  have g28 : Nat.gcd 28 k = 28 := by
    rw [Nat.gcd_rec, (by omega : k % 28 = 0)]; norm_num
  have g4 : Nat.gcd 4 k = 4 := by rw [Nat.gcd_rec, hk4]; norm_num
  have g2 : Nat.gcd 2 k = 2 := by rw [Nat.gcd_rec, (by omega : k % 2 = 0)]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hodd := n77_r10_odd hcop (by omega)
  have : h % 28 = 3 ∨ h % 28 = 17 ∨ h % 28 = 11 ∨ h % 28 = 25 := by omega
  rcases this with e | e | e | e <;>
  · have hr : h % ((28 : ℕ) : ℤ) = h % 28 := by push_cast; rfl
    rw [e] at hr
    obtain ⟨hA, hB⟩ := n77_r10_plus_generic h hk hcop
    simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
      n77_r10_eval_re hcop g1] at hA hB
    refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

/-- `ℋ(−1/p)` at an even cusp: exponent `1`, `b = 0`. -/
theorem n77_r10_Hm_even (h : ℤ) {k : ℕ} (hk : 2 ∣ k) (hk0 : 0 < k) (hcop : Int.gcd h k = 1) :
    CuspRate (fun t ↦ n74_n_H (cuspQ h k t) (-1 / cuspQ h k t)) (π ^ 2 / (6 * k ^ 2) * 1) 0 := by
  have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  have g2 : Nat.gcd 2 k = 2 := Nat.gcd_eq_left hk
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hR := n77_r10_Hm_rate h hk0 (n77_r10_one_sub_rate hk2 hcop)
  rw [n77_r10_eval_re hcop g1, n77_r10_eval_re hcop g2] at hR
  exact hR.of_eq (by push_cast; ring) rfl

/-- `ℋ(−1/p)` at an odd cusp `k ≥ 3`: exponent `−1/2`, `b = 0`. -/
theorem n77_r10_Hm_odd (h : ℤ) {k : ℕ} (hk : k % 2 = 1) (hk3 : 3 ≤ k)
    (hcop : Int.gcd h k = 1) :
    CuspRate (fun t ↦ n74_n_H (cuspQ h k t) (-1 / cuspQ h k t))
      (π ^ 2 / (6 * k ^ 2) * (-1 / 2)) 0 := by
  have g2 : Nat.gcd 2 k = 1 := by rw [Nat.gcd_rec, hk]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hR := n77_r10_Hm_rate h (by omega) (n77_r10_one_sub_rate (by omega) hcop)
  rw [n77_r10_eval_re hcop g1, n77_r10_eval_re hcop g2] at hR
  exact hR.of_eq (by push_cast; ring) rfl

/-- `ℋ(−1/p)` at `k = 1`: exponent `−1/2`, `b = 1`. -/
theorem n77_r10_Hm_one (h : ℤ) :
    CuspRate (fun t ↦ n74_n_H (cuspQ h 1 t) (-1 / cuspQ h 1 t))
      (π ^ 2 / (6 * (1 : ℕ) ^ 2) * (-1 / 2)) 1 := by
  have hcop : Int.gcd h ((1 : ℕ) : ℤ) = 1 := by simp [Int.gcd]
  have g2 : Nat.gcd 2 1 = 1 := by norm_num
  have g1 : Nat.gcd 1 1 = 1 := by norm_num
  have hR := n77_r10_Hm_rate h one_pos (n77_r10_one_sub_rate_one h)
  rw [n77_r10_eval_re hcop g1, n77_r10_eval_re hcop g2] at hR
  exact hR.of_eq (by push_cast; ring) rfl

/-- `k = 1`: `α₊ℋ(+1)` and `β₊ℋ(+1/p)` both have exponent `5/7` and prefactor `|t|^{1/2}`. -/
theorem n77_r10_case_one (h : ℤ) :
    CuspRate (n77_r10_AH h 1) (π ^ 2 / (6 * (1 : ℕ) ^ 2) * (5 / 7)) (1 / 2) ∧
    CuspRate (n77_r10_BH h 1) (π ^ 2 / (6 * (1 : ℕ) ^ 2) * (5 / 7)) (1 / 2) := by
  have hcop : Int.gcd h ((1 : ℕ) : ℤ) = 1 := by simp [Int.gcd]
  have h1 := n77_r10_one_sub_rate_one h
  have hA := (n77_r10_alpha_rate h one_pos).mul (n77_r10_H1_rate h one_pos h1)
  have hB := (n77_r10_beta_rate h one_pos).mul (n77_r10_H1p_rate h one_pos h1)
  have g28 : Nat.gcd 28 1 = 1 := by norm_num
  have g4 : Nat.gcd 4 1 = 1 := by norm_num
  have g2 : Nat.gcd 2 1 = 1 := by norm_num
  have g1 : Nat.gcd 1 1 = 1 := by norm_num
  have hr : h % ((1 : ℕ) : ℤ) = 0 := by push_cast; exact Int.emod_one h
  simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
    n77_r10_eval_re hcop g1] at hA hB
  refine ⟨hA.of_eq ?_ (by norm_num), hB.of_eq ?_ (by norm_num)⟩ <;> norm_num [bernTwo] <;> ring

/-- Odd `k ≥ 3`, `7 ∤ k`: `α₊ℋ(+1)` and `β₊ℋ(+1/p)` both have exponent `5/7`. -/
theorem n77_r10_case_odd (h : ℤ) {k : ℕ} (hk : k % 2 = 1) (hk3 : 3 ≤ k) (h7 : ¬ 7 ∣ k)
    (hcop : Int.gcd h k = 1) :
    CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) ∧
    CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) := by
  have g28 : Nat.gcd 28 k = 1 := by
    rw [Nat.gcd_rec]
    have : k % 28 = 1 ∨ k % 28 = 3 ∨ k % 28 = 5 ∨ k % 28 = 9 ∨ k % 28 = 11 ∨ k % 28 = 13 ∨
      k % 28 = 15 ∨ k % 28 = 17 ∨ k % 28 = 19 ∨ k % 28 = 23 ∨ k % 28 = 25 ∨ k % 28 = 27 := by
      omega
    rcases this with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
  have g4 : Nat.gcd 4 k = 1 := by rw [Nat.gcd_rec]; rcases (by omega : k % 4 = 1 ∨ k % 4 = 3)
    with e | e <;> rw [e] <;> norm_num
  have g2 : Nat.gcd 2 k = 1 := by rw [Nat.gcd_rec, hk]; norm_num
  have g1 : Nat.gcd 1 k = 1 := Nat.gcd_one_left k
  have hr : h % ((1 : ℕ) : ℤ) = 0 := by push_cast; exact Int.emod_one h
  obtain ⟨hA, hB⟩ := n77_r10_plus_generic h (by omega) hcop
  simp only [n77_r10_eval_rp hcop g28 hr, n77_r10_eval_re hcop g4, n77_r10_eval_re hcop g2,
    n77_r10_eval_re hcop g1] at hA hB
  refine ⟨hA.of_eq ?_ rfl, hB.of_eq ?_ rfl⟩ <;> norm_num [bernTwo] <;> ring

end MockTheta.N77
