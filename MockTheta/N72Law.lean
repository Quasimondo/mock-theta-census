module

public import MockTheta.N72Moeb15
public import QSeries.ClassNumber.ZagierModular
import Mathlib.Tactic

/-!
# The Möbius law of `θ₄(15τ)Ĥ(τ) − N̂(τ)/120` on `Γ₀(240)`

Scope: given the odd Kronecker–Hurwitz relation `KHOdd` (so that Zagier's `Ĥ` transforms like
`θ³` on `Γ₀(4)`, `QSeries.ClassNumber.zagierHat_G4`), the function
`f = θ₄(15τ)Ĥ(τ) − N̂(τ)/120` of `MockTheta.N72Vig15` (`n72_F0`) satisfies, for every
`γ = (a b; c d) ∈ SL₂(ℤ)` with `240 ∣ c`,

  `f(γτ) = (15 / d)·(cτ + d)²·f(τ)`   (`n72_F0_moebius`),

with `(15 / d)` the Jacobi symbol of `d mod 60` (`moebChi 15 1 d`).

Proof. `θ₄(15τ) = θ(15τ + 1/2)` (`n72_vth4_eq_th3`), and conjugating `γ` by `τ ↦ 15τ + 1/2`
gives `γ' = (a + 8m, b'; 16m, d − 8m) ∈ Γ₀(16)` for `c = 240m`, with the same `cτ + d`. For
`c > 0` the theta laws of `θ` (on `Γ₀(4)`, `th3_moebius_G4`) and of `Ĥ` give
`θ₄(15γτ)Ĥ(γτ) = √15·g(a, 8m)·conj g(a, 120m)/(120m)·(cτ + d)²·θ₄(15τ)Ĥ(τ)` (the square roots
`(−i(cτ + d)/(8m))^{1/2} = √15·(−i(cτ + d)/(120m))^{1/2}` are compatible), and this constant is
the constant `moebKpos 15 1 0 0 a (120m)` of `QSeries.IndefTwo.MoebiusGauss`, i.e. the Jacobi
symbol `(15 / a) = (15 / d)` (`n72_tH_moebius_pos`). The law of `N̂` is `n72_vN_moebius`, with
`(60 / d) = (15 / d)` (`n72_moebChi_sixty`).
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular

namespace MockTheta.N72

/-- `θ₄(15τ) Ĥ(τ) − N̂(τ)/120`. -/
def n72_F0 (τ : ℂ) : ℂ := n72_vth4 τ * zagierHat τ - n72_vN τ / 120

lemma n72_vchi_sq (k : ℤ) : n72_vchi (k ^ 2) = n72_vchi k := by
  unfold n72_vchi
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · have : k ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h]; rfl
    simp [h, this]
  · have : k ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, h]; rfl
    simp [h, this]

/-- `θ₄(15τ) = θ(15τ + 1/2)`. -/
lemma n72_vth4_eq_th3 (τ : ℂ) : n72_vth4 τ = th3 (15 * τ + 1 / 2) := by
  rw [n72_vth4, unaryT0, th3]
  refine tsum_congr fun k ↦ ?_
  rw [n72_qeU, th3Term]
  have h1 : 2 * π * I * (15 * τ + 1 / 2) * (k : ℂ) ^ 2 =
      2 * π * I * τ * ((15 * k.natAbs ^ 2 : ℕ) : ℂ) + π * I * ((k ^ 2 : ℤ) : ℂ) := by
    rw [Nat.cast_mul, n72_natAbs_sq_cast]; push_cast; ring
  rw [h1, Complex.exp_add, n72_cexp_pi_int, n72_vchi_sq, mul_comm]

/-- `(r z)^{1/2} = √r · z^{1/2}` for `r > 0`, `z ≠ 0`. -/
lemma n72_cpow_half_ofReal_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (√r : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hz
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [cpow_def_of_ne_zero hrz, cpow_def_of_ne_zero hz, log_ofReal_mul hr hz, Real.sqrt_eq_rpow,
    ofReal_cpow hr.le, cpow_def_of_ne_zero hr0, ← ofReal_log hr.le, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `(60 / x) = (15 / x)` for odd `x`. -/
lemma n72_moebChi_sixty {x : ℤ} (hx : Odd x) : moebChi 30 2 x = moebChi 15 1 x := by
  rw [moebChi, moebChi]
  have h240 : (0 : ℤ) < ((4 * (30 * 2) : ℕ) : ℤ) := by norm_num
  have h60 : (0 : ℤ) < ((4 * (15 * 1) : ℕ) : ℤ) := by norm_num
  set y := (x % ((4 * (30 * 2) : ℕ) : ℤ)).toNat with hy
  have hy' : (y : ℤ) = x % 240 := by
    rw [hy, Int.toNat_of_nonneg (Int.emod_nonneg _ h240.ne')]; norm_num
  have hyo : Odd y := by
    have : (y : ℤ) % 2 = 1 := by rw [hy']; obtain ⟨k, rfl⟩ := hx; omega
    rw [Nat.odd_iff]; omega
  have hcop : Int.gcd 2 y = 1 := by
    have e : Int.gcd 2 (y : ℤ) = Nat.gcd 2 y := Int.gcd_natCast_natCast 2 y
    rw [e]
    exact Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hyo)
  have h1 : jacobiSym ((30 * 2 : ℕ) : ℤ) y = jacobiSym 15 y := by
    rw [show ((30 * 2 : ℕ) : ℤ) = 2 ^ 2 * 15 by norm_num, jacobiSym.mul_left,
      jacobiSym.sq_one' hcop, one_mul]
  rw [h1, jacobiSym.mod_right _ hyo]
  congr 1
  have : (((x % ((4 * (15 * 1) : ℕ) : ℤ)).toNat : ℕ) : ℤ) = x % 60 := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h60.ne')]; norm_num
  have h2 : ((y % (4 * (15 : ℤ).natAbs) : ℕ) : ℤ) = x % 60 := by
    push_cast; rw [hy']; norm_num
  push_cast at this h2 ⊢
  omega

/-- `g(a + 8m, 8m) = g(a, 8m)` for odd `a`. -/
lemma n72_gauss_shift {a : ℤ} (ha : Odd a) {m : ℕ} (hm : 0 < m) :
    gaussQ (a + ((8 * m : ℕ) : ℤ)) (8 * m) = gaussQ a (8 * m) := by
  have h := gaussQ_add_mul_self ha (A := 8 * m) ⟨4 * m, by ring⟩ (by omega) 1
  rw [one_mul] at h
  rw [h]
  convert one_mul _
  rw [Complex.exp_eq_one_iff]
  exact ⟨-(a * m), by push_cast; ring⟩

/-- `g(a, A)³ = −A·conj g(a, A)` for even `A > 0` and `a` coprime to `A`. -/
lemma n72_gauss_cube {a : ℤ} {A : ℕ} (hA : Even A) (hA0 : 0 < A) (hcop : IsCoprime a (A : ℤ)) :
    gaussQ a A ^ 3 = -(A : ℂ) * starRingEnd ℂ (gaussQ a A) := by
  have h2 := gaussQ_sq hA hA0 hcop
  have h1 := gaussQ_mul_conj hA hA0 hcop
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  have h4 : gaussQ a A ^ 4 = -(A : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
    split_ifs <;> ring_nf <;> rw [I_sq] <;> ring
  refine mul_left_cancel₀ hA' ?_
  linear_combination (-(gaussQ a A) ^ 3) * h1 + starRingEnd ℂ (gaussQ a A) * h4

/-- The constant: `√15·g(a, 8m)·conj g(a, 120m)/(120m) = (15 / a)`. -/
lemma n72_const_eq {a b d : ℤ} {m : ℕ} (hm : 0 < m) (hdet : a * d - b * (240 * m) = 1) :
    (√15 : ℂ) * gaussQ a (8 * m) * starRingEnd ℂ (gaussQ a (120 * m)) =
      (120 * m : ℂ) * moebChi 15 1 d := by
  have hdet' : a * d - (2 * b) * ((120 * m : ℕ) : ℤ) = 1 := by
    push_cast; linear_combination hdet
  have hK := moebKpos_eq 15 1 (by norm_num) (by norm_num) 0 0 (120 * m) (by omega) hdet'
    ⟨4 * m, by push_cast; ring⟩ ⟨60 * m, by push_cast; ring⟩
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨j * d - b * 120 * m, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  rw [moebKpos, twGauss_eq_mul_gaussQ (by norm_num) ha 0 (by omega) (k := 4 * m) (by ring),
    twGauss_eq_mul_gaussQ (by norm_num) ha 0 (by omega) (k := 60 * m) (by ring),
    moebChi_eq_of_det 15 1 (by norm_num) (by norm_num) hdet' ⟨2 * m, by push_cast; ring⟩] at hK
  simp only [zero_pow two_ne_zero, Int.cast_zero, mul_zero, zero_mul, zero_div, sub_zero,
    neg_zero, Complex.exp_zero, one_mul, mul_one, Nat.cast_one] at hK
  rw [show 2 * (4 * m) = 8 * m by ring, show 2 * (60 * m) = 120 * m by ring] at hK
  push_cast at hK
  have hs : (√15 : ℂ) * √15 = 15 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : (√15 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hm0 : (120 * m : ℂ) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_ne_zero (by norm_num) this
  rw [div_eq_iff (mul_ne_zero hm0 hs0)] at hK
  refine mul_left_cancel₀ hs0 ?_
  linear_combination hK + gaussQ a (8 * m) * starRingEnd ℂ (gaussQ a (120 * m)) * hs

/-- **The law of `θ₄(15τ)Ĥ(τ)` for `c = 240m > 0`** (given `KHOdd`):
`θ₄(15γτ)Ĥ(γτ) = (15 / d)·(cτ + d)²·θ₄(15τ)Ĥ(τ)`. -/
theorem n72_tH_moebius_pos (hKH : KHOdd) {a b d : ℤ} {m : ℕ} (hm : 0 < m)
    (hdet : a * d - b * (240 * m) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    n72_vth4 ((a * τ + b) / (240 * m * τ + d)) * zagierHat ((a * τ + b) / (240 * m * τ + d)) =
      moebChi 15 1 d * (240 * m * τ + d) ^ 2 * (n72_vth4 τ * zagierHat τ) := by
  set w : ℂ := 240 * m * τ + d with hw
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw0 : w ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 : (w.im : ℝ) = 240 * m * τ.im := by simp [hw]
    rw [h2, Complex.zero_im] at h1
    have : (0 : ℝ) < 240 * m * τ.im := by positivity
    linarith
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨j * d - b * 120 * m, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  have hd : Odd d := by
    rcases Int.even_or_odd d with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨a * j - b * 120 * m, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  obtain ⟨e, he⟩ : ∃ e, d - a = 2 * e := by
    obtain ⟨u, hu⟩ := ha; obtain ⟨v, hv⟩ := hd; exact ⟨v - u, by rw [hu, hv]; ring⟩
  set z : ℂ := -I * (w / (120 * m)) with hz
  have hz0 : z ≠ 0 := by
    rw [hz]; refine mul_ne_zero (by simp) (div_ne_zero hw0 (by simpa using hm0))
  set s : ℂ := z ^ (1 / 2 : ℂ) with hs
  set G : ℂ := gaussQ a (120 * m) with hG
  -- Zagier's law
  have hZ : zagierHat ((a * τ + b) / w) = (s * G) ^ 3 * zagierHat τ := by
    have h := zagierHat_moebius_G4 hKH (k := 60 * m) (by omega) (a := a) (b := b) (d := d)
      (by push_cast; linear_combination hdet) hτ
    have e1 : (((4 * ((60 * m : ℕ) : ℤ)) : ℤ) : ℂ) * τ + d = w := by rw [hw]; push_cast; ring
    have e2 : ((2 * (60 * m) : ℕ) : ℂ) = 120 * m := by push_cast; ring
    rw [e1, e2, show 2 * (60 * m) = 120 * m by ring] at h
    exact h
  -- the theta law of `θ₄(15τ)`
  have hT : n72_vth4 ((a * τ + b) / w) = √15 * s * gaussQ a (8 * m) * n72_vth4 τ := by
    have hσ : 0 < (15 * τ + 1 / 2 : ℂ).im := by simp; linarith
    have h := th3_moebius_G4 (k := 4 * m) (a := a + 8 * m) (b := 15 * b + e - 4 * m)
      (d := d - 8 * m) (by omega) (by push_cast; linear_combination hdet + 8 * m * he) hσ
    have e1 : (((4 * ((4 * m : ℕ) : ℤ)) : ℤ) : ℂ) * (15 * τ + 1 / 2) +
        ((d - 8 * m : ℤ) : ℂ) = w := by
      rw [hw]; push_cast; ring
    have e2 : ((2 * (4 * m) : ℕ) : ℂ) = 8 * m := by push_cast; ring
    have e3 : -I * (w / (8 * m)) = ((15 : ℝ) : ℂ) * z := by
      rw [hz]; push_cast; field_simp; ring
    rw [e1, e2, e3, n72_cpow_half_ofReal_mul (by norm_num) hz0, show 2 * (4 * m) = 8 * m by ring,
      show a + 8 * (m : ℤ) = a + ((8 * m : ℕ) : ℤ) by push_cast; ring, n72_gauss_shift ha hm] at h
    rw [n72_vth4_eq_th3, n72_vth4_eq_th3]
    rw [← hs] at h
    have he' : (d : ℂ) - a = 2 * e := by exact_mod_cast he
    have harg : 15 * ((a * τ + b) / w) + 1 / 2 = (((a + ((8 * m : ℕ) : ℤ) : ℤ) : ℂ) *
        (15 * τ + 1 / 2) + ((15 * b + e - 4 * m : ℤ) : ℂ)) / w := by
      have h15 : 15 * ((a * τ + b) / w) * w = 15 * (a * τ + b) := by field_simp
      rw [eq_div_iff hw0, add_mul, h15, hw]
      push_cast
      linear_combination (1 / 2 : ℂ) * he'
    rw [harg]
    exact h
  have h4 : s ^ 4 = z ^ 2 := cpow_half_pow_four z
  have hG3 : G ^ 3 = -((120 * m : ℕ) : ℂ) * starRingEnd ℂ G := by
    have hcop : IsCoprime a ((120 * m : ℕ) : ℤ) :=
      ⟨d, -(2 * b), by push_cast; linear_combination hdet⟩
    exact n72_gauss_cube ⟨60 * m, by ring⟩ (by omega) hcop
  have hK := n72_const_eq hm hdet
  rw [← hG] at hK
  rw [hZ, hT]
  have hA : (120 * m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hm0)
  refine mul_right_cancel₀ hA ?_
  have h4' : s ^ 4 * (120 * m : ℂ) ^ 2 = -w ^ 2 := by
    rw [h4, hz]; field_simp; exact I_sq
  push_cast at hG3
  linear_combination (√15 * gaussQ a (8 * m) * n72_vth4 τ * zagierHat τ * G ^ 3) * h4' +
    (-(√15 * gaussQ a (8 * m) * n72_vth4 τ * zagierHat τ * w ^ 2)) * hG3 +
    ((120 * m : ℂ) * w ^ 2 * n72_vth4 τ * zagierHat τ) * hK

lemma n72_odd_d {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 2 ∣ c) : Odd d := by
  obtain ⟨k, hk⟩ := hc
  rcases Int.even_or_odd d with ⟨j, hj⟩ | h
  · exfalso
    have : (2 : ℤ) ∣ 1 := ⟨a * j - b * k, by rw [← hdet, hj, hk]; ring⟩
    omega
  · exact h

lemma n72_chi15_neg {d : ℤ} (hd : Odd d) : moebChi 15 1 (-d) = moebChi 15 1 d := by
  have h := moebChi_mul 15 1 (by norm_num) (by norm_num) (x := -1) (y := d) ⟨-1, by norm_num⟩ hd
  rw [neg_one_mul] at h
  rw [h, show moebChi 15 1 (-1) = 1 by rw [moebChi]; norm_num, one_mul]

lemma n72_tH_add_int (hKH : KHOdd) {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    n72_vth4 (τ + n) * zagierHat (τ + n) = n72_vth4 τ * zagierHat τ := by
  have hT : n72_vth4 (τ + n) = n72_vth4 τ := by
    rw [n72_vth4_eq_th3, n72_vth4_eq_th3,
      show 15 * (τ + n) + 1 / 2 = 15 * τ + 1 / 2 + ((15 * n : ℤ) : ℂ) by push_cast; ring,
      th3_add_int]
  have hZ := zagierHat_G4 hKH (a := 1) (b := n) (c := 0) (d := 1) (by ring) (dvd_zero 4) hτ
  have e : ((1 : ℤ) * τ + n) / ((0 : ℤ) * τ + (1 : ℤ)) = τ + n := by push_cast; ring
  rw [e, th3_add_int] at hZ
  have h0 := pow_ne_zero 3 (th3_ne_zero hτ)
  rw [hT, mul_right_cancel₀ h0 (hZ.trans (mul_comm _ _))]

/-- **The law of `θ₄(15τ)Ĥ(τ)` on `Γ₀(240)`** (given `KHOdd`): for `ad − bc = 1`, `240 ∣ c`,
`θ₄(15γτ)Ĥ(γτ) = (15 / d)·(cτ + d)²·θ₄(15τ)Ĥ(τ)`. -/
theorem n72_tH_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 240 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_vth4 ((a * τ + b) / (c * τ + d)) * zagierHat ((a * τ + b) / (c * τ + d)) =
      moebChi 15 1 d * (c * τ + d) ^ 2 * (n72_vth4 τ * zagierHat τ) := by
  have hd := n72_odd_d hdet (dvd_trans (by norm_num) hc)
  obtain ⟨k, rfl⟩ := hc
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    have hm0 : 0 < m := by omega
    have h := n72_tH_moebius_pos hKH (a := -a) (b := -b) (d := -d) hm0
      (by rw [hm] at hdet; linear_combination hdet) hτ
    have e1 : (240 * m * τ + ((-d : ℤ) : ℂ)) = -(((240 * k : ℤ) : ℂ) * τ + d) := by
      rw [hm]; push_cast; ring
    have e2 : (((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ)) = -(a * τ + b) := by push_cast; ring
    rw [e1, e2, neg_div_neg_eq, neg_sq, n72_chi15_neg hd] at h
    exact h
  · have had : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : ((1 : ℤ) * τ + b) / (((240 * 0 : ℤ) : ℂ) * τ + (1 : ℤ)) = τ + b := by
        push_cast; ring
      rw [e, n72_tH_add_int hKH hτ, show moebChi 15 1 1 = 1 by rw [moebChi]; norm_num]
      push_cast; ring
    · have e : ((-1 : ℤ) * τ + b) / (((240 * 0 : ℤ) : ℂ) * τ + (-1 : ℤ)) =
          τ + ((-b : ℤ) : ℂ) := by
        push_cast; ring
      rw [e, n72_tH_add_int hKH hτ, show moebChi 15 1 (-1) = 1 by rw [moebChi]; norm_num]
      push_cast; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hm : 0 < m := by exact_mod_cast hk
    have h := n72_tH_moebius_pos hKH (a := a) (b := b) (d := d) hm (by linear_combination hdet) hτ
    push_cast at h ⊢
    exact h

/-- **The Möbius law of `f = θ₄(15τ)Ĥ(τ) − N̂(τ)/120` on `Γ₀(240)`** (given `KHOdd`): for
`ad − bc = 1` with `240 ∣ c`, `f(γτ) = (15 / d)·(cτ + d)²·f(τ)`, `(15 / d)` the Jacobi symbol of
`d mod 60` (`moebChi 15 1 d`). -/
theorem n72_F0_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 240 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_F0 ((a * τ + b) / (c * τ + d)) = moebChi 15 1 d * (c * τ + d) ^ 2 * n72_F0 τ := by
  have hd := n72_odd_d hdet (dvd_trans (by norm_num) hc)
  rw [n72_F0, n72_F0, n72_tH_moebius hKH hdet hc hτ, n72_vN_moebius hdet hc τ hτ,
    n72_moebChi_sixty hd]
  ring

end MockTheta.N72
