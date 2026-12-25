module

public import MockTheta.N72Vig5
public import MockTheta.N72Law
import Mathlib.Tactic

/-!
# The Möbius law of `θ₄(5τ)Ĥ(τ) − N̂(τ)/160` on `Γ₀(80)`

Scope: given the odd Kronecker–Hurwitz relation `KHOdd`, the function
`θ₄(5τ)Ĥ(τ) − N̂(τ)/160` of `MockTheta.N72Vig5` (`n72_gF0`) satisfies, for every
`γ = (a b; c d) ∈ SL₂(ℤ)` with `80 ∣ c`,

  `f(γτ) = (5 / d)·(cτ + d)²·f(τ)`   (`n72_gF0_moebius`),

with `(5 / d)` the Jacobi symbol of `d mod 20` (`moebChi 5 1 d`). This is the copy for `m = 5` of
`MockTheta.N72Moeb15` and `MockTheta.N72Law`:

* `n72_gN_moebius`: the law of `N̂` (`QSeries.IndefTwo.thetaHatLin_moebius_chi` with `N₁ = 10`,
  `N₂ = 2`, level `4N₁N₂ = 80`), multiplier `(20 / d) = (5 / d)` (`n72_g_moebChi_twenty`);
* `n72_gtH_moebius`: the law of `θ₄(5τ)Ĥ(τ)`: `θ₄(5τ) = θ(5τ + 1/2)`, conjugation by
  `τ ↦ 5τ + 1/2` gives `(a + 8m, b'; 16m, d − 8m) ∈ Γ₀(16)` for `c = 80m`, and the constant
  `√5·g(a, 8m)·conj g(a, 40m)/(40m)` is `moebKpos 5 1 0 0 a (40m) = (5 / d)`.
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular

namespace MockTheta.N72

/-! ## The law of `N̂` -/

lemma n72_gb_eq : n72_gb = twistV 10 2 1 0 := by
  simp only [n72_gb, twistV]; ext <;> norm_num

lemma n72_g_chi_neg_one : moebChi 10 2 (-1) = 1 := by
  rw [moebChi]; norm_num

lemma n72_g_chi_one : moebChi 10 2 1 = 1 := by
  rw [moebChi]; norm_num

lemma n72_g_chi_neg {d : ℤ} (hd : Odd d) : moebChi 10 2 (-d) = moebChi 10 2 d := by
  have h := moebChi_mul 10 2 (by norm_num) (by norm_num) (x := -1) (y := d) ⟨-1, by norm_num⟩ hd
  rw [neg_one_mul] at h
  rw [h, n72_g_chi_neg_one, one_mul]

/-- **The Möbius law of `N̂` on `Γ₀(80)`**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `80 ∣ c`,
`N̂(γτ) = χ(d)·(cτ + d)²·N̂(τ)` with `χ(d) = (20 / d)` the Jacobi symbol of `d mod 80`. -/
theorem n72_gN_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c) (τ : ℂ)
    (hτ : 0 < τ.im) :
    n72_gN ((a * τ + b) / (c * τ + d)) = moebChi 10 2 d * (c * τ + d) ^ 2 * n72_gN τ := by
  have h := thetaHatLin_moebius_chi 10 2 (by decide) (by decide) n72_gc1_negCone
    n72_gc2_negCone n72_gw 1 0 hdet (dvd_trans (by norm_num) hc) (dvd_trans (by norm_num) hc)
    (dvd_trans (by norm_num) hc) (by simpa using hc) (by simp) τ hτ
  simp only [Nat.cast_ofNat] at h
  rw [← n72_gb_eq] at h
  simp only [n72_gN]
  rw [h]
  congr 2
  have hd : Odd d := n72_odd_d hdet (dvd_trans (by norm_num) hc)
  unfold moebChiD
  by_cases hc0 : c = 0
  · subst hc0
    have had : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [n72_g_chi_one]
    · simp [n72_g_chi_neg_one]
  · simp only [hc0, ↓reduceIte]
    split_ifs
    · rfl
    · exact_mod_cast n72_g_chi_neg hd

/-! ## The law of `θ₄(5τ)Ĥ(τ)` -/

/-- `θ₄(5τ) Ĥ(τ) − N̂(τ)/160`. -/
def n72_gF0 (τ : ℂ) : ℂ := n72_gth4 τ * zagierHat τ - n72_gN τ / 160

/-- `θ₄(5τ) = θ(5τ + 1/2)`. -/
lemma n72_gth4_eq_th3 (τ : ℂ) : n72_gth4 τ = th3 (5 * τ + 1 / 2) := by
  rw [n72_gth4, unaryT0, th3]
  refine tsum_congr fun k ↦ ?_
  rw [n72_g_qeU, th3Term]
  have h1 : 2 * π * I * (5 * τ + 1 / 2) * (k : ℂ) ^ 2 =
      2 * π * I * τ * ((5 * k.natAbs ^ 2 : ℕ) : ℂ) + π * I * ((k ^ 2 : ℤ) : ℂ) := by
    rw [Nat.cast_mul, n72_natAbs_sq_cast]; push_cast; ring
  rw [h1, Complex.exp_add, n72_cexp_pi_int, n72_vchi_sq, mul_comm]

/-- `(20 / x) = (5 / x)` for odd `x`. -/
lemma n72_g_moebChi_twenty {x : ℤ} (hx : Odd x) : moebChi 10 2 x = moebChi 5 1 x := by
  rw [moebChi, moebChi]
  have h80 : (0 : ℤ) < ((4 * (10 * 2) : ℕ) : ℤ) := by norm_num
  have h20 : (0 : ℤ) < ((4 * (5 * 1) : ℕ) : ℤ) := by norm_num
  set y := (x % ((4 * (10 * 2) : ℕ) : ℤ)).toNat with hy
  have hy' : (y : ℤ) = x % 80 := by
    rw [hy, Int.toNat_of_nonneg (Int.emod_nonneg _ h80.ne')]; norm_num
  have hyo : Odd y := by
    have : (y : ℤ) % 2 = 1 := by rw [hy']; obtain ⟨k, rfl⟩ := hx; omega
    rw [Nat.odd_iff]; omega
  have hcop : Int.gcd 2 y = 1 := by
    have e : Int.gcd 2 (y : ℤ) = Nat.gcd 2 y := Int.gcd_natCast_natCast 2 y
    rw [e]
    exact Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hyo)
  have h1 : jacobiSym ((10 * 2 : ℕ) : ℤ) y = jacobiSym 5 y := by
    rw [show ((10 * 2 : ℕ) : ℤ) = 2 ^ 2 * 5 by norm_num, jacobiSym.mul_left,
      jacobiSym.sq_one' hcop, one_mul]
  rw [h1, jacobiSym.mod_right _ hyo]
  congr 1
  have : (((x % ((4 * (5 * 1) : ℕ) : ℤ)).toNat : ℕ) : ℤ) = x % 20 := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h20.ne')]; norm_num
  have h2 : ((y % (4 * (5 : ℤ).natAbs) : ℕ) : ℤ) = x % 20 := by
    push_cast; rw [hy']; norm_num
  push_cast at this h2 ⊢
  omega

/-- The constant: `√5·g(a, 8m)·conj g(a, 40m)/(40m) = (5 / a)`. -/
lemma n72_g_const_eq {a b d : ℤ} {m : ℕ} (hm : 0 < m) (hdet : a * d - b * (80 * m) = 1) :
    (√5 : ℂ) * gaussQ a (8 * m) * starRingEnd ℂ (gaussQ a (40 * m)) =
      (40 * m : ℂ) * moebChi 5 1 d := by
  have hdet' : a * d - (2 * b) * ((40 * m : ℕ) : ℤ) = 1 := by
    push_cast; linear_combination hdet
  have hK := moebKpos_eq 5 1 (by norm_num) (by norm_num) 0 0 (40 * m) (by omega) hdet'
    ⟨4 * m, by push_cast; ring⟩ ⟨20 * m, by push_cast; ring⟩
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨j * d - b * 40 * m, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  rw [moebKpos, twGauss_eq_mul_gaussQ (by norm_num) ha 0 (by omega) (k := 4 * m) (by ring),
    twGauss_eq_mul_gaussQ (by norm_num) ha 0 (by omega) (k := 20 * m) (by ring),
    moebChi_eq_of_det 5 1 (by norm_num) (by norm_num) hdet' ⟨2 * m, by push_cast; ring⟩] at hK
  simp only [zero_pow two_ne_zero, Int.cast_zero, mul_zero, zero_mul, zero_div, sub_zero,
    neg_zero, Complex.exp_zero, one_mul, mul_one, Nat.cast_one] at hK
  rw [show 2 * (4 * m) = 8 * m by ring, show 2 * (20 * m) = 40 * m by ring] at hK
  push_cast at hK
  have hs : (√5 : ℂ) * √5 = 5 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : (√5 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hm0 : (40 * m : ℂ) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_ne_zero (by norm_num) this
  rw [div_eq_iff (mul_ne_zero hm0 hs0)] at hK
  refine mul_left_cancel₀ hs0 ?_
  linear_combination hK + gaussQ a (8 * m) * starRingEnd ℂ (gaussQ a (40 * m)) * hs

/-- **The law of `θ₄(5τ)Ĥ(τ)` for `c = 80m > 0`** (given `KHOdd`):
`θ₄(5γτ)Ĥ(γτ) = (5 / d)·(cτ + d)²·θ₄(5τ)Ĥ(τ)`. -/
theorem n72_gtH_moebius_pos (hKH : KHOdd) {a b d : ℤ} {m : ℕ} (hm : 0 < m)
    (hdet : a * d - b * (80 * m) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gth4 ((a * τ + b) / (80 * m * τ + d)) * zagierHat ((a * τ + b) / (80 * m * τ + d)) =
      moebChi 5 1 d * (80 * m * τ + d) ^ 2 * (n72_gth4 τ * zagierHat τ) := by
  set w : ℂ := 80 * m * τ + d with hw
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw0 : w ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 : (w.im : ℝ) = 80 * m * τ.im := by simp [hw]
    rw [h2, Complex.zero_im] at h1
    have : (0 : ℝ) < 80 * m * τ.im := by positivity
    linarith
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨j * d - b * 40 * m, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  have hd : Odd d := by
    rcases Int.even_or_odd d with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨a * j - b * 40 * m, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  obtain ⟨e, he⟩ : ∃ e, d - a = 2 * e := by
    obtain ⟨u, hu⟩ := ha; obtain ⟨v, hv⟩ := hd; exact ⟨v - u, by rw [hu, hv]; ring⟩
  set z : ℂ := -I * (w / (40 * m)) with hz
  have hz0 : z ≠ 0 := by
    rw [hz]; refine mul_ne_zero (by simp) (div_ne_zero hw0 (by simpa using hm0))
  set s : ℂ := z ^ (1 / 2 : ℂ) with hs
  set G : ℂ := gaussQ a (40 * m) with hG
  -- Zagier's law
  have hZ : zagierHat ((a * τ + b) / w) = (s * G) ^ 3 * zagierHat τ := by
    have h := zagierHat_moebius_G4 hKH (k := 20 * m) (by omega) (a := a) (b := b) (d := d)
      (by push_cast; linear_combination hdet) hτ
    have e1 : (((4 * ((20 * m : ℕ) : ℤ)) : ℤ) : ℂ) * τ + d = w := by rw [hw]; push_cast; ring
    have e2 : ((2 * (20 * m) : ℕ) : ℂ) = 40 * m := by push_cast; ring
    rw [e1, e2, show 2 * (20 * m) = 40 * m by ring] at h
    exact h
  -- the theta law of `θ₄(5τ)`
  have hT : n72_gth4 ((a * τ + b) / w) = √5 * s * gaussQ a (8 * m) * n72_gth4 τ := by
    have hσ : 0 < (5 * τ + 1 / 2 : ℂ).im := by simp; linarith
    have h := th3_moebius_G4 (k := 4 * m) (a := a + 8 * m) (b := 5 * b + e - 4 * m)
      (d := d - 8 * m) (by omega) (by push_cast; linear_combination hdet + 8 * m * he) hσ
    have e1 : (((4 * ((4 * m : ℕ) : ℤ)) : ℤ) : ℂ) * (5 * τ + 1 / 2) +
        ((d - 8 * m : ℤ) : ℂ) = w := by
      rw [hw]; push_cast; ring
    have e2 : ((2 * (4 * m) : ℕ) : ℂ) = 8 * m := by push_cast; ring
    have e3 : -I * (w / (8 * m)) = ((5 : ℝ) : ℂ) * z := by
      rw [hz]; push_cast; field_simp; ring
    rw [e1, e2, e3, n72_cpow_half_ofReal_mul (by norm_num) hz0, show 2 * (4 * m) = 8 * m by ring,
      show a + 8 * (m : ℤ) = a + ((8 * m : ℕ) : ℤ) by push_cast; ring, n72_gauss_shift ha hm] at h
    rw [n72_gth4_eq_th3, n72_gth4_eq_th3]
    rw [← hs] at h
    have he' : (d : ℂ) - a = 2 * e := by exact_mod_cast he
    have harg : 5 * ((a * τ + b) / w) + 1 / 2 = (((a + ((8 * m : ℕ) : ℤ) : ℤ) : ℂ) *
        (5 * τ + 1 / 2) + ((5 * b + e - 4 * m : ℤ) : ℂ)) / w := by
      have h5 : 5 * ((a * τ + b) / w) * w = 5 * (a * τ + b) := by field_simp
      rw [eq_div_iff hw0, add_mul, h5, hw]
      push_cast
      linear_combination (1 / 2 : ℂ) * he'
    rw [harg]
    exact h
  have h4 : s ^ 4 = z ^ 2 := cpow_half_pow_four z
  have hG3 : G ^ 3 = -((40 * m : ℕ) : ℂ) * starRingEnd ℂ G := by
    have hcop : IsCoprime a ((40 * m : ℕ) : ℤ) :=
      ⟨d, -(2 * b), by push_cast; linear_combination hdet⟩
    exact n72_gauss_cube ⟨20 * m, by ring⟩ (by omega) hcop
  have hK := n72_g_const_eq hm hdet
  rw [← hG] at hK
  rw [hZ, hT]
  have hA : (40 * m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hm0)
  refine mul_right_cancel₀ hA ?_
  have h4' : s ^ 4 * (40 * m : ℂ) ^ 2 = -w ^ 2 := by
    rw [h4, hz]; field_simp; exact I_sq
  push_cast at hG3
  linear_combination (√5 * gaussQ a (8 * m) * n72_gth4 τ * zagierHat τ * G ^ 3) * h4' +
    (-(√5 * gaussQ a (8 * m) * n72_gth4 τ * zagierHat τ * w ^ 2)) * hG3 +
    ((40 * m : ℂ) * w ^ 2 * n72_gth4 τ * zagierHat τ) * hK

lemma n72_g_chi5_neg {d : ℤ} (hd : Odd d) : moebChi 5 1 (-d) = moebChi 5 1 d := by
  have h := moebChi_mul 5 1 (by norm_num) (by norm_num) (x := -1) (y := d) ⟨-1, by norm_num⟩ hd
  rw [neg_one_mul] at h
  rw [h, show moebChi 5 1 (-1) = 1 by rw [moebChi]; norm_num, one_mul]

lemma n72_gtH_add_int (hKH : KHOdd) {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    n72_gth4 (τ + n) * zagierHat (τ + n) = n72_gth4 τ * zagierHat τ := by
  have hT : n72_gth4 (τ + n) = n72_gth4 τ := by
    rw [n72_gth4_eq_th3, n72_gth4_eq_th3,
      show 5 * (τ + n) + 1 / 2 = 5 * τ + 1 / 2 + ((5 * n : ℤ) : ℂ) by push_cast; ring,
      th3_add_int]
  have hZ := zagierHat_G4 hKH (a := 1) (b := n) (c := 0) (d := 1) (by ring) (dvd_zero 4) hτ
  have e : ((1 : ℤ) * τ + n) / ((0 : ℤ) * τ + (1 : ℤ)) = τ + n := by push_cast; ring
  rw [e, th3_add_int] at hZ
  have h0 := pow_ne_zero 3 (th3_ne_zero hτ)
  rw [hT, mul_right_cancel₀ h0 (hZ.trans (mul_comm _ _))]

/-- **The law of `θ₄(5τ)Ĥ(τ)` on `Γ₀(80)`** (given `KHOdd`): for `ad − bc = 1`, `80 ∣ c`,
`θ₄(5γτ)Ĥ(γτ) = (5 / d)·(cτ + d)²·θ₄(5τ)Ĥ(τ)`. -/
theorem n72_gtH_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gth4 ((a * τ + b) / (c * τ + d)) * zagierHat ((a * τ + b) / (c * τ + d)) =
      moebChi 5 1 d * (c * τ + d) ^ 2 * (n72_gth4 τ * zagierHat τ) := by
  have hd := n72_odd_d hdet (dvd_trans (by norm_num) hc)
  obtain ⟨k, rfl⟩ := hc
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    have hm0 : 0 < m := by omega
    have h := n72_gtH_moebius_pos hKH (a := -a) (b := -b) (d := -d) hm0
      (by rw [hm] at hdet; linear_combination hdet) hτ
    have e1 : (80 * m * τ + ((-d : ℤ) : ℂ)) = -(((80 * k : ℤ) : ℂ) * τ + d) := by
      rw [hm]; push_cast; ring
    have e2 : (((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ)) = -(a * τ + b) := by push_cast; ring
    rw [e1, e2, neg_div_neg_eq, neg_sq, n72_g_chi5_neg hd] at h
    exact h
  · have had : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : ((1 : ℤ) * τ + b) / (((80 * 0 : ℤ) : ℂ) * τ + (1 : ℤ)) = τ + b := by
        push_cast; ring
      rw [e, n72_gtH_add_int hKH hτ, show moebChi 5 1 1 = 1 by rw [moebChi]; norm_num]
      push_cast; ring
    · have e : ((-1 : ℤ) * τ + b) / (((80 * 0 : ℤ) : ℂ) * τ + (-1 : ℤ)) =
          τ + ((-b : ℤ) : ℂ) := by
        push_cast; ring
      rw [e, n72_gtH_add_int hKH hτ, show moebChi 5 1 (-1) = 1 by rw [moebChi]; norm_num]
      push_cast; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hm : 0 < m := by exact_mod_cast hk
    have h := n72_gtH_moebius_pos hKH (a := a) (b := b) (d := d) hm (by linear_combination hdet)
      hτ
    push_cast at h ⊢
    exact h

/-- **The Möbius law of `f = θ₄(5τ)Ĥ(τ) − N̂(τ)/160` on `Γ₀(80)`** (given `KHOdd`): for
`ad − bc = 1` with `80 ∣ c`, `f(γτ) = (5 / d)·(cτ + d)²·f(τ)`, `(5 / d)` the Jacobi symbol of
`d mod 20` (`moebChi 5 1 d`). -/
theorem n72_gF0_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gF0 ((a * τ + b) / (c * τ + d)) = moebChi 5 1 d * (c * τ + d) ^ 2 * n72_gF0 τ := by
  have hd := n72_odd_d hdet (dvd_trans (by norm_num) hc)
  rw [n72_gF0, n72_gF0, n72_gtH_moebius hKH hdet hc hτ, n72_gN_moebius hdet hc τ hτ,
    n72_g_moebChi_twenty hd]
  ring

end MockTheta.N72
