module

public import QSeries.IndefTwo.Moebius
public import QSeries.Modular.GaussSquare
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# The constant of the Möbius law of `Θ̂_w`: a Jacobi symbol

For the constant `K = T₁·conj(T₂)/(c√(N₁N₂))` of `QSeries.IndefTwo.Moebius`
(`thetaHatLin_moebius_pos`, `Tᵢ = twGauss Nᵢ a εᵢ c`), with `c > 0`, `2N₁, 2N₂ ∣ c`,
`ad − bc = 1`, we prove (`moebKpos_eq`)

  `K = e^{−πia(ε₁²c/N₁ − ε₂²c/N₂)/4}·(N₁N₂ / a)`,

`(N₁N₂ / a)` the Jacobi symbol of the residue of `a` mod `4N₁N₂` (`moebChi`). Steps:

* `twGauss_eq_gaussQ`: `T = g(aN + εc, c) = N·g(a + εA, A)`, `A = c/N`, with the quadratic
  Gauss sum `g(x, A) = Σ_{r<A} e^{πixr²/A}` of `QSeries.Modular.ThetaGauss`;
* `gaussQ_add_mul_self`: `g(a + εA, A) = e^{−πiaε²A/4}·g(a, A)` for odd `a`, even `A` (shift
  `r ↦ r + εA/2`);
* `gaussQ_mul_conj_prime`: `N₁N₂·g(a, A₁)·conj g(a, A₂) = c√(N₁N₂)·(N₁N₂/p)` for a prime
  `p > c`, `p ≡ a mod 2c` (CRT `g(1, Ap) = g(p, A)g(A, p)`, `g(1, 2B) = (1 + i)√B`, and
  `g(A, p) = (A/2 / p)·g(2, p)`), and Dirichlet's theorem gives such `p ≡ a mod 4N₁N₂` too.

Consequences: `moebChi_eq_of_mul`: `(N₁N₂/a) = (N₁N₂/d)` if `4N₁N₂ ∣ c`; so
`moebK_eq_moebChi`: for `4N₁N₂ ∣ c`, `8Nᵢ ∣ εᵢ²c` and `c ≠ 0` the multiplier is
`(N₁N₂ / ±d)` (sign of `c`), a function of `d mod 4N₁N₂` only; and `thetaHatLin_moebius_chi`.
-/

@[expose] public section

noncomputable section

open Complex Real
open QSeries.Indefinite QSeries.Modular

namespace QSeries.IndefTwo

/-- The Jacobi symbol `(N₁N₂ / a)` of the residue of `a` mod `4N₁N₂`. -/
def moebChi (N1 N2 : ℕ) (a : ℤ) : ℤ :=
  jacobiSym (N1 * N2 : ℕ) ((a % (4 * (N1 * N2) : ℕ)).toNat)

/-- `T = Σ_{r mod C} e(aNr²/(2C) + εr/2)` is the quadratic Gauss sum `g(aN + εC, C)`. -/
lemma twGauss_eq_gaussQ (N : ℕ) (hN : 0 < N) (a e : ℤ) (C : ℕ) (hC : 0 < C) :
    twGauss N a e C = gaussQ (a * N + e * C) C := by
  have hNr : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hCr : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [twGauss, gaussQ_eq_sum_fin]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self ((r : ℕ) - 1 : ℤ)
  have htc : (((r : ℕ) : ℂ) - 1) * ((r : ℕ) : ℂ) = t + t := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) ht
    push_cast at this
    linear_combination this
  have ht' : (t : ℂ) = (((r : ℕ) : ℂ) - 1) * ((r : ℕ) : ℂ) / 2 := by
    linear_combination (-1 / 2 : ℂ) * htc
  rw [moebE, ← cexp_add_int_mul _ (e * t)]
  congr 1
  push_cast
  rw [ht']
  field_simp
  ring

/-- **Shifting the Gauss sum by `εA`**: `g(a + εA, A) = e^{−πiaε²A/4}·g(a, A)` for odd `a` and
even `A`. -/
lemma gaussQ_add_mul_self {a : ℤ} (ha : Odd a) {A : ℕ} (hA : Even A) (hA0 : 0 < A) (e : ℤ) :
    gaussQ (a + e * A) A = cexp (-(π * I * a * e ^ 2 * A / 4)) * gaussQ a A := by
  obtain ⟨h, hh⟩ := hA
  obtain ⟨s, hs⟩ := ha
  have hsc : (a : ℂ) = 2 * s + 1 := by exact_mod_cast hs
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  have hhc : (A : ℂ) = h + h := by exact_mod_cast hh
  set f : ℤ → ℂ := fun r ↦ cexp (π * I * a * (r : ℂ) ^ 2 / A) with hf
  have hper : ∀ r, f (r + A) = f r := by
    intro r
    have := cexp_quad_add_mul (a := a) (c := (A : ℤ)) ⟨h, by rw [hh]; push_cast; ring⟩
      (by exact_mod_cast hA0.ne') r 1
    simp only [Int.cast_natCast, mul_one] at this
    simp only [hf]
    rw [← this]
  have hshift : ∀ r : ℤ, f (r + e * h) =
      cexp (π * I * a * e ^ 2 * A / 4) * cexp (π * I * (a + e * A : ℤ) * (r : ℂ) ^ 2 / A) := by
    intro r
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (r - 1)
    have htc : ((r : ℂ) - 1) * r = t + t := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) ht
      push_cast at this
      linear_combination this
    have ht' : (t : ℂ) = ((r : ℂ) - 1) * r / 2 := by linear_combination (-1 / 2 : ℂ) * htc
    have hh0 : (h : ℂ) ≠ 0 := fun h0 ↦ hAc (by rw [hhc, h0, add_zero])
    simp only [hf]
    rw [← Complex.exp_add, ← cexp_add_int_mul _ (e * t - e * s * r)]
    congr 1
    push_cast
    rw [ht', hhc, hsc]
    field_simp
    ring
  have h1 := moeb_sum_shift A f hper (e * h)
  simp_rw [hshift, ← Finset.mul_sum] at h1
  rw [gaussQ_eq_sum_fin, gaussQ_eq_sum_fin]
  have h2 : ∑ r : Fin A, cexp (π * I * a * (((r : ℕ) : ℤ) : ℂ) ^ 2 / A) =
      ∑ r : Fin A, f ((r : ℕ) : ℤ) := rfl
  rw [h2, ← h1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- `g(2, p)·conj g(2, p) = p` for an odd prime `p`. -/
lemma gaussQ_two_mul_conj_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gaussQ 2 p * starRingEnd ℂ (gaussQ 2 p) = p := by
  have h0 := gaussQ_two_mul_prime_sq (p := p) (t := 1) hp2 (by simp)
  rw [mul_one] at h0
  rw [mul_conj]
  have h := congrArg normSq h0
  rw [map_pow] at h
  have hs : normSq ((ZMod.χ₄ (p : ZMod 4) : ℂ) * p) = (p : ℝ) ^ 2 := by
    have hodd := (Fact.out : p.Prime).odd_of_ne_two hp2
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    rcases h4 with h4 | h4
    · simp [ZMod.χ₄_nat_one_mod_four h4, normSq_mul, sq]
    · simp [ZMod.χ₄_nat_three_mod_four h4, normSq_mul, sq]
  rw [hs] at h
  have := (pow_left_inj₀ (normSq_nonneg _) (Nat.cast_nonneg p) two_ne_zero).1 h
  rw [this]
  push_cast
  rfl

/-- **The product of two Gauss sums at a prime**: for `C = 2N₁k₁ = 2N₂k₂ > 0` and a prime
`p > 2CN₁N₂`, `N₁N₂·g(p, 2k₁)·conj g(p, 2k₂) = C√(N₁N₂)·(N₁N₂ / p)`. -/
lemma gaussQ_mul_conj_prime {N1 N2 C k1 k2 : ℕ} (hN1 : 0 < N1) (hN2 : 0 < N2) (hC : 0 < C)
    (hk1 : C = 2 * N1 * k1) (hk2 : C = 2 * N2 * k2) {p : ℕ} [Fact p.Prime]
    (hpC : 2 * C * (N1 * N2) < p) :
    (N1 * N2 : ℂ) * gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) =
      C * (√((N1 : ℝ) * N2) : ℂ) * (quadraticChar (ZMod p) ((N1 * N2 : ℕ) : ℤ) : ℂ) := by
  have hp : p.Prime := Fact.out
  have hk10 : 0 < k1 := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hk1; omega
  have hk20 : 0 < k2 := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hk2; omega
  have hNN : 1 ≤ N1 * N2 := Nat.mul_pos hN1 hN2
  have hCp : 2 * C < p := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hNN) hpC
  have hLp : N1 * N2 < p := lt_of_le_of_lt (by nlinarith) hpC
  have hp2 : p ≠ 2 := by
    have : 2 ≤ C := by rw [hk1]; nlinarith
    omega
  have hp0 : 0 < p := hp.pos
  set χ := quadraticChar (ZMod p) with hχ
  have hnz : ∀ x : ℕ, 0 < x → x < p → ((x : ℤ) : ZMod p) ≠ 0 := by
    intro x hx hxC h
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hx h) (by omega)
  -- `g(p, 2k)·χ(k)·g(2, p) = (1 + i)√(kp)`
  have hone : ∀ k : ℕ, 0 < k → 2 * k < p →
      gaussQ p (2 * k) * ((χ (k : ℤ) : ℂ) * gaussQ 2 p) =
        (1 + I) * (√((k : ℝ) * p) : ℂ) := by
    intro k hk hkC
    have hcop : Nat.Coprime (2 * k) p := by
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd ↦ ?_)
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hmul := gaussQ_mul (A := 2 * k) ⟨k, by ring⟩ (by omega) hp0 hcop 1
    rw [one_mul, one_mul, show 2 * k * p = 2 * (k * p) by ring,
      gaussQ_one_two_mul (Nat.mul_pos hk hp0)] at hmul
    have htw := gaussQ_mul_prime hp2 (u := (k : ℤ)) (t := 1) (hnz k hk (by omega)) (by simp)
    rw [mul_one, mul_one] at htw
    push_cast at hmul htw ⊢
    rw [← htw, hmul]
  have hk1C : 2 * k1 ≤ C := by rw [hk1]; nlinarith
  have hk2C : 2 * k2 ≤ C := by rw [hk2]; nlinarith
  have e1 := hone k1 hk10 (by omega)
  have e2 := congrArg (starRingEnd ℂ) (hone k2 hk20 (by omega))
  simp only [map_mul, map_add, map_one, conj_I, Complex.conj_ofReal, map_intCast] at e2
  have hG := gaussQ_two_mul_conj_prime (p := p) hp2
  -- the Legendre symbols
  have hL := quadraticChar_sq_one (F := ZMod p) (a := (((N1 * N2 : ℕ) : ℤ) : ZMod p))
    (hnz _ (Nat.mul_pos hN1 hN2) hLp)
  have hχk : (χ (k1 : ℤ) : ℂ) * χ (k2 : ℤ) = χ ((N1 * N2 : ℕ) : ℤ) := by
    have hz : (C : ℤ) ^ 2 = 2 * 2 * ((k1 : ℤ) * k2) * ((N1 * N2 : ℕ) : ℤ) := by
      have h1 : (C : ℤ) = 2 * N1 * k1 := by exact_mod_cast hk1
      have h2 : (C : ℤ) = 2 * N2 * k2 := by exact_mod_cast hk2
      rw [sq]; nth_rewrite 1 [h1]; rw [h2]; push_cast; ring
    have hC2 := quadraticChar_sq_one' (F := ZMod p) (hnz C hC (by omega))
    have h2 := quadraticChar_sq_one (F := ZMod p) (a := ((2 : ℤ) : ZMod p))
      (by simpa using hnz 2 (by norm_num) (by omega))
    rw [← Int.cast_pow, hz] at hC2
    simp only [Int.cast_mul, map_mul] at hC2
    rw [← sq, h2, one_mul] at hC2
    have h4 : χ ((k1 : ℤ) : ZMod p) * χ ((k2 : ℤ) : ZMod p) * χ ((N1 * N2 : ℕ) : ℤ) = 1 := by
      rw [← hC2]
    have : χ (k1 : ℤ) * χ (k2 : ℤ) = χ ((N1 * N2 : ℕ) : ℤ) := by
      linear_combination χ ((N1 * N2 : ℕ) : ℤ) * h4 - χ (k1 : ℤ) * χ (k2 : ℤ) * hL
    exact_mod_cast this
  have hχ2 : ((χ ((N1 * N2 : ℕ) : ℤ) : ℂ)) ^ 2 = 1 := by exact_mod_cast hL
  -- the square roots
  have hsq : (2 * √((k1 : ℝ) * k2) * √((N1 : ℝ) * N2)) = C := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have : ((k1 : ℝ) * k2 * (N1 * N2)) = ((C : ℝ) / 2) ^ 2 := by
      have h1 : (C : ℝ) = 2 * N1 * k1 := by exact_mod_cast hk1
      have h2 : (C : ℝ) = 2 * N2 * k2 := by exact_mod_cast hk2
      rw [div_pow, sq, sq]
      nth_rewrite 1 [h1]; rw [h2]; ring
    rw [this, Real.sqrt_sq (by positivity)]
    ring
  have hroot : (√((k1 : ℝ) * p) : ℂ) * √((k2 : ℝ) * p) = p * √((k1 : ℝ) * k2) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      show (k1 : ℝ) * p * (k2 * p) = p ^ 2 * (k1 * k2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    push_cast; ring
  have hprod := congrArg₂ (· * ·) e1 e2
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have key : gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) *
      (χ ((N1 * N2 : ℕ) : ℤ) : ℂ) * p = 2 * p * √((k1 : ℝ) * k2) := by
    linear_combination hprod -
      gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) * p * hχk -
      gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) * (χ (k1 : ℤ) : ℂ) *
        (χ (k2 : ℤ) : ℂ) * hG + (1 - I ^ 2) * hroot - p * (√((k1 : ℝ) * k2) : ℂ) * I_sq
  have hsqC : ((2 * √((k1 : ℝ) * k2) * √((N1 : ℝ) * N2) : ℝ) : ℂ) = C := by
    rw [hsq]; push_cast; rfl
  push_cast at hsqC
  rw [← hsqC]
  have key2 : gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) =
      2 * √((k1 : ℝ) * k2) * χ ((N1 * N2 : ℕ) : ℤ) := by
    apply mul_right_cancel₀ hp0'
    linear_combination key * (χ ((N1 * N2 : ℕ) : ℤ) : ℂ) -
      (gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) * p) * hχ2
  have hNN : (N1 * N2 : ℂ) = (√((N1 : ℝ) * N2) : ℂ) * √((N1 : ℝ) * N2) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  rw [mul_assoc, key2, hNN]
  ring

lemma exists_two_mul_of_dvd {N C : ℕ} (h : 2 * (N : ℤ) ∣ C) : ∃ k : ℕ, C = 2 * N * k := by
  have h' : 2 * N ∣ C := by exact_mod_cast h
  exact h'

/-- `g(aN + εC, C) = N·e^{−πiaε²A/4}·g(a, A)`, `C = NA`, for odd `a`. -/
lemma twGauss_eq_mul_gaussQ {N : ℕ} (hN : 0 < N) {a : ℤ} (ha : Odd a) (e : ℤ) {C k : ℕ}
    (hC : 0 < C) (hk : C = 2 * N * k) :
    twGauss N a e C =
      N * (cexp (-(π * I * a * e ^ 2 * (2 * k : ℕ) / 4)) * gaussQ a (2 * k)) := by
  have hk0 : 0 < 2 * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · omega
  rw [twGauss_eq_gaussQ N hN a e C hC, ← gaussQ_add_mul_self ha ⟨k, by ring⟩ hk0 e,
    ← gaussQ_mul_scale _ N ⟨k, by ring⟩]
  congr 1
  · rw [hk]; push_cast; ring
  · rw [hk]; ring

/-- `IsCoprime a (8CN₁N₂)` for `ad − bC = 1` with `2N₁, 2N₂ ∣ C`. -/
lemma isCoprime_moeb {N1 N2 C k1 k2 : ℕ} (hk1 : C = 2 * N1 * k1) (hk2 : C = 2 * N2 * k2)
    {a b d : ℤ} (hdet : a * d - b * C = 1) :
    IsCoprime a ((8 * C * (N1 * N2) : ℕ) : ℤ) := by
  have hC : IsCoprime a (C : ℤ) := ⟨d, -b, by linarith⟩
  have h2 : IsCoprime a 2 := by
    refine ⟨d, -(b * N1 * k1), ?_⟩
    have : (C : ℤ) = 2 * N1 * k1 := by exact_mod_cast hk1
    rw [this] at hdet; linarith
  have h3 : IsCoprime a ((2 * C : ℤ) ^ 3) := (h2.mul_right hC).pow_right
  refine h3.of_isCoprime_of_dvd_right ⟨4 * (k1 * k2), ?_⟩
  have e1 : (C : ℤ) = 2 * N1 * k1 := by exact_mod_cast hk1
  have e2 : (C : ℤ) = 2 * N2 * k2 := by exact_mod_cast hk2
  have hCC : (C : ℤ) * C = 4 * (N1 * N2) * (k1 * k2) := by
    nth_rewrite 1 [e1]; rw [e2]; ring
  push_cast
  linear_combination (8 * C : ℤ) * hCC

/-- **The constant of the Möbius law as a Jacobi symbol**: for `c = C > 0`, `ad − bC = 1` and
`2N₁, 2N₂ ∣ C`, `K = e^{−πia(ε₁²C/N₁ − ε₂²C/N₂)/4}·(N₁N₂ / a)`. -/
theorem moebKpos_eq (N1 N2 : ℕ) (hN1 : 0 < N1) (hN2 : 0 < N2) (e1 e2 : ℤ) {a b d : ℤ} (C : ℕ)
    (hC : 0 < C) (hdet : a * d - b * C = 1) (hc1 : 2 * (N1 : ℤ) ∣ C)
    (hc2 : 2 * (N2 : ℤ) ∣ C) :
    moebKpos N1 N2 e1 e2 a C =
      cexp (-(π * I * a * (e1 ^ 2 * C / N1 - e2 ^ 2 * C / N2)) / 4) * moebChi N1 N2 a := by
  obtain ⟨k1, hk1⟩ := exists_two_mul_of_dvd hc1
  obtain ⟨k2, hk2⟩ := exists_two_mul_of_dvd hc2
  have hcop := isCoprime_moeb hk1 hk2 hdet
  have ha : Odd a := by
    have h2 : IsCoprime a 2 :=
      hcop.of_isCoprime_of_dvd_right ⟨4 * C * (N1 * N2), by push_cast; ring⟩
    rcases Int.even_or_odd a with ⟨j, hj⟩ | h
    · exfalso
      obtain ⟨u, v, huv⟩ := h2
      have : (2 : ℤ) ∣ 1 := ⟨u * j + v, by rw [← huv, hj]; ring⟩
      omega
    · exact h
  -- a prime `p ≡ a mod 8CN₁N₂`
  set m := 8 * C * (N1 * N2) with hm
  have : NeZero m := ⟨by positivity⟩
  have hunit : IsUnit ((a : ZMod m)) := by
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (fun z : ℤ ↦ (z : ZMod m)) huv
    have h1 : (u : ZMod m) * a = 1 := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        add_zero, Int.cast_one] at this
      exact this
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (2 * C * (N1 * N2))
  have := Fact.mk hp
  obtain ⟨t, ht⟩ : (m : ℤ) ∣ (p : ℤ) - a := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hpmod]
  have e1r : (C : ℤ) = 2 * N1 * k1 := by exact_mod_cast hk1
  have e2r : (C : ℤ) = 2 * N2 * k2 := by exact_mod_cast hk2
  have hpa1 : gaussQ a (2 * k1) = gaussQ p (2 * k1) := by
    rw [show (p : ℤ) = a + 2 * ((2 * k1 : ℕ) : ℤ) * (4 * N1 * (N1 * N2) * t) by
      rw [hm] at ht; push_cast at ht ⊢; rw [e1r] at ht; linarith, gaussQ_add]
  have hpa2 : gaussQ a (2 * k2) = gaussQ p (2 * k2) := by
    rw [show (p : ℤ) = a + 2 * ((2 * k2 : ℕ) : ℤ) * (4 * N2 * (N1 * N2) * t) by
      rw [hm] at ht; push_cast at ht ⊢; rw [e2r] at ht; linarith, gaussQ_add]
  have hG := gaussQ_mul_conj_prime hN1 hN2 hC hk1 hk2 (p := p) hpgt
  -- the Legendre symbol is `moebChi`
  have hchi : (quadraticChar (ZMod p) ((N1 * N2 : ℕ) : ℤ) : ℤ) = moebChi N1 N2 a := by
    have hodd : Odd p := hp.odd_of_ne_two (by
      have : 2 ≤ C := by rw [hk1]; nlinarith [Nat.pos_of_ne_zero (show k1 ≠ 0 by
        rintro rfl; simp at hk1; omega)]
      nlinarith [Nat.mul_pos hN1 hN2])
    rw [← legendreSym, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right _ hodd, moebChi]
    congr 1
    have h4 : ((4 * (N1 * N2) : ℕ) : ℤ) ∣ (p : ℤ) - a :=
      dvd_trans ⟨2 * C, by rw [hm]; push_cast; ring⟩ ⟨t, ht⟩
    have hmod : a % ((4 * (N1 * N2) : ℕ) : ℤ) = (p : ℤ) % ((4 * (N1 * N2) : ℕ) : ℤ) :=
      Int.ModEq.eq (Int.modEq_iff_dvd.2 h4)
    rw [hmod, Int.natAbs_natCast, ← Int.natCast_mod, Int.toNat_natCast]
  rw [moebKpos, twGauss_eq_mul_gaussQ hN1 ha e1 hC hk1, twGauss_eq_mul_gaussQ hN2 ha e2 hC hk2,
    hpa1, hpa2]
  simp only [map_mul, map_natCast, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-(π * I * a * e2 ^ 2 * (2 * k2 : ℕ) / 4)) =
      π * I * a * e2 ^ 2 * (2 * k2 : ℕ) / 4 := by
    simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, conj_I, map_intCast,
      map_natCast, map_pow, map_ofNat]
    ring
  rw [hconj, ← hchi]
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hs : (√((N1 : ℝ) * N2) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hN1c : (N1 : ℂ) ≠ 0 := by exact_mod_cast hN1.ne'
  have hN2c : (N2 : ℂ) ≠ 0 := by exact_mod_cast hN2.ne'
  have hexp : cexp (-(π * I * a * (e1 ^ 2 * C / N1 - e2 ^ 2 * C / N2)) / 4) =
      cexp (-(π * I * a * e1 ^ 2 * (2 * k1 : ℕ) / 4)) *
        cexp (π * I * a * e2 ^ 2 * (2 * k2 : ℕ) / 4) := by
    rw [← Complex.exp_add]
    congr 1
    have h1 : (C : ℂ) = 2 * N1 * k1 := by exact_mod_cast hk1
    have h2 : (C : ℂ) = 2 * N2 * k2 := by exact_mod_cast hk2
    have q1 : (e1 : ℂ) ^ 2 * C / N1 = e1 ^ 2 * (2 * k1) := by rw [h1]; field_simp
    have q2 : (e2 : ℂ) ^ 2 * C / N2 = e2 ^ 2 * (2 * k2) := by rw [h2]; field_simp
    push_cast
    rw [q1, q2]
    ring
  rw [hexp]
  have hre : (N1 : ℂ) * (cexp (-(π * I * a * e1 ^ 2 * (2 * k1 : ℕ) / 4)) * gaussQ p (2 * k1)) *
      ((N2 : ℂ) * (cexp (π * I * a * e2 ^ 2 * (2 * k2 : ℕ) / 4) *
        starRingEnd ℂ (gaussQ p (2 * k2)))) / (C * (√((N1 : ℝ) * N2) : ℂ)) =
      cexp (-(π * I * a * e1 ^ 2 * (2 * k1 : ℕ) / 4)) *
        cexp (π * I * a * e2 ^ 2 * (2 * k2 : ℕ) / 4) *
        ((N1 * N2 : ℂ) * gaussQ p (2 * k1) * starRingEnd ℂ (gaussQ p (2 * k2)) /
          (C * (√((N1 : ℝ) * N2) : ℂ))) := by ring
  rw [hre, hG]
  field_simp

/-! ### The multiplier as a function of `d` -/

/-- **`(N₁N₂ / a) = (N₁N₂ / d)`** for `ad − bc = 1` and `4N₁N₂ ∣ c`. -/
theorem moebChi_eq_of_det (N1 N2 : ℕ) (hN1 : 0 < N1) (hN2 : 0 < N2) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (hc : ((4 * (N1 * N2) : ℕ) : ℤ) ∣ c) :
    moebChi N1 N2 a = moebChi N1 N2 d := by
  set n : ℕ := 4 * (N1 * N2) with hn
  have hn0 : (0 : ℤ) < n := by positivity
  have hn4 : 4 ≤ n := by rw [hn]; nlinarith [Nat.mul_pos hN1 hN2]
  set x := (a % (n : ℤ)).toNat with hxd
  set y := (d % (n : ℤ)).toNat with hyd
  have hx : (x : ℤ) = a % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne')
  have hy : (y : ℤ) = d % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne')
  obtain ⟨k, hk⟩ := hc
  have hxy : (x * y) % n = 1 := by
    have h1 : ((x * y : ℕ) : ℤ) % n = 1 := by
      push_cast
      rw [hx, hy, ← Int.mul_emod, show a * d = 1 + n * (b * k) by rw [hk] at hdet; linarith,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by omega)
    exact_mod_cast h1
  have hodd : Odd (x * y) := by
    have h2 : 2 ∣ n := ⟨2 * (N1 * N2), by rw [hn]; ring⟩
    rw [Nat.odd_iff]
    have := Nat.mod_mod_of_dvd (x * y) h2
    rw [hxy] at this
    omega
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_mul] at hodd; exact absurd hodd (by decide)
  have hy0 : y ≠ 0 := fun h ↦ by rw [h, mul_zero] at hodd; exact absurd hodd (by decide)
  have hJ : jacobiSym (N1 * N2 : ℕ) x * jacobiSym (N1 * N2 : ℕ) y = 1 := by
    rw [← jacobiSym.mul_right' _ hx0 hy0, jacobiSym.mod_right _ hodd, Int.natAbs_natCast,
      ← hn, hxy, jacobiSym.one_right]
  rw [moebChi, moebChi]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]

/-- The phase `e^{−πia(ε₁²C/N₁ − ε₂²C/N₂)/4}` is `1` when `8N₁ ∣ ε₁²C` and `8N₂ ∣ ε₂²C`. -/
lemma moeb_phase_eq_one (N1 N2 : ℕ) (hN1 : 0 < N1) (hN2 : 0 < N2) (e1 e2 a : ℤ) (C : ℕ)
    (h1 : 8 * (N1 : ℤ) ∣ e1 ^ 2 * C) (h2 : 8 * (N2 : ℤ) ∣ e2 ^ 2 * C) :
    cexp (-(π * I * a * (e1 ^ 2 * C / N1 - e2 ^ 2 * C / N2)) / 4) = 1 := by
  obtain ⟨u1, hu1⟩ := h1
  obtain ⟨u2, hu2⟩ := h2
  have hN1c : (N1 : ℂ) ≠ 0 := by exact_mod_cast hN1.ne'
  have hN2c : (N2 : ℂ) ≠ 0 := by exact_mod_cast hN2.ne'
  have hu1c : (e1 : ℂ) ^ 2 * C = 8 * N1 * u1 := by exact_mod_cast hu1
  have hu2c : (e2 : ℂ) ^ 2 * C = 8 * N2 * u2 := by exact_mod_cast hu2
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(a * (u1 - u2)), ?_⟩
  rw [hu1c, hu2c]
  push_cast
  field_simp
  ring

/-- The multiplier of `Θ̂_w(0, ν)` on `Γ₀(4N₁N₂)` as a function of `(c, d)`: `1` for `c = 0`,
otherwise the Jacobi symbol `(N₁N₂ / ±d)`, with the sign of `c`. -/
def moebChiD (N1 N2 : ℕ) (c d : ℤ) : ℤ :=
  if c = 0 then 1 else moebChi N1 N2 (if 0 < c then d else -d)

/-- **The multiplier as a Jacobi symbol in `d`**: for `ad − bc = 1` with `2N₁, 2N₂, 4N₁N₂ ∣ c`
and `8Nᵢ ∣ εᵢ²c`, `moebK = (N₁N₂ / ±d)` (`moebChiD`). -/
theorem moebK_eq_moebChiD (N1 N2 : ℕ) (hN1 : 0 < N1) (hN2 : 0 < N2) (e1 e2 : ℤ)
    {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc1 : 2 * (N1 : ℤ) ∣ c) (hc2 : 2 * (N2 : ℤ) ∣ c)
    (hL : ((4 * (N1 * N2) : ℕ) : ℤ) ∣ c) (h1 : 8 * (N1 : ℤ) ∣ e1 ^ 2 * c)
    (h2 : 8 * (N2 : ℤ) ∣ e2 ^ 2 * c) :
    moebK N1 N2 e1 e2 a c = moebChiD N1 N2 c d := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hdet' : (-a) * (-d) - (-b) * ((-c).toNat : ℤ) = 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; linarith
    have hcn : (((-c).toNat : ℕ) : ℤ) = -c := Int.toNat_of_nonneg (by omega)
    simp only [moebK, moebChiD, show ¬ (0 < c) by omega, hc, hc.ne, ↓reduceIte]
    rw [moebKpos_eq N1 N2 hN1 hN2 e1 e2 _ (by omega) hdet' (by rw [hcn]; exact dvd_neg.2 hc1)
      (by rw [hcn]; exact dvd_neg.2 hc2),
      moeb_phase_eq_one N1 N2 hN1 hN2 e1 e2 _ _ (by rw [hcn]; simpa using h1)
        (by rw [hcn]; simpa using h2), one_mul,
      moebChi_eq_of_det N1 N2 hN1 hN2 hdet' (by rw [hcn]; exact dvd_neg.2 hL)]
  · simp [moebK, moebChiD]
  · have hcn : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hc.le
    have hdet' : a * d - b * (c.toNat : ℤ) = 1 := by rw [hcn]; exact hdet
    simp only [moebK, moebChiD, hc, hc.ne', ↓reduceIte]
    rw [moebKpos_eq N1 N2 hN1 hN2 e1 e2 _ (by omega) hdet' (by rw [hcn]; exact hc1)
      (by rw [hcn]; exact hc2),
      moeb_phase_eq_one N1 N2 hN1 hN2 e1 e2 _ _ (by rw [hcn]; exact h1) (by rw [hcn]; exact h2),
      one_mul, moebChi_eq_of_det N1 N2 hN1 hN2 hdet' (by rw [hcn]; exact hL)]

/-- **The Möbius law of `Θ̂_w` on `Γ₀(M)` with a Jacobi-symbol multiplier**: for even `N₁, N₂`,
the twist `ν = (ε₁/(2N₁), ε₂/(2N₂))` and `γ = (a b; c d) ∈ SL₂(ℤ)` with `2N₁, 2N₂, 4N₁N₂ ∣ c`
and `8Nᵢ ∣ εᵢ²c`, `Θ̂_w(0, ν; γτ) = (N₁N₂ / ±d)·(cτ + d)²·Θ̂_w(0, ν; τ)` (`moebChiD`; the sign
is that of `c`, and `1` for `c = 0`). -/
theorem thetaHatLin_moebius_chi (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (e1 e2 : ℤ) {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (hc1 : 2 * (N1 : ℤ) ∣ c) (hc2 : 2 * (N2 : ℤ) ∣ c) (hL : ((4 * (N1 * N2) : ℕ) : ℤ) ∣ c)
    (h81 : 8 * (N1 : ℤ) ∣ e1 ^ 2 * c) (h82 : 8 * (N2 : ℤ) ∣ e2 ^ 2 * c) (τ : ℂ)
    (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) ((a * τ + b) / (c * τ + d)) =
      moebChiD N1 N2 c d * (c * τ + d) ^ 2 *
        thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) τ := by
  rw [thetaHatLin_moebius N1 N2 hN1 hN2 h1 h2 w e1 e2 hdet hc1 hc2 τ hτ,
    moebK_eq_moebChiD N1 N2 (Nat.pos_of_ne_zero (NeZero.ne N1))
      (Nat.pos_of_ne_zero (NeZero.ne N2)) e1 e2 hdet hc1 hc2 hL h81 h82]
  ring

/-- `(N₁N₂ / x)` depends only on `x mod 4N₁N₂`. -/
lemma moebChi_congr (N1 N2 : ℕ) {x y : ℤ} (h : x % ((4 * (N1 * N2) : ℕ) : ℤ) =
    y % ((4 * (N1 * N2) : ℕ) : ℤ)) : moebChi N1 N2 x = moebChi N1 N2 y := by
  rw [moebChi, moebChi, h]

/-- **Multiplicativity**: `(N₁N₂ / xy) = (N₁N₂ / x)(N₁N₂ / y)` for odd `x, y`. -/
theorem moebChi_mul (N1 N2 : ℕ) (hN1 : 0 < N1) (hN2 : 0 < N2) {x y : ℤ} (hx : Odd x)
    (hy : Odd y) : moebChi N1 N2 (x * y) = moebChi N1 N2 x * moebChi N1 N2 y := by
  set n : ℕ := 4 * (N1 * N2) with hn
  have hn0 : (0 : ℤ) < n := by positivity
  have h2n : (2 : ℤ) ∣ n := ⟨2 * (N1 * N2), by rw [hn]; push_cast; ring⟩
  set X := (x % (n : ℤ)).toNat with hXd
  set Y := (y % (n : ℤ)).toNat with hYd
  have hX : (X : ℤ) = x % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne')
  have hY : (Y : ℤ) = y % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne')
  have hoddm : ∀ z : ℤ, Odd z → Odd (z % n) := by
    intro z hz
    rw [Int.odd_iff] at hz ⊢
    rw [Int.emod_emod_of_dvd _ h2n]
    exact hz
  have hXo : Odd X := by
    have := hoddm x hx; rw [← hX] at this; exact_mod_cast this
  have hYo : Odd Y := by
    have := hoddm y hy; rw [← hY] at this; exact_mod_cast this
  have hX0 : X ≠ 0 := fun h ↦ by rw [h] at hXo; exact absurd hXo (by decide)
  have hY0 : Y ≠ 0 := fun h ↦ by rw [h] at hYo; exact absurd hYo (by decide)
  have hXY : (X * Y) % n = ((x * y) % (n : ℤ)).toNat := by
    have h1 : (((X * Y) % n : ℕ) : ℤ) = (x * y) % n := by
      push_cast; rw [hX, hY, ← Int.mul_emod]
    rw [← h1, Int.toNat_natCast]
  rw [moebChi, moebChi, moebChi, ← hn, ← hXd, ← hYd, ← hXY, ← jacobiSym.mul_right' _ hX0 hY0,
    jacobiSym.mod_right _ (hXo.mul hYo), Int.natAbs_natCast]

end QSeries.IndefTwo
