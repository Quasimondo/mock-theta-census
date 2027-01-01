module

public import MockTheta.Z2RogersInt
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-!
# v261 Theorem 293 in certificate form: no zero of `𝒲_{[h]}` on the circle

Let `h = r·ℓ^a` (`ℓ` prime, `a ≥ 1`, `h ≥ 3`) and `p` a primitive `h`-th root of unity. If, in every
commutative ring with `ℓ = 0`, `Φ_r(x) = 0`, `xu = 1`, the equations `𝒲_{[r]}(t; x) = 0` and
`t^{(r−1)/2}𝒲_{[r]}(1/t; u) = 0` force `1 = 0` (`n1_Cert r ℓ`), then `𝒲_{[h]}(T; p) ≠ 0` on
`|T| = 1` (`n1_noZero`).

This is the argument of Theorem 293 of v261 with the prime ideal `𝔓 ∋ ℓ` replaced by the ring
`ℤ̄ ⧸ (ℓ) ⧸ (Φ_r(p))` (`ℤ̄` the algebraic integers in `ℂ`): it is nonzero because `1/ℓ ∉ ℤ̄` and
`Φ_r(p)^{ℓ^a} ≡ Φ_r(p^{ℓ^a}) = 0` modulo `ℓ` (Frobenius); there `p^r = 1`, so Lemma P354 (ii) (the
coefficients `c_n`, `n > (r − 1)/2`, contain the factor `1 − p^r`) reduces `𝒲_{[h]}` to
`𝒲_{[r]}`. The certificate `n1_Cert r ℓ` is the statement `ℓ ∤ N_r` in the form of a Bezout
identity; `n1_cert_of_int` derives it from an integer `M` in the ideal `(A_r, B_r, Φ_r)`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.N1

/-! ### The amplitude over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R]

/-- `c_n = (−1)ⁿ p^{n(n+1)} (p; p²)_n` over a commutative ring. -/
def n1_c (p : R) (n : ℕ) : R := (-1) ^ n * p ^ (n * (n + 1)) * (p; p ^ 2)_n

/-- `𝒲_{[h]}(T; p) = Σ_{n ≤ (h−1)/2} c_n Tⁿ` over a commutative ring. -/
def n1_W (h : ℕ) (p T : R) : R := ∑ n ∈ range ((h - 1) / 2 + 1), n1_c p n * T ^ n

/-- The reversed amplitude `B_r(T) = Σ_{n ≤ d} c_n(u) T^{d−n}`, `d = (r − 1)/2`; with `u = 1/p`
it is `T^d 𝒲_{[r]}(1/T; 1/p)`. -/
def n1_B (r : ℕ) (u T : R) : R := ∑ n ∈ range ((r - 1) / 2 + 1), n1_c u n * T ^ ((r - 1) / 2 - n)

lemma n1_c_map {S : Type*} [CommRing S] (f : R →+* S) (p : R) (n : ℕ) :
    f (n1_c p n) = n1_c (f p) n := by
  simp [n1_c, map_qPochhammer]

lemma n1_W_map {S : Type*} [CommRing S] (f : R →+* S) (h : ℕ) (p T : R) :
    f (n1_W h p T) = n1_W h (f p) (f T) := by
  simp [n1_W, map_sum, n1_c_map]

/-- Lemma P354 (ii): for `n > d`, `1 − p^{2d+1}` divides `c_n`. -/
lemma n1_c_dvd (p : R) {d n : ℕ} (hdn : d < n) : 1 - p ^ (2 * d + 1) ∣ n1_c p n := by
  refine Dvd.dvd.mul_left ?_ _
  rw [qPochhammer]
  have : 1 - p * (p ^ 2) ^ d = 1 - p ^ (2 * d + 1) := by ring
  exact this ▸ dvd_prod_of_mem _ (mem_range.2 hdn)

/-- `𝒲_{[h]} ≡ 𝒲_{[r]}` modulo `1 − p^r`, for odd `r ≤ h`. -/
lemma n1_W_sub_dvd (p T : R) {r h : ℕ} (hr : Odd r) (hrh : r ≤ h) :
    1 - p ^ r ∣ n1_W h p T - n1_W r p T := by
  obtain ⟨d, rfl⟩ := hr
  have hd : (2 * d + 1 - 1) / 2 = d := by omega
  rw [n1_W, n1_W, hd, ← sum_range_add_sum_Ico _ (show d + 1 ≤ (h - 1) / 2 + 1 by omega),
    add_sub_cancel_left]
  exact dvd_sum fun n hn ↦ (n1_c_dvd p (by rw [mem_Ico] at hn; omega)).mul_right _

/-- With `tv = 1`: `B_r(u; t) = t^d 𝒲_{[r]}(v; u)`. -/
lemma n1_B_eq (r : ℕ) {u t v : R} (htv : t * v = 1) :
    n1_B r u t = t ^ ((r - 1) / 2) * n1_W r u v := by
  rw [n1_B, n1_W, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn : n ≤ (r - 1) / 2 := by rw [mem_range] at hn; omega
  have : t ^ ((r - 1) / 2) = t ^ ((r - 1) / 2 - n) * t ^ n := by rw [← pow_add]; congr 1; omega
  rw [this, show t ^ ((r - 1) / 2 - n) * t ^ n * (n1_c u n * v ^ n) =
    n1_c u n * t ^ ((r - 1) / 2 - n) * (t * v) ^ n by ring, htv, one_pow, mul_one]

/-- `Φ_r(x)`, the cyclotomic polynomial over `ℤ` evaluated in a commutative ring. -/
def n1_ev (r : ℕ) (x : R) : R := (cyclotomic r ℤ).eval₂ (Int.castRingHom R) x

lemma n1_ev_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (x : R) :
    f (n1_ev r x) = n1_ev r (f x) := by
  rw [n1_ev, hom_eval₂, RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]; rfl

/-- `Φ_r(x) = 0` gives `x^r = 1`. -/
lemma n1_pow_eq_one {x : R} {r : ℕ} (hΦ : n1_ev r x = 0) : x ^ r = 1 := by
  obtain ⟨q, hq⟩ := cyclotomic.dvd_X_pow_sub_one r ℤ
  have := congrArg (eval₂ (Int.castRingHom R) x) hq
  rw [eval₂_mul, ← n1_ev, hΦ, zero_mul, eval₂_sub, eval₂_X_pow, eval₂_one] at this
  exact sub_eq_zero.1 this

end Ring

lemma n1_W_eq_zf (h : ℕ) (p T : ℂ) : n1_W h p T = Z2.zf_W h p T := rfl

/-! ### The certificate and the criterion -/

/-- **The certificate** for the cofactor `r` and the prime `ℓ`: in every commutative ring with
`ℓ = 0`, `Φ_r(x) = 0` and `xu = 1`, `𝒲_{[r]}(t; x) = 0` and `B_r(u; t) = 0` give `1 = 0`. It says
that `A_r`, `B_r` have no common root over any field of characteristic `ℓ`, i.e. `ℓ ∤ N_r`. -/
def n1_Cert (r ℓ : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] (x u t : R), (ℓ : R) = 0 → n1_ev r x = 0 →
    x * u = 1 → n1_W r x t = 0 → n1_B r u t = 0 → (1 : R) = 0

/-- A certificate from an integer `M` prime to `ℓ` that vanishes whenever the equations hold. -/
lemma n1_cert_of_int {r ℓ : ℕ} (M : ℕ) (hM : Nat.Coprime M ℓ)
    (hcert : ∀ (R : Type) [CommRing R] (x u t : R), n1_ev r x = 0 →
      x * u = 1 → n1_W r x t = 0 → n1_B r u t = 0 → (M : R) = 0) : n1_Cert r ℓ := by
  intro R _ x u t hℓ hΦ hxu hA hB
  have hM0 := hcert R x u t hΦ hxu hA hB
  have e : ((Nat.gcd M ℓ : ℕ) : ℤ) = M * Nat.gcdA M ℓ + ℓ * Nat.gcdB M ℓ := Nat.gcd_eq_gcd_ab M ℓ
  rw [hM, Nat.cast_one] at e
  have := congrArg (Int.cast : ℤ → R) e
  push_cast at this
  rw [this, hM0, hℓ]; ring

/-- The case `r = 1`: `𝒲_{[1]} = 1`. -/
lemma n1_cert_one (ℓ : ℕ) : n1_Cert 1 ℓ := by
  intro R _ x u t _ _ _ hA _
  simpa [n1_W, n1_c] using hA

/-- `1/ℓ` is not an algebraic integer. -/
lemma n1_not_int_inv {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ IsIntegral ℤ ((ℓ : ℂ)⁻¹) := by
  have := Z2.zf_not_int hℓ.ne_zero (N := 1) hℓ.not_dvd_one
  rwa [Nat.cast_one, one_div] at this

/-- **Theorem 293** (v261), in certificate form: if `n1_Cert r ℓ`, then `𝒲_{[h]}(T; p) ≠ 0` for
`h = r ℓ^a ≥ 3`, `r` odd, `|T| = 1` and `p` a primitive `h`-th root of unity. -/
theorem n1_noZero {r ℓ a : ℕ} (hℓ : ℓ.Prime) (hr : Odd r) (h3 : 3 ≤ r * ℓ ^ a)
    (hC : n1_Cert r ℓ) {p : ℂ} (hp : IsPrimitiveRoot p (r * ℓ ^ a)) {T : ℂ} (hTn : ‖T‖ = 1) :
    Z2.zf_W (r * ℓ ^ a) p T ≠ 0 := by
  intro hT
  set h := r * ℓ ^ a with hh
  have hr0 : 0 < r := hr.pos
  have hL0 : 0 < ℓ ^ a := pow_pos hℓ.pos a
  have hrh : r ≤ h := Nat.le_mul_of_pos_right r hL0
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by omega)
  obtain ⟨hTi, hTi'⟩ := Z2.zf_circle_int hp h3 hTn hT
  have hT' := Z2.zf_W_conj hpn hTn hT
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hT0 : T ≠ 0 := by rintro rfl; simp at hTn
  -- the ring of algebraic integers
  set S := integralClosure ℤ ℂ
  let P : S := ⟨p, hpi⟩
  let Pi : S := ⟨p⁻¹, hpi'⟩
  let TT : S := ⟨T, hTi⟩
  let Ti : S := ⟨T⁻¹, hTi'⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hPPi : P * Pi = 1 := hval (by simp [P, Pi, mul_inv_cancel₀ hp0])
  have hTTi : TT * Ti = 1 := hval (by simp [TT, Ti, mul_inv_cancel₀ hT0])
  have hWS : n1_W h P TT = 0 := hval (by
    rw [show S.val (n1_W h P TT) = n1_W h p T from n1_W_map S.val.toRingHom h P TT]; exact hT)
  have hWS' : n1_W h Pi Ti = 0 := hval (by
    rw [show S.val (n1_W h Pi Ti) = n1_W h p⁻¹ T⁻¹ from n1_W_map S.val.toRingHom h Pi Ti]
    exact hT')
  -- `Φ_r(p^{ℓ^a}) = 0`
  have hprim : IsPrimitiveRoot (p ^ ℓ ^ a) r := by
    have := hp.pow_of_dvd hL0.ne' (Dvd.intro_left r rfl)
    rwa [hh, Nat.mul_div_cancel _ hL0] at this
  have hΦS : n1_ev r (P ^ ℓ ^ a) = 0 := by
    apply hval
    rw [show (S.val : S → ℂ) (n1_ev r (P ^ ℓ ^ a)) = n1_ev r (S.val (P ^ ℓ ^ a)) from
      n1_ev_map S.val.toRingHom r _]
    have := (hprim.isRoot_cyclotomic hr0).eq_zero
    rw [← map_cyclotomic r (Int.castRingHom ℂ), eval_map] at this
    simpa [n1_ev] using this
  -- the quotient by `ℓ`
  set I : Ideal S := Ideal.span {(ℓ : S)}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 h1
    apply n1_not_int_inv hℓ
    have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have := congrArg (S.val : S → ℂ) hs
    simp only [map_mul, map_natCast, map_one] at this
    rw [inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact this)]
    exact s.2
  set R0 := S ⧸ I
  have : Nontrivial R0 := Ideal.Quotient.nontrivial_iff.2 hI
  have hℓR0 : ((ℓ : ℕ) : R0) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have : CharP R0 ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 hℓR0
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set π0 := Ideal.Quotient.mk I
  set φ : R0 := n1_ev r (π0 P)
  have hφnil : φ ^ ℓ ^ a = 0 := by
    have e := n1_ev_map (iterateFrobenius R0 ℓ a) r (π0 P)
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← n1_ev_map π0 r (P ^ ℓ ^ a), hΦS,
      map_zero] at e
    exact e
  -- the quotient by `Φ_r(p)`
  set J : Ideal R0 := Ideal.span {φ}
  have hJ : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : R0) ∈ J := htop ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h1
    have : (w * φ) ^ ℓ ^ a = 1 := by rw [hw, one_pow]
    rw [mul_pow, hφnil, mul_zero] at this
    exact zero_ne_one this
  set R1 := R0 ⧸ J
  have : Nontrivial R1 := Ideal.Quotient.nontrivial_iff.2 hJ
  set π1 := Ideal.Quotient.mk J
  set f : S →+* R1 := π1.comp π0
  have hΦ1 : n1_ev r (f P) = 0 := by
    rw [show f P = π1 (π0 P) from rfl, ← n1_ev_map]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hℓ1 : ((ℓ : ℕ) : R1) = 0 := by rw [← map_natCast π1, hℓR0, map_zero]
  have hx1 : f P * f Pi = 1 := by rw [← map_mul, hPPi, map_one]
  have hxr : f P ^ r = 1 := n1_pow_eq_one hΦ1
  have hur : f Pi ^ r = 1 := by
    have : (f P * f Pi) ^ r = 1 := by rw [hx1, one_pow]
    rwa [mul_pow, hxr, one_mul] at this
  -- reduction to `𝒲_{[r]}`
  have hA : n1_W r (f P) (f TT) = 0 := by
    obtain ⟨y, hy⟩ := n1_W_sub_dvd P TT hr hrh
    have := congrArg f hy
    rw [map_sub, hWS, map_mul, map_sub, map_pow, map_one, hxr, sub_self, zero_mul, map_zero,
      zero_sub, n1_W_map] at this
    exact neg_eq_zero.1 this
  have hA' : n1_W r (f Pi) (f Ti) = 0 := by
    obtain ⟨y, hy⟩ := n1_W_sub_dvd Pi Ti hr hrh
    have := congrArg f hy
    rw [map_sub, hWS', map_mul, map_sub, map_pow, map_one, hur, sub_self, zero_mul, map_zero,
      zero_sub, n1_W_map] at this
    exact neg_eq_zero.1 this
  have hB : n1_B r (f Pi) (f TT) = 0 := by
    rw [n1_B_eq r (v := f Ti) (by rw [← map_mul, hTTi, map_one]), hA', mul_zero]
  exact zero_ne_one (hC R1 (f P) (f Pi) (f TT) hℓ1 hΦ1 hx1 hA hB).symm

end MockTheta.N1

end
