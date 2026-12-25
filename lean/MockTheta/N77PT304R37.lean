module

public import MockTheta.N77PT304Tab
import Mathlib.Tactic

/-!
# v273 Theorem 304: `g_3 = g_7 = 2`, and the whole theorem

`R_3 ≡ 2` and `R_7 ≡ −676 − 478ρ² − 266ρ³ − 266ρ⁴ − 478ρ⁵` modulo `Φ_r` (Mathlib's sign of the
resultant; the text has `R_3 = −2`), by pseudo-remainder chains with Mathlib's resultant lemmas
(`resultant_add_mul_left`, `resultant_C_mul_left`, `resultant_add_left_deg`, `resultant_comm`,
`resultant_C_left`); then the traces and `g_3`, `g_7` are computed.
-/

@[expose] public section

open Polynomial Finset QSeries.KronList QSeries.RamanujanSum MockTheta.Z2 MockTheta.N1
open scoped Nat

namespace MockTheta.N77

/-- A nonzero integer polynomial of degree `< φ(r)` does not vanish at a primitive `r`-th root of
unity. -/
lemma n77_pp_lp_eval_ne_zero {r : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) (hr : 0 < r)
    (L : List ℤ) (hL : L.length ≤ φ r) (hne : L.any (· != 0) = true) :
    (lp L).eval₂ (Int.castRingHom ℂ) ρ ≠ 0 := by
  intro h
  have hdvd : cyclotomic r ℤ ∣ lp L := by
    rw [cyclotomic_eq_minpoly hρ hr]
    exact minpoly.isIntegrallyClosed_dvd (hρ.isIntegral hr)
      (by rwa [aeval_def, algebraMap_int_eq])
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd (by
    rw [natDegree_cyclotomic]
    have := natDegree_lp_le L
    have := Nat.totient_pos.2 hr
    omega)
  simp only [List.any_eq_true, bne_iff_ne] at hne
  obtain ⟨a, ha, ha0⟩ := hne
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := congrArg (fun p ↦ p.coeff i) h0
  exact ha0 (by simpa [coeff_lp, hi] using this)

/-- Two integer polynomials of degree `< φ(r)` with the same value at a primitive `r`-th root of
unity are equal. -/
lemma n77_pp_eq_of_aeval {r : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) (hr : 0 < r) {p q : ℤ[X]}
    (hp : p.natDegree < φ r) (hq : q.natDegree < φ r) (h : aeval ρ p = aeval ρ q) : p = q := by
  have hdvd : cyclotomic r ℤ ∣ p - q := by
    rw [cyclotomic_eq_minpoly hρ hr]
    exact minpoly.isIntegrallyClosed_dvd (hρ.isIntegral hr) (by rw [map_sub, h, sub_self])
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd (by
    rw [natDegree_cyclotomic]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp hq))
  exact sub_eq_zero.1 h0

/-- `R_7(ρ)` in coordinates, by a pseudo-remainder chain with Mathlib's resultant lemmas. -/
theorem n77_pp_res7 {ρ : ℂ} (hρ : IsPrimitiveRoot ρ 7) :
    resultant (zf_Apol 3 ρ) (zf_Bpol 3 (ρ ^ 6)) 3 3 =
      (-478*ρ^5 - 266*ρ^4 - 266*ρ^3 - 478*ρ^2 - 676) := by
  have hΦ : 1 + ρ + ρ ^ 2 + ρ ^ 3 + ρ ^ 4 + ρ ^ 5 + ρ ^ 6 = 0 := by
    have := hρ.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  have hΦX : (1 + C ρ + C ρ ^ 2 + C ρ ^ 3 + C ρ ^ 4 + C ρ ^ 5 + C ρ ^ 6 : ℂ[X]) = 0 := by
    have := congrArg (C : ℂ → ℂ[X]) hΦ
    simpa only [map_add, map_pow, map_one, map_zero] using this
  have hAe : zf_Apol 3 ρ = C (n1_c ρ 0) + C (n1_c ρ 1) * X + C (n1_c ρ 2) * X ^ 2 +
      C (n1_c ρ 3) * X ^ 3 := by
    simp only [zf_Apol, sum_range_succ, sum_range_zero, zf_cR, n1_c]; ring
  have hBe : zf_Bpol 3 (ρ ^ 6) = C (n1_c (ρ ^ 6) 0) * X ^ 3 + C (n1_c (ρ ^ 6) 1) * X ^ 2 +
      C (n1_c (ρ ^ 6) 2) * X + C (n1_c (ρ ^ 6) 3) := by
    simp only [zf_Bpol, sum_range_succ, sum_range_zero, zf_cR, n1_c]; ring
  set A1 : ℂ[X] := C (-6) + C (-3*ρ^5 - 6*ρ^4 - ρ^3 - 6*ρ^2 - ρ - 4) * X +
    C (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) * X ^ 2 with hA1
  set B1 : ℂ[X] := C (-18*ρ^5 + 39*ρ^4 - 21*ρ^3 + 18*ρ^2 + 4*ρ - 15) + C (-66*ρ^5 - 27*ρ^4 -
      75*ρ^3 - 40*ρ^2 - 34*ρ - 73) * X with hB1
  set q : ℂ[X] := C (11*ρ^5 + 3*ρ^4 + 7*ρ^3 + 10*ρ^2 + 3*ρ + 8) + C (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 -
      4*ρ^2 - ρ - 6) * X with hq
  set q2 : ℂ[X] := C (272*ρ^5 + 328*ρ^4 - 180*ρ^3 + 402*ρ^2 - 94*ρ + 406) + C (537*ρ^5 + 130*ρ^4 +
      382*ρ^3 + 250*ρ^2 + 147*ρ + 542) * X with hq2
  have e1 : zf_Apol 3 ρ = A1 + zf_Bpol 3 (ρ ^ 6) * C (-ρ^5 - ρ^4 + ρ^3 - ρ^2 + ρ + 1) := by
    rw [hAe, hBe, hA1]
    simp only [n1_c, qPochhammer, prod_range_succ, prod_range_zero, map_add, map_sub, map_mul,
        map_pow, map_neg, map_one, map_ofNat, one_mul, mul_one, pow_zero, pow_one]
    linear_combination
      (X^3*(C ρ)^15 - 2*X^3*(C ρ)^14 + X^3*(C ρ)^13 - X^3*(C ρ)^12 + 2*X^3*(C ρ)^11 - 2*X^3*(C
        ρ)^10 + 2*X^3*(C ρ)^9 - X^3*(C ρ)^7 - X^3*(C ρ)^6 + 2*X^3*(C ρ)^4 - 2*X^3*(C ρ)^3 +
        2*X^3*(C ρ)^2 - X^3 + X^2*(C ρ)^17 - 2*X^2*(C ρ)^15 + 2*X^2*(C ρ)^14 - 2*X^2*(C ρ)^13 +
        X^2*(C ρ)^10 + 2*X^2*(C ρ)^9 - 4*X^2*(C ρ)^8 + 4*X^2*(C ρ)^7 - 2*X^2*(C ρ)^6 - X^2*(C ρ)^5
        + X^2*(C ρ)^4 - X^2*(C ρ)^3 + 3*X^2*(C ρ)^2 - 5*X^2*(C ρ) + 6*X^2 + X*(C ρ)^59 - 2*X*(C
        ρ)^57 + 2*X*(C ρ)^56 - 2*X*(C ρ)^55 + X*(C ρ)^52 + 2*X*(C ρ)^51 - 4*X*(C ρ)^50 + 4*X*(C
        ρ)^49 - 2*X*(C ρ)^48 - X*(C ρ)^47 + X*(C ρ)^45 + 2*X*(C ρ)^44 - 4*X*(C ρ)^43 + 4*X*(C
        ρ)^42 - 3*X*(C ρ)^41 - X*(C ρ)^40 + 2*X*(C ρ)^39 - X*(C ρ)^38 + 4*X*(C ρ)^37 - 4*X*(C
        ρ)^36 + 4*X*(C ρ)^35 - 3*X*(C ρ)^34 - 3*X*(C ρ)^33 + 4*X*(C ρ)^32 - 3*X*(C ρ)^31 + 4*X*(C
        ρ)^30 - 3*X*(C ρ)^29 + 4*X*(C ρ)^28 - 3*X*(C ρ)^27 - 3*X*(C ρ)^26 + 4*X*(C ρ)^25 - 3*X*(C
        ρ)^24 + 4*X*(C ρ)^23 - 3*X*(C ρ)^22 + 4*X*(C ρ)^21 - 3*X*(C ρ)^20 - 3*X*(C ρ)^19 + 4*X*(C
        ρ)^18 - 3*X*(C ρ)^17 + 4*X*(C ρ)^16 - 3*X*(C ρ)^15 + 4*X*(C ρ)^14 - 3*X*(C ρ)^13 - 3*X*(C
        ρ)^12 + 4*X*(C ρ)^11 - 3*X*(C ρ)^10 + 4*X*(C ρ)^9 - 3*X*(C ρ)^8 + 4*X*(C ρ)^7 - 3*X*(C
        ρ)^6 - 3*X*(C ρ)^5 + 4*X*(C ρ)^4 - 3*X*(C ρ)^3 + 4*X*(C ρ)^2 - 3*X*(C ρ) + 4*X + (C ρ)^125
        - 2*(C ρ)^123 + 2*(C ρ)^122 - 2*(C ρ)^121 + (C ρ)^118 + 2*(C ρ)^117 - 4*(C ρ)^116 + 4*(C
        ρ)^115 - 2*(C ρ)^114 - (C ρ)^113 + (C ρ)^111 + 2*(C ρ)^110 - 4*(C ρ)^109 + 4*(C ρ)^108 -
        3*(C ρ)^107 - (C ρ)^106 + 2*(C ρ)^105 - (C ρ)^104 + 4*(C ρ)^103 - 4*(C ρ)^102 + 4*(C
        ρ)^101 - 3*(C ρ)^100 - 3*(C ρ)^99 + 4*(C ρ)^98 - 3*(C ρ)^97 + 4*(C ρ)^96 - 4*(C ρ)^95 +
        4*(C ρ)^94 - (C ρ)^93 - 5*(C ρ)^92 + 6*(C ρ)^91 - 3*(C ρ)^90 + 4*(C ρ)^89 - 4*(C ρ)^88 +
        2*(C ρ)^87 + (C ρ)^86 - 7*(C ρ)^85 + 6*(C ρ)^84 - 2*(C ρ)^83 + 4*(C ρ)^82 - 4*(C ρ)^81 +
        2*(C ρ)^80 + (C ρ)^79 - 7*(C ρ)^78 + 7*(C ρ)^77 - 2*(C ρ)^76 + 2*(C ρ)^75 - 2*(C ρ)^74 +
        (C ρ)^72 - 7*(C ρ)^71 + 7*(C ρ)^70 - 7*(C ρ)^64 + 7*(C ρ)^63 - 7*(C ρ)^57 + 7*(C ρ)^56 -
        7*(C ρ)^50 + 7*(C ρ)^49 - 7*(C ρ)^43 + 7*(C ρ)^42 - 7*(C ρ)^36 + 7*(C ρ)^35 - 7*(C ρ)^29 +
        7*(C ρ)^28 - 7*(C ρ)^22 + 7*(C ρ)^21 - 7*(C ρ)^15 + 7*(C ρ)^14 - 7*(C ρ)^8 + 7*(C ρ)^7 -
        7*(C ρ) + 7) * hΦX
  have e2 : C ((-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) ^ 2) * zf_Bpol 3 (ρ ^ 6) = B1 + A1 * q := by
    rw [hBe, hA1, hB1, hq]
    simp only [n1_c, qPochhammer, prod_range_succ, prod_range_zero, map_add, map_sub, map_mul,
        map_pow, map_neg, map_one, map_ofNat, one_mul, mul_one, pow_zero, pow_one]
    linear_combination
      (9*X^2*(C ρ)^22 + 15*X^2*(C ρ)^21 + 10*X^2*(C ρ)^20 + 14*X^2*(C ρ)^19 - X^2*(C ρ)^18 +
        21*X^2*(C ρ)^17 - 7*X^2*(C ρ)^16 - 32*X^2*(C ρ)^15 + 10*X^2*(C ρ)^14 - 41*X^2*(C ρ)^13 +
        39*X^2*(C ρ)^12 - 58*X^2*(C ρ)^11 + 19*X^2*(C ρ)^10 + 19*X^2*(C ρ)^9 - 37*X^2*(C ρ)^8 +
        47*X^2*(C ρ)^7 - 65*X^2*(C ρ)^6 + 75*X^2*(C ρ)^5 - 34*X^2*(C ρ)^4 + 18*X^2*(C ρ)^3 +
        26*X^2*(C ρ)^2 - 8*X^2*(C ρ) + 24*X^2 + 9*X*(C ρ)^64 + 15*X*(C ρ)^63 + 10*X*(C ρ)^62 +
        14*X*(C ρ)^61 - X*(C ρ)^60 + 21*X*(C ρ)^59 - 7*X*(C ρ)^58 - 32*X*(C ρ)^57 + 10*X*(C ρ)^56
        - 41*X*(C ρ)^55 + 39*X*(C ρ)^54 - 58*X*(C ρ)^53 + 19*X*(C ρ)^52 + 19*X*(C ρ)^51 - 37*X*(C
        ρ)^50 + 47*X*(C ρ)^49 - 65*X*(C ρ)^48 + 75*X*(C ρ)^47 - 67*X*(C ρ)^46 + 4*X*(C ρ)^45 +
        9*X*(C ρ)^44 - 51*X*(C ρ)^43 + 48*X*(C ρ)^42 - 86*X*(C ρ)^41 + 82*X*(C ρ)^40 - 26*X*(C
        ρ)^39 + 9*X*(C ρ)^38 + 60*X*(C ρ)^37 - 76*X*(C ρ)^36 + 105*X*(C ρ)^35 - 84*X*(C ρ)^34 +
        56*X*(C ρ)^33 - 21*X*(C ρ)^32 - 28*X*(C ρ)^31 + 84*X*(C ρ)^30 - 112*X*(C ρ)^29 + 105*X*(C
        ρ)^28 - 84*X*(C ρ)^27 + 56*X*(C ρ)^26 - 21*X*(C ρ)^25 - 28*X*(C ρ)^24 + 84*X*(C ρ)^23 -
        112*X*(C ρ)^22 + 105*X*(C ρ)^21 - 84*X*(C ρ)^20 + 56*X*(C ρ)^19 - 21*X*(C ρ)^18 - 28*X*(C
        ρ)^17 + 84*X*(C ρ)^16 - 112*X*(C ρ)^15 + 105*X*(C ρ)^14 - 84*X*(C ρ)^13 + 56*X*(C ρ)^12 -
        21*X*(C ρ)^11 - 28*X*(C ρ)^10 + 84*X*(C ρ)^9 - 112*X*(C ρ)^8 + 105*X*(C ρ)^7 - 84*X*(C
        ρ)^6 + 56*X*(C ρ)^5 + 12*X*(C ρ)^4 + 14*X*(C ρ)^3 + 59*X*(C ρ)^2 - 21*X*(C ρ) + 69*X +
        9*(C ρ)^130 + 15*(C ρ)^129 + 10*(C ρ)^128 + 14*(C ρ)^127 - (C ρ)^126 + 21*(C ρ)^125 - 7*(C
        ρ)^124 - 32*(C ρ)^123 + 10*(C ρ)^122 - 41*(C ρ)^121 + 39*(C ρ)^120 - 58*(C ρ)^119 + 19*(C
        ρ)^118 + 19*(C ρ)^117 - 37*(C ρ)^116 + 47*(C ρ)^115 - 65*(C ρ)^114 + 75*(C ρ)^113 - 67*(C
        ρ)^112 + 4*(C ρ)^111 + 9*(C ρ)^110 - 51*(C ρ)^109 + 48*(C ρ)^108 - 86*(C ρ)^107 + 82*(C
        ρ)^106 - 26*(C ρ)^105 + 9*(C ρ)^104 + 60*(C ρ)^103 - 76*(C ρ)^102 + 105*(C ρ)^101 - 93*(C
        ρ)^100 + 41*(C ρ)^99 - 31*(C ρ)^98 - 42*(C ρ)^97 + 85*(C ρ)^96 - 133*(C ρ)^95 + 112*(C
        ρ)^94 - 52*(C ρ)^93 + 46*(C ρ)^92 + 20*(C ρ)^91 - 67*(C ρ)^90 + 142*(C ρ)^89 - 131*(C
        ρ)^88 + 86*(C ρ)^87 - 47*(C ρ)^86 + 9*(C ρ)^85 + 44*(C ρ)^84 - 103*(C ρ)^83 + 151*(C ρ)^82
        - 116*(C ρ)^81 + 96*(C ρ)^80 - 33*(C ρ)^79 + 8*(C ρ)^78 + 65*(C ρ)^77 - 110*(C ρ)^76 +
        110*(C ρ)^75 - 121*(C ρ)^74 + 45*(C ρ)^73 - 8*(C ρ)^72 - 49*(C ρ)^71 + 63*(C ρ)^70 - 84*(C
        ρ)^69 + 105*(C ρ)^68 - 84*(C ρ)^67 + 21*(C ρ)^66 + 28*(C ρ)^65 - 49*(C ρ)^64 + 63*(C ρ)^63
        - 84*(C ρ)^62 + 105*(C ρ)^61 - 84*(C ρ)^60 + 21*(C ρ)^59 + 28*(C ρ)^58 - 49*(C ρ)^57 +
        63*(C ρ)^56 - 84*(C ρ)^55 + 105*(C ρ)^54 - 84*(C ρ)^53 + 21*(C ρ)^52 + 28*(C ρ)^51 - 49*(C
        ρ)^50 + 63*(C ρ)^49 - 84*(C ρ)^48 + 105*(C ρ)^47 - 84*(C ρ)^46 + 21*(C ρ)^45 + 28*(C ρ)^44
        - 49*(C ρ)^43 + 63*(C ρ)^42 - 84*(C ρ)^41 + 105*(C ρ)^40 - 84*(C ρ)^39 + 21*(C ρ)^38 +
        28*(C ρ)^37 - 49*(C ρ)^36 + 63*(C ρ)^35 - 84*(C ρ)^34 + 105*(C ρ)^33 - 84*(C ρ)^32 + 21*(C
        ρ)^31 + 28*(C ρ)^30 - 49*(C ρ)^29 + 63*(C ρ)^28 - 84*(C ρ)^27 + 105*(C ρ)^26 - 84*(C ρ)^25
        + 21*(C ρ)^24 + 28*(C ρ)^23 - 49*(C ρ)^22 + 63*(C ρ)^21 - 84*(C ρ)^20 + 105*(C ρ)^19 -
        84*(C ρ)^18 + 21*(C ρ)^17 + 28*(C ρ)^16 - 49*(C ρ)^15 + 63*(C ρ)^14 - 84*(C ρ)^13 + 105*(C
        ρ)^12 - 84*(C ρ)^11 + 21*(C ρ)^10 + 28*(C ρ)^9 - 49*(C ρ)^8 + 63*(C ρ)^7 - 84*(C ρ)^6 +
        105*(C ρ)^5 - 84*(C ρ)^4 + 21*(C ρ)^3 + 28*(C ρ)^2 - 49*(C ρ) + 63) * hΦX
  have e3 : C ((-66*ρ^5 - 27*ρ^4 - 75*ρ^3 - 40*ρ^2 - 34*ρ - 73) ^ 2) * A1 = C (22372*ρ^5 +
      18524*ρ^4 + 4430*ρ^3 + 32814*ρ^2 - 5132*ρ + 36164) + B1 * q2 := by
    rw [hA1, hB1, hq2]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    linear_combination
      (-13068*X^2*(C ρ)^9 - 15048*X^2*(C ρ)^8 - 31095*X^2*(C ρ)^7 - 39411*X^2*(C ρ)^6 -
        26016*X^2*(C ρ)^5 - 41634*X^2*(C ρ)^4 - 18615*X^2*(C ρ)^3 - 17374*X^2*(C ρ)^2 -
        13546*X^2*(C ρ) + 7592*X^2 - 13068*X*(C ρ)^9 - 23760*X*(C ρ)^8 - 20799*X*(C ρ)^7 -
        63837*X*(C ρ)^6 - 7704*X*(C ρ)^5 - 63360*X*(C ρ)^4 - 26979*X*(C ρ)^3 - 10920*X*(C ρ)^2 -
        34658*X*(C ρ) + 16452*X - 21240*(C ρ)^4 - 4848*(C ρ)^3 - 48006*(C ρ)^2 + 34362*(C ρ) -
        62048) * hΦX
  have e4 : (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) ^ 2 * (-478*ρ^5 - 266*ρ^4 - 266*ρ^3 - 478*ρ^2
      - 676) = -(22372*ρ^5 + 18524*ρ^4 + 4430*ρ^3 + 32814*ρ^2 - 5132*ρ + 36164) := by
    linear_combination
      (-4302*ρ^9 - 9564*ρ^8 - 11164*ρ^7 - 17644*ρ^6 - 13076*ρ^5 - 24360*ρ^4 - 23108*ρ^3 - 4274*ρ^2
        - 25072*ρ + 11828) * hΦ
  have hal : (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) ≠ 0 := by
    have h := n77_pp_lp_eval_ne_zero hρ (by norm_num) [-6, -1, -4, -3, -4, -3] (by decide)
      (by decide)
    intro h0; apply h
    norm_num [lp]
    linear_combination h0
  have hbe : (-66*ρ^5 - 27*ρ^4 - 75*ρ^3 - 40*ρ^2 - 34*ρ - 73) ≠ 0 := by
    have h := n77_pp_lp_eval_ne_zero hρ (by norm_num) [-73, -34, -40, -75, -27, -66] (by decide)
      (by decide)
    intro h0; apply h
    norm_num [lp]
    linear_combination h0
  have hBd : (zf_Bpol 3 (ρ ^ 6)).natDegree ≤ 3 := (zf_Bpol_natDegree 3 _).le
  have hBc : (zf_Bpol 3 (ρ ^ 6)).coeff 3 = 1 := by
    have h := zf_Bpol_monic 3 (ρ ^ 6)
    rwa [Monic, leadingCoeff, zf_Bpol_natDegree] at h
  have hA1d : A1.natDegree ≤ 2 := by rw [hA1]; compute_degree!
  have hB1d : B1.natDegree ≤ 1 := by rw [hB1]; compute_degree!
  have hqd : q.natDegree ≤ 1 := by rw [hq]; compute_degree!
  have hq2d : q2.natDegree ≤ 1 := by rw [hq2]; compute_degree!
  have hA1c : A1.coeff 2 = (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) := by
    rw [hA1, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp
  have hB1c : B1.coeff 1 = (-66*ρ^5 - 27*ρ^4 - 75*ρ^3 - 40*ρ^2 - 34*ρ - 73) := by
    rw [hB1, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    simp
  have s1 : resultant (zf_Apol 3 ρ) (zf_Bpol 3 (ρ ^ 6)) 3 3 =
      -resultant (zf_Bpol 3 (ρ ^ 6)) A1 3 2 := by
    rw [e1, resultant_add_mul_left (hk := le_of_eq (by rw [natDegree_C])) (hg := hBd)]
    have h := resultant_add_left_deg (f := A1) (g := zf_Bpol 3 (ρ ^ 6)) (m := 2) (n := 3) (k := 1)
      hA1d
    simp only [Nat.reduceAdd] at h
    rw [h, hBc, resultant_comm (f := A1)]
    norm_num
  have s2 : ((-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) ^ 2) ^ 2 *
      resultant (zf_Bpol 3 (ρ ^ 6)) A1 3 2 = (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) ^ 2 *
          resultant A1 B1 2 1 := by
    rw [← resultant_C_mul_left, e2, resultant_add_mul_left (hk := by omega) (hg := hA1d)]
    have h := resultant_add_left_deg (f := B1) (g := A1) (m := 1) (n := 2) (k := 2) hB1d
    simp only [Nat.reduceAdd] at h
    rw [h, hA1c, resultant_comm (f := B1)]
    ring
  have s3 : (-66*ρ^5 - 27*ρ^4 - 75*ρ^3 - 40*ρ^2 - 34*ρ - 73) ^ 2 * resultant A1 B1 2 1 =
      (-66*ρ^5 - 27*ρ^4 - 75*ρ^3 - 40*ρ^2 - 34*ρ - 73) ^ 2 * (22372*ρ^5 + 18524*ρ^4 + 4430*ρ^3 +
          32814*ρ^2 - 5132*ρ + 36164) := by
    have h := resultant_C_mul_left (f := A1) (g := B1) (m := 2) (n := 1)
      (r := (-66*ρ^5 - 27*ρ^4 - 75*ρ^3 - 40*ρ^2 - 34*ρ - 73) ^ 2)
    rw [pow_one] at h
    rw [← h, e3, resultant_add_mul_left (hk := by omega) (hg := hB1d), resultant_C_left, hB1c]
    ring
  have h3 := mul_left_cancel₀ (pow_ne_zero 2 hbe) s3
  rw [h3] at s2
  have h2 : (-3*ρ^5 - 4*ρ^4 - 3*ρ^3 - 4*ρ^2 - ρ - 6) ^ 2 * resultant (zf_Bpol 3 (ρ ^ 6)) A1 3 2 =
      (22372*ρ^5 + 18524*ρ^4 + 4430*ρ^3 + 32814*ρ^2 - 5132*ρ + 36164) :=
    mul_left_cancel₀ (pow_ne_zero 2 hal) (by linear_combination s2)
  rw [s1]
  apply mul_left_cancel₀ (pow_ne_zero 2 hal)
  linear_combination -h2 - e4

/-- `R_3(ρ) = 2` (Mathlib's sign of the resultant). -/
theorem n77_pp_res3 {ρ : ℂ} (hρ : IsPrimitiveRoot ρ 3) :
    resultant (zf_Apol 1 ρ) (zf_Bpol 1 (ρ ^ 2)) 1 1 = 2 := by
  have hΦ : 1 + ρ + ρ ^ 2 = 0 := by
    have := hρ.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  have hΦX : (1 + C ρ + C ρ ^ 2 : ℂ[X]) = 0 := by
    have := congrArg (C : ℂ → ℂ[X]) hΦ
    simpa only [map_add, map_pow, map_one, map_zero] using this
  have hAe : zf_Apol 1 ρ = C (n1_c ρ 0) + C (n1_c ρ 1) * X := by
    simp only [zf_Apol, sum_range_succ, sum_range_zero, zf_cR, n1_c]; ring
  have hBe : zf_Bpol 1 (ρ ^ 2) = C (n1_c (ρ ^ 2) 0) * X + C (n1_c (ρ ^ 2) 1) := by
    simp only [zf_Bpol, sum_range_succ, sum_range_zero, zf_cR, n1_c]; ring
  have e1 : zf_Apol 1 ρ = C (-2) + zf_Bpol 1 (ρ ^ 2) * C (n1_c ρ 1) := by
    rw [hAe, hBe]
    simp only [n1_c, qPochhammer, prod_range_succ, prod_range_zero, map_sub, map_mul,
      map_pow, map_neg, map_one, map_ofNat]
    linear_combination (-(C ρ) ^ 7 + 2 * (C ρ) ^ 6 - 3 * (C ρ) ^ 4 + 3 * (C ρ) ^ 3 - 3 * C ρ + 3) *
      hΦX
  have hBc : (zf_Bpol 1 (ρ ^ 2)).coeff 1 = 1 := by
    have h := zf_Bpol_monic 1 (ρ ^ 2)
    rwa [Monic, leadingCoeff, zf_Bpol_natDegree] at h
  rw [e1, resultant_add_mul_left (hk := le_of_eq (by rw [natDegree_C]))
    (hg := (zf_Bpol_natDegree 1 _).le), resultant_C_left, hBc]
  norm_num

/-- Reduction modulo `Φ_r` does not change the value at a primitive `r`-th root of unity. -/
lemma n77_pp_aeval_mod {r : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) (hr : 0 < r) (q : ℤ[X]) :
    aeval ρ (q %ₘ cyclotomic r ℤ) = aeval ρ q := by
  have h0 : aeval ρ (cyclotomic r ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hρ.isRoot_cyclotomic hr).eq_zero
  conv_rhs => rw [← modByMonic_add_div q (cyclotomic r ℤ)]
  rw [map_add, map_mul, h0, zero_mul, add_zero]

lemma n77_pp_aeval_Rgen (r : ℕ) (ρ : ℂ) : aeval ρ (zf_Rgen r) =
    resultant (zf_Apol ((r - 1) / 2) ρ) (zf_Bpol ((r - 1) / 2) (ρ ^ (r - 1))) ((r - 1) / 2)
      ((r - 1) / 2) := by
  rw [aeval_def, algebraMap_int_eq, ← eval_map, n77_pp_Rgen_eval]

lemma n77_pp_modDeg {r : ℕ} (hr : 0 < r) (q : ℤ[X]) : (q %ₘ cyclotomic r ℤ).natDegree < φ r := by
  have := natDegree_modByMonic_lt q (cyclotomic.monic r ℤ) (n77_pp_cyc_ne_one hr)
  rwa [natDegree_cyclotomic] at this

/-- `R_3 ≡ 2 (mod Φ_3)`. -/
lemma n77_pp_Rm3 : zf_Rgen 3 %ₘ cyclotomic 3 ℤ = lp [2] := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, IsPrimitiveRoot ρ 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  refine n77_pp_eq_of_aeval hρ (by norm_num) (n77_pp_modDeg (by norm_num) _)
    (lt_of_le_of_lt (natDegree_lp_le _) (by decide)) ?_
  rw [n77_pp_aeval_mod hρ (by norm_num), n77_pp_aeval_Rgen]
  simp only [Nat.reduceSub, Nat.reduceDiv]
  rw [n77_pp_res3 hρ]
  simp [lp, map_ofNat]

/-- `R_7 ≡ −676 − 478ρ² − 266ρ³ − 266ρ⁴ − 478ρ⁵ (mod Φ_7)`. -/
lemma n77_pp_Rm7 : zf_Rgen 7 %ₘ cyclotomic 7 ℤ = lp [-676, 0, -478, -266, -266, -478] := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, IsPrimitiveRoot ρ 7 :=
    ⟨_, Complex.isPrimitiveRoot_exp 7 (by norm_num)⟩
  refine n77_pp_eq_of_aeval hρ (by norm_num) (n77_pp_modDeg (by norm_num) _)
    (lt_of_le_of_lt (natDegree_lp_le _) (by decide)) ?_
  rw [n77_pp_aeval_mod hρ (by norm_num), n77_pp_aeval_Rgen]
  simp only [Nat.reduceSub, Nat.reduceDiv]
  rw [n77_pp_res7 hρ]
  simp [lp, map_ofNat]
  ring

/-- `g_3 = 2`. -/
theorem n77_pp_gval3 : n77_pp_g 3 = 2 := by
  have ht : ∀ i, trZ 3 (zf_Rgen 3 * X ^ ((3 - 1) * i)) =
      ∑ j ∈ range 2, [(2 : ℤ)].getD j 0 * ram 3 ((j + (3 - 1) * i) % 3) := by
    intro i
    rw [n77_pp_trZ_coord (by norm_num), n77_pp_Rm3, show φ 3 = 2 by decide]
    exact sum_congr rfl fun j _ ↦ by rw [coeff_lp]
  rw [n77_pp_g, Finset.gcd_congr rfl fun i _ ↦ ht i]
  decide +kernel

/-- `g_7 = 2`. -/
theorem n77_pp_gval7 : n77_pp_g 7 = 2 := by
  have ht : ∀ i, trZ 7 (zf_Rgen 7 * X ^ ((7 - 1) * i)) =
      ∑ j ∈ range 6, [(-676 : ℤ), 0, -478, -266, -266, -478].getD j 0 *
        ram 7 ((j + (7 - 1) * i) % 7) := by
    intro i
    rw [n77_pp_trZ_coord (by norm_num), n77_pp_Rm7, show φ 7 = 6 by decide]
    exact sum_congr rfl fun j _ ↦ by rw [coeff_lp]
  rw [n77_pp_g, Finset.gcd_congr rfl fun i _ ↦ ht i]
  decide +kernel

/-- **Theorem 304** (v273). For every odd `r` with `3 ≤ r ≤ 99`: no odd prime `ℓ ∤ r` divides
`R_r` in `ℤ[ρ]`, and `g_r = gcd_{0 ≤ i < r} Tr(R_r ρ^{−i})` is as in the table: `2` for
`r = 3, 7`; `3, 3², 3, 3, 3³, 3` for `r = 9, 27, 45, 63, 81, 99`; `5` for `r = 25, 75`; `7` for
`r = 49`; `1` for the other 38 values.

Scope: `ℓ ∣ R_r` in `ℤ[ρ]` is `n77_pp_DvdR r ℓ ρ`, `g_r` is `n77_pp_g r`, the table is
`n77_pp_gtab`. The certificates are checked in the kernel (`N77PT304A`–`N77PT304U`,
`N77PT304W1`–`N77PT304W7`); `g_3`, `g_7` from `R_3`, `R_7` computed exactly
(`n77_pp_Rm3`, `n77_pp_Rm7`).

[formalises: v273 Theorem 304] -/
theorem n77_pp_theorem304_whole {r : ℕ} (hodd : Odd r) (h3 : 3 ≤ r) (h99 : r ≤ 99) :
    n77_pp_g r = n77_pp_gtab r ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ r → ∀ ρ : ℂ,
      IsPrimitiveRoot ρ r → ¬ n77_pp_DvdR r ℓ ρ := by
  refine ⟨?_, fun ℓ hℓ hℓ2 hlr ρ hρ ↦ n77_pp_t304 hodd h3 h99 hℓ (fun e ↦ absurd e hℓ2) hlr hρ⟩
  by_cases h37 : r = 3 ∨ r = 7
  · rcases h37 with rfl | rfl
    · rw [n77_pp_gval3]; decide
    · rw [n77_pp_gval7]; decide
  · push Not at h37
    exact n77_pp_theorem304_table hodd h3 h99 h37

end MockTheta.N77
