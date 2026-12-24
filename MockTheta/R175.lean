module

public import MockTheta.R161
import Mathlib.Tactic

/-!
# v175 Theorem 172 (a), (c): identities in the class of d1151

`𝔉(d, e) = rk_G d e`, `Φ(e) = rk_P e` (v161), for even integers `d, e` of either sign.
-/

@[expose] public section

open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31

variable {K : Type*} [Field K]

/-- (R1) for the class of d1151 with `d = 2i`, `e = 2j`. -/
lemma rk_G_R1' (i j : ℤ) : (rk_G (2 * i) (2 * j) : K⸨X⸩) + rk_G (2 * i + 2) (2 * j) =
    2 * rk_P (2 * j) + pp ^ (1 + i) * rk_G (2 * i + 4) (2 * j - 2) := by
  have h := rk_G_R1 (K := K) (d := 2 * i) (e := 2 * j) (even_two_mul i) (even_two_mul j)
  rwa [show (2 + 2 * i) / 2 = 1 + i by omega] at h

lemma rk_R1x (i j : ℤ) {a b c d f g : ℤ} (h1 : a = 2 * i) (h2 : b = 2 * j) (h3 : c = 2 * i + 2)
    (h4 : d = 2 * i + 4) (h5 : f = 2 * j - 2) (h6 : g = 1 + i) :
    (rk_G a b : K⸨X⸩) + rk_G c b = 2 * rk_P b + pp ^ g * rk_G d f := by
  subst h1 h2 h3 h4 h5 h6; exact rk_G_R1' i j

/-- **Theorem 172 (a)**: `𝔉(−2k, 2k) + q^{1+k}𝔉(−2k − 4, 2k + 4) = 2Φ(−2k) + 2q^{1+k}Φ(2k + 4)`. -/
lemma rk_T172a (k : ℤ) :
    (rk_G (-2 * k) (2 * k) : K⸨X⸩) + pp ^ (1 + k) * rk_G (-2 * k - 4) (2 * k + 4) =
      2 * rk_P (-2 * k) + 2 * pp ^ (1 + k) * rk_P (2 * k + 4) := by
  have h1 := rk_R1x (K := K) (-k - 2) (k + 2) (a := -2 * k - 4) (b := 2 * k + 4)
    (c := -2 * k - 2) (d := -2 * k) (f := 2 * k + 2) (g := -k - 1) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring)
  have h2 := rk_R1x (K := K) k (-k) (a := 2 * k) (b := -2 * k) (c := 2 * k + 2) (d := 2 * k + 4)
    (f := -2 * k - 2) (g := 1 + k) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [rk_G_symm (2 * k), rk_G_symm (2 * k + 2), rk_G_symm (2 * k + 4)] at h2
  have hp : (pp : K⸨X⸩) ^ (1 + k) * pp ^ (-k - 1) = 1 := by
    rw [← zpow_add₀ pp_ne_zero, show 1 + k + (-k - 1) = 0 by ring, zpow_zero]
  linear_combination pp ^ (1 + k) * h1 + h2 + rk_G (-2 * k) (2 * k + 2) * hp

/-- **Theorem 172 (c)**, first identity:
`𝔉(2i, 2i + 4) = (q^{1+i} − 1)·𝔉(2i + 2, 2i + 4) + 2Φ(2i + 4)`. -/
lemma rk_T172c1 (i : ℤ) : (rk_G (2 * i) (2 * i + 4) : K⸨X⸩) =
    (pp ^ (1 + i) - 1) * rk_G (2 * i + 2) (2 * i + 4) + 2 * rk_P (2 * i + 4) := by
  have h := rk_R1x (K := K) i (i + 2) (a := 2 * i) (b := 2 * i + 4) (c := 2 * i + 2)
    (d := 2 * i + 4) (f := 2 * i + 2) (g := 1 + i) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring)
  rw [rk_G_symm (2 * i + 4)] at h
  linear_combination h

/-- **Theorem 172 (c)**, second identity: `𝔉(2, 2) = q²(q³ − 1)(q² − 1)·𝔉(4, 6) −
(1 + q³)·𝔉(2, 4) + 2Φ(2) + 2q³Φ(4) + 2q⁵Φ(6)`. -/
lemma rk_T172c2 : (rk_G 2 2 : K⸨X⸩) = pp ^ 2 * (pp ^ 3 - 1) * (pp ^ 2 - 1) * rk_G 4 6 -
    (1 + pp ^ 3) * rk_G 2 4 + 2 * rk_P 2 + 2 * pp ^ 3 * rk_P 4 + 2 * pp ^ 5 * rk_P 6 := by
  have r1 := rk_R1x (K := K) 1 1 (a := 2) (b := 2) (c := 4) (d := 6) (f := 0) (g := 2)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  have r2 := rk_R1x (K := K) 0 3 (a := 0) (b := 6) (c := 2) (d := 4) (f := 4) (g := 1)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  have r3 := rk_R1x (K := K) 1 2 (a := 2) (b := 4) (c := 4) (d := 6) (f := 2) (g := 2)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  have c1 := rk_T172c1 (K := K) 1
  norm_num at c1
  rw [rk_G_symm 4 2] at r1
  rw [rk_G_symm 6 0] at r1
  rw [rk_G_symm 6 2] at r3
  simp only [zpow_ofNat, pow_one] at r1 r2 r3
  linear_combination r1 + pp ^ 2 * r2 + pp ^ 3 * r3 + pp ^ 2 * (pp ^ 3 - 1) * c1

/-- **Theorem 172** (v175), parts (a) and (c), for the class of d1151: (a) for every integer `k`,
`𝔉(−2k, 2k) + q^{1+k}·𝔉(−2k − 4, 2k + 4) = 2Φ(−2k) + 2q^{1+k}·Φ(2k + 4)`; (c) for every
integer `i`, `𝔉(2i, 2i + 4) = (q^{1+i} − 1)·𝔉(2i + 2, 2i + 4) + 2Φ(2i + 4)`, and
`𝔉(2, 2) = q²(q³ − 1)(q² − 1)·𝔉(4, 6) − (1 + q³)·𝔉(2, 4) + 2Φ(2) + 2q³Φ(4) + 2q⁵Φ(6)`.

Scope: in `K((q))`, `K` any field; `𝔉 = rk_G`, `Φ = rk_P` (v161), with `q^{1+k}` a `zpow`.
Part (b) (the closed form modulo `𝒮` with the polynomials `T_s`, which needs Lemma P169) is
not formalised.

[formalises: v175 Theorem 172 (a and c)] -/
theorem theorem172_ac :
    (∀ k : ℤ, (rk_G (-2 * k) (2 * k) : K⸨X⸩) + pp ^ (1 + k) * rk_G (-2 * k - 4) (2 * k + 4) =
      2 * rk_P (-2 * k) + 2 * pp ^ (1 + k) * rk_P (2 * k + 4)) ∧
    (∀ i : ℤ, (rk_G (2 * i) (2 * i + 4) : K⸨X⸩) =
      (pp ^ (1 + i) - 1) * rk_G (2 * i + 2) (2 * i + 4) + 2 * rk_P (2 * i + 4)) ∧
    (rk_G 2 2 : K⸨X⸩) = pp ^ 2 * (pp ^ 3 - 1) * (pp ^ 2 - 1) * rk_G 4 6 -
      (1 + pp ^ 3) * rk_G 2 4 + 2 * rk_P 2 + 2 * pp ^ 3 * rk_P 4 + 2 * pp ^ 5 * rk_P 6 :=
  ⟨rk_T172a, rk_T172c1, rk_T172c2⟩

end MockTheta.RK
