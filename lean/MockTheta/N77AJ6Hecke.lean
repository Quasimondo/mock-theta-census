module

public import MockTheta.N19Hecke
public import QSeries.AppellLerch.HeckeSum
import Mathlib.Tactic

/-!
# `f₀` and `f₁` as Hecke-type double sums `f_{3,7,3}`

For `w ∈ ℂ`, `0 < |w| < 1`, `q = w⁸` (Hickerson–Mortenson (8.12), (8.13)):

* `n77_aj6_hecke_f0`: `(q; q)_∞ f₀(q) = f_{3,7,3}(w⁵, −w⁵, −w²)`;
* `n77_aj6_hecke_f1`: `(q; q)_∞ f₁(q) = f_{3,7,3}(w⁹, −w⁹, −w²)`.

The terms of `f_{3,7,3}(w^k, −w^k, −w²)` with `r + s` odd cancel under `r ↔ s`; on `r = n + j`,
`s = n − j` the term is `sg·(−1)ʲq^{5n(n−1)/2 + (c+2)n − j²}` for `k = 4c + 1`
(`n77_aj6_heckeC`), and pairing `n ≥ 0` with `−n − 1` gives Andrews' Hecke forms
`n19_hecke_f0`, `n19_hecke_f1`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities MockTheta.N6 MockTheta.N19

variable {w : ℂ}

/-- The exponent `5n(n−1)/2 + (c+2)n − j²` of `q = w⁸`. -/
def n77_aj6_hkE (c n j : ℤ) : ℤ := 5 * zChoose2 n + (c + 2) * n - j ^ 2

lemma n77_aj6_neg_one_even (M : ℤ) : (-1 : ℂ) ^ (2 * M) = 1 := by
  rw [zpow_mul]; norm_num

lemma n77_aj6_heckeC (hw : w ≠ 0) (c n j : ℤ) :
    heckeC 3 7 3 (w ^ (4 * c + 1)) (-w ^ (4 * c + 1)) (-w ^ 2) (n + j, n - j) =
      (-1) ^ j * (w ^ 8) ^ n77_aj6_hkE c n j := by
  have hr := zChoose2_mul_two (n + j)
  have hs := zChoose2_mul_two (n - j)
  have hn := zChoose2_mul_two n
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  set k := 3 * zChoose2 (n + j) + 7 * ((n + j) * (n - j)) + 3 * zChoose2 (n - j) with hk
  set M := n - j + zChoose2 (n + j) + zChoose2 (n - j) + 3 * ((n + j) * (n - j)) + n ^ 2
  have hA : n + j + (n - j) + (n - j) + k = j + 2 * M := by
    have : (n + j + (n - j) + (n - j) + k) * 2 = (j + 2 * M) * 2 := by
      simp only [hk, M]; linear_combination hr + hs
    omega
  have hW : (4 * c + 1) * (n + j) + (4 * c + 1) * (n - j) + 2 * k =
      8 * n77_aj6_hkE c n j := by
    simp only [hk, n77_aj6_hkE]; linear_combination 3 * hr + 3 * hs - 20 * hn
  simp only [heckeC]
  rw [show -w ^ (4 * c + 1) = (-1) * w ^ (4 * c + 1) by ring, show -w ^ 2 = (-1) * w ^ 2 by ring,
    mul_zpow, mul_zpow, ← zpow_natCast w 2, ← zpow_natCast w 8, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_mul]
  rw [show (-1 : ℂ) ^ (n + j + (n - j)) * w ^ ((4 * c + 1) * (n + j)) *
      ((-1) ^ (n - j) * w ^ ((4 * c + 1) * (n - j))) * ((-1) ^ k * w ^ ((2 : ℕ) * k)) =
      ((-1) ^ (n + j + (n - j)) * (-1) ^ (n - j) * (-1) ^ k) *
        (w ^ ((4 * c + 1) * (n + j)) * w ^ ((4 * c + 1) * (n - j)) * w ^ ((2 : ℕ) * k)) by ring,
    ← zpow_add₀ h1, ← zpow_add₀ h1, ← zpow_add₀ hw, ← zpow_add₀ hw, hA, zpow_add₀ h1,
    n77_aj6_neg_one_even, mul_one]
  congr 1
  push_cast
  rw [hW]

/-- Under `r ↔ s` the terms of `f_{3,7,3}(x, −x, q)` change by `(−1)^{r+s}`. -/
lemma n77_aj6_heckeTerm_swap (x Q : ℂ) (p : ℤ × ℤ) :
    heckeTerm 3 7 3 x (-x) Q p.swap = (-1) ^ (p.1 + p.2) * heckeTerm 3 7 3 x (-x) Q p := by
  obtain ⟨r, s⟩ := p
  rw [heckeTerm_swap]
  simp only [Prod.swap_prod_mk, heckeTerm, heckeC]
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [show -x = (-1) * x by ring, mul_zpow, mul_zpow,
    show (-1 : ℂ) ^ r = (-1) ^ (r + s) * (-1) ^ s by
      rw [← zpow_add₀ h1, show r + s + s = r + 2 * s by ring, zpow_add₀ h1,
        n77_aj6_neg_one_even, mul_one]]
  ring

lemma n77_aj6_cone_n (n j : ℤ) :
    heckeCone (n + j, n - j) =
      if 0 ≤ n then (if j ∈ Icc (-n) n then 1 else 0)
      else (if j ∈ Icc (n + 1) (-n - 1) then -1 else 0) := by
  simp only [heckeCone, mem_Icc]
  split_ifs <;> first | rfl | omega

/-- The finite set of `j` with `(n + j, n − j)` in the cone. -/
def n77_aj6_hkS (n : ℤ) : Finset ℤ := if 0 ≤ n then Icc (-n) n else Icc (n + 1) (-n - 1)

/-- The fibre sums `Σ_j sg(n+j, n−j)(−1)ʲq^{E(n, j)}`. -/
def n77_aj6_hkG (c : ℤ) (w : ℂ) (n : ℤ) : ℂ :=
  ∑ j ∈ n77_aj6_hkS n, heckeCone (n + j, n - j) * ((-1) ^ j * (w ^ 8) ^ n77_aj6_hkE c n j)

/-- `f_{3,7,3}(w^{4c+1}, −w^{4c+1}, −w²) = Σ_n Σ_j sg(n+j, n−j)(−1)ʲq^{E(n, j)}`. -/
theorem n77_aj6_hasSum_hkG (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (c : ℤ) :
    HasSum (n77_aj6_hkG c w)
      (heckeF 3 7 3 (w ^ (4 * c + 1)) (-w ^ (4 * c + 1)) (-w ^ 2)) := by
  set x := w ^ (4 * c + 1) with hx
  set T := heckeTerm 3 7 3 x (-x) (-w ^ 2) with hT
  have hx0 : x ≠ 0 := zpow_ne_zero _ hw0
  have hQ0 : -w ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hw0)
  have hQ : ‖-w ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  have hS : HasSum T (heckeF 3 7 3 x (-x) (-w ^ 2)) :=
    hasSum_heckeF (by norm_num) (by norm_num) (by norm_num) hQ0 hQ hx0 (neg_ne_zero.mpr hx0)
  have hS' : HasSum (fun p ↦ (-1) ^ (p.1 + p.2) * T p) (heckeF 3 7 3 x (-x) (-w ^ 2)) := by
    have := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hS
    refine this.congr_fun fun p ↦ ?_
    exact (n77_aj6_heckeTerm_swap x (-w ^ 2) p).symm
  set U : ℤ × ℤ → ℂ := fun p ↦ (1 + (-1) ^ (p.1 + p.2)) / 2 * T p with hU
  have hUs : HasSum U (heckeF 3 7 3 x (-x) (-w ^ 2)) := by
    have := (hS.add hS').div_const 2
    rw [add_self_div_two] at this
    exact this.congr_fun fun p ↦ by simp only [hU]; ring
  set φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + p.2, p.1 - p.2) with hφ
  have hφi : Function.Injective φ := by
    intro a b h
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  have hU0 : ∀ p, p ∉ Set.range φ → U p = 0 := by
    intro p hp
    have hodd : ¬ Even (p.1 + p.2) := fun ⟨m, hm⟩ ↦ hp ⟨(m, p.1 - m), by
      simp only [hφ]; ext <;> simp; omega⟩
    have : (-1 : ℂ) ^ (p.1 + p.2) = -1 := by
      rw [Int.not_even_iff_odd] at hodd
      exact hodd.neg_one_zpow
    simp only [hU, this]; ring
  have hUφ : HasSum (U ∘ φ) (heckeF 3 7 3 x (-x) (-w ^ 2)) :=
    (hφi.hasSum_iff hU0).mpr hUs
  have hUφe : ∀ p : ℤ × ℤ, (U ∘ φ) p =
      heckeCone (p.1 + p.2, p.1 - p.2) * ((-1) ^ p.2 * (w ^ 8) ^ n77_aj6_hkE c p.1 p.2) := by
    intro p
    simp only [Function.comp, hU, hφ, hT, heckeTerm]
    rw [show p.1 + p.2 + (p.1 - p.2) = 2 * p.1 by ring, n77_aj6_neg_one_even, hx,
      n77_aj6_heckeC hw0]
    ring
  refine hUφ.prod_fiberwise fun n ↦ ?_
  refine (hasSum_sum_of_ne_finset_zero (s := n77_aj6_hkS n) fun j hj ↦ ?_).congr_fun ?_
  · rw [n77_aj6_cone_n]
    simp only [n77_aj6_hkS] at hj
    split_ifs at hj ⊢ <;> simp_all
  · intro j
    rw [hUφe]

lemma n77_aj6_hkG_nat (c : ℤ) (m : ℕ) :
    n77_aj6_hkG c w m + n77_aj6_hkG c w (-(m + 1)) = ∑ j ∈ Icc (-(m : ℤ)) m,
      (-1) ^ j * ((w ^ 8) ^ n77_aj6_hkE c m j - (w ^ 8) ^ n77_aj6_hkE c (-(m + 1)) j) := by
  have e1 : n77_aj6_hkS (m : ℤ) = Icc (-(m : ℤ)) m := by simp [n77_aj6_hkS]
  have e2 : n77_aj6_hkS (-((m : ℤ) + 1)) = Icc (-(m : ℤ)) m := by
    simp only [n77_aj6_hkS]
    rw [ite_eq_right (by omega)]
    congr 1 <;> ring
  rw [n77_aj6_hkG, n77_aj6_hkG, e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [n77_aj6_cone_n, n77_aj6_cone_n, ite_eq_left (by omega), ite_eq_left hj,
    ite_eq_right (by omega), ite_eq_left (by rw [mem_Icc] at hj ⊢; constructor <;> omega)]
  ring

lemma n77_aj6_hkE_neg (c : ℤ) (m j : ℤ) :
    n77_aj6_hkE c (-(m + 1)) j = n77_aj6_hkE c m j + (3 - c) * (2 * m + 1) := by
  have h1 := zChoose2_mul_two (-(m + 1)); have h2 := zChoose2_mul_two m
  have : n77_aj6_hkE c (-(m + 1)) j * 2 = (n77_aj6_hkE c m j + (3 - c) * (2 * m + 1)) * 2 := by
    simp only [n77_aj6_hkE]; linear_combination 5 * h1 - 5 * h2
  omega

/-- **`f₀` as a Hecke-type double sum** (H–M (8.12)): `(q; q)_∞ f₀(q) = f_{3,7,3}(w⁵, −w⁵, −w²)`
for `q = w⁸`. -/
theorem n77_aj6_hecke_f0 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    qPochhammerInf (w ^ 8) (w ^ 8) * n6_c101_f0 (w ^ 8) =
      heckeF 3 7 3 (w ^ 5) (-w ^ 5) (-w ^ 2) := by
  have hq0 : w ^ 8 ≠ 0 := pow_ne_zero 8 hw0
  have hq : ‖w ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  have h := (n77_aj6_hasSum_hkG hw0 hw 1).nat_add_neg_add_one
  have e5 : w ^ (4 * 1 + 1 : ℤ) = w ^ 5 := by norm_num
  rw [e5] at h
  rw [n19_hecke_f0 hq0 hq, ← h.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have := n77_aj6_hkG_nat (w := w) 1 m
  rw [this]
  refine sum_congr rfl fun j _ ↦ ?_
  have e : (m : ℤ) * (5 * m + 1) / 2 = 5 * zChoose2 m + 3 * m := by
    have h2 := zChoose2_mul_two (m : ℤ)
    rw [show (m : ℤ) * (5 * m + 1) = 2 * (5 * zChoose2 m + 3 * m) by linear_combination -5 * h2]
    omega
  rw [n77_aj6_hkE_neg, e, zpow_add₀ hq0, n77_aj6_hkE]
  rw [show (3 - 1) * (2 * (m : ℤ) + 1) = ((4 * m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  ring

/-- **`f₁` as a Hecke-type double sum** (H–M (8.13)): `(q; q)_∞ f₁(q) = f_{3,7,3}(w⁹, −w⁹, −w²)`
for `q = w⁸`. -/
theorem n77_aj6_hecke_f1 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    qPochhammerInf (w ^ 8) (w ^ 8) * n6_c101_f1 (w ^ 8) =
      heckeF 3 7 3 (w ^ 9) (-w ^ 9) (-w ^ 2) := by
  have hq0 : w ^ 8 ≠ 0 := pow_ne_zero 8 hw0
  have hq : ‖w ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  have h := (n77_aj6_hasSum_hkG hw0 hw 2).nat_add_neg_add_one
  have e5 : w ^ (4 * 2 + 1 : ℤ) = w ^ 9 := by norm_num
  rw [e5] at h
  rw [n19_hecke_f1 hq0 hq, ← h.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have := n77_aj6_hkG_nat (w := w) 2 m
  rw [this]
  refine sum_congr rfl fun j _ ↦ ?_
  have e : (m : ℤ) * (5 * m + 3) / 2 = 5 * zChoose2 m + 4 * m := by
    have h2 := zChoose2_mul_two (m : ℤ)
    rw [show (m : ℤ) * (5 * m + 3) = 2 * (5 * zChoose2 m + 4 * m) by linear_combination -5 * h2]
    omega
  rw [n77_aj6_hkE_neg, e, zpow_add₀ hq0, n77_aj6_hkE]
  rw [show (3 - 2) * (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  ring

end MockTheta.N77

end
