module

public import MockTheta.N25T263
public import MockTheta.N25T270
public import QSeries.HolProj.BetaIntegral
public import QSeries.HolProj.PellOrbit
import Mathlib.Tactic

/-!
# The holomorphic projection coefficients of P330, P333 and Theorem 270 (Step 3 of the texts)

In v244 Lemma P330, v245 Lemma P333 and v247 Theorem 270 the `D`-th Fourier coefficient of the
regularised holomorphic projection of the non-holomorphic part `R = θ_L·(ℋ̂ − ℋ)` is
`4πD ∫₀^∞ a_D(v) e^{−2πDv} dv`, a sum over the points of a Pell conic of integrals of Zagier's
`β(t) = ∫₁^∞ w^{−3/2}e^{−tw} dw` (`QSeries.HolProj.betaInt`). The texts evaluate it (Step 3 of
P330, the corresponding step of P333, Step 1 of Theorem 270) by
`∫₀^∞ v^{−1/2}β(4πx²v)e^{−4πDv} dv = (√(x² + D) − |x|)/D` (`integral_rpow_betaInt_exp_sq`) and
by summing geometric series over the orbits of a unit (`PellData.hasSum_indicator`):

* `n72_step3_P330`: for `D ≡ 3 (mod 4)`, `5 ∤ D`,
  `(D/4) Σ_{15y² − x² = D} (−1)^y ∫₀^∞ v^{−1/2}β(4πx²v)e^{−4πDv} dv = −Σ_{𝓕(D)} (−1)^{y−1}(3y − x)`;
* `n72_step3_P333`: for `D ≡ 3 (mod 4)`, the same sum over `5y² − x² = D` is `nh₅(D)`;
* `n72_step3_T270`: for `D ≡ 3 (mod 8)`,
  `(D/(4√2)) Σ_{5j² − 2m² = D} ∫₀^∞ v^{−1/2}β(8πm²v)e^{−4πDv} dv = (2/3)Σ_{𝓟(D)} (5j − 3m)/2`.

The units are `4 + √15`, `9 + 4√5` (as `9 + 2√20`) and `19 + 6√10` (`n72_P15`, `n72_P20`,
`n72_P10`). The modularity inputs of the texts (Zagier's completion, the projection itself,
the valence step) are not part of this file.
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set

namespace MockTheta.N72

open MockTheta.N25 QSeries.HolProj

/-! ## Common tools -/

/-- `(−1)^{|n|}` as an `if`. -/
lemma n72_neg_one_pow_natAbs (n : ℤ) :
    (-1 : ℝ) ^ n.natAbs = if n % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact Even.neg_one_pow (Int.natAbs_even.2 (Int.even_iff.2 h))
  · exact Odd.neg_one_pow (Int.natAbs_odd.2 (Int.odd_iff.2 (by omega)))

/-- The projection integral at a point of `dy² − x² = D`: `(√d|y| − |x|)/D`. -/
lemma n72_integral_point {d : ℕ} {D : ℝ} (hD : 0 < D) {x y : ℤ}
    (h : (d : ℝ) * y ^ 2 - x ^ 2 = D) :
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (4 * π * (x : ℝ) ^ 2 * v) *
      Real.exp (-(4 * π * D * v)) = (√d * |(y : ℝ)| - |(x : ℝ)|) / D := by
  rw [integral_rpow_betaInt_exp_sq _ hD, show (x : ℝ) ^ 2 + D = d * (y : ℝ) ^ 2 by linarith,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]

/-! ## P330 -/

/-- The unit `4 + √15`. -/
def n72_P15 : PellData := ⟨4, 1, 3, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma n72_P15_perm (p : ℤ × ℤ) : n72_P15.perm p = (4 * p.1 + 15 * p.2, p.1 + 4 * p.2) := by
  simp only [PellData.perm_apply, PellData.fwd, n72_P15]; push_cast; ext <;> ring

/-- The points of `15y² − x² = D`. -/
def n72_S15 (D : ℕ) : Set (ℤ × ℤ) := {p | 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ)}

/-- The sign `(−1)^y`. -/
def n72_sgnY (p : ℤ × ℤ) : ℝ := if p.2 % 2 = 0 then 1 else -1

lemma n72_parity_sum {x y : ℤ} {D : ℕ} (hD : D % 2 = 1) {k : ℤ}
    (h : k * y ^ 2 - x ^ 2 = (D : ℤ)) (hk : k % 2 = 1) : (x + y) % 2 = 1 := by
  obtain ⟨a, ha⟩ := Int.even_mul_succ_self x
  obtain ⟨b, hb⟩ := Int.even_mul_succ_self (y - 1)
  obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' + 1 := ⟨k / 2, by omega⟩
  have : (D : ℤ) = 2 * (k' * y ^ 2 + b - a) + (x + y) := by linear_combination -h + hb - ha
  omega

/-- The two copies `x > 0`, `x < 0` of a finite set of points with `x > 0`. -/
def n72_double (F : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := F ∪ F.image fun p ↦ (-p.1, p.2)

lemma n72_sum_double {F : Finset (ℤ × ℤ)} (hF : ∀ p ∈ F, 0 < p.1) (w : ℤ × ℤ → ℝ) :
    ∑ p ∈ n72_double F, w p = ∑ p ∈ F, (w p + w (-p.1, p.2)) := by
  rw [n72_double, sum_union, sum_image, sum_add_distrib]
  · intro p _ q _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
    have := hF _ hp; have := hF _ hq
    simp only at *; omega

lemma n72_mem_double {F : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ n72_double F ↔ p ∈ F ∨ (-p.1, p.2) ∈ F := by
  rw [n72_double, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · right; simpa using hq
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, by simp⟩

/-- **Step 3 of v244 Lemma P330.** For `D ≡ 3 (mod 4)` with `5 ∤ D`, the `D`-th coefficient of
the holomorphic projection of `R = θ₄(15τ)·(ℋ̂ − ℋ)`,
`(D/4) Σ_{15y² − x² = D} (−1)^y ∫₀^∞ v^{−1/2}β(4πx²v)e^{−4πDv} dv`, converges absolutely and
equals `−Σ_{(x,y) ∈ 𝓕(D)} (−1)^{y−1}(3y − x)`.

Scope: the sum is over all integer points of the conic (as an indicator function on `ℤ²`), with
`β = betaInt`; that this is the coefficient of `π_hol(R)` (Steps 1, 2) is not formalised.
[formalises: v244 Lemma P330 (proof Step 3)] -/
theorem n72_step3_P330 {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 ≠ 0) :
    HasSum ((n72_S15 D).indicator fun p ↦ (D : ℝ) / 4 * (-1) ^ p.2.natAbs *
      ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (4 * π * (p.1 : ℝ) ^ 2 * v) *
        Real.exp (-(4 * π * D * v)))
      (-∑ p ∈ n25_dFD D, (n25_dσ2 p : ℝ)) := by
  have hD : (0 : ℝ) < D := by have : 0 < D := by omega
                              exact_mod_cast this
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hpar : ∀ p ∈ n72_S15 D, (p.1 + p.2) % 2 = 1 := fun p hp ↦
    n72_parity_sum (by omega) hp (by norm_num)
  have hG := n72_P15.hasSum_indicator (S := n72_S15 D) hDz
    (fun p hp ↦ by simp only [n72_P15, Nat.cast_ofNat]; exact hp)
    (fun p ↦ by
      simp only [n72_S15, Set.mem_ofPred_eq, n72_P15_perm]
      constructor <;> intro h <;> linear_combination h)
    (fun p hp ↦ by simpa [n72_S15] using hp)
    (fun p hp ↦ by
      have hp' : 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) := hp
      constructor <;> intro hx <;> simp only [n72_P15, Nat.cast_ofNat] at hx <;>
        rw [hx] at hp' <;>
        · have : (D : ℤ) = 2 * (3 * p.2 ^ 2) := by linear_combination -hp'
          omega)
    (Or.inr rfl) n72_sgnY
    (fun p hp ↦ by
      have := hpar p hp
      simp only [n72_sgnY, n72_P15_perm]
      split_ifs <;> first | omega | norm_num)
    (fun p hp ↦ by simp only [n72_sgnY, Prod.snd_neg]; split_ifs <;> first | omega | rfl)
    (n72_double (n25_dFD D))
    (fun p ↦ by
      obtain ⟨x, y⟩ := p
      simp only [n72_mem_double, n25_d_mem_FD, n72_S15, Set.mem_ofPred_eq, n72_P15,
        Nat.cast_ofNat, abs_lt]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> refine ⟨by linear_combination h1,
          h2, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · exact Or.inr ⟨by linear_combination h1, h2, by omega, by omega⟩
        · exfalso
          have : (D : ℤ) = 5 * (3 * y ^ 2) := by linear_combination -h1
          omega
        · exact Or.inl ⟨h1, h2, hx, h4⟩)
  rw [n72_P15.kappa_neg_one, n72_sum_double (fun p hp ↦ ((n25_d_mem_FD D p.1 p.2).1 hp).2.2.1)]
    at hG
  convert hG.mul_left (1 / 4) using 1
  · funext p
    by_cases hp : p ∈ n72_S15 D
    · have hp' : (15 : ℝ) * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 2 = D := by exact_mod_cast hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
        n72_integral_point (d := 15) hD (by exact_mod_cast hp'), n72_neg_one_pow_natAbs, n72_sgnY]
      simp only [n72_P15, Nat.cast_ofNat]
      field_simp
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
  · rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨-, hy, hx, -⟩ := (n25_d_mem_FD D p.1 p.2).1 hp
    have hx' : (0 : ℝ) < p.1 := by exact_mod_cast hx
    simp only [n25_dσ2, n72_sgnY, n72_P15, Nat.cast_ofNat]
    have := n72_neg_one_pow_natAbs (p.2 - 1)
    push_cast
    rw [this, abs_neg, abs_of_pos hx']
    split_ifs with h1 h2 <;> first | (exfalso; omega) | ring

/-! ## P333 -/

/-- The unit `9 + 2√20` (`= 9 + 4√5`). -/
def n72_P20 : PellData := ⟨9, 2, 4, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma n72_P20_perm (p : ℤ × ℤ) : n72_P20.perm p = (9 * p.1 + 40 * p.2, 2 * p.1 + 9 * p.2) := by
  simp only [PellData.perm_apply, PellData.fwd, n72_P20]; push_cast; ext <;> ring

/-- The points of `5y² − x² = D`. -/
def n72_S5 (D : ℕ) : Set (ℤ × ℤ) := {p | 5 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ)}

/-- The points of `20k² − x² = D`. -/
def n72_S20 (D : ℕ) : Set (ℤ × ℤ) := {p | 20 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ)}

/-- The points counted by `nh₅(D)`, as pairs `(k, x)`. -/
def n72_NH (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1 : ℤ) D) ×ˢ (Finset.Icc (1 : ℤ) (4 * D))).filter
    (fun p : ℤ × ℤ ↦ 20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧ p.2 < 4 * p.1)

lemma n72_nh5_eq (D : ℕ) : n25_nh5 D = ∑ p ∈ n72_NH D, (5 * p.1 - p.2) := rfl

lemma n72_mem_NH (D : ℕ) (k x : ℤ) : (k, x) ∈ n72_NH D ↔
    20 * k ^ 2 - x ^ 2 = (D : ℤ) ∧ 0 < k ∧ 0 < x ∧ x < 4 * k := by
  simp only [n72_NH, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h3, h4⟩
    exact ⟨h3, by omega, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hk : k ≤ k ^ 2 := by nlinarith
    have hD : 4 * k ^ 2 < (D : ℤ) := by nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h4⟩

lemma n72_S5_even {D : ℕ} (h4 : D % 4 = 3) {p : ℤ × ℤ} (hp : p ∈ n72_S5 D) : p.2 % 2 = 0 := by
  have hp' : 5 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) := hp
  by_contra hc
  obtain ⟨t, ht⟩ : ∃ t, p.2 = 2 * t + 1 := ⟨p.2 / 2, by omega⟩
  rw [ht] at hp'
  rcases Int.even_or_odd' p.1 with ⟨u, hu | hu⟩ <;> rw [hu] at hp'
  · have : (D : ℤ) = 4 * (5 * t ^ 2 + 5 * t + 1 - u ^ 2) + 1 := by linear_combination -hp'
    omega
  · have : (D : ℤ) = 4 * (5 * t ^ 2 + 5 * t + 1 - u ^ 2 - u) := by linear_combination -hp'
    omega

/-- **The holomorphic projection coefficient in v245 Lemma P333.** For `D ≡ 3 (mod 4)`, the
`D`-th coefficient of the holomorphic projection of `R₅ = θ₄(5τ)·(ℋ̂ − ℋ)`,
`(D/4) Σ_{5y² − x² = D} (−1)^y ∫₀^∞ v^{−1/2}β(4πx²v)e^{−4πDv} dv`, converges absolutely and
equals `nh₅(D) = Σ_{20k² − x² = D, k > 0, 0 < x < 4k} (5k − x)`.

Scope: the sum is over all integer points of the conic (as an indicator function on `ℤ²`), with
`β = betaInt`; that this is the coefficient of `π_hol(R₅)` is not formalised.
[formalises: v245 Lemma P333 (the Tonelli and orbit step of the proof)] -/
theorem n72_step3_P333 {D : ℕ} (h4 : D % 4 = 3) :
    HasSum ((n72_S5 D).indicator fun p ↦ (D : ℝ) / 4 * (-1) ^ p.2.natAbs *
      ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (4 * π * (p.1 : ℝ) ^ 2 * v) *
        Real.exp (-(4 * π * D * v)))
      (n25_nh5 D : ℝ) := by
  have hD : (0 : ℝ) < D := by have : 0 < D := by omega
                              exact_mod_cast this
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  set F0 := (n72_NH D).image fun p ↦ (p.2, p.1) with hF0
  have hF0mem : ∀ x k : ℤ, (x, k) ∈ F0 ↔ (k, x) ∈ n72_NH D := fun x k ↦ by
    rw [hF0, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hq
    · intro h; exact ⟨_, h, rfl⟩
  have hG := n72_P20.hasSum_indicator (S := n72_S20 D) hDz
    (fun p hp ↦ by simp only [n72_P20, Nat.cast_ofNat]; exact hp)
    (fun p ↦ by
      simp only [n72_S20, Set.mem_ofPred_eq, n72_P20_perm]
      constructor <;> intro h <;> linear_combination h)
    (fun p hp ↦ by simpa [n72_S20] using hp)
    (fun p hp ↦ by
      have hp' : 20 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) := hp
      constructor <;> intro hx <;> simp only [n72_P20, Nat.cast_ofNat] at hx <;>
        rw [hx] at hp' <;>
        · have : (D : ℤ) = 4 * p.2 ^ 2 := by linear_combination -hp'
          omega)
    (Or.inl rfl) (fun _ ↦ 1) (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)
    (n72_double F0)
    (fun p ↦ by
      obtain ⟨x, k⟩ := p
      simp only [n72_mem_double, hF0mem, n72_mem_NH, n72_S20, Set.mem_ofPred_eq, n72_P20,
        Nat.cast_ofNat, abs_lt]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> refine ⟨by linear_combination h1,
          h2, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · exact Or.inr ⟨by linear_combination h1, h2, by omega, by omega⟩
        · exfalso
          have : (D : ℤ) = 4 * (5 * k ^ 2) := by linear_combination -h1
          omega
        · exact Or.inl ⟨h1, h2, hx, h4⟩)
  have hpos : ∀ p ∈ F0, 0 < p.1 := fun p hp ↦ by
    obtain ⟨x, k⟩ := p
    exact ((n72_mem_NH D k x).1 ((hF0mem x k).1 hp)).2.2.1
  rw [n72_P20.kappa_one, n72_sum_double hpos] at hG
  -- reindex `(x, k) ↦ (x, 2k)`
  have hinj : Function.Injective fun p : ℤ × ℤ ↦ (p.1, 2 * p.2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  rw [← hinj.hasSum_iff]
  · have hcomp : ((n72_S5 D).indicator fun p ↦ (D : ℝ) / 4 * (-1) ^ p.2.natAbs *
        ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (4 * π * (p.1 : ℝ) ^ 2 * v) *
          Real.exp (-(4 * π * D * v))) ∘ (fun p : ℤ × ℤ ↦ (p.1, 2 * p.2)) =
        fun p ↦ 1 / 4 * (n72_S20 D).indicator
          (fun p ↦ (fun _ ↦ (1 : ℝ)) p * (√(n72_P20.d : ℝ) * |(p.2 : ℝ)| - |(p.1 : ℝ)|)) p := by
      funext p
      simp only [Function.comp_apply]
      have hmem : (p.1, 2 * p.2) ∈ n72_S5 D ↔ p ∈ n72_S20 D := by
        simp only [n72_S5, n72_S20, Set.mem_ofPred_eq]
        constructor <;> intro h <;> linear_combination h
      by_cases hp : p ∈ n72_S20 D
      · have hp5 := hmem.2 hp
        have hp' : (5 : ℝ) * ((2 * p.2 : ℤ) : ℝ) ^ 2 - (p.1 : ℝ) ^ 2 = D := by
          have : 5 * (2 * p.2) ^ 2 - p.1 ^ 2 = (D : ℤ) := hp5
          exact_mod_cast this
        rw [Set.indicator_of_mem hp5, Set.indicator_of_mem hp,
          n72_integral_point (d := 5) hD (by exact_mod_cast hp')]
        have he : (-1 : ℝ) ^ (2 * p.2).natAbs = 1 := by
          rw [Int.natAbs_mul]; exact Even.neg_one_pow ⟨p.2.natAbs, by simp; ring⟩
        have hs : √(20 : ℝ) = 2 * √5 := by
          rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [he]
        simp only [n72_P20, Nat.cast_ofNat, hs]
        push_cast
        rw [abs_mul, abs_two]
        field_simp
      · rw [Set.indicator_of_notMem (fun h ↦ hp (hmem.1 h)), Set.indicator_of_notMem hp,
          mul_zero]
    rw [hcomp]
    convert hG.mul_left (1 / 4) using 1
    rw [n72_nh5_eq, Int.cast_sum, Finset.mul_sum, Finset.mul_sum, hF0, sum_image]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨k, x⟩ := p
      obtain ⟨-, -, hx, -⟩ := (n72_mem_NH D k x).1 hp
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx
      simp only [n72_P20, Nat.cast_ofNat]
      push_cast
      rw [abs_neg, abs_of_pos hx']
      ring
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
  · intro q hq
    rw [Set.indicator_of_notMem]
    intro hq5
    apply hq
    have := n72_S5_even h4 hq5
    exact ⟨(q.1, q.2 / 2), Prod.ext rfl (by dsimp only; omega)⟩

/-! ## Theorem 270 -/

/-- The unit `19 + 6√10`. -/
def n72_P10 : PellData := ⟨19, 6, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma n72_P10_perm (p : ℤ × ℤ) :
    n72_P10.perm p = (19 * p.1 + 60 * p.2, 6 * p.1 + 19 * p.2) := by
  simp only [PellData.perm_apply, PellData.fwd, n72_P10]; push_cast; ext <;> ring

/-- The points of `5j² − 2m² = D`, as pairs `(j, m)`. -/
def n72_T (D : ℕ) : Set (ℤ × ℤ) := {p | 5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ)}

/-- The points `(x, y) = (2m, j)` of `10y² − x² = 2D` with `x` even. -/
def n72_S10 (D : ℕ) : Set (ℤ × ℤ) := {p | 10 * p.2 ^ 2 - p.1 ^ 2 = 2 * (D : ℤ) ∧ p.1 % 2 = 0}

/-- The projection integral at a point of `5j² − 2m² = D`. -/
lemma n72_integral_T {D : ℝ} (hD : 0 < D) {j m : ℤ} (h : 5 * (j : ℝ) ^ 2 - 2 * m ^ 2 = D) :
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (8 * π * (m : ℝ) ^ 2 * v) *
      Real.exp (-(4 * π * D * v)) = (√10 * |(j : ℝ)| - 2 * |(m : ℝ)|) / (√2 * D) := by
  have h1 := integral_rpow_betaInt_exp (a := 8 * π * (m : ℝ) ^ 2) (b := 4 * π * D)
    (by positivity) (by positivity)
  have e1 : √(8 * π * (m : ℝ) ^ 2 + 4 * π * D) = 2 * √π * (√5 * |(j : ℝ)|) := by
    rw [show 8 * π * (m : ℝ) ^ 2 + 4 * π * D = (2 * √π) ^ 2 * (5 * (j : ℝ) ^ 2) by
      rw [mul_pow, Real.sq_sqrt pi_pos.le]; linear_combination -4 * π * h,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have e2 : √(8 * π * (m : ℝ) ^ 2) = 2 * √π * (√2 * |(m : ℝ)|) := by
    rw [show 8 * π * (m : ℝ) ^ 2 = (2 * √π) ^ 2 * (2 * (m : ℝ) ^ 2) by
      rw [mul_pow, Real.sq_sqrt pi_pos.le]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hs : √(10 : ℝ) = √2 * √5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  rw [h1, e1, e2, hs]
  have h20 : √(2 : ℝ) ≠ 0 := by positivity
  have hp0 : (4 * π : ℝ) ≠ 0 := by positivity
  rw [show 2 * √π * (2 * √π * (√5 * |(j : ℝ)|) - 2 * √π * (√2 * |(m : ℝ)|)) =
      (4 * π) * (√5 * |(j : ℝ)| - √2 * |(m : ℝ)|) by
      linear_combination (4 * (√5 * |(j : ℝ)| - √2 * |(m : ℝ)|)) * hpi,
    show √2 * √5 * |(j : ℝ)| - 2 * |(m : ℝ)| = √2 * (√5 * |(j : ℝ)| - √2 * |(m : ℝ)|) by
      linear_combination |(m : ℝ)| * h2,
    mul_div_mul_left _ _ hp0, mul_div_mul_left _ _ h20]

/-- **The holomorphic projection coefficient in Step 1 of v247 Theorem 270.** For `D ≡ 3 (mod 8)`,
`(D/(4√2)) Σ_{5j² − 2m² = D} ∫₀^∞ v^{−1/2}β(8πm²v)e^{−4πDv} dv` (over all `j, m ∈ ℤ`) converges
absolutely and equals `(2/3)·Σ_{𝓟(D)} (5j − 3m)/2`; the text's coefficient of
`π_hol(½θ₂(20τ)(ℋ̂ − ℋ)(2τ))`, the same sum over `j > 0` only, is half of it,
`(1/3)·n25_e_F10non D`.

Scope: the sum is over all integer points of the conic (both signs of `j`, as an indicator
function on `ℤ²`), with `β = betaInt`; that this is the coefficient of the holomorphic projection
is not formalised.
[formalises: v247 Theorem 270 (proof Step 1, the Pell sum of the projection)] -/
theorem n72_step3_T270 {D : ℕ} (h8 : D % 8 = 3) :
    HasSum ((n72_T D).indicator fun p ↦ (D : ℝ) / (4 * √2) *
      ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * betaInt (8 * π * (p.2 : ℝ) ^ 2 * v) *
        Real.exp (-(4 * π * D * v)))
      (2 / 3 * (n25_e_F10non D : ℝ)) := by
  have hD : (0 : ℝ) < D := by have : 0 < D := by omega
                              exact_mod_cast this
  have hDz : (0 : ℤ) < 2 * D := by have : (0 : ℤ) < D := by exact_mod_cast hD
                                   omega
  set F0 := (n25_e_pell D).image fun p ↦ (2 * p.2, p.1) with hF0
  have hF0mem : ∀ x y : ℤ, (x, y) ∈ F0 ↔ x % 2 = 0 ∧ (y, x / 2) ∈ n25_e_pell D := fun x y ↦ by
    rw [hF0, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      rw [show 2 * q.2 / 2 = q.2 by omega]
      exact hq
    · rintro ⟨hx, h⟩
      exact ⟨_, h, Prod.ext (by dsimp only; omega) rfl⟩
  have hodd : ∀ x y : ℤ, 10 * y ^ 2 - x ^ 2 = 2 * (D : ℤ) → x % 2 = 0 → y % 2 = 1 := by
    intro x y h hx
    obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
    by_contra hy
    obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
    have : (D : ℤ) = 2 * (10 * t ^ 2 - m ^ 2) :=
      mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination -h)
    omega
  have hG := n72_P10.hasSum_indicator (S := n72_S10 D) hDz
    (fun p hp ↦ by simp only [n72_P10, Nat.cast_ofNat]; exact hp.1)
    (fun p ↦ by
      simp only [n72_S10, Set.mem_ofPred_eq, n72_P10_perm]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨by linear_combination h, by omega⟩
      · rintro ⟨h, h2⟩; exact ⟨by linear_combination h, by omega⟩)
    (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := hp
      exact ⟨by simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination h1, by simp; omega⟩)
    (fun p hp ↦ by
      obtain ⟨hp', hx⟩ := hp
      have hy := hodd _ _ hp' hx
      constructor <;> intro h <;> simp only [n72_P10, Nat.cast_ofNat] at h <;> rw [h] at hx <;>
        omega)
    (Or.inl rfl) (fun _ ↦ 1) (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)
    (n72_double F0)
    (fun p ↦ by
      obtain ⟨x, y⟩ := p
      simp only [n72_mem_double, hF0mem, n25_e_mem_pell, n72_S10, Set.mem_ofPred_eq, n72_P10,
        Nat.cast_ofNat, abs_lt]
      constructor
      · rintro (⟨hx, h1, h2, h3, h4, h5⟩ | ⟨hx, h1, h2, h3, h4, h5⟩)
        · obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
          rw [show 2 * m / 2 = m by omega] at *
          exact ⟨⟨by linear_combination 2 * h1, by omega⟩, h2, by omega, by omega⟩
        · obtain ⟨m, rfl⟩ : ∃ m, x = -(2 * m) := ⟨-x / 2, by omega⟩
          simp only [neg_neg] at h1 h4 h5
          rw [show 2 * m / 2 = m by omega] at h1 h4 h5
          exact ⟨⟨by linear_combination 2 * h1, by omega⟩, h2, by omega, by omega⟩
      · rintro ⟨⟨h1, hx⟩, h2, h3, h4⟩
        have hy := hodd _ _ h1 hx
        obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
        rcases lt_trichotomy m 0 with hm | rfl | hm
        · right
          refine ⟨by omega, ?_⟩
          rw [show -(2 * m) / 2 = -m by omega]
          exact ⟨mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h1), h2, hy,
            by omega, by omega⟩
        · exfalso
          obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t + 1 := ⟨y / 2, by omega⟩
          obtain ⟨w, hw⟩ := Int.even_mul_succ_self t
          have : (D : ℤ) = 8 * (5 * w) + 5 :=
            mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination -h1 + 40 * hw)
          omega
        · left
          refine ⟨by omega, ?_⟩
          rw [show 2 * m / 2 = m by omega]
          exact ⟨mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h1), h2, hy, hm,
            by omega⟩)
  have hpos : ∀ p ∈ F0, 0 < p.1 := fun p hp ↦ by
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, h⟩ := (hF0mem x y).1 hp
    have := ((n25_e_mem_pell (D := D) y (x / 2)).1 h).2.2.2.1
    omega
  rw [n72_P10.kappa_one, n72_sum_double hpos] at hG
  have hinj : Function.Injective fun p : ℤ × ℤ ↦ (2 * p.2, p.1) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have h := (hinj.hasSum_iff (f := fun p ↦ 1 / 8 * (n72_S10 D).indicator
    (fun p ↦ (fun _ ↦ (1 : ℝ)) p * (√(n72_P10.d : ℝ) * |(p.2 : ℝ)| - |(p.1 : ℝ)|)) p)
    ?_).2 (hG.mul_left (1 / 8))
  · convert h using 1
    · funext p
      simp only [Function.comp_apply]
      have hmem : (2 * p.2, p.1) ∈ n72_S10 D ↔ p ∈ n72_T D := by
        simp only [n72_S10, n72_T, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, -⟩
          exact mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h1)
        · intro h1; exact ⟨by linear_combination 2 * h1, by omega⟩
      by_cases hp : p ∈ n72_T D
      · have hp' : 5 * (p.1 : ℝ) ^ 2 - 2 * (p.2 : ℝ) ^ 2 = D := by
          have : 5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ) := hp
          exact_mod_cast this
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.2 hp), n72_integral_T hD hp']
        have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h20 : √(2 : ℝ) ≠ 0 := by positivity
        simp only [n72_P10, Nat.cast_ofNat]
        push_cast
        rw [abs_mul, abs_two, div_mul_div_comm,
          show 4 * √2 * (√2 * (D : ℝ)) = 8 * D by linear_combination 4 * (D : ℝ) * h2]
        field_simp
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h ↦ hp (hmem.1 h)),
          mul_zero]
    · rw [n25_e_F10non, hF0, sum_image, Rat.cast_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨j, m⟩ := p
        obtain ⟨-, -, -, hm, -⟩ := (n25_e_mem_pell (D := D) j m).1 hp
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        simp only [n72_P10, Nat.cast_ofNat]
        push_cast
        rw [abs_neg, abs_mul, abs_two, abs_of_pos hm']
        ring
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 (by omega)
  · intro q hq
    rw [Set.indicator_of_notMem, mul_zero]
    intro hq10
    apply hq
    obtain ⟨-, hx⟩ := hq10
    exact ⟨(q.2, q.1 / 2), Prod.ext (by dsimp only; omega) rfl⟩

end MockTheta.N72
