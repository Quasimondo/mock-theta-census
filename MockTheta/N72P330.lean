module

public import MockTheta.N72Law
public import MockTheta.N72Check330
public import QSeries.Modular.ResidueProjection
public import QSeries.Modular.ValenceSubgroup
import Mathlib.Tactic

/-!
# v244 Lemma P330 from the odd Kronecker–Hurwitz relation (Vignéras route, valence on `Γ₀(1200)`)

Scope: v244 Lemma P330 (`MockTheta.N25.n25_HypP330`) given the odd Kronecker–Hurwitz relation
`QSeries.ClassNumber.KHOdd` (`n72_P330_of_KHOdd`).

* `f = θ₄(15τ)Ĥ(τ) − N̂(τ)/120 = Σ_D a(D)q^D` (`n72_F0_eq_qser`), `a(D) = A(D) − C(D)/120`
  (`n72_a`, `MockTheta.N72Vig15`), with polynomially bounded coefficients (`n72_polyBd`);
* `f(γτ) = (15 / d)(cτ + d)²f(τ)` on `Γ₀(240)` (`n72_F0_moebius`, `MockTheta.N72Law`);
* the projection `F = Σ_{j mod 20} c_j f(τ + j/20) = Σ_{D mod 20 ∈ {11, 19}} a(D)q^D`
  (`QSeries.Modular.qser_residueProj`) satisfies `F(γτ) = (15 / d)(cτ + d)²F(τ)` on `Γ₀(1200)`
  (`n72_F_moebius`): `T^{j/20}γ = γ_j T^{j'/20}` with `j' ≡ jd² (mod 20)`, `γ_j ∈ Γ₀(240)` with
  the same `cτ + d` and `d`-entry `≡ d (mod 60)`, and `c_{j'} = c_j` since `d² ≡ 1, 9 (mod 20)`
  permutes `{11, 19}`;
* the class `D ≡ 11, 19 (mod 20)` is the class `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)` of P330, on
  which `a(D)` is the difference of the two sides of P330 (`n72_a_class`); it vanishes for
  `D < 600` by the kernel check `n72_P330_lt`, so `F = O(e^{−2π·600 Im τ})`;
* `2·[SL₂(ℤ) : Γ₀(1200)] ≤ 2·2880 < 12·600`, so `F = 0` (`eq_zero_of_projInvariant_Gamma0`), and
  the uniqueness of `q`-coefficients gives P330 for all `D`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular
open MockTheta.N25
open UpperHalfPlane hiding I
open scoped MatrixGroups Manifold

namespace MockTheta.N72

/-! ## The coefficients -/

/-- `a(D) = A(D) − C(D)/120`, the coefficients of `θ₄(15τ)Ĥ(τ) − N̂(τ)/120`. -/
def n72_a (D : ℕ) : ℂ := ((n72_vA D - n72_vC D / 120 : ℚ) : ℂ)

lemma n72_abs_vA (D : ℕ) : |n72_vA D| ≤ (2 * D + 1) * (27 * D ^ 3 + 1) := by
  unfold n72_vA
  have hc : ((n72_vYs D).card : ℚ) ≤ 2 * D + 1 := by
    have h1 : (n72_vYs D).card ≤ (Icc (-(D : ℤ)) D).card := card_filter_le _ _
    rw [Int.card_Icc] at h1
    have h2 : ((D : ℤ) + 1 - -(D : ℤ)).toNat = 2 * D + 1 := by omega
    rw [h2] at h1
    exact_mod_cast h1
  calc |∑ y ∈ n72_vYs D, (n72_vchi y : ℚ) * hurwitzH (D - 15 * y.natAbs ^ 2)|
      ≤ ∑ y ∈ n72_vYs D, |(n72_vchi y : ℚ) * hurwitzH (D - 15 * y.natAbs ^ 2)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ n72_vYs D, (27 * (D : ℚ) ^ 3 + 1) := by
        refine sum_le_sum fun y _ ↦ ?_
        have hχ : |(n72_vchi y : ℚ)| = 1 := by unfold n72_vchi; split_ifs <;> simp
        rw [abs_mul, hχ, one_mul]
        refine (abs_hurwitzH_le _).trans ?_
        have : ((D - 15 * y.natAbs ^ 2 : ℕ) : ℚ) ≤ D := by exact_mod_cast Nat.sub_le _ _
        have h0 : (0 : ℚ) ≤ ((D - 15 * y.natAbs ^ 2 : ℕ) : ℚ) := Nat.cast_nonneg _
        gcongr
    _ = (n72_vYs D).card * (27 * (D : ℚ) ^ 3 + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

lemma n72_sign_bd (a : ℤ) : -1 ≤ Int.sign a ∧ Int.sign a ≤ 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos h]; omega

lemma n72_abs_vW {D : ℕ} {n : ℤ × ℤ} (hn : n ∈ n72_vT D) : |n72_vW n| ≤ 960 * D := by
  simp only [n72_vT, mem_filter, mem_product, mem_Icc] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hn
  unfold n72_vW
  have hχ : |n72_vchi n.1| = 1 := by unfold n72_vchi; split_ifs <;> simp
  rw [abs_mul, abs_mul, hχ, mul_one]
  have hs : |Int.sign (-2 * n.2) - Int.sign (30 * n.1 - 8 * n.2)| ≤ 2 := by
    have := n72_sign_bd (-2 * n.2); have := n72_sign_bd (30 * n.1 - 8 * n.2)
    rw [abs_le]; constructor <;> omega
  have hL : |120 * n.1 - 30 * n.2| ≤ 480 * D := by rw [abs_le]; constructor <;> omega
  calc _ ≤ 2 * (480 * (D : ℤ)) := mul_le_mul hs hL (abs_nonneg _) (by norm_num)
    _ = _ := by ring

lemma n72_abs_vC (D : ℕ) : |n72_vC D| ≤ (4 * D + 1) * (16 * D + 1) * (960 * D) := by
  unfold n72_vC
  have hc : ((n72_vT D).card : ℤ) ≤ (4 * D + 1) * (16 * D + 1) := by
    have h1 : (n72_vT D).card ≤ ((Icc (-(2 * D : ℤ)) (2 * D)) ×ˢ
        (Icc (-(8 * D : ℤ)) (8 * D))).card := card_filter_le _ _
    rw [card_product, Int.card_Icc, Int.card_Icc] at h1
    have h2 : ((2 * D : ℤ) + 1 - -(2 * D : ℤ)).toNat = 4 * D + 1 := by omega
    have h3 : ((8 * D : ℤ) + 1 - -(8 * D : ℤ)).toNat = 16 * D + 1 := by omega
    rw [h2, h3] at h1
    exact_mod_cast h1
  calc |∑ n ∈ n72_vT D, n72_vW n| ≤ ∑ n ∈ n72_vT D, |n72_vW n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ n72_vT D, 960 * (D : ℤ) := sum_le_sum fun n hn ↦ n72_abs_vW hn
    _ = (n72_vT D).card * (960 * (D : ℤ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- The coefficients `a(D)` are polynomially bounded: `‖a(D)‖ ≤ 566 (D + 1)⁴`. -/
theorem n72_polyBd : PolyBdC n72_a := by
  refine ⟨566, 4, fun D ↦ ?_⟩
  rw [n72_a, norm_ratCast]
  have hA := n72_abs_vA D
  have hC : |(n72_vC D : ℚ)| ≤ (4 * D + 1) * (16 * D + 1) * (960 * D) := by
    exact_mod_cast n72_abs_vC D
  have hq : |n72_vA D - n72_vC D / 120| ≤ 566 * ((D : ℚ) + 1) ^ 4 := by
    have h1 : |n72_vA D - n72_vC D / 120| ≤ |n72_vA D| + |(n72_vC D : ℚ)| / 120 := by
      rw [← abs_of_pos (by norm_num : (0 : ℚ) < 120), ← abs_div]
      exact abs_sub _ _
    have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg D
    refine h1.trans ?_
    nlinarith [pow_le_pow_left₀ hD (le_refl (D : ℚ)) 2, mul_nonneg hD hD,
      mul_nonneg (mul_nonneg hD hD) hD, mul_nonneg (mul_nonneg (mul_nonneg hD hD) hD) hD]
  have hq' : ((|n72_vA D - n72_vC D / 120| : ℚ) : ℝ) ≤ ((566 * ((D : ℚ) + 1) ^ 4 : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hq' ⊢
  exact hq'

/-- `f = θ₄(15τ)Ĥ(τ) − N̂(τ)/120 = Σ_D a(D) q^D` on `ℍ`. -/
theorem n72_F0_eq_qser {τ : ℂ} (hτ : 0 < τ.im) : n72_F0 τ = qser n72_a τ :=
  (n72_vig_hasSum hτ).tsum_eq.symm

/-! ## The class of P330 -/

/-- `A(D)` is the left side of P330 for `D ≡ 3 (mod 4)`, `5 ∤ D`. -/
lemma n72_vA_eq_n25 {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 ≠ 0) :
    n72_vA D = ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 15 * y ^ 2) := by
  rw [n72_vA, n72_vYs, sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  have hpow : (-1 : ℚ) ^ y.natAbs = (n72_vchi y : ℚ) := by
    exact_mod_cast n72_neg_one_pow_natAbs_int y
  split_ifs with h
  · have hpos : 0 < (D : ℤ) - 15 * y ^ 2 := by
      have h' : ((15 * y.natAbs ^ 2 : ℕ) : ℤ) ≤ D := by exact_mod_cast h
      push_cast at h'
      rw [sq_abs] at h'
      rcases h'.lt_or_eq with h'' | h''
      · omega
      · exfalso
        have : (D : ℤ) % 5 = 0 := by rw [← h'']; omega
        omega
    rw [hpow, n72_n25H_eq_fast, ← hurwitzH_eq_fast]
    simp only [show ¬ ((D : ℤ) - 15 * y ^ 2 ≤ 0) by omega, ↓reduceIte]
    congr 2
    have : ((D - 15 * y.natAbs ^ 2 : ℕ) : ℤ) = (D : ℤ) - 15 * y ^ 2 := by
      rw [Nat.cast_sub h]; push_cast; rw [sq_abs]
    omega
  · have hneg : (D : ℤ) - 15 * y ^ 2 ≤ 0 := by
      have h' : ¬ ((15 * y.natAbs ^ 2 : ℕ) : ℤ) ≤ D := by exact_mod_cast h
      push_cast at h'
      rw [sq_abs] at h'
      omega
    rw [n25_H]
    simp only [show ¬ (0 < (D : ℤ) - 15 * y ^ 2) by omega, ↓reduceIte, mul_zero]

/-- The left side of P330. -/
def n72_L (D : ℕ) : ℚ := ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 15 * y ^ 2)

/-- The right side of P330. -/
def n72_R (D : ℕ) : ℚ :=
  ∑ p ∈ (n25_dFD D : Finset (ℤ × ℤ)), (-1 : ℚ) ^ (p.2 - 1).natAbs * (3 * (p.2 : ℚ) - p.1)

/-- **On the class of P330 the coefficient `a(D)` is the difference of the two sides**. -/
lemma n72_a_class {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    n72_a D = ((n72_L D - n72_R D : ℚ) : ℂ) := by
  have h5' : D % 5 ≠ 0 := by omega
  rw [n72_a, n72_vig_coeff h4 h5', n72_vA_eq_n25 h4 h5', n72_L, n72_R]
  congr 2
  push_cast [n25_dσ2]
  rfl

/-- The residues `11, 19` mod `20`: `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`. -/
def n72_S : Finset ℕ := {11, 19}

lemma n72_mem_S {D : ℕ} : D % 20 ∈ n72_S ↔ D % 4 = 3 ∧ (D % 5 = 1 ∨ D % 5 = 4) := by
  simp only [n72_S, mem_insert, mem_singleton]
  omega

/-- The projected coefficients vanish below `600` (kernel check `n72_P330_lt`). -/
lemma n72_b_lt {D : ℕ} (hD : D < 600) : residueProj 20 n72_S n72_a D = 0 := by
  unfold residueProj
  split_ifs with h
  · obtain ⟨h4, h5⟩ := n72_mem_S.1 h
    rw [n72_a_class h4 h5, n72_L, n72_R, n72_P330_lt hD h4 h5, sub_self, Rat.cast_zero]
  · rfl

/-! ## The projection and its law on `Γ₀(1200)` -/

/-- `F = Σ_{D mod 20 ∈ {11, 19}} a(D) q^D`. -/
def n72_F (τ : ℂ) : ℂ := qser (residueProj 20 n72_S n72_a) τ

lemma n72_S_lt : ∀ s ∈ n72_S, s < 20 := by decide

/-- `F(τ) = Σ_{j < 20} c_j f(τ + j/20)`. -/
lemma n72_F_eq_sum {τ : ℂ} (hτ : 0 < τ.im) :
    n72_F τ = ∑ j ∈ range 20, projCoef 20 n72_S j * n72_F0 (τ + j / 20) := by
  rw [n72_F, ← qser_residueProj n72_polyBd (by norm_num) n72_S_lt hτ]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [n72_F0_eq_qser (by simpa using hτ)]
  push_cast
  rfl

lemma n72_e20_congr {x y : ℤ} (h : x % 20 = y % 20) :
    cexp (-(2 * π * I * x / 20)) = cexp (-(2 * π * I * y / 20)) := by
  obtain ⟨t, ht⟩ := Int.ModEq.dvd (show y ≡ x [ZMOD 20] from h.symm)
  have hx : (x : ℂ) = y + 20 * t := by
    have : x = y + 20 * t := by linarith
    rw [this]; push_cast; ring
  rw [hx, show -(2 * π * I * ((y : ℂ) + 20 * t) / 20) = -(2 * π * I * y / 20) + (-t : ℤ) *
    (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n72_projCoef_S (j : ℕ) : projCoef 20 n72_S j =
    (1 / 20) * (cexp (-(2 * π * I * ((11 * j : ℕ) : ℤ) / 20)) +
      cexp (-(2 * π * I * ((19 * j : ℕ) : ℤ) / 20))) := by
  rw [projCoef, n72_S, sum_pair (by norm_num)]
  push_cast
  ring_nf

/-- `c_{j'} = c_j` for `j' ≡ ju (mod 20)`, `u ≡ 1, 9 (mod 20)`. -/
lemma n72_projCoef_eq {j j' : ℕ} {u : ℤ} (hu : u % 20 = 1 ∨ u % 20 = 9)
    (hj : (j' : ℤ) % 20 = (j * u) % 20) : projCoef 20 n72_S j' = projCoef 20 n72_S j := by
  rw [Int.mul_emod] at hj
  rw [n72_projCoef_S, n72_projCoef_S]
  rcases hu with hu | hu <;> rw [hu] at hj
  · rw [n72_e20_congr (x := ((11 * j' : ℕ) : ℤ)) (y := ((11 * j : ℕ) : ℤ)) (by push_cast; omega),
      n72_e20_congr (x := ((19 * j' : ℕ) : ℤ)) (y := ((19 * j : ℕ) : ℤ)) (by push_cast; omega)]
  · rw [n72_e20_congr (x := ((11 * j' : ℕ) : ℤ)) (y := ((19 * j : ℕ) : ℤ)) (by push_cast; omega),
      n72_e20_congr (x := ((19 * j' : ℕ) : ℤ)) (y := ((11 * j : ℕ) : ℤ)) (by push_cast; omega),
      add_comm]

lemma n72_sq_mod20 {d : ℤ} (h2 : d % 2 = 1) (h5 : d % 5 ≠ 0) :
    d ^ 2 % 20 = 1 ∨ d ^ 2 % 20 = 9 := by
  have h : d % 20 = 1 ∨ d % 20 = 3 ∨ d % 20 = 7 ∨ d % 20 = 9 ∨ d % 20 = 11 ∨ d % 20 = 13 ∨
      d % 20 = 17 ∨ d % 20 = 19 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

lemma n72_mod20_inv {x u v : ℤ} (huv : (u * v) % 20 = 1) :
    ((x * u ^ 2 % 20) * v ^ 2) % 20 = x % 20 := by
  rw [Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl 20), ← Int.mul_emod,
    show x * u ^ 2 * v ^ 2 = x * (u * v) ^ 2 by ring, Int.mul_emod x, pow_two, Int.mul_emod (u * v),
    huv]
  norm_num

lemma n72_toNat_mod20 (x : ℤ) : (((x % 20).toNat : ℕ) : ℤ) = x % 20 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

lemma n72_projCoef_sq {d : ℤ} (hu : d ^ 2 % 20 = 1 ∨ d ^ 2 % 20 = 9) (j : ℕ) :
    projCoef 20 n72_S (((j : ℤ) * d ^ 2 % 20).toNat) = projCoef 20 n72_S j := by
  refine n72_projCoef_eq hu ?_
  rw [n72_toNat_mod20, Int.emod_emod_of_dvd _ (dvd_refl 20)]

/-- **Reindexing** `j ↦ jd² mod 20`: for `ad ≡ 1 (mod 20)`,
`Σ_j c_j g(jd² mod 20) = Σ_j c_j g(j)`. -/
lemma n72_sum_reindex (g : ℕ → ℂ) {a d : ℤ} (had : (a * d) % 20 = 1) :
    ∑ j ∈ range 20, projCoef 20 n72_S j * g (((j : ℤ) * d ^ 2 % 20).toNat) =
      ∑ j ∈ range 20, projCoef 20 n72_S j * g j := by
  have hda : (d * a) % 20 = 1 := by rw [mul_comm]; exact had
  have hd2 : d % 2 = 1 := by
    have : (a * d) % 2 = 1 := by
      have := Int.emod_emod_of_dvd (a * d) (show (2 : ℤ) ∣ 20 by norm_num); omega
    rw [Int.mul_emod] at this
    rcases Int.emod_two_eq_zero_or_one d with h | h <;> rw [h] at this <;> simp_all
  have hd5 : d % 5 ≠ 0 := by
    intro h
    have : (a * d) % 5 = 1 := by
      have := Int.emod_emod_of_dvd (a * d) (show (5 : ℤ) ∣ 20 by norm_num); omega
    rw [Int.mul_emod, h] at this
    simp at this
  have hu := n72_sq_mod20 hd2 hd5
  refine sum_nbij' (fun j ↦ ((j : ℤ) * d ^ 2 % 20).toNat) (fun j ↦ ((j : ℤ) * a ^ 2 % 20).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j _
    rw [mem_range]
    have := Int.emod_lt_of_pos ((j : ℤ) * d ^ 2) (by norm_num : (0 : ℤ) < 20)
    have := n72_toNat_mod20 ((j : ℤ) * d ^ 2)
    omega
  · intro j _
    rw [mem_range]
    have := Int.emod_lt_of_pos ((j : ℤ) * a ^ 2) (by norm_num : (0 : ℤ) < 20)
    have := n72_toNat_mod20 ((j : ℤ) * a ^ 2)
    omega
  · intro j hj
    rw [mem_range] at hj
    have h := n72_mod20_inv (x := (j : ℤ)) hda
    rw [n72_toNat_mod20, h]
    omega
  · intro j hj
    rw [mem_range] at hj
    have h := n72_mod20_inv (x := (j : ℤ)) had
    rw [n72_toNat_mod20, h]
    omega
  · intro j _
    rw [n72_projCoef_sq hu j]

/-- **One shifted term**: for `ad − bc = 1`, `c = 1200k` and `j' = jd² mod 20`,
`f(γτ + j/20) = (15 / d)(cτ + d)² f(τ + j'/20)`. -/
lemma n72_F0_shift (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) {k : ℤ}
    (hc : c = 1200 * k) (j : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    n72_F0 ((a * τ + b) / (c * τ + d) + j / 20) = moebChi 15 1 d * (c * τ + d) ^ 2 *
      n72_F0 (τ + (((j : ℤ) * d ^ 2 % 20).toNat : ℕ) / 20) := by
  set j' : ℕ := ((j : ℤ) * d ^ 2 % 20).toNat with hj'd
  set q : ℤ := (j : ℤ) * d ^ 2 / 20 with hq
  have hj'' : (j' : ℤ) = j * d ^ 2 - 20 * q := by
    rw [hj'd, n72_toNat_mod20, Int.emod_def]
  set m : ℤ := -60 * b * k * d * j + a * q with hmd
  have hm : d * j - a * j' = 20 * m := by
    rw [hmd]; linear_combination (-a) * hj'' + (-(d * j)) * hdet + (-(b * d * j)) * hc
  have hdetj : (a + 60 * k * j) * (d - 60 * k * j') - (b + m - 3 * k * j * j') * c = 1 := by
    linear_combination hdet + 60 * k * hm + (-(m - 3 * k * j * j')) * hc
  have hσ : 0 < (τ + (j' : ℂ) / 20).im := by simpa using hτ
  have h := n72_F0_moebius hKH hdetj ⟨5 * k, by rw [hc]; ring⟩ hσ
  have hW0 : (c : ℂ) * τ + d ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him
    rcases mul_eq_zero.1 him with h1 | h1
    · have hc0 : c = 0 := by exact_mod_cast h1
      have hd0 : d = 0 := by
        have : (d : ℝ) = 0 := by simpa [hc0] using congrArg Complex.re h0
        exact_mod_cast this
      rw [hc0, hd0] at hdet; simp at hdet
    · linarith
  have hcC : (c : ℂ) = 1200 * k := by rw [hc]; push_cast; ring
  have hmC : (d : ℂ) * j - a * j' = 20 * m := by exact_mod_cast hm
  have hden : (c : ℂ) * (τ + (j' : ℂ) / 20) + ((d - 60 * k * j' : ℤ) : ℂ) = c * τ + d := by
    push_cast; rw [hcC]; ring
  have harg : (((a + 60 * k * j : ℤ) : ℂ) * (τ + (j' : ℂ) / 20) +
      ((b + m - 3 * k * j * j' : ℤ) : ℂ)) /
      ((c : ℂ) * (τ + (j' : ℂ) / 20) + ((d - 60 * k * j' : ℤ) : ℂ)) =
      (a * τ + b) / (c * τ + d) + j / 20 := by
    rw [hden, div_add' _ _ _ hW0]
    congr 1
    push_cast
    linear_combination (-((j : ℂ) * τ / 20)) * hcC + (-1 / 20 : ℂ) * hmC
  have hchi : moebChi 15 1 (d - 60 * k * j') = moebChi 15 1 d := by
    refine moebChi_congr 15 1 ?_
    rw [show d - 60 * k * j' = d + ((4 * (15 * 1) : ℕ) : ℤ) * (-(k * j')) by push_cast; ring,
      Int.add_mul_emod_self_left]
  rw [harg, hchi, hden] at h
  exact h

/-- **The law of `F` on `Γ₀(1200)`** (given `KHOdd`): for `ad − bc = 1` with `1200 ∣ c`,
`F(γτ) = (15 / d)(cτ + d)² F(τ)`. -/
theorem n72_F_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 1200 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_F ((a * τ + b) / (c * τ + d)) = moebChi 15 1 d * (c * τ + d) ^ 2 * n72_F τ := by
  obtain ⟨k, hk⟩ := hc
  have hw := im_moebius_pos hdet hτ
  have had : (a * d) % 20 = 1 := by
    rw [show a * d = 1 + 20 * (60 * b * k) by rw [hk] at hdet; linear_combination hdet,
      Int.add_mul_emod_self_left]
    rfl
  rw [n72_F_eq_sum hw, n72_F_eq_sum hτ]
  rw [sum_congr rfl fun j _ ↦ by rw [n72_F0_shift hKH hdet hk j hτ]]
  have := n72_sum_reindex (fun n : ℕ ↦ n72_F0 (τ + (n : ℂ) / 20)) had
  rw [← this, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-! ## The valence step and P330 -/

/-- **`F = 0`** (given `KHOdd`): `F` is projectively invariant of weight `2` on `Γ₀(1200)`,
`O(e^{−2π·600 Im τ})` at `i∞`, and `2·2880 < 12·600`. -/
theorem n72_F_eq_zero (hKH : KHOdd) {τ : ℂ} (hτ : 0 < τ.im) : n72_F τ = 0 := by
  have hb := polyBdC_residueProj n72_polyBd 20 n72_S
  set f : ℍ → ℂ := fun τ ↦ n72_F τ with hf
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (qser_differentiableOn hb).congr fun τ hτ ↦ ?_
    simp only [hf, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
    rfl
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 1200 → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * f τ := by
    intro γ hγ
    refine ⟨moebChi 15 1 (γ 1 1), fun τ ↦ ?_⟩
    have hc : (1200 : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1200).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.2; rw [Matrix.det_fin_two] at this; exact this
    have h := n72_F_moebius hKH hdet hc τ.im_pos
    simp only [hf]
    rw [coe_specialLinearGroup_apply]
    simpa using h
  obtain ⟨K, A, hK⟩ := qser_growth hb
  obtain ⟨K', hK'⟩ := qser_decay hb (B := 600) fun n hn ↦ n72_b_lt hn
  have hzero := eq_zero_of_projInvariant_Gamma0 (N := 1200) (by norm_num) (k := 2) f hmd hinv
    ⟨K, A, fun τ ↦ hK τ τ.im_pos⟩ 600 ⟨K', 1, fun τ hτ ↦ by
      have := hK' τ hτ; push_cast at this; exact this⟩
    2880 index_Gamma0_twelveHundred_le (by norm_num)
  exact hzero ⟨τ, hτ⟩

/-- **v244 Lemma P330, given the odd Kronecker–Hurwitz relation**: for `D ≡ 3 (mod 4)` and
`D ≡ ±1 (mod 5)`, `Σ_y (−1)^y H(D − 15y²) = Σ_{𝓕(D)} (−1)^{y−1}(3y − x)`
(`n25_HypP330`).

Scope: conditional on `KHOdd` (Zagier's `Γ₀(4)` law of `Ĥ` is proved from it); the proof is the
Vignéras route (`θ₄(15τ)Ĥ − N̂/120` instead of the holomorphic projection of the text) with the
valence bound on `Γ₀(1200)`, the coefficients below `600` by the kernel check `n72_P330_lt`.
[formalises: v244 Lemma P330 (given the odd Kronecker–Hurwitz relation)] -/
theorem n72_P330_of_KHOdd (hKH : KHOdd) : n25_HypP330 := by
  intro D h4 h5
  have hz := qser_eq_zero (polyBdC_residueProj n72_polyBd 20 n72_S)
    (fun τ hτ ↦ n72_F_eq_zero hKH hτ) D
  simp only [residueProj, n72_mem_S.2 ⟨h4, h5⟩, ↓reduceIte] at hz
  rw [n72_a_class h4 h5] at hz
  have h : n72_L D - n72_R D = 0 := by exact_mod_cast hz
  exact sub_eq_zero.1 h

end MockTheta.N72
