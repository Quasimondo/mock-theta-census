module

public import MockTheta.N72Law5
public import MockTheta.N72P330
public import MockTheta.N72Check333
public import QSeries.Modular.RogersRamanujanEisenstein
public import QSeries.Modular.ValenceFourHundred
import Mathlib.Tactic

/-!
# v245 Lemma P333 from the odd Kronecker–Hurwitz relation (valence on `Γ₀(400)`)

Scope: v245 Lemma P333 (`MockTheta.N25.n25_HypP333`) given the odd Kronecker–Hurwitz relation
`QSeries.ClassNumber.KHOdd` (`n72_P333_of_KHOdd`).

* `f = θ₄(5τ)Ĥ(τ) − N̂(τ)/160` (`n72_gF0`, `MockTheta.N72Vig5`, `MockTheta.N72Law5`) has the
  coefficients `A(D) − C(D)/160 = A(D) + nh₅(D)` for `D ≡ 3 (mod 4)` and the law
  `f(γτ) = (5 / d)(cτ + d)²f(τ)` on `Γ₀(80)`;
* `E = (5/2πi)·R′/R`, `R = ϑ_{10,3}/ϑ_{10,1}` the Rogers–Ramanujan ratio, has the coefficients
  `1, −5σ₁^{χ₅}(N)` and the same law on `Γ₀(5)` (`QSeries.Modular.rrEis_hasSum`,
  `QSeries.Modular.rrEis_moebius`); this replaces Miyake's `E₂^{χ₅,1}` of the text;
* `G = f + E/20 = Σ_D a(D)q^D` (`n72_gG_eq_qser`), and on the class `D ≡ 11, 19 (mod 20)`,
  `a(D)` is the difference of the two sides of P333 (`n72_ga_class`);
* the projection `F = Σ_{D mod 20 ∈ {11, 19}} a(D)q^D` has the law `(5 / d)(cτ + d)²` on
  `Γ₀(400)` (`n72_gF_moebius`; as for P330, with the shifted matrices
  `(a + 20kj, b + m − kjj'; c, d − 20kj') ∈ Γ₀(80)` for `c = 400k`);
* `a(D) = 0` for `D < 130` (kernel check `n72_P333_lt`) and `2·[SL₂(ℤ) : Γ₀(400)] ≤ 2·720 <
  12·130`, so `F = 0` and P333 holds for all `D`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular
open MockTheta.N25
open UpperHalfPlane hiding I
open scoped MatrixGroups Manifold

namespace MockTheta.N72

/-! ## The coefficients -/

/-- The coefficients `A(D) − C(D)/160` of `f = θ₄(5τ)Ĥ − N̂/160`. -/
def n72_gb0 (D : ℕ) : ℂ := ((n72_gA D - n72_gC D / 160 : ℚ) : ℂ)

/-- `a(D) = A(D) − C(D)/160 + E_D/20`, the coefficients of `G = f + E/20`. -/
def n72_ga (D : ℕ) : ℂ := n72_gb0 D + rrEisCoeff D / 20

lemma n72_abs_gA (D : ℕ) : |n72_gA D| ≤ (2 * D + 1) * (27 * D ^ 3 + 1) := by
  unfold n72_gA
  have hc : ((n72_gYs D).card : ℚ) ≤ 2 * D + 1 := by
    have h1 : (n72_gYs D).card ≤ (Icc (-(D : ℤ)) D).card := card_filter_le _ _
    rw [Int.card_Icc] at h1
    have h2 : ((D : ℤ) + 1 - -(D : ℤ)).toNat = 2 * D + 1 := by omega
    rw [h2] at h1
    exact_mod_cast h1
  calc |∑ y ∈ n72_gYs D, (n72_vchi y : ℚ) * hurwitzH (D - 5 * y.natAbs ^ 2)|
      ≤ ∑ y ∈ n72_gYs D, |(n72_vchi y : ℚ) * hurwitzH (D - 5 * y.natAbs ^ 2)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ n72_gYs D, (27 * (D : ℚ) ^ 3 + 1) := by
        refine sum_le_sum fun y _ ↦ ?_
        have hχ : |(n72_vchi y : ℚ)| = 1 := by unfold n72_vchi; split_ifs <;> simp
        rw [abs_mul, hχ, one_mul]
        refine (abs_hurwitzH_le _).trans ?_
        have : ((D - 5 * y.natAbs ^ 2 : ℕ) : ℚ) ≤ D := by exact_mod_cast Nat.sub_le _ _
        have h0 : (0 : ℚ) ≤ ((D - 5 * y.natAbs ^ 2 : ℕ) : ℚ) := Nat.cast_nonneg _
        gcongr
    _ = (n72_gYs D).card * (27 * (D : ℚ) ^ 3 + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

lemma n72_abs_gW {D : ℕ} {n : ℤ × ℤ} (hn : n ∈ n72_gT D) : |n72_gW n| ≤ 6100 * D := by
  simp only [n72_gT, mem_filter, mem_product, mem_Icc] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hn
  unfold n72_gW
  have hχ : |n72_vchi n.1| = 1 := by unfold n72_vchi; split_ifs <;> simp
  rw [abs_mul, abs_mul, hχ, mul_one]
  have hs : |Int.sign (-2 * n.2) - Int.sign (40 * n.1 - 18 * n.2)| ≤ 2 := by
    have := n72_sign_bd (-2 * n.2); have := n72_sign_bd (40 * n.1 - 18 * n.2)
    rw [abs_le]; constructor <;> omega
  have hL : |90 * n.1 - 40 * n.2| ≤ 3050 * D := by rw [abs_le]; constructor <;> omega
  calc _ ≤ 2 * (3050 * (D : ℤ)) := mul_le_mul hs hL (abs_nonneg _) (by norm_num)
    _ = _ := by ring

lemma n72_abs_gC (D : ℕ) : |n72_gC D| ≤ (34 * D + 1) * (76 * D + 1) * (6100 * D) := by
  unfold n72_gC
  have hc : ((n72_gT D).card : ℤ) ≤ (34 * D + 1) * (76 * D + 1) := by
    have h1 : (n72_gT D).card ≤ ((Icc (-(17 * D : ℤ)) (17 * D)) ×ˢ
        (Icc (-(38 * D : ℤ)) (38 * D))).card := card_filter_le _ _
    rw [card_product, Int.card_Icc, Int.card_Icc] at h1
    have h2 : ((17 * D : ℤ) + 1 - -(17 * D : ℤ)).toNat = 34 * D + 1 := by omega
    have h3 : ((38 * D : ℤ) + 1 - -(38 * D : ℤ)).toNat = 76 * D + 1 := by omega
    rw [h2, h3] at h1
    exact_mod_cast h1
  calc |∑ n ∈ n72_gT D, n72_gW n| ≤ ∑ n ∈ n72_gT D, |n72_gW n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ n72_gT D, 6100 * (D : ℤ) := sum_le_sum fun n hn ↦ n72_abs_gW hn
    _ = (n72_gT D).card * (6100 * (D : ℤ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- `‖A(D) − C(D)/160‖ ≤ 10⁵ (D + 1)⁴`. -/
theorem n72_gb0_polyBd : PolyBdC n72_gb0 := by
  refine ⟨100000, 4, fun D ↦ ?_⟩
  rw [n72_gb0, norm_ratCast]
  have hA := n72_abs_gA D
  have hC : |(n72_gC D : ℚ)| ≤ (34 * D + 1) * (76 * D + 1) * (6100 * D) := by
    exact_mod_cast n72_abs_gC D
  set t : ℚ := (D : ℚ) + 1 with ht
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg D
  have hDt : (D : ℚ) ≤ t := by rw [ht]; linarith
  have h1t : (1 : ℚ) ≤ t := by rw [ht]; linarith
  have hA' : (2 * (D : ℚ) + 1) * (27 * D ^ 3 + 1) ≤ 54 * t ^ 4 := by
    have e1 : 2 * (D : ℚ) + 1 ≤ 2 * t := by linarith
    have e2 : 27 * (D : ℚ) ^ 3 + 1 ≤ 27 * t ^ 3 := by
      rw [ht]; nlinarith [pow_nonneg hD 2]
    calc _ ≤ (2 * t) * (27 * t ^ 3) := mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have hC' : (34 * (D : ℚ) + 1) * (76 * D + 1) * (6100 * D) ≤ 15762400 * t ^ 4 := by
    have e1 : 34 * (D : ℚ) + 1 ≤ 34 * t := by linarith
    have e2 : 76 * (D : ℚ) + 1 ≤ 76 * t := by linarith
    have e3 : 6100 * (D : ℚ) ≤ 6100 * t := by linarith
    have e4 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ h1t (by norm_num)
    calc _ ≤ (34 * t) * (76 * t) * (6100 * t) := by gcongr
      _ = 15762400 * t ^ 3 := by ring
      _ ≤ _ := by linarith
  have hq : |n72_gA D - n72_gC D / 160| ≤ 100000 * t ^ 4 := by
    have h1 : |n72_gA D - n72_gC D / 160| ≤ |n72_gA D| + |(n72_gC D : ℚ)| / 160 := by
      rw [← abs_of_pos (by norm_num : (0 : ℚ) < 160), ← abs_div]
      exact abs_sub _ _
    have : (0 : ℚ) ≤ t ^ 4 := by positivity
    linarith
  have hq' : ((|n72_gA D - n72_gC D / 160| : ℚ) : ℝ) ≤ ((100000 * t ^ 4 : ℚ) : ℝ) := by
    exact_mod_cast hq
  rw [ht] at hq'
  push_cast at hq' ⊢
  exact hq'

/-- The coefficients `a(D)` are polynomially bounded. -/
theorem n72_ga_polyBd : PolyBdC n72_ga := by
  have h := n72_gb0_polyBd.add (polyBdC_rrEisCoeff.const_mul (1 / 20))
  have he : n72_ga = fun n ↦ n72_gb0 n + 1 / 20 * rrEisCoeff n := by
    funext n; rw [n72_ga]; ring
  rw [he]
  exact h

/-! ## The function `G = f + E/20` and its law on `Γ₀(80)` -/

/-- `G = θ₄(5τ)Ĥ(τ) − N̂(τ)/160 + E(τ)/20`. -/
def n72_gG (τ : ℂ) : ℂ := n72_gF0 τ + rrEis τ / 20

/-- `G = Σ_D a(D) q^D` on `ℍ`. -/
theorem n72_gG_eq_qser {τ : ℂ} (hτ : 0 < τ.im) : n72_gG τ = qser n72_ga τ := by
  have h := (n72_g_hasSum hτ).add ((rrEis_hasSum hτ).div_const 20)
  rw [n72_gG, n72_gF0, qser]
  refine (h.tsum_eq.symm.trans (tsum_congr fun D ↦ ?_)).symm.symm
  rw [n72_ga, n72_gb0]
  ring

lemma n72_g_chi5_sign {d : ℤ} (h2 : d % 2 = 1) (h5 : d % 5 ≠ 0) :
    moebChi 5 1 d = if d % 5 = 1 ∨ d % 5 = 4 then 1 else -1 := by
  have hc : moebChi 5 1 d = moebChi 5 1 (d % 20) := moebChi_congr 5 1 (by norm_num)
  have h : d % 20 = 1 ∨ d % 20 = 3 ∨ d % 20 = 7 ∨ d % 20 = 9 ∨ d % 20 = 11 ∨ d % 20 = 13 ∨
      d % 20 = 17 ∨ d % 20 = 19 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · rw [hc, h, show d % 5 = 1 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 3 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 2 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 4 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 1 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 3 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 2 by omega, moebChi]; norm_num
  · rw [hc, h, show d % 5 = 4 by omega, moebChi]; norm_num

lemma n72_g_d_cop {a d : ℤ} (had : (a * d) % 20 = 1) : d % 2 = 1 ∧ d % 5 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have : (a * d) % 2 = 1 := by
      have := Int.emod_emod_of_dvd (a * d) (show (2 : ℤ) ∣ 20 by norm_num); omega
    rw [Int.mul_emod] at this
    rcases Int.emod_two_eq_zero_or_one d with h | h <;> rw [h] at this <;> simp_all
  · intro h
    have : (a * d) % 5 = 1 := by
      have := Int.emod_emod_of_dvd (a * d) (show (5 : ℤ) ∣ 20 by norm_num); omega
    rw [Int.mul_emod, h] at this
    simp at this

/-- **The law of `G` on `Γ₀(80)`** (given `KHOdd`): for `ad − bc = 1` with `80 ∣ c`,
`G(γτ) = (5 / d)(cτ + d)²G(τ)`. -/
theorem n72_gG_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gG ((a * τ + b) / (c * τ + d)) = moebChi 5 1 d * (c * τ + d) ^ 2 * n72_gG τ := by
  have had : (a * d) % 20 = 1 := by
    obtain ⟨k, hk⟩ := hc
    rw [show a * d = 1 + 20 * (4 * b * k) by rw [hk] at hdet; linear_combination hdet,
      Int.add_mul_emod_self_left]
    rfl
  obtain ⟨hd2, hd5⟩ := n72_g_d_cop had
  rw [n72_gG, n72_gG, n72_gF0_moebius hKH hdet hc hτ,
    rrEis_moebius hdet (dvd_trans (by norm_num) hc) hτ, n72_g_chi5_sign hd2 hd5]
  split_ifs <;> push_cast <;> ring

/-! ## The class of P333 -/

/-- `A(D)` is the `y`-sum of P333 for `D ≡ 3 (mod 4)`, `5 ∤ D`. -/
lemma n72_gA_eq_n25 {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 ≠ 0) :
    n72_gA D = ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 5 * y ^ 2) := by
  rw [n72_gA, n72_gYs, sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  have hpow : (-1 : ℚ) ^ y.natAbs = (n72_vchi y : ℚ) := by
    exact_mod_cast n72_neg_one_pow_natAbs_int y
  split_ifs with h
  · have hpos : 0 < (D : ℤ) - 5 * y ^ 2 := by
      have h' : ((5 * y.natAbs ^ 2 : ℕ) : ℤ) ≤ D := by exact_mod_cast h
      push_cast at h'
      rw [sq_abs] at h'
      rcases h'.lt_or_eq with h'' | h''
      · omega
      · exfalso
        have : (D : ℤ) % 5 = 0 := by rw [← h'']; omega
        omega
    rw [hpow, n72_n25H_eq_fast, ← hurwitzH_eq_fast]
    simp only [show ¬ ((D : ℤ) - 5 * y ^ 2 ≤ 0) by omega, ↓reduceIte]
    congr 2
    have : ((D - 5 * y.natAbs ^ 2 : ℕ) : ℤ) = (D : ℤ) - 5 * y ^ 2 := by
      rw [Nat.cast_sub h]; push_cast; rw [sq_abs]
    omega
  · have hneg : (D : ℤ) - 5 * y ^ 2 ≤ 0 := by
      have h' : ¬ ((5 * y.natAbs ^ 2 : ℕ) : ℤ) ≤ D := by exact_mod_cast h
      push_cast at h'
      rw [sq_abs] at h'
      omega
    rw [n25_H]
    simp only [show ¬ (0 < (D : ℤ) - 5 * y ^ 2) by omega, ↓reduceIte, mul_zero]

/-- The left side of P333. -/
def n72_gL (D : ℕ) : ℚ :=
  ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 5 * y ^ 2) + n25_nh5 D

/-- **On the class of P333 the coefficient `a(D)` is the difference of the two sides**. -/
lemma n72_ga_class {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    n72_ga D = ((n72_gL D - (n25_σχ5 D : ℚ) / 4 : ℚ) : ℂ) := by
  have h5' : D % 5 ≠ 0 := by omega
  have hD0 : D ≠ 0 := by omega
  rw [n72_ga, n72_gb0, n72_g_coeff h4, n72_gA_eq_n25 h4 h5', n72_gL, rrEisCoeff, n25_σχ5]
  simp only [hD0, ↓reduceIte]
  push_cast
  ring

/-- The projected coefficients vanish below `130` (kernel check `n72_P333_lt`). -/
lemma n72_gb_lt {D : ℕ} (hD : D < 130) : residueProj 20 n72_S n72_ga D = 0 := by
  unfold residueProj
  split_ifs with h
  · obtain ⟨h4, h5⟩ := n72_mem_S.1 h
    rw [n72_ga_class h4 h5, n72_gL, n72_P333_lt hD h4 h5, sub_self, Rat.cast_zero]
  · rfl

/-! ## The projection and its law on `Γ₀(400)` -/

/-- `F = Σ_{D mod 20 ∈ {11, 19}} a(D) q^D`. -/
def n72_gF (τ : ℂ) : ℂ := qser (residueProj 20 n72_S n72_ga) τ

/-- `F(τ) = Σ_{j < 20} c_j G(τ + j/20)`. -/
lemma n72_gF_eq_sum {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gF τ = ∑ j ∈ range 20, projCoef 20 n72_S j * n72_gG (τ + j / 20) := by
  rw [n72_gF, ← qser_residueProj n72_ga_polyBd (by norm_num) n72_S_lt hτ]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [n72_gG_eq_qser (by simpa using hτ)]
  push_cast
  rfl

/-- **One shifted term**: for `ad − bc = 1`, `c = 400k` and `j' = jd² mod 20`,
`G(γτ + j/20) = (5 / d)(cτ + d)² G(τ + j'/20)`. -/
lemma n72_gG_shift (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) {k : ℤ}
    (hc : c = 400 * k) (j : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gG ((a * τ + b) / (c * τ + d) + j / 20) = moebChi 5 1 d * (c * τ + d) ^ 2 *
      n72_gG (τ + (((j : ℤ) * d ^ 2 % 20).toNat : ℕ) / 20) := by
  set j' : ℕ := ((j : ℤ) * d ^ 2 % 20).toNat with hj'd
  set q : ℤ := (j : ℤ) * d ^ 2 / 20 with hq
  have hj'' : (j' : ℤ) = j * d ^ 2 - 20 * q := by
    rw [hj'd, n72_toNat_mod20, Int.emod_def]
  set m : ℤ := -20 * b * k * d * j + a * q with hmd
  have hm : d * j - a * j' = 20 * m := by
    rw [hmd]; linear_combination (-a) * hj'' + (-(d * j)) * hdet + (-(b * d * j)) * hc
  have hdetj : (a + 20 * k * j) * (d - 20 * k * j') - (b + m - k * j * j') * c = 1 := by
    linear_combination hdet + 20 * k * hm + (-(m - k * j * j')) * hc
  have hσ : 0 < (τ + (j' : ℂ) / 20).im := by simpa using hτ
  have h := n72_gG_moebius hKH hdetj ⟨5 * k, by rw [hc]; ring⟩ hσ
  have hW0 : (c : ℂ) * τ + d ≠ 0 := rr_denom_ne_zero hdet hτ
  have hcC : (c : ℂ) = 400 * k := by rw [hc]; push_cast; ring
  have hmC : (d : ℂ) * j - a * j' = 20 * m := by exact_mod_cast hm
  have hden : (c : ℂ) * (τ + (j' : ℂ) / 20) + ((d - 20 * k * j' : ℤ) : ℂ) = c * τ + d := by
    push_cast; rw [hcC]; ring
  have harg : (((a + 20 * k * j : ℤ) : ℂ) * (τ + (j' : ℂ) / 20) +
      ((b + m - k * j * j' : ℤ) : ℂ)) /
      ((c : ℂ) * (τ + (j' : ℂ) / 20) + ((d - 20 * k * j' : ℤ) : ℂ)) =
      (a * τ + b) / (c * τ + d) + j / 20 := by
    rw [hden, div_add' _ _ _ hW0]
    congr 1
    push_cast
    linear_combination (-((j : ℂ) * τ / 20)) * hcC + (-1 / 20 : ℂ) * hmC
  have hchi : moebChi 5 1 (d - 20 * k * j') = moebChi 5 1 d := by
    refine moebChi_congr 5 1 ?_
    rw [show d - 20 * k * j' = d + ((4 * (5 * 1) : ℕ) : ℤ) * (-(k * j')) by push_cast; ring,
      Int.add_mul_emod_self_left]
  rw [harg, hchi, hden] at h
  exact h

/-- **The law of `F` on `Γ₀(400)`** (given `KHOdd`): for `ad − bc = 1` with `400 ∣ c`,
`F(γτ) = (5 / d)(cτ + d)² F(τ)`. -/
theorem n72_gF_moebius (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 400 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_gF ((a * τ + b) / (c * τ + d)) = moebChi 5 1 d * (c * τ + d) ^ 2 * n72_gF τ := by
  obtain ⟨k, hk⟩ := hc
  have hw := rr_im_moebius_pos hdet hτ
  have had : (a * d) % 20 = 1 := by
    rw [show a * d = 1 + 20 * (20 * b * k) by rw [hk] at hdet; linear_combination hdet,
      Int.add_mul_emod_self_left]
    rfl
  rw [n72_gF_eq_sum hw, n72_gF_eq_sum hτ]
  rw [sum_congr rfl fun j _ ↦ by rw [n72_gG_shift hKH hdet hk j hτ]]
  have := n72_sum_reindex (fun n : ℕ ↦ n72_gG (τ + (n : ℂ) / 20)) had
  rw [← this, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-! ## The valence step and P333 -/

/-- **`F = 0`** (given `KHOdd`): `F` is projectively invariant of weight `2` on `Γ₀(400)`,
`O(e^{−2π·130 Im τ})` at `i∞`, and `2·720 < 12·130`. -/
theorem n72_gF_eq_zero (hKH : KHOdd) {τ : ℂ} (hτ : 0 < τ.im) : n72_gF τ = 0 := by
  have hb := polyBdC_residueProj n72_ga_polyBd 20 n72_S
  set f : ℍ → ℂ := fun τ ↦ n72_gF τ with hf
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (qser_differentiableOn hb).congr fun τ hτ ↦ ?_
    simp only [hf, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
    rfl
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 400 → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 * f τ := by
    intro γ hγ
    refine ⟨moebChi 5 1 (γ 1 1), fun τ ↦ ?_⟩
    have hc : (400 : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 400).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.2; rw [Matrix.det_fin_two] at this; exact this
    have h := n72_gF_moebius hKH hdet hc τ.im_pos
    simp only [hf]
    rw [coe_specialLinearGroup_apply]
    simpa using h
  obtain ⟨K, A, hK⟩ := qser_growth hb
  obtain ⟨K', hK'⟩ := qser_decay hb (B := 130) fun n hn ↦ n72_gb_lt hn
  have hzero := eq_zero_of_projInvariant_Gamma0 (N := 400) (by norm_num) (k := 2) f hmd hinv
    ⟨K, A, fun τ ↦ hK τ τ.im_pos⟩ 130 ⟨K', 1, fun τ hτ ↦ by
      have := hK' τ hτ; push_cast at this; exact this⟩
    720 index_Gamma0_fourHundred_le (by norm_num)
  exact hzero ⟨τ, hτ⟩

/-- **v245 Lemma P333, given the odd Kronecker–Hurwitz relation**: for `D ≡ 3 (mod 4)` and
`D ≡ ±1 (mod 5)`, `Σ_{|y| ≤ D} (−1)^y H(D − 5y²) + nh₅(D) = ¼·Σ_{d∣D} (d/5)·d`
(`n25_HypP333`).

Scope: conditional on `KHOdd` (Zagier's `Γ₀(4)` law of `Ĥ` is proved from it); the proof uses
`θ₄(5τ)Ĥ − N̂/160` (Vignéras) and, instead of Miyake's `E₂^{χ₅,1}`, the logarithmic derivative
`(5/2πi)·R′/R` of the Rogers–Ramanujan ratio `R`, with the valence bound on `Γ₀(400)` and the
coefficients below `130` by the kernel check `n72_P333_lt`.
[formalises: v245 Lemma P333 (given the odd Kronecker–Hurwitz relation)] -/
theorem n72_P333_of_KHOdd (hKH : KHOdd) : n25_HypP333 := by
  intro D h4 h5
  have hz := qser_eq_zero (polyBdC_residueProj n72_ga_polyBd 20 n72_S)
    (fun τ hτ ↦ n72_gF_eq_zero hKH hτ) D
  simp only [residueProj, n72_mem_S.2 ⟨h4, h5⟩, ↓reduceIte] at hz
  rw [n72_ga_class h4 h5] at hz
  have h : n72_gL D - (n25_σχ5 D : ℚ) / 4 = 0 := by exact_mod_cast hz
  exact sub_eq_zero.1 h

end MockTheta.N72
