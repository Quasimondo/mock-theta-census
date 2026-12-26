module

public import MockTheta.N77ZT270L80
public import QSeries.Modular.QSeriesBounds
public import QSeries.Modular.PeriodicGrowth
public import QSeries.Modular.ThetaPairForm
import Mathlib.Tactic

/-!
# v247 Theorem 270, step (iii): `F₁₀ ∈ M₂(Γ₀(80), χ₄₀)`

The Sturm series `F = Σ_{D≥1} c_D(π_hol G₁₀)qᴰ` (`n77_rr_Fproj`) is a modular form of weight `2`
on `Γ₁(80)` (Mathlib's `ModularForm (Gamma1 80) 2`, `n77_zz_F10MF`) with the law
`F(γτ) = (10 / d)(cτ + d)²F(τ)` on `Γ₀(80)` (`n77_zz_Fproj_moebius80`), i.e. `F ∈ M₂(Γ₀(80), χ₄₀)`:

* the coefficients `c_D = (A(D) − C(D)/480)/2` are polynomially bounded
  (`n77_zz_polyBd`: `|A(D)| ≤ 27(2D + 1)(D + 1)³`, `|C(D)| ≤ 68800D(160D + 1)(320D + 1)`), so `F`
  is holomorphic on `ℍ` and `‖F(τ)‖ ≤ K(1 + (Im τ)^{−A})` (`QSeries.Modular.qser_growth`);
* `χ₄₀(d) = 1` for `d ≡ 1 (mod 80)`, so `F` is invariant under `Γ₁(80)`;
* at a cusp `γ∞`: `g = F|γ` is `80`-periodic (`γT⁸⁰γ⁻¹ ∈ Γ₀(80)` with `d ≡ 1 (mod 80)`) and
  `‖g(z)‖ ≤ K′(1 + (Im z)^A)` on the strip `0 ≤ Re z ≤ 80`, `Im z ≥ 1`; Hecke's argument
  (`QSeries.Modular.bdd_of_periodic_growth`) makes `g` bounded at `i∞`.
-/

@[expose] public section

open Complex Real Finset
open UpperHalfPlane hiding I
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular QSeries.HolProj
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace MockTheta.N77

open MockTheta.N25 MockTheta.N72

/-! ### The coefficients -/

/-- The coefficients of `F`: `c_0 = 0`, `c_D = c_D(π_hol G₁₀)`. -/
def n77_zz_a (D : ℕ) : ℂ := if D = 0 then 0 else holProjCoeff n77_rr_G10 D

lemma n77_zz_Fproj_eq : n77_rr_Fproj = qser n77_zz_a := by
  funext τ; rfl

lemma n77_zz_A_bd (D : ℕ) : |n72_taA D| ≤ 27 * (2 * (D : ℚ) + 1) * ((D : ℚ) + 1) ^ 3 := by
  rw [n72_taA]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : ((n72_taYs D).card : ℚ) ≤ 2 * D + 1 := by
    have h1 : (n72_taYs D).card ≤ (Icc (-(D : ℤ)) D).card := Finset.card_filter_le _ _
    rw [Int.card_Icc] at h1
    have : ((D : ℤ) + 1 - -(D : ℤ)).toNat = 2 * D + 1 := by omega
    rw [this] at h1
    exact_mod_cast h1
  calc ∑ m ∈ n72_taYs D, |hurwitzH ((D - 5 * m.natAbs ^ 2) / 2)|
      ≤ ∑ _m ∈ n72_taYs D, 27 * ((D : ℚ) + 1) ^ 3 :=
        Finset.sum_le_sum fun m _ ↦ n72_tt_hurwitz_bd D _ (by omega)
    _ = (n72_taYs D).card * (27 * ((D : ℚ) + 1) ^ 3) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * D + 1) * (27 * ((D : ℚ) + 1) ^ 3) := by gcongr
    _ = _ := by ring

lemma n77_zz_W_bd {D : ℕ} {n : ℤ × ℤ} (hn : n ∈ n72_taT D) : |n72_taW n| ≤ 68800 * D := by
  have hn' := (Finset.mem_filter.1 hn).1
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn'
  rw [n72_taW, abs_mul]
  have hb : |190 * n.1 - 120 * n.2| ≤ 34400 * (D : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hsd : |Int.sign (-4 * n.2) - Int.sign (120 * n.1 - 76 * n.2)| ≤ 2 := by
    rcases Int.sign_trichotomy (-4 * n.2) with h | h | h <;>
      rcases Int.sign_trichotomy (120 * n.1 - 76 * n.2) with h' | h' | h' <;>
      rw [h, h'] <;> norm_num
  calc _ ≤ 2 * (34400 * (D : ℤ)) := mul_le_mul hsd hb (abs_nonneg _) (by norm_num)
    _ = _ := by ring

lemma n77_zz_C_bd (D : ℕ) :
    |(n72_taC D : ℚ)| ≤ 68800 * D * ((160 * (D : ℚ) + 1) * (320 * D + 1)) := by
  have hc : (n72_taT D).card ≤ (160 * D + 1) * (320 * D + 1) := by
    have h1 : (n72_taT D).card ≤ ((Icc (-(80 * D : ℤ)) (80 * D)) ×ˢ
        (Icc (-(160 * D : ℤ)) (160 * D))).card := Finset.card_filter_le _ _
    rw [card_product, Int.card_Icc, Int.card_Icc] at h1
    have e1 : ((80 * D : ℤ) + 1 - -(80 * D : ℤ)).toNat = 160 * D + 1 := by omega
    have e2 : ((160 * D : ℤ) + 1 - -(160 * D : ℤ)).toNat = 320 * D + 1 := by omega
    rwa [e1, e2] at h1
  have hZ : |n72_taC D| ≤ ((160 * D + 1) * (320 * D + 1) : ℕ) * (68800 * (D : ℤ)) := by
    rw [n72_taC]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ n72_taT D, |(if n.1 % 2 = 1 then n72_taW n else 0 : ℤ)|
        ≤ ∑ _n ∈ n72_taT D, 68800 * (D : ℤ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          split_ifs
          · exact n77_zz_W_bd hn
          · simp
      _ = (n72_taT D).card * (68800 * (D : ℤ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hQ : ((|n72_taC D| : ℤ) : ℚ) ≤
      ((((160 * D + 1) * (320 * D + 1) : ℕ) * (68800 * (D : ℤ)) : ℤ) : ℚ) := by
    exact_mod_cast hZ
  push_cast at hQ
  linarith

/-- **The coefficients are polynomially bounded**: `‖c_D‖ ≤ 10¹⁰(D + 1)⁴`. -/
theorem n77_zz_polyBd : PolyBdC n77_zz_a := by
  refine ⟨10 ^ 10, 4, fun D ↦ ?_⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp [n77_zz_a]
  rw [n77_zz_a, if_neg hD.ne', n77_rr_coeff_all hD, Complex.norm_ratCast]
  have hA := n77_zz_A_bd D
  have hC := n77_zz_C_bd D
  have h0 : (0 : ℚ) ≤ D := Nat.cast_nonneg D
  have key : |(n72_taA D - n72_taC D / 480) / 2| ≤ (10 ^ 10 : ℚ) * ((D : ℚ) + 1) ^ 4 := by
    rw [abs_div, abs_two]
    have h1 : |n72_taA D - n72_taC D / 480| ≤ |n72_taA D| + |(n72_taC D : ℚ)| / 480 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div]; norm_num
    have h2 : 27 * (2 * (D : ℚ) + 1) * ((D : ℚ) + 1) ^ 3 ≤ 54 * ((D : ℚ) + 1) ^ 4 := by
      have : 2 * (D : ℚ) + 1 ≤ 2 * ((D : ℚ) + 1) := by linarith
      nlinarith [pow_nonneg (show (0 : ℚ) ≤ D + 1 by linarith) 3]
    have h3 : 68800 * (D : ℚ) * ((160 * (D : ℚ) + 1) * (320 * D + 1)) ≤
        68800 * 160 * 320 * ((D : ℚ) + 1) ^ 3 := by
      have e1 : (D : ℚ) ≤ D + 1 := by linarith
      have e2 : 160 * (D : ℚ) + 1 ≤ 160 * (D + 1) := by linarith
      have e3 : 320 * (D : ℚ) + 1 ≤ 320 * (D + 1) := by linarith
      have := mul_le_mul (mul_le_mul e2 e3 (by positivity) (by positivity)) e1 h0
        (by positivity)
      nlinarith [this]
    have h4 : ((D : ℚ) + 1) ^ 3 ≤ ((D : ℚ) + 1) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have := (Rat.cast_le (K := ℝ)).2 key
  rw [Rat.cast_abs] at this
  push_cast at this ⊢
  exact this

/-! ### `Γ₁(80)` -/

/-- `χ₄₀(d) = 1` for `d ≡ 1 (mod 80)`. -/
lemma n77_zz_chi_one {d : ℤ} (hd : (80 : ℤ) ∣ d - 1) : moebChi 10 1 d = 1 := by
  rw [← n72_tt_one10]
  refine moebChi_congr 10 1 ?_
  obtain ⟨k, hk⟩ := hd
  push_cast
  omega

/-- The law of `F` for `γ` with `80 ∣ c`, `d ≡ 1 (mod 80)`. -/
lemma n77_zz_Fproj_G1 {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    (hd : (80 : ℤ) ∣ d - 1) {τ : ℂ} (hτ : 0 < τ.im) :
    n77_rr_Fproj ((a * τ + b) / (c * τ + d)) = (c * τ + d) ^ 2 * n77_rr_Fproj τ := by
  rw [n77_zz_Fproj_moebius80 hdet hc hτ, n77_zz_chi_one hd]; simp

/-! ### The cusps -/

/-- `F|γ` as a function on `ℂ` (`0` off `ℍ`). -/
def n77_zz_g (a b c d : ℤ) (z : ℂ) : ℂ :=
  if 0 < z.im then n77_rr_Fproj ((a * z + b) / (c * z + d)) / (c * z + d) ^ 2 else 0

lemma n77_zz_den_ne {a b c d : ℤ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with h0 | h0
  · subst h0
    have hre := congrArg Complex.re h
    simp at hre
    subst hre
    simp at hdet
  · linarith

/-- `δ = γT⁸⁰γ⁻¹`: the two Möbius identities. -/
lemma n77_zz_conj {a b c d : ℤ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    ((1 - 80 * a * c : ℂ) * ((a * z + b) / (c * z + d)) + 80 * a ^ 2 =
      (a * (z + 80) + b) / (c * z + d)) ∧
    ((-80 * c ^ 2 : ℂ) * ((a * z + b) / (c * z + d)) + (1 + 80 * a * c) =
      (c * (z + 80) + d) / (c * z + d)) := by
  have hden := n77_zz_den_ne hdet hz
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have e : ((a : ℂ) * z + b) / (c * z + d) * (c * z + d) = a * z + b := div_mul_cancel₀ _ hden
  constructor
  · rw [eq_div_iff hden]
    linear_combination (80 * (a : ℂ)) * hdetC + (1 - 80 * (a : ℂ) * c) * e
  · rw [eq_div_iff hden]
    linear_combination (80 * (c : ℂ)) * hdetC + (-80 * (c : ℂ) ^ 2) * e

lemma n77_zz_g_periodic {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    Function.Periodic (n77_zz_g a b c d) ((80 : ℝ) : ℂ) := by
  intro z
  simp only [n77_zz_g]
  have him : (z + ((80 : ℝ) : ℂ)).im = z.im := by simp
  rw [him]
  split_ifs with hz
  · have hw := im_moebius_pos hdet hz
    have hden := n77_zz_den_ne hdet hz
    have hden' := n77_zz_den_ne hdet (show 0 < (z + ((80 : ℝ) : ℂ)).im by rw [him]; exact hz)
    have hdetδ : (1 - 80 * a * c) * (1 + 80 * a * c) - (80 * a ^ 2) * (-80 * c ^ 2) = 1 := by
      ring
    have hL := n77_zz_Fproj_G1 hdetδ ⟨-c ^ 2, by ring⟩ ⟨a * c, by ring⟩ hw
    obtain ⟨h1, h2⟩ := n77_zz_conj hdet hz
    push_cast at hL hden' ⊢
    rw [h1, h2, div_div_div_cancel_right₀ hden] at hL
    rw [hL, div_pow]
    field_simp
  · rfl

/-! ### Holomorphy and growth -/

lemma n77_zz_F_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ n77_rr_Fproj z := by
  rw [n77_zz_Fproj_eq]
  exact (qser_differentiableOn n77_zz_polyBd).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

lemma n77_zz_g_diff {a b c d : ℤ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (n77_zz_g a b c d) z := by
  have hden := n77_zz_den_ne hdet hz
  have hm : DifferentiableAt ℂ (fun z : ℂ ↦ ((a : ℂ) * z + b) / (c * z + d)) z :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) hden
  have hF := (n77_zz_F_diff (im_moebius_pos hdet hz)).comp z hm
  have h : DifferentiableAt ℂ
      (fun z : ℂ ↦ n77_rr_Fproj (((a : ℂ) * z + b) / (c * z + d)) / (c * z + d) ^ 2) z :=
    hF.div (by fun_prop) (pow_ne_zero 2 hden)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  have hw' : 0 < w.im := hw
  simp only [n77_zz_g, if_pos hw']

lemma n77_zz_im_moeb {a b c d : ℤ} (hdet : a * d - b * c = 1) (z : ℂ) :
    (((a : ℂ) * z + b) / (c * z + d)).im = z.im / Complex.normSq (c * z + d) := by
  rw [Complex.div_im]
  have hdetR : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, add_re, mul_re,
    sub_zero]
  rw [div_sub_div_same]
  congr 1
  linear_combination z.im * hdetR

/-- `‖cz + d‖ ≥ 1` for `Im z ≥ 1`. -/
lemma n77_zz_den_ge {a b c d : ℤ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 1 ≤ z.im) :
    1 ≤ ‖(c : ℂ) * z + d‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have : d = 1 ∨ d = -1 := by
      have : a * d = 1 := by simpa using hdet
      have h := Int.eq_one_or_neg_one_of_mul_eq_one (u := d) (v := a) (by linarith)
      exact h
    rcases this with rfl | rfl <;> simp
  · have h1 : (1 : ℝ) ≤ |(c : ℝ)| := by
      have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(c : ℝ)| * z.im := by nlinarith [abs_nonneg (c : ℝ)]
      _ = |((c : ℂ) * z + d).im| := by simp [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < z.im)]
      _ ≤ ‖(c : ℂ) * z + d‖ := Complex.abs_im_le_norm _

/-- `‖cz + d‖ ≤ (81|c| + |d|) Im z` on the strip `0 ≤ Re z ≤ 80`, `Im z ≥ 1`. -/
lemma n77_zz_den_le {c d : ℤ} {z : ℂ} (hz : 1 ≤ z.im) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 80) :
    ‖(c : ℂ) * z + d‖ ≤ (81 * |(c : ℝ)| + |(d : ℝ)|) * z.im := by
  have hzn : ‖z‖ ≤ 81 * z.im := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg h0, abs_of_pos (by linarith : (0 : ℝ) < z.im)]
    linarith
  calc ‖(c : ℂ) * z + d‖ ≤ ‖(c : ℂ) * z‖ + ‖(d : ℂ)‖ := norm_add_le _ _
    _ = |(c : ℝ)| * ‖z‖ + |(d : ℝ)| := by
        rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    _ ≤ |(c : ℝ)| * (81 * z.im) + |(d : ℝ)| * z.im := by
        gcongr
        nlinarith [abs_nonneg (d : ℝ)]
    _ = _ := by ring

/-- **Growth of `F|γ` on the strip**: `‖g(z)‖ ≤ K′(1 + (Im z)^A)` for `0 ≤ Re z ≤ 80`,
`Im z ≥ 1`. -/
lemma n77_zz_g_growth {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    ∃ K : ℝ, ∃ A : ℕ, ∀ z : ℂ, 1 ≤ z.im → 0 ≤ z.re → z.re ≤ 80 →
      ‖n77_zz_g a b c d z‖ ≤ K * (1 + z.im ^ A) := by
  obtain ⟨K, A, hK⟩ := qser_growth n77_zz_polyBd
  have hK0 : 0 ≤ K := by
    have := hK Complex.I (by simp)
    simp only [Complex.I_im, inv_one, one_pow] at this
    nlinarith [norm_nonneg (qser n77_zz_a Complex.I)]
  set M := 81 * |(c : ℝ)| + |(d : ℝ)| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨K * (1 + (M ^ 2) ^ A), A, fun z hz h0 h1 ↦ ?_⟩
  have hzp : 0 < z.im := by linarith
  have hden := n77_zz_den_ne hdet hzp
  have hge := n77_zz_den_ge hdet hz
  have hle := n77_zz_den_le (c := c) (d := d) hz h0 h1
  have hw := im_moebius_pos hdet hzp
  have hns : Complex.normSq ((c : ℂ) * z + d) = ‖(c : ℂ) * z + d‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  have hinv : (((a : ℂ) * z + b) / (c * z + d)).im⁻¹ ≤ M ^ 2 * z.im := by
    rw [n77_zz_im_moeb hdet, inv_div, hns, div_le_iff₀ hzp]
    have : ‖(c : ℂ) * z + d‖ ^ 2 ≤ (M * z.im) ^ 2 := by
      gcongr
    have hy : z.im ≤ z.im * z.im := by nlinarith
    nlinarith [sq_nonneg M]
  have hF := hK _ hw
  rw [← n77_zz_Fproj_eq] at hF
  simp only [n77_zz_g, if_pos hzp, norm_div, norm_pow]
  have hd2 : 1 ≤ ‖(c : ℂ) * z + d‖ ^ 2 := one_le_pow₀ hge
  have hpow : (((a : ℂ) * z + b) / (c * z + d)).im⁻¹ ^ A ≤ (M ^ 2) ^ A * z.im ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hw.le) hinv A
  have hyA : 0 ≤ z.im ^ A := pow_nonneg hzp.le A
  have hMA : 0 ≤ (M ^ 2) ^ A := by positivity
  calc ‖n77_rr_Fproj (((a : ℂ) * z + b) / (c * z + d))‖ / ‖(c : ℂ) * z + d‖ ^ 2
      ≤ ‖n77_rr_Fproj (((a : ℂ) * z + b) / (c * z + d))‖ :=
        div_le_self (norm_nonneg _) hd2
    _ ≤ K * (1 + (M ^ 2) ^ A * z.im ^ A) := by
        refine hF.trans (mul_le_mul_of_nonneg_left ?_ hK0); linarith
    _ ≤ K * (1 + (M ^ 2) ^ A) * (1 + z.im ^ A) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

/-- **`F` is bounded at every cusp**: `F|γ` is bounded on a half-plane. -/
lemma n77_zz_g_bdd {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    ∃ M y1 : ℝ, ∀ z : ℂ, y1 ≤ z.im → ‖n77_zz_g a b c d z‖ ≤ M := by
  obtain ⟨K, A, hK⟩ := n77_zz_g_growth hdet
  obtain ⟨M, y1, h⟩ := bdd_of_periodic_growth (by norm_num : (0 : ℝ) < 80)
    (n77_zz_g_periodic hdet) (fun z hz ↦ n77_zz_g_diff hdet hz) (y0 := 1)
    (fun z hz h0 h1 ↦ hK z hz h0 h1)
  exact ⟨M, y1, h⟩

/-! ### The modular form -/

lemma n77_zz_denom (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ = (γ 1 0 : ℂ) * τ + γ 1 1 := by
  simp [UpperHalfPlane.denom]

lemma n77_zz_slash (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun τ : ℍ ↦ n77_rr_Fproj τ) ∣[(2 : ℤ)] γ) τ =
      n77_zz_g (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) τ := by
  rw [ModularForm.SL_slash_apply, n77_zz_denom, coe_smul_eq, n77_zz_g,
    if_pos (show 0 < (τ : ℂ).im from τ.im_pos), dnm, zpow_neg, div_eq_mul_inv]
  norm_cast

/-- **`F₁₀` as a modular form of weight `2` on `Γ₁(80)`** (Mathlib's `ModularForm`). -/
def n77_zz_F10MF : ModularForm (CongruenceSubgroup.Gamma1 80) 2 where
  toFun τ := n77_rr_Fproj τ
  slash_action_eq' γ hγ := by
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.1 hγ
    rw [CongruenceSubgroup.Gamma1_mem] at hγ'
    obtain ⟨-, hd, hc⟩ := hγ'
    have hc' : (80 : ℤ) ∣ γ' 1 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ' 1 0) 80).1 hc
      exact_mod_cast this
    have hd' : (80 : ℤ) ∣ γ' 1 1 - 1 := by
      have : ((γ' 1 1 : ℤ) : ZMod 80) = ((1 : ℤ) : ZMod 80) := by rw [hd]; simp
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (γ' 1 1) 80).1 this.symm
      exact_mod_cast this
    ext τ
    change ((fun τ : ℍ ↦ n77_rr_Fproj τ) ∣[(2 : ℤ)] γ') τ = _
    rw [n77_zz_slash, n77_zz_g, if_pos (show 0 < (τ : ℂ).im from τ.im_pos),
      n77_zz_Fproj_G1 (det_entries γ') hc' hd' τ.im_pos]
    have := n77_zz_den_ne (det_entries γ') τ.im_pos
    field_simp
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z ↦ n77_rr_Fproj z) ?_ ?_
    · intro z hz
      exact (n77_zz_F_diff hz).differentiableWithinAt
    · intro z hz
      simp [Function.comp, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc)]
    intro γ _
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    obtain ⟨M, y1, h⟩ := n77_zz_g_bdd (det_entries γ)
    refine ⟨M, y1, fun τ hτ ↦ ?_⟩
    change ‖((fun τ : ℍ ↦ n77_rr_Fproj τ) ∣[(2 : ℤ)] γ) τ‖ ≤ _
    rw [n77_zz_slash]
    exact h _ hτ

lemma n77_zz_F10MF_apply (τ : ℍ) : n77_zz_F10MF τ = n77_rr_Fproj τ := rfl

/-- **The `χ₄₀` law on `Γ₀(80)`**: `(F₁₀ ∣₂ γ) = (10 / d)·F₁₀` for `γ ∈ Γ₀(80)`. -/
theorem n77_zz_F10MF_Gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 80) (τ : ℍ) :
    ((n77_zz_F10MF : ℍ → ℂ) ∣[(2 : ℤ)] γ) τ = moebChi 10 1 (γ 1 1) * n77_zz_F10MF τ := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  have hc' : (80 : ℤ) ∣ γ 1 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 80).1 hγ
    exact_mod_cast this
  change ((fun τ : ℍ ↦ n77_rr_Fproj τ) ∣[(2 : ℤ)] γ) τ = _
  rw [n77_zz_slash, n77_zz_g, if_pos (show 0 < (τ : ℂ).im from τ.im_pos),
    n77_zz_Fproj_moebius80 (det_entries γ) hc' τ.im_pos, n77_zz_F10MF_apply]
  have := n77_zz_den_ne (det_entries γ) τ.im_pos
  field_simp

/-- **v247 Theorem 270**: `F₁₀ = π_hol(G₁₀) ∈ M₂(Γ₀(80), χ₄₀)`, and (1), (2) as in
`n77_rr_theorem270_v`: for `D ≡ 3 (mod 8)`, `3c_D(F₁₀) = n25_F10 D` (the stated sum formula) is
an integer `≡ 3H(D) (mod 2)`; for `D ≡ 3 (mod 8)` with `(D / 5) = +1`, `5j² − 2m² = D` has no
solution, the second sum vanishes, `nh₅(D)` is even and the first sum is `≡ H(D) + nh₅(D)`
`(mod 2)`. Here `F₁₀ = Σ_{D≥1} c_D qᴰ` is `n77_zz_F10MF : ModularForm (Gamma1 80) 2` and
`F₁₀|₂γ = χ₄₀(d)F₁₀` for every `γ ∈ Γ₀(80)`.

Scope: `c_D(F₁₀) = c_D(π_hol G₁₀)` is Sturm's coefficient formula `holProjCoeff` of
`G₁₀ = ½θ₂(20τ)Ĥ(2τ)` (regularised holomorphic projection at weight 2); `M₂(Γ₀(80), χ₄₀)` is
Mathlib's `ModularForm (Gamma1 80) 2` together with the `χ₄₀` law on `Γ₀(80)`, with
`χ₄₀(d) = moebChi 10 1 d`, the Jacobi symbol `(10 / d mod 40)`. Supersedes
`n77_rr_theorem270_v`, whose (1), (2) are reused.
[formalises: v247 Theorem 270] -/
theorem n77_zz_theorem270 :
    (∀ D : ℕ, D % 8 = 3 → 3 * holProjCoeff n77_rr_G10 D = (n25_F10 D : ℂ) ∧
      ∃ a b : ℤ, 3 * holProjCoeff n77_rr_G10 D = a ∧ Z4.z4_H3 D = b ∧ a ≡ b [ZMOD 2]) ∧
    (∀ D : ℕ, D % 8 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
      (∀ j m : ℤ, 5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ)) ∧ n25_e_F10non D = 0 ∧
        (2 : ℤ) ∣ n25_nh5 D ∧
        ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2]) ∧
    (∀ τ : ℍ, n77_zz_F10MF τ = ∑' D : ℕ, (if D = 0 then 0 else holProjCoeff n77_rr_G10 D) *
      cexp (2 * π * I * τ * D)) ∧
    (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 80 → ∀ τ : ℍ,
      ((n77_zz_F10MF : ℍ → ℂ) ∣[(2 : ℤ)] γ) τ = moebChi 10 1 (γ 1 1) * n77_zz_F10MF τ) :=
  ⟨n77_rr_theorem270_v.1, n77_rr_theorem270_v.2.1, fun _ ↦ rfl, n77_zz_F10MF_Gamma0⟩

end MockTheta.N77
