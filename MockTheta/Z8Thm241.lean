module

public import MockTheta.Z8Est
public import MockTheta.Z8Lap
public import MockTheta.Z7Cor99e
import Mathlib.Tactic

/-!
# v231 Theorem 241 (a) at `z = 1`, and v234 Corollary 99 (e)

`F(1; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)A + O(t)) + O(1)` for odd `m`,
`ζ = e^{2πih/m}`, `gcd(h, m) = 1` (`theorem241_a_one`): the sum over blocks of `m` terms
(Lemma P300 (a)), the block `j = 0` and the tail `jT ≥ 2` are `O(1)`, the sum over
`1 ≤ j < J` against the integral by the midpoint rule with Cauchy estimates (in place of the
summation formula, Lemma P301, which is not needed at `α = 0`), the integral away from the saddle,
and Laplace's method at the saddle (Lemma P188 of v189). With it the hypothesis `z7_Hyp241` of
`MockTheta.Z7.corollary99_e` is removed (`corollary99_e`), and with Corollary 99 (a)–(d) this is
the whole of Corollary 99 (`corollary99`).
-/

@[expose] public section

open Complex Finset Metric Set
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 MockTheta.Z2 MockTheta.Z7 QSeries.Analytic

lemma z8_norm6 (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a + b + c + d + e) f
  have h2 := norm_add_le (a + b + c + d) e
  have h3 := norm_add_le (a + b + c) d
  have h4 := norm_add_le (a + b) c
  have h5 := norm_add_le a b
  linarith

/-- Theorem 241 (a) at `z = 1` for a primitive root `ζ` of odd order `m`. -/
theorem z8_hyp241 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) : z7_Hyp241 m ζ y := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hζm := hζ.pow_eq_one
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z8_bound_F hodd hζ
  have hb' : z8_HB m ζ K t₁ := hb
  obtain ⟨CL, T₁, hT₁, hL⟩ := z8_laplace hodd hζ
  have hXs := z8_Xs_bounds
  have hβ := z8_beta_pos
  have he4 : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  set Cm := 24576 * (K * Real.exp 1) + 2 * (K * Real.exp 7) * (1 + Real.exp 1) with hCm
  set Cs := 15000 * K with hCs
  set Cl := √(2 * π / z8_beta) * |CL| with hCl
  set B0 : ℝ := m * 2 ^ m with hB0
  set B1 : ℝ := K / (1 - Real.exp (-(1 / 4))) with hB1
  have hCm0 : 0 ≤ Cm := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  have hCl0 : 0 ≤ Cl := by positivity
  have hB00 : 0 ≤ B0 := by positivity
  have hB10 : 0 ≤ B1 := div_nonneg hK.le (by linarith)
  unfold z7_Hyp241
  refine ⟨B0 + B1 + m * (Cm + Cs + Cl), min t₁ (min (1 / (400 * (m : ℝ) ^ 2))
    (T₁ / (2 * (m : ℝ) ^ 2))), lt_min ht₁ (lt_min (by positivity) (by positivity)),
    fun t ht ht0 ↦ ?_⟩
  have ht1 : t ≤ t₁ := ht0.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / (400 * (m : ℝ) ^ 2) := ht0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ T₁ / (2 * (m : ℝ) ^ 2) :=
    ht0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE1 : π ^ 2 / (60 * (m : ℝ) ^ 2 * t) = π ^ 2 / 60 / ((m : ℝ) ^ 2 * t) := by ring
  have hβd : (1 + 2 * zf_wφ) / (1 + zf_wφ) = z8_beta := rfl
  rw [hE1, hβd]
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  have hT400 : T ≤ 1 / 400 := by
    rw [le_div_iff₀ (by positivity)] at ht2; rw [hTd]; linarith only [ht2]
  have hTT₁ : T < T₁ := by
    rw [le_div_iff₀ (by positivity)] at ht3; linarith only [ht3, hT0, hTd]
  set s := √T with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hT0
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0.le
  have hs1 : s ≤ 1 := by nlinarith only [hs2, hT400, hs0]
  have hTs : T ≤ s := by nlinarith only [hs2, hs1, hs0]
  set E := Real.exp (π ^ 2 / 60 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the cut `J`
  set J := ⌈2 / T⌉₊ with hJd
  have hJ1 : 2 / T ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 2 / T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJpos : 0 < J := by
    have : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ1
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hNr : (N : ℝ) + 1 = J := by rw [hN]; push_cast; ring
  have h2T : 2 ≤ T * J := by
    rw [mul_comm]; exact (div_le_iff₀ hT0).1 hJ1
  have hN3 : (N : ℝ) ≤ 3 / T := by
    have : 2 / T ≤ 3 / T := by gcongr; norm_num
    linarith only [this, hNr, hJ2]
  -- the decomposition
  have hsum := z8_hasSum_blocks hodd hζm ht
  set L := (z8_Xs - 1 / 5) / T with hLd
  set R := (z8_Xs + 1 / 5) / T with hRd
  have hL2 : ((0 : ℕ) : ℝ) + 1 / 2 ≤ L := by
    rw [hLd, le_div_iff₀ hT0]; push_cast; linarith only [hT400, hXs.1, hT0]
  have hLR : L ≤ R := div_le_div_of_nonneg_right (by linarith) hT0.le
  have hRN : R ≤ (N : ℝ) + 1 / 2 := by
    rw [hRd, div_le_iff₀ hT0]
    have : ((N : ℝ) + 1 / 2) * T = T * J - T / 2 := by rw [← hNr]; ring
    linarith only [this, h2T, hT400, hXs.2]
  have hL0 : 0 ≤ L := le_trans (by positivity) hL2
  have hR0 : 0 ≤ R := hL0.trans hLR
  have hii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun x : ℝ ↦ z8_F m ζ t x) MeasureTheory.volume a b :=
    fun a b ha hb ↦ z8_ii hm hζm ht ha hb
  have e1 : Fz 1 (ζ * cexp (-(t : ℂ))) = ∑ j ∈ range J, z8_F m ζ t (j : ℂ) +
      ∑' j : ℕ, z8_F m ζ t ((j + J : ℕ) : ℂ) := by
    rw [← hsum.tsum_eq, hsum.summable.sum_add_tsum_nat_add J]
  have e2 : ∑ j ∈ range J, z8_F m ζ t (j : ℂ) = z8_F m ζ t ((0 : ℕ) : ℂ) +
      ∑ i ∈ range N, z8_F m ζ t ((i + 1 : ℕ) : ℂ) := by
    rw [hN, sum_range_succ']; ring
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ ↦ z8_F m ζ t x) (μ := MeasureTheory.volume)
    (a := fun k : ℕ ↦ (k : ℝ) + 1 / 2) (n := N)
    fun k _ ↦ hii _ _ (by positivity) (by positivity)
  beta_reduce at hadj
  have e4 : (∫ x in ((0 : ℕ) : ℝ) + 1 / 2..(N : ℝ) + 1 / 2, z8_F m ζ t x) =
      (∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, z8_F m ζ t x) + (∫ x in L..R, z8_F m ζ t x) +
        ∫ x in R..(N : ℝ) + 1 / 2, z8_F m ζ t x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _ (by positivity) hL0)
      (hii _ _ hL0 hR0), intervalIntegral.integral_add_adjacent_intervals
      (hii _ _ (by positivity) hR0) (hii _ _ hR0 (by positivity))]
  have e3 : ∑ i ∈ range N, z8_F m ζ t ((i + 1 : ℕ) : ℂ) =
      -∑ i ∈ range N, ((∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
        z8_F m ζ t x) - z8_F m ζ t ((i + 1 : ℕ) : ℂ)) +
      ((∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, z8_F m ζ t x) + (∫ x in L..R, z8_F m ζ t x) +
        ∫ x in R..(N : ℝ) + 1 / 2, z8_F m ζ t x) := by
    rw [← e4, ← hadj, sum_sub_distrib]; ring
  obtain ⟨e, he, hI⟩ := hL t ht hTT₁
  have haS : z8_aS m ζ 0 = zf_g m ζ y * zf_Wc m ζ 1 y 0 := by
    rw [← z8_sum_a_Xs hodd hζ hy0 hy]; simp [z8_aS]
  set G := ((√(2 * π / (T * z8_beta)) * E : ℝ) : ℂ) with hG
  have hdec : Fz 1 (ζ * cexp (-(t : ℂ))) - G * (zf_g m ζ y * zf_Wc m ζ 1 y 0) =
      z8_F m ζ t ((0 : ℕ) : ℂ) + ∑' j : ℕ, z8_F m ζ t ((j + J : ℕ) : ℂ) +
      -∑ i ∈ range N, ((∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
        z8_F m ζ t x) - z8_F m ζ t ((i + 1 : ℕ) : ℂ)) +
      (∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, z8_F m ζ t x) +
      (∫ x in R..(N : ℝ) + 1 / 2, z8_F m ζ t x) + G * e := by
    rw [e1, e2, e3, hI, ← haS]; ring
  rw [hdec]
  refine (z8_norm6 _ _ _ _ _ _).trans ?_
  -- the six bounds
  have b1 := z8_norm_F0 hodd hζm ht
  have b2 := z8_tail hK hb' ht ht1 hT0 h2T
  have b3 : ‖-∑ i ∈ range N, ((∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
      z8_F m ζ t x) - z8_F m ζ t ((i + 1 : ℕ) : ℂ))‖ ≤ Cm * s * E := by
    rw [norm_neg]
    exact (norm_sum_le _ _).trans (z8_mid_sum hodd hζ hK hb' ht ht1 hT400 hN3)
  have hexp : Real.exp ((π ^ 2 / 60 - 1 / 50) / T) ≤ E * (2 * T ^ 2 / (1 / 50) ^ 2) := by
    rw [z8_exp_split]; gcongr; exact exp_neg_div_le (by norm_num) hT0
  have b4 := z8_side hK hb' ht ht1 hT0 (by positivity) hL2 fun x hx ↦ by
    have := (le_div_iff₀ hT0).1 hx.2
    exact le_abs.2 (Or.inr (by linarith))
  have b5 := z8_side hK hb' ht ht1 hT0 hR0 hRN fun x hx ↦ by
    have := (div_le_iff₀ hT0).1 hx.1
    exact le_abs.2 (Or.inl (by linarith))
  have hlen : (L - (((0 : ℕ) : ℝ) + 1 / 2)) + ((N : ℝ) + 1 / 2 - R) ≤ 3 / T := by
    have hL' : L ≤ 1 / (2 * T) := by
      rw [hLd, div_le_div_iff₀ hT0 (by positivity)]
      have := mul_le_mul_of_nonneg_left (show 2 * (z8_Xs - 1 / 5) ≤ 1 by linarith) hT0.le
      linarith only [this]
    have : 1 / (2 * T) + 2 / T = 5 / 2 / T := by field_simp; ring
    have : 5 / 2 / T ≤ 3 / T := by gcongr; norm_num
    push_cast
    linarith only [hL', this, ‹1 / (2 * T) + 2 / T = 5 / 2 / T›, hNr, hJ2, hR0]
  have b45 : ‖∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, z8_F m ζ t x‖ +
      ‖∫ x in R..(N : ℝ) + 1 / 2, z8_F m ζ t x‖ ≤ Cs * s * E := by
    have hK' : 0 ≤ K * Real.exp ((π ^ 2 / 60 - 1 / 50) / T) := by positivity
    calc _ ≤ ((L - (((0 : ℕ) : ℝ) + 1 / 2)) + ((N : ℝ) + 1 / 2 - R)) *
          (K * Real.exp ((π ^ 2 / 60 - 1 / 50) / T)) := by linarith only [b4, b5]
      _ ≤ 3 / T * (K * (E * (2 * T ^ 2 / (1 / 50) ^ 2))) := by
          gcongr
      _ = 15000 * K * T * E := by field_simp; ring
      _ ≤ Cs * s * E := by rw [hCs]; gcongr
  have b6 : ‖G * e‖ ≤ Cl * s * E := by
    rw [norm_mul, hG, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsq : √(2 * π / (T * z8_beta)) = √(2 * π / z8_beta) / s := by
      rw [hsd, ← Real.sqrt_div' _ hT0.le]; congr 1; field_simp
    have he' : ‖e‖ ≤ |CL| * T := he.trans (by gcongr; exact le_abs_self CL)
    calc √(2 * π / (T * z8_beta)) * E * ‖e‖ ≤ √(2 * π / (T * z8_beta)) * E * (|CL| * T) := by
          gcongr
      _ = Cl * s * E := by rw [hsq, hCl, ← hs2]; field_simp
  -- assemble
  have hsm : s = m * √t := by
    rw [hsd, hTd, Real.sqrt_mul (by positivity), Real.sqrt_sq hm'.le]
  have hst : 0 ≤ √t * E := by positivity
  calc _ ≤ B0 + B1 + Cm * s * E + Cs * s * E + Cl * s * E := by
        rw [hB0, hB1]
        have := add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b45) b6
        refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring
    _ = B0 + B1 + m * (Cm + Cs + Cl) * (√t * E) := by rw [hsm]; ring
    _ ≤ _ := by
        have h1 := mul_nonneg (add_nonneg hB00 hB10) hst
        have h2 := mul_nonneg hm'.le (by positivity : 0 ≤ Cm + Cs + Cl)
        nlinarith only [h1, h2]

/-- **Theorem 241 (a)** of v231 at `z = 1`: for odd `m`, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`, as
`t → 0⁺`, `F(1; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)A + O(t)) + O(1)`, stated as
`|F(1; ζe^{−t}) − (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}𝔤(y)A| ≤ C(t^{1/2}e^{π²/(60m²t)} + 1)` for
`0 < t ≤ t₀`.

[formalises: v231 Theorem 241 (a at z = 1)]

Scope: `z = 1` only (`α = 0`, `w = 1/φ = (√5 − 1)/2`, `X* = log φ`, `V₀(X*) = π²/60`,
`β = (1 + 2w)/(1 + w)`); `y` is any real `y > 0` with `y^m = 1/φ`, `𝔤(y)` is `zf_g` (principal
powers with real exponents) and `A = A(h/m; 1)` is `zf_Wc m ζ 1 y 0`; `F(1; q)` is `Fz 1`. The
summation formula Lemma P301 of v231 is replaced by the midpoint rule with Cauchy estimates
(`QSeries.Analytic.norm_integral_sub_le_midpoint`); Lemma P300 and the parts of Lemma P302 used
(`U′(log φ) = 0`, `U(log φ) = π²/60`, concavity, `|U″| ≤ 2` on `|Im X| ≤ 1`) are proved here
(`MockTheta/Z8P300a.lean` to `Z8U.lean`); Lemmas P185 and P188 of v189 are `lemmaP185`,
`lemmaP188`. Part (a) for `z ≠ 1` and part (b) are not formalised. -/
theorem theorem241_a_one {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz 1 (ζ * cexp (-(t : ℂ))) -
        ((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * (zf_g m ζ y * zf_Wc m ζ 1 y 0)‖ ≤
        C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1) :=
  z8_hyp241 hodd (hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop) hy0 hy

/-- **Corollary 99 (e)** of v234: the size of `ψ₁ = F(1; ·)` on the radius at the cusps with
`A ≠ 0`. With `L(t) = (π/(mt))^{1/2}e^{π²/(60m²t)}` (`z7_Lt`):
`|ψ₁(ζe^{−t})| = L(t)·κ·(1 + O(t))`, stated as `||ψ₁(ζe^{−t})| − L(t)κ| ≤ C·t·L(t)κ` for
`0 < t ≤ t₀`, with `κ = (φ/√5)^{1/2}` (`m ≡ ±1 mod 5`), `κ = (φ/√5)^{1/2}/φ` (`m ≡ ±2`),
`κ = 1` (`5 ∣ m`, `h ≡ ±1`).

[formalises: v234 Corollary 99 (e)]

Scope: `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `y > 0` with `y^m = 1/φ`,
`φ = (1 + √5)/2`, `ψ₁(q) = F(1; q)` (`Fz 1`). Theorem 241 (a) of v231 at `z = 1` is
`theorem241_a_one`; `|𝔤A|` is Corollary 99 (b) (`corollary99_abcd`). -/
theorem corollary99_e {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    ((m % 5 = 1 ∨ m % 5 = 4) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t * √((1 + √5) / 2 / √5)| ≤
        C * t * (z7_Lt m t * √((1 + √5) / 2 / √5))) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t * (√((1 + √5) / 2 / √5) / ((1 + √5) / 2))| ≤
        C * t * (z7_Lt m t * (√((1 + √5) / 2 / √5) / ((1 + √5) / 2)))) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t| ≤ C * t * z7_Lt m t) :=
  MockTheta.Z7.corollary99_e hodd hcop hζd hy0 hy (theorem241_a_one hodd hcop hζd hy0 hy)

/-- **Corollary 99** (v234), all parts: (a)–(d) as in `corollary99_abcd` (the size and the zeros
of `A = A(h/m; 1)`, `|𝔤|`, `|𝔤A|` and `V₁/V₀`) and (e) as in `corollary99_e` (the size of
`ψ₁` on the radius at the cusps with `A ≠ 0`).

[formalises: v234 Corollary 99]

Scope: `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `z = 1`, `w = 1/φ`, `y` any real `y > 0` with
`y^m = 1/φ`; the powers in `𝔤` are principal powers with real exponents (`zf_g`); Lemma P88 of
v107 enters through Lemma P310 (`lemmaP310`); Theorem 241 (a) of v231 at `z = 1` is
`theorem241_a_one`. -/
theorem corollary99 {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    ((((‖zf_Wc m ζ 1 y 0‖ ^ 2 : ℝ) : ℂ) = m * zf_wφ * (zf_wφ + zf_S ζ 1 m) / (y * (1 + y)) ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 1) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = zf_wφ ^ 2) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
        (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = √5 * zf_wφ) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) → (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = 0)) ∧
    (‖zf_g m ζ y‖ ^ 2 = y * (1 + y) / 2 ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2)) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2) * zf_wφ) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
        ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = √(m / 2) * √(√5 * zf_wφ)) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) → ‖zf_g m ζ y * zf_Wc m ζ 1 y 0‖ = 0)) ∧
    ((zf_Wc m ζ 1 y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∧
      (zf_Wc m ζ 1 y 1 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 1 ∨ h % 5 = 4)) ∧
      (m % 5 = 0 → zf_T ζ 1 m = 0 ∧ zf_S ζ 1 (m - 1) = 0)) ∧
    (m % 5 ≠ 0 →
      zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0 = (1 + zf_wφ - zf_S ζ 1 m) / zf_T ζ 1 m ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = zf_wφ) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_Vc m ζ 1 y 1 / zf_Vc m ζ 1 y 0‖ = (1 + √5) / 2))) ∧
    (((m % 5 = 1 ∨ m % 5 = 4) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t * √((1 + √5) / 2 / √5)| ≤
        C * t * (z7_Lt m t * √((1 + √5) / 2 / √5))) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t * (√((1 + √5) / 2 / √5) / ((1 + √5) / 2))| ≤
        C * t * (z7_Lt m t * (√((1 + √5) / 2 / √5) / ((1 + √5) / 2)))) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz 1 (ζ * cexp (-(t : ℂ)))‖ - z7_Lt m t| ≤ C * t * z7_Lt m t)) :=
  ⟨corollary99_abcd hodd hcop hζd hy0 hy, corollary99_e hodd hcop hζd hy0 hy⟩

end MockTheta.Z8
