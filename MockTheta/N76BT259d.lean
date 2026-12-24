module

public import MockTheta.N76BT259p
public import MockTheta.N76BT259r
public import MockTheta.N76BT259b
public import MockTheta.N9T249d
public import MockTheta.Z8Thm241
import Mathlib.Tactic

/-!
# v241 Theorem 259 (a): the expansion of `ψ₀(ζe^{−t})` at odd order

`ψ₀(q) = qF(q; q)`. Summed in blocks of `m` terms, `F(q; q) = Σ_j G(j)` with
`G(x) = e^{−mtx}Σ_r q^r f_r(x)` (`MockTheta/N76BT259g.lean`); the proof of Theorem 241 (a) of v231
at `z = 1` (`MockTheta.Z8.z8_hyp241`) goes through for `G` (the estimates in
`MockTheta/N76BT259e.lean`, Laplace's method in `MockTheta/N76BT259p.lean`), with the amplitude
`Σ_r ζ^r e^{−X*/m}𝔞_r(X*) = y𝔤(y)A(h/m; ζ)` (`MockTheta.Z10.z10_sum_a` at `z = ζ`). With the
factor `q = ζ + O(t)`: `ψ₀(ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)V₁ + O(t)) + O(1)`,
`V₁ = yζA(h/m; ζ)`.
-/

@[expose] public section

open Complex Finset Metric Set
open scoped Real QTheory

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.Z2 MockTheta.Z7 MockTheta.Z8 MockTheta.Z10 MockTheta.N6
  MockTheta.N9 MockTheta.T4 QSeries.Analytic

/-- The amplitude at the saddle: `Σ_r ζ^r e^{−X*/m}𝔞_r(X*) = y𝔤(y)A(h/m; ζ)`. -/
lemma n76_p0_aS0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    n76_p0_aS m ζ 0 = y * (zf_g m ζ y * zf_Wc m ζ ζ y 0) := by
  have hm := hodd.pos
  have hye := z8_y_eq hm hy0 hy
  have hY : cexp (-(z8_Xs : ℂ) / m) = (y : ℂ) := by
    rw [hye, Complex.ofReal_exp]; push_cast; rfl
  have hXs := z8_Xs_bounds
  have h := z10_sum_a hodd hζ ζ (X := (z8_Xs : ℂ)) (by simp; linarith)
    (by simp only [ofReal_im, abs_zero]; positivity)
  rw [hY] at h
  rw [n76_p0_aS, add_zero, ← neg_div, hY, ← h, mul_sum]
  refine sum_congr rfl fun r _ ↦ by ring

/-- The expansion of `F(q; q)` with the amplitude `n76_p0_aS m ζ 0`. -/
theorem n76_p0_main {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) -
        ((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * n76_p0_aS m ζ 0‖ ≤
        C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hζm := hζ.pow_eq_one
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := n76_p0_bound hodd hζ
  have hb' := hb
  obtain ⟨CL, T₁, hT₁, hL⟩ := n76_p0_laplace hodd hζ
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
  have hsum := n76_p0_hasSum hodd hζm ht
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
      IntervalIntegrable (fun x : ℝ ↦ n76_p0_G m ζ t x) MeasureTheory.volume a b :=
    fun a b ha hb ↦ n76_p0_ii (n76_p0_diff hm hζm) hm ht ha hb
  have e1 : Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) = ∑ j ∈ range J, n76_p0_G m ζ t (j : ℂ) +
      ∑' j : ℕ, n76_p0_G m ζ t ((j + J : ℕ) : ℂ) := by
    rw [← hsum.tsum_eq, hsum.summable.sum_add_tsum_nat_add J]
  have e2 : ∑ j ∈ range J, n76_p0_G m ζ t (j : ℂ) = n76_p0_G m ζ t ((0 : ℕ) : ℂ) +
      ∑ i ∈ range N, n76_p0_G m ζ t ((i + 1 : ℕ) : ℂ) := by
    rw [hN, sum_range_succ']; ring
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ ↦ n76_p0_G m ζ t x) (μ := MeasureTheory.volume)
    (a := fun k : ℕ ↦ (k : ℝ) + 1 / 2) (n := N)
    fun k _ ↦ hii _ _ (by positivity) (by positivity)
  beta_reduce at hadj
  have e4 : (∫ x in ((0 : ℕ) : ℝ) + 1 / 2..(N : ℝ) + 1 / 2, n76_p0_G m ζ t x) =
      (∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, n76_p0_G m ζ t x) + (∫ x in L..R, n76_p0_G m ζ t x) +
        ∫ x in R..(N : ℝ) + 1 / 2, n76_p0_G m ζ t x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _ (by positivity) hL0)
      (hii _ _ hL0 hR0), intervalIntegral.integral_add_adjacent_intervals
      (hii _ _ (by positivity) hR0) (hii _ _ hR0 (by positivity))]
  have e3 : ∑ i ∈ range N, n76_p0_G m ζ t ((i + 1 : ℕ) : ℂ) =
      -∑ i ∈ range N, ((∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
        n76_p0_G m ζ t x) - n76_p0_G m ζ t ((i + 1 : ℕ) : ℂ)) +
      ((∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, n76_p0_G m ζ t x) + (∫ x in L..R, n76_p0_G m ζ t x) +
        ∫ x in R..(N : ℝ) + 1 / 2, n76_p0_G m ζ t x) := by
    rw [← e4, ← hadj, sum_sub_distrib]; ring
  obtain ⟨e, he, hI⟩ := hL t ht hTT₁
  set G := ((√(2 * π / (T * z8_beta)) * E : ℝ) : ℂ) with hG
  have hdec : Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) - G * n76_p0_aS m ζ 0 =
      n76_p0_G m ζ t ((0 : ℕ) : ℂ) + ∑' j : ℕ, n76_p0_G m ζ t ((j + J : ℕ) : ℂ) +
      -∑ i ∈ range N, ((∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
        n76_p0_G m ζ t x) - n76_p0_G m ζ t ((i + 1 : ℕ) : ℂ)) +
      (∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, n76_p0_G m ζ t x) +
      (∫ x in R..(N : ℝ) + 1 / 2, n76_p0_G m ζ t x) + G * e := by
    rw [e1, e2, e3, hI]; ring
  rw [hdec]
  refine (z8_norm6 _ _ _ _ _ _).trans ?_
  -- the six bounds
  have b1 := n76_p0_norm_G0 hodd hζm ht
  have b2 := n76_p0_tail hK hb' ht ht1 hT0 h2T
  have b3 : ‖-∑ i ∈ range N, ((∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
      n76_p0_G m ζ t x) - n76_p0_G m ζ t ((i + 1 : ℕ) : ℂ))‖ ≤ Cm * s * E := by
    rw [norm_neg]
    exact (norm_sum_le _ _).trans (n76_p0_mid_sum hm (n76_p0_diff hm hζm) hK hb' ht ht1 hT400 hN3)
  have hexp : Real.exp ((π ^ 2 / 60 - 1 / 50) / T) ≤ E * (2 * T ^ 2 / (1 / 50) ^ 2) := by
    rw [z8_exp_split]; gcongr; exact exp_neg_div_le (by norm_num) hT0
  have b4 := n76_p0_side hK hb' ht ht1 hT0 (by positivity) hL2 fun x hx ↦ by
    have := (le_div_iff₀ hT0).1 hx.2
    exact le_abs.2 (Or.inr (by linarith))
  have b5 := n76_p0_side hK hb' ht ht1 hT0 hR0 hRN fun x hx ↦ by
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
  have b45 : ‖∫ x in ((0 : ℕ) : ℝ) + 1 / 2..L, n76_p0_G m ζ t x‖ +
      ‖∫ x in R..(N : ℝ) + 1 / 2, n76_p0_G m ζ t x‖ ≤ Cs * s * E := by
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

/-- **Theorem 259 (a)** of v241, the expansion: for odd `m`, `gcd(h, m) = 1`, `ζ = e(h/m)`, as
`t → 0⁺`, `ψ₀(ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}(𝔤(y)V₁ + O(t)) + O(1)`, stated as
`|ψ₀(ζe^{−t}) − (2π/(m²tβ))^{1/2}e^{π²/(60m²t)}𝔤(y)V₁| ≤ C(t^{1/2}e^{π²/(60m²t)} + 1)` for
`0 < t ≤ t₀`.

Scope: as for `MockTheta.Z8.theorem241_a_one` (Theorem 241 (a) of v231 at `z = 1`), whose proof
is followed with the blocks `G(x) = e^{−mtx}Σ_r q^r f_r(x)` of `F(q; q)` in place of those of
`F(1; q)`: Lemma P301 of v231 is replaced by the midpoint rule with Cauchy estimates; `β` is
written `(1 + 2w)/(1 + w)` (`= √5w`), `w = 1/φ` is `zf_wφ`, `y > 0` with `y^m = w`, `𝔤` is `zf_g`,
`V₁ = yζA(h/m; ζ)` is `zf_Vc m ζ 1 y 1`, `ψ₀` is `n6_c101_psi0`.

[formalises: v241 Theorem 259 (a, the first display)] -/
theorem n76_thm259_a_exp {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) -
        ((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * (zf_g m ζ y * zf_Vc m ζ 1 y 1)‖ ≤
        C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  obtain ⟨C, t₀, ht₀, hC⟩ := n76_p0_main hodd hζ
  set β := (1 + 2 * zf_wφ) / (1 + zf_wφ) with hβ
  have hβ0 : 0 < β := by have := z8_wφ_pos; positivity
  set M := ‖n76_p0_aS m ζ 0‖
  set K := √(2 * π / (m ^ 2 * β)) * M with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + K, t₀, ht₀, fun t ht htt ↦ ?_⟩
  have hC' := hC t ht htt
  set E := Real.exp (π ^ 2 / (60 * m ^ 2 * t)) with hE
  set Gf : ℂ := ((√(2 * π / (m ^ 2 * t * β)) * E : ℝ) : ℂ) with hGf
  set q := ζ * (Real.exp (-t) : ℂ) with hq
  have hqc : q = ζ * cexp (-(t : ℂ)) := by rw [hq, Complex.ofReal_exp]; push_cast; rfl
  have hV : zf_g m ζ y * zf_Vc m ζ 1 y 1 = ζ * n76_p0_aS m ζ 0 := by
    rw [n76_V1_eq, n76_p0_aS0 hodd hζ hy0 hy]; ring
  have hq1 : ‖q‖ ≤ 1 := by rw [hqc]; exact (z8_norm_q hm hζ.pow_eq_one ht).le
  have hqz : ‖q - ζ‖ ≤ t := by
    rw [hq, show ζ * (Real.exp (-t) : ℂ) - ζ = ζ * ((Real.exp (-t) - 1 : ℝ) : ℂ) by
      push_cast; ring, norm_mul, hζ1, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)])]
    linarith [Real.add_one_le_exp (-t)]
  have hGt : ‖Gf‖ * t = √(2 * π / (m ^ 2 * β)) * (√t * E) := by
    rw [hGf, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [show 2 * π / (m ^ 2 * t * β) = 2 * π / (m ^ 2 * β) / t by field_simp,
      Real.sqrt_div' _ ht.le]
    have hs : √t * √t = t := Real.mul_self_sqrt ht.le
    have hs0 : 0 < √t := Real.sqrt_pos.2 ht
    have ht' : t / √t = √t := by rw [div_eq_iff hs0.ne', hs]
    calc √(2 * π / (m ^ 2 * β)) / √t * E * t = √(2 * π / (m ^ 2 * β)) * E * (t / √t) := by
          ring
      _ = _ := by rw [ht']; ring
  rw [n9_t249_psi0, hV]
  clear_value q Gf
  have hsplit : q * Fz q q - Gf * (ζ * n76_p0_aS m ζ 0) =
      q * (Fz q q - Gf * n76_p0_aS m ζ 0) + (q - ζ) * Gf * n76_p0_aS m ζ 0 := by ring
  rw [hsplit]
  have hX0 : 0 ≤ √t * E + 1 := by positivity
  calc _ ≤ ‖q * (Fz q q - Gf * n76_p0_aS m ζ 0)‖ + ‖(q - ζ) * Gf * n76_p0_aS m ζ 0‖ :=
        norm_add_le _ _
    _ ≤ C * (√t * E + 1) + K * (√t * E + 1) := by
        gcongr
        · rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) hq1).trans ?_
          rw [hqc]; exact hC'
        · rw [norm_mul, norm_mul]
          calc ‖q - ζ‖ * ‖Gf‖ * M ≤ t * ‖Gf‖ * M := by gcongr
            _ = K * (√t * E) := by rw [mul_comm t, hGt, hK]; ring
            _ ≤ K * (√t * E + 1) := by gcongr; linarith
    _ = _ := by ring

/-- **Theorem 259 (a)** of v241: the expansion `n76_thm259_a_exp` and the table
`n76_thm259_a_table`.

Scope: as for the two parts.

[formalises: v241 Theorem 259 (a)] -/
theorem n76_thm259_a {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) -
        ((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
          Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * (zf_g m ζ y * zf_Vc m ζ 1 y 1)‖ ≤
        C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1)) ∧
    (zf_Vc m ζ 1 y 1 = y * ζ * zf_Wc m ζ ζ y 0 ∧
      ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * zf_wφ) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2)) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
        ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * √(√5 * zf_wφ)) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → zf_Vc m ζ 1 y 1 = 0)) ∧
    (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ) ∧
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ((m % 5 = 1 ∨ m % 5 = 4) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
        √(t4_φ / √5) / t4_φ * n76_B m t| ≤ C * t * n76_B m t) ∧
      ((m % 5 = 2 ∨ m % 5 = 3) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
        √(t4_φ / √5) * n76_B m t| ≤ C * t * n76_B m t) ∧
      (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
        |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ - 1 * n76_B m t| ≤ C * t * n76_B m t) ∧
      (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) - -(1 / 2) * n6_c101_f0 ζ‖ ≤ C * t) :=
  ⟨n76_thm259_a_exp hodd hcop hζd hy0 hy, n76_thm259_a_table hodd hcop hζd hy0 hy⟩

/-- **Theorem 259** of v241: (a) at odd `m` (`n76_thm259_a`) and (b) at even `m`
(`n76_thm259_b_lim`).

Scope: as for the parts.

[formalises: v241 Theorem 259] -/
theorem n76_thm259 :
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → h.Coprime m → ζ = cexp (2 * π * I * (h / m)) →
      ∀ {y : ℝ}, 0 < y → y ^ m = zf_wφ →
        (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
          ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) -
            ((√(2 * π / (m ^ 2 * t * ((1 + 2 * zf_wφ) / (1 + zf_wφ)))) *
              Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) * (zf_g m ζ y * zf_Vc m ζ 1 y 1)‖ ≤
            C * (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) + 1)) ∧
        (zf_Vc m ζ 1 y 1 = y * ζ * zf_Wc m ζ ζ y 0 ∧
          ((m % 5 = 1 ∨ m % 5 = 4) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * zf_wφ) ∧
          ((m % 5 = 2 ∨ m % 5 = 3) → ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2)) ∧
          (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
            ‖zf_g m ζ y * zf_Vc m ζ 1 y 1‖ = √(m / 2) * √(√5 * zf_wφ)) ∧
          (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → zf_Vc m ζ 1 y 1 = 0)) ∧
        (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) → -(1 / 2) * n6_c101_f0 ζ = -n6_c101_psi0m m ζ) ∧
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
          ((m % 5 = 1 ∨ m % 5 = 4) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
            √(t4_φ / √5) / t4_φ * n76_B m t| ≤ C * t * n76_B m t) ∧
          ((m % 5 = 2 ∨ m % 5 = 3) → |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ -
            √(t4_φ / √5) * n76_B m t| ≤ C * t * n76_B m t) ∧
          (m % 5 = 0 → (h % 5 = 2 ∨ h % 5 = 3) →
            |‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ - 1 * n76_B m t| ≤ C * t * n76_B m t) ∧
          (m % 5 = 0 → (h % 5 = 1 ∨ h % 5 = 4) →
            ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) - -(1 / 2) * n6_c101_f0 ζ‖ ≤ C * t)) ∧
    ∀ m : ℕ, 0 < m → Even m →
      ∃ t₀ > 0, ∃ C : ℝ, ∀ h : ℕ, h.Coprime m →
        n6_c101_psi0 (zeta h m) =
          ∑ n ∈ range (m / 2), zeta h m ^ ((n + 1) * (n + 2) / 2) * (-zeta h m; zeta h m)_n ∧
        ∀ t : ℝ, 0 < t → t ≤ t₀ →
          ‖n6_c101_psi0 (zeta h m * cexp (-t)) - n6_c101_psi0 (zeta h m)‖ ≤ C * t :=
  ⟨fun hodd hcop hζd _ hy0 hy ↦ n76_thm259_a hodd hcop hζd hy0 hy,
    fun m hm0 hm ↦ n76_thm259_b_lim m hm0 hm⟩

end MockTheta.N76
