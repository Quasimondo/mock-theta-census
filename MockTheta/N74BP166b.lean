module

public import MockTheta.N74BP166
public import MockTheta.N57CP162d
public import MockTheta.N57DT163
import Mathlib.Tactic

/-!
# v172 Lemma P166, whole: `b_m`, `T_n(e)` and `P_e(w)` at a root of unity of odd order

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`.

* (b) `b_m = q^{m(m+d)/2}(−q)_m` (`d` odd) is `e^{±C}·e^{k_N(mt)/t − dmt/2}` with
  `k_N(u) = −u²/2 + B(Nu)/N² = k(Nu)/N²` (`k = N55.n55c_k`), `k_N″ ≤ −1`, maximum
  `π²/(60N²)` at `u₁ = (log φ)/N`;
* (c) `|T_n(e)| ≤ Cθ₀ⁿ` with `θ₀ = (1 + 1/e)^{−1/N}`, and `T_n(e) → ζ^{n²+en/2}/(−ζ; ζ)_n`;
* (d) `P_e(w) = Σ_{r<N} ζ^{r²+er/2}w^r/(−ζ; ζ)_r/(1 − w^N/2)` for `|w|^N < 2`, from
  `(−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r` (Lemma P155 (i)).
-/

@[expose] public section

open Finset Complex Real Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189

/-! ### (b) -/

lemma n74_b_poch_ne {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (n : ℕ) :
    qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n ≠ 0 := by
  rw [n55d_negPoch_eq]
  refine prod_ne_zero_iff.2 fun i _ ↦ ?_
  rw [n57c_q_pow]
  obtain ⟨m', hm0, -, hm⟩ := n74_b_exists_m hodd hζ
  exact norm_ne_zero_iff.1 (hm0.trans_le (hm (i + 1) _ (Real.exp_pos _).le)).ne'

/-- `k_N(u) = −u²/2 + B(Nu)/N²`. -/
def n74_b_kN (N : ℕ) (u : ℝ) : ℝ := -u ^ 2 / 2 + n74_b_B (N * u) / (N : ℝ) ^ 2

lemma n74_b_kN_eq {N : ℕ} (hN : 0 < N) (u : ℝ) : n74_b_kN N u = n55c_k (N * u) / (N : ℝ) ^ 2 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [n74_b_kN, n55c_k, n74_b_B]; field_simp; ring

/-- `u₁ = (log φ)/N`. -/
def n74_b_u1 (N : ℕ) : ℝ := Real.log goldenRatio / N

lemma n74_b_kN_u1 {N : ℕ} (hN : 0 < N) : n74_b_kN N (n74_b_u1 N) = π ^ 2 / (60 * (N : ℝ) ^ 2) := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n74_b_kN_eq hN, n74_b_u1, mul_div_cancel₀ _ this, n55c_k_u1]; field_simp

lemma n74_b_kN_le {N : ℕ} (hN : 0 < N) (u : ℝ) :
    n74_b_kN N u ≤ π ^ 2 / (60 * (N : ℝ) ^ 2) - (u - n74_b_u1 N) ^ 2 / 2 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [n74_b_kN_eq hN, div_le_iff₀ (by positivity)]
  have := n55c_k_le (N * u)
  have e : (N * u - Real.log goldenRatio) = N * (u - n74_b_u1 N) := by
    rw [n74_b_u1]; field_simp
  rw [e] at this
  have : (π ^ 2 / (60 * (N : ℝ) ^ 2) - (u - n74_b_u1 N) ^ 2 / 2) * (N : ℝ) ^ 2 =
      π ^ 2 / 60 - (N * (u - n74_b_u1 N)) ^ 2 / 2 := by field_simp
  linarith

lemma n74_b_kN_ge {N : ℕ} (hN : 0 < N) (u : ℝ) :
    π ^ 2 / (60 * (N : ℝ) ^ 2) - (u - n74_b_u1 N) ^ 2 ≤ n74_b_kN N u := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [n74_b_kN_eq hN, le_div_iff₀ (by positivity)]
  have := n55c_k_ge (N * u)
  have e : (N * u - Real.log goldenRatio) = N * (u - n74_b_u1 N) := by
    rw [n74_b_u1]; field_simp
  rw [e] at this
  have : (π ^ 2 / (60 * (N : ℝ) ^ 2) - (u - n74_b_u1 N) ^ 2) * (N : ℝ) ^ 2 =
      π ^ 2 / 60 - (N * (u - n74_b_u1 N)) ^ 2 := by field_simp
  linarith

lemma n74_b_hasDerivAt_kN {N : ℕ} (hN : 0 < N) (u : ℝ) :
    HasDerivAt (n74_b_kN N) (-u + Real.log (1 + Real.exp (-(N * u))) / N) u := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := (n74_b_hasDerivAt_B (N * u)).comp u ((hasDerivAt_id u).const_mul (N : ℝ))
  have h2 := ((hasDerivAt_pow 2 u).const_mul (-(1 : ℝ) / 2)).add (h1.div_const ((N : ℝ) ^ 2))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  · norm_num; field_simp
  · simp only [n74_b_kN, Pi.add_apply, Function.comp_apply]; ring

lemma n74_b_hasDerivAt_dkN {N : ℕ} (hN : 0 < N) (u : ℝ) :
    HasDerivAt (fun u ↦ -u + Real.log (1 + Real.exp (-(N * u))) / N)
      (-1 - Real.exp (-(N * u)) / (1 + Real.exp (-(N * u)))) u := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl : HasDerivAt (fun x : ℝ ↦ -(N * x)) (-(N : ℝ)) u :=
    (((hasDerivAt_id u).const_mul (-(N : ℝ))).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp)
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(N * x))) (Real.exp (-(N * u)) * -(N : ℝ)) u :=
    hl.exp.const_add 1
  have h2 := (hasDerivAt_neg u).add ((h1.log (by positivity)).div_const (N : ℝ))
  refine h2.congr_deriv ?_
  field_simp; ring

lemma n74_b_dkN_le {N : ℕ} (u : ℝ) : -1 - Real.exp (-(N * u)) / (1 + Real.exp (-(N * u))) ≤ -1 := by
  have : 0 ≤ Real.exp (-(N * u)) / (1 + Real.exp (-(N * u))) := by positivity
  linarith

/-- `b_m = q^{m(m+d)/2}(−q)_m` at `q = ζe^{−t}`. -/
def n74_b_bm (ζ : ℂ) (d : ℕ) (t : ℝ) (m : ℕ) : ℂ :=
  (ζ * cexp (-t)) ^ (m * (m + d) / 2) * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m

lemma n74_b_norm_q {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) (t : ℝ) :
    ‖ζ * cexp (-t)‖ = Real.exp (-t) := by
  rw [norm_mul, hζ.norm'_eq_one hN.ne', one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]

lemma n74_b_two_dvd {d : ℕ} (hd : Odd d) (m : ℕ) : 2 * (m * (m + d) / 2) = m * (m + d) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd m with h | h
  · exact (h.mul_right _).two_dvd
  · exact ((h.add_odd hd).mul_left _).two_dvd

/-- **Lemma P166 (b)**, the bounds of `|b_m|`. -/
lemma n74_b_P166b_bounds {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ}
    (hd : Odd d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ m : ℕ,
      Real.exp (-C) * Real.exp (n74_b_kN N (m * t) / t - d * m * t / 2) ≤ ‖n74_b_bm ζ d t m‖ ∧
      ‖n74_b_bm ζ d t m‖ ≤ Real.exp C * Real.exp (n74_b_kN N (m * t) / t - d * m * t / 2) := by
  obtain ⟨C, hC0, hC⟩ := n74_b_P166a_B hodd hζ
  have hN := hodd.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨C, hC0, fun t ht m ↦ ?_⟩
  have hP := hC t ht m
  set P := qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m
  have hPpos : 0 < ‖P‖ := norm_pos_iff.2 (n74_b_poch_ne hodd hζ t m)
  have hnorm : ‖n74_b_bm ζ d t m‖ = Real.exp (-(t * (m * (m + d) / 2 : ℕ))) * ‖P‖ := by
    rw [n74_b_bm, norm_mul, norm_pow, n74_b_norm_q hN hζ, ← Real.exp_nat_mul]
    congr 2; ring
  have hcast : ((m * (m + d) / 2 : ℕ) : ℝ) = (m : ℝ) * (m + d) / 2 := by
    have := n74_b_two_dvd hd m
    have h2 : (2 : ℝ) * ((m * (m + d) / 2 : ℕ) : ℝ) = m * (m + d) := by exact_mod_cast this
    linarith
  have hk : n74_b_kN N (m * t) / t - d * m * t / 2 =
      -(t * ((m : ℝ) * (m + d) / 2)) + n74_b_B (N * (m * t)) / (N ^ 2 * t) := by
    simp only [n74_b_kN]; field_simp; ring
  rw [hnorm, hcast, hk, ← Real.exp_log hPpos]
  obtain ⟨h1, h2⟩ := abs_le.1 hP
  constructor
  · simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

/-! ### (c) -/

lemma n74_b_B_ge {u : ℝ} (hu : 0 ≤ u) : u * Real.log (1 + Real.exp (-u)) ≤ n74_b_B u := by
  have := (n55c_step 0 hu).1
  rw [zero_add, n55c_g_one] at this
  exact this

/-- **Lemma P166 (c)**, the bound `|T_n(e)| ≤ Cθ₀ⁿ`, uniformly in `t > 0`. -/
lemma n74_b_P166c_bound {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ ∀ t : ℝ, 0 < t → ∀ k n : ℕ,
      ‖n57c_T ζ t k n‖ ≤ C * θ₀ ^ n := by
  obtain ⟨C, hC0, hC⟩ := n74_b_P166a_B hodd hζ
  have hN := hodd.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set ℓ := Real.log (1 + Real.exp (-1))
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith [Real.exp_pos (-1)])
  have hℓ1 : ℓ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-1) by positivity)
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  refine ⟨Real.exp C, Real.exp (-(ℓ / N)), Real.exp_pos _, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)), fun t ht k n ↦ ?_⟩
  have hP := hC t ht n
  set P := qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n
  have hPpos : 0 < ‖P‖ := norm_pos_iff.2 (n74_b_poch_ne hodd hζ t n)
  have hT : ‖n57c_T ζ t k n‖ = Real.exp (-(((n ^ 2 + k * n : ℕ) : ℝ) * t)) / ‖P‖ := by
    rw [n57c_T, norm_div, norm_pow, n74_b_norm_q hN hζ, ← Real.exp_nat_mul]
    congr 2; ring
  have hPl : -C + n74_b_B (N * (n * t)) / (N ^ 2 * t) ≤ Real.log ‖P‖ := by
    linarith [(abs_le.1 hP).1]
  rw [hT, div_le_iff₀ hPpos, ← Real.exp_log hPpos, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hB := n74_b_B_nonneg (show 0 ≤ (N : ℝ) * (n * t) by positivity)
  have hnk : ((n : ℝ) ^ 2) ≤ ((n ^ 2 + k * n : ℕ) : ℝ) := by
    push_cast; nlinarith [n.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]
  have hnkt := mul_le_mul_of_nonneg_right hnk ht.le
  rcases le_or_gt ((N : ℝ) * (n * t)) 1 with h | h
  · -- `B(Nnt) ≥ Nnt·ℓ`
    have h1 := n74_b_B_ge (show 0 ≤ (N : ℝ) * (n * t) by positivity)
    have h2 : ℓ ≤ Real.log (1 + Real.exp (-(N * (n * t)))) :=
      Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 (neg_le_neg h)])
    have h3 : (N : ℝ) * (n * t) * ℓ ≤ n74_b_B (N * (n * t)) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have h4 : (n : ℝ) * (ℓ / N) ≤ n74_b_B (N * (n * t)) / (N ^ 2 * t) := by
      rw [le_div_iff₀ (by positivity)]
      have : (n : ℝ) * (ℓ / N) * (N ^ 2 * t) = N * (n * t) * ℓ := by field_simp
      linarith
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 * t := by positivity
    nlinarith
  · -- `e^{−n²t} ≤ e^{−n/N}`
    have hn : 0 < (n : ℝ) := by
      rcases (n.cast_nonneg (α := ℝ)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; simp at h; linarith
    have h1 : (n : ℝ) / N < n ^ 2 * t := by
      rw [div_lt_iff₀ hNr]; nlinarith
    have h2 : (n : ℝ) * (ℓ / N) ≤ n / N := by
      rw [mul_div_assoc']; gcongr; nlinarith
    have h3 : 0 ≤ n74_b_B (N * (n * t)) / (N ^ 2 * t) := by positivity
    nlinarith

/-- **Lemma P166 (c)**, the limit `T_n(e) → ζ^{n²+en/2}/(−ζ; ζ)_n`. -/
lemma n74_b_P166c_lim {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (k n : ℕ) :
    Tendsto (fun t ↦ n57c_T ζ t k n) (𝓝[>] 0)
      (𝓝 (ζ ^ (n ^ 2 + k * n) / qPochhammer (-ζ) ζ n)) := by
  have hne := K159.kf_poch_ne hodd hζ n
  have hc : ContinuousAt (fun t : ℝ ↦ n57c_T ζ t k n) 0 := by
    unfold n57c_T
    refine ContinuousAt.div (by fun_prop) ?_ ?_
    · simp only [n55d_negPoch_eq]; fun_prop
    · simpa using hne
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [n57c_T] using this

/-! ### (d) -/

/-- `P_e(w) = Σ_n ζ^{n²+en/2}wⁿ/(−ζ; ζ)_n` with `e = 2k`. -/
def n74_b_Pe (ζ : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, ζ ^ (n ^ 2 + k * n) * w ^ n / qPochhammer (-ζ) ζ n

/-- The finite sum `Σ_{r<N} ζ^{r²+er/2}w^r/(−ζ; ζ)_r`. -/
def n74_b_Pfin (N : ℕ) (ζ : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑ r ∈ range N, ζ ^ (r ^ 2 + k * r) * w ^ r / qPochhammer (-ζ) ζ r

lemma n74_b_zeta_period {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k j r : ℕ) :
    ζ ^ ((j * N + r) ^ 2 + k * (j * N + r)) = ζ ^ (r ^ 2 + k * r) := by
  have e : (j * N + r) ^ 2 + k * (j * N + r) = N * (j * (j * N + 2 * r + k)) + (r ^ 2 + k * r) := by
    ring
  rw [e, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- **Lemma P166 (d)**: for `|w|^N < 2` the series `P_e(w)` converges to
`(Σ_{r<N} ζ^{r²+er/2}w^r/(−ζ; ζ)_r)/(1 − w^N/2)`. -/
lemma n74_b_P166d {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℕ) {w : ℂ}
    (hw : ‖w‖ ^ N < 2) :
    HasSum (fun n : ℕ ↦ ζ ^ (n ^ 2 + k * n) * w ^ n / qPochhammer (-ζ) ζ n)
      (n74_b_Pfin N ζ k w / (1 - w ^ N / 2)) := by
  have hN := hodd.pos
  have : NeZero N := ⟨hN.ne'⟩
  set f := fun n : ℕ ↦ ζ ^ (n ^ 2 + k * n) * w ^ n / qPochhammer (-ζ) ζ n
  set e := Nat.divModEquiv N
  rw [← e.symm.hasSum_iff]
  have hρ : ‖w ^ N / 2‖ < 1 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]; linarith
  set a : Fin N → ℂ := fun r ↦ ζ ^ ((r : ℕ) ^ 2 + k * r) * w ^ (r : ℕ) / qPochhammer (-ζ) ζ r
  have hfe : f ∘ e.symm = fun p : ℕ × Fin N ↦ (w ^ N / 2) ^ p.1 * a p.2 := by
    ext ⟨j, r⟩
    simp only [Function.comp_apply, e, Nat.divModEquiv_symm_apply, f, a]
    rw [n74_b_zeta_period hζ, show j * N + (r : ℕ) = N * j + r by ring,
      K159.kf_poch_period hodd hζ, pow_add, pow_mul]
    have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
    have h3 := K159.kf_poch_ne hodd hζ r
    field_simp
    rw [pow_add, pow_mul, div_pow]
    field_simp
  rw [hfe]
  have hg := hasSum_geometric_of_norm_lt_one hρ
  have ha := hasSum_fintype a
  have hsum : n74_b_Pfin N ζ k w / (1 - w ^ N / 2) = (1 - w ^ N / 2)⁻¹ * ∑ r, a r := by
    rw [div_eq_inv_mul, n74_b_Pfin]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ (r ^ 2 + k * r) * w ^ r /
      qPochhammer (-ζ) ζ r) N).symm
  rw [hsum]
  refine hg.mul ha (summable_mul_of_summable_norm ?_ ?_)
  · simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hρ
  · exact (hasSum_fintype _).summable

/-- `x = φ^{−1/N}`. -/
def n74_b_x (N : ℕ) : ℝ := Real.exp (-n74_b_u1 N)

lemma n74_b_x_pow {N : ℕ} (hN : 0 < N) : n74_b_x N ^ N = goldenRatio⁻¹ := by
  have h0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n74_b_x, ← Real.exp_nat_mul, n74_b_u1, show (N : ℝ) * -(Real.log goldenRatio / N) =
    -Real.log goldenRatio by field_simp, n55c_exp_neg_L]

/-- **Lemma P166 (d)** at `w = xζ^c`: `P_e(xζ^c) = (2φ/√5)·Σ_{r<N} ζ^{r²+er/2+cr}x^r/(−ζ; ζ)_r`. -/
lemma n74_b_P166d_at {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (k c : ℕ) :
    n74_b_Pe ζ k (n74_b_x N * ζ ^ c) = 2 * goldenRatio / √5 *
      ∑ r ∈ range N, ζ ^ (r ^ 2 + k * r + c * r) * (n74_b_x N : ℂ) ^ r / qPochhammer (-ζ) ζ r := by
  have hN := hodd.pos
  have hx0 : 0 < n74_b_x N := Real.exp_pos _
  have hwN : ((n74_b_x N : ℂ) * ζ ^ c) ^ N = (goldenRatio⁻¹ : ℝ) := by
    rw [mul_pow, ← pow_mul, mul_comm c N, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
      ← Complex.ofReal_pow, n74_b_x_pow hN]
  have hw : ‖(n74_b_x N : ℂ) * ζ ^ c‖ ^ N < 2 := by
    rw [← norm_pow, hwN, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 goldenRatio_pos).le]
    linarith [inv_lt_one_of_one_lt₀ one_lt_goldenRatio]
  rw [n74_b_Pe, (n74_b_P166d hodd hζ k hw).tsum_eq, hwN, n74_b_Pfin, div_eq_inv_mul]
  congr 1
  · have h := congrArg (fun x : ℝ ↦ (x : ℂ)) n57d_limit_eq
    push_cast at h ⊢
    exact h
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← pow_mul, pow_add]; ring

/-- **Lemma P166** of v172: at `q = ζe^{−t}`, `ζ` a primitive root of unity of odd order `N`:
(a) `|log|(−q)_m| − (1/(Nt))∫₀^{mt} log(1 + e^{−Ns}) ds| ≤ C_N` for all `m`;
(b) `e^{−C}e^{k_N(mt)/t − dmt/2} ≤ |b_m| ≤ e^{C}e^{k_N(mt)/t − dmt/2}` for odd `d`, with
`k_N′(u) = −u + log(1 + e^{−Nu})/N`, `k_N″ = −1 − e^{−Nu}/(1 + e^{−Nu}) ≤ −1`, and the maximum
`k_N(u₁) = π²/(60N²)`, `k_N(u) ≤ π²/(60N²) − (u − u₁)²/2`;
(c) `|T_n(e)| ≤ Cθ₀ⁿ` with `θ₀ < 1`, uniformly in `t`, and `T_n(e) → ζ^{n²+en/2}/(−ζ; ζ)_n`;
(d) `P_e(w) = (Σ_{r<N} ζ^{r²+er/2}w^r/(−ζ; ζ)_r)/(1 − w^N/2)` for `|w| < 2^{1/N}`, and
`P_e(xζ^c) = (2φ/√5)·Σ_{r<N} ζ^{r²+er/2+cr}x^r/(−ζ; ζ)_r` for `x = φ^{−1/N}`.

Scope: all `t > 0` (the text: `0 < t ≤ 1/N`); `e = 2k` with `k ∈ ℕ`, `T_n(e) = n57c_T ζ t k n`;
`d ≥ 1` odd natural, `b_m = n74_b_bm ζ d t m`; `k_N = n74_b_kN N` with `B(u) = n74_b_B u =
Li₂(−e^{−u}) + π²/12` (`n74_b_B_eq`), `u₁ = n74_b_u1 N`, `x = n74_b_x N`; `|w| < 2^{1/N}` is
stated as `|w|^N < 2`. Nothing of the statement is left out.
[formalises: v172 Lemma P166] -/
theorem n74_b_lemmaP166 {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ m : ℕ,
      |Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m‖ -
        1 / (N * t) * ∫ s in (0 : ℝ)..m * t, Real.log (1 + Real.exp (-(N * s)))| ≤ C) ∧
    ((∀ d : ℕ, Odd d → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ m : ℕ,
      Real.exp (-C) * Real.exp (n74_b_kN N (m * t) / t - d * m * t / 2) ≤ ‖n74_b_bm ζ d t m‖ ∧
      ‖n74_b_bm ζ d t m‖ ≤ Real.exp C * Real.exp (n74_b_kN N (m * t) / t - d * m * t / 2)) ∧
      (∀ u : ℝ, HasDerivAt (n74_b_kN N) (-u + Real.log (1 + Real.exp (-(N * u))) / N) u ∧
        HasDerivAt (fun u ↦ -u + Real.log (1 + Real.exp (-(N * u))) / N)
          (-1 - Real.exp (-(N * u)) / (1 + Real.exp (-(N * u)))) u ∧
        -1 - Real.exp (-(N * u)) / (1 + Real.exp (-(N * u))) ≤ -1) ∧
      n74_b_kN N (n74_b_u1 N) = π ^ 2 / (60 * (N : ℝ) ^ 2) ∧
      ∀ u : ℝ, n74_b_kN N u ≤ π ^ 2 / (60 * (N : ℝ) ^ 2) - (u - n74_b_u1 N) ^ 2 / 2) ∧
    ((∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ ∀ t : ℝ, 0 < t → ∀ k n : ℕ,
      ‖n57c_T ζ t k n‖ ≤ C * θ₀ ^ n) ∧
      ∀ k n : ℕ, Tendsto (fun t ↦ n57c_T ζ t k n) (𝓝[>] 0)
        (𝓝 (ζ ^ (n ^ 2 + k * n) / qPochhammer (-ζ) ζ n))) ∧
    ((∀ (k : ℕ) (w : ℂ), ‖w‖ ^ N < 2 →
      HasSum (fun n : ℕ ↦ ζ ^ (n ^ 2 + k * n) * w ^ n / qPochhammer (-ζ) ζ n)
        (n74_b_Pfin N ζ k w / (1 - w ^ N / 2))) ∧
      ∀ k c : ℕ, n74_b_Pe ζ k (n74_b_x N * ζ ^ c) = 2 * goldenRatio / √5 *
        ∑ r ∈ range N, ζ ^ (r ^ 2 + k * r + c * r) * (n74_b_x N : ℂ) ^ r /
          qPochhammer (-ζ) ζ r) := by
  have hN := hodd.pos
  exact ⟨n74_b_P166a hodd hζ, ⟨fun d hd ↦ n74_b_P166b_bounds hodd hζ hd,
    fun u ↦ ⟨n74_b_hasDerivAt_kN hN u, n74_b_hasDerivAt_dkN hN u, n74_b_dkN_le u⟩,
    n74_b_kN_u1 hN, n74_b_kN_le hN⟩, ⟨n74_b_P166c_bound hodd hζ, n74_b_P166c_lim hodd hζ⟩,
    fun k w hw ↦ n74_b_P166d hodd hζ k hw, n74_b_P166d_at hodd hζ⟩

end MockTheta.N74
