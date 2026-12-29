module

public import MockTheta.N77AK7Unfold
public import MockTheta.N77AK2Maass
import Mathlib.Tactic

/-!
# The coefficients of the unfolded theta integrals

* `n77_ak7_integral_f`: `∫_ℝ f(V, u, a, b) du = ½∫_ℝ e^{−X cosh t} dt`, `X = πV|ab|/12`, and
  `n77_ak7_besselK_ofReal`: this is `K₀(X)`.
* `n77_ak7_fiber`: regrouping a lattice sum by the values of an integer function.
* `n77_ak7_C0`: the cone sums of `φ₀` over the positive norm points of norm `n` are `T(n)`.
* `n77_ak7_CD`: the cone sums of `χ` over the positive norm points of norm `N` of the lattice
  `D` are `2T(−N)`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory PowerSeries QSeries.Analytic MockTheta.ZS

noncomputable section

namespace MockTheta.N77

/-! ### The integral of `f` -/

lemma n77_ak7_f_cosh {V a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u : ℝ) :
    n77_ak7_f V u a b = rexp (-(π * V * |a * b| / 12 *
      Real.cosh (2 * (u + n77_ak7_ell a b / 2)))) := by
  have hA : 0 < |a| := abs_pos.2 ha
  have hB : 0 < |b| := abs_pos.2 hb
  have es : rexp (n77_ak7_ell a b) = |a| / |b| := by
    rw [n77_ak7_ell, Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have es' : rexp (-n77_ak7_ell a b) = |b| / |a| := by
    rw [Real.exp_neg, es, inv_div]
  unfold n77_ak7_f
  congr 1
  rw [Real.cosh_eq, show 2 * (u + n77_ak7_ell a b / 2) = 2 * u + n77_ak7_ell a b by ring,
    show -(2 * u + n77_ak7_ell a b) = -(2 * u) + -n77_ak7_ell a b by ring, Real.exp_add,
    Real.exp_add, es, es', abs_mul]
  field_simp
  rw [← sq_abs a, ← sq_abs b]
  ring

lemma n77_ak7_integral_f {V a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∫ u, n77_ak7_f V u a b = 1 / 2 * ∫ t, rexp (-(π * V * |a * b| / 12 * Real.cosh t)) := by
  simp_rw [n77_ak7_f_cosh (V := V) ha hb]
  rw [integral_add_right_eq_self (μ := volume)
    (fun u ↦ rexp (-(π * V * |a * b| / 12 * Real.cosh (2 * u)))) (n77_ak7_ell a b / 2),
    Measure.integral_comp_mul_left (fun t ↦ rexp (-(π * V * |a * b| / 12 * Real.cosh t))) 2]
  norm_num

lemma n77_ak7_besselK_ofReal (x : ℝ) :
    besselK 0 (x : ℂ) = ((1 / 2 * ∫ t, rexp (-(x * Real.cosh t)) : ℝ) : ℂ) := by
  unfold besselK
  push_cast
  congr 1
  rw [← integral_complex_ofReal]
  congr 1; funext t
  push_cast; ring_nf

/-! ### Regrouping by fibres -/

lemma n77_ak7_fiber {N : ℤ × ℤ → ℤ} {F : ℤ × ℤ → ℝ} {S : ℝ} (hF : HasSum F S)
    {P : ℤ × ℤ → Prop} [DecidablePred P] {wt : ℤ × ℤ → ℝ} {k t : ℤ → ℝ}
    (hk : ∀ q, F q = (if P q then wt q else 0) * k (N q))
    (ht : ∀ n, HasSum (fun q ↦ if N q = n ∧ P q then wt q else 0) (t n)) :
    HasSum (fun n ↦ t n * k n) S := by
  refine (hF.tsum_fiberwise N).congr_fun fun n ↦ ?_
  rw [tsum_subtype (N ⁻¹' {n}) F]
  have : (N ⁻¹' {n}).indicator F = fun q ↦ (if N q = n ∧ P q then wt q else 0) * k n := by
    funext q
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hk]
    by_cases h1 : N q = n
    · subst h1; by_cases h2 : P q <;> simp [h2]
    · simp [h1]
  rw [this, ((ht n).mul_right (k n)).tsum_eq]

/-! ### Signs and parities -/

lemma n77_ak7_negOnePow (n : ℤ) : (((n.negOnePow : ℤ) : ℚ) : ℝ) = n77_ak7_par n := by
  unfold n77_ak7_par
  rcases Int.even_or_odd n with h | h
  · rw [Int.negOnePow_even _ h, if_pos (Int.even_iff.1 h)]; simp
  · rw [Int.negOnePow_odd _ h, if_neg (by have := Int.odd_iff.1 h; omega)]; simp

lemma n77_ak7_par_nat (k : ℕ) : n77_ak7_par k = (-1) ^ k := by
  unfold n77_ak7_par
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩ <;> subst hr
  · rw [if_pos (by omega), ← two_mul, pow_mul]; norm_num
  · rw [if_neg (by omega), pow_add, pow_mul]; norm_num

lemma n77_ak7_E_mod (ν : ℤ) :
    (ν * (3 * ν + 1)) % 4 = if ν % 4 = 0 ∨ ν % 4 = 1 then 0 else 2 := by
  rcases (by omega : ν % 4 = 0 ∨ ν % 4 = 1 ∨ ν % 4 = 2 ∨ ν % 4 = 3) with h | h | h | h <;>
  · have h3 : (3 * ν + 1) % 4 = (3 * (ν % 4) + 1) % 4 := by omega
    rw [Int.mul_emod, h3, h]; norm_num

/-- The sign `φ₀ = (−1)^{E/2}(−1)^{ν+m}` for `E = ν(3ν + 1) − 4m²`. -/
lemma n77_ak7_sign0 {ν m j : ℤ} (hE : ν * (3 * ν + 1) - 4 * m ^ 2 = 2 * j) :
    n77_ak7_chi ν * n77_ak7_par m = n77_ak7_par j * n77_ak7_par (ν + m) := by
  have hm := n77_ak7_E_mod ν
  generalize ν * (3 * ν + 1) = P at hm hE
  generalize m ^ 2 = M at hE
  unfold n77_ak7_chi n77_ak7_par
  rcases (by omega : ν % 4 = 0 ∨ ν % 4 = 1 ∨ ν % 4 = 2 ∨ ν % 4 = 3) with h | h | h | h <;>
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h' | h' <;>
    split_ifs at hm ⊢ <;> first | omega | norm_num

/-- The sign `χ(ν) = (−1)^{E/2}(−1)^{ν+n}` for `E = ν(3ν + 1) − n(4n + 2)`. -/
lemma n77_ak7_signD {ν n j : ℤ} (hE : ν * (3 * ν + 1) - n * (4 * n + 2) = 2 * j) :
    n77_ak7_chi ν = n77_ak7_par j * n77_ak7_par (ν + n) := by
  have hm := n77_ak7_E_mod ν
  generalize ν * (3 * ν + 1) = P at hm hE
  have hn : n * (4 * n + 2) = 4 * n ^ 2 + 2 * n := by ring
  rw [hn] at hE
  generalize n ^ 2 = M at hE
  unfold n77_ak7_chi n77_ak7_par
  rcases (by omega : ν % 4 = 0 ∨ ν % 4 = 1 ∨ ν % 4 = 2 ∨ ν % 4 = 3) with h | h | h | h <;>
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h' | h' <;>
    split_ifs at hm ⊢ <;> first | omega | norm_num

lemma n77_ak7_E_even (ν : ℤ) : 2 ∣ ν * (3 * ν + 1) := by
  have hm := n77_ak7_E_mod ν
  generalize ν * (3 * ν + 1) = P at hm
  split_ifs at hm <;> omega

/-! ### The cones -/

lemma n77_ak7_N0_E (q : ℤ × ℤ) : n77_ak7_N0 q = 12 * coneE2 0 q.1 q.2 + 1 := by
  simp only [n77_ak7_N0, coneE2]; ring

lemma n77_ak7_ND_E (ν n : ℤ) : n77_ak7_ND (ν, 2 * n) = 6 * coneE2 2 ν n - 1 := by
  simp only [n77_ak7_ND, coneE2]; ring

lemma n77_ak7_cone0 (q : ℤ × ℤ) (hpos : 0 < n77_ak7_N0 q) :
    n77_ak7_l0 q ^ 2 + n77_ak7_l0c q ^ 2 - 14 * |n77_ak7_l0 q * n77_ak7_l0c q| < 0 ↔
      |8 * q.2| < |6 * q.1 + 1| := by
  have hc : ((n77_ak7_N0 q : ℤ) : ℝ) = (6 * q.1 + 1 : ℝ) ^ 2 - 48 * (q.2 : ℝ) ^ 2 := by
    simp only [n77_ak7_N0]; push_cast; ring
  rw [n77_ak7_l0_sq, n77_ak7_l0_mul, abs_of_pos (by exact_mod_cast hpos), hc, ← sq_lt_sq,
    ← @Int.cast_lt ℝ]
  push_cast
  constructor <;> intro h <;> nlinarith

lemma n77_ak7_coneD (q : ℤ × ℤ) (hpos : 0 < n77_ak7_ND q) :
    n77_ak7_lD q ^ 2 + n77_ak7_lDc q ^ 2 - 14 * |n77_ak7_lD q * n77_ak7_lDc q| < 0 ↔
      |2 * (2 * q.2 + 1)| < |6 * q.1 + 1| := by
  have hc : ((n77_ak7_ND q : ℤ) : ℝ) =
      ((6 * q.1 + 1 : ℝ) ^ 2 - 3 * (2 * (q.2 : ℝ) + 1) ^ 2) / 2 := by
    simp only [n77_ak7_ND]; push_cast; ring
  rw [n77_ak7_lD_sq, n77_ak7_lD_mul, abs_of_pos (by exact_mod_cast hpos), hc, ← sq_lt_sq,
    ← @Int.cast_lt ℝ]
  push_cast
  constructor <;> intro h <;> nlinarith

lemma n77_ak7_nz0 (q : ℤ × ℤ) :
    n77_ak7_l0 q ≠ 0 ∧ n77_ak7_l0c q ≠ 0 ∧
      n77_ak7_l0 q ^ 2 + n77_ak7_l0c q ^ 2 - 14 * |n77_ak7_l0 q * n77_ak7_l0c q| ≠ 0 := by
  have hN : n77_ak7_N0 q ≠ 0 := by
    simp only [n77_ak7_N0]
    have : (6 * q.1 + 1) ^ 2 - 48 * q.2 ^ 2 = 36 * q.1 ^ 2 + 12 * q.1 + 1 - 48 * q.2 ^ 2 := by
      ring
    rw [this]; generalize q.1 ^ 2 = Y; generalize q.2 ^ 2 = M; omega
  have hp : n77_ak7_l0 q * n77_ak7_l0c q ≠ 0 := by rw [n77_ak7_l0_mul]; exact_mod_cast hN
  refine ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp, ?_⟩
  rw [n77_ak7_l0_sq, n77_ak7_l0_mul]
  intro h
  have hz : 2 * ((6 * q.1 + 1) ^ 2 + 48 * q.2 ^ 2) - 14 * |n77_ak7_N0 q| = 0 := by
    have : ((2 * ((6 * q.1 + 1) ^ 2 + 48 * q.2 ^ 2) - 14 * |n77_ak7_N0 q| : ℤ) : ℝ) = 0 := by
      push_cast; exact h
    exact_mod_cast this
  simp only [n77_ak7_N0] at hz
  have e1 : (6 * q.1 + 1) ^ 2 = 36 * q.1 ^ 2 + 12 * q.1 + 1 := by ring
  rw [e1] at hz
  generalize q.1 ^ 2 = Y at hz
  generalize q.2 ^ 2 = M at hz
  rcases abs_cases (36 * Y + 12 * q.1 + 1 - 48 * M) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hz <;>
    omega

lemma n77_ak7_nzD (q : ℤ × ℤ) :
    n77_ak7_lD q ≠ 0 ∧ n77_ak7_lDc q ≠ 0 ∧
      n77_ak7_lD q ^ 2 + n77_ak7_lDc q ^ 2 - 14 * |n77_ak7_lD q * n77_ak7_lDc q| ≠ 0 := by
  have hN : n77_ak7_ND q ≠ 0 := by
    simp only [n77_ak7_ND]; generalize q.1 ^ 2 = Y; generalize q.2 ^ 2 = M; omega
  have hp : n77_ak7_lD q * n77_ak7_lDc q ≠ 0 := by rw [n77_ak7_lD_mul]; exact_mod_cast hN
  refine ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp, ?_⟩
  rw [n77_ak7_lD_sq, n77_ak7_lD_mul]
  intro h
  have hz : (6 * q.1 + 1) ^ 2 + 3 * (2 * q.2 + 1) ^ 2 - 14 * |n77_ak7_ND q| = 0 := by
    have : (((6 * q.1 + 1) ^ 2 + 3 * (2 * q.2 + 1) ^ 2 - 14 * |n77_ak7_ND q| : ℤ) : ℝ) = 0 := by
      push_cast; exact h
    exact_mod_cast this
  simp only [n77_ak7_ND] at hz
  have e1 : (6 * q.1 + 1) ^ 2 + 3 * (2 * q.2 + 1) ^ 2 =
      36 * q.1 ^ 2 + 12 * q.1 + 12 * q.2 ^ 2 + 12 * q.2 + 4 := by ring
  rw [e1] at hz
  generalize q.1 ^ 2 = Y at hz
  generalize q.2 ^ 2 = M at hz
  rcases abs_cases (18 * Y + 6 * q.1 - 6 * M - 6 * q.2 - 1) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rw [h1] at hz <;> omega

/-! ### The values of `T` -/

lemma n77_ak7_T_real_pos (k : ℕ) :
    (N75.n75_q_T (24 * k + 1) : ℝ) = ((coeff k (sigmaQ (X : ℚ⟦X⟧)) : ℚ) : ℝ) := by
  rw [N75.n75_q_T, if_pos (by omega), if_pos (by omega),
    show ((24 * (k : ℤ) + 1 - 1) / 24).toNat = k by omega]

lemma n77_ak7_T_real_neg {k : ℕ} (hk : 0 < k) :
    (N75.n75_q_T (1 - 24 * k) : ℝ) = ((coeff k (sigmaStar (X : ℚ⟦X⟧)) : ℚ) : ℝ) := by
  rw [N75.n75_q_T, if_pos (by omega), if_neg (by omega),
    show ((1 - (1 - 24 * (k : ℤ))) / 24).toNat = k by omega]

lemma n77_ak7_T_zero {n : ℤ} (hn : n % 24 ≠ 1) : (N75.n75_q_T n : ℝ) = 0 := by
  rw [N75.n75_q_T, if_neg hn, Rat.cast_zero]

lemma n77_ak7_coeff_sigmaStar_odd {j : ℕ} (hj : j % 2 = 1) :
    coeff (2 * j) (sigmaStar (X ^ 4) : ℚ⟦X⟧) = 0 := by
  have e : (X : ℚ⟦X⟧) ^ 4 = ex2 (ex2 X) := by simp; ring
  have e2 : (X : ℚ⟦X⟧) ∣ ex2 X := by simp
  rw [e, ← n77_ak2_ex2_sigmaStar _ e2, ← n77_ak2_ex2_sigmaStar _ dvd_rfl, ex2, coeff_expand,
    if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left _ two_pos, coeff_expand, if_neg (by omega)]

lemma n77_ak7_N0_mod (q : ℤ × ℤ) : n77_ak7_N0 q % 24 = 1 := by
  have h := n77_ak7_N0_E q
  have he := n77_ak7_E_even q.1
  simp only [coneE2] at h
  have : q.2 * (4 * q.2 + 0) = 4 * q.2 ^ 2 := by ring
  rw [this] at h
  generalize q.1 * (3 * q.1 + 1) = P at h he
  generalize q.2 ^ 2 = M at h
  omega

lemma n77_ak7_ND_mod (ν n : ℤ) : n77_ak7_ND (ν, 2 * n) % 12 = 11 := by
  have h := n77_ak7_ND_E ν n
  have he := n77_ak7_E_even ν
  simp only [coneE2] at h
  have : n * (4 * n + 2) = 4 * n ^ 2 + 2 * n := by ring
  rw [this] at h
  generalize ν * (3 * ν + 1) = P at h he
  generalize n ^ 2 = M at h
  omega

lemma n77_ak7_odd_ne {x y y' : ℤ} (h : |8 * x + 2 * y| ≤ |6 * y' + 1|)
    (h' : ¬ |8 * x + 2 * y| < |6 * y' + 1|) : False := by
  rcases abs_cases (8 * x + 2 * y) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases abs_cases (6 * y' + 1) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] at h h' <;> omega

/-! ### The cone sums -/

/-- The cone sums of `φ₀` over the points of positive norm `n` of the lattice `Λ₀` are `T(n)`. -/
theorem n77_ak7_C0 (n : ℤ) :
    HasSum (fun q : ℤ × ℤ ↦ if n77_ak7_N0 q = n ∧ (|8 * q.2| < |6 * q.1 + 1| ∧
        0 < n77_ak7_N0 q) then n77_ak7_phi0 q else 0)
      (if 0 < n then (N75.n75_q_T n : ℝ) else 0) := by
  by_cases hn : 0 < n
  swap
  · rw [if_neg hn]
    convert hasSum_zero with q
    rw [if_neg]; rintro ⟨h1, -, h2⟩; omega
  rw [if_pos hn]
  by_cases h24 : n % 24 = 1
  swap
  · rw [n77_ak7_T_zero h24]
    convert hasSum_zero with q
    rw [if_neg]; rintro ⟨h1, -, -⟩
    have := n77_ak7_N0_mod q
    omega
  set k := ((n - 1) / 24).toNat
  have hk : n = 24 * (k : ℤ) + 1 := by omega
  have hT : (N75.n75_q_T n : ℝ) = ((coeff k (sigmaQ (X : ℚ⟦X⟧)) : ℚ) : ℝ) := by
    rw [hk, n77_ak7_T_real_pos]
  rw [hT]
  have R := n77_ak2_coeff_Nminus2 (Or.inl rfl) (2 * k)
  rw [n77_ak2_N0, n77_ak2_coeff_sigmaQ] at R
  have R' := (R.map (Rat.castHom ℝ) Rat.continuous_coe_real).mul_left ((-1 : ℝ) ^ k)
  convert R' using 1
  · funext q
    obtain ⟨ν, m⟩ := q
    simp only [Function.comp_apply, Rat.coe_castHom]
    have hNE := n77_ak7_N0_E (ν, m)
    by_cases hc : |8 * m| < |6 * ν + 1|
    · have hw : n77_ak2_w 0 (ν, m) = (((ν + m).negOnePow : ℤ) : ℚ) := by
        unfold n77_ak2_w; simp only [add_zero]; rw [if_pos hc.le, if_pos hc, one_mul]
      rw [hw]
      have hsq := sq_lt_sq.2 hc
      have hpos : 0 < n77_ak7_N0 (ν, m) := by
        simp only [n77_ak7_N0]; nlinarith
      by_cases hN : n77_ak7_N0 (ν, m) = n
      · rw [if_pos ⟨hN, hc, hpos⟩, if_pos (by dsimp only at hNE ⊢; omega)]
        have hE : ν * (3 * ν + 1) - 4 * m ^ 2 = 2 * (k : ℤ) := by
          simp only [coneE2] at hNE; linarith
        rw [n77_ak7_negOnePow, n77_ak7_phi0, n77_ak7_sign0 hE, n77_ak7_par_nat]
      · rw [if_neg (fun h ↦ hN h.1), if_neg (by dsimp only at hNE ⊢; omega)]
        simp
    · rw [if_neg (fun h ↦ hc h.2.1)]
      have hw : n77_ak2_w 0 (ν, m) = 0 := by
        unfold n77_ak2_w
        rw [if_neg]
        intro h
        exact n77_ak7_odd_ne (x := m) (y := 0) (y' := ν) (by simpa using h) (by simpa using hc)
      simp [hw]
  · rw [Rat.coe_castHom]; push_cast
    rw [← mul_assoc, ← mul_pow]; norm_num

/-- The split of the second coordinate of `D` by the residue of `2j + 1` mod `4`. -/
def n77_ak7_eS : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun p ↦ (p.1, 2 * p.2)) (fun p ↦ (p.1, -2 * p.2 - 1))

lemma n77_ak7_eS_bij : Function.Bijective n77_ak7_eS := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;>
      simp only [n77_ak7_eS, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · rw [h.1, show b = d by omega]
    · omega
    · omega
    · rw [h.1, show b = d by omega]
  · rintro ⟨a, b⟩
    rcases Int.emod_two_eq_zero_or_one b with h | h
    · refine ⟨Sum.inl (a, b / 2), ?_⟩
      simp only [n77_ak7_eS, Sum.elim_inl, Prod.mk.injEq, true_and]; omega
    · refine ⟨Sum.inr (a, -(b + 1) / 2), ?_⟩
      simp only [n77_ak7_eS, Sum.elim_inr, Prod.mk.injEq, true_and]; omega

/-- The cone sums of `χ` over the points of positive norm `N` of `D` are `2T(−N)`. -/
theorem n77_ak7_CD (N : ℤ) :
    HasSum (fun q : ℤ × ℤ ↦ if n77_ak7_ND q = N ∧ (|2 * (2 * q.2 + 1)| < |6 * q.1 + 1| ∧
        0 < n77_ak7_ND q) then n77_ak7_chi q.1 else 0)
      (if 0 < N then 2 * (N75.n75_q_T (-N) : ℝ) else 0) := by
  set G : ℤ × ℤ → ℝ := fun q ↦ if n77_ak7_ND q = N ∧ (|2 * (2 * q.2 + 1)| < |6 * q.1 + 1| ∧
    0 < n77_ak7_ND q) then n77_ak7_chi q.1 else 0 with hG
  set H : ℤ × ℤ → ℝ := fun p ↦ G (p.1, 2 * p.2)
  have hsym : ∀ p : ℤ × ℤ, G (p.1, -2 * p.2 - 1) = H p := fun p ↦ by
    have h1 : n77_ak7_ND (p.1, -2 * p.2 - 1) = n77_ak7_ND (p.1, 2 * p.2) := by
      simp only [n77_ak7_ND]; ring
    have h2 : |2 * (2 * (-2 * p.2 - 1) + 1)| = |2 * (2 * (2 * p.2) + 1)| := by
      rw [show 2 * (2 * (-2 * p.2 - 1) + 1) = -(2 * (2 * (2 * p.2) + 1)) by ring, abs_neg]
    simp only [H, hG, h1, h2]
  suffices hH : HasSum H (if 0 < N then (N75.n75_q_T (-N) : ℝ) else 0) by
    have h2 := HasSum.sum (f := Sum.elim H H) hH hH
    have h3 : HasSum (G ∘ n77_ak7_eS) _ := h2.congr_fun fun x ↦ by
      rcases x with p | p
      · rfl
      · exact hsym p
    have h4 := ((Equiv.ofBijective _ n77_ak7_eS_bij).hasSum_iff).1 h3
    convert h4 using 1
    split_ifs <;> ring
  by_cases hn : 0 < N
  swap
  · rw [if_neg hn]
    convert hasSum_zero with p
    simp only [H, hG]
    rw [if_neg]; rintro ⟨h1, -, h2⟩; omega
  rw [if_pos hn]
  by_cases h12 : N % 12 = 11
  swap
  · rw [n77_ak7_T_zero (by omega)]
    convert hasSum_zero with p
    simp only [H, hG]
    rw [if_neg]; rintro ⟨h1, -, -⟩
    have := n77_ak7_ND_mod p.1 p.2
    omega
  set j := ((N + 1) / 12).toNat
  have hj : N = 12 * (j : ℤ) - 1 := by omega
  have R := n77_ak2_coeff_Nminus2 (Or.inr rfl) (2 * j)
  rw [n77_ak2_N2] at R
  have R' := (R.map (Rat.castHom ℝ) Rat.continuous_coe_real).mul_left ((-1 : ℝ) ^ j)
  have hval : (-1 : ℝ) ^ j * ((coeff (2 * j) (sigmaStar (X ^ 4) : ℚ⟦X⟧) : ℚ) : ℝ) =
      (N75.n75_q_T (-N) : ℝ) := by
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | hodd
    · have hi' : j = 2 * i := by omega
      rw [hi', show 2 * (2 * i) = 4 * i by ring, n77_ak2_coeff_sigmaStar, pow_mul]
      have hi0 : 0 < i := by omega
      rw [show -N = 1 - 24 * (i : ℤ) by omega, n77_ak7_T_real_neg hi0]; norm_num
    · rw [n77_ak7_coeff_sigmaStar_odd (Nat.odd_iff.1 hodd), n77_ak7_T_zero]
      · simp
      · have := Nat.odd_iff.1 hodd; omega
  rw [← hval]
  refine R'.congr_fun fun p ↦ ?_
  obtain ⟨ν, n⟩ := p
  simp only [Function.comp_apply, Rat.coe_castHom, H, hG]
  have hNE := n77_ak7_ND_E ν n
  have hB : 2 * (2 * (2 * n) + 1) = 8 * n + 2 := by ring
  rw [hB]
  by_cases hc : |8 * n + 2| < |6 * ν + 1|
  · have hw : n77_ak2_w 2 (ν, n) = (((ν + n).negOnePow : ℤ) : ℚ) := by
      unfold n77_ak2_w; rw [if_pos hc.le, if_pos hc, one_mul]
    rw [hw]
    have hsq := sq_lt_sq.2 hc
    have hpos : 0 < n77_ak7_ND (ν, 2 * n) := by
      simp only [n77_ak7_ND]; nlinarith
    by_cases hN : n77_ak7_ND (ν, 2 * n) = N
    · rw [if_pos (show (coneE2 2 ν n).toNat = 2 * j by omega),
        if_pos (show _ ∧ _ ∧ _ from ⟨hN, hc, hpos⟩)]
      have hE : ν * (3 * ν + 1) - n * (4 * n + 2) = 2 * (j : ℤ) := by
        simp only [coneE2] at hNE; linarith
      rw [n77_ak7_negOnePow, n77_ak7_signD hE, n77_ak7_par_nat]
    · rw [if_neg (show ¬ (coneE2 2 ν n).toNat = 2 * j by omega),
        if_neg (show ¬ (_ ∧ _ ∧ _) from fun h ↦ hN h.1)]
      simp
  · rw [if_neg (fun h ↦ hc h.2.1)]
    have hw : n77_ak2_w 2 (ν, n) = 0 := by
      unfold n77_ak2_w
      rw [if_neg]
      intro h
      exact n77_ak7_odd_ne (x := n) (y := 1) (y' := ν) (by simpa using h) (by simpa using hc)
    simp [hw]

end MockTheta.N77
