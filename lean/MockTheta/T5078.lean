module

public import MockTheta.V76T72e
public import MockTheta.V76T72aC
public import Mathlib.Analysis.Normed.Group.Tannery
public import QSeries.Analytic.Recurrence
import Mathlib.Tactic

/-!
# Theorem 76 (a)–(c) of v78 over `ℂ`: the solutions of the image of the functional equation of `F`

For `0 < |Q| < 1` and `i ∈ ℤ`:

* `ν_i = Σ_{j≥0} (−1)ʲQ^{j²+ij}/(Q;Q)_j` (`V76C.cnu`), `Υ_i = Σ_j (−1)ʲQ^{j²+ij}β_{j+i−1}/(Q;Q)_j`
  (`V76C.cUps`), `Ψ_i = Σ_j (−1)ʲQ^{j²+ij}α_{j+i−1}/(Q;Q)_j` (`cPsi`), with
  `α_n = Σ_{m=0}^{n} (−1)^mQ^{−m(m+1)/2}`, `α₋₁ = 0`, `α_{−n−2} = α_n` (`calpha`);
* `L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}`, `σ_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞`;
* (R): `G_{i+2} + Q^{i+1}G_{i+1} + QⁱG_i = 1`, `z_i = −Qⁱ`.

Contents:

* `L(ν) = L(Υ) = 0` and `L(Ψ) = σ` on all of `ℤ` (one computation for all weights `w` with
  `w_n − w_{n−1} = c·εⁿQ^{−n(n+1)/2}`, `t5_L`, from Euler's `Σ (−1)ʲQ^{j(j−1)/2}εʲ/(Q;Q)_j =
  (ε;Q)∞`);
* the limits of Lemma P38 (ii) over `ℂ` (`ν_I → 1`, `Q^{I(I−1)/2}Υ_I → (Q;Q)∞`,
  `(−1)^{I−1}Q^{I(I−1)/2}Ψ_I → (−Q;Q)∞`, by Tannery's theorem) and from them the Casoratian
  `ν_iΥ_{i+1} − ν_{i+1}Υ_i = (Q;Q)∞Q^{−i(i+1)/2}`;
* **Theorem 76 (a)** (`theorem76_a`), **(b)** (`theorem76_b`: every solution of (R) is bounded at
  `i → +∞` because the coefficients of (R) are summable, then v78's induction), **(c)**
  (`theorem76_c`: v78's proof, the recurrence of `z_{−I}G_{−I}` and the limits above), and the
  first statement of **(d)** (`theorem76_d_first`).

Not formalised: the second statement of (d), `(G₀, G₋₁) = X_a·U₊ + Y·U₋` in the frame of v72
(it needs the frame `U_±`, `𝒮`, and the Casoratians `ν₀Ψ₁ − ν₁Ψ₀`, `Υ₀Ψ₁ − Υ₁Ψ₀` over `ℂ`).
-/

@[expose] public section

open Finset Filter Topology
open QSeries.Analytic QSeries.Identities

namespace MockTheta.T5

/-! ### The weights `α`, `β` and the series `N_i[w]` -/

section Series

variable {q ε : ℂ}

lemma t5_two {a b : ℤ} (h : a * 2 = b * 2) : a = b := by omega

/-- `w_n = Σ_{m=0}^{n} ε^mq^{−m(m+1)/2}` for `n ≥ −1` and `w_{−n−2} = −ε·w_n`: `β_n` for `ε = 1`,
`α_n` for `ε = −1`. -/
noncomputable def t5_w (q ε : ℂ) (n : ℤ) : ℂ :=
  if -1 ≤ n then ∑ m ∈ range (n + 1).toNat, ε ^ m * q ^ (-zTri m)
  else -ε * ∑ m ∈ range (-n - 1).toNat, ε ^ m * q ^ (-zTri m)

/-- `α_n = Σ_{m=0}^{n} (−1)^mq^{−m(m+1)/2}` for `n ≥ −1` (`α₋₁ = 0`), `α_{−n−2} = α_n`. -/
noncomputable def calpha (q : ℂ) (n : ℤ) : ℂ := t5_w q (-1) n

lemma cbeta_eq (q : ℂ) : V76C.cbeta q = t5_w q 1 := by
  funext n; simp [V76C.cbeta, t5_w]

lemma t5_inv (hε : ε ^ 2 = 1) : ε⁻¹ = ε :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, hε])

lemma t5_zpow_neg (hε : ε ^ 2 = 1) (k : ℕ) : ε ^ (-(k : ℤ)) = ε ^ k := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, t5_inv hε]

/-- `w_n − w_{n−1} = εⁿq^{−n(n+1)/2}` for every `n ∈ ℤ`. -/
lemma t5_w_sub (hε : ε ^ 2 = 1) (n : ℤ) :
    t5_w q ε n - t5_w q ε (n - 1) = ε ^ n * q ^ (-zTri n) := by
  rcases le_or_gt 0 n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    simp only [t5_w, show (-1 : ℤ) ≤ m by omega, show (-1 : ℤ) ≤ m - 1 by omega, ↓reduceIte,
      show ((m : ℤ) + 1).toNat = m + 1 by omega, show ((m : ℤ) - 1 + 1).toNat = m by omega,
      sum_range_succ, zpow_natCast]
    ring
  · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | h'
    · have := t5_zpow_neg hε 1
      simp only [Nat.cast_one] at this
      simp [t5_w, this, zTri]
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = -(N : ℤ) - 2 := ⟨(-n - 2).toNat, by omega⟩
      simp only [t5_w, show ¬((-1 : ℤ) ≤ -(N : ℤ) - 2) by omega,
        show ¬((-1 : ℤ) ≤ -(N : ℤ) - 2 - 1) by omega, ↓reduceIte,
        show (-(-(N : ℤ) - 2) - 1).toNat = N + 1 by omega,
        show (-(-(N : ℤ) - 2 - 1) - 1).toNat = N + 1 + 1 by omega, sum_range_succ]
      have e1 : zTri (-(N : ℤ) - 2) = zTri ((N + 1 : ℕ) : ℤ) := by
        rw [show -(N : ℤ) - 2 = -((N + 1 : ℕ) : ℤ) - 1 by push_cast; ring, zTri_neg_sub_one]
      have e2 : ε ^ (-(N : ℤ) - 2) = ε ^ (N + 2) := by
        rw [show -(N : ℤ) - 2 = -((N + 2 : ℕ) : ℤ) by push_cast; ring, t5_zpow_neg hε]
      rw [e1, e2]
      ring

lemma t5_norm_w (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hε : ‖ε‖ = 1) (n : ℤ) :
    ‖t5_w q ε n‖ ≤ (n.natAbs + 1) * ‖q‖ ^ (-zTri n) := by
  have hr := norm_pos_iff.mpr hq0
  have key : ∀ m : ℕ, zTri m ≤ zTri n → ‖ε ^ m * q ^ (-zTri m)‖ ≤ ‖q‖ ^ (-zTri n) :=
    fun m hm ↦ by
      rw [norm_mul, norm_pow, hε, one_pow, one_mul, norm_zpow]
      exact zpow_le_zpow_right_of_le_one₀ hr hq.le (by omega)
  have h2 := zTri_mul_two n
  unfold t5_w
  split_ifs with h
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun m hm ↦ key m ?_).trans ?_)
    · rw [mem_range] at hm
      have h1 := zTri_mul_two (m : ℤ)
      have : (m : ℤ) ≤ n := by omega
      nlinarith
    · rw [card_range, nsmul_eq_mul]
      gcongr
      exact_mod_cast (show (n + 1).toNat ≤ n.natAbs + 1 by omega)
  · rw [norm_mul, norm_neg, hε, one_mul]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun m hm ↦ key m ?_).trans ?_)
    · rw [mem_range] at hm
      have h1 := zTri_mul_two (m : ℤ)
      have : (m : ℤ) ≤ -n - 2 := by omega
      nlinarith
    · rw [card_range, nsmul_eq_mul]
      gcongr
      exact_mod_cast (show (-n - 1).toNat ≤ n.natAbs + 1 by omega)

/-- The terms `(−1)ʲq^{j²+ij}w_{j+i−1}/(q;q)_j` of `N_i[w]`. -/
noncomputable def t5_t (q : ℂ) (w : ℤ → ℂ) (i : ℤ) (j : ℕ) : ℂ :=
  (-1) ^ j * q ^ ((j : ℤ) ^ 2 + i * j) * w (j + i - 1) / qPochhammer q q j

/-- `N_i[w] = Σ_{j≥0} (−1)ʲq^{j²+ij}w_{j+i−1}/(q;q)_j`. -/
noncomputable def t5_N (q : ℂ) (w : ℤ → ℂ) (i : ℤ) : ℂ := ∑' j, t5_t q w i j

/-- `Ψ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}α_{j+i−1}/(q;q)_j` for `i ∈ ℤ`. -/
noncomputable def cPsi (q : ℂ) (i : ℤ) : ℂ := t5_N q (calpha q) i

lemma cUps_eq (q : ℂ) (i : ℤ) : V76C.cUps q i = t5_N q (t5_w q 1) i := by
  rw [← cbeta_eq]; rfl

lemma cnu_eq (q : ℂ) (i : ℤ) : V76C.cnu q i = t5_N q (fun _ ↦ 1) i :=
  tsum_congr fun j ↦ by rw [t5_t, mul_one]

lemma t5_summable (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : ℤ → ℂ}
    (hw : ∀ n, ‖w n‖ ≤ (n.natAbs + 1) * ‖q‖ ^ (-zTri n)) (i : ℤ) : Summable (t5_t q w i) := by
  set r := ‖q‖
  have hr : 0 < r := norm_pos_iff.mpr hq0
  set P := qPochhammerInf r r
  have hP : 0 < P := qPochhammerInf_norm_pos hq
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦
    ((j : ℝ) ^ 1 * r ^ j + (i.natAbs + 2) * r ^ j) * r ^ (-zChoose2 i) / P) ?_ fun j ↦ ?_
  · exact (((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hr.le])).add
      ((summable_geometric_of_lt_one hr.le hq).mul_left _)).mul_right _).div_const _
  · rw [t5_t, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_zpow]
    have h1 := hw ((j : ℤ) + i - 1)
    have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq j
    have e : r ^ ((j : ℤ) ^ 2 + i * j) * r ^ (-zTri ((j : ℤ) + i - 1)) =
        r ^ zTri (j : ℤ) * r ^ (-zChoose2 i) := by
      rw [← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne']
      congr 1
      have := zTri_mul_two ((j : ℤ) + i - 1)
      have := zTri_mul_two (j : ℤ)
      have := zChoose2_mul_two i
      apply t5_two
      linarith
    have e2 : r ^ zTri (j : ℤ) ≤ r ^ j := by
      rw [← zpow_natCast]
      refine zpow_le_zpow_right_of_le_one₀ hr hq.le ?_
      have := zTri_mul_two (j : ℤ)
      nlinarith
    have e3 : ((((j : ℤ) + i - 1).natAbs : ℕ) : ℝ) + 1 ≤ (j : ℝ) + (i.natAbs + 2) := by
      exact_mod_cast (show ((j : ℤ) + i - 1).natAbs + 1 ≤ j + (i.natAbs + 2) by omega)
    have hz : 0 ≤ r ^ (-zChoose2 i) := by positivity
    calc r ^ ((j : ℤ) ^ 2 + i * j) * ‖w ((j : ℤ) + i - 1)‖ / ‖qPochhammer q q j‖
        ≤ r ^ ((j : ℤ) ^ 2 + i * j) * (((((j : ℤ) + i - 1).natAbs : ℕ) + 1) *
            r ^ (-zTri ((j : ℤ) + i - 1))) / P := by gcongr
      _ = ((((j : ℤ) + i - 1).natAbs : ℕ) + 1) * (r ^ zTri (j : ℤ) * r ^ (-zChoose2 i)) / P := by
          rw [← e]; ring
      _ ≤ ((j : ℝ) + (i.natAbs + 2)) * (r ^ j * r ^ (-zChoose2 i)) / P := by gcongr
      _ = _ := by ring

/-- `L(N[w])_i = −c·εⁱq^{−i(i+1)/2}(ε;q)∞` when `w_n − w_{n−1} = c·εⁿq^{−n(n+1)/2}`. -/
lemma t5_L (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : ℤ → ℂ} {c : ℂ} (hε : ε ≠ 0)
    (hs : ∀ i, Summable (t5_t q w i))
    (hw : ∀ n, w n - w (n - 1) = c * ε ^ n * q ^ (-zTri n)) (i : ℤ) :
    t5_N q w i - t5_N q w (i + 1) + q ^ (i + 1) * t5_N q w (i + 2) =
      -(c * ε ^ i * q ^ (-zTri i) * qPochhammerInf ε q) := by
  have hA : HasSum (fun j : ℕ ↦ (-1) ^ j * q ^ ((j : ℤ) ^ 2 + i * j) * (1 - q ^ j) *
      w (j + i) / qPochhammer q q j) (-(q ^ (i + 1) * t5_N q w (i + 2))) := by
    rw [← hasSum_nat_add_iff' 1, t5_N]
    simp only [range_one, sum_singleton, CharP.cast_eq_zero, pow_zero, sub_self, mul_zero,
      zero_mul, zero_div, sub_zero]
    convert ((hs (i + 2)).hasSum.mul_left (q ^ (i + 1))).neg using 1
    funext m
    have h0 := qPochhammer_self_ne_zero hq m
    have h1 := qPochhammer_self_ne_zero hq (m + 1)
    have hP : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q * q ^ m) := by
      simp only [qPochhammer, prod_range_succ]
    rw [hP] at h1 ⊢
    have h2 : 1 - q * q ^ m ≠ 0 := right_ne_zero_of_mul h1
    have e1 : q ^ ((((m + 1 : ℕ) : ℤ)) ^ 2 + i * ((m + 1 : ℕ) : ℤ)) =
        q ^ (i + 1) * q ^ ((m : ℤ) ^ 2 + (i + 2) * m) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    have e2 : w (((m + 1 : ℕ) : ℤ) + i) = w ((m : ℤ) + (i + 2) - 1) := by
      congr 1; push_cast; ring
    rw [t5_t, e1, e2, pow_succ' q m, pow_succ]
    field_simp
  have hB : HasSum (fun j ↦ -(c * ε ^ i * q ^ (-zTri i)) * (eulerCoeff q j * ε ^ j))
      (-(c * ε ^ i * q ^ (-zTri i)) * qPochhammerInf ε q) :=
    (hasSum_qPochhammerInf_euler hq0 hq ε).mul_left _
  have h := ((hs i).hasSum.sub (hs (i + 1)).hasSum).unique ((hA.add hB).congr_fun fun j ↦ ?_)
  · simp only [t5_N] at h ⊢
    linear_combination h
  · have h0 := qPochhammer_self_ne_zero hq j
    have hb := hw ((j : ℤ) + i)
    rw [show (j : ℤ) + i - 1 = j + i - 1 by ring] at hb
    have e1 : q ^ ((j : ℤ) ^ 2 + (i + 1) * j) = q ^ ((j : ℤ) ^ 2 + i * j) * q ^ j := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; ring
    have e2 : q ^ ((j : ℤ) ^ 2 + i * j) * q ^ (-zTri ((j : ℤ) + i)) =
        q ^ (j.choose 2) * q ^ (-zTri i) := by
      rw [← zpow_natCast, ← zChoose2_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      have := zTri_mul_two ((j : ℤ) + i)
      have := zChoose2_mul_two (j : ℤ)
      have := zTri_mul_two i
      apply t5_two
      linarith
    have e3 : ε ^ ((j : ℤ) + i) = ε ^ j * ε ^ i := by rw [zpow_add₀ hε, zpow_natCast]
    rw [e3] at hb
    have e4 : w ((j : ℤ) + (i + 1) - 1) = w ((j : ℤ) + i) := by congr 1; ring
    simp only [t5_t, eulerCoeff]
    rw [e1, e4]
    linear_combination (-(-1) ^ j * q ^ ((j : ℤ) ^ 2 + i * j) / qPochhammer q q j) * hb +
      (-(c * ε ^ i * ε ^ j * (-1) ^ j) / qPochhammer q q j) * e2

end Series

/-! ### The recurrences on `ℤ` (Theorem 72 (b) of v76, Lemma P38 (i) of v73, over `ℂ`) -/

section Rec3

variable {q : ℂ}

lemma t5_zTri_nonneg (n : ℤ) : 0 ≤ zTri n := by
  have h := zTri_mul_two n
  rcases le_or_gt 0 n with h0 | h0
  · nlinarith [mul_nonneg h0 (show (0 : ℤ) ≤ n + 1 by omega)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h0.le (show n + 1 ≤ 0 by omega)]

lemma t5_one_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ) :
    (1 : ℝ) ≤ (n.natAbs + 1) * ‖q‖ ^ (-zTri n) := by
  have h1 : (1 : ℝ) ≤ ‖q‖ ^ (-zTri n) := by
    refine one_le_zpow_of_nonpos₀ (norm_pos_iff.mpr hq0) hq.le ?_
    linarith [t5_zTri_nonneg n]
  nlinarith [(show (0 : ℝ) ≤ n.natAbs by positivity)]

lemma t5_hs_nu (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) : Summable (t5_t q (fun _ ↦ 1) i) :=
  t5_summable hq0 hq (fun n ↦ by rw [norm_one]; exact t5_one_le hq0 hq n) i

lemma t5_hs_w (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ε : ℂ} (hε : ‖ε‖ = 1) (i : ℤ) :
    Summable (t5_t q (t5_w q ε) i) :=
  t5_summable hq0 hq (t5_norm_w hq0 hq hε) i

/-- `L(ν) = 0` on `ℤ`. -/
theorem L_cnu (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    V76C.cnu q i - V76C.cnu q (i + 1) + q ^ (i + 1) * V76C.cnu q (i + 2) = 0 := by
  have h := t5_L (ε := 1) (c := 0) hq0 hq one_ne_zero (t5_hs_nu hq0 hq) (fun _ ↦ by ring) i
  simp only [cnu_eq]
  linear_combination h

/-- `L(Υ) = 0` on `ℤ`. -/
theorem L_cUps (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    V76C.cUps q i - V76C.cUps q (i + 1) + q ^ (i + 1) * V76C.cUps q (i + 2) = 0 := by
  have h := t5_L (ε := 1) (c := 1) hq0 hq one_ne_zero (t5_hs_w hq0 hq norm_one)
    (fun n ↦ by rw [t5_w_sub (by norm_num)]; ring) i
  rw [qPochhammerInf_one hq] at h
  simp only [cUps_eq]
  linear_combination h

/-- `L(Ψ) = σ` on `ℤ`: `Ψ_i − Ψ_{i+1} + q^{i+1}Ψ_{i+2} = −2(−1)ⁱq^{−i(i+1)/2}(−q;q)∞`. -/
theorem L_cPsi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    cPsi q i - cPsi q (i + 1) + q ^ (i + 1) * cPsi q (i + 2) =
      -2 * (-1) ^ i * q ^ (-zTri i) * qPochhammerInf (-q) q := by
  have h := t5_L (ε := -1) (c := 1) hq0 hq (by norm_num)
    (t5_hs_w hq0 hq (by rw [norm_neg, norm_one]))
    (fun n ↦ by rw [t5_w_sub (by norm_num)]; ring) i
  rw [qPochhammerInf_eq_one_sub_mul (-1) hq, neg_one_mul] at h
  have hc : calpha q = t5_w q (-1) := rfl
  simp only [cPsi, hc]
  linear_combination h

end Rec3

/-! ### Lemma P38 (ii), (iii) over `ℂ`: the limits and the Casoratian of `ν`, `Υ` -/

section Cas

variable {q : ℂ}

lemma t5_tendsto_nu (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (fun I : ℕ ↦ V76C.cnu q I) atTop (𝓝 1) := by
  set r := ‖q‖
  have hr : 0 < r := norm_pos_iff.mpr hq0
  have hP := qPochhammerInf_norm_pos hq
  have hb : ∀ (I j : ℕ), ‖(-1) ^ j * q ^ ((j : ℤ) ^ 2 + (I : ℤ) * j) / qPochhammer q q j‖ ≤
      r ^ ((j : ℤ) ^ 2 + (I : ℤ) * j) / qPochhammerInf r r := fun I j ↦ by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
    gcongr
    exact qPochhammerInf_norm_le_norm_qPochhammer hq j
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (I : ℕ) (j : ℕ) ↦ (-1) ^ j * q ^ ((j : ℤ) ^ 2 + (I : ℤ) * j) / qPochhammer q q j)
    (g := fun j ↦ if j = 0 then 1 else 0) (bound := fun j ↦ r ^ j / qPochhammerInf r r)
    ((summable_geometric_of_lt_one hr.le hq).div_const _) (fun j ↦ ?_)
    (Eventually.of_forall fun I j ↦ (hb I j).trans ?_)
  · simpa [V76C.cnu, tsum_ite_eq] using h
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [qPochhammer]
    · simp only [hj, ite_false]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun I : ℕ ↦ r ^ I / qPochhammerInf r r) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hq).div_const
          (qPochhammerInf r r)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ (hb I j).trans ?_) h0
      gcongr
      rw [← zpow_natCast]
      refine zpow_le_zpow_right_of_le_one₀ hr hq.le ?_
      have : (1 : ℤ) ≤ j := by omega
      nlinarith
  · gcongr
    rw [← zpow_natCast]
    refine zpow_le_zpow_right_of_le_one₀ hr hq.le ?_
    nlinarith [(show (0 : ℤ) ≤ I by positivity), (show (0 : ℤ) ≤ j by positivity)]

/-- `b_n = εⁿq^{n(n+1)/2}w_n`: `q^{n(n+1)/2}β_n` for `ε = 1`, `(−1)ⁿq^{n(n+1)/2}α_n` for
`ε = −1`. -/
noncomputable def t5_b (q ε : ℂ) (n : ℕ) : ℂ := ε ^ n * q ^ zTri (n : ℤ) * t5_w q ε n

lemma t5_b_succ (hq0 : q ≠ 0) {ε : ℂ} (hε : ε ^ 2 = 1) (n : ℕ) :
    t5_b q ε (n + 1) = 1 + ε * q ^ (n + 1) * t5_b q ε n := by
  have h := t5_w_sub (q := q) hε ((n + 1 : ℕ) : ℤ)
  rw [zpow_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at h
  have e : q ^ zTri ((n + 1 : ℕ) : ℤ) = q ^ zTri (n : ℤ) * q ^ (n + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0]
    congr 1
    have := zTri_mul_two ((n + 1 : ℕ) : ℤ)
    have := zTri_mul_two (n : ℤ)
    apply t5_two
    push_cast at *
    linarith
  have e2 : q ^ zTri ((n + 1 : ℕ) : ℤ) * q ^ (-zTri ((n + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have e3 : ε ^ (n + 1) * ε ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, hε, one_pow]
  have hs : ε ^ (n + 1) = ε ^ n * ε := pow_succ ε n
  simp only [t5_b]
  rw [show t5_w q ε ((n + 1 : ℕ) : ℤ) = t5_w q ε n + ε ^ (n + 1) *
    q ^ (-zTri ((n + 1 : ℕ) : ℤ)) by linear_combination h]
  linear_combination (ε ^ (n + 1) * t5_w q ε n) * e + ε ^ (n + 1) * ε ^ (n + 1) * e2 + e3 +
    (t5_w q ε n * q ^ zTri (n : ℤ) * q ^ (n + 1)) * hs

lemma t5_b_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ε : ℂ} (hε : ε ^ 2 = 1) (hεn : ‖ε‖ = 1) (n : ℕ) :
    ‖t5_b q ε n‖ ≤ 1 / (1 - ‖q‖) := by
  have h1 : 0 < 1 - ‖q‖ := by linarith
  induction n with
  | zero =>
    have : t5_b q ε 0 = 1 := by simp [t5_b, t5_w, zTri]
    rw [this, norm_one, le_div_iff₀ h1]
    linarith [norm_nonneg q]
  | succ n ih =>
    rw [t5_b_succ hq0 hε]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, hεn, one_mul, norm_pow]
    have : ‖q‖ ^ (n + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    calc 1 + ‖q‖ ^ (n + 1) * ‖t5_b q ε n‖ ≤ 1 + ‖q‖ * (1 / (1 - ‖q‖)) := by gcongr
      _ = 1 / (1 - ‖q‖) := by field_simp; ring

lemma t5_tendsto_b (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ε : ℂ} (hε : ε ^ 2 = 1) (hεn : ‖ε‖ = 1) :
    Tendsto (t5_b q ε) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * (1 / (1 - ‖q‖))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const (1 / (1 - ‖q‖))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
  rw [t5_b_succ hq0 hε, add_sub_cancel_left, norm_mul, norm_mul, hεn, one_mul, norm_pow]
  gcongr
  exact t5_b_le hq0 hq hε hεn n

/-- `εᴵq^{I(I+1)/2}N_{I+1}[w] → (εq;q)∞` (Lemma P38 (ii) for `Υ` and `Ψ`). -/
lemma t5_tendsto_N (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ε : ℂ} (hε : ε ^ 2 = 1) (hεn : ‖ε‖ = 1) :
    Tendsto (fun I : ℕ ↦ ε ^ I * q ^ zChoose2 ((I : ℤ) + 1) * t5_N q (t5_w q ε) ((I : ℤ) + 1))
      atTop (𝓝 (qPochhammerInf (ε * q) q)) := by
  set r := ‖q‖
  have hr : 0 < r := norm_pos_iff.mpr hq0
  have h1 : 0 < 1 - r := by linarith
  have e : ∀ I : ℕ, ε ^ I * q ^ zChoose2 ((I : ℤ) + 1) * t5_N q (t5_w q ε) ((I : ℤ) + 1) =
      ∑' j, eulerCoeff q j * (ε * q) ^ j * t5_b q ε (j + I) := fun I ↦ by
    rw [t5_N, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have ex : q ^ zChoose2 ((I : ℤ) + 1) * q ^ ((j : ℤ) ^ 2 + ((I : ℤ) + 1) * j) =
        q ^ j.choose 2 * q ^ j * q ^ zTri ((j + I : ℕ) : ℤ) := by
      rw [← zpow_natCast q (j.choose 2), ← zChoose2_natCast, ← zpow_natCast q j,
        ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      have := zTri_mul_two ((j + I : ℕ) : ℤ)
      have := zChoose2_mul_two ((I : ℤ) + 1)
      have := zChoose2_mul_two (j : ℤ)
      apply t5_two
      push_cast at *
      linarith
    have hεj : ε ^ j * ε ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul, hε, one_pow]
    have eb : t5_w q ε ((j : ℤ) + ((I : ℤ) + 1) - 1) = t5_w q ε ((j + I : ℕ) : ℤ) := by
      congr 1; push_cast; ring
    simp only [t5_t, eulerCoeff, t5_b, eb, pow_add, mul_pow]
    linear_combination (ε ^ I * t5_w q ε ((j + I : ℕ) : ℤ) * (-1) ^ j / qPochhammer q q j) * ex -
      ((-1) ^ j / qPochhammer q q j * q ^ j.choose 2 * q ^ j * q ^ zTri ((j + I : ℕ) : ℤ) *
        ε ^ I * t5_w q ε ((j + I : ℕ) : ℤ)) * hεj
  simp only [e]
  have hE := hasSum_qPochhammerInf_euler hq0 hq (ε * q)
  have hεq : ‖ε * q‖ ≤ r := by rw [norm_mul, hεn, one_mul]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (I : ℕ) (j : ℕ) ↦ eulerCoeff q j * (ε * q) ^ j * t5_b q ε (j + I))
    (g := fun j ↦ eulerCoeff q j * (ε * q) ^ j)
    (bound := fun j ↦ r ^ j / qPochhammerInf r r * (1 / (1 - r)))
    (((summable_geometric_of_lt_one hr.le hq).div_const _).mul_right _) (fun j ↦ ?_)
    (Eventually.of_forall fun I j ↦ ?_)
  · rwa [hE.tsum_eq] at h
  · have := ((t5_tendsto_b hq0 hq hε hεn).comp (tendsto_add_atTop_nat j)).const_mul
      (eulerCoeff q j * (ε * q) ^ j)
    simpa [Function.comp_def, add_comm] using this
  · rw [norm_mul]
    have hP := qPochhammerInf_norm_pos hq
    refine mul_le_mul ((norm_eulerCoeff_mul_le hq hεq j).trans ?_) (t5_b_le hq0 hq hε hεn _)
      (norm_nonneg _) (div_nonneg (pow_nonneg hr.le _) hP.le)
    gcongr
    exact mul_le_of_le_one_left (pow_nonneg hr.le _) (pow_le_one₀ hr.le hq.le)

/-- `q^{I(I+1)/2}Υ_{I+1} → (q;q)∞`. -/
lemma t5_tendsto_Ups (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (fun I : ℕ ↦ q ^ zChoose2 ((I : ℤ) + 1) * V76C.cUps q ((I : ℤ) + 1)) atTop
      (𝓝 (qPochhammerInf q q)) := by
  have h := t5_tendsto_N hq0 hq (ε := 1) (by norm_num) norm_one
  simpa [cUps_eq] using h

/-- `(−1)ᴵq^{I(I+1)/2}Ψ_{I+1} → (−q;q)∞`. -/
lemma t5_tendsto_Psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (fun I : ℕ ↦ (-1) ^ I * q ^ zChoose2 ((I : ℤ) + 1) * cPsi q ((I : ℤ) + 1)) atTop
      (𝓝 (qPochhammerInf (-q) q)) := by
  have h := t5_tendsto_N hq0 hq (ε := -1) (by norm_num) (by rw [norm_neg, norm_one])
  have hc : calpha q = t5_w q (-1) := rfl
  simpa [cPsi, hc] using h

end Cas

/-! ### The Casoratian of `ν` and `Υ` on `ℤ` -/

section Wr

variable {q : ℂ}

/-- The Casoratian `W_i = ν_iΥ_{i+1} − ν_{i+1}Υ_i`. -/
noncomputable def t5_W (q : ℂ) (i : ℤ) : ℂ :=
  V76C.cnu q i * V76C.cUps q (i + 1) - V76C.cnu q (i + 1) * V76C.cUps q i

/-- `q^{I(I+1)/2}Υ_{I+1}`. -/
noncomputable def t5_U (q : ℂ) (I : ℕ) : ℂ := q ^ zChoose2 ((I : ℤ) + 1) * V76C.cUps q ((I : ℤ) + 1)

lemma t5_zTri_succ (n : ℤ) : zTri (n + 1) = zTri n + (n + 1) := by
  have := zTri_mul_two (n + 1); have := zTri_mul_two n
  apply t5_two; linarith

lemma t5_W_step (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) : q ^ (i + 1) * t5_W q (i + 1) = t5_W q i :=
  rec2_casoratian_step (c := fun i ↦ q ^ (i + 1)) (L_cnu hq0 hq) (L_cUps hq0 hq) i

lemma t5_W_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) : q ^ zTri i * t5_W q i = t5_W q 0 := by
  induction i using Int.induction_on with
  | zero => simp [zTri]
  | succ i ih =>
    rw [← ih, ← t5_W_step hq0 hq i, ← mul_assoc, ← zpow_add₀ hq0, t5_zTri_succ]
  | pred i ih =>
    rw [← ih, ← t5_W_step hq0 hq (-(i : ℤ) - 1), ← mul_assoc, ← zpow_add₀ hq0,
      show -(i : ℤ) - 1 + 1 = -i by ring]
    congr 2
    have := t5_zTri_succ (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring] at this
    omega

/-- **Lemma P38 (iii)** over `ℂ`: `ν₀Υ₁ − ν₁Υ₀ = (q;q)∞`. -/
theorem t5_W_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : t5_W q 0 = qPochhammerInf q q := by
  have key : ∀ I : ℕ, t5_W q 0 = V76C.cnu q ((I : ℤ) + 1) * t5_U q (I + 1) -
      V76C.cnu q ((I : ℤ) + 2) * q ^ (I + 1) * t5_U q I := fun I ↦ by
    rw [← t5_W_zpow hq0 hq ((I : ℤ) + 1)]
    simp only [t5_W, t5_U]
    push_cast
    rw [show (I : ℤ) + 1 + 1 = (I : ℤ) + 2 by ring]
    have e1 : zChoose2 ((I : ℤ) + 2) = zTri ((I : ℤ) + 1) := by
      have := zChoose2_mul_two ((I : ℤ) + 2); have := zTri_mul_two ((I : ℤ) + 1)
      apply t5_two; linarith
    have e2 : q ^ zTri ((I : ℤ) + 1) = q ^ (I + 1) * q ^ zChoose2 ((I : ℤ) + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]
      congr 1
      have := zChoose2_mul_two ((I : ℤ) + 1); have := zTri_mul_two ((I : ℤ) + 1)
      apply t5_two; push_cast; linarith
    rw [e1, e2]
    ring
  have hν1 : Tendsto (fun I : ℕ ↦ V76C.cnu q ((I : ℤ) + 1)) atTop (𝓝 1) := by
    have := (t5_tendsto_nu hq0 hq).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hν2 : Tendsto (fun I : ℕ ↦ V76C.cnu q ((I : ℤ) + 2)) atTop (𝓝 1) := by
    have := (t5_tendsto_nu hq0 hq).comp (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def] using this
  have hU : Tendsto (t5_U q) atTop (𝓝 (qPochhammerInf q q)) := t5_tendsto_Ups hq0 hq
  have hU1 : Tendsto (fun I ↦ t5_U q (I + 1)) atTop (𝓝 (qPochhammerInf q q)) :=
    hU.comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun I : ℕ ↦ q ^ (I + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have h := (hν1.mul hU1).sub ((hν2.mul hp).mul hU)
  simp only [one_mul, mul_zero, zero_mul, sub_zero] at h
  rw [← funext key] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- The Casoratian on `ℤ`: `ν_iΥ_{i+1} − ν_{i+1}Υ_i = (q;q)∞q^{−i(i+1)/2}`, never `0`. -/
theorem t5_W_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    t5_W q i = qPochhammerInf q q * q ^ (-zTri i) := by
  rw [← t5_W_zero hq0 hq, ← t5_W_zpow hq0 hq i, mul_comm, ← mul_assoc, ← zpow_add₀ hq0,
    neg_add_cancel, zpow_zero, one_mul]

lemma t5_W_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) : t5_W q i ≠ 0 := by
  rw [t5_W_eq hq0 hq]
  exact mul_ne_zero (V76C.qinf_ne hq hq) (zpow_ne_zero _ hq0)

end Wr

/-! ### Theorem 76 (a) -/

section Main

variable {Q : ℂ}

/-- `σ_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞`. -/
noncomputable def sigmaC (Q : ℂ) (i : ℤ) : ℂ :=
  -2 * (-1) ^ i * Q ^ (-zTri i) * qPochhammerInf (-Q) Q

/-- `Ψ*_n = −2(−Q;Q)∞·(−1)ⁿQ^{−n(n+1)/2}·G_{−n}`. -/
noncomputable def PsiStar (Q : ℂ) (G : ℤ → ℂ) (n : ℤ) : ℂ :=
  -2 * qPochhammerInf (-Q) Q * (-1) ^ n * Q ^ (-zTri n) * G (-n)

lemma t5_neg_one_zpow (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

lemma t5_L_PsiStar (hQ0 : Q ≠ 0) (G : ℤ → ℂ) (n : ℤ) :
    PsiStar Q G n - PsiStar Q G (n + 1) + Q ^ (n + 1) * PsiStar Q G (n + 2) - sigmaC Q n =
      -2 * qPochhammerInf (-Q) Q * (-1) ^ n * Q ^ (-zTri n) *
        (G (-n) + Q ^ (-n - 1) * G (-n - 1) + Q ^ (-n - 2) * G (-n - 2) - 1) := by
  have e1 : Q ^ (-zTri (n + 1)) = Q ^ (-zTri n) * Q ^ (-n - 1) := by
    rw [← zpow_add₀ hQ0, t5_zTri_succ]; congr 1; ring
  have e2 : Q ^ (n + 1) * Q ^ (-zTri (n + 2)) = Q ^ (-zTri n) * Q ^ (-n - 2) := by
    rw [← zpow_add₀ hQ0, ← zpow_add₀ hQ0, show n + 2 = n + 1 + 1 by ring, t5_zTri_succ,
      t5_zTri_succ]
    congr 1; ring
  have s1 : (-1 : ℂ) ^ (n + 1) = -(-1) ^ n := by rw [zpow_add_one₀ (by norm_num)]; ring
  have s2 : (-1 : ℂ) ^ (n + 2) = (-1) ^ n := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  simp only [PsiStar, sigmaC, s1, s2, e1, show -(n + 1) = -n - 1 by ring,
    show -(n + 2) = -n - 2 by ring]
  linear_combination (-2 * qPochhammerInf (-Q) Q * (-1) ^ n * G (-n - 2)) * e2

lemma t5_G_eq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (G : ℤ → ℂ) (i : ℤ) :
    G i = -(-1) ^ i * Q ^ zChoose2 i * PsiStar Q G (-i) / (2 * qPochhammerInf (-Q) Q) := by
  have hM : qPochhammerInf (-Q) Q ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  have e : zTri (-i) = zChoose2 i := by
    have := zTri_mul_two (-i); have := zChoose2_mul_two i
    apply t5_two; linarith
  have h1 : Q ^ zChoose2 i * Q ^ (-zChoose2 i) = 1 := by
    rw [← zpow_add₀ hQ0, add_neg_cancel, zpow_zero]
  have h2 : (-1 : ℂ) ^ i * (-1) ^ i = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  simp only [PsiStar, neg_neg, e, t5_neg_one_zpow]
  field_simp
  linear_combination (-G i * ((-1) ^ i) ^ 2) * h1 - G i * h2

lemma t5_PsiStar_eq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (G X : ℤ → ℂ)
    (h : ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i * X (-i) / (2 * qPochhammerInf (-Q) Q)) (n : ℤ) :
    PsiStar Q G n = X n := by
  have hM : qPochhammerInf (-Q) Q ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  have e : zChoose2 (-n) = zTri n := by
    have := zTri_mul_two n; have := zChoose2_mul_two (-n)
    apply t5_two; linarith
  have h1 : Q ^ (-zTri n) * Q ^ zTri n = 1 := by
    rw [← zpow_add₀ hQ0, neg_add_cancel, zpow_zero]
  have h2 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [PsiStar, h (-n), neg_neg, e, t5_neg_one_zpow]
  field_simp
  linear_combination (X n * ((-1) ^ n) ^ 2) * h1 + X n * h2

theorem t5_R_iff (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (G : ℤ → ℂ) :
    (∀ i, G (i + 2) + Q ^ (i + 1) * G (i + 1) + Q ^ i * G i = 1) ↔
      ∀ n, PsiStar Q G n - PsiStar Q G (n + 1) + Q ^ (n + 1) * PsiStar Q G (n + 2) =
        sigmaC Q n := by
  have hM : qPochhammerInf (-Q) Q ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  have hK : ∀ n : ℤ, -2 * qPochhammerInf (-Q) Q * (-1) ^ n * Q ^ (-zTri n) ≠ 0 := fun n ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hM) (zpow_ne_zero _ (by norm_num)))
      (zpow_ne_zero _ hQ0)
  constructor
  · intro h n
    have e := t5_L_PsiStar hQ0 G n
    have hb := h (-n - 2)
    rw [show -n - 2 + 2 = -n by ring, show -n - 2 + 1 = -n - 1 by ring] at hb
    linear_combination e + (-2 * qPochhammerInf (-Q) Q * (-1) ^ n * Q ^ (-zTri n)) * hb
  · intro h i
    have e := t5_L_PsiStar hQ0 G (-i - 2)
    rw [h, sub_self, show -(-i - 2) = i + 2 by ring, show i + 2 - 1 = i + 1 by ring,
      show i + 2 - 2 = i by ring] at e
    have := (mul_eq_zero.mp e.symm).resolve_left (hK _)
    linear_combination this

/-- **Theorem 76 (a)** (v78): for `0 < |Q| < 1`, with `ν_i`, `Υ_i`, `Ψ_i` the sums over `j ≥ 0`
of v76 for `i ∈ ℤ` (`V76C.cnu`, `V76C.cUps`, `cPsi`) and `σ_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞`:

* `L(ν) = L(Υ) = 0` and `L(Ψ) = σ` on `ℤ`, `L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}`;
* the Casoratian `ν_iΥ_{i+1} − ν_{i+1}Υ_i = (Q;Q)∞Q^{−i(i+1)/2} ≠ 0`;
* a sequence `(G_i)_{i∈ℤ}` solves (R) `G_{i+2} + Q^{i+1}G_{i+1} + QⁱG_i = 1` if and only if
  `Ψ*_n = −2(−Q;Q)∞(−1)ⁿQ^{−n(n+1)/2}G_{−n}` (`PsiStar`) solves `L(Ψ*) = σ`;
* `L(Y) = σ` if and only if `Y = Ψ + a·ν + b·Υ` for some `a, b ∈ ℂ`;
* so the solutions of (R) are exactly `G_i = −(−1)ⁱQ^{i(i−1)/2}·Ψ*_{−i}/(2(−Q;Q)∞)` with
  `Ψ* = Ψ + a·ν + b·Υ`, `a, b` arbitrary.

Scope: over `ℂ`, `Q ≠ 0`, `‖Q‖ < 1`, as in v78; `ν_i, Υ_i, Ψ_i` are the series of v76/v77
(`α_n` is `calpha`, `β_n` is `V76C.cbeta`); `i(i+1)/2` is `zTri i`, `i(i−1)/2` is `zChoose2 i`;
sequences on `ℤ` are functions `ℤ → ℂ`. The value of the Casoratian at `i = 0` is proved here over
`ℂ` from the limits `ν_I → 1`, `Q^{I(I−1)/2}Υ_I → (Q;Q)∞` (Lemma P38 (ii), (iii) of v73, which
v78 cites). No hypotheses beyond the addendum's.
[formalises: v78 Theorem 76 (a)] -/
theorem theorem76_a (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    (∀ i : ℤ, V76C.cnu Q i - V76C.cnu Q (i + 1) + Q ^ (i + 1) * V76C.cnu Q (i + 2) = 0 ∧
      V76C.cUps Q i - V76C.cUps Q (i + 1) + Q ^ (i + 1) * V76C.cUps Q (i + 2) = 0 ∧
      cPsi Q i - cPsi Q (i + 1) + Q ^ (i + 1) * cPsi Q (i + 2) = sigmaC Q i) ∧
    (∀ i : ℤ, V76C.cnu Q i * V76C.cUps Q (i + 1) - V76C.cnu Q (i + 1) * V76C.cUps Q i =
      qPochhammerInf Q Q * Q ^ (-zTri i) ∧ qPochhammerInf Q Q * Q ^ (-zTri i) ≠ 0) ∧
    (∀ G : ℤ → ℂ, (∀ i, G (i + 2) + Q ^ (i + 1) * G (i + 1) + Q ^ i * G i = 1) ↔
      ∀ n, PsiStar Q G n - PsiStar Q G (n + 1) + Q ^ (n + 1) * PsiStar Q G (n + 2) =
        sigmaC Q n) ∧
    (∀ Y : ℤ → ℂ, (∀ n, Y n - Y (n + 1) + Q ^ (n + 1) * Y (n + 2) = sigmaC Q n) ↔
      ∃ a b : ℂ, ∀ n, Y n = cPsi Q n + a * V76C.cnu Q n + b * V76C.cUps Q n) ∧
    (∀ G : ℤ → ℂ, (∀ i, G (i + 2) + Q ^ (i + 1) * G (i + 1) + Q ^ i * G i = 1) ↔
      ∃ a b : ℂ, ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
        (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) /
          (2 * qPochhammerInf (-Q) Q)) := by
  have hY : ∀ Y : ℤ → ℂ, (∀ n, Y n - Y (n + 1) + Q ^ (n + 1) * Y (n + 2) = sigmaC Q n) ↔
      ∃ a b : ℂ, ∀ n, Y n = cPsi Q n + a * V76C.cnu Q n + b * V76C.cUps Q n := fun Y ↦ by
    constructor
    · intro h
      have hW : V76C.cnu Q 0 * V76C.cUps Q 1 - V76C.cnu Q 1 * V76C.cUps Q 0 ≠ 0 := by
        simpa [t5_W] using t5_W_ne hQ0 hQ 0
      obtain ⟨a, b, hab⟩ := rec2_exists_eq_add (c := fun i ↦ Q ^ (i + 1))
        (fun i ↦ zpow_ne_zero _ hQ0)
        (L_cnu hQ0 hQ) (L_cUps hQ0 hQ) (S := fun n ↦ Y n - cPsi Q n)
        (fun n ↦ by
          have := h n
          simp only [sigmaC] at this
          linear_combination this - L_cPsi hQ0 hQ n) hW
      exact ⟨a, b, fun n ↦ by linear_combination hab n⟩
    · rintro ⟨a, b, h⟩ n
      rw [h, h, h, sigmaC]
      linear_combination L_cPsi hQ0 hQ n + a * L_cnu hQ0 hQ n + b * L_cUps hQ0 hQ n
  refine ⟨fun i ↦ ⟨L_cnu hQ0 hQ i, L_cUps hQ0 hQ i, L_cPsi hQ0 hQ i⟩,
    fun i ↦ ⟨t5_W_eq hQ0 hQ i, ?_⟩, t5_R_iff hQ0 hQ, hY, fun G ↦ ?_⟩
  · rw [← t5_W_eq hQ0 hQ i]; exact t5_W_ne hQ0 hQ i
  rw [t5_R_iff hQ0 hQ, hY]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, fun i ↦ by rw [t5_G_eq hQ0 hQ G i, h (-i)]⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, t5_PsiStar_eq hQ0 hQ G _ h⟩

/-! ### Theorem 76 (b): the expansion of `F` at `z → 0` -/

/-- `c_n = Q^{−n(n+1)}(−Q;Q)_n`, the coefficients of `F(z)` at `q = 1/Q`. -/
noncomputable def cF (Q : ℂ) (n : ℕ) : ℂ := qPochhammer (-Q) Q n / Q ^ (n * (n + 1))

/-- `P_N(z) = Σ_{n<N} c_n zⁿ`. -/
noncomputable def t5_P (Q : ℂ) (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ range N, cF Q n * z ^ n

lemma t5_P_succ (Q : ℂ) (N : ℕ) (z : ℂ) : t5_P Q (N + 1) z = t5_P Q N z + cF Q N * z ^ N :=
  sum_range_succ _ _

lemma cF_succ (hQ0 : Q ≠ 0) (n : ℕ) :
    cF Q (n + 1) * Q ^ (2 * (n + 1)) = cF Q n * (1 + Q ^ (n + 1)) := by
  have hp : qPochhammer (-Q) Q (n + 1) = qPochhammer (-Q) Q n * (1 - -Q * Q ^ n) := by
    simp only [qPochhammer, prod_range_succ]
  simp only [cF]
  rw [hp, show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring, pow_add]
  field_simp
  ring

lemma t5_P_rec (hQ0 : Q ≠ 0) (N i : ℕ) : t5_P Q (N + 1) (-Q ^ (i + 2)) =
    1 + (-Q ^ (i + 1)) * t5_P Q N (-Q ^ (i + 1)) + (-Q ^ i) * t5_P Q N (-Q ^ i) := by
  induction N with
  | zero => simp [t5_P, cF, qPochhammer]
  | succ N ih =>
    rw [t5_P_succ Q (N + 1), ih, t5_P_succ Q N, t5_P_succ Q N]
    rw [show -Q ^ (i + 2) = (-Q ^ i) * Q ^ 2 by ring, show -Q ^ (i + 1) = (-Q ^ i) * Q by ring]
    linear_combination ((-Q ^ i) ^ (N + 1)) * cF_succ hQ0 N

lemma t5_expand0 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (g : ℕ → ℂ)
    (hg : ∀ i, g (i + 2) = 1 + (-Q ^ (i + 1)) * g (i + 1) + (-Q ^ i) * g i) (N : ℕ) :
    ∃ C : ℝ, ∀ i : ℕ, ‖g i - t5_P Q N (-Q ^ i)‖ ≤ C * ‖Q‖ ^ (N * i) := by
  set r := ‖Q‖
  have hr : 0 < r := norm_pos_iff.mpr hQ0
  have hri : ∀ i, r ^ (i + 1) ≤ r ^ i := fun i ↦ pow_le_pow_of_le_one hr.le hQ.le (by omega)
  induction N with
  | zero =>
    obtain ⟨C, hC⟩ := bounded_of_rec_le hr.le hQ (fun i ↦ ‖g i‖) fun i ↦ by
      show ‖g (i + 2)‖ ≤ max 1 ‖g (i + 1)‖ + r ^ i * (‖g (i + 1)‖ + ‖g i‖ + 1)
      rw [hg]
      have h1 := norm_add_le (1 + (-Q ^ (i + 1)) * g (i + 1)) ((-Q ^ i) * g i)
      have h2 := norm_add_le (1 : ℂ) ((-Q ^ (i + 1)) * g (i + 1))
      simp only [norm_one, norm_mul, norm_neg, norm_pow] at h1 h2
      have := mul_le_mul_of_nonneg_right (hri i) (norm_nonneg (g (i + 1)))
      have := le_max_left 1 ‖g (i + 1)‖
      have := norm_nonneg (g (i + 1))
      have := norm_nonneg (g i)
      have : 0 ≤ r ^ i := pow_nonneg hr.le i
      nlinarith
    exact ⟨C, fun i ↦ by simpa [t5_P] using hC i⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0)
      simpa using this
    set E := fun i ↦ g i - t5_P Q (N + 1) (-Q ^ i)
    have hE : ∀ i, ‖E (i + 2)‖ ≤ 2 * C / r ^ (2 * (N + 1)) * r ^ ((N + 1) * (i + 2)) := fun i ↦ by
      have e : E (i + 2) = (-Q ^ (i + 1)) * (g (i + 1) - t5_P Q N (-Q ^ (i + 1))) +
          (-Q ^ i) * (g i - t5_P Q N (-Q ^ i)) := by
        simp only [E]
        rw [hg, t5_P_rec hQ0]
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_neg, norm_pow]
      have h1 := hC (i + 1)
      have h2 := hC i
      have e1 : r ^ (i + 1) * (C * r ^ (N * (i + 1))) = C * r ^ ((N + 1) * (i + 1)) := by
        rw [← mul_assoc, mul_comm (r ^ (i + 1)), mul_assoc, ← pow_add]; congr 2; ring
      have e2 : r ^ i * (C * r ^ (N * i)) = C * r ^ ((N + 1) * i) := by
        rw [← mul_assoc, mul_comm (r ^ i), mul_assoc, ← pow_add]; congr 2; ring
      have e3 : 2 * C / r ^ (2 * (N + 1)) * r ^ ((N + 1) * (i + 2)) =
          2 * C * r ^ ((N + 1) * i) := by
        rw [show (N + 1) * (i + 2) = (N + 1) * i + 2 * (N + 1) by ring, pow_add]
        field_simp
      have e4 : r ^ ((N + 1) * (i + 1)) ≤ r ^ ((N + 1) * i) :=
        pow_le_pow_of_le_one hr.le hQ.le (by nlinarith)
      calc r ^ (i + 1) * ‖g (i + 1) - t5_P Q N (-Q ^ (i + 1))‖ +
            r ^ i * ‖g i - t5_P Q N (-Q ^ i)‖
          ≤ r ^ (i + 1) * (C * r ^ (N * (i + 1))) + r ^ i * (C * r ^ (N * i)) := by gcongr
        _ ≤ _ := by rw [e1, e2, e3]; nlinarith
    refine ⟨max (max (2 * C / r ^ (2 * (N + 1))) ‖E 0‖) (‖E 1‖ / r ^ (N + 1)), fun i ↦ ?_⟩
    have hp : ∀ k, 0 ≤ r ^ k := fun k ↦ pow_nonneg hr.le k
    match i with
    | 0 =>
      change ‖E 0‖ ≤ _
      rw [mul_zero, pow_zero, mul_one]
      exact (le_max_right _ _).trans (le_max_left _ _)
    | 1 =>
      have : ‖E 1‖ = ‖E 1‖ / r ^ (N + 1) * r ^ ((N + 1) * 1) := by
        rw [mul_one]; field_simp
      change ‖E 1‖ ≤ _
      conv_lhs => rw [this]
      gcongr
      exact le_max_right _ _
    | i + 2 =>
      refine (hE i).trans ?_
      gcongr
      exact (le_max_left _ _).trans (le_max_left _ _)

/-- **Theorem 76 (b)** (v78): every solution of (R) has the expansion of `F` at `z → 0`: for
every `N`, `G_i = Σ_{n<N} c_n z_iⁿ + O(|Q|^{Ni})` as `i → +∞`, with `z_i = −Qⁱ` and
`c_n = Q^{−n(n+1)}(−Q;Q)_n`; here with one constant for all `i ≥ 0`.

Scope: over `ℂ`, `0 < |Q| < 1`; `G : ℤ → ℂ` any solution of (R) (by (a), the sequences built
from `Ψ + aν + bΥ`); `O(|Q|^{Ni})` as an explicit constant `C` valid for all `i ∈ ℕ`. The proof is
not v78's (which bounds `Ψ_{−i}` through the poles of Theorem 74): every solution of (R) is bounded
for `i → +∞` because the coefficients `Q^{i+1}`, `Qⁱ` of (R) are summable
(`QSeries.Analytic.bounded_of_rec_le`); the induction on `N` is v78's.
[formalises: v78 Theorem 76 (b)] -/
theorem theorem76_b (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (G : ℤ → ℂ)
    (hG : ∀ i : ℤ, G (i + 2) + Q ^ (i + 1) * G (i + 1) + Q ^ i * G i = 1) (N : ℕ) :
    ∃ C : ℝ, ∀ i : ℕ, ‖G i - ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i) := by
  refine t5_expand0 hQ0 hQ (fun i : ℕ ↦ G i) (fun i ↦ ?_) N
  have h := hG i
  simp only [show ((i + 2 : ℕ) : ℤ) = (i : ℤ) + 2 by push_cast; ring,
    show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring]
  rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast] at h
  rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring] at h
  linear_combination h

/-! ### Theorem 76 (c): the expansion at `z → ∞` -/

/-- Every solution of `h_{I+2} + h_{I+1} = −1 − Q^Ih_I` is `−½ + (−1)^Iβ + O(|Q|^I)`. -/
lemma t5_osc (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (h : ℕ → ℂ)
    (hh : ∀ I, h (I + 2) + h (I + 1) = -1 - Q ^ I * h I) :
    ∃ β : ℂ, ∃ C : ℝ, ∀ I : ℕ, ‖(-1) ^ I * (h I + 1 / 2) - β‖ ≤ C * ‖Q‖ ^ I := by
  set r := ‖Q‖
  have hr : 0 < r := norm_pos_iff.mpr hQ0
  set e : ℕ → ℂ := fun I ↦ (-1) ^ I * (h I + 1 / 2)
  have he : ∀ I, e (I + 2) - e (I + 1) = -((-1) ^ I * Q ^ I * h I) := fun I ↦ by
    simp only [e, pow_succ]
    linear_combination ((-1) ^ I) * hh I
  have hhe : ∀ I, ‖h I‖ ≤ ‖e I‖ + 1 := fun I ↦ by
    have : h I = (-1) ^ I * e I - 1 / 2 := by
      simp only [e]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
    norm_num
  obtain ⟨B, hB⟩ := bounded_of_rec_le hr.le hQ (fun I ↦ ‖e I‖) fun I ↦ by
    show ‖e (I + 2)‖ ≤ max 1 ‖e (I + 1)‖ + r ^ I * (‖e (I + 1)‖ + ‖e I‖ + 1)
    have h1 : e (I + 2) = e (I + 1) - (-1) ^ I * Q ^ I * h I := by linear_combination he I
    rw [h1]
    have h2 := norm_sub_le (e (I + 1)) ((-1) ^ I * Q ^ I * h I)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hhe I) (pow_nonneg hr.le I)
    have := le_max_right 1 ‖e (I + 1)‖
    have := norm_nonneg (e (I + 1))
    have : 0 ≤ r ^ I := pow_nonneg hr.le I
    nlinarith
  have hd : ∀ n, dist (e (n + 1)) (e (n + 1 + 1)) ≤ (B + 1) * r ^ n := fun n ↦ by
    rw [dist_comm, dist_eq_norm, he n, norm_neg]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have := hhe n
    have := hB n
    rw [mul_comm]
    gcongr
    linarith
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (B + 1) hQ hd)
  have hle := dist_le_of_le_geometric_of_tendsto r (B + 1) hQ hd hβ
  refine ⟨β, max (‖e 0 - β‖) ((B + 1) / (r * (1 - r))), fun I ↦ ?_⟩
  have h1r : 0 < 1 - r := by linarith
  match I with
  | 0 =>
    change ‖e 0 - β‖ ≤ _
    rw [pow_zero, mul_one]
    exact le_max_left _ _
  | n + 1 =>
    have := hle n
    rw [dist_eq_norm] at this
    change ‖e (n + 1) - β‖ ≤ _
    refine this.trans ?_
    calc (B + 1) * r ^ n / (1 - r) = (B + 1) / (r * (1 - r)) * r ^ (n + 1) := by
          field_simp; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `h_n = −½·Q^{−n(n+1)/2}/(−Q;Q)_n`, the coefficients of the other half `O(z)` at `q = 1/Q`. -/
noncomputable def cH (Q : ℂ) (n : ℕ) : ℂ :=
  -(1 / 2) / (Q ^ ((n + 1).choose 2) * qPochhammer (-Q) Q n)

/-- `Σ_{n<N} h_n wⁿ`. -/
noncomputable def t5_Ph (Q : ℂ) (N : ℕ) (w : ℂ) : ℂ := ∑ n ∈ range N, cH Q n * w ^ n

lemma t5_Ph_succ (Q : ℂ) (N : ℕ) (w : ℂ) : t5_Ph Q (N + 1) w = t5_Ph Q N w + cH Q N * w ^ N :=
  sum_range_succ _ _

lemma t5_poch_ne (hQ : ‖Q‖ < 1) (n : ℕ) : qPochhammer (-Q) Q n ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro k _ h
  have : ‖Q * Q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    nlinarith [pow_le_one₀ (n := k) (norm_nonneg Q) hQ.le, norm_nonneg Q,
      pow_nonneg (norm_nonneg Q) k]
  rw [show (1 : ℂ) - -Q * Q ^ k = 1 + Q * Q ^ k by ring] at h
  rw [show Q * Q ^ k = -1 by linear_combination h, norm_neg, norm_one] at this
  exact lt_irrefl _ this

lemma cH_succ (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (n : ℕ) :
    cH Q (n + 1) * (Q ^ (2 * (n + 1)) + Q ^ (n + 1)) = cH Q n := by
  have hp : qPochhammer (-Q) Q (n + 1) = qPochhammer (-Q) Q n * (1 - -Q * Q ^ n) := by
    simp only [qPochhammer, prod_range_succ]
  have h1 := t5_poch_ne hQ (n + 1)
  have h0 := t5_poch_ne hQ n
  rw [hp] at h1
  have h2 : 1 + Q * Q ^ n ≠ 0 := by
    have := right_ne_zero_of_mul h1
    rwa [show (1 : ℂ) - -Q * Q ^ n = 1 + Q * Q ^ n by ring] at this
  have hc : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]; ring
  simp only [cH]
  rw [hp, hc, pow_add, show (1 : ℂ) - -Q * Q ^ n = 1 + Q * Q ^ n by ring]
  field_simp
  ring

lemma t5_Ph_rec (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (N I : ℕ) :
    t5_Ph Q (N + 1) (-Q ^ (I + 2)) + t5_Ph Q (N + 1) (-Q ^ (I + 1)) =
      -1 + (-Q ^ I) * t5_Ph Q N (-Q ^ I) := by
  induction N with
  | zero => simp [t5_Ph, cH, qPochhammer]; norm_num
  | succ N ih =>
    rw [t5_Ph_succ Q (N + 1) (-Q ^ (I + 2)), t5_Ph_succ Q (N + 1) (-Q ^ (I + 1)),
      t5_Ph_succ Q N (-Q ^ I)]
    rw [show -Q ^ (I + 2) = (-Q ^ I) * Q ^ 2 by ring,
      show -Q ^ (I + 1) = (-Q ^ I) * Q by ring] at ih ⊢
    linear_combination ih + ((-Q ^ I) ^ (N + 1)) * cH_succ hQ0 hQ N

lemma t5_expandInf (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (h : ℕ → ℂ)
    (hh : ∀ I, h (I + 2) + h (I + 1) = -1 + (-Q ^ I) * h I) {C0 : ℝ}
    (h0 : ∀ I, ‖h I + 1 / 2‖ ≤ C0 * ‖Q‖ ^ I) (N : ℕ) :
    ∃ C : ℝ, ∀ I : ℕ, ‖h I - t5_Ph Q N (-Q ^ I)‖ ≤ C * ‖Q‖ ^ (N * I) := by
  set r := ‖Q‖
  have hr : 0 < r := norm_pos_iff.mpr hQ0
  have hp : ∀ k, 0 ≤ r ^ k := fun k ↦ pow_nonneg hr.le k
  have hpl : ∀ k, r ^ k ≤ 1 := fun k ↦ pow_le_one₀ hr.le hQ.le
  have hC00 : 0 ≤ C0 := by simpa using (norm_nonneg _).trans (h0 0)
  induction N with
  | zero =>
    refine ⟨C0 + 1 / 2, fun I ↦ ?_⟩
    simp only [t5_Ph, range_zero, sum_empty, sub_zero, zero_mul, pow_zero, mul_one]
    have e : h I = (h I + 1 / 2) - 1 / 2 := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := h0 I
    have := hpl I
    norm_num
    nlinarith
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    set E : ℕ → ℂ := fun I ↦ h I - t5_Ph Q (N + 1) (-Q ^ I)
    have hrec : ∀ I, E (I + 2) + E (I + 1) = (-Q ^ I) * (h I - t5_Ph Q N (-Q ^ I)) :=
      fun I ↦ by
        simp only [E]
        linear_combination hh I - t5_Ph_rec hQ0 hQ N I
    have hε : ∀ I, ‖E (I + 2) + E (I + 1)‖ ≤ C * r ^ ((N + 1) * I) := fun I ↦ by
      rw [hrec, norm_mul, norm_neg, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hC I) (hp I)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← pow_add]; congr 2; ring
    -- `E_I = O(r^I)`
    set K := ∑ n ∈ range N, ‖cH Q (n + 1)‖
    have hsmall : ∀ I, ‖E I‖ ≤ (C0 + K) * r ^ I := fun I ↦ by
      have e : E I = (h I + 1 / 2) - ∑ n ∈ range N, cH Q (n + 1) * (-Q ^ I) ^ (n + 1) := by
        simp only [E, t5_Ph, sum_range_succ' _ N]
        simp [cH, qPochhammer]
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have hs : ‖∑ n ∈ range N, cH Q (n + 1) * (-Q ^ I) ^ (n + 1)‖ ≤ K * r ^ I := by
        refine (norm_sum_le _ _).trans ?_
        change _ ≤ (∑ n ∈ range N, ‖cH Q (n + 1)‖) * r ^ I
        rw [sum_mul]
        refine sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_pow, norm_neg, norm_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hQ.le
          (Nat.le_mul_of_pos_right I (by omega))) (norm_nonneg _)
      have := h0 I
      nlinarith
    have htend : ∀ J, Tendsto (fun m ↦ ‖E (J + m)‖) atTop (𝓝 0) := fun J ↦ by
      have h1 : Tendsto (fun m : ℕ ↦ (C0 + K) * r ^ (J + m)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hQ).comp
          (tendsto_add_atTop_nat J)).const_mul (C0 + K)
        simpa [Function.comp_def, add_comm] using this
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ hsmall (J + m)) h1
    set ρ := r ^ (N + 1)
    have hρ0 : 0 < ρ := pow_pos hr _
    have hρ1 : ρ < 1 := pow_lt_one₀ hr.le hQ (by omega)
    have key : ∀ I m, ‖E (I + 1)‖ ≤
        C * r ^ ((N + 1) * I) * ∑ k ∈ range m, ρ ^ k + ‖E (I + 1 + m)‖ := fun I m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        have hstep : ‖E (I + 1 + m)‖ ≤
            C * r ^ ((N + 1) * I) * ρ ^ m + ‖E (I + 1 + (m + 1))‖ := by
          have e1 := hε (I + m)
          have e2 : E (I + 1 + m) =
              (E (I + m + 2) + E (I + m + 1)) - E (I + 1 + (m + 1)) := by
            rw [show I + m + 2 = I + 1 + (m + 1) by ring, show I + m + 1 = I + 1 + m by ring]
            ring
          rw [e2]
          refine (norm_sub_le _ _).trans (add_le_add (e1.trans (le_of_eq ?_)) le_rfl)
          rw [show ρ ^ m = r ^ ((N + 1) * m) by rw [← pow_mul], mul_assoc, ← pow_add]
          congr 2; ring
        rw [sum_range_succ, mul_add]
        linarith
    have hfin : ∀ I, ‖E (I + 1)‖ ≤ C / ((1 - ρ) * ρ) * r ^ ((N + 1) * (I + 1)) := fun I ↦ by
      have hlim : Tendsto (fun m ↦ C * r ^ ((N + 1) * I) / (1 - ρ) + ‖E (I + 1 + m)‖) atTop
          (𝓝 (C * r ^ ((N + 1) * I) / (1 - ρ) + 0)) := (htend (I + 1)).const_add _
      rw [add_zero] at hlim
      refine (ge_of_tendsto' hlim fun m ↦ (key I m).trans ?_).trans (le_of_eq ?_)
      · refine add_le_add ?_ le_rfl
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (sum_range_geometric_le hρ0.le hρ1 m) (by positivity)
      · have : r ^ ((N + 1) * (I + 1)) = r ^ ((N + 1) * I) * ρ := by
          rw [mul_add, mul_one, pow_add]
        rw [this]
        have : 0 < 1 - ρ := by linarith
        field_simp
    refine ⟨max ‖E 0‖ (C / ((1 - ρ) * ρ)), fun I ↦ ?_⟩
    match I with
    | 0 =>
      change ‖E 0‖ ≤ _
      rw [mul_zero, pow_zero, mul_one]
      exact le_max_left _ _
    | I + 1 =>
      refine (hfin I).trans ?_
      gcongr
      exact le_max_right _ _

/-- The values `z_{−I}G_{−I}`, `z_{−I} = −Q^{−I}`. -/
noncomputable def t5_H (Q : ℂ) (G : ℤ → ℂ) (I : ℕ) : ℂ := (-Q ^ (-(I : ℤ))) * G (-(I : ℤ))

lemma t5_H_rec (hQ0 : Q ≠ 0) (G : ℤ → ℂ)
    (hG : ∀ i : ℤ, G (i + 2) + Q ^ (i + 1) * G (i + 1) + Q ^ i * G i = 1) (I : ℕ) :
    t5_H Q G (I + 2) + t5_H Q G (I + 1) = -1 - Q ^ I * t5_H Q G I := by
  have h := hG (-(I : ℤ) - 2)
  rw [show -(I : ℤ) - 2 + 2 = -(I : ℤ) by ring, show -(I : ℤ) - 2 + 1 = -(I : ℤ) - 1 by ring] at h
  have e : Q ^ I * Q ^ (-(I : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hQ0, add_neg_cancel, zpow_zero]
  simp only [t5_H]
  push_cast
  rw [show -((I : ℤ) + 2) = -(I : ℤ) - 2 by ring, show -((I : ℤ) + 1) = -(I : ℤ) - 1 by ring]
  linear_combination -h - G (-(I : ℤ)) * e

lemma t5_H_formula (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {a b : ℂ} (G : ℤ → ℂ)
    (hG : ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q))
    (I : ℕ) :
    (-1) ^ (I + 1) * (t5_H Q G (I + 1) + 1 / 2) =
      (-1) ^ I * ((-1) ^ I * Q ^ zChoose2 ((I : ℤ) + 1) * cPsi Q ((I : ℤ) + 1) -
        qPochhammerInf (-Q) Q) / (2 * qPochhammerInf (-Q) Q) +
      a * (Q ^ zChoose2 ((I : ℤ) + 1) * V76C.cnu Q ((I : ℤ) + 1)) /
        (2 * qPochhammerInf (-Q) Q) +
      b * t5_U Q I / (2 * qPochhammerInf (-Q) Q) := by
  have hM : qPochhammerInf (-Q) Q ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  have ez : zChoose2 (-((I : ℤ) + 1)) = zChoose2 ((I : ℤ) + 1) + ((I : ℤ) + 1) := by
    have := zChoose2_mul_two (-((I : ℤ) + 1)); have := zChoose2_mul_two ((I : ℤ) + 1)
    apply t5_two; linarith
  have e1 : Q ^ (-((I : ℤ) + 1)) * Q ^ (zChoose2 ((I : ℤ) + 1) + ((I : ℤ) + 1)) =
      Q ^ zChoose2 ((I : ℤ) + 1) := by
    rw [← zpow_add₀ hQ0]; congr 1; ring
  have s1 : (-1 : ℂ) ^ (-((I : ℤ) + 1)) = (-1) ^ (I + 1) := by
    rw [t5_neg_one_zpow, ← zpow_natCast]; push_cast; ring_nf
  have s2 : (-1 : ℂ) ^ I * (-1) ^ I = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  set X := cPsi Q ((I : ℤ) + 1) + a * V76C.cnu Q ((I : ℤ) + 1) + b * V76C.cUps Q ((I : ℤ) + 1)
  have hH : t5_H Q G (I + 1) =
      (-1) ^ (I + 1) * Q ^ zChoose2 ((I : ℤ) + 1) * X / (2 * qPochhammerInf (-Q) Q) := by
    simp only [t5_H]
    push_cast
    rw [hG, neg_neg, ez, s1]
    linear_combination ((-1) ^ (I + 1) * X / (2 * qPochhammerInf (-Q) Q)) * e1
  have hMD : qPochhammerInf (-Q) Q / (2 * qPochhammerInf (-Q) Q) = 1 / 2 := by
    field_simp
  rw [hH, t5_U, pow_succ]
  linear_combination (Q ^ zChoose2 ((I : ℤ) + 1) * (a * V76C.cnu Q ((I : ℤ) + 1) +
    b * V76C.cUps Q ((I : ℤ) + 1)) / (2 * qPochhammerInf (-Q) Q)) * s2 + (-1) ^ I * hMD
/-- **Theorem 76 (c)** (v78): let `G` be the solution of (R) with `Ψ* = Ψ + a·ν + b·Υ` (Theorem
76 (a)) and `z_{−I} = −Q^{−I}`. Then

* `z_{−I}G_{−I} = −½ + (−1)ᴵ·b·J₁/(2(−Q;Q)∞) + O(|Q|ᴵ)` as `I → +∞`, `J₁ = (Q;Q)∞`;
* for `b = 0`: `z_{−I}G_{−I} = Σ_{n<N} h_n z_{−I}^{−n} + O(|Q|^{NI})` for every `N`, with
  `h_n = −½·Q^{−n(n+1)/2}/(−Q;Q)_n`, the expansion of the other half;
* for `b ≠ 0` there is no expansion in powers of `1/z`: `z_{−I}G_{−I}` has no limit.

Scope: over `ℂ`, `0 < |Q| < 1`; the index `i → −∞` of v78 is `i = −I`, `I ∈ ℕ`; `O(|Q|^{NI})` as
an explicit constant valid for all `I ∈ ℕ`; "no expansion in powers of `1/z`" is stated as the
absence of a limit of `z_{−I}G_{−I}` (an expansion would have its constant term as limit). The
proof is v78's: the limits of Lemma P38 (ii) over `ℂ` (`t5_tendsto_nu`, `t5_tendsto_N`) and the
recurrence `H_{I+2} + H_{I+1} = −1 − Q^IH_I` of `H_I = z_{−I}G_{−I}`.
[formalises: v78 Theorem 76 (c)] -/
theorem theorem76_c (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (a b : ℂ) (G : ℤ → ℂ)
    (hG : ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q)) :
    (∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
      (-(1 / 2) + (-1) ^ I * (b * qPochhammerInf Q Q / (2 * qPochhammerInf (-Q) Q)))‖ ≤
        C * ‖Q‖ ^ I) ∧
    (b = 0 → ∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
      ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ∧
    (b ≠ 0 → ¬ ∃ d : ℂ, Tendsto (fun I : ℕ ↦ (-Q ^ (-(I : ℤ))) * G (-(I : ℤ))) atTop (𝓝 d)) := by
  set M := qPochhammerInf (-Q) Q
  have hM : M ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  have hR := ((theorem76_a hQ0 hQ).2.2.2.2 G).mpr ⟨a, b, hG⟩
  obtain ⟨β, C, hC⟩ := t5_osc hQ0 hQ (t5_H Q G) (t5_H_rec hQ0 G hR)
  set β0 := b * qPochhammerInf Q Q / (2 * M)
  have hlim1 : Tendsto (fun I : ℕ ↦ (-1) ^ (I + 1) * (t5_H Q G (I + 1) + 1 / 2)) atTop
      (𝓝 β) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ hC (I + 1)) ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).comp
      (tendsto_add_atTop_nat 1)).const_mul C
  have hlim2 : Tendsto (fun I : ℕ ↦ (-1) ^ (I + 1) * (t5_H Q G (I + 1) + 1 / 2)) atTop
      (𝓝 β0) := by
    simp only [t5_H_formula hQ0 hQ G hG]
    have hP : Tendsto (fun I : ℕ ↦ (-1) ^ I * ((-1) ^ I * Q ^ zChoose2 ((I : ℤ) + 1) *
        cPsi Q ((I : ℤ) + 1) - M)) atTop (𝓝 0) := by
      have h0 := (t5_tendsto_Psi hQ0 hQ).sub_const M
      rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at h0
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using h0
    have hN : Tendsto (fun I : ℕ ↦ Q ^ zChoose2 ((I : ℤ) + 1) * V76C.cnu Q ((I : ℤ) + 1)) atTop
        (𝓝 0) := by
      have hq : Tendsto (fun I : ℕ ↦ Q ^ zChoose2 ((I : ℤ) + 1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ)
        rw [norm_zpow, ← zpow_natCast]
        refine zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hQ0) hQ.le ?_
        have := zChoose2_mul_two ((I : ℤ) + 1)
        have h2 : (0 : ℤ) ≤ (I : ℤ) * ((I : ℤ) - 1) := by
          rcases Nat.eq_zero_or_pos I with h | h
          · simp [h]
          · exact mul_nonneg (by positivity) (by omega)
        nlinarith
      have hν : Tendsto (fun I : ℕ ↦ V76C.cnu Q ((I : ℤ) + 1)) atTop (𝓝 1) := by
        have := (t5_tendsto_nu hQ0 hQ).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def] using this
      simpa using hq.mul hν
    have hU := t5_tendsto_Ups hQ0 hQ
    have := ((hP.div_const (2 * M)).add ((hN.const_mul a).div_const (2 * M))).add
      ((hU.const_mul b).div_const (2 * M))
    simp only [zero_div, mul_zero, zero_add] at this
    exact this
  have hβ : β = β0 := tendsto_nhds_unique hlim1 hlim2
  have hu2 : ∀ I : ℕ, ((-1 : ℂ) ^ I) ^ 2 = 1 := fun I ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have key : ∀ I : ℕ, ‖t5_H Q G I - (-(1 / 2) + (-1) ^ I * β0)‖ ≤ C * ‖Q‖ ^ I := fun I ↦ by
    have e : (-1) ^ I * (t5_H Q G I + 1 / 2) - β =
        (-1) ^ I * (t5_H Q G I - (-(1 / 2) + (-1) ^ I * β0)) := by
      rw [hβ]; linear_combination β0 * hu2 I
    have := hC I
    rwa [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
  refine ⟨⟨C, key⟩, fun hb N ↦ ?_, fun hb ⟨d, hd⟩ ↦ ?_⟩
  · have hb0 : β0 = 0 := by simp [β0, hb]
    have h0 : ∀ I, ‖t5_H Q G I + 1 / 2‖ ≤ C * ‖Q‖ ^ I := fun I ↦ by
      have := key I
      rwa [hb0, mul_zero, add_zero, sub_neg_eq_add] at this
    obtain ⟨C', hC'⟩ := t5_expandInf hQ0 hQ (t5_H Q G)
      (fun I ↦ by linear_combination t5_H_rec hQ0 G hR I) h0 N
    refine ⟨C', fun I ↦ ?_⟩
    have e : (-Q ^ (-(I : ℤ)))⁻¹ = -Q ^ I := by
      rw [inv_neg, zpow_neg, inv_inv, zpow_natCast]
    rw [e]
    exact hC' I
  · have hβ0 : β0 ≠ 0 := by
      simp only [β0]
      exact div_ne_zero (mul_ne_zero hb (V76C.qinf_ne hQ hQ)) (mul_ne_zero two_ne_zero hM)
    have hd' : Tendsto (t5_H Q G) atTop (𝓝 d) := hd
    have hodd : Tendsto (fun I : ℕ ↦ 2 * I + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun c ↦ ⟨c, fun x hx ↦ by omega⟩
    have h1 := hlim1.comp hodd
    have h2 := hlim1.comp (tendsto_atTop_atTop.2 fun c ↦ ⟨c, fun x hx ↦ by omega⟩ :
      Tendsto (fun I : ℕ ↦ 2 * I) atTop atTop)
    have h3 : Tendsto (fun I : ℕ ↦ t5_H Q G (2 * I + 1 + 1) + 1 / 2) atTop (𝓝 (d + 1 / 2)) :=
      ((hd'.comp (tendsto_atTop_atTop.2 fun c ↦ ⟨c, fun x hx ↦ by omega⟩ :
        Tendsto (fun I : ℕ ↦ 2 * I + 1 + 1) atTop atTop))).add_const _
    have h4 : Tendsto (fun I : ℕ ↦ -(t5_H Q G (2 * I + 1) + 1 / 2)) atTop
        (𝓝 (-(d + 1 / 2))) :=
      ((hd'.comp (tendsto_atTop_atTop.2 fun c ↦ ⟨c, fun x hx ↦ by omega⟩ :
        Tendsto (fun I : ℕ ↦ 2 * I + 1) atTop atTop))).add_const _ |>.neg
    have e1 : ∀ I : ℕ, (-1 : ℂ) ^ (2 * I + 1 + 1) = 1 := fun I ↦
      Even.neg_one_pow ⟨I + 1, by ring⟩
    have e2 : ∀ I : ℕ, (-1 : ℂ) ^ (2 * I + 1) = -1 := fun I ↦ Odd.neg_one_pow ⟨I, rfl⟩
    simp only [Function.comp_def, e1, one_mul] at h1
    simp only [Function.comp_def, e2, neg_one_mul] at h2
    have := tendsto_nhds_unique h1 h3
    have := tendsto_nhds_unique h2 h4
    exact hβ0 (by rw [← hβ]; linear_combination (1 / 2 : ℂ) * (this) + (1 / 2 : ℂ) *
      tendsto_nhds_unique h1 h3)

/-- **Theorem 76 (d)**, first statement (v78): the solutions of (R) with both expansions are those
with `Ψ* = Ψ + a·ν`. For the solution `G` with `Ψ* = Ψ + a·ν + b·Υ`: `G` always has the expansion
of `F` at `z → 0` (Theorem 76 (b)), and it has the expansion of the other half at `z → ∞`,
`z_{−I}G_{−I} = Σ_{n<N} h_n z_{−I}^{−n} + O(|Q|^{NI})` for every `N`, if and only if `b = 0`.

Scope: over `ℂ`, `0 < |Q| < 1`; expansions as in `theorem76_b`, `theorem76_c` (explicit constants
for all `i, I ∈ ℕ`). The second statement of (d), the value of `(G₀, G₋₁)` in the frame `U₊, U₋`
of v72 with `X_a`, `Y`, is not formalised here (it needs the frame, `𝒮` and the other two
Casoratians of Lemma P38 (iii) over `ℂ`).
[formalises: v78 Theorem 76 (d, first statement)] -/
theorem theorem76_d_first (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (a b : ℂ) (G : ℤ → ℂ)
    (hG : ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q)) :
    (∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ,
      ‖G i - ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i)) ∧
    ((∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
      ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ↔ b = 0) := by
  have hR := ((theorem76_a hQ0 hQ).2.2.2.2 G).mpr ⟨a, b, hG⟩
  obtain ⟨-, h2, h3⟩ := theorem76_c hQ0 hQ a b G hG
  refine ⟨theorem76_b hQ0 hQ G hR, ⟨fun h ↦ ?_, h2⟩⟩
  by_contra hb
  refine h3 hb ⟨cH Q 0, ?_⟩
  obtain ⟨C, hC⟩ := h 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun I : ℕ ↦ C * ‖Q‖ ^ I) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ ?_) h0
  simpa using hC I

end Main

end MockTheta.T5
