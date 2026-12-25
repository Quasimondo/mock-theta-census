module

public import MockTheta.T5078
public import MockTheta.LemmaP38
import Mathlib.Tactic

/-!
# Theorem 76 (d) of v78 over `ℂ`: the frame components of `(G₀, G₋₁)`

For `0 < |Q| < 1`, the second statement of Theorem 76 (d) of v78 and the whole of Theorem 76,
with the objects of v72/v73 over `ℂ`:

* the frame `U₊ = (h_e, −Q^{3/4}h′_o)`, `U₋ = (Q^{1/4}h_o, Q·h′_e)` of v72 as series in `Q`
  (`cUp`, `cUm`), `Λ` and `𝒮` of v73 (`cLam`, `cSS`);
* `(Q;Q)∞(−Q;Q)∞ = (Q²;Q²)∞`, `(Q;Q²)∞(−Q;Q)∞ = 1`;
* Lemma P37 over `ℂ`, `(ν₀, −Qν₁) = (Q;Q²)∞·U₊` (`t5d_P37`; v73's proof: Euler in the base `Q²`
  and the finite identity (RS) `V73.sum_qChoose_sq_pow`, with absolute convergence in place of the
  `X`-adic topology); Proposition U in the frame, `(Υ₀, −QΥ₁) = −(Q²;Q²)∞·U₋` (`t5d_U`, from
  `V76C.propositionU`);
* the remaining two Casoratians of Lemma P38 (iii) over `ℂ`: `ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞(1 + 2Λ)`
  (`t5d_cas_nu_Psi`) and `Υ₀Ψ₁ − Υ₁Ψ₀ = 2(−Q;Q)∞𝒮` (`t5d_cas_Ups_Psi`). v73's proof: the finite
  Casoratian identity `V73.casoratian_finite`, `Σ (−1)ⁱ(ν_{i+1} − 1) = Λ` and
  `Σ (−1)ⁱΥ′_{i+1} = 𝒮` (a double sum, `t5d_alt`), `Z = Σ Q^{i(i+1)/2}Ψ_i/(Q;Q)_i = 0`
  (`t5d_hasSum_Z`), `L(Υ′)_i = −Q^{i+1}(Q^{i+2};Q)∞`, and the limits of Lemma P38 (ii) over `ℂ`
  from `MockTheta.T5078`;
* **Theorem 76 (d)** (`theorem76_d`) and **Theorem 76** (`theorem76`).

The formal identities of `MockTheta.LemmaP37`, `MockTheta.LemmaP38` are not transferred: their
Laurent series have terms `Q^{−m(m+1)/2}` and quotients by `(Q;Q)_j`, for which
`QSeries.Analytic.LEv` has no rule; the finite parts (RS), `casoratian_finite`,
`two_mul_sum_alt` are reused, the convergent sums are redone with absolute convergence.
-/

@[expose] public section

open Finset Filter Topology
open QSeries.Analytic QSeries.Identities
open scoped QTheory

namespace MockTheta.T5

/-! ### Products and Lemma P37 over `ℂ` -/

section P37

variable {q : ℂ}

lemma t5d_sq (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

/-- `(q;q)∞(−q;q)∞ = (q²;q²)∞`. -/
lemma t5d_qinf_mul (hq : ‖q‖ < 1) :
    qPochhammerInf q q * qPochhammerInf (-q) q = qPochhammerInf (q ^ 2) (q ^ 2) := by
  refine ((hasProd_qPochhammerInf q hq).mul (hasProd_qPochhammerInf (-q) hq)).unique ?_
  convert hasProd_qPochhammerInf (q ^ 2) (t5d_sq hq) using 1
  funext i; ring

/-- `(q;q²)∞(−q;q)∞ = 1`. -/
lemma t5d_qodd_mul (hq : ‖q‖ < 1) : qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) q = 1 := by
  have h := V76C.qinf_split hq
  have hP := V76C.qinf_ne hq hq
  rw [← t5d_qinf_mul hq] at h
  apply mul_left_cancel₀ hP
  linear_combination -h

lemma t5d_c2 (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    nlinarith [ih]

/-- `Σ_{k+m=n} q^k/((q²;q²)_k(q²;q²)_m) = 1/(q;q)_n`, (RS) of v73. -/
lemma t5d_finite (hq : ‖q‖ < 1) (n : ℕ) :
    ∑ x ∈ antidiagonal n, q ^ x.1 / ((q ^ 2; q ^ 2)_x.1 * (q ^ 2; q ^ 2)_x.2) =
      1 / (q; q)_n := by
  have hP : ∀ m, (q ^ 2; q ^ 2)_m ≠ 0 := qPochhammer_self_ne_zero (t5d_sq hq)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : ∀ k ∈ range (n + 1), q ^ k / ((q ^ 2; q ^ 2)_k * (q ^ 2; q ^ 2)_(n - k)) =
      qChoose (q ^ 2) n k * q ^ k / (q ^ 2; q ^ 2)_n := by
    intro k hk
    rw [mem_range] at hk
    rw [div_eq_div_iff (mul_ne_zero (hP k) (hP (n - k))) (hP n),
      ← qChoose_mul_qPochhammer_mul_qPochhammer (q := q ^ 2) (show k ≤ n by omega)]
    ring
  rw [sum_congr rfl e, ← sum_div, (V73.sum_qChoose_sq_pow q n).1, V73.qPoch_sq_split]
  have hm : (-q; q)_n ≠ 0 := by
    intro h
    apply hP n
    rw [V73.qPoch_sq_split, h, mul_zero]
  have := qPochhammer_self_ne_zero hq n
  field_simp

lemma t5d_cnu_nat (q : ℂ) (b : ℕ) :
    V76C.cnu q b = ∑' j : ℕ, (-1) ^ j * q ^ (j ^ 2 + b * j) / (q; q)_j :=
  tsum_congr fun j ↦ by
    rw [show ((j : ℤ) ^ 2 + (b : ℤ) * j) = ((j ^ 2 + b * j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]

/-- `(q;q²)∞·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{2k+b} = ν_b` for `b ∈ {0, 1}` (Lemma P37 over `ℂ`). -/
theorem t5d_nu_eq (hq : ‖q‖ < 1) (b : ℕ) (hb : b ≤ 1) :
    qPochhammerInf q (q ^ 2) * ∑' k : ℕ, (-1) ^ k * q ^ (k ^ 2 + k) / (q; q)_(2 * k + b) =
      V76C.cnu q b := by
  have hq2 := t5d_sq hq
  have hP : ∀ m, (q ^ 2; q ^ 2)_m ≠ 0 := qPochhammer_self_ne_zero hq2
  have hQQ : ∀ m, (q; q)_m ≠ 0 := qPochhammer_self_ne_zero hq
  set F : ℕ × ℕ → ℂ := fun x ↦ (-1) ^ (x.1 + x.2) *
      q ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * b * x.2) /
        ((q ^ 2; q ^ 2)_x.1 * (q ^ 2; q ^ 2)_x.2) with hF
  -- rows: Euler's identity in the base `q²`
  have hrow : ∀ k : ℕ, HasSum (fun m ↦ F (k, m))
      (qPochhammerInf q (q ^ 2) * ((-1) ^ k * q ^ (k ^ 2 + k) / (q; q)_(2 * k + b))) := by
    intro k
    have hE := (hasSum_qPochhammerInf_euler' hq2 (q * (q ^ 2) ^ (k + b))).mul_left
      ((-1) ^ k * q ^ (k ^ 2 + k) / (q ^ 2; q ^ 2)_k)
    have hsplit := V73.qPoch_split q b k hb
    have hO : (q; q ^ 2)_(k + b) ≠ 0 := by
      intro h; apply hQQ (2 * k + b); rw [hsplit, h, zero_mul]
    have hA : qPochhammerInf q (q ^ 2) * ((-1) ^ k * q ^ (k ^ 2 + k) / (q; q)_(2 * k + b)) =
        (-1) ^ k * q ^ (k ^ 2 + k) / (q ^ 2; q ^ 2)_k *
          qPochhammerInf (q * (q ^ 2) ^ (k + b)) (q ^ 2) := by
      rw [qPochhammerInf_eq_qPochhammer_mul q hq2 (k + b), hsplit]
      have := hP k
      field_simp
    rw [hA]
    convert hE using 2 with m
    rw [eulerCoeff, hF]
    dsimp only
    have hc := t5d_c2 m
    have e1 : q ^ (k ^ 2 + k) * ((q ^ 2) ^ m.choose 2 * (q * (q ^ 2) ^ (k + b)) ^ m) =
        q ^ (k ^ 2 + k + m ^ 2 + 2 * k * m + 2 * b * m) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      rw [← hc]; ring
    have := hP k
    have := hP m
    rw [← e1, pow_add (-1 : ℂ)]
    field_simp
  -- the double sum converges absolutely
  set r := ‖q‖
  have hD0 := qPochhammerInf_norm_pos hq2
  set D := qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖
  have hD : Summable F := by
    refine Summable.of_norm_bounded (g := fun x : ℕ × ℕ ↦ r ^ x.1 / D * (r ^ x.2 / D)) ?_
      fun x ↦ ?_
    · exact Summable.mul_of_nonneg
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const D)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const D)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    · rw [hF]
      dsimp only
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow]
      have h1 := qPochhammerInf_norm_le_norm_qPochhammer hq2 x.1
      have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq2 x.2
      have he : r ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * b * x.2) ≤ r ^ x.1 * r ^ x.2 :=
        by
          rw [← pow_add]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      calc r ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * b * x.2) /
            (‖(q ^ 2; q ^ 2)_x.1‖ * ‖(q ^ 2; q ^ 2)_x.2‖)
          ≤ r ^ x.1 * r ^ x.2 / (D * D) := by gcongr
        _ = _ := by ring
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ F x
  -- the antidiagonals
  have hanti : ∀ n : ℕ, ∑ x ∈ antidiagonal n, F x = (-1) ^ n * q ^ (n ^ 2 + b * n) / (q; q)_n := by
    intro n
    have e : ∀ x ∈ antidiagonal n, F x = (-1) ^ n * q ^ (n ^ 2 + b * n) *
        (q ^ (if b = 0 then x.1 else x.2) / ((q ^ 2; q ^ 2)_x.1 * (q ^ 2; q ^ 2)_x.2)) := by
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [hF]
      dsimp only
      subst hx
      have ex : q ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * b * x.2) =
          q ^ ((x.1 + x.2) ^ 2 + b * (x.1 + x.2)) * q ^ (if b = 0 then x.1 else x.2) := by
        rw [← pow_add]
        congr 1
        interval_cases b <;> simp <;> ring
      rw [ex]
      ring
    rw [sum_congr rfl e, ← mul_sum]
    have hs : ∑ x ∈ antidiagonal n, q ^ (if b = 0 then x.1 else x.2) /
        ((q ^ 2; q ^ 2)_x.1 * (q ^ 2; q ^ 2)_x.2) = 1 / (q; q)_n := by
      rw [← t5d_finite hq n]
      interval_cases b
      · simp
      · simp only [one_ne_zero, ↓reduceIte]
        rw [← Finset.Nat.sum_antidiagonal_swap]
        exact sum_congr rfl fun x _ ↦ by simp [mul_comm]
    rw [hs, mul_one_div]
  simp only [hanti] at h2
  rw [t5d_cnu_nat, ← tsum_mul_left, h1.tsum_eq, ← h2.tsum_eq]

/-- `U₊ = (h_e, −Q^{3/4}h′_o)` of v72 as series in `q = Q`: `h_e = Σ_k (−1)ᵏq^{k²+k}/(q;q)_{2k}`,
`Q^{3/4}h′_o = q·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{2k+1}`. -/
noncomputable def cUp (q : ℂ) : ℂ × ℂ :=
  (∑' k : ℕ, (-1) ^ k * q ^ (k ^ 2 + k) / (q; q)_(2 * k),
    -(q * ∑' k : ℕ, (-1) ^ k * q ^ (k ^ 2 + k) / (q; q)_(2 * k + 1)))

/-- `U₋ = (Q^{1/4}h_o, Q·h′_e)` of v72 as series in `q = Q`:
`Q^{1/4}h_o = Σ_k (−1)ᵏq^{(k+1)²}/(q;q)_{2k+1}`, `h′_e = Σ_k (−1)ᵏq^{k²}/(q;q)_{2k}`. -/
noncomputable def cUm (q : ℂ) : ℂ × ℂ :=
  (∑' k : ℕ, (-1) ^ k * q ^ ((k + 1) ^ 2) / (q; q)_(2 * k + 1),
    q * ∑' k : ℕ, (-1) ^ k * q ^ (k ^ 2) / (q; q)_(2 * k))

/-- **Lemma P37** over `ℂ`: `(ν₀, −qν₁) = (q;q²)∞·U₊`. -/
theorem t5d_P37 (hq : ‖q‖ < 1) :
    V76C.cnu q 0 = qPochhammerInf q (q ^ 2) * (cUp q).1 ∧
      -(q * V76C.cnu q 1) = qPochhammerInf q (q ^ 2) * (cUp q).2 := by
  have h0 := t5d_nu_eq hq 0 (by norm_num)
  have h1 := t5d_nu_eq hq 1 le_rfl
  simp only [add_zero, Nat.cast_zero, Nat.cast_one] at h0 h1
  exact ⟨h0.symm, by rw [← h1, cUp]; ring⟩

/-- **Proposition U** in the frame, over `ℂ`: `(Υ₀, −qΥ₁) = −(q²;q²)∞·U₋`. -/
theorem t5d_U (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    V76C.cUps q 0 = -qPochhammerInf (q ^ 2) (q ^ 2) * (cUm q).1 ∧
      -(q * V76C.cUps q 1) = -qPochhammerInf (q ^ 2) (q ^ 2) * (cUm q).2 := by
  obtain ⟨h0, h1⟩ := V76C.propositionU hq0 hq
  exact ⟨by rw [h0, cUm]; ring, by rw [h1, cUm]; ring⟩

end P37

/-! ### `Λ`, `𝒮` and the alternating sums of `N_{i+1}[g]` -/

section Lam

variable {q : ℂ}

/-- `N_i[g] = Σ_{j≥0} (−1)ʲq^{j²+ij}g_j/(q;q)_j` for `i ∈ ℕ`: the terms. -/
noncomputable def t5d_t (q : ℂ) (g : ℕ → ℂ) (i j : ℕ) : ℂ :=
  (-1) ^ j * q ^ (j ^ 2 + i * j) * g j / (q; q)_j

/-- `N_i[g]` for `i ∈ ℕ`. -/
noncomputable def t5d_N (q : ℂ) (g : ℕ → ℂ) (i : ℕ) : ℂ := ∑' j, t5d_t q g i j

/-- `Λ = Σ_{j≥1} (−1)ʲq^{j²+j}/((q;q)_j(1 + qʲ))`. -/
noncomputable def cLam (q : ℂ) : ℂ :=
  ∑' j : ℕ, (-1) ^ (j + 1) * q ^ ((j + 1) ^ 2 + (j + 1)) / ((q; q)_(j + 1) * (1 + q ^ (j + 1)))

/-- `𝒮 = Σ_{j≥1} (−1)ʲq^{j²+j}β_{j−1}/((q;q)_j(1 + qʲ))`. -/
noncomputable def cSS (q : ℂ) : ℂ :=
  ∑' j : ℕ, (-1) ^ (j + 1) * q ^ ((j + 1) ^ 2 + (j + 1)) * V76C.cbeta q j /
    ((q; q)_(j + 1) * (1 + q ^ (j + 1)))

lemma t5d_summable_bd (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ ((j : ℝ) ^ 1 * ‖q‖ ^ j + 2 * ‖q‖ ^ j) / qPochhammerInf ‖q‖ ‖q‖ :=
  ((summable_pow_mul_geometric_of_norm_lt_one 1
    (by rwa [Real.norm_of_nonneg (norm_nonneg q)])).add
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)).div_const _

lemma t5d_norm_t (hq : ‖q‖ < 1) {g : ℕ → ℂ} (hg0 : g 0 = 0)
    (hg : ∀ j, ‖q‖ ^ (j ^ 2) * ‖g j‖ ≤ (j + 2) * ‖q‖ ^ j) (i j : ℕ) :
    ‖t5d_t q g (i + 1) j‖ ≤ ‖q‖ ^ i * (((j : ℝ) ^ 1 * ‖q‖ ^ j + 2 * ‖q‖ ^ j) /
      qPochhammerInf ‖q‖ ‖q‖) := by
  set r := ‖q‖
  have hP := qPochhammerInf_norm_pos hq
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [t5d_t, hg0, mul_zero, zero_div, norm_zero]; positivity
  rw [t5d_t, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow]
  have h1 := qPochhammerInf_norm_le_norm_qPochhammer hq j
  have h2 : r ^ (j ^ 2 + (i + 1) * j) * ‖g j‖ ≤ r ^ i * ((j + 2) * r ^ j) := by
    rw [pow_add, mul_assoc, mul_comm (r ^ (j ^ 2)), mul_assoc]
    refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) ?_
      (by positivity) (by positivity)
    rw [mul_comm]; exact hg j
  calc r ^ (j ^ 2 + (i + 1) * j) * ‖g j‖ / ‖(q; q)_j‖
      ≤ r ^ i * ((j + 2) * r ^ j) / qPochhammerInf r r := by
        gcongr
    _ = _ := by ring

/-- `Σ_{i≥0} (−1)ⁱN_{i+1}[g] = Σ_{j≥1} (−1)ʲq^{j²+j}g_j/((q;q)_j(1 + qʲ))` if `g₀ = 0`. -/
theorem t5d_alt (hq : ‖q‖ < 1) {g : ℕ → ℂ} (hg0 : g 0 = 0)
    (hg : ∀ j, ‖q‖ ^ (j ^ 2) * ‖g j‖ ≤ (j + 2) * ‖q‖ ^ j) :
    HasSum (fun i ↦ (-1) ^ i * t5d_N q g (i + 1))
      (∑' j : ℕ, (-1) ^ (j + 1) * q ^ ((j + 1) ^ 2 + (j + 1)) * g (j + 1) /
        ((q; q)_(j + 1) * (1 + q ^ (j + 1)))) := by
  set r := ‖q‖
  set F : ℕ × ℕ → ℂ := fun x ↦ (-1) ^ x.1 * t5d_t q g (x.1 + 1) x.2 with hF
  have hD : Summable F := by
    refine Summable.of_norm_bounded
      (g := fun x : ℕ × ℕ ↦ r ^ x.1 * (((x.2 : ℝ) ^ 1 * r ^ x.2 + 2 * r ^ x.2) /
        qPochhammerInf r r)) ?_ fun x ↦ ?_
    · exact Summable.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (t5d_summable_bd hq) (fun _ ↦ by positivity)
        (fun _ ↦ div_nonneg (by positivity) (qPochhammerInf_norm_pos hq).le)
    · rw [hF]
      dsimp only
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact t5d_norm_t hq hg0 hg x.1 x.2
  have hrow : ∀ i, HasSum (fun j ↦ F (i, j)) ((-1) ^ i * t5d_N q g (i + 1)) := fun i ↦ by
    have := (hD.prod_factor i).hasSum
    simp only [hF, tsum_mul_left] at this
    exact this
  have h1 := hD.hasSum.prod_fiberwise hrow
  set c : ℕ → ℂ := fun j ↦ if j = 0 then 0 else
    (-1) ^ j * q ^ (j ^ 2 + j) * g j / ((q; q)_j * (1 + q ^ j)) with hc
  have hcol : ∀ j, HasSum (fun i ↦ F (i, j)) (c j) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [hF, hc, t5d_t, hg0, mul_zero, zero_div, ite_true]
      exact hasSum_zero
    have hn : ‖-q ^ j‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hj.ne'
    have hne : (1 : ℂ) + q ^ j ≠ 0 := by
      intro h
      rw [show q ^ j = -1 by linear_combination h, neg_neg, norm_one] at hn
      exact lt_irrefl _ hn
    have := (hasSum_geometric_of_norm_lt_one hn).mul_left
      ((-1) ^ j * q ^ (j ^ 2 + j) * g j / (q; q)_j)
    convert this using 1
    · funext i
      simp only [hF, t5d_t]
      rw [neg_pow (q ^ j) i, ← pow_mul, show j ^ 2 + (i + 1) * j = j ^ 2 + j + j * i by ring,
        pow_add q (j ^ 2 + j)]
      ring
    · simp only [hc, hj.ne', ite_false, sub_neg_eq_add]
      field_simp
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hD.hasSum).prod_fiberwise hcol
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  simp only [range_one, sum_singleton, hc, ite_true, sub_zero, add_eq_zero, one_ne_zero,
    and_false, ite_false] at h3
  rw [h3.tsum_eq]
  convert h1 using 2 with j

lemma t5d_t_zero (q : ℂ) (g : ℕ → ℂ) (i : ℕ) : t5d_t q g i 0 = g 0 := by simp [t5d_t]

lemma t5d_summable (hq : ‖q‖ < 1) {g : ℕ → ℂ}
    (hg : ∀ j, ‖q‖ ^ (j ^ 2) * ‖g j‖ ≤ (j + 2) * ‖q‖ ^ j) (i : ℕ) : Summable (t5d_t q g i) := by
  refine Summable.of_norm_bounded (t5d_summable_bd hq) fun j ↦ ?_
  have h1 := qPochhammerInf_norm_le_norm_qPochhammer hq j
  rw [t5d_t, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, pow_add, mul_comm (‖q‖ ^ (j ^ 2)), mul_assoc]
  calc ‖q‖ ^ (i * j) * (‖q‖ ^ (j ^ 2) * ‖g j‖) / ‖(q; q)_j‖
      ≤ 1 * ((j + 2) * ‖q‖ ^ j) / qPochhammerInf ‖q‖ ‖q‖ :=
        div_le_div₀ (by positivity) (mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) (hg j)
          (by positivity) zero_le_one) (qPochhammerInf_norm_pos hq) h1
    _ = _ := by ring

/-- If `g` and `g'` agree for `j ≥ 1`, then `N_i[g'] = N_i[g] − g₀ + g'₀`. -/
lemma t5d_N_congr {g g' : ℕ → ℂ} {i : ℕ} (hs : Summable (t5d_t q g i))
    (h : ∀ j, g (j + 1) = g' (j + 1)) :
    Summable (t5d_t q g' i) ∧ t5d_N q g' i = t5d_N q g i - g 0 + g' 0 := by
  have e : ∀ j, t5d_t q g i (j + 1) = t5d_t q g' i (j + 1) := fun j ↦ by simp only [t5d_t, h]
  have hs' : Summable (t5d_t q g' i) :=
    (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hs).congr e)
  refine ⟨hs', ?_⟩
  rw [t5d_N, t5d_N, hs.tsum_eq_zero_add, hs'.tsum_eq_zero_add, t5d_t_zero, t5d_t_zero]
  simp only [e]
  ring

lemma t5d_cnu_eq (q : ℂ) (i : ℕ) : V76C.cnu q i = t5d_N q (fun _ ↦ 1) i :=
  tsum_congr fun j ↦ by
    rw [t5d_t, mul_one, show ((j : ℤ) ^ 2 + (i : ℤ) * j) = ((j ^ 2 + i * j : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast]

/-- `Σ_{i≥0} (−1)ⁱ(ν_{i+1} − 1) = Λ`. -/
theorem t5d_hasSum_Lam (hq : ‖q‖ < 1) :
    HasSum (fun i : ℕ ↦ (-1) ^ i * (V76C.cnu q ((i : ℤ) + 1) - 1)) (cLam q) := by
  set g : ℕ → ℂ := fun j ↦ if j = 0 then 0 else 1 with hgd
  have hg : ∀ j, ‖q‖ ^ (j ^ 2) * ‖g j‖ ≤ (j + 2) * ‖q‖ ^ j := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hgd]
    · simp only [hgd, hj.ne', ite_false, norm_one, mul_one]
      calc ‖q‖ ^ (j ^ 2) ≤ 1 * ‖q‖ ^ j :=
            by rw [one_mul]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
        _ ≤ _ := by gcongr; linarith
  have h := t5d_alt hq (g := g) (by simp [hgd]) hg
  have e : ∀ i : ℕ, t5d_N q g (i + 1) = V76C.cnu q ((i : ℤ) + 1) - 1 := fun i ↦ by
    have := (t5d_N_congr (g' := fun _ ↦ 1) (t5d_summable hq hg (i + 1))
      (fun j ↦ by simp [hgd])).2
    rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, t5d_cnu_eq, this]
    simp [hgd]
  simp only [e] at h
  convert h using 1
  exact tsum_congr fun j ↦ by simp [hgd]

/-- `g_j = β_{j−1}`, the weight of `Υ′`. -/
noncomputable def t5d_gb (q : ℂ) (j : ℕ) : ℂ := V76C.cbeta q ((j : ℤ) - 1)

/-- `Υ′_i = N_i[β_{j−1}]`, the bounded companion of `Υ` (v73). -/
noncomputable def cUpsP (q : ℂ) (i : ℕ) : ℂ := t5d_N q (t5d_gb q) i

lemma t5d_gb_zero (q : ℂ) : t5d_gb q 0 = 0 := by simp [t5d_gb, V76C.cbeta]

lemma t5d_gb_bound (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℕ) :
    ‖q‖ ^ (j ^ 2) * ‖t5d_gb q j‖ ≤ (j + 2) * ‖q‖ ^ j := by
  have hr := norm_pos_iff.mpr hq0
  have h := t5_norm_w hq0 hq norm_one ((j : ℤ) - 1)
  rw [← cbeta_eq] at h
  have h1 : ((((j : ℤ) - 1).natAbs : ℕ) : ℝ) + 1 ≤ j + 2 := by
    exact_mod_cast (show ((j : ℤ) - 1).natAbs + 1 ≤ j + 2 by omega)
  have h2 : ‖q‖ ^ (j ^ 2) * ‖q‖ ^ (-zTri ((j : ℤ) - 1)) ≤ ‖q‖ ^ j := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hr.ne']
    refine zpow_le_zpow_right_of_le_one₀ hr hq.le ?_
    have := zTri_mul_two ((j : ℤ) - 1)
    push_cast
    nlinarith
  calc ‖q‖ ^ (j ^ 2) * ‖t5d_gb q j‖
      ≤ ‖q‖ ^ (j ^ 2) * (((((j : ℤ) - 1).natAbs : ℕ) + 1) * ‖q‖ ^ (-zTri ((j : ℤ) - 1))) := by
        gcongr; exact h
    _ ≤ (j + 2) * (‖q‖ ^ (j ^ 2) * ‖q‖ ^ (-zTri ((j : ℤ) - 1))) := by
        rw [mul_left_comm]; gcongr
    _ ≤ _ := by gcongr

/-- `Σ_{i≥0} (−1)ⁱΥ′_{i+1} = 𝒮`. -/
theorem t5d_hasSum_SS (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun i : ℕ ↦ (-1) ^ i * cUpsP q (i + 1)) (cSS q) := by
  have h := t5d_alt hq (t5d_gb_zero q) (t5d_gb_bound hq0 hq)
  convert h using 1
  · rfl
  rw [cSS]
  refine tsum_congr fun j ↦ ?_
  simp only [t5d_gb]
  push_cast
  ring_nf

/-- Euler: `N_k[q^{−j(j+1)/2}] = (q^k;q)∞`. -/
lemma t5d_euler (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (t5d_t q (fun j ↦ q ^ (-zTri j)) k) (qPochhammerInf (q ^ k) q) := by
  convert hasSum_qPochhammerInf_euler' hq (q ^ k) using 1
  funext m
  rw [t5d_t, eulerCoeff]
  have e : q ^ (m ^ 2 + k * m) * q ^ (-zTri m) = q ^ m.choose 2 * (q ^ k) ^ m := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast q (m.choose 2), ← zpow_natCast q (k * m),
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    have := zTri_mul_two (m : ℤ)
    have h2 : ((2 * m.choose 2 + m : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) := by rw [t5d_c2]
    push_cast at h2 ⊢
    apply t5_two
    linarith
  rw [mul_assoc ((-1) ^ m), e]
  ring

/-- `N_i[g] − N_{i+1}[g] = −q^{i+1}N_{i+2}[g_{j+1}]`, as a sum. -/
lemma t5d_shift {g : ℕ → ℂ} {i : ℕ} (hs0 : Summable (t5d_t q g i))
    (hs1 : Summable (t5d_t q g (i + 1))) (hq : ‖q‖ < 1) :
    HasSum (fun m ↦ -q ^ (i + 1) * t5d_t q (fun j ↦ g (j + 1)) (i + 2) m)
      (t5d_N q g i - t5d_N q g (i + 1)) := by
  unfold t5d_N
  have h := hs0.hasSum.sub hs1.hasSum
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, t5d_t_zero, sub_self, sub_zero] at h
  convert h using 1
  funext m
  have h0 := qPochhammer_self_ne_zero hq m
  have h1 := qPochhammer_self_ne_zero hq (m + 1)
  have hP : (q; q)_(m + 1) = (q; q)_m * (1 - q * q ^ m) := by
    simp only [qPochhammer, prod_range_succ]
  rw [hP] at h1
  have h2 : 1 - q * q ^ m ≠ 0 := right_ne_zero_of_mul h1
  have e1 : q ^ ((m + 1) ^ 2 + i * (m + 1)) = q ^ (i + 1) * q ^ (m ^ 2 + (i + 2) * m) := by
    rw [← pow_add]; congr 1; ring
  have e2 : q ^ ((m + 1) ^ 2 + (i + 1) * (m + 1)) =
      q ^ (i + 1) * q ^ (m ^ 2 + (i + 2) * m) * (q * q ^ m) := by
    rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
  simp only [t5d_t, hP, e1, e2, pow_succ (-1 : ℂ) m]
  field_simp
  ring

/-- `L(Υ′)_i = −q^{i+1}(q^{i+2};q)∞`. -/
theorem t5d_L_UpsP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℕ) :
    cUpsP q i - cUpsP q (i + 1) + q ^ (i + 1) * cUpsP q (i + 2) =
      -q ^ (i + 1) * qPochhammerInf (q ^ (i + 2)) q := by
  have hs := t5d_summable hq (t5d_gb_bound hq0 hq)
  have hA := t5d_shift (hs i) (hs (i + 1)) hq
  have hq1 : -q ^ (i + 1) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hq0)
  have hs' : Summable (t5d_t q (fun j ↦ t5d_gb q (j + 1)) (i + 2)) :=
    (hA.summable.mul_left (-q ^ (i + 1))⁻¹).congr fun m ↦ by field_simp
  have hB := (hs'.hasSum.sub (hs (i + 2)).hasSum).unique
    ((t5d_euler hq0 hq (i + 2)).congr_fun fun m ↦ ?_)
  · have e := hA.tsum_eq
    rw [tsum_mul_left] at e
    simp only [cUpsP, t5d_N] at hB e ⊢
    linear_combination -e - q ^ (i + 1) * hB
  · have hw := t5_w_sub (q := q) (ε := 1) (by norm_num) (m : ℤ)
    simp only [t5d_t, t5d_gb, ← cbeta_eq] at hw ⊢
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, show (m : ℤ) - 1 = m - 1 by rfl]
    rw [one_zpow, one_mul] at hw
    rw [← hw]
    ring

lemma t5d_UpsP_zero (q : ℂ) : cUpsP q 0 = V76C.cUps q 0 := by
  rw [cUps_eq, cUpsP, t5d_N, t5_N]
  refine tsum_congr fun j ↦ ?_
  simp only [t5d_t, t5_t, t5d_gb, cbeta_eq, zero_mul, add_zero]
  rw [show ((j : ℤ) ^ 2) = ((j ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

lemma t5d_UpsP_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    cUpsP q 1 = V76C.cUps q 1 - qPochhammerInf q q := by
  have hs := t5d_summable hq (t5d_gb_bound hq0 hq) 1
  have hU := t5_hs_w hq0 hq (ε := 1) norm_one 1
  have h := (hU.hasSum.sub hs.hasSum).unique ((t5d_euler hq0 hq 1).congr_fun fun j ↦ ?_)
  · rw [pow_one] at h
    rw [cUps_eq, cUpsP]
    simp only [t5d_N, t5_N] at h ⊢
    linear_combination -h
  · have hw := t5_w_sub (q := q) (ε := 1) (by norm_num) (j : ℤ)
    simp only [t5d_t, t5_t, t5d_gb, cbeta_eq, one_zpow, one_mul] at hw ⊢
    rw [show (j : ℤ) + 1 - 1 = j by ring, show ((j : ℤ) ^ 2 + j) = ((j ^ 2 + j : ℕ) : ℤ)
      by push_cast; ring, zpow_natCast, ← hw]
    ring

end Lam

/-! ### `Z = 0` and the two Casoratians with `Ψ` (Lemma P38 (iii) over `ℂ`) -/

section Cas2

variable {q : ℂ}

lemma t5d_t5t_nat (q : ℂ) (w : ℤ → ℂ) (i j : ℕ) :
    t5_t q w i j = (-1) ^ j * q ^ (j ^ 2 + i * j) * w ((j : ℤ) + i - 1) / (q; q)_j := by
  rw [t5_t, show ((j : ℤ) ^ 2 + (i : ℤ) * j) = ((j ^ 2 + i * j : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

lemma t5d_choose_id (i j : ℕ) :
    (i + 1).choose 2 + (j ^ 2 + i * j) = (i + j + 1).choose 2 + j.choose 2 := by
  have h1 := t5d_c2 (i + 1)
  have h2 := t5d_c2 (i + j + 1)
  have h3 := t5d_c2 j
  nlinarith

lemma t5d_cs (hq0 : q ≠ 0) (i : ℕ) : q ^ ((i + 1).choose 2) * q ^ (-zTri (i : ℤ)) = 1 := by
  have e : zTri (i : ℤ) = (((i + 1).choose 2 : ℕ) : ℤ) := by
    rw [← zChoose2_natCast]
    have := zTri_mul_two (i : ℤ)
    have := zChoose2_mul_two ((i + 1 : ℕ) : ℤ)
    apply t5_two
    push_cast at *
    linarith
  rw [e, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq0)]

/-- `Z = Σ_{i≥0} q^{i(i+1)/2}Ψ_i/(q;q)_i = 0` (v73). -/
theorem t5d_hasSum_Z (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun i : ℕ ↦ q ^ (i + 1).choose 2 * cPsi q i / (q; q)_i) 0 := by
  set r := ‖q‖
  have hr : 0 < r := norm_pos_iff.mpr hq0
  have hP := qPochhammerInf_norm_pos hq
  set P := qPochhammerInf r r
  have hc : calpha q = t5_w q (-1) := rfl
  set F : ℕ × ℕ → ℂ := fun x ↦
    q ^ (x.1 + 1).choose 2 / (q; q)_x.1 * t5_t q (calpha q) x.1 x.2 with hF
  have hbd : ∀ x : ℕ × ℕ, ‖F x‖ ≤ ((x.1 : ℝ) ^ 1 * r ^ x.1 + 2 * r ^ x.1) / P *
      (((x.2 : ℝ) ^ 1 * r ^ x.2 + 2 * r ^ x.2) / P) := fun x ↦ by
    obtain ⟨i, j⟩ := x
    simp only [hF]
    have hw := t5_norm_w hq0 hq (ε := -1) (by rw [norm_neg, norm_one]) ((j : ℤ) + i - 1)
    rw [← hc] at hw
    have h1 := qPochhammerInf_norm_le_norm_qPochhammer hq i
    have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq j
    have hn : ((((j : ℤ) + i - 1).natAbs : ℕ) : ℝ) + 1 ≤ (i + 2) * (j + 2) := by
      have : ((j : ℤ) + i - 1).natAbs + 1 ≤ (i + 2) * (j + 2) := by
        have : ((j : ℤ) + i - 1).natAbs ≤ i + j + 1 := by omega
        nlinarith
      exact_mod_cast this
    have key : (((i + j : ℕ) : ℤ)) ≤ (((i + 1).choose 2 : ℕ) : ℤ) + ((j : ℤ) ^ 2 + (i : ℤ) * j) +
        -zTri ((j : ℤ) + i - 1) := by
      have h3 := zTri_mul_two ((j : ℤ) + i - 1)
      have h4 : (((2 * (i + 1).choose 2 + (i + 1) : ℕ)) : ℤ) = (((i + 1) ^ 2 : ℕ) : ℤ) := by
        rw [t5d_c2]
      have hj : (0 : ℤ) ≤ (j : ℤ) * ((j : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos j with h | h
        · simp [h]
        · exact mul_nonneg (by positivity) (by omega)
      push_cast at h4 ⊢
      apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 2 by norm_num)
      nlinarith
    have he : r ^ (i + 1).choose 2 * r ^ ((j : ℤ) ^ 2 + (i : ℤ) * j) *
        r ^ (-zTri ((j : ℤ) + i - 1)) ≤ r ^ i * r ^ j := by
      rw [← zpow_natCast r ((i + 1).choose 2), ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne', ← pow_add,
        ← zpow_natCast]
      exact zpow_le_zpow_right_of_le_one₀ hr hq.le key
    rw [t5_t]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
    calc _ = r ^ (i + 1).choose 2 * (r ^ ((j : ℤ) ^ 2 + (i : ℤ) * j) *
          ‖calpha q ((j : ℤ) + i - 1)‖) / (‖(q; q)_i‖ * ‖(q; q)_j‖) := by ring
      _ ≤ r ^ (i + 1).choose 2 * (r ^ ((j : ℤ) ^ 2 + (i : ℤ) * j) *
          (((((j : ℤ) + i - 1).natAbs : ℕ) + 1) * r ^ (-zTri ((j : ℤ) + i - 1)))) / (P * P) := by
          gcongr
      _ = ((((j : ℤ) + i - 1).natAbs : ℕ) + 1) * (r ^ (i + 1).choose 2 *
          r ^ ((j : ℤ) ^ 2 + (i : ℤ) * j) * r ^ (-zTri ((j : ℤ) + i - 1))) / (P * P) := by ring
      _ ≤ ((i + 2) * (j + 2)) * (r ^ i * r ^ j) / (P * P) := by gcongr
      _ = _ := by ring
  have hD : Summable F := Summable.of_norm_bounded
    (Summable.mul_of_nonneg (t5d_summable_bd hq) (t5d_summable_bd hq)
      (fun _ ↦ div_nonneg (by positivity) hP.le) (fun _ ↦ div_nonneg (by positivity) hP.le)) hbd
  have hrow : ∀ i : ℕ, HasSum (fun j ↦ F (i, j)) (q ^ (i + 1).choose 2 * cPsi q i / (q; q)_i) :=
    fun i ↦ by
      have := (t5_hs_w hq0 hq (ε := -1) (by rw [norm_neg, norm_one]) i).hasSum.mul_left
        (q ^ (i + 1).choose 2 / (q; q)_i)
      rw [hF]
      convert this using 1
      · rfl
      rw [show cPsi q i = ∑' b, t5_t q (t5_w q (-1)) i b from rfl]; ring
  have h1 := hD.hasSum.prod_fiberwise hrow
  have hanti : ∀ s : ℕ, ∑ x ∈ antidiagonal s, F x = 0 := by
    intro s
    set K := q ^ (s + 1).choose 2 * calpha q ((s : ℤ) - 1) / (q; q)_s
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Prod.swap_prod_mk]
    have hcs : ∀ k ∈ range (s + 1), F (s - k, k) =
        K * (qChoose q s k * (-1) ^ k * q ^ k.choose 2) := by
      intro k hk
      obtain ⟨i, rfl⟩ : ∃ i, s = i + k := ⟨s - k, by rw [mem_range] at hk; omega⟩
      rw [Nat.add_sub_cancel]
      have hqc := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show k ≤ i + k by omega)
      rw [Nat.add_sub_cancel] at hqc
      have he : q ^ (i + 1).choose 2 * q ^ (k ^ 2 + i * k) =
          q ^ (i + k + 1).choose 2 * q ^ k.choose 2 := by
        rw [← pow_add, ← pow_add, t5d_choose_id]
      have ha : calpha q ((k : ℤ) + i - 1) = calpha q (((i + k : ℕ) : ℤ) - 1) := by
        congr 1; push_cast; ring
      have h0 := qPochhammer_self_ne_zero hq i
      have h0' := qPochhammer_self_ne_zero hq k
      have hq3 : qChoose q (i + k) k ≠ 0 := by
        intro h; apply qPochhammer_self_ne_zero hq (i + k); rw [← hqc, h]; ring
      calc F (i, k) = (-1) ^ k * (q ^ (i + 1).choose 2 * q ^ (k ^ 2 + i * k)) *
            calpha q (((i + k : ℕ) : ℤ) - 1) / ((q; q)_i * (q; q)_k) := by
            simp only [hF, t5d_t5t_nat, ha]; ring
        _ = (-1) ^ k * (q ^ (i + k + 1).choose 2 * q ^ k.choose 2) *
            calpha q (((i + k : ℕ) : ℤ) - 1) / ((q; q)_i * (q; q)_k) := by rw [he]
        _ = _ := by
            simp only [K]
            rw [← hqc]
            field_simp
    rw [sum_congr rfl hcs, ← mul_sum]
    have hq1 := qPochhammer_eq_sum_qChoose (a := (1 : ℂ)) (q := q) (n := s)
    rcases s with _ | s
    · simp [K, calpha, t5_w]
    · rw [← hq1]
      simp [qPochhammer, prod_range_succ']
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ F x
  simp only [hanti] at h2
  rw [← (hasSum_zero.unique h2)] at h1
  exact h1

/-- `A_I = (−1)ᴵq^{I(I+1)/2}Ψ_{I+1} → (−q;q)∞` (`t5_tendsto_Psi`). -/
noncomputable def t5d_A (q : ℂ) (I : ℕ) : ℂ :=
  (-1) ^ I * q ^ zChoose2 ((I : ℤ) + 1) * cPsi q ((I : ℤ) + 1)

lemma t5d_zC (q : ℂ) (I : ℕ) : q ^ zChoose2 ((I : ℤ) + 1) = q ^ ((I + 1).choose 2) := by
  rw [show (I : ℤ) + 1 = ((I + 1 : ℕ) : ℤ) by push_cast; ring, zChoose2_natCast, zpow_natCast]

lemma t5d_bd1 (q : ℂ) (J : ℕ) :
    q ^ (J + 1 + 1).choose 2 * cPsi q ((J : ℤ) + 1 + 1) = (-1) ^ (J + 1) * t5d_A q (J + 1) := by
  have h2 : ((-1 : ℂ) ^ (J + 1)) * (-1) ^ (J + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [t5d_A, t5d_zC]
  push_cast
  linear_combination (-(q ^ (J + 1 + 1).choose 2 * cPsi q ((J : ℤ) + 1 + 1))) * h2

lemma t5d_bd2 (q : ℂ) (J : ℕ) :
    q ^ (J + 1 + 1).choose 2 * cPsi q ((J : ℤ) + 1) = q * (-q) ^ J * t5d_A q J := by
  have h2 : ((-1 : ℂ) ^ J) * (-1) ^ J = 1 := by rw [← mul_pow]; norm_num
  rw [t5d_A, t5d_zC, choose_two_succ' (J + 1), pow_add, neg_pow]
  linear_combination (-(q ^ (J + 1).choose 2 * q ^ (J + 1) * cPsi q ((J : ℤ) + 1))) * h2

lemma t5d_zp (q : ℂ) (i : ℕ) : q ^ ((i : ℤ) + 1) = q ^ (i + 1) := by
  rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

lemma t5d_LPsi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℕ) :
    cPsi q ((i : ℕ) : ℤ) - cPsi q ((i + 1 : ℕ) : ℤ) + q ^ (i + 1) * cPsi q ((i + 2 : ℕ) : ℤ) =
      -2 * (-1) ^ i * q ^ (-zTri (i : ℤ)) * qPochhammerInf (-q) q := by
  have := L_cPsi hq0 hq i
  rw [t5d_zp, zpow_natCast] at this
  push_cast
  exact this

lemma t5d_tendsto_alt {x : ℕ → ℂ} (h : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun J : ℕ ↦ (-1) ^ (J + 1) * x J) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using h

lemma t5d_tendsto_p (hq : ‖q‖ < 1) : Tendsto (fun J : ℕ ↦ q * (-q) ^ J) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [norm_neg])).const_mul q

/-- **Lemma P38 (iii)** over `ℂ`, second Casoratian: `ν₀Ψ₁ − ν₁Ψ₀ = (−q;q)∞(1 + 2Λ)`. -/
theorem t5d_cas_nu_Psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    V76C.cnu q 0 * cPsi q 1 - V76C.cnu q 1 * cPsi q 0 =
      qPochhammerInf (-q) q * (1 + 2 * cLam q) := by
  set M := qPochhammerInf (-q) q
  set c := V76C.cnu q 0 * cPsi q 1 - V76C.cnu q 1 * cPsi q 0
  set Y : ℕ → ℂ := fun i ↦ V76C.cnu q i with hY
  set Z : ℕ → ℂ := fun i ↦ cPsi q i with hZ
  set s : ℕ → ℂ := fun i ↦ -2 * (-1) ^ i * q ^ (-zTri (i : ℤ)) * M with hs
  have hLY : ∀ i, Y i - Y (i + 1) + q ^ (i + 1) * Y (i + 2) = (fun _ ↦ (0 : ℂ)) i := fun i ↦ by
    have := L_cnu hq0 hq i
    rw [t5d_zp] at this
    simp only [hY]; push_cast; exact this
  have hLZ : ∀ i, Z i - Z (i + 1) + q ^ (i + 1) * Z (i + 2) = s i := fun i ↦ t5d_LPsi hq0 hq i
  have hb1 : ∀ J : ℕ, q ^ (J + 1 + 1).choose 2 * Z (J + 1 + 1) = (-1) ^ (J + 1) * t5d_A q (J + 1) :=
    fun J ↦ by simp only [hZ]; push_cast; exact t5d_bd1 q J
  have hb2 : ∀ J : ℕ, q ^ (J + 1 + 1).choose 2 * Z (J + 1) = q * (-q) ^ J * t5d_A q J :=
    fun J ↦ by simp only [hZ]; push_cast; exact t5d_bd2 q J
  have key : ∀ J : ℕ, c = 2 * M * ∑ i ∈ range (J + 1), (-1) ^ i * (Y (i + 1) - 1) + M +
      (-1) ^ (J + 1) * (Y (J + 1) * t5d_A q (J + 1) - M) -
        Y (J + 1 + 1) * (q * (-q) ^ J) * t5d_A q J := fun J ↦ by
    have h := V73.casoratian_finite q Y Z (fun _ ↦ 0) s hLY hLZ (J + 1)
    have hterm : ∀ i ∈ range (J + 1),
        q ^ ((i + 1).choose 2) * ((fun _ ↦ (0 : ℂ)) i * Z (i + 1) - s i * Y (i + 1)) =
          2 * M * ((-1) ^ i * (Y (i + 1) - 1)) + 2 * M * (-1) ^ i := fun i _ ↦ by
      have hc := t5d_cs hq0 i
      simp only [hs]
      linear_combination (2 * M * (-1) ^ i * Y (i + 1)) * hc
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum] at h
    have halt := V73.two_mul_sum_alt (R := ℂ) (J + 1)
    have e : c = Y 0 * Z 1 - Y 1 * Z 0 := by simp [c, hY, hZ]
    rw [e, h]
    linear_combination M * halt + Y (J + 1) * hb1 J - Y (J + 1 + 1) * hb2 J
  have hL : HasSum (fun i ↦ (-1) ^ i * (Y (i + 1) - 1)) (cLam q) :=
    (t5d_hasSum_Lam hq).congr_fun fun i ↦ by simp [hY]
  have hS := (hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hA : Tendsto (t5d_A q) atTop (𝓝 M) := t5_tendsto_Psi hq0 hq
  have hν : Tendsto Y atTop (𝓝 1) := t5_tendsto_nu hq0 hq
  have hν1 := hν.comp (tendsto_add_atTop_nat 1)
  have hν2 := hν.comp (tendsto_add_atTop_nat 2)
  have hT1 := t5d_tendsto_alt (by
    simpa using (hν1.mul (hA.comp (tendsto_add_atTop_nat 1))).sub_const M :
    Tendsto (fun J : ℕ ↦ Y (J + 1) * t5d_A q (J + 1) - M) atTop (𝓝 0))
  have hT2 : Tendsto (fun J : ℕ ↦ Y (J + 1 + 1) * (q * (-q) ^ J) * t5d_A q J) atTop (𝓝 0) := by
    simpa using (hν2.mul (t5d_tendsto_p hq)).mul hA
  have hlim := (((hS.const_mul (2 * M)).add_const M).add hT1).sub hT2
  have hc := hlim.congr (f₂ := fun _ ↦ c) fun J ↦ (key J).symm
  rw [tendsto_nhds_unique tendsto_const_nhds hc]
  ring

/-- `Υ′_{I+1} → 0`: `|Υ′_{I+1}| ≤ C|q|^I`. -/
lemma t5d_tendsto_UpsP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (fun I : ℕ ↦ cUpsP q (I + 1)) atTop (𝓝 0) := by
  have hB := t5d_summable_bd hq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun I : ℕ ↦ ‖q‖ ^ I * ∑' j : ℕ, ((j : ℝ) ^ 1 * ‖q‖ ^ j + 2 * ‖q‖ ^ j) /
      qPochhammerInf ‖q‖ ‖q‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const _
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ ?_) h0
  exact tsum_of_norm_bounded (hB.hasSum.mul_left _)
    (t5d_norm_t hq (t5d_gb_zero q) (t5d_gb_bound hq0 hq) I)

/-- **Lemma P38 (iii)** over `ℂ`, third Casoratian: `Υ₀Ψ₁ − Υ₁Ψ₀ = 2(−q;q)∞𝒮`. -/
theorem t5d_cas_Ups_Psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    V76C.cUps q 0 * cPsi q 1 - V76C.cUps q 1 * cPsi q 0 = 2 * qPochhammerInf (-q) q * cSS q := by
  set M := qPochhammerInf (-q) q
  set P := qPochhammerInf q q
  set c := V76C.cUps q 0 * cPsi q 1 - V76C.cUps q 1 * cPsi q 0
  set Y : ℕ → ℂ := cUpsP q with hY
  set Z : ℕ → ℂ := fun i ↦ cPsi q i with hZ
  set z : ℕ → ℂ := fun i ↦ q ^ (i + 1).choose 2 * cPsi q i / (q; q)_i with hz
  set r : ℕ → ℂ := fun i ↦ -q ^ (i + 1) * qPochhammerInf (q ^ (i + 2)) q with hr
  set s : ℕ → ℂ := fun i ↦ -2 * (-1) ^ i * q ^ (-zTri (i : ℤ)) * M with hs
  have hLY : ∀ i, Y i - Y (i + 1) + q ^ (i + 1) * Y (i + 2) = r i := t5d_L_UpsP hq0 hq
  have hLZ : ∀ i, Z i - Z (i + 1) + q ^ (i + 1) * Z (i + 2) = s i := fun i ↦ t5d_LPsi hq0 hq i
  have hb1 : ∀ J : ℕ, q ^ (J + 1 + 1).choose 2 * Z (J + 1 + 1) = (-1) ^ (J + 1) * t5d_A q (J + 1) :=
    fun J ↦ by simp only [hZ]; push_cast; exact t5d_bd1 q J
  have hb2 : ∀ J : ℕ, q ^ (J + 1 + 1).choose 2 * Z (J + 1) = q * (-q) ^ J * t5d_A q J :=
    fun J ↦ by simp only [hZ]; push_cast; exact t5d_bd2 q J
  have key : ∀ J : ℕ, c = -P * ∑ i ∈ range (J + 1), z (i + 1) - P * Z 0 +
      2 * M * ∑ i ∈ range (J + 1), (-1) ^ i * Y (i + 1) +
      (-1) ^ (J + 1) * Y (J + 1) * t5d_A q (J + 1) -
        Y (J + 1 + 1) * (q * (-q) ^ J) * t5d_A q J := fun J ↦ by
    have h := V73.casoratian_finite q Y Z r s hLY hLZ (J + 1)
    have hterm : ∀ i ∈ range (J + 1),
        q ^ ((i + 1).choose 2) * (r i * Z (i + 1) - s i * Y (i + 1)) =
          -P * z (i + 1) + 2 * M * ((-1) ^ i * Y (i + 1)) := fun i _ ↦ by
      have hc := t5d_cs hq0 i
      have hPi : P = (q; q)_(i + 1) * qPochhammerInf (q ^ (i + 2)) q := by
        change qPochhammerInf q q = _
        rw [qPochhammerInf_eq_qPochhammer_mul q hq (i + 1), ← pow_succ']
      have hne := qPochhammer_self_ne_zero hq (i + 1)
      have hzz : P * z (i + 1) = qPochhammerInf (q ^ (i + 2)) q * q ^ (i + 1).choose 2 *
          q ^ (i + 1) * Z (i + 1) := by
        simp only [hz, hZ]
        rw [hPi, choose_two_succ' (i + 1), pow_add q ((i + 1).choose 2) (i + 1)]
        field_simp
      simp only [hr, hs]
      linear_combination hzz + (2 * M * (-1) ^ i * Y (i + 1)) * hc
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum] at h
    have e0 : Y 0 = V76C.cUps q 0 := t5d_UpsP_zero q
    have e1 : Y 1 = V76C.cUps q 1 - P := t5d_UpsP_one hq0 hq
    have e : c = Y 0 * Z 1 - Y 1 * Z 0 - P * Z 0 := by
      rw [e0, e1]; simp only [c, hZ]; push_cast; ring
    rw [e, h]
    linear_combination Y (J + 1) * hb1 J - Y (J + 1 + 1) * hb2 J
  have hZs := (hasSum_nat_add_iff' 1).mpr (t5d_hasSum_Z hq0 hq)
  simp only [range_one, sum_singleton, zero_sub] at hZs
  have hS1 := hZs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hS2 := (t5d_hasSum_SS hq0 hq).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hA : Tendsto (t5d_A q) atTop (𝓝 M) := t5_tendsto_Psi hq0 hq
  have hY1 : Tendsto (fun J : ℕ ↦ Y (J + 1)) atTop (𝓝 0) := t5d_tendsto_UpsP hq0 hq
  have hY2 := hY1.comp (tendsto_add_atTop_nat 1)
  have hT1 : Tendsto (fun J : ℕ ↦ (-1) ^ (J + 1) * Y (J + 1) * t5d_A q (J + 1)) atTop (𝓝 0) := by
    simpa [mul_assoc] using (t5d_tendsto_alt hY1).mul (hA.comp (tendsto_add_atTop_nat 1))
  have hT2 : Tendsto (fun J : ℕ ↦ Y (J + 1 + 1) * (q * (-q) ^ J) * t5d_A q J) atTop (𝓝 0) := by
    simpa using (hY2.mul (t5d_tendsto_p hq)).mul hA
  have hlim := ((((hS1.const_mul (-P)).sub_const (P * Z 0)).add (hS2.const_mul (2 * M))).add
    hT1).sub hT2
  have hc := hlim.congr (f₂ := fun _ ↦ c) fun J ↦ (key J).symm
  have hz0' : q ^ (0 + 1).choose 2 * cPsi q ((0 : ℕ) : ℤ) / (q; q)_0 = Z 0 := by
    simp [hZ, qPochhammer]
  rw [tendsto_nhds_unique tendsto_const_nhds hc, hz0']
  ring

end Cas2

/-! ### Theorem 76 (d) and the whole of Theorem 76 -/

section Main

variable {Q : ℂ}

/-- The frame components of `(G₀, G₋₁)` for `Ψ* = Ψ + aν + bΥ`:
`(G₀, G₋₁) = X_a·U₊ + (Y + ½b(Q;Q)∞)·U₋`, `X_a = 𝒮/(Q²;Q²)∞ − ½a(Q;Q²)²∞`,
`Y = (−Q;Q)∞(½ + Λ)`. -/
theorem t5d_frame (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (a b : ℂ) (G : ℤ → ℂ)
    (hG : ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q)) :
    (G 0, G (-1)) =
      (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) - a / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) • cUp Q +
        (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q) + b / 2 * qPochhammerInf Q Q) • cUm Q := by
  set M := qPochhammerInf (-Q) Q
  set P := qPochhammerInf Q Q
  have hM : M ≠ 0 := V76C.qinf_ne hQ (by rwa [norm_neg])
  have hP : P ≠ 0 := V76C.qinf_ne hQ hQ
  have hO : qPochhammerInf Q (Q ^ 2) = M⁻¹ := eq_inv_of_mul_eq_one_left (t5d_qodd_mul hQ)
  have hQ2 : qPochhammerInf (Q ^ 2) (Q ^ 2) = P * M := (t5d_qinf_mul hQ).symm
  obtain ⟨p1, p2⟩ := t5d_P37 hQ
  obtain ⟨u1, u2⟩ := t5d_U hQ0 hQ
  rw [hQ2] at u1 u2
  have hW := t5_W_zero hQ0 hQ
  simp only [t5_W, zero_add] at hW
  have c2 := t5d_cas_nu_Psi hQ0 hQ
  have c3 := t5d_cas_Ups_Psi hQ0 hQ
  set n0 := V76C.cnu Q 0
  set n1 := V76C.cnu Q 1
  set y0 := V76C.cUps Q 0
  set y1 := V76C.cUps Q 1
  set f0 := cPsi Q 0
  set f1 := cPsi Q 1
  have hΨ0 : P * f0 = -2 * M * cSS Q * n0 + M * (1 + 2 * cLam Q) * y0 := by
    linear_combination (-n0) * c3 + y0 * c2 - f0 * hW
  have hΨ1 : P * f1 = -2 * M * cSS Q * n1 + M * (1 + 2 * cLam Q) * y1 := by
    linear_combination (-n1) * c3 + y1 * c2 - f1 * hW
  have hUp1 : (cUp Q).1 = M * n0 := by
    calc (cUp Q).1 = (qPochhammerInf Q (Q ^ 2) * M) * (cUp Q).1 := by
          rw [t5d_qodd_mul hQ, one_mul]
      _ = M * n0 := by rw [p1]; ring
  have hUp2 : (cUp Q).2 = -(Q * M * n1) := by
    calc (cUp Q).2 = (qPochhammerInf Q (Q ^ 2) * M) * (cUp Q).2 := by
          rw [t5d_qodd_mul hQ, one_mul]
      _ = -(Q * M * n1) := by rw [mul_comm _ M, mul_assoc, ← p2]; ring
  have hPM : P * M ≠ 0 := mul_ne_zero hP hM
  have hUm1 : (cUm Q).1 = -y0 / (P * M) := by
    rw [eq_div_iff hPM]; linear_combination u1
  have hUm2 : (cUm Q).2 = Q * y1 / (P * M) := by
    rw [eq_div_iff hPM]; linear_combination u2
  have hG0 : G 0 = -(f0 + a * n0 + b * y0) / (2 * M) := by
    rw [hG 0, show zChoose2 0 = 0 by decide]; simp [f0, n0, y0]
  have hG1 : G (-1) = Q * (f1 + a * n1 + b * y1) / (2 * M) := by
    rw [hG (-1), show zChoose2 (-1) = 1 by decide]; simp [f1, n1, y1]
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, hG0, hG1, hUp1, hUp2, hUm1, hUm2, hQ2, hO]
  clear_value M P n0 n1 y0 y1 f0 f1
  simp only [smul_eq_mul]
  congr 1
  · field_simp
    linear_combination -hΨ0
  · field_simp
    linear_combination hΨ1

/-- **Theorem 76 (d)** (v78): the solutions of (R) with both expansions are those with
`Ψ* = Ψ + a·ν` (`b = 0`), and for them `(G₀, G₋₁) = X_a·U₊ + Y·U₋` with
`Y = (−Q;Q)∞(½ + Λ)` for every `a` and `X_a = 𝒮/(Q²;Q²)∞ − ½a(Q;Q²)²∞`. For the solution `G`
with `Ψ* = Ψ + a·ν + b·Υ`:

* `G` has the expansion of `F` at `z → 0` (Theorem 76 (b)), and the expansion of the other half
  at `z → ∞` if and only if `b = 0` (the first statement, `theorem76_d_first`);
* if `b = 0`, then `(G₀, G₋₁) = X_a·U₊ + Y·U₋`;
* for every `b`, `(G₀, G₋₁) = X_a·U₊ + (Y + ½b(Q;Q)∞)·U₋` (the last line of v78's proof).

Scope: over `ℂ`, `0 < |Q| < 1`; expansions as in `theorem76_b`, `theorem76_c`. `U₊ = (h_e,
−Q^{3/4}h′_o)`, `U₋ = (Q^{1/4}h_o, Q·h′_e)` of v72 written as series in `Q` (`cUp`, `cUm`:
`h_e = Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k}`, `Q^{3/4}h′_o = Q·Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k+1}`,
`Q^{1/4}h_o = Σ_k (−1)ᵏQ^{(k+1)²}/(Q;Q)_{2k+1}`, `h′_e = Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{2k}`); `Λ` and
`𝒮` of v73 (`cLam`, `cSS`, with `β_{j−1}` = `V76C.cbeta Q (j − 1)`). The proof is v78's: Lemma
P37 (`t5d_P37`), Proposition U (`t5d_U`, from `V76C.propositionU`) and the three Casoratians of
Lemma P38 (iii) (`t5_W_zero`, `t5d_cas_nu_Psi`, `t5d_cas_Ups_Psi`), all over `ℂ`, and
`(Q;Q²)∞(−Q;Q)∞ = 1`, `(Q;Q)∞(−Q;Q)∞ = (Q²;Q²)∞`. No hypotheses beyond the addendum's.
[formalises: v78 Theorem 76 (d)] -/
theorem theorem76_d (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (a b : ℂ) (G : ℤ → ℂ)
    (hG : ∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) / (2 * qPochhammerInf (-Q) Q)) :
    ((∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ,
      ‖G i - ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i)) ∧
    ((∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
      ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ↔ b = 0)) ∧
    (b = 0 → (G 0, G (-1)) =
      (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) - a / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) • cUp Q +
        (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q)) • cUm Q) ∧
    (G 0, G (-1)) =
      (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) - a / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) • cUp Q +
        (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q) + b / 2 * qPochhammerInf Q Q) • cUm Q := by
  have hF := t5d_frame hQ0 hQ a b G hG
  refine ⟨theorem76_d_first hQ0 hQ a b G hG, fun hb ↦ ?_, hF⟩
  rw [hF, hb, zero_div, zero_mul, add_zero]

/-- **Theorem 76** (v78), all of (a)–(d), for `0 < |Q| < 1`:

* (a) `L(ν) = L(Υ) = 0`, `L(Ψ) = σ`, the Casoratian of `ν`, `Υ`, and: `G` solves (R) if and only
  if `Ψ*` solves `L(Ψ*) = σ`, that is `Ψ* = Ψ + a·ν + b·Υ`, so the solutions of (R) are
  `G_i = −(−1)ⁱQ^{i(i−1)/2}·Ψ*_{−i}/(2(−Q;Q)∞)` (`theorem76_a`);
* (b) every solution of (R) has the expansion of `F` at `z → 0` (`theorem76_b`);
* (c) `z_iG_i = −½ + (−1)ⁱbJ₁/(2(−Q;Q)∞) + O(|Q|^{|i|})` at `z → ∞`; for `b = 0` the expansion of
  the other half; for `b ≠ 0` none (`theorem76_c`);
* (d) both expansions if and only if `b = 0`, and then `(G₀, G₋₁) = X_a·U₊ + Y·U₋`
  (`theorem76_d`).

Scope: over `ℂ`, `Q ≠ 0`, `‖Q‖ < 1`; the scopes of `theorem76_a`–`theorem76_d` (expansions with
explicit constants for all `i ∈ ℕ`; "no expansion in powers of `1/z`" as the absence of a limit of
`z_{−I}G_{−I}`; `U_±` of v72 as series in `Q`). No hypotheses beyond the addendum's.
[formalises: v78 Theorem 76] -/
theorem theorem76 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    ((∀ i : ℤ, V76C.cnu Q i - V76C.cnu Q (i + 1) + Q ^ (i + 1) * V76C.cnu Q (i + 2) = 0 ∧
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
          (2 * qPochhammerInf (-Q) Q))) ∧
    (∀ G : ℤ → ℂ, (∀ i : ℤ, G (i + 2) + Q ^ (i + 1) * G (i + 1) + Q ^ i * G i = 1) →
      ∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ,
        ‖G i - ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i)) ∧
    (∀ (a b : ℂ) (G : ℤ → ℂ), (∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) /
        (2 * qPochhammerInf (-Q) Q)) →
      (∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
        (-(1 / 2) + (-1) ^ I * (b * qPochhammerInf Q Q / (2 * qPochhammerInf (-Q) Q)))‖ ≤
          C * ‖Q‖ ^ I) ∧
      (b = 0 → ∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
        ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ∧
      (b ≠ 0 → ¬ ∃ d : ℂ,
        Tendsto (fun I : ℕ ↦ (-Q ^ (-(I : ℤ))) * G (-(I : ℤ))) atTop (𝓝 d))) ∧
    (∀ (a b : ℂ) (G : ℤ → ℂ), (∀ i, G i = -(-1) ^ i * Q ^ zChoose2 i *
      (cPsi Q (-i) + a * V76C.cnu Q (-i) + b * V76C.cUps Q (-i)) /
        (2 * qPochhammerInf (-Q) Q)) →
      ((∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ,
        ‖G i - ∑ n ∈ range N, cF Q n * (-Q ^ i) ^ n‖ ≤ C * ‖Q‖ ^ (N * i)) ∧
      ((∀ N : ℕ, ∃ C : ℝ, ∀ I : ℕ, ‖(-Q ^ (-(I : ℤ))) * G (-(I : ℤ)) -
        ∑ n ∈ range N, cH Q n * ((-Q ^ (-(I : ℤ)))⁻¹) ^ n‖ ≤ C * ‖Q‖ ^ (N * I)) ↔ b = 0)) ∧
      (b = 0 → (G 0, G (-1)) =
        (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) - a / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) •
          cUp Q + (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q)) • cUm Q) ∧
      (G 0, G (-1)) =
        (cSS Q / qPochhammerInf (Q ^ 2) (Q ^ 2) - a / 2 * qPochhammerInf Q (Q ^ 2) ^ 2) •
          cUp Q + (qPochhammerInf (-Q) Q * (1 / 2 + cLam Q) + b / 2 * qPochhammerInf Q Q) •
            cUm Q) :=
  ⟨theorem76_a hQ0 hQ, fun G hG N ↦ theorem76_b hQ0 hQ G hG N,
    fun a b G hG ↦ theorem76_c hQ0 hQ a b G hG, fun a b G hG ↦ theorem76_d hQ0 hQ a b G hG⟩

end Main

end MockTheta.T5
