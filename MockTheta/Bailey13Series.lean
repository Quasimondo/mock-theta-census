module

public import MockTheta.Bailey13
public import MockTheta.Durfee
public import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
import Mathlib.Tactic

/-!
# The infinite sums of v132 and v134: Theorems 127 and 129 in formal Laurent series

In `K⸨X⸩` with a base `q` (`v(q) = exp(−d)`, `d > 0`): if `B_n(α) = (q)_{2n}·b_n` for all `n` and
`v(α_j) ≤ 1`, then `(q)∞·Σ_n q^{n²}b_n = Σ_j q^{j²}α_j` (v132 §3 Step 3), by the Durfee rectangle
identity `cauchyQ`. With it: Theorem 127 (ii)–(iv) of v132 (`r = X`, `Q = X²`) and
Theorem 129 (iii), (iv) of v134 (`Q = X`), the products by Jacobi's triple product.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.Bailey13

open MockTheta.V73 MockTheta.V152 MockTheta.Theorem31

variable {K : Type*} [Field K]

/-- The double family of v132 §3 Step 3: `F(j, m) = α_j q^{(m+j)²}/((q)_m (q)_{m+2j})`. -/
noncomputable def bp_F (q : K⸨X⸩) (α : ℕ → K⸨X⸩) (x : ℕ × ℕ) : K⸨X⸩ :=
  α x.1 * q ^ ((x.2 + x.1) ^ 2) / ((q; q)_x.2 * (q; q)_(x.2 + 2 * x.1))

lemma bp_summable_F {q : K⸨X⸩} {d : ℤ} (hB : IsBase q d) {α : ℕ → K⸨X⸩}
    (hα : ∀ j, Valued.v (α j) ≤ 1) : Summable (bp_F q α) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℕ | (((x.2 + x.1) ^ 2 : ℕ) : ℤ) < D}.Finite := by
    refine ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_prod, Set.mem_Iio]
    have h1 : x.2 + x.1 ≤ (x.2 + x.1) ^ 2 := by nlinarith
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  rw [bp_F, map_div₀, map_mul, map_mul, hB.v_poch, hB.v_poch, mul_one, div_one, hB.v_pow]
  calc Valued.v (α x.1) * exp (-(d * (((x.2 + x.1) ^ 2 : ℕ) : ℤ)))
      ≤ 1 * exp (-(d * (((x.2 + x.1) ^ 2 : ℕ) : ℤ))) := by gcongr; exact hα _
    _ ≤ exp (-D) := by
      rw [one_mul, exp_le_exp]
      have := hB.1
      nlinarith

lemma bp_hasSum_F_row {q : K⸨X⸩} {d : ℤ} (hB : IsBase q d) (α : ℕ → K⸨X⸩) (j : ℕ) :
    HasSum (fun m ↦ bp_F q α (j, m)) (q ^ (j ^ 2) * α j / (q; q)_∞) := by
  have h := (cauchyQ hB (2 * j)).mul_left (q ^ (j ^ 2) * α j)
  convert h using 1
  · funext m
    simp only [bp_F]
    rw [show (m + j) ^ 2 = j ^ 2 + (m ^ 2 + m * (2 * j)) by ring, pow_add]
    have := hB.poch_ne_zero m
    have := hB.poch_ne_zero (m + 2 * j)
    field_simp
  · ring

lemma bp_sum_F_antidiag {q : K⸨X⸩} {d : ℤ} (hB : IsBase q d) (α : ℕ → K⸨X⸩) (n : ℕ) :
    ∑ x ∈ antidiagonal n, bp_F q α (x.1, x.2) =
      q ^ (n ^ 2) * (bp_B q α n / (q; q)_(2 * n)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bp_B, sum_div, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := by simp at hj; omega
  simp only [bp_F]
  have hc := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (n := 2 * n) (k := n - j)
    (by omega)
  rw [show 2 * n - (n - j) = n + j by omega] at hc
  rw [show n - j + j = n by omega, show n - j + 2 * j = n + j by omega]
  have := hB.poch_ne_zero (n - j)
  have := hB.poch_ne_zero (n + j)
  have h2n := hB.poch_ne_zero (2 * n)
  have : qChoose q (2 * n) (n - j) ≠ 0 := fun h ↦ h2n (by rw [← hc, h]; ring)
  rw [← hc]
  field_simp

/-- **The limiting Bailey transformation** (v132 §3 Step 3): if `v(α_j) ≤ 1` and
`Σ_j q^{j²}α_j = T`, then `Σ_n q^{n²}·B_n(α)/(q)_{2n} = T/(q)∞`. -/
theorem bp_limit {q : K⸨X⸩} {d : ℤ} (hB : IsBase q d) {α : ℕ → K⸨X⸩}
    (hα : ∀ j, Valued.v (α j) ≤ 1) {T : K⸨X⸩} (hT : HasSum (fun j ↦ q ^ (j ^ 2) * α j) T) :
    HasSum (fun n ↦ q ^ (n ^ 2) * (bp_B q α n / (q; q)_(2 * n))) (T / (q; q)_∞) := by
  have hS := (bp_summable_F hB hα).hasSum
  have hrow := hS.prod_fiberwise fun j ↦ bp_hasSum_F_row hB α j
  have hT' := hT.div_const ((q; q)_∞)
  have heq := hrow.unique hT'
  rw [heq] at hS
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  convert hsig using 1
  funext n
  rw [← bp_sum_F_antidiag hB α n]
  exact (Finset.sum_coe_sort _ _).symm

/-- A sum over `ℕ` whose terms are `f(n) + f(−n)` for `n ≥ 1` and `f(0)` for `n = 0` has the
sum of `f` over `ℤ`. -/
lemma bp_hasSum_sym {f : ℤ → K⸨X⸩} {a : K⸨X⸩} (hf : HasSum f a) {g : ℕ → K⸨X⸩}
    (hg0 : g 0 = f 0) (hg : ∀ n, 1 ≤ n → g n = f n + f (-(n : ℤ))) : HasSum g a := by
  have h := hf.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (f 0))
  rw [add_sub_cancel_right] at h
  convert h using 1
  funext n
  rcases n with _ | n
  · simp [hg0]
  · rw [hg _ (by omega)]; simp

/-! ### The setting `r = X`, `Q = X²` -/

lemma bp_v_zpow (z : ℤ) : Valued.v ((pp : K⸨X⸩) ^ z) = exp (-z) := by
  rw [map_zpow₀, v_pp, ← exp_zsmul]; simp

lemma bp_isBase2 : IsBase ((pp : K⸨X⸩) ^ 2) 2 := ⟨by norm_num, by rw [v_pp_pow]; norm_num⟩

lemma bp_gen_pp : bp_Gen (pp : K⸨X⸩) := by
  refine ⟨pp_ne_zero, fun j hj h ↦ ?_⟩
  have := congrArg Valued.v h
  rw [v_pp_pow, map_one, ← exp_zero, exp_inj] at this
  omega

lemma bp_v_s (m : ℤ) : Valued.v (bp_s m : K⸨X⸩) = 1 := by
  rw [bp_s, map_zpow₀, Valuation.map_neg, map_one, one_zpow]

lemma bp_v_P (a b c m : ℤ) :
    Valued.v (bp_P (pp : K⸨X⸩) a b c m) = exp (-((a * m ^ 2 + b * m + c) / 2)) := by
  rw [bp_P, bp_v_zpow]

lemma bp_v_sP_le {σ a b c m : ℤ} (h : 0 ≤ a * m ^ 2 + b * m + c) :
    Valued.v (bp_s σ * bp_P (pp : K⸨X⸩) a b c m) ≤ 1 := by
  rw [map_mul, bp_v_s, one_mul, bp_v_P, ← exp_zero, exp_le_exp]
  have := Int.ediv_nonneg h (by norm_num : (0 : ℤ) ≤ 2)
  omega

lemma bp_v_sub_le {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x - y) ≤ 1 :=
  Valuation.map_sub_le _ hx hy

lemma bp_summable_θ {σ a b c : ℤ} (ha : 0 < a) :
    Summable (fun n : ℤ ↦ bp_s (n + σ) * bp_P (pp : K⸨X⸩) a b c n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set R : ℤ := 2 * (2 * D + 2) + b ^ 2 - 2 * c + 1
  have hfin : {n : ℤ | (a * n ^ 2 + b * n + c) / 2 < D}.Finite := by
    refine (Set.finite_Icc (-R) R).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq] at hn
    have h1 : a * n ^ 2 + b * n + c < 2 * D + 2 := by omega
    have h2 : n ^ 2 < R := by nlinarith [sq_nonneg (n + b)]
    simp only [Set.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (n + 1), sq_nonneg (n - 1)]
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_lt] at hn
  rw [map_mul, bp_v_s, one_mul, bp_v_P, exp_le_exp]
  omega

/-! ### Theorem 127 (ii), (iii) -/

/-- `β_n = (−r; Q)_n/(Q)_{2n}` with `r = X`, `Q = X²`. -/
noncomputable def bp_β (n : ℕ) : K⸨X⸩ :=
  qPochhammer (-pp) ((pp : K⸨X⸩) ^ 2) n / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * n)

/-- `Σ_n Q^{e(n)}β_n`; `S_c` is the case `e(n) = n² + cn`. -/
noncomputable def bp_Sum (e : ℕ → ℕ) : K⸨X⸩ := ∑' n : ℕ, ((pp : K⸨X⸩) ^ 2) ^ e n * bp_β n

/-- `A = Σ_{n∈ℤ} s_n r^{n(7n−1)/2}`. -/
noncomputable def bp_A : K⸨X⸩ := ∑' n : ℤ, bp_s n * bp_P (pp : K⸨X⸩) 7 (-1) 0 n

/-- `B = r·Σ_{n∈ℤ} s_n r^{n(7n−5)/2}`. -/
noncomputable def bp_Bθ : K⸨X⸩ := pp * ∑' n : ℤ, bp_s n * bp_P (pp : K⸨X⸩) 7 (-5) 0 n

/-- `C = r·Σ_{n∈ℤ} s_n r^{n(7n+3)/2}`. -/
noncomputable def bp_C : K⸨X⸩ := pp * ∑' n : ℤ, bp_s n * bp_P (pp : K⸨X⸩) 7 3 0 n

lemma bp_hasSum_θ (a b c : ℤ) (ha : 0 < a) :
    HasSum (fun n : ℤ ↦ bp_s n * bp_P (pp : K⸨X⸩) a b c n)
      (∑' n : ℤ, bp_s n * bp_P (pp : K⸨X⸩) a b c n) :=
  (by simpa using bp_summable_θ (K := K) (σ := 0) (b := b) (c := c) ha : Summable _).hasSum

lemma bp_P_two (a b c m : ℤ) :
    bp_P (pp : K⸨X⸩) a b (c + 2) m = pp * bp_P (pp : K⸨X⸩) a b c m := by
  rw [bp_P, bp_P, show (a * m ^ 2 + b * m + (c + 2)) / 2 = (a * m ^ 2 + b * m + c) / 2 + 1 by
    omega, zpow_add_one₀ pp_ne_zero]
  ring

lemma bp_v_pochNeg (n : ℕ) : Valued.v (qPochhammer (-pp) ((pp : K⸨X⸩) ^ 2) n) ≤ 1 := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ', map_mul]
    refine mul_le_one' ih (Valuation.map_sub_le _ (by simp) ?_)
    rw [map_mul, Valuation.map_neg, ← pow_mul, v_pp, v_pp_pow, ← exp_add, ← exp_zero, exp_le_exp]
    omega

lemma bp_v_β (n : ℕ) : Valued.v (bp_β n : K⸨X⸩) ≤ 1 := by
  rw [bp_β, map_div₀, bp_isBase2.v_poch, div_one]
  exact bp_v_pochNeg n

lemma bp_v_α (j : ℕ) : Valued.v (bp_α (pp : K⸨X⸩) j) ≤ 1 := by
  rw [bp_α]
  split_ifs with h
  · simp
  · exact bp_v_sub_le (bp_v_sP_le (by nlinarith)) (bp_v_sP_le (by nlinarith))

lemma bp_v_α₁ (j : ℕ) : Valued.v (bp_α₁ (pp : K⸨X⸩) j) ≤ 1 := by
  rw [bp_α₁]
  split_ifs with h
  · simp
  · have : (1 : ℤ) ≤ j := by omega
    exact bp_v_sub_le (bp_v_sP_le (by nlinarith)) (bp_v_sP_le (by nlinarith))

lemma bp_v_u (m : ℤ) (hm : -1 ≤ m) : Valued.v (bp_u (pp : K⸨X⸩) m) ≤ 1 := by
  rw [bp_u, mul_sub]
  refine bp_v_sub_le (bp_v_sub_le (bp_v_sP_le ?_) (bp_v_sP_le ?_)) (bp_v_sP_le ?_) <;> nlinarith

lemma bp_v_α₂ (j : ℕ) : Valued.v (bp_α₂ (pp : K⸨X⸩) j) ≤ 1 := by
  rw [bp_α₂]
  split_ifs with h
  · simp
  · exact bp_v_sub_le (bp_v_u _ (by omega)) (bp_v_u _ (by omega))

lemma bp_T0 : HasSum (fun j : ℕ ↦ ((pp : K⸨X⸩) ^ 2) ^ (j ^ 2) * bp_α pp j) bp_A :=
  bp_hasSum_sym (bp_hasSum_θ 7 (-1) 0 (by norm_num)) (by simp [bp_α, bp_s, bp_P])
    fun n hn ↦ bp_θ_α pp_ne_zero n hn

lemma bp_T1 : HasSum (fun j : ℕ ↦ ((pp : K⸨X⸩) ^ 2) ^ (j ^ 2) * bp_α₁ pp j) (bp_C / pp) := by
  rw [bp_C, mul_div_cancel_left₀ _ pp_ne_zero]
  exact bp_hasSum_sym (bp_hasSum_θ 7 3 0 (by norm_num)) (by simp [bp_α₁, bp_s, bp_P])
    fun n hn ↦ bp_θ_α₁ pp_ne_zero n hn

lemma bp_T2 :
    HasSum (fun j : ℕ ↦ ((pp : K⸨X⸩) ^ 2) ^ (j ^ 2) * bp_α₂ pp j) (bp_A - bp_Bθ + bp_C) := by
  have hh : HasSum (bp_h (pp : K⸨X⸩)) (bp_A - bp_Bθ + bp_C) := by
    have := ((bp_hasSum_θ (K := K) 7 (-1) 0 (by norm_num)).sub
      ((bp_hasSum_θ (K := K) 7 (-5) 0 (by norm_num)).mul_left pp)).add
      ((bp_hasSum_θ (K := K) 7 3 0 (by norm_num)).mul_left pp)
    convert this using 1
    · funext n
      rw [bp_h, show (2 : ℤ) = 0 + 2 by norm_num, bp_P_two, bp_P_two]
      ring
    · rfl
  exact bp_hasSum_sym hh (by simp [bp_α₂, bp_h, bp_s, bp_P]) fun n hn ↦ bp_θ_α₂ pp_ne_zero n hn

lemma bp_pochInf_ne : ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ ≠ 0 :=
  (isUnit_qPochhammerInf bp_isBase2.isTopNil bp_isBase2.isTopNil).ne_zero

lemma bp_final {e : ℕ → ℕ} {T : K⸨X⸩}
    (h : HasSum (fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ e n * bp_β n)
      (T / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞)) :
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Sum e = T := by
  rw [bp_Sum, h.tsum_eq]
  field_simp [bp_pochInf_ne]

/-- **Theorem 127 (ii)** (v132): `(Q)∞S₀ = A`, `(Q)∞S₁ = C/r`, `(Q)∞S₂ = A − B + C`, where
`S_c = Σ_{n≥0} Q^{n²+cn}β_n`, `β_n = (−r; Q)_n/(Q)_{2n}`, `A = Σ_{n∈ℤ} s_n r^{n(7n−1)/2}`,
`B = r·Σ_{n∈ℤ} s_n r^{n(7n−5)/2}`, `C = r·Σ_{n∈ℤ} s_n r^{n(7n+3)/2}`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `r = X`, `Q = X²` (the addendum: `|Q| < 1`,
`r = Q^{1/2}`; the analytic statement follows by absolute convergence, not formalised). The
limiting transformation (v132 §3 Step 3) is `bp_limit`, from the Durfee rectangle identity
`cauchyQ`; the pairs are Theorem 128 and Theorem 127 (i).

[formalises: v132 Theorem 127 (ii)] -/
theorem theorem127_ii :
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Sum (fun n ↦ n ^ 2) = bp_A ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Sum (fun n ↦ n ^ 2 + n) = bp_C / pp ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Sum (fun n ↦ n ^ 2 + 2 * n) =
      bp_A - bp_Bθ + bp_C := by
  refine ⟨bp_final ?_, bp_final ?_, bp_final ?_⟩
  · convert bp_limit bp_isBase2 bp_v_α bp_T0 using 1
    funext n
    rw [bp_thm128_field bp_gen_pp, bp_β]
  · convert bp_limit bp_isBase2 bp_v_α₁ bp_T1 using 1
    funext n
    rw [(theorem127_i bp_gen_pp n).1, bp_β, pow_add]
    ring
  · convert bp_limit bp_isBase2 bp_v_α₂ bp_T2 using 1
    funext n
    rw [(theorem127_i bp_gen_pp n).2, bp_β, pow_add]
    ring

/-- `Z₁ = Σ_t r^{2t²}(−r; Q)_t/(Q)_{2t}` (§0.2 G of the consolidated document). -/
noncomputable def bp_Z₁ : K⸨X⸩ :=
  ∑' t : ℕ, (pp : K⸨X⸩) ^ (2 * t ^ 2) * qPochhammer (-pp) ((pp : K⸨X⸩) ^ 2) t /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * t)

/-- `Z₂ = r·Σ_{t≥1} r^{2t²−2t}(−r; Q)_t/(Q)_{2t−1}`, written with `t + 1` for `t`. -/
noncomputable def bp_Z₂ : K⸨X⸩ :=
  pp * ∑' t : ℕ, (pp : K⸨X⸩) ^ (2 * (t + 1) ^ 2 - 2 * (t + 1)) *
    qPochhammer (-pp) ((pp : K⸨X⸩) ^ 2) (t + 1) / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * t + 1)

/-- `Z₃ = r·Σ_t r^{2t²+2t}(−r; Q)_t/(Q)_{2t}`. -/
noncomputable def bp_Z₃ : K⸨X⸩ :=
  pp * ∑' t : ℕ, (pp : K⸨X⸩) ^ (2 * t ^ 2 + 2 * t) * qPochhammer (-pp) ((pp : K⸨X⸩) ^ 2) t /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * t)

lemma bp_summable_Sum {e : ℕ → ℕ} (he : ∀ n, n ≤ e n + 1) :
    Summable (fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ e n * bp_β n) := by
  refine bp_isBase2.summable 1 fun n ↦ ?_
  rw [map_mul, bp_isBase2.v_pow]
  calc exp (-(2 * ((e n : ℕ) : ℤ))) * Valued.v (bp_β n)
      ≤ exp (-(2 * ((e n : ℕ) : ℤ))) * 1 := by gcongr; exact bp_v_β n
    _ ≤ exp (-(2 * ((n : ℤ) - 1))) := by
      rw [mul_one, exp_le_exp]; have := he n; omega

lemma bp_hasSum_Sum {e : ℕ → ℕ} (he : ∀ n, n ≤ e n + 1) :
    HasSum (fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ e n * bp_β n) (bp_Sum e) :=
  (bp_summable_Sum he).hasSum

lemma bp_sq_sub (n : ℕ) : (n + 1) ^ 2 - (n + 1) = n ^ 2 + n := by
  rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring

lemma bp_le_sq_sub (n : ℕ) : n ≤ n ^ 2 - n + 1 := by
  rcases n with _ | n
  · simp
  · rw [bp_sq_sub]; nlinarith

lemma bp_one_sub_ne {k : ℕ} (hk : 0 < k) : (1 : K⸨X⸩) - (pp ^ 2) ^ k ≠ 0 := by
  intro h
  have := congrArg Valued.v h
  rw [← pow_mul, v_one_sub (by omega), map_zero] at this
  exact one_ne_zero this

/-- `β_{m+1}(1 − rQ^m)(1 − Q^{2m+2}) = β_m`. -/
lemma bp_β_succ (m : ℕ) : bp_β (m + 1) * ((1 - pp * ((pp : K⸨X⸩) ^ 2) ^ m) *
    (1 - ((pp : K⸨X⸩) ^ 2) ^ (2 * m + 2))) = bp_β m := by
  have h1 := bp_one_sub_ne (K := K) (k := 2 * m + 1) (by omega)
  have h2 := bp_one_sub_ne (K := K) (k := 2 * m + 2) (by omega)
  have h0 := bp_isBase2.poch_ne_zero (K := K) (2 * m)
  rw [bp_β, bp_β, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ',
    qPochhammer_succ']
  rw [show (pp : K⸨X⸩) ^ 2 * (pp ^ 2) ^ (2 * m) = (pp ^ 2) ^ (2 * m + 1) by ring,
    show (pp : K⸨X⸩) ^ 2 * (pp ^ 2) ^ (2 * m + 1) = (pp ^ 2) ^ (2 * m + 2) by ring]
  field_simp
  ring

/-- The equation of v131 §2 for `A₊` at `x = Q⁻¹`, summed termwise:
`S₋₁ − r⁻¹S₀ − S₁ + r⁻¹S₂ = S₁`. -/
lemma bp_Aplus :
    bp_Sum (fun n ↦ n ^ 2 - n) - (pp : K⸨X⸩)⁻¹ * bp_Sum (fun n ↦ n ^ 2) -
      bp_Sum (fun n ↦ n ^ 2 + n) + (pp : K⸨X⸩)⁻¹ * bp_Sum (fun n ↦ n ^ 2 + 2 * n) =
      bp_Sum (fun n ↦ n ^ 2 + n) := by
  have hm := bp_hasSum_Sum (K := K) (e := fun n ↦ n ^ 2 - n) bp_le_sq_sub
  have h0 := bp_hasSum_Sum (K := K) (e := fun n ↦ n ^ 2) fun n ↦ by nlinarith
  have h1 := bp_hasSum_Sum (K := K) (e := fun n ↦ n ^ 2 + n) fun n ↦ by nlinarith
  have h2 := bp_hasSum_Sum (K := K) (e := fun n ↦ n ^ 2 + 2 * n) fun n ↦ by nlinarith
  have hL := ((hm.sub (h0.mul_left pp⁻¹)).sub h1).add (h2.mul_left pp⁻¹)
  have hR : HasSum (fun n ↦ if n = 0 then 0 else
      ((pp : K⸨X⸩) ^ 2) ^ ((n - 1) ^ 2 + (n - 1)) * bp_β (n - 1)) (bp_Sum (fun n ↦ n ^ 2 + n)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  refine hL.unique (hR.congr_fun fun n ↦ ?_)
  rcases n with _ | m
  · simp [bp_β]
  · have hb := bp_β_succ (K := K) m
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [bp_sq_sub]
    have hp := pp_ne_zero (K := K)
    rw [← hb]
    field_simp
    ring

/-- `Z₂ = r(S₋₁ − S₁)`. -/
lemma bp_Z₂_eq :
    bp_Z₂ = (pp : K⸨X⸩) * (bp_Sum (fun n ↦ n ^ 2 - n) - bp_Sum (fun n ↦ n ^ 2 + n)) := by
  have hm := bp_hasSum_Sum (K := K) (e := fun n ↦ n ^ 2 - n) bp_le_sq_sub
  have h1 := bp_hasSum_Sum (K := K) (e := fun n ↦ n ^ 2 + n) fun n ↦ by nlinarith
  have hd := hm.sub h1
  rw [← hasSum_nat_add_iff' 1] at hd
  have hd' : HasSum (fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ ((n + 1) ^ 2 - (n + 1)) * bp_β (n + 1) -
      ((pp : K⸨X⸩) ^ 2) ^ ((n + 1) ^ 2 + (n + 1)) * bp_β (n + 1))
      (bp_Sum (fun n ↦ n ^ 2 - n) - bp_Sum (fun n ↦ n ^ 2 + n)) := by
    convert hd using 1; simp
  rw [bp_Z₂, ← hd'.tsum_eq]
  congr 1
  refine tsum_congr fun t ↦ ?_
  have h2 := bp_one_sub_ne (K := K) (k := 2 * t + 2) (by omega)
  have h0 := bp_isBase2.poch_ne_zero (K := K) (2 * t + 1)
  rw [show 2 * (t + 1) ^ 2 - 2 * (t + 1) = 2 * (t ^ 2 + t) by rw [← Nat.mul_sub, bp_sq_sub],
    bp_sq_sub, show (t + 1) ^ 2 + (t + 1) = (t ^ 2 + t) + (2 * t + 2) by ring, pow_add, pow_mul,
    bp_β, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, qPochhammer_succ' (n := 2 * t + 1),
    show (pp : K⸨X⸩) ^ 2 * (pp ^ 2) ^ (2 * t + 1) = (pp ^ 2) ^ (2 * t + 2) by ring]
  field_simp
  ring

/-- **Theorem 127 (iii)** (v132): `(Q)∞Z₁ = A`, `(Q)∞Z₂ = B`, `(Q)∞Z₃ = C`, the formulas of
Observation M26 (b) for `Z_ℓ`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `r = X`, `Q = X²`; `Z₁ = S₀`, `Z₃ = r·S₁`,
and `Z₂ = S₀ + rS₁ − S₂` by the equation of `A₊` (v131 §2) at `x = Q⁻¹`, summed termwise
(`bp_Aplus`), with `Z₂ = r(S₋₁ − S₁)` (`bp_Z₂_eq`).

[formalises: v132 Theorem 127 (iii)] -/
theorem theorem127_iii :
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₁ = bp_A ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₂ = bp_Bθ ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₃ = bp_C := by
  obtain ⟨h0, h1, h2⟩ := theorem127_ii (K := K)
  have e1 : bp_Z₁ = bp_Sum (K := K) (fun n ↦ n ^ 2) := by
    rw [bp_Z₁, bp_Sum]
    refine tsum_congr fun t ↦ ?_
    rw [bp_β, ← pow_mul]; ring
  have e3 : bp_Z₃ = pp * bp_Sum (K := K) (fun n ↦ n ^ 2 + n) := by
    rw [bp_Z₃, bp_Sum]
    congr 1
    refine tsum_congr fun t ↦ ?_
    rw [bp_β, ← pow_mul]; ring_nf
  have hA := bp_Aplus (K := K)
  have hp := pp_ne_zero (K := K)
  refine ⟨by rw [e1, h0], ?_, by rw [e3, mul_left_comm, h1]; field_simp⟩
  have e2 : bp_Z₂ = bp_Sum (K := K) (fun n ↦ n ^ 2) + pp * bp_Sum (fun n ↦ n ^ 2 + n) -
      bp_Sum (fun n ↦ n ^ 2 + 2 * n) := by
    rw [bp_Z₂_eq]
    field_simp at hA
    linear_combination hA
  rw [e2, mul_sub, mul_add, h0, mul_left_comm, h1, h2]
  field_simp
  ring

/-! ### Theorem 127 (iv): the products -/

lemma bp_isTopNilk (k : ℕ) (hk : 0 < k) : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ k) :=
  (show IsBase ((pp : K⸨X⸩) ^ k) k from ⟨by omega, by rw [v_pp_pow]⟩).isTopNil

lemma bp_choose_two (m : ℕ) : ((m.choose 2 : ℕ) : ℤ) * 2 = (m : ℤ) ^ 2 - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination ih

/-- Jacobi's triple product with nome `r^{2k}`:
`Σ_{m∈ℤ} (−1)^m r^{km²+bm} = (r^{2k}; r^{2k})∞(r^{k+b}; r^{2k})∞(r^{k−b}; r^{2k})∞`. -/
lemma bp_jtp (k : ℕ) (hk : 0 < k) (b : ℤ) :
    HasSum (fun m : ℤ ↦ (-1 : K⸨X⸩) ^ m * (pp : K⸨X⸩) ^ (k * m ^ 2 + b * m))
      (((pp : K⸨X⸩) ^ (2 * k); (pp : K⸨X⸩) ^ (2 * k))_∞ *
        ((pp : K⸨X⸩) ^ (k + b); (pp : K⸨X⸩) ^ (2 * k))_∞ *
        ((pp : K⸨X⸩) ^ (k - b); (pp : K⸨X⸩) ^ (2 * k))_∞) := by
  have hp := pp_ne_zero (K := K)
  have hab : (pp : K⸨X⸩) ^ (k + b) * pp ^ (k - b) = pp ^ (2 * k) := by
    rw [← zpow_add₀ hp, ← zpow_natCast]; congr 1; push_cast; ring
  have h := jacobi_triple_product_hasSum' (bp_isTopNilk (2 * k) (by omega)) hab
  convert h using 1
  funext n
  rcases n with m | m
  · have hc := bp_choose_two m
    rw [Int.ofNat_eq_natCast, abPow_nat, Int.natAbs_natCast, neg_pow, zpow_natCast]
    rw [← zpow_natCast (pp ^ (k + b)) m, ← zpow_mul, ← zpow_natCast ((pp : K⸨X⸩) ^ (2 * k)),
      ← zpow_natCast (pp : K⸨X⸩) (2 * k), ← zpow_mul, mul_assoc, ← zpow_add₀ hp]
    congr 2
    push_cast
    linear_combination -(k : ℤ) * hc
  · have hc := bp_choose_two (m + 1)
    dsimp only [abPow]
    rw [Int.natAbs_negSucc, neg_pow, zpow_negSucc, ← inv_pow, inv_neg_one]
    rw [← zpow_natCast (pp ^ (k - b)) (m + 1), ← zpow_mul,
      ← zpow_natCast ((pp : K⸨X⸩) ^ (2 * k)), ← zpow_natCast (pp : K⸨X⸩) (2 * k), ← zpow_mul,
      mul_assoc, ← zpow_add₀ hp]
    congr 2
    rw [Int.negSucc_eq]
    simp only [Nat.succ_eq_add_one] at hc ⊢
    push_cast at hc ⊢
    linear_combination -(k : ℤ) * hc

lemma bp_jtp14 (b : ℤ) : HasSum (fun m : ℤ ↦ (-1 : K⸨X⸩) ^ m * (pp : K⸨X⸩) ^ (14 * m ^ 2 + b * m))
    (((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ * ((pp : K⸨X⸩) ^ (14 + b); (pp : K⸨X⸩) ^ 28)_∞ *
      ((pp : K⸨X⸩) ^ (14 - b); (pp : K⸨X⸩) ^ 28)_∞) := by
  simpa only [Nat.cast_ofNat, show 2 * 14 = 28 from rfl] using bp_jtp (K := K) 14 (by norm_num) b

/-- A sum over `ℤ` is the sum over the even and the odd integers. -/
lemma bp_int_split {f : ℤ → K⸨X⸩} {a b : K⸨X⸩} (ha : HasSum (fun m : ℤ ↦ f (2 * m)) a)
    (hb : HasSum (fun m : ℤ ↦ f (2 * m + 1)) b) : HasSum f (a + b) := by
  have hi1 : Injective (fun m : ℤ ↦ 2 * m) := fun x y h ↦ by simp only at h; omega
  have hi2 : Injective (fun m : ℤ ↦ 2 * m + 1) := fun x y h ↦ by simp only at h; omega
  have hc : IsCompl (Set.range (fun m : ℤ ↦ 2 * m)) (Set.range (fun m : ℤ ↦ 2 * m + 1)) := by
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      simp only at hy
      omega
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      intro n
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
  exact HasSum.add_isCompl hc (hi1.hasSum_range_iff.mpr ha) (hi2.hasSum_range_iff.mpr hb)

/-- `s_n r^{(an²+bn+c)/2}` at `n = 2m + ρ` as `(−1)^m s_ρ r^{e}`, where
`2e = a(2m+ρ)² + b(2m+ρ) + c`. -/
lemma bp_sP_eval (a b c ρ m e : ℤ) (he : a * (2 * m + ρ) ^ 2 + b * (2 * m + ρ) + c = 2 * e) :
    bp_s (2 * m + ρ) * bp_P (pp : K⸨X⸩) a b c (2 * m + ρ) = (-1) ^ m * bp_s ρ * pp ^ e := by
  rw [bp_s_eval, bp_P, he, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma bp_pochInf_shift (k : ℤ) :
    ((pp : K⸨X⸩) ^ k; (pp : K⸨X⸩) ^ 28)_∞ =
      (1 - pp ^ k) * ((pp : K⸨X⸩) ^ (k + 28); (pp : K⸨X⸩) ^ 28)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 (bp_isTopNilk 28 (by norm_num)),
    qPochhammer_one, pow_one,
    ← zpow_natCast pp 28, ← zpow_add₀ pp_ne_zero]
  rfl

lemma bp_A_prod : bp_A = ((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ *
    (((pp : K⸨X⸩) ^ 13; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 15; pp ^ 28)_∞ +
      pp ^ 3 * (((pp : K⸨X⸩); pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 27; pp ^ 28)_∞)) := by
  have he := bp_jtp14 (K := K) (-1)
  have ho := (bp_jtp14 (K := K) 13).mul_left (pp ^ 3)
  have h1 : ∀ m : ℤ, bp_s (2 * m) * bp_P (pp : K⸨X⸩) 7 (-1) 0 (2 * m) =
      (-1) ^ m * pp ^ (14 * m ^ 2 + -1 * m) := fun m ↦ by
    have := bp_sP_eval (K := K) 7 (-1) 0 0 m (14 * m ^ 2 + -1 * m) (by ring)
    simp only [add_zero] at this
    rw [this, bp_s]; simp
  have h2 : ∀ m : ℤ, bp_s (2 * m + 1) * bp_P (pp : K⸨X⸩) 7 (-1) 0 (2 * m + 1) =
      pp ^ 3 * ((-1) ^ m * pp ^ (14 * m ^ 2 + 13 * m)) := fun m ↦ by
    rw [bp_sP_eval 7 (-1) 0 1 m (14 * m ^ 2 + 13 * m + 3) (by ring), zpow_add₀ pp_ne_zero]
    simp [bp_s]; ring
  have h := bp_int_split (f := fun n : ℤ ↦ bp_s n * bp_P (pp : K⸨X⸩) 7 (-1) 0 n)
    (he.congr_fun fun m ↦ h1 m) (ho.congr_fun fun m ↦ h2 m)
  rw [bp_A, h.tsum_eq]
  rw [show (14 : ℤ) + -1 = ((13 : ℕ) : ℤ) by norm_num,
    show (14 : ℤ) - -1 = ((15 : ℕ) : ℤ) by norm_num,
    show (14 : ℤ) + 13 = ((27 : ℕ) : ℤ) by norm_num, show (14 : ℤ) - 13 = ((1 : ℕ) : ℤ) by norm_num]
  simp only [zpow_natCast, pow_one]
  ring

lemma bp_B_prod : bp_Bθ = pp * (((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ *
    (((pp : K⸨X⸩) ^ 9; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 19; pp ^ 28)_∞ +
      pp * (((pp : K⸨X⸩) ^ 5; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 23; pp ^ 28)_∞))) := by
  have he := bp_jtp14 (K := K) (-5)
  have ho := (bp_jtp14 (K := K) 9).mul_left pp
  have h1 : ∀ m : ℤ, bp_s (2 * m) * bp_P (pp : K⸨X⸩) 7 (-5) 0 (2 * m) =
      (-1) ^ m * pp ^ (14 * m ^ 2 + -5 * m) := fun m ↦ by
    have := bp_sP_eval (K := K) 7 (-5) 0 0 m (14 * m ^ 2 + -5 * m) (by ring)
    simp only [add_zero] at this
    rw [this, bp_s]; simp
  have h2 : ∀ m : ℤ, bp_s (2 * m + 1) * bp_P (pp : K⸨X⸩) 7 (-5) 0 (2 * m + 1) =
      pp * ((-1) ^ m * pp ^ (14 * m ^ 2 + 9 * m)) := fun m ↦ by
    rw [bp_sP_eval 7 (-5) 0 1 m (14 * m ^ 2 + 9 * m + 1) (by ring), zpow_add_one₀ pp_ne_zero]
    simp [bp_s]; ring
  have h := bp_int_split (f := fun n : ℤ ↦ bp_s n * bp_P (pp : K⸨X⸩) 7 (-5) 0 n)
    (he.congr_fun fun m ↦ h1 m) (ho.congr_fun fun m ↦ h2 m)
  rw [bp_Bθ, h.tsum_eq]
  rw [show (14 : ℤ) + -5 = ((9 : ℕ) : ℤ) by norm_num,
    show (14 : ℤ) - -5 = ((19 : ℕ) : ℤ) by norm_num,
    show (14 : ℤ) + 9 = ((23 : ℕ) : ℤ) by norm_num, show (14 : ℤ) - 9 = ((5 : ℕ) : ℤ) by norm_num]
  simp only [zpow_natCast]
  ring

lemma bp_C_prod : bp_C = pp * (((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ *
    (((pp : K⸨X⸩) ^ 11; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 17; pp ^ 28)_∞ -
      pp ^ 2 * (((pp : K⸨X⸩) ^ 3; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 25; pp ^ 28)_∞))) := by
  have he := bp_jtp14 (K := K) 3
  have ho := (bp_jtp14 (K := K) 17).mul_left (pp ^ 5)
  have h1 : ∀ m : ℤ, bp_s (2 * m) * bp_P (pp : K⸨X⸩) 7 3 0 (2 * m) =
      (-1) ^ m * pp ^ (14 * m ^ 2 + 3 * m) := fun m ↦ by
    have := bp_sP_eval (K := K) 7 3 0 0 m (14 * m ^ 2 + 3 * m) (by ring)
    simp only [add_zero] at this
    rw [this, bp_s]; simp
  have h2 : ∀ m : ℤ, bp_s (2 * m + 1) * bp_P (pp : K⸨X⸩) 7 3 0 (2 * m + 1) =
      pp ^ 5 * ((-1) ^ m * pp ^ (14 * m ^ 2 + 17 * m)) := fun m ↦ by
    rw [bp_sP_eval 7 3 0 1 m (14 * m ^ 2 + 17 * m + 5) (by ring), zpow_add₀ pp_ne_zero]
    simp [bp_s]; ring
  have h := bp_int_split (f := fun n : ℤ ↦ bp_s n * bp_P (pp : K⸨X⸩) 7 3 0 n)
    (he.congr_fun fun m ↦ h1 m) (ho.congr_fun fun m ↦ h2 m)
  have h3 := bp_pochInf_shift (K := K) 3
  have hm3 := bp_pochInf_shift (K := K) (-3)
  rw [show (3 : ℤ) + 28 = (14 : ℤ) + 17 by norm_num] at h3
  rw [show (-3 : ℤ) + 28 = ((25 : ℕ) : ℤ) by norm_num,
    show (-3 : ℤ) = 14 - 17 by norm_num] at hm3
  rw [bp_C, h.tsum_eq, hm3, show (14 : ℤ) + 3 = ((17 : ℕ) : ℤ) by norm_num,
    show (14 : ℤ) - 3 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast, zpow_natCast]
  simp only [zpow_ofNat, show (14 : ℤ) + 17 = ((31 : ℕ) : ℤ) by norm_num, zpow_natCast] at h3 ⊢
  rw [h3, show (14 : ℤ) - 17 = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have hp := pp_ne_zero (K := K)
  field_simp
  ring

/-- **Theorem 127 (iv)** (v132): each `Z_ℓ` as `(r²⁸; r²⁸)∞/(Q)∞` times a sum of two products,
`Z₁ = (r²⁸; r²⁸)∞/(Q)∞·[(r¹³, r¹⁵; r²⁸)∞ + r³(r, r²⁷; r²⁸)∞]`,
`Z₂ = r(r²⁸; r²⁸)∞/(Q)∞·[(r⁹, r¹⁹; r²⁸)∞ + r(r⁵, r²³; r²⁸)∞]`,
`Z₃ = r(r²⁸; r²⁸)∞/(Q)∞·[(r¹¹, r¹⁷; r²⁸)∞ − r²(r³, r²⁵; r²⁸)∞]`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `r = X`, `Q = X²`; from (iii) and Jacobi's
triple product (`jacobi_triple_product_hasSum'` of the dependency) with nome `r²⁸`, after splitting
`A`, `B`, `C` into even and odd `n`.

[formalises: v132 Theorem 127 (iv)] -/
theorem theorem127_iv :
    bp_Z₁ = ((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ *
      (((pp : K⸨X⸩) ^ 13; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 15; pp ^ 28)_∞ +
        pp ^ 3 * (((pp : K⸨X⸩); pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 27; pp ^ 28)_∞)) ∧
    bp_Z₂ = pp * ((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ /
        ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ *
      (((pp : K⸨X⸩) ^ 9; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 19; pp ^ 28)_∞ +
        pp * (((pp : K⸨X⸩) ^ 5; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 23; pp ^ 28)_∞)) ∧
    bp_Z₃ = pp * ((pp : K⸨X⸩) ^ 28; (pp : K⸨X⸩) ^ 28)_∞ /
        ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ *
      (((pp : K⸨X⸩) ^ 11; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 17; pp ^ 28)_∞ -
        pp ^ 2 * (((pp : K⸨X⸩) ^ 3; pp ^ 28)_∞ * ((pp : K⸨X⸩) ^ 25; pp ^ 28)_∞)) := by
  obtain ⟨h1, h2, h3⟩ := theorem127_iii (K := K)
  have hQ := bp_pochInf_ne (K := K)
  rw [bp_A_prod] at h1
  rw [bp_B_prod] at h2
  rw [bp_C_prod] at h3
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination h2
  · field_simp
    linear_combination h3

/-- **Theorem 127** (v132), whole: the two Bailey pairs relative to `(1, Q)` with `Q = r²`
(part (i)), the three sums `Σ Q^{n²+ℓn}(−r; Q)_n/(Q; Q)_{2n}` as theta series (ii), the sums
`Z₁, Z₂, Z₃` (iii) and their product forms (iv).

Scope: as in the four parts; (i) over any field with `r` generic (`r ≠ 0`, no root of unity),
(ii)–(iv) in formal Laurent series `K⸨X⸩` with `r = X`; the statements are those of
`theorem127_i`, …, `theorem127_iv`, quantified over all their arguments.

[formalises: v132 Theorem 127] -/
theorem theorem127 :
    type_of% @theorem127_i ∧ type_of% @theorem127_ii ∧ type_of% @theorem127_iii ∧
      type_of% @theorem127_iv :=
  ⟨@theorem127_i, @theorem127_ii, @theorem127_iii, @theorem127_iv⟩


/-! ### Theorem 129 (iii), (iv): the summands -/

lemma bp_R_neg (Q : K) (a b c m : ℤ) : bp_R Q a b c (-m) = bp_R Q a (-b) c m := by
  rw [bp_R, bp_R]; congr 2; ring

lemma bp_ev_neg (m : ℤ) : (bp_ev (-m) : K) = bp_ev m := by
  simp only [bp_ev, Int.neg_emod_two]

lemma bp_od_neg (m : ℤ) : (bp_od (-m) : K) = bp_od m := by
  simp only [bp_od, Int.neg_emod_two]

lemma bp_QsqR (Q : K) (n : ℕ) : Q ^ (n ^ 2) = bp_R Q 4 0 0 n := by
  rw [bp_R, ← zpow_natCast]; congr 1; push_cast; omega

/-- The summand for `G₀`: `ev(n) s_n Q^{(7n²+2n)/4}`, i.e. `(−1)ʲQ^{7j²+j}` at `n = 2j`. -/
def bp_g₀ (Q : K) (m : ℤ) : K := bp_ev m * bp_s m * bp_R Q 7 1 0 m

/-- The summand for `G₁`: `g₀(n)` minus `od(n) s_n Q^{(7n²−4n+1)/4}`. -/
def bp_g₁ (Q : K) (m : ℤ) : K :=
  bp_s m * (bp_ev m * bp_R Q 7 1 0 m - bp_od m * bp_R Q 7 (-2) 1 m)

/-- The summand for `G₂`. -/
def bp_g₂ (Q : K) (m : ℤ) : K :=
  bp_s m * (bp_ev m * ((1 + Q) * bp_R Q 7 1 0 m - Q * bp_R Q 7 3 0 m) -
    (1 + Q) * bp_od m * bp_R Q 7 (-2) 1 m)

lemma bp_θ_η {Q : K} (hQ : Q ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Q ^ (n ^ 2) * bp_η Q n = bp_g₀ Q n + bp_g₀ Q (-(n : ℤ)) := by
  rw [bp_g₀, bp_g₀, bp_s_neg, bp_R_neg, bp_ev_neg, bp_QsqR, bp_η]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_θ_η₁ {Q : K} (hQ : Q ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Q ^ (n ^ 2) * bp_η₁ Q n = bp_g₁ Q n + bp_g₁ Q (-(n : ℤ)) := by
  rw [bp_g₁, bp_g₁, bp_s_neg, bp_R_neg, bp_R_neg, bp_ev_neg, bp_od_neg, bp_QsqR, bp_η₁]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_θ_η₂ {Q : K} (hQ : Q ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    Q ^ (n ^ 2) * bp_η₂ Q n = bp_g₂ Q n + bp_g₂ Q (-(n : ℤ)) := by
  rw [bp_g₂, bp_g₂, bp_s_neg, bp_R_neg, bp_R_neg, bp_R_neg, bp_ev_neg, bp_od_neg, bp_QsqR,
    bp_η₂]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_η_even {Q : K} (hQ : Q ≠ 0) (i : ℕ) :
    bp_η Q (2 * (i + 1)) = (-1) ^ (i + 1) * (Q ^ (3 * i ^ 2 + 5 * i + 2) +
      Q ^ (3 * i ^ 2 + 7 * i + 4)) := by
  simp only [bp_η, show 2 * (i + 1) ≠ 0 by omega, ↓reduceIte]
  rw [Nat.cast_mul, Nat.cast_ofNat, bp_ev_eval0, bp_s_eval0, bp_R_eval0 hQ, bp_R_eval0 hQ,
    bp_zsq, zpow_natCast, zpow_natCast]
  norm_num
  field_simp
  ring

lemma bp_η₂_even {Q : K} (hQ : Q ≠ 0) (i : ℕ) :
    bp_η₂ Q (2 * (i + 1)) = (-1) ^ (i + 1) * (-Q ^ (3 * i ^ 2 + 3 * i + 1) +
      Q ^ (3 * i ^ 2 + 5 * i + 2) + Q ^ (3 * i ^ 2 + 5 * i + 3) + Q ^ (3 * i ^ 2 + 7 * i + 4) +
      Q ^ (3 * i ^ 2 + 7 * i + 5) - Q ^ (3 * i ^ 2 + 9 * i + 7)) := by
  simp only [bp_η₂, show 2 * (i + 1) ≠ 0 by omega, ↓reduceIte]
  rw [Nat.cast_mul, Nat.cast_ofNat, bp_ev_eval0, bp_od_eval0, bp_s_eval0]
  simp only [bp_R_eval0 hQ, bp_zsq, zpow_natCast]
  norm_num
  field_simp
  ring


/-! ### Theorem 129 (iii), (iv): the sums, base `Q = X` -/

lemma bp_isBase1 : IsBase (pp : K⸨X⸩) 1 := ⟨by norm_num, by rw [v_pp]⟩

/-- `Θ_a = Σ_{j∈ℤ} (−1)ʲQ^{7j²+aj}` with `Q = X`. -/
noncomputable def bp_Θ (a : ℤ) : K⸨X⸩ := ∑' j : ℤ, (-1) ^ j * (pp : K⸨X⸩) ^ (7 * j ^ 2 + a * j)

lemma bp_hasSum_Θ (a : ℤ) :
    HasSum (fun j : ℤ ↦ (-1 : K⸨X⸩) ^ j * (pp : K⸨X⸩) ^ (7 * j ^ 2 + a * j)) (bp_Θ a) :=
  (by simpa using (bp_jtp (K := K) 7 (by norm_num) a).summable : Summable _).hasSum

lemma bp_Θ_prod (a : ℤ) : bp_Θ a = ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ *
    ((pp : K⸨X⸩) ^ (7 + a); (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ (7 - a); (pp : K⸨X⸩) ^ 14)_∞ :=
  (bp_hasSum_Θ a).unique (by
    simpa only [Nat.cast_ofNat, show 2 * 7 = 14 from rfl] using bp_jtp (K := K) 7 (by norm_num) a)

lemma bp_R_exact (a b c m e : ℤ) (h : a * m ^ 2 + 2 * b * m + c = 4 * e) :
    bp_R (pp : K⸨X⸩) a b c m = pp ^ e := by
  rw [bp_R, h, Int.mul_ediv_cancel_left _ (by norm_num)]

lemma bp_sum_g₀ : HasSum (bp_g₀ (pp : K⸨X⸩)) (bp_Θ 1 + 0) := by
  refine bp_int_split ((bp_hasSum_Θ 1).congr_fun fun m ↦ ?_) (hasSum_zero.congr_fun fun m ↦ ?_)
  · rw [bp_g₀, bp_ev_eval0, bp_s_eval0, bp_R_exact 7 1 0 _ (7 * m ^ 2 + 1 * m) (by ring)]
    ring
  · rw [bp_g₀, bp_ev_eval]; simp [bp_ev]

lemma bp_sum_g₁ : HasSum (bp_g₁ (pp : K⸨X⸩)) (bp_Θ 1 + -(pp * bp_Θ 5)) := by
  have ho := ((bp_hasSum_Θ (K := K) 5).mul_left pp).neg
  refine bp_int_split (f := bp_g₁ (pp : K⸨X⸩)) ((bp_hasSum_Θ 1).congr_fun fun m ↦ ?_)
    (ho.congr_fun fun m ↦ ?_)
  · rw [bp_g₁, bp_ev_eval0, bp_od_eval0, bp_s_eval0,
      bp_R_exact 7 1 0 _ (7 * m ^ 2 + 1 * m) (by ring)]
    ring
  · rw [bp_g₁, bp_ev_eval, bp_od_eval, bp_s_eval,
      bp_R_exact 7 (-2) 1 _ (7 * m ^ 2 + 5 * m + 1) (by ring), zpow_add_one₀ pp_ne_zero]
    norm_num [bp_ev, bp_od, bp_s_num]
    ring

lemma bp_sum_g₂ : HasSum (bp_g₂ (pp : K⸨X⸩))
    (((1 + pp) * bp_Θ 1 - pp * bp_Θ 3) + -((1 + pp) * (pp * bp_Θ 5))) := by
  have he := ((bp_hasSum_Θ (K := K) 1).mul_left (1 + pp)).sub ((bp_hasSum_Θ (K := K) 3).mul_left pp)
  have ho := (((bp_hasSum_Θ (K := K) 5).mul_left pp).mul_left (1 + pp)).neg
  refine bp_int_split (f := bp_g₂ (pp : K⸨X⸩)) (he.congr_fun fun m ↦ ?_) (ho.congr_fun fun m ↦ ?_)
  · rw [bp_g₂, bp_ev_eval0, bp_od_eval0, bp_s_eval0,
      bp_R_exact 7 1 0 _ (7 * m ^ 2 + 1 * m) (by ring),
      bp_R_exact 7 3 0 _ (7 * m ^ 2 + 3 * m) (by ring)]
    ring
  · rw [bp_g₂, bp_ev_eval, bp_od_eval, bp_s_eval,
      bp_R_exact 7 (-2) 1 _ (7 * m ^ 2 + 5 * m + 1) (by ring), zpow_add_one₀ pp_ne_zero]
    norm_num [bp_ev, bp_od, bp_s_num]
    ring

lemma bp_v_one_le : Valued.v (1 : K⸨X⸩) ≤ 1 := le_of_eq (map_one _)

lemma bp_v_pow_le (k : ℕ) : Valued.v ((pp : K⸨X⸩) ^ k) ≤ 1 := by
  rw [v_pp_pow, ← exp_zero, exp_le_exp]; omega

lemma bp_v_pp_le : Valued.v (pp : K⸨X⸩) ≤ 1 := by simpa using bp_v_pow_le (K := K) 1

lemma bp_v_sgn (j : ℕ) : Valued.v ((-1 : K⸨X⸩) ^ j) ≤ 1 := by simp

lemma bp_v_mul_le {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

lemma bp_v_add_le {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x + y) ≤ 1 :=
  Valuation.map_add_le _ hx hy

lemma bp_v_neg_le {x : K⸨X⸩} (hx : Valued.v x ≤ 1) : Valued.v (-x) ≤ 1 := by
  rwa [Valuation.map_neg]

/-- `v(p) ≤ 1` for a polynomial `p` in `X` with integer coefficients ±1, 2. -/
macro "bp_vle" : tactic => `(tactic| repeat' (first
  | with_reducible exact bp_v_pow_le _ | with_reducible exact bp_v_sgn _
  | with_reducible exact bp_v_one_le | with_reducible exact bp_v_pp_le
  | with_reducible refine bp_v_neg_le ?_ | with_reducible refine bp_v_mul_le ?_ ?_
  | with_reducible refine bp_v_add_le ?_ ?_ | with_reducible refine bp_v_sub_le ?_ ?_))

lemma bp_v_η (n : ℕ) : Valued.v (bp_η (pp : K⸨X⸩) n) ≤ 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | i
    · simp [bp_η]
    · rw [bp_η_even pp_ne_zero]; bp_vle
  · rw [(bp_η_spec pp_ne_zero).2.2]; simp

lemma bp_v_η₁ (n : ℕ) : Valued.v (bp_η₁ (pp : K⸨X⸩) n) ≤ 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | i
    · simp [bp_η₁]
    · rw [← bp_L_η pp_ne_zero, (theorem129_i pp_ne_zero (i + 1)).2.2.1 (by omega)]
      exact bp_v_η _
  · rw [← bp_L_η pp_ne_zero, (theorem129_i pp_ne_zero j).2.2.2.1]; bp_vle

lemma bp_v_η₂ (n : ℕ) : Valued.v (bp_η₂ (pp : K⸨X⸩) n) ≤ 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | i
    · simp [bp_η₂]
    · rw [bp_η₂_even pp_ne_zero]; bp_vle
  · rw [← bp_L_η₁ pp_ne_zero, ← funext (bp_L_η pp_ne_zero), (theorem129_i pp_ne_zero j).2.2.2.2.2,
      (theorem129_i pp_ne_zero j).2.2.2.1]
    bp_vle

/-- `β_n = (−Q; Q)_n/(Q)_{2n}` with `Q = X`. -/
noncomputable def bp_βQ (n : ℕ) : K⸨X⸩ :=
  qPochhammer (-pp) (pp : K⸨X⸩) n / ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * n)

/-- `G_c = Σ_{n≥0} Q^{n²+cn}β_n` with `Q = X`. -/
noncomputable def bp_G (c : ℕ) : K⸨X⸩ := ∑' n : ℕ, (pp : K⸨X⸩) ^ (n ^ 2 + c * n) * bp_βQ n

lemma bp_pochInf_ne1 : ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ ≠ 0 :=
  (isUnit_qPochhammerInf bp_isBase1.isTopNil bp_isBase1.isTopNil).ne_zero

lemma bp_hasSum_G {c : ℕ} {γ : ℕ → K⸨X⸩} {T : K⸨X⸩} (hγ : ∀ j, Valued.v (γ j) ≤ 1)
    (hT : HasSum (fun j ↦ (pp : K⸨X⸩) ^ (j ^ 2) * γ j) T)
    (hB : ∀ n, bp_B pp γ n = (pp : K⸨X⸩) ^ (c * n) * qPochhammer (-pp) (pp : K⸨X⸩) n) :
    HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + c * n) * bp_βQ n)
      (T / ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞) := by
  convert bp_limit bp_isBase1 hγ hT using 1
  funext n
  rw [hB, bp_βQ, pow_add]
  ring

lemma bp_G_eq {c : ℕ} {T : K⸨X⸩}
    (h : HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + c * n) * bp_βQ n)
      (T / ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞)) :
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_G c = T := by
  rw [bp_G, h.tsum_eq]
  field_simp [bp_pochInf_ne1]

lemma bp_hasSum_G₀ : HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + 0 * n) * bp_βQ n)
    (bp_Θ 1 / ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞) := by
  refine bp_hasSum_G bp_v_η (bp_hasSum_sym (by simpa using bp_sum_g₀ (K := K))
    (by simp [bp_η, bp_g₀, bp_ev, bp_s, bp_R]) fun n hn ↦ bp_θ_η pp_ne_zero n hn) fun n ↦ ?_
  rw [(theorem129_ii bp_gen_pp n).1]; simp

lemma bp_hasSum_G₁ : HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + 1 * n) * bp_βQ n)
    ((bp_Θ 1 - pp * bp_Θ 5) / ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞) := by
  refine bp_hasSum_G bp_v_η₁ (bp_hasSum_sym (by simpa [sub_eq_add_neg] using bp_sum_g₁ (K := K))
    (by simp [bp_η₁, bp_g₁, bp_ev, bp_od, bp_s, bp_R]) fun n hn ↦ bp_θ_η₁ pp_ne_zero n hn)
    fun n ↦ ?_
  rw [← funext (bp_L_η pp_ne_zero), (theorem129_ii bp_gen_pp n).2.1, one_mul]

lemma bp_hasSum_G₂ : HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + 2 * n) * bp_βQ n)
    (((1 + pp) * (bp_Θ 1 - pp * bp_Θ 5) - pp * bp_Θ 3) / ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞) := by
  have h := bp_sum_g₂ (K := K)
  rw [show ((1 + pp) * bp_Θ 1 - pp * bp_Θ 3) + -((1 + pp) * (pp * bp_Θ 5)) =
    (1 + pp) * (bp_Θ 1 - pp * bp_Θ 5) - pp * (bp_Θ 3 : K⸨X⸩) by ring] at h
  refine bp_hasSum_G bp_v_η₂ (bp_hasSum_sym h
    (by simp [bp_η₂, bp_g₂, bp_ev, bp_od, bp_s, bp_R]) fun n hn ↦ bp_θ_η₂ pp_ne_zero n hn)
    fun n ↦ ?_
  rw [← funext (bp_L_η₁ pp_ne_zero), ← funext (bp_L_η pp_ne_zero),
    (theorem129_ii bp_gen_pp n).2.2]

/-- **Theorem 129 (iii)** (v134): `(Q)∞G₀ = Θ₁`, `(Q)∞G₁ = Θ₁ − QΘ₅`,
`(Q)∞G₂ = (1 + Q)(Θ₁ − QΘ₅) − QΘ₃`, where `G_c = Σ_{n≥0} Q^{n²+cn}(−Q; Q)_n/(Q)_{2n}` and
`Θ_a = Σ_{j∈ℤ} (−1)ʲQ^{7j²+aj}`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `Q = X` (the addendum: `|Q| < 1`; the
analytic statement follows by absolute convergence, not formalised). The limiting transformation
is `bp_limit` (Durfee rectangle identity), the pairs are Theorem 129 (ii); the theta sums are
split into `n` and `−n` termwise (`bp_θ_η`, `bp_θ_η₁`, `bp_θ_η₂`).

[formalises: v134 Theorem 129 (iii)] -/
theorem theorem129_iii :
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_G 0 = bp_Θ 1 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_G 1 = bp_Θ 1 - pp * bp_Θ 5 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_G 2 = (1 + pp) * (bp_Θ 1 - pp * bp_Θ 5) - pp * bp_Θ 3 :=
  ⟨bp_G_eq bp_hasSum_G₀, bp_G_eq bp_hasSum_G₁, bp_G_eq bp_hasSum_G₂⟩

/-- `ζ₁ = Σ_a Q^{a²+a}(−Q; Q)_a/(Q)_{2a+1}` (§0.2 G of the consolidated document), `Q = X`. -/
noncomputable def bp_ζ₁ : K⸨X⸩ :=
  ∑' a : ℕ, (pp : K⸨X⸩) ^ (a ^ 2 + a) * qPochhammer (-pp) (pp : K⸨X⸩) a /
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * a + 1)

/-- `ζ₂ = Σ_a Q^{a²}(−Q; Q)_a/(Q)_{2a}`. -/
noncomputable def bp_ζ₂ : K⸨X⸩ :=
  ∑' a : ℕ, (pp : K⸨X⸩) ^ (a ^ 2) * qPochhammer (-pp) (pp : K⸨X⸩) a /
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * a)

/-- `ζ₃ = Q·Σ_a Q^{a²+2a}(−Q; Q)_a/(Q)_{2a+1}`. -/
noncomputable def bp_ζ₃ : K⸨X⸩ :=
  pp * ∑' a : ℕ, (pp : K⸨X⸩) ^ (a ^ 2 + 2 * a) * qPochhammer (-pp) (pp : K⸨X⸩) a /
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * a + 1)

lemma bp_hasSum_Gc {c : ℕ} {T : K⸨X⸩}
    (h : HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + c * n) * bp_βQ n) T) :
    HasSum (fun n ↦ (pp : K⸨X⸩) ^ (n ^ 2 + c * n) * bp_βQ n) (bp_G c) := by
  rw [bp_G, h.tsum_eq]; exact h

lemma bp_one_sub_ne1 {k : ℕ} (hk : 0 < k) : (1 : K⸨X⸩) - pp ^ k ≠ 0 := by
  intro h
  have := congrArg Valued.v h
  rw [v_one_sub hk, map_zero] at this
  exact one_ne_zero this

/-- `Q^{(t+1)²}(1 − Q^{t+1})β_{t+1} = Q^{(t+1)²}(−Q; Q)_t/(Q)_{2t+1}`. -/
lemma bp_βQ_succ (t : ℕ) : (1 - (pp : K⸨X⸩) ^ (t + 1)) * bp_βQ (t + 1) =
    qPochhammer (-pp) (pp : K⸨X⸩) t / ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * t + 1) := by
  have h2 := bp_one_sub_ne1 (K := K) (k := 2 * t + 2) (by omega)
  have h0 := bp_isBase1.poch_ne_zero (K := K) (2 * t + 1)
  rw [bp_βQ, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, qPochhammer_succ' (n := 2 * t + 1),
    qPochhammer_succ', show (pp : K⸨X⸩) * pp ^ (2 * t + 1) = pp ^ (2 * t + 2) by ring]
  field_simp
  ring

lemma bp_ζ₂_eq : bp_ζ₂ = bp_G (K := K) 0 := by
  rw [bp_ζ₂, bp_G]
  refine tsum_congr fun a ↦ ?_
  rw [bp_βQ]; simp; ring

lemma bp_ζ₃_eq : bp_ζ₃ = bp_G (K := K) 0 - bp_G 1 := by
  have hd := (bp_hasSum_Gc (K := K) bp_hasSum_G₀).sub (bp_hasSum_Gc bp_hasSum_G₁)
  rw [← hasSum_nat_add_iff' 1] at hd
  have hd' : HasSum (fun t ↦ (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ (t ^ 2 + 2 * t) *
      qPochhammer (-pp) (pp : K⸨X⸩) t / ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * t + 1)))
      (bp_G 0 - bp_G 1) := by
    convert hd using 1
    · funext t
      trans (pp : K⸨X⸩) ^ ((t + 1) ^ 2) * ((1 - pp ^ (t + 1)) * bp_βQ (t + 1))
      · rw [bp_βQ_succ]; ring
      · ring
    · simp
  rw [bp_ζ₃, ← hd'.tsum_eq, tsum_mul_left]

lemma bp_ζ₁_eq : (pp : K⸨X⸩) * bp_ζ₁ = (1 + pp) * bp_G 1 - bp_G 2 := by
  have h1 := bp_hasSum_Gc (K := K) bp_hasSum_G₁
  have hd := h1.sub (bp_hasSum_Gc bp_hasSum_G₂)
  rw [← hasSum_nat_add_iff' 1] at hd
  have hd' : HasSum (fun t ↦ (pp : K⸨X⸩) ^ (t ^ 2 + 3 * t + 2) *
      qPochhammer (-pp) (pp : K⸨X⸩) t / ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * t + 1))
      (bp_G 1 - bp_G 2) := by
    convert hd using 1
    · funext t
      trans (pp : K⸨X⸩) ^ ((t + 1) ^ 2 + (t + 1)) * ((1 - pp ^ (t + 1)) * bp_βQ (t + 1))
      · rw [bp_βQ_succ]; ring
      · ring
    · simp
  have hs := h1.add (hd'.mul_left pp⁻¹)
  have hp := pp_ne_zero (K := K)
  have hz : HasSum (fun a : ℕ ↦ (pp : K⸨X⸩) ^ (a ^ 2 + a) * qPochhammer (-pp) (pp : K⸨X⸩) a /
      ((pp : K⸨X⸩); (pp : K⸨X⸩))_(2 * a + 1)) (bp_G 1 + pp⁻¹ * (bp_G 1 - bp_G 2)) := by
    convert hs using 1
    funext a
    have h0 := bp_isBase1.poch_ne_zero (K := K) (2 * a)
    have h3 := bp_one_sub_ne1 (K := K) (k := 2 * a + 1) (by omega)
    rw [bp_βQ, qPochhammer_succ', show (pp : K⸨X⸩) * pp ^ (2 * a) = pp ^ (2 * a + 1) by ring]
    field_simp
    ring
  rw [bp_ζ₁, hz.tsum_eq]
  field_simp
  ring

lemma bp_Θ_prodN (a : ℕ) (ha : a ≤ 7) : bp_Θ a = ((pp : K⸨X⸩) ^ (7 - a); (pp : K⸨X⸩) ^ 14)_∞ *
    ((pp : K⸨X⸩) ^ (7 + a); (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ := by
  rw [bp_Θ_prod, show (7 : ℤ) + a = ((7 + a : ℕ) : ℤ) by push_cast; ring,
    show (7 : ℤ) - a = ((7 - a : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  ring

/-- **Theorem 129 (iv)** (v134), Rogers' identities of modulus 14:
`(Q)∞ζ₂ = Θ₁ = (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞`, `(Q)∞ζ₃ = QΘ₅ = Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞`,
`(Q)∞ζ₁ = Θ₃ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `Q = X`; `ζ₂ = G₀`, `ζ₃ = G₀ − G₁` and
`Qζ₁ = (1 + Q)G₁ − G₂` termwise (v134 §2 Step 5; the last directly, not through the function `C`
of v131), then (iii); the products by Jacobi's triple product with nome `Q¹⁴`.

[formalises: v134 Theorem 129 (iv)] -/
theorem theorem129_iv :
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₂ = bp_Θ 1 ∧
    bp_Θ 1 = ((pp : K⸨X⸩) ^ 6; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 14)_∞ *
      ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₃ = pp * bp_Θ 5 ∧
    bp_Θ 5 = ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 14)_∞ *
      ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₁ = bp_Θ 3 ∧
    bp_Θ 3 = ((pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 10; (pp : K⸨X⸩) ^ 14)_∞ *
      ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ := by
  obtain ⟨h0, h1, h2⟩ := theorem129_iii (K := K)
  have hp := pp_ne_zero (K := K)
  have e1 := bp_ζ₁_eq (K := K)
  refine ⟨by rw [bp_ζ₂_eq, h0], by exact_mod_cast bp_Θ_prodN 1 (by norm_num),
    by rw [bp_ζ₃_eq, mul_sub, h0, h1]; ring, by exact_mod_cast bp_Θ_prodN 5 (by norm_num),
    ?_, by exact_mod_cast bp_Θ_prodN 3 (by norm_num)⟩
  have : (pp : K⸨X⸩) * (((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₁) = pp * bp_Θ 3 := by
    rw [mul_left_comm, e1, mul_sub, mul_left_comm, h1, h2]
    ring
  exact mul_left_cancel₀ hp this

/-- **Theorem 129** (v134), whole: the closed forms of `η′ = Lη`, `η″ = L²η` (i), the three Bailey
pairs (ii), the sums `G₀, G₁, G₂` as theta series (iii) and Rogers' identities of modulus 14 for
`ζ₁, ζ₂, ζ₃` (iv).

Scope: as in the four parts; (i), (ii) over any field (`Q ≠ 0`, resp. `Q` not a root of unity),
(iii), (iv) in formal Laurent series `K⸨X⸩` with `Q = X`; the statements are those of
`theorem129_i`, …, `theorem129_iv`, quantified over all their arguments.

[formalises: v134 Theorem 129] -/
theorem theorem129 :
    type_of% @theorem129_i ∧ type_of% @theorem129_ii ∧ type_of% @theorem129_iii ∧
      type_of% @theorem129_iv :=
  ⟨@theorem129_i, @theorem129_ii, @theorem129_iii, @theorem129_iv⟩

end MockTheta.Bailey13
