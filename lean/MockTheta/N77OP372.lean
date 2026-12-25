module

public import MockTheta.N54FLemmaU
public import QSeries.Analytic.PeriodicLaurent
public import QSeries.Modular.ThetaProduct
import Mathlib.Tactic

/-!
# v275 Lemma P372: uniqueness for `|q| > 1` and a general second variable `y`

For `q, y ∈ ℂ` the `q`-difference operator of `𝔉(z, y; q)` is
`L_y f(z) = f(z) − zq·f(zq) + zqy·f(zq²)`, with companion matrix
`𝐀_y(z) = [1, 0, 1/(zqy); 0, 0, −1/(zqy); 0, 1, 1/y]` (`n77_oo_A q y z`). Laurent series are
coefficient sequences `a : ℤ → ℂ`, `n54_f_L a z = Σ_n aₙzⁿ` (as for Lemmas U0, U of v31).

* `n77_oo_U0_coeff`: the recursion `aₙ = qⁿ(1 − yq^{n−1})a_{n−1} + c·[n = 0]` with `|q| > 1`,
  `y ≠ 0`, `yqᵐ ≠ 1` (`m ≥ 0`) and `Σ‖aₙ‖ρⁿ < ∞` forces `c = 0` and `a = 0`;
* `n77_oo_P372_i`: **Lemma P372 (i)** (scalar uniqueness);
* `n77_oo_P372_ii_laurent`: Lemma P372 (ii) for matrices of everywhere convergent Laurent series;
* `n77_oo_P372_ii`: **Lemma P372 (ii)** for matrices holomorphic on `ℂ \ {0}`;
* `n77_oo_P372_periodic`: the form used later: an entire `1`-periodic matrix `Y(a)` with first
  column `(1, 0, 0)` and `𝐀_y(e(a))·Y(a + x) = Y(a)·𝐀_y(e(a))`, `|e(x)| > 1`, is `1`;
* `n77_oo_P372`: **Lemma P372**, both parts.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N54 QSeries.Analytic QSeries.Modular

/-- `𝐀_y(z) = [1, 0, 1/(zqy); 0, 0, −1/(zqy); 0, 1, 1/y]` (v275 §1). -/
def n77_oo_A (q y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 1 / (z * q * y); 0, 0, -(1 / (z * q * y)); 0, 1, 1 / y]

/-! ### The scalar recursion -/

/-- **Lemma P372 (i), coefficient form.** Let `|q| > 1`, `y ≠ 0`, `yqᵐ ≠ 1` for all `m ≥ 0`,
`aₙ = qⁿ(1 − yq^{n−1})a_{n−1} + c·[n = 0]` for all `n ∈ ℤ`, and `Σ‖aₙ‖ρⁿ < ∞` for some `ρ > 0`.
Then `c = 0` and `a = 0`. -/
theorem n77_oo_U0_coeff {q y c : ℂ} (hq : 1 < ‖q‖) (hy0 : y ≠ 0)
    (hy : ∀ m : ℕ, y * q ^ m ≠ 1) {a : ℤ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hrec : ∀ n : ℤ, a n = q ^ n * (1 - y * q ^ (n - 1)) * a (n - 1) + if n = 0 then c else 0)
    (hs : Summable fun n ↦ ‖a n‖ * ρ ^ n) : c = 0 ∧ ∀ n, a n = 0 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  have hq1 : (0 : ℝ) < ‖q‖ := by linarith
  have hrec' : ∀ n : ℤ, n ≠ 0 → a n = q ^ n * (1 - y * q ^ (n - 1)) * a (n - 1) := fun n hn ↦ by
    simpa [hn] using hrec n
  -- the factors do not vanish for `n ≥ 1`
  have hfac : ∀ n : ℕ, q ^ ((n + 1 : ℕ) : ℤ) * (1 - y * q ^ (((n + 1 : ℕ) : ℤ) - 1)) ≠ 0 := by
    intro n
    refine mul_ne_zero (zpow_ne_zero _ hq0) fun h ↦ hy n ?_
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zpow_natCast] at h
    linear_combination -h
  have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  -- the positive side
  have hpos : ∀ n : ℕ, a n = 0 := by
    have hβ := n54_f_tendsto_pos hs
    have hev : ∀ᶠ k : ℕ in atTop, ‖a k‖ * ρ ^ (k : ℤ) = 0 := by
      refine n54_f_zero_of_growth hβ (fun k ↦ by positivity)
        (r := fun k ↦ ‖q‖ ^ (k + 1) * ‖1 - y * q ^ (k : ℤ)‖ * ρ) ?_ ?_
      · refine Eventually.of_forall fun k ↦ le_of_eq ?_
        have h := hrec' ((k + 1 : ℕ) : ℤ) (by omega)
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at h
        rw [h, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, zpow_add₀ hρ.ne',
          zpow_one, norm_mul, norm_mul, norm_zpow, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
        ring
      · have ht := n54_f_tendsto_pow hq
        have h3 := ht.comp (tendsto_add_atTop_nat 1)
        have h4 : Tendsto (fun k : ℕ ↦ ‖y‖ * ‖q‖ ^ k + -1) atTop atTop :=
          tendsto_atTop_add_const_right _ (-1) (ht.const_mul_atTop hy1)
        have h2 : Tendsto (fun k : ℕ ↦ ‖q‖ ^ (k + 1) * (‖y‖ * ‖q‖ ^ k + -1) * ρ) atTop atTop :=
          (h3.atTop_mul_atTop₀ h4).atTop_mul_const hρ
        refine tendsto_atTop_mono (fun k ↦ ?_) h2
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hρ.le
        have := norm_sub_norm_le (y * q ^ (k : ℤ)) 1
        rw [norm_one, norm_mul, norm_zpow, zpow_natCast, norm_sub_rev] at this
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hz : ∀ k ≥ N, a k = 0 := fun k hk ↦ by
      have := hN k hk
      rcases mul_eq_zero.1 this with h | h
      · exact norm_eq_zero.1 h
      · exact absurd h (zpow_ne_zero _ hρ.ne')
    have hdown : ∀ j k, k + j ≥ N → a k = 0 := by
      intro j
      induction j with
      | zero => intro k hk; exact hz k (by omega)
      | succ j ih =>
        intro k hk
        have h1 := ih (k + 1) (by omega)
        have h2 := hrec' ((k + 1 : ℕ) : ℤ) (by omega)
        rw [h1] at h2
        have h3 := (mul_eq_zero.1 h2.symm).resolve_left (hfac k)
        rwa [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at h3
    exact fun n ↦ hdown N n (by omega)
  -- the negative side (no condition on `y`)
  have hneg : ∀ m : ℕ, 1 ≤ m → a (-m) = 0 := by
    have hβ := n54_f_tendsto_neg hs
    have hev : ∀ᶠ k : ℕ in atTop, ‖a (-k)‖ * ρ ^ (-(k : ℤ)) = 0 := by
      refine n54_f_zero_of_growth hβ (fun k ↦ by positivity)
        (r := fun k ↦ ‖q‖ ^ k / ((1 + ‖y‖) * ρ)) ?_ ?_
      · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
        have h := hrec' (-(k : ℤ)) (by omega)
        rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
        have hb : ‖1 - y * q ^ (-((k + 1 : ℕ) : ℤ))‖ ≤ 1 + ‖y‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
          have : 1 ≤ ‖q‖ ^ (k + 1) := one_le_pow₀ hq.le
          have : (‖q‖ ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
          nlinarith
        have hn : ‖a (-k)‖ ≤ ‖q‖ ^ (-(k : ℤ)) * (1 + ‖y‖) * ‖a (-((k + 1 : ℕ) : ℤ))‖ := by
          rw [h, norm_mul, norm_mul, norm_zpow]
          gcongr
        set A := ‖a (-((k + 1 : ℕ) : ℤ))‖
        have hqk : 0 < ‖q‖ ^ k := by positivity
        have e1 : ρ ^ (-((k + 1 : ℕ) : ℤ)) = ρ ^ (-(k : ℤ)) / ρ := by
          rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) by push_cast; ring, zpow_add₀ hρ.ne',
            zpow_neg_one, div_eq_mul_inv]
        rw [e1, zpow_neg, zpow_natCast] at *
        have hρk : 0 < (ρ ^ k)⁻¹ := by positivity
        have hy2 : 0 < 1 + ‖y‖ := by positivity
        calc ‖q‖ ^ k / ((1 + ‖y‖) * ρ) * (‖a (-k)‖ * (ρ ^ k)⁻¹)
            ≤ ‖q‖ ^ k / ((1 + ‖y‖) * ρ) * ((‖q‖ ^ k)⁻¹ * (1 + ‖y‖) * A * (ρ ^ k)⁻¹) := by
              gcongr
          _ = A * ((ρ ^ k)⁻¹ / ρ) := by field_simp
      · exact (n54_f_tendsto_pow hq).atTop_div_const (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hz : ∀ k ≥ N, a (-k) = 0 := fun k hk ↦ by
      have := hN k hk
      rcases mul_eq_zero.1 this with h | h
      · exact norm_eq_zero.1 h
      · exact absurd h (zpow_ne_zero _ hρ.ne')
    have hup : ∀ j m, m + j ≥ N → 1 ≤ m → a (-m) = 0 := by
      intro j
      induction j with
      | zero => intro m hm _; exact hz m (by omega)
      | succ j ih =>
        intro m hm h1
        have h2 := hrec' (-(m : ℤ)) (by omega)
        rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
          ih (m + 1) (by omega) (by omega), mul_zero] at h2
        exact h2
    exact fun m hm ↦ hup N m (by omega) hm
  have h0 := hrec 0
  have hp0 : a 0 = 0 := by simpa using hpos 0
  rw [hp0, show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, hneg 1 le_rfl] at h0
  simp only [mul_zero, ite_true, zero_add] at h0
  refine ⟨h0.symm, fun n ↦ ?_⟩
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hpos m
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simpa using hpos 0
    · exact hneg m hm

/-- **Lemma P372 (i)** of v275 (scalar uniqueness). Let `|q| > 1`, `y ∉ {0} ∪ {1, q⁻¹, q⁻², …}`
and `c ∈ ℂ`. If `f = Σ_{n∈ℤ} aₙzⁿ` converges and `f(z) − zq·f(zq) + zqy·f(zq²) = c` on an annulus,
then `c = 0` and `f = 0`.

Scope: as for Lemma U0 of v31 (`MockTheta.N54.n54_f_lemmaU0`), `f` is given by its coefficients
`a : ℤ → ℂ`; "converges on an annulus and satisfies the equation" is: for some `ρ > 0` the series
converges absolutely at the radii `ρ`, `ρ|q|`, `ρ|q|²`, and the equation holds on `|z| = ρ`;
`f = 0` is that all coefficients vanish. The case analysis `y ∈ q^{ℤ>0}` of the text is not
needed: the coefficients of negative index vanish for every `y` (`n77_oo_U0_coeff`).
[formalises: v275 Lemma P372 (i)] -/
theorem n77_oo_P372_i {q y c : ℂ} (hq : 1 < ‖q‖) (hy0 : y ≠ 0) (hy : ∀ m : ℕ, y * q ^ m ≠ 1)
    {a : ℤ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : Summable fun n ↦ ‖a n‖ * ρ ^ n) (h2 : Summable fun n ↦ ‖a n‖ * (ρ * ‖q‖) ^ n)
    (h3 : Summable fun n ↦ ‖a n‖ * (ρ * ‖q‖ ^ 2) ^ n)
    (heq : ∀ z : ℂ, ‖z‖ = ρ →
      n54_f_L a z - z * q * n54_f_L a (z * q) + z * q * y * n54_f_L a (z * q ^ 2) = c) :
    c = 0 ∧ ∀ n, a n = 0 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  set b : ℤ → ℂ := fun n ↦ a n - q * (a (n - 1) * q ^ (n - 1)) +
    q * y * (a (n - 1) * (q ^ 2) ^ (n - 1)) - if n = 0 then c else 0 with hb
  have hite : ∀ z : ℂ, HasSum (fun n : ℤ ↦ (if n = 0 then c else 0) * z ^ n) c := fun z ↦ by
    convert hasSum_ite_eq (0 : ℤ) c using 1
    funext n; split_ifs with h <;> simp [h]
  have hsb : Summable fun n ↦ ‖b n‖ * ρ ^ n := by
    have s1 := n54_f_summable_shift (w := q) hρ 1 h2
    have s2 := n54_f_summable_shift (w := q ^ 2) hρ 1 (by simpa [norm_pow] using h3)
    have s3 : Summable fun n : ℤ ↦ ‖(if n = 0 then c else 0 : ℂ)‖ * ρ ^ n :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
    refine (((h1.add (s1.mul_left ‖q‖)).add (s2.mul_left (‖q‖ * ‖y‖))).add s3).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [hb]
    have e := norm_sub_le (a n - q * (a (n - 1) * q ^ (n - 1)) +
      q * y * (a (n - 1) * (q ^ 2) ^ (n - 1))) (if n = 0 then c else 0)
    have e2 := norm_add_le (a n - q * (a (n - 1) * q ^ (n - 1)))
      (q * y * (a (n - 1) * (q ^ 2) ^ (n - 1)))
    have e3 := norm_sub_le (a n) (q * (a (n - 1) * q ^ (n - 1)))
    rw [norm_mul] at e3; rw [norm_mul, norm_mul] at e2
    have hρn : 0 < ρ ^ n := zpow_pos hρ n
    nlinarith
  have hzero : ∀ z : ℂ, ‖z‖ = ρ → HasSum (fun n ↦ b n * z ^ n) 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    have H0 := n54_f_hasSum_L (a := a) (z := z) (by rwa [hz])
    have H1 := (n54_f_hasSum_shift (w := q) hz0 1 (by rwa [hz])).mul_left q
    have H2 := (n54_f_hasSum_shift (w := q ^ 2) hz0 1 (by rw [hz, norm_pow]; exact h3)).mul_left
      (q * y)
    have H := ((H0.sub H1).add H2).sub (hite z)
    have hv : n54_f_L a z - q * (z ^ (1 : ℤ) * n54_f_L a (z * q)) +
        q * y * (z ^ (1 : ℤ) * n54_f_L a (z * q ^ 2)) - c = 0 := by
      rw [zpow_one, ← heq z hz]; ring
    rw [hv] at H
    refine H.congr_fun fun n ↦ ?_
    simp only [hb]; ring
  have hbz : ∀ n, b n = 0 := laurent_coeff_eq_zero hρ hsb hzero
  refine n77_oo_U0_coeff hq hy0 hy hρ (fun n ↦ ?_) h1
  have h := hbz n
  simp only [hb] at h
  have e1 : q * q ^ (n - 1) = q ^ n := by rw [zpow_sub_one₀ hq0]; field_simp
  have e2 : q * (q ^ 2) ^ (n - 1) = q ^ n * q ^ (n - 1) := by
    rw [n54_f_sq_zpow, zpow_sub_one₀ hq0]; field_simp
  linear_combination h + a (n - 1) * e1 - y * a (n - 1) * e2

/-! ### The matrix equation -/

/-- **Lemma P372 (ii), Laurent form.** Let `|q| > 1`, `y ∉ {0} ∪ {1, q⁻¹, q⁻², …}`. Let
`𝐕(z) = [1, v; 0, V]` have entries given on `ℂ \ {0}` by everywhere absolutely convergent Laurent
series, with `𝐀_y(z)·𝐕(zq) = 𝐕(z)·𝐀_y(z)`. Then `𝐕 = 1`. -/
theorem n77_oo_P372_ii_laurent {q y : ℂ} (hq : 1 < ‖q‖) (hy0 : y ≠ 0)
    (hy : ∀ m : ℕ, y * q ^ m ≠ 1) (V : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (c : Fin 3 → Fin 3 → ℤ → ℂ) (hc : ∀ i j, ∀ r : ℝ, 0 < r → Summable fun n ↦ ‖c i j n‖ * r ^ n)
    (hV : ∀ z : ℂ, z ≠ 0 → ∀ i j, V z i j = n54_f_L (c i j) z)
    (h00 : ∀ z : ℂ, z ≠ 0 → V z 0 0 = 1) (h10 : ∀ z : ℂ, z ≠ 0 → V z 1 0 = 0)
    (h20 : ∀ z : ℂ, z ≠ 0 → V z 2 0 = 0)
    (heq : ∀ z : ℂ, z ≠ 0 → n77_oo_A q y z * V (z * q) = V z * n77_oo_A q y z) :
    ∀ z : ℂ, z ≠ 0 → V z = 1 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  have hq1 : q ≠ 1 := fun h ↦ by rw [h, norm_one] at hq; exact lt_irrefl _ hq
  have hone : ∀ r : ℝ, 0 < r → Summable fun n ↦ ‖n54_f_one n‖ * r ^ n :=
    fun r _ ↦ n54_f_summable_one r
  -- the six entry equations, multiplied out, on `|z| = 1`
  have ent : ∀ z : ℂ, ‖z‖ = 1 →
      -(q * y) * (z * n54_f_L (c 1 2) z) - n54_f_L (c 2 1) (z * q) = 0 ∧
      -q * (z * n54_f_L (c 1 2) z) + n54_f_L (c 1 1) z - n54_f_L (c 2 2) (z * q) = 0 ∧
      y * n54_f_L (c 1 1) (z * q) - y * n54_f_L (c 2 2) z + n54_f_L (c 2 1) (z * q) = 0 ∧
      q * y * (z * n54_f_L (c 1 2) (z * q)) - q * (z * n54_f_L (c 2 2) z) +
        q * (z * n54_f_L (c 2 2) (z * q)) + n54_f_L (c 2 1) z = 0 ∧
      q * y * (z * n54_f_L (c 0 1) (z * q)) - q * y * (z * n54_f_L (c 0 2) z) +
        n54_f_L (c 2 1) (z * q) = 0 ∧
      q * y * (z * n54_f_L (c 0 2) (z * q)) - q * (z * n54_f_L (c 0 2) z) +
        n54_f_L (c 2 2) (z * q) + n54_f_L (c 0 1) z - n54_f_L n54_f_one z = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hzq : z * q ≠ 0 := mul_ne_zero hz0 hq0
    have hL1 : n54_f_L n54_f_one z = 1 := n54_f_L_single 1 z
    have E := heq z hz0
    have E11 := congrFun (congrFun E 1) 1
    have E12 := congrFun (congrFun E 1) 2
    have E21 := congrFun (congrFun E 2) 1
    have E22 := congrFun (congrFun E 2) 2
    have E01 := congrFun (congrFun E 0) 1
    have E02 := congrFun (congrFun E 0) 2
    simp only [n77_oo_A, Matrix.mul_apply, Fin.sum_univ_three] at E11 E12 E21 E22 E01 E02
    simp at E11 E12 E21 E22 E01 E02
    rw [h10 z hz0] at E12
    rw [h20 z hz0] at E22
    rw [h00 z hz0] at E02
    simp only [hV z hz0, hV (z * q) hzq] at E11 E12 E21 E22 E01 E02
    rw [hL1]
    field_simp at E11 E12 E21 E22 E01 E02
    simp only [show q * z = z * q from mul_comm q z] at E11 E12 E21 E22 E01 E02
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination E11
    · linear_combination E12
    · linear_combination E21
    · linear_combination E22
    · linear_combination E01
    · linear_combination E02
  have hw : ∀ {m : ℕ} (w : Fin m → ℂ), (∀ t, w t = 1 ∨ w t = q) → ∀ t, w t ≠ 0 :=
    fun w h t ↦ by rcases h t with h | h <;> rw [h] <;> simp [hq0]
  -- the coefficient equations
  have C1 : ∀ n, -(q * y) * c 1 2 (n - 1) - c 2 1 n * q ^ n = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![-(q * y), -1] ![1, 0] ![1, q] ![c 1 2, c 2 1]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).1) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C2 : ∀ n, -q * c 1 2 (n - 1) + c 1 1 n - c 2 2 n * q ^ n = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![-q, 1, -1] ![1, 0, 0] ![1, 1, q] ![c 1 2, c 1 1, c 2 2]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.1) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C3 : ∀ n, y * (c 1 1 n * q ^ n) - y * c 2 2 n + c 2 1 n * q ^ n = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![y, -y, 1] ![0, 0, 0] ![q, 1, q] ![c 1 1, c 2 2, c 2 1]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.1) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C4 : ∀ n, q * y * (c 1 2 n * q ^ n) - q * c 2 2 n + q * (c 2 2 n * q ^ n) +
      c 2 1 (n + 1) = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![q * y, -q, q, 1] ![1, 1, 1, 0] ![q, 1, q, 1]
      ![c 1 2, c 2 2, c 2 2, c 2 1]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.2.1) (n + 1)
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C5 : ∀ n, q * y * (c 0 1 n * q ^ n) - q * y * c 0 2 n + c 2 1 (n + 1) * q ^ (n + 1) = 0 :=
    fun n ↦ by
    have := n54_f_coeff_eq ![q * y, -(q * y), 1] ![1, 1, 0] ![q, 1, q] ![c 0 1, c 0 2, c 2 1]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.2.2.1) (n + 1)
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C6 : ∀ n, q * y * (c 0 2 (n - 1) * q ^ (n - 1)) - q * c 0 2 (n - 1) + c 2 2 n * q ^ n +
      c 0 1 n - n54_f_one n = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![q * y, -q, 1, 1, -1] ![1, 1, 0, 0, 0] ![q, 1, q, 1, 1]
      ![c 0 2, c 0 2, c 2 2, c 0 1, n54_f_one]
      (hw _ fun t ↦ by fin_cases t <;> simp)
      (fun t ↦ by fin_cases t; exacts [hc 0 2, hc 0 2, hc 2 2, hc 0 1, hone])
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.2.2.2) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  -- the block
  have hP0 : ∀ n : ℤ, q ^ n ≠ 0 := fun n ↦ zpow_ne_zero n hq0
  have hA : ∀ n, c 1 1 n * q ^ n - c 2 2 n = q * c 1 2 (n - 1) := fun n ↦ by
    have : y * (c 1 1 n * q ^ n - c 2 2 n - q * c 1 2 (n - 1)) = 0 := by
      linear_combination C3 n + C1 n
    linear_combination (mul_eq_zero.1 this).resolve_left hy0
  have hs : ∀ n, n ≠ 0 → c 2 2 n = -c 1 1 n := fun n hn ↦ by
    have hP1 : q ^ n - 1 ≠ 0 :=
      sub_ne_zero.2 (n54_f_ne_one_of_norm (n54_f_norm_zpow_ne_one hq hn))
    have : (q ^ n - 1) * (c 2 2 n + c 1 1 n) = 0 := by linear_combination hA n - C2 n
    linear_combination (mul_eq_zero.1 this).resolve_left hP1
  have hg : ∀ n, n ≠ 0 → c 1 1 n * (1 + q ^ n) = q * c 1 2 (n - 1) := fun n hn ↦ by
    linear_combination C2 n + q ^ n * hs n hn
  have he : ∀ n, y * c 1 2 n * (q ^ n * q ^ n * q - 1) + c 2 2 n * (q ^ n - 1) * q ^ n * q = 0 :=
    fun n ↦ by
    have h1 := C1 (n + 1)
    rw [add_sub_cancel_right, zpow_add_one₀ hq0] at h1
    have : q * (y * c 1 2 n * (q ^ n * q ^ n * q - 1) + c 2 2 n * (q ^ n - 1) * q ^ n * q) = 0 := by
      linear_combination q ^ n * q * C4 n + h1
    linear_combination (mul_eq_zero.1 this).resolve_left hq0
  have hu0 : c 1 2 0 = 0 := by
    have h := he 0
    simp only [zpow_zero, one_mul, sub_self, mul_zero, zero_mul, add_zero] at h
    have : y * (q - 1) * c 1 2 0 = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hy0 (sub_ne_zero.2 hq1))
  have hur : ∀ n, n ≠ 0 → y * c 1 2 n * (1 + q ^ n) * (q ^ n * q ^ n * q - 1) =
      q * q * q ^ n * (q ^ n - 1) * c 1 2 (n - 1) := fun n hn ↦ by
    linear_combination (1 + q ^ n) * he n - (q ^ n - 1) * q ^ n * q * (1 + q ^ n) * hs n hn +
      (q ^ n - 1) * q ^ n * q * hg n hn
  set l : ℂ := -y / q with hl
  have hl0 : l ≠ 0 := div_ne_zero (neg_ne_zero.2 hy0) hq0
  have hu' := n54_f_U_u hq (u := fun n ↦ l ^ n * c 1 2 n) (fun n hn ↦ by
      have h := hur n hn
      have hli : l⁻¹ = -q / y := by rw [hl, inv_div, neg_div, div_neg]
      have h2 : c 1 2 n * (1 + q ^ n) * (q ^ n * q ^ n * q - 1) =
          q * q ^ n * (1 - q ^ n) * (-q / y) * c 1 2 (n - 1) := by
        field_simp; linear_combination h
      rw [zpow_sub_one₀ hl0, hli]
      linear_combination (l ^ n) * h2) (by simp [hu0])
    (by
      have h := hc 1 2 ‖l‖ (norm_pos_iff.2 hl0)
      refine h.congr fun n ↦ ?_
      rw [norm_mul, norm_zpow, one_zpow, mul_one, mul_comm])
  have hu : ∀ n, c 1 2 n = 0 := fun n ↦
    (mul_eq_zero.1 (hu' n)).resolve_left (zpow_ne_zero n hl0)
  have hr : ∀ n, c 2 1 n = 0 := fun n ↦ by
    have h := C1 n
    rw [hu, mul_zero, zero_sub, neg_eq_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (hP0 n)
  have hg0 : ∀ n, n ≠ 0 → c 1 1 n = 0 := fun n hn ↦ by
    have h := hg n hn
    rw [hu, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right
      (n54_f_ne_neg_one_of_norm (n54_f_norm_zpow_ne_one hq hn))
  have hs0 : ∀ n, c 2 2 n = if n = 0 then c 1 1 0 else 0 := fun n ↦ by
    split_ifs with h
    · subst h
      have := hA 0
      rw [hu, mul_zero, zpow_zero, mul_one] at this
      linear_combination -this
    · rw [hs n h, hg0 n h, neg_zero]
  -- the row
  have hv2 : ∀ n, c 0 2 n = c 0 1 n * q ^ n := fun n ↦ by
    have h := C5 n
    rw [hr, zero_mul, add_zero] at h
    have : q * y * (c 0 2 n - c 0 1 n * q ^ n) = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.1 this).resolve_left (mul_ne_zero hq0 hy0)
  have hv1 := n77_oo_U0_coeff (c := 1 - c 1 1 0) hq hy0 hy one_pos (a := c 0 1) (fun n ↦ ?_)
    (hc 0 1 1 one_pos)
  · obtain ⟨hg1, hv1⟩ := hv1
    intro z hz0
    have e1 : c 1 1 = fun n ↦ if n = 0 then 1 else 0 := by
      funext n; split_ifs with h
      · subst h; linear_combination -hg1
      · exact hg0 n h
    have e2 : c 2 2 = fun n ↦ if n = 0 then 1 else 0 := by
      funext n; rw [hs0]; split_ifs with h
      · linear_combination -hg1
      · rfl
    have ez : ∀ a : ℤ → ℂ, (∀ n, a n = 0) → n54_f_L a z = 0 := fun a ha ↦ by
      simp [n54_f_L, ha]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00 z hz0
    · simpa [hV z hz0] using ez _ hv1
    · simpa [hV z hz0] using ez _ fun n ↦ by rw [hv2, hv1, zero_mul]
    · simpa using h10 z hz0
    · simpa [hV z hz0, e1] using n54_f_L_single 1 z
    · simpa [hV z hz0] using ez _ hu
    · simpa using h20 z hz0
    · simpa [hV z hz0] using ez _ hr
    · simpa [hV z hz0, e2] using n54_f_L_single 1 z
  · have h := C6 n
    rw [hv2, hs0] at h
    have e1 : q * q ^ (n - 1) = q ^ n := by rw [zpow_sub_one₀ hq0]; field_simp
    have e3 : (if n = 0 then c 1 1 0 else 0) * q ^ n = if n = 0 then c 1 1 0 else 0 := by
      split_ifs with h' <;> simp [h']
    have e4 : n54_f_one n - (if n = 0 then c 1 1 0 else 0) = if n = 0 then 1 - c 1 1 0 else 0 := by
      unfold n54_f_one; split_ifs <;> ring
    rw [e3] at h
    linear_combination h + e4 - (y * q ^ (n - 1) - 1) * c 0 1 (n - 1) * e1

/-- **Lemma P372 (ii), periodic form.** Let `|e(x)| > 1` (`q = e(x)`, e.g. `Im x < 0`) and
`y ∉ {0} ∪ {1, q⁻¹, q⁻², …}`. Let `Y(a)` be an entire matrix function of period `1` (so
holomorphic in `z = e(a) ∈ ℂ \ {0}`) with first column `(1, 0, 0)` and
`𝐀_y(e(a))·Y(a + x) = Y(a)·𝐀_y(e(a))`. Then `Y = 1`. -/
theorem n77_oo_P372_periodic {x y : ℂ} (hq : 1 < ‖qOf x‖) (hy0 : y ≠ 0)
    (hy : ∀ m : ℕ, y * qOf x ^ m ≠ 1) (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hd : ∀ i j, Differentiable ℂ fun a ↦ Y a i j) (hper : ∀ a, Y (a + 1) = Y a)
    (hcol : ∀ a, Y a 0 0 = 1 ∧ Y a 1 0 = 0 ∧ Y a 2 0 = 0)
    (heq : ∀ a, n77_oo_A (qOf x) y (cexp (2 * π * I * a)) * Y (a + x) =
      Y a * n77_oo_A (qOf x) y (cexp (2 * π * I * a))) (a : ℂ) : Y a = 1 := by
  have hper' : ∀ i j, ∀ b, Y (b + 1) i j = Y b i j := fun i j b ↦ by rw [hper]
  set c : Fin 3 → Fin 3 → ℤ → ℂ := fun i j ↦ periodicFourierCoeff 1 (fun b ↦ Y b i j)
  set V : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Matrix.of fun i j ↦ n54_f_L (c i j) z
  have hVY : ∀ b, V (cexp (2 * π * I * b)) = Y b := by
    intro b; ext i j
    exact (periodicLaurent_hasSum (hd i j) (hper' i j) b).tsum_eq
  have hexp : ∀ z : ℂ, z ≠ 0 → ∃ b, z = cexp (2 * π * I * b) := by
    intro z hz
    refine ⟨Complex.log z / (2 * π * I), ?_⟩
    rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), Complex.exp_log hz]
  have hsh : ∀ b, cexp (2 * π * I * b) * qOf x = cexp (2 * π * I * (b + x)) := fun b ↦ by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  have hU := n77_oo_P372_ii_laurent hq hy0 hy V c
    (fun i j r hr ↦ periodicLaurent_summable (hd i j) (hper' i j) hr)
    (fun z _ i j ↦ by simp [V])
    (fun z hz ↦ by obtain ⟨b, rfl⟩ := hexp z hz; rw [hVY]; exact (hcol b).1)
    (fun z hz ↦ by obtain ⟨b, rfl⟩ := hexp z hz; rw [hVY]; exact (hcol b).2.1)
    (fun z hz ↦ by obtain ⟨b, rfl⟩ := hexp z hz; rw [hVY]; exact (hcol b).2.2)
    (fun z hz ↦ by
      obtain ⟨b, rfl⟩ := hexp z hz
      rw [hsh, hVY, hVY]
      exact heq b)
  rw [← hVY]; exact hU _ (Complex.exp_ne_zero _)

/-- **Lemma P372 (ii)** of v275 (matrix uniqueness). Let `|q| > 1` and
`y ∉ {0} ∪ {1, q⁻¹, q⁻², …}`. If `𝐕(z) = [1, v; 0, V]` has entries holomorphic on `ℂ \ {0}` and
`𝐀_y(z)·𝐕(zq) = 𝐕(z)·𝐀_y(z)` for `z ≠ 0`, then `𝐕 = 1` on `ℂ \ {0}`.

Scope: the block form is the first column `(1, 0, 0)`; holomorphy is entrywise on `ℂ \ {0}`
(through the Laurent expansion of the entire `1`-periodic function `𝐕(e(a))`,
`QSeries.Analytic.periodicLaurent_hasSum`). The proof follows the text's coefficient recursions;
the recursion for the entry `u` is reduced to that of Lemma U of v31 by `uₙ ↦ (−y/q)ⁿuₙ`.
[formalises: v275 Lemma P372 (ii)] -/
theorem n77_oo_P372_ii {q y : ℂ} (hq : 1 < ‖q‖) (hy0 : y ≠ 0) (hy : ∀ m : ℕ, y * q ^ m ≠ 1)
    (V : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hd : ∀ i j, DifferentiableOn ℂ (fun z ↦ V z i j) {z | z ≠ 0})
    (hcol : ∀ z : ℂ, z ≠ 0 → V z 0 0 = 1 ∧ V z 1 0 = 0 ∧ V z 2 0 = 0)
    (heq : ∀ z : ℂ, z ≠ 0 → n77_oo_A q y z * V (z * q) = V z * n77_oo_A q y z) :
    ∀ z : ℂ, z ≠ 0 → V z = 1 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set x : ℂ := Complex.log q / (2 * π * I)
  have hx : qOf x = q := by
    rw [qOf, show 2 * π * I * x = Complex.log q by simp only [x]; field_simp,
      Complex.exp_log hq0]
  have hexp : ∀ z : ℂ, z ≠ 0 → ∃ b, z = cexp (2 * π * I * b) := by
    intro z hz
    refine ⟨Complex.log z / (2 * π * I), ?_⟩
    rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hz]
  have hY := n77_oo_P372_periodic (x := x) (by rwa [hx]) hy0 (by rwa [hx])
    (fun a ↦ V (cexp (2 * π * I * a)))
    (fun i j ↦ fun a ↦ by
      have h1 := ((hd i j) (cexp (2 * π * I * a)) (Complex.exp_ne_zero _)).differentiableAt
        (isOpen_ne.mem_nhds (Complex.exp_ne_zero _))
      exact h1.comp (g := fun w ↦ V w i j) a
        (by fun_prop : DifferentiableAt ℂ (fun a : ℂ ↦ cexp (2 * π * I * a)) a))
    (fun a ↦ by
      change V (cexp (2 * π * I * (a + 1))) = V (cexp (2 * π * I * a))
      rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one])
    (fun a ↦ hcol _ (Complex.exp_ne_zero _))
    (fun a ↦ by
      change n77_oo_A (qOf x) y (cexp (2 * π * I * a)) * V (cexp (2 * π * I * (a + x))) =
        V (cexp (2 * π * I * a)) * n77_oo_A (qOf x) y (cexp (2 * π * I * a))
      rw [hx, show 2 * π * I * (a + x) = 2 * π * I * a + 2 * π * I * x by ring, Complex.exp_add,
        show cexp (2 * π * I * x) = q from hx]
      exact heq _ (Complex.exp_ne_zero _))
  intro z hz
  obtain ⟨b, rfl⟩ := hexp z hz
  exact hY b

/-- **Lemma P372** of v275, both parts: (i) as in `n77_oo_P372_i`, (ii) as in `n77_oo_P372_ii`.

Scope: as in `n77_oo_P372_i` (the function given by its Laurent coefficients, absolute
convergence at the three radii used, the equation on one circle) and `n77_oo_P372_ii` (entries
holomorphic on `ℂ \ {0}`, first column `(1, 0, 0)`).
[formalises: v275 Lemma P372] -/
theorem n77_oo_P372 {q y : ℂ} (hq : 1 < ‖q‖) (hy0 : y ≠ 0) (hy : ∀ m : ℕ, y * q ^ m ≠ 1) :
    (∀ (c : ℂ) (a : ℤ → ℂ) (ρ : ℝ), 0 < ρ → Summable (fun n ↦ ‖a n‖ * ρ ^ n) →
      Summable (fun n ↦ ‖a n‖ * (ρ * ‖q‖) ^ n) → Summable (fun n ↦ ‖a n‖ * (ρ * ‖q‖ ^ 2) ^ n) →
      (∀ z : ℂ, ‖z‖ = ρ →
        n54_f_L a z - z * q * n54_f_L a (z * q) + z * q * y * n54_f_L a (z * q ^ 2) = c) →
      c = 0 ∧ ∀ n, a n = 0) ∧
    ∀ V : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun z ↦ V z i j) {z | z ≠ 0}) →
      (∀ z : ℂ, z ≠ 0 → V z 0 0 = 1 ∧ V z 1 0 = 0 ∧ V z 2 0 = 0) →
      (∀ z : ℂ, z ≠ 0 → n77_oo_A q y z * V (z * q) = V z * n77_oo_A q y z) →
      ∀ z : ℂ, z ≠ 0 → V z = 1 :=
  ⟨fun _ _ _ hρ h1 h2 h3 heq ↦ n77_oo_P372_i hq hy0 hy hρ h1 h2 h3 heq,
    fun V hd hcol heq ↦ n77_oo_P372_ii hq hy0 hy V hd hcol heq⟩

end MockTheta.N77
