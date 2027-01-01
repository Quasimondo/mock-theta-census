module

public import MockTheta.Theorem44
public import QSeries.Analytic.LaurentEvalInv
public import QSeries.Analytic.LaurentEvalExpand
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# Evaluation of the series of v61 at a complex point

Tools for the transfer of Theorem 44 of v61 (`MockTheta.V61.theorem44_minus`,
`theorem44_plus`, identities in `ℂ⸨X⸩`) to complex `0 < |p| < 1`, with
`QSeries.Analytic.LEv`.

* `n20b_LP g p gv d c`: `g` is a Laurent polynomial in `X` with pole order `≤ d`, value `gv` at
  `p` and at most `c` monomials (`X^e·g` evaluates to `p^e·gv` with norm sum `≤ c·|p|^{e−d}`
  for `e ≥ d`); `ψ_{n−1}` and `θ_j` of v61 are of this kind (`n20b_LP_psi`, `n20b_LP_theta`);
* `n20b_lev_inv_poch`: `1/(X²; X²)_n` evaluates to `1/(p²; p²)_n`, with a bound uniform in `n`;
* `n20b_lev_sum`: an `X`-adic sum `Σ_j X^{E_j}·g_j·w_j` with such `g_j`, `E_j ≥ d_j + j`,
  `c_j ≤ a·j + b` and uniformly bounded `w_j` evaluates to the analytic sum.
-/

@[expose] public section

namespace MockTheta.N20

open Finset WithZero QSeries.Analytic QSeries.Identities MockTheta.V61 MockTheta.Theorem31
open scoped QTheory LaurentSeries

variable {p : ℂ}

/-! ### Laurent polynomials -/

/-- `g` is a Laurent polynomial with pole order `≤ d` and value `gv` at `p`: for `e ≥ d`,
`X^e·g` evaluates at `p` to `p^e·gv`, with norm sum `≤ c·|p|^{e−d}`. -/
def n20b_LP (g : ℂ⸨X⸩) (p gv : ℂ) (d : ℕ) (c : ℝ) : Prop :=
  ∀ e : ℕ, d ≤ e → LEv ((pp : ℂ⸨X⸩) ^ e * g) p (p ^ e * gv) (c * ‖p‖ ^ (e - d))

lemma n20b_LP_nonneg {g : ℂ⸨X⸩} {gv : ℂ} {d : ℕ} {c : ℝ} (h : n20b_LP g p gv d c) : 0 ≤ c := by
  simpa using (h d le_rfl).nonneg

lemma n20b_LP_one (p : ℂ) : n20b_LP 1 p 1 0 1 := fun e _ ↦ by
  rw [mul_one, mul_one, one_mul, Nat.sub_zero]
  exact LEv.X_pow p e

lemma n20b_LP_zero (p : ℂ) (d : ℕ) : n20b_LP 0 p 0 d 0 := fun e _ ↦ by
  simpa using LEv.C (0 : ℂ) p

lemma n20b_LP_monomial (hp0 : p ≠ 0) (k : ℕ) :
    n20b_LP ((pp : ℂ⸨X⸩) ^ (-(k : ℤ))) p (p ^ k)⁻¹ k 1 := fun e he ↦ by
  have h := LEv.X_pow p (e - k)
  have e1 : (pp : ℂ⸨X⸩) ^ e * pp ^ (-(k : ℤ)) = pp ^ (e - k) := by
    rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero, ← zpow_natCast]
    congr 1
    omega
  have e2 : p ^ e * (p ^ k)⁻¹ = p ^ (e - k) := (pow_sub₀ _ hp0 he).symm
  rw [e1, e2, one_mul]
  exact h

lemma n20b_LP_add {g g' : ℂ⸨X⸩} {gv gv' : ℂ} {d : ℕ} {c c' : ℝ} (h : n20b_LP g p gv d c)
    (h' : n20b_LP g' p gv' d c') : n20b_LP (g + g') p (gv + gv') d (c + c') := fun e he ↦ by
  rw [mul_add, mul_add, add_mul]
  exact (h e he).add (h' e he)

lemma n20b_LP_two_mul {g : ℂ⸨X⸩} {gv : ℂ} {d : ℕ} {c : ℝ} (h : n20b_LP g p gv d c) :
    n20b_LP (2 * g) p (2 * gv) d (c + c) := by
  rw [two_mul, two_mul]
  exact n20b_LP_add h h

lemma n20b_LP_mono {g : ℂ⸨X⸩} {gv : ℂ} {d d' : ℕ} {c c' : ℝ} (h : n20b_LP g p gv d c)
    (hp : ‖p‖ ≤ 1) (hd : d ≤ d') (hc : c ≤ c') : n20b_LP g p gv d' c' := fun e he ↦ by
  refine (h e (hd.trans he)).mono ?_
  exact mul_le_mul hc (pow_le_pow_of_le_one (norm_nonneg _) hp (by omega)) (by positivity)
    ((n20b_LP_nonneg h).trans hc)

lemma n20b_LP_sign {g : ℂ⸨X⸩} {gv : ℂ} {d : ℕ} {c : ℝ} (h : n20b_LP g p gv d c) (m : ℕ) :
    n20b_LP ((-1) ^ m * g) p ((-1) ^ m * gv) d c := fun e he ↦ by
  have := ((LEv.one p).neg.pow m).mul (h e he)
  rw [one_pow, one_mul] at this
  rwa [mul_left_comm, mul_left_comm (p ^ e)]

lemma n20b_LP_sum {f : ℕ → ℂ⸨X⸩} {fv : ℕ → ℂ} {d : ℕ} (n : ℕ)
    (h : ∀ m < n, n20b_LP (f m) p (fv m) d 1) :
    n20b_LP (∑ m ∈ range n, f m) p (∑ m ∈ range n, fv m) d n := by
  induction n with
  | zero => simpa using n20b_LP_zero p d
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    exact n20b_LP_add (ih fun m hm ↦ h m (by omega)) (h n (by omega))

/-- `ψ_{n−1} = Σ_{m<n} (−1)^m p^{−m(m+1)}` at a complex point. -/
noncomputable def n20b_psi (p : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ range n, (-1) ^ m * (p ^ (m * (m + 1)))⁻¹

/-- `θ_j = 1 + 2Σ_{n=1}^{j} (−1)ⁿp^{−n²}` at a complex point. -/
noncomputable def n20b_theta (p : ℂ) (j : ℕ) : ℂ :=
  1 + 2 * ∑ m ∈ range j, (-1) ^ (m + 1) * (p ^ ((m + 1) ^ 2))⁻¹

/-- The formal `ψ_{n−1}` (`psiS n`) is a Laurent polynomial with pole order `n(n−1)`. -/
lemma n20b_LP_psi (hp0 : p ≠ 0) (hp : ‖p‖ ≤ 1) (n : ℕ) :
    n20b_LP (psiS n) p (n20b_psi p n) (n * (n - 1)) n := by
  refine n20b_LP_sum n fun m hm ↦ ?_
  refine n20b_LP_mono (n20b_LP_sign (n20b_LP_monomial hp0 _) m) hp ?_ le_rfl
  rw [mul_comm n]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The formal `θ_j` (`thetaJ j`) is a Laurent polynomial with pole order `j²`. -/
lemma n20b_LP_theta (hp0 : p ≠ 0) (hp : ‖p‖ ≤ 1) (j : ℕ) :
    n20b_LP (thetaJ j) p (n20b_theta p j) (j ^ 2) (1 + (j + j)) := by
  have h1 := n20b_LP_mono (n20b_LP_one p) hp (Nat.zero_le (j ^ 2)) le_rfl
  have h2 : n20b_LP (∑ m ∈ range j, (-1) ^ (m + 1) * (pp : ℂ⸨X⸩) ^ (-(((m + 1) ^ 2 : ℕ) : ℤ))) p
      (∑ m ∈ range j, (-1) ^ (m + 1) * (p ^ ((m + 1) ^ 2))⁻¹) (j ^ 2) j :=
    n20b_LP_sum j fun m hm ↦ n20b_LP_mono (n20b_LP_sign (n20b_LP_monomial hp0 _) (m + 1)) hp
      (Nat.pow_le_pow_left (by omega) 2) le_rfl
  exact n20b_LP_add h1 (n20b_LP_two_mul h2)

/-! ### The denominators -/

/-- `1/(X²; X²)_n` evaluates to `1/(p²; p²)_n`, with a bound uniform in `n`. -/
lemma n20b_lev_inv_poch (hp : ‖p‖ < 1) : ∃ C : ℝ, ∀ n : ℕ,
    LEv ((((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_n)⁻¹) p ((p ^ 2; p ^ 2)_n)⁻¹ C := by
  have hQ : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg p]
  set r : ℝ := ‖p ^ 2‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine ⟨(qPochhammerInf r r)⁻¹, fun n ↦ ?_⟩
  have h := LEv.inv_qPochhammer (𝕜 := ℂ) hQ n
  rw [← LEv.expandL_iff (N := 2), map_inv₀, map_qPochhammer, expandL_X] at h
  refine h.mono ?_
  have h1 := qPochhammerInf_norm_pos hrn
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hrn n
  rw [Real.norm_of_nonneg hr0] at h1 h2
  have h4 : 0 ≤ qPochhammer r r n := prod_nonneg fun i _ ↦ by
    have : r * r ^ i ≤ 1 := by
      rw [← pow_succ']; exact pow_le_one₀ hr0 (by linarith)
    linarith
  rw [Real.norm_of_nonneg h4] at h2
  have h3 : ∏ i ∈ range n, (1 - r ^ (i + 1))⁻¹ = (qPochhammer r r n)⁻¹ := by
    rw [qPochhammer, prod_inv_distrib]
    congr 1
    exact prod_congr rfl fun i _ ↦ by rw [pow_succ']
  rw [h3]
  exact inv_anti₀ h1 h2

/-- `1/(1 − X^{k+1})` evaluates to `1/(1 − p^{k+1})`, with a bound uniform in `k`. -/
lemma n20b_lev_inv_one_sub (hp : ‖p‖ < 1) (k : ℕ) :
    LEv ((1 - (pp : ℂ⸨X⸩) ^ (k + 1))⁻¹) p (1 - p ^ (k + 1))⁻¹ (1 - ‖p‖)⁻¹ := by
  have hX : (pp : ℂ⸨X⸩) ^ (k + 1) = HahnSeries.single ((k + 1 : ℕ) : ℤ) 1 := by
    rw [pp, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hle : ‖p‖ ^ (k + 1) ≤ ‖p‖ := pow_le_of_le_one (norm_nonneg _) hp.le (by omega)
  refine (LEv.inv_one_sub (LEv.X_pow p (k + 1)) ?_ (by linarith)).mono ?_
  · change ((pp : ℂ⸨X⸩) ^ (k + 1)).coeff 0 = 0
    rw [hX, HahnSeries.coeff_single_of_ne (by omega)]
  · exact inv_anti₀ (by linarith) (by linarith)

/-! ### Sums -/

/-- **Sums of Laurent-polynomial terms.** If `f = Σ_j X^{E_j}·g_j·w_j` `X`-adically, the `g_j`
are Laurent polynomials with pole order `d_j ≤ E_j − j` and `c_j ≤ a·j + b` monomials, and the
`w_j` evaluate with a uniform bound, then `f` evaluates at `p` to `Σ_j p^{E_j}·g_j(p)·w_j(p)`. -/
theorem n20b_lev_sum (hp : ‖p‖ < 1) {f : ℂ⸨X⸩} {F : ℕ → ℂ⸨X⸩} {E : ℕ → ℕ} {g w : ℕ → ℂ⸨X⸩}
    {gv wv : ℕ → ℂ} {d : ℕ → ℕ} {c : ℕ → ℝ} {a b W : ℝ}
    (hf : HasSum F f) (hF : ∀ j, F j = pp ^ E j * g j * w j)
    (hg : ∀ j, n20b_LP (g j) p (gv j) (d j) (c j)) (hE : ∀ j, d j + j ≤ E j)
    (hc : ∀ j, c j ≤ a * j + b) (hw : ∀ j, LEv (w j) p (wv j) W) :
    ∃ B, LEv f p (∑' j, p ^ E j * gv j * wv j) B := by
  have hr0 := norm_nonneg p
  have hW : 0 ≤ W := (hw 0).nonneg
  have hB : Summable fun j : ℕ ↦ (a * j + b) * ‖p‖ ^ j * W := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖p‖) (by rwa [norm_norm])
    have h0 := summable_geometric_of_lt_one hr0 hp
    refine (((h1.mul_left a).add (h0.mul_left b)).mul_right W).congr fun j ↦ ?_
    simp only [pow_one]
    ring
  have hl : ∀ j, LEv (F j) p (p ^ E j * gv j * wv j) ((a * j + b) * ‖p‖ ^ j * W) := fun j ↦ by
    rw [hF]
    have hEj := hE j
    refine ((hg j (E j) (by omega)).mul (hw j)).mono ?_
    have hc0 := n20b_LP_nonneg (hg j)
    have h1 : ‖p‖ ^ (E j - d j) ≤ ‖p‖ ^ j := pow_le_pow_of_le_one hr0 hp.le (by omega)
    have : c j * ‖p‖ ^ (E j - d j) ≤ (a * j + b) * ‖p‖ ^ j :=
      mul_le_mul (hc j) h1 (by positivity) (hc0.trans (hc j))
    exact mul_le_mul_of_nonneg_right this hW
  exact ⟨_, (LEv.hasSum hf hl hB).1⟩

/-- The right-hand sums of Theorem 44 converge `X`-adically. -/
lemma n20b_summable_rhs {g : ℕ → ℂ⸨X⸩} (hg : ∀ k, Valued.v (g k) ≤ exp ((k : ℤ) ^ 2)) :
    Summable fun k : ℕ ↦ (pp : ℂ⸨X⸩) ^ (2 * k ^ 2 + 3 * k) * g k /
      (((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1))) := by
  refine LaurentSeries.summable_of_valuation_le 0 fun k ↦ ?_
  rw [map_div₀, map_mul, map_mul, hQv, v_one_sub (by omega), mul_one, div_one, v_pp_pow]
  calc exp (-((2 * k ^ 2 + 3 * k : ℕ) : ℤ)) * Valued.v (g k)
      ≤ exp (-((2 * k ^ 2 + 3 * k : ℕ) : ℤ)) * exp ((k : ℤ) ^ 2) := mul_le_mul_right (hg k) _
    _ = exp (-((2 * k ^ 2 + 3 * k : ℕ) : ℤ) + (k : ℤ) ^ 2) := (exp_add _ _).symm
    _ ≤ exp (-(k : ℤ) + 0) := by
        rw [exp_le_exp]; push_cast; nlinarith

end MockTheta.N20
