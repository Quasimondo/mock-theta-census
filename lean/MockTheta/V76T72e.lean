module

public import MockTheta.V76T72d
public import QSeries.Analytic.LaurentUnique
import Mathlib.Tactic

/-!
# Theorem 72 (d) of v76 over `ℂ`

The right side of Theorem 72 (c), `(q²;q²)∞·z·j(qz²;q²)/(z;q)∞`, is the Laurent series
`(q²;q²)∞·Σ_{k∈ℤ, m≥0} (−1)ᵏq^{k²}z^{2k+m+1}/(q;q)_m`; comparing coefficients
(`QSeries.Analytic.laurent_coeff_eq`) gives the closed form of `Υ_i`.
-/

@[expose] public section

namespace MockTheta.V76C

open QSeries.Analytic QSeries.Identities Finset Filter Topology Set

variable {q : ℂ}

/-- `1/(q;q)_n` for `n ≥ 0`, `0` for `n < 0`. -/
noncomputable def cinvP (q : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then (qPochhammer q q n.toNat)⁻¹ else 0

/-- The terms `(−1)ᵏq^{k²}z^{2k}` of `j(qz²;q²)`. -/
noncomputable def cjt (q z : ℂ) (k : ℤ) : ℂ := (-1) ^ k * q ^ (k ^ 2) * z ^ (2 * k)

lemma choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul le_rfl (Nat.sub_le n 1))

lemma summable_norm_cjt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    Summable fun k ↦ ‖cjt q z k‖ := by
  have hr := norm_pos_iff.mpr hq0
  have hz := norm_pos_iff.mpr hz0
  have key : ∀ (n : ℕ) (e : ℕ), n.choose 2 ≤ e → ‖q‖ ^ e ≤ ‖q‖ ^ n.choose 2 := fun n e h ↦
    pow_le_pow_of_le_one hr.le hq.le h
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine (summable_pow_choose_two_mul_pow hr hq (‖z‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [cjt, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      norm_zpow, show ((n : ℤ)) ^ 2 = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring,
      show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_mul]
    exact mul_le_mul_of_nonneg_right (key n _ (choose_two_le_sq n)) (by positivity)
  · refine ((summable_pow_choose_two_mul_pow hr hq (‖z‖ ^ 2)⁻¹).mul_left
      (‖z‖ ^ 2)⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [cjt, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      norm_zpow, show (-((n : ℤ) + 1)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      show 2 * -((n : ℤ) + 1) = -((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
    calc ‖q‖ ^ ((n + 1) ^ 2) * ((‖z‖ ^ 2)⁻¹) ^ (n + 1)
        ≤ ‖q‖ ^ n.choose 2 * ((‖z‖ ^ 2)⁻¹) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (key n _ ((choose_two_le_sq n).trans
            (Nat.pow_le_pow_left (by omega) 2))) (by positivity)
      _ = _ := by rw [pow_succ]; ring

lemma hasSum_cjt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    HasSum (cjt q z) (cg q z) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h := hasSum_jacobi_triple (pow_ne_zero 2 hq0) hq2 (t := q * z ^ 2)
    (mul_ne_zero hq0 (pow_ne_zero 2 hz0))
  rw [show q ^ 2 / (q * z ^ 2) = q / z ^ 2 by field_simp] at h
  rw [show cg q z = qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q * z ^ 2) (q ^ 2) *
    qPochhammerInf (q / z ^ 2) (q ^ 2) by rw [cg]; ring]
  refine h.congr_fun fun k ↦ ?_
  have e := zChoose2_mul_two k
  rw [cjt, ← zpow_natCast q 2, ← zpow_mul, mul_zpow, ← zpow_natCast z 2, ← zpow_mul,
    mul_assoc, mul_assoc, ← mul_assoc (q ^ _), ← zpow_add₀ hq0]
  congr 3
  linear_combination -e

/-- `(−1)ᵏq^{k²}z^{2k}·z^m/(q;q)_m`. -/
noncomputable def cW (q z : ℂ) (x : ℤ × ℕ) : ℂ := cjt q z x.1 * (z ^ x.2 / qPochhammer q q x.2)

/-- The same terms indexed by `(i, k)`, `i = 2k + m + 1`. -/
noncomputable def cV (q z : ℂ) (x : ℤ × ℤ) : ℂ :=
  (-1) ^ x.2 * q ^ (x.2 ^ 2) * z ^ (x.1 - 1) * cinvP q (x.1 - 1 - 2 * x.2)

/-- `(k, m) ↦ (2k + m + 1, k)`. -/
def gmap (x : ℤ × ℕ) : ℤ × ℤ := (2 * x.1 + x.2 + 1, x.1)

lemma gmap_injective : Function.Injective gmap := fun x y h ↦ by
  simp only [gmap, Prod.mk.injEq] at h
  exact Prod.ext h.2 (by omega)

lemma cV_gmap {z : ℂ} (hz0 : z ≠ 0) (x : ℤ × ℕ) : cV q z (gmap x) = cW q z x := by
  have hc : cinvP q (2 * x.1 + x.2 + 1 - 1 - 2 * x.1) = (qPochhammer q q x.2)⁻¹ := by
    rw [show 2 * x.1 + x.2 + 1 - 1 - 2 * x.1 = (x.2 : ℤ) by ring]
    simp [cinvP]
  simp only [cV, cW, cjt, gmap]
  rw [hc, show 2 * x.1 + x.2 + 1 - 1 = 2 * x.1 + (x.2 : ℤ) by ring, zpow_add₀ hz0, zpow_natCast]
  ring

lemma cV_notMem {z : ℂ} {x : ℤ × ℤ} (hx : x ∉ Set.range gmap) : cV q z x = 0 := by
  have : ¬ 0 ≤ x.1 - 1 - 2 * x.2 := fun h ↦ hx ⟨(x.2, (x.1 - 1 - 2 * x.2).toNat),
    Prod.ext (by simp only [gmap]; omega) rfl⟩
  simp only [cV, cinvP, this, ↓reduceIte, mul_zero]

lemma summable_norm_cW (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Summable fun x ↦ ‖cW q z x‖ :=
  ((summable_norm_cjt hq0 hq hz0).mul_of_nonneg (summable_pow_div hq hz).norm
    (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).congr fun _ ↦ (norm_mul _ _).symm

lemma summable_norm_cV (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Summable fun x ↦ ‖cV q z x‖ := by
  rw [← gmap_injective.summable_iff fun _ hx ↦ by rw [cV_notMem hx, norm_zero]]
  exact (summable_norm_cW hq0 hq hz0 hz).congr fun x ↦ by
    simp only [Function.comp_apply, cV_gmap hz0]

lemma hasSum_cV (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (cV q z) (cg q z * (qPochhammerInf z q)⁻¹) := by
  rw [← gmap_injective.hasSum_iff fun x hx ↦ cV_notMem hx]
  have h := (hasSum_cjt hq0 hq hz0).mul (hasSum_inv_qPochhammerInf hq hz)
    (summable_norm_cW hq0 hq hz0 hz).of_norm
  exact h.congr_fun fun x ↦ by simp only [Function.comp_apply, cV_gmap hz0, cW]

/-- `c_i = Σ_k (−1)ᵏq^{k²}/(q;q)_{i−1−2k}`. -/
noncomputable def cC (q : ℂ) (i : ℤ) : ℂ :=
  ∑' k : ℤ, (-1) ^ k * q ^ (k ^ 2) * cinvP q (i - 1 - 2 * k)

lemma cV_eq (z : ℂ) (x : ℤ × ℤ) :
    cV q z x = z ^ (x.1 - 1) * ((-1) ^ x.2 * q ^ (x.2 ^ 2) * cinvP q (x.1 - 1 - 2 * x.2)) := by
  rw [cV]; ring

/-- The Laurent expansion of the right side of Theorem 72 (c). -/
lemma hasSum_rhs (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun i ↦ qPochhammerInf (q ^ 2) (q ^ 2) * cC q i * z ^ i)
      (qPochhammerInf (q ^ 2) (q ^ 2) * z * cg q z / qPochhammerInf z q) := by
  have hs := summable_norm_cV hq0 hq hz0 hz
  have h := (hasSum_cV hq0 hq hz0 hz).prod_fiberwise fun i ↦ (hs.of_norm.prod_factor i).hasSum
  have h2 := h.mul_left (qPochhammerInf (q ^ 2) (q ^ 2) * z)
  convert h2 using 1
  · funext i
    simp only [cV_eq, cC]
    rw [tsum_mul_left]
    have hz' : z * z ^ (i - 1) = z ^ i := by rw [← zpow_one_add₀ hz0, add_sub_cancel]
    rw [← hz']; ring
  · ring

lemma summable_norm_rhs (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Summable fun i ↦ ‖qPochhammerInf (q ^ 2) (q ^ 2) * cC q i * z ^ i‖ := by
  have hs := summable_norm_cV hq0 hq hz0 hz
  refine (hs.prod.mul_left (‖qPochhammerInf (q ^ 2) (q ^ 2)‖ * ‖z‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have e : cC q i * z ^ i = z * ∑' k, cV q z (i, k) := by
    simp only [cV_eq, cC]
    rw [tsum_mul_left, ← mul_assoc, ← zpow_one_add₀ hz0, add_sub_cancel, mul_comm]
  rw [mul_assoc, e, norm_mul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (norm_nonneg _)
  exact norm_tsum_le_tsum_norm (hs.prod_factor i)

/-- Coefficients: `q^{i(i−1)/2}Υ_i = (q²;q²)∞·c_i`. -/
theorem zpow_mul_cUps (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    q ^ zChoose2 i * cUps q i = qPochhammerInf (q ^ 2) (q ^ 2) * cC q i := by
  set R : ℝ := (‖q‖ + 1) / 2
  have hR1 : ‖q‖ < R := by simp only [R]; linarith
  have hR2 : R < 1 := by simp only [R]; linarith
  have hR0 : 0 < R := (norm_nonneg q).trans_lt hR1
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hR0' : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  refine laurent_coeff_eq (a := fun i ↦ q ^ zChoose2 i * cUps q i)
    (b := fun i ↦ qPochhammerInf (q ^ 2) (q ^ 2) * cC q i) hR0 ?_ ?_ (fun z hz ↦ ?_) i
  · refine (summable_norm_Ups hq0 hq (by rw [hRn]; exact hR1) (by rw [hRn]; exact hR2)).congr
      fun i ↦ ?_
    simp only [norm_mul, norm_zpow, hRn]; ring
  · refine (summable_norm_rhs hq0 hq hR0' (by rw [hRn]; exact hR2)).congr fun i ↦ ?_
    simp only [norm_mul, norm_zpow, hRn]
  · have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact hR0.ne' hz.symm
    obtain ⟨hc, he⟩ := theorem72_c hq0 hq (hz ▸ hR1) (hz ▸ hR2)
    refine ⟨_, hc.congr_fun fun i ↦ by ring, ?_⟩
    rw [he]
    exact (hasSum_rhs hq0 hq hz0 (hz ▸ hR2)).congr_fun fun i ↦ rfl

lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- **Theorem 72 (d)** (v76): for all `i ∈ ℤ`,
`Υ_i = (q²;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²}/(q;q)_{i−1+2k}`.

Scope: `q ∈ ℂ`, `0 < |q| < 1` (the paper adds "hence as an identity of Laurent series in `q`";
that formal transfer is not part of this statement); `Υ_i` is `cUps q i` (`theorem72_c`);
`1/(q;q)_n` for `n < 0` is `0` (`cinvP`), so the sum runs over `k ≥ (1 − i)/2`; `i(i−1)/2` is
`zChoose2 i`; the sum over `k ∈ ℤ` as `tsum`.
[formalises: v76 Theorem 72 (d)] -/
theorem theorem72_d (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ) :
    cUps q i = qPochhammerInf (q ^ 2) (q ^ 2) * q ^ (-zChoose2 i) *
      ∑' k : ℤ, (-1) ^ k * q ^ (k ^ 2) * cinvP q (i - 1 + 2 * k) := by
  have h := zpow_mul_cUps hq0 hq i
  have e : cC q i = ∑' k : ℤ, (-1) ^ k * q ^ (k ^ 2) * cinvP q (i - 1 + 2 * k) := by
    rw [cC, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, neg_one_zpow_neg, neg_sq]
    ring_nf
  rw [← e, zpow_neg, mul_comm (qPochhammerInf _ _), mul_assoc, ← h]
  field_simp

lemma cinvP_nat (n : ℕ) : cinvP q n = (qPochhammer q q n)⁻¹ := by simp [cinvP]

/-- **Proposition U** (v73), as Theorem 72 (d) at `i = 0, 1` (v76, Corollary to Theorem 72):
`Υ₀ = −(q²;q²)∞·Σ_k (−1)ᵏq^{(k+1)²}/(q;q)_{2k+1}` and `Υ₁ = (q²;q²)∞·Σ_k (−1)ᵏq^{k²}/(q;q)_{2k}`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`, `q` in the role of `Q`; `Υ_i` is `cUps q i` (`theorem72_c`);
`Q^{1/4}h_o` and `h′_e` written as the series `Σ_k (−1)ᵏQ^{(k+1)²}/(Q;Q)_{2k+1}` and
`Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{2k}` (v76, Corollary to Theorem 72); the identities of formal power
series in `Q` are not part of this statement.
[formalises: v73 Proposition U (over ℂ, not as series in Q)] -/
theorem propositionU (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    cUps q 0 = -(qPochhammerInf (q ^ 2) (q ^ 2) *
      ∑' k : ℕ, (-1) ^ k * q ^ ((k + 1) ^ 2) / qPochhammer q q (2 * k + 1)) ∧
    cUps q 1 = qPochhammerInf (q ^ 2) (q ^ 2) *
      ∑' k : ℕ, (-1) ^ k * q ^ (k ^ 2) / qPochhammer q q (2 * k) := by
  constructor
  · rw [theorem72_d hq0 hq 0, show zChoose2 0 = 0 by decide, neg_zero, zpow_zero, mul_one,
      ← mul_neg, ← tsum_neg]
    congr 1
    have hinj : Function.Injective fun k : ℕ ↦ (k : ℤ) + 1 := fun a b h ↦ by simpa using h
    rw [← hinj.tsum_eq fun k hk ↦ ?_]
    · refine tsum_congr fun k ↦ ?_
      rw [show (0 : ℤ) - 1 + 2 * ((k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
        cinvP_nat, zpow_add_one₀ (by norm_num), show ((k : ℤ) + 1) ^ 2 = ((k + 1) ^ 2 : ℕ) by
          push_cast; ring, zpow_natCast, zpow_natCast]
      ring
    · by_contra hr
      apply hk
      have : ¬ 0 ≤ (0 : ℤ) - 1 + 2 * k := fun h ↦ hr ⟨(k - 1).toNat, by simp only; omega⟩
      simp only [cinvP, this, ↓reduceIte, mul_zero]
  · rw [theorem72_d hq0 hq 1, show zChoose2 1 = 0 by decide, neg_zero, zpow_zero, mul_one]
    congr 1
    rw [← Nat.cast_injective.tsum_eq fun k hk ↦ ?_]
    · refine tsum_congr fun k ↦ ?_
      rw [show (1 : ℤ) - 1 + 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, cinvP_nat,
        show (k : ℤ) ^ 2 = ((k ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
      ring
    · by_contra hr
      apply hk
      have : ¬ 0 ≤ (1 : ℤ) - 1 + 2 * k := fun h ↦ hr ⟨k.toNat, by omega⟩
      simp only [cinvP, this, ↓reduceIte, mul_zero]

end MockTheta.V76C
