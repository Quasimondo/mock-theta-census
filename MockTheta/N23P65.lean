module

public import MockTheta.N23P64
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# Lemma P65 (v90) over `ℂ`: the connection formula at `μ = Q^{1/2}`

Notation of `MockTheta.N23Defs`: `s = Q^{1/4}` with `0 < |s| < 1`, `Q = s⁴`, `r = Q^{1/2} = s²`,
`Hi(ζ) = Σ_{n≥0} (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)ₙ` (`n23_Hi`), `j_r(t) = j(t; r)`, `J = (Q; Q)∞`,
`R_μ` (`n20_R`), `z = −ζ²`.

Results:

* `n23_P65_key`: `(−1)ᵐ(r; Q)∞² = r^{m²}·(rQᵐ; Q)∞·(r/Qᵐ; Q)∞` for `m ∈ ℤ`
  (the termwise identity of the text, from the quasi-periodicity of `j(·; Q)`);
* `n23_P65_hasSum_Hi`, `n23_P65_differentiable_Hi`: the series `Hi(ζ)` converges absolutely
  for every `ζ`, and `Hi` is entire;
* `n23_P65_hasSum_even`: the Laurent series of the even part of `Hi(−ζ)·j_r(ζQ^{−1/4})`, summed
  with Euler's identity;
* `n23_P65_even_eq`: (1) of v90 §1;
* `n23_P65_jTheta_mul_neg`: `j_r(x)·j_r(−x) = j(x²; Q)·(r; Q)∞²·J`;
* `n23_lemmaP65`: Lemma P65 of v90.
-/

@[expose] public section

namespace MockTheta.N23

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N20

variable {s : ℂ}

/-! ### The base -/

/-- `|Q| < 1`. -/
theorem n23_P65_norm_four (hs : ‖s‖ < 1) : ‖s ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)

/-- `r = s²` is not in `Q^ℤ`. -/
theorem n23_P65_ne_zpow (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℤ) : s ^ 2 ≠ (s ^ 4) ^ k := by
  intro h
  have h1 : ‖s‖ ^ (2 : ℤ) = ‖s‖ ^ (4 * k) := by
    have h' := congrArg norm h
    rw [norm_pow, norm_zpow, norm_pow, ← zpow_natCast, ← zpow_natCast ‖s‖ 4, ← zpow_mul] at h'
    exact_mod_cast h'
  have h2 : (2 : ℤ) = 4 * k := zpow_right_injective₀ (norm_pos_iff.mpr hs0) hs.ne h1
  omega

/-- `2·n(n−1)/2 + n = n²`. -/
theorem n23_P65_two_choose (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [choose_two_succ']; nlinarith [ih]

/-- The product identity behind Lemma P65:
`(−1)ᵐ(s²; s⁴)∞² = s^{2m²}(s^{4m+2}; s⁴)∞(s^{2−4m}; s⁴)∞` for `m ∈ ℤ`. -/
theorem n23_P65_key (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (m : ℤ) :
    (-1 : ℂ) ^ m * qPochhammerInf (s ^ 2) (s ^ 4) ^ 2 =
      s ^ (2 * m ^ 2) * qPochhammerInf (s ^ (4 * m + 2)) (s ^ 4) *
        qPochhammerInf (s ^ (2 - 4 * m)) (s ^ 4) := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_P65_norm_four hs
  have hJ := qPochhammerInf_self_ne_zero hQ
  have h3 := jTheta_zpow_mul hQ0 hQ (pow_ne_zero 2 hs0) m
  have e1 : (s ^ 4) ^ m * s ^ 2 = s ^ (4 * m + 2) := by
    rw [← zpow_natCast s 4, ← zpow_mul, ← zpow_natCast s 2, ← zpow_add₀ hs0]; norm_num
  have e2 : s ^ 4 / s ^ (4 * m + 2) = s ^ (2 - 4 * m) := by
    rw [← zpow_natCast s 4, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ hs0]
    congr 1; push_cast; ring
  have e3 : s ^ 4 / s ^ 2 = s ^ 2 := by field_simp
  rw [e1, jTheta, jTheta, e2, e3] at h3
  have hc := zChoose2_mul_two m
  have e4 : (s ^ 4) ^ (-zChoose2 m) * (s ^ 2) ^ (-m) = s ^ (-(2 * m ^ 2)) := by
    rw [← zpow_natCast s 4, ← zpow_mul, ← zpow_natCast s 2, ← zpow_mul, ← zpow_add₀ hs0]
    congr 1; push_cast; linear_combination (-2) * hc
  have hpm : s ^ (2 * m ^ 2) * s ^ (-(2 * m ^ 2)) = 1 := by
    rw [← zpow_add₀ hs0]; simp
  apply mul_left_cancel₀ hJ
  linear_combination (-(s ^ (2 * m ^ 2))) * h3 -
    ((-1 : ℂ) ^ m * qPochhammerInf (s ^ 2) (s ^ 4) ^ 2 * qPochhammerInf (s ^ 4) (s ^ 4) *
      s ^ (2 * m ^ 2)) * e4 -
    ((-1 : ℂ) ^ m * qPochhammerInf (s ^ 2) (s ^ 4) ^ 2 * qPochhammerInf (s ^ 4) (s ^ 4)) * hpm

/-! ### The two series -/

/-- The terms of `Hi(ζ)`. -/
noncomputable def n23_P65_hiT (s ζ : ℂ) (n : ℕ) : ℂ :=
  (-ζ) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n

/-- The terms of the triple product `j(t; r)`, `r = s²`. -/
noncomputable def n23_P65_jrT (s t : ℂ) (k : ℤ) : ℂ := (-1) ^ k * (s ^ 2) ^ zChoose2 k * t ^ k

/-- A bound for the terms of `Hi(ζ)`. -/
theorem n23_P65_norm_hiT_le (hs : ‖s‖ < 1) (ζ : ℂ) (n : ℕ) :
    ‖n23_P65_hiT s ζ n‖ ≤
      (‖s‖ ^ 2) ^ n.choose 2 * (‖ζ‖ * ‖s‖ ^ 3) ^ n / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖ := by
  have hQ := n23_P65_norm_four hs
  have h1 := qPochhammerInf_norm_pos hQ
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hQ n
  have e : ‖s‖ ^ (n ^ 2 + 2 * n) = (‖s‖ ^ 2) ^ n.choose 2 * (‖s‖ ^ 3) ^ n := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have := n23_P65_two_choose n
    omega
  rw [n23_P65_hiT, norm_div, norm_mul, norm_pow, norm_neg, norm_pow, e, mul_pow,
    show ‖ζ‖ ^ n * ((‖s‖ ^ 2) ^ n.choose 2 * (‖s‖ ^ 3) ^ n) =
      (‖s‖ ^ 2) ^ n.choose 2 * (‖ζ‖ ^ n * (‖s‖ ^ 3) ^ n) by ring]
  gcongr

/-- The series `Hi(ζ)` converges absolutely for every `ζ`. -/
theorem n23_P65_summable_norm_hiT (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    Summable fun n : ℕ ↦ ‖n23_P65_hiT s ζ n‖ :=
  ((summable_pow_choose_two_mul_pow (ρ := ‖s‖ ^ 2) (pow_pos (norm_pos_iff.mpr hs0) 2)
    (pow_lt_one₀ (norm_nonneg s) hs two_ne_zero) (‖ζ‖ * ‖s‖ ^ 3)).div_const _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (n23_P65_norm_hiT_le hs ζ)

/-- `Σ_n (−ζ)ⁿs^{n²+2n}/(Q; Q)ₙ = Hi(ζ)`. -/
theorem n23_P65_hasSum_Hi (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    HasSum (n23_P65_hiT s ζ) (n23_Hi s ζ) :=
  (n23_P65_summable_norm_hiT hs0 hs ζ).of_norm.hasSum

/-- `Hi` is entire. -/
theorem n23_P65_differentiable_Hi (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    Differentiable ℂ (n23_Hi s) := by
  intro ζ₀
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖ζ₀‖ + 1)) := Metric.isOpen_ball
  have hζ₀ : ζ₀ ∈ Metric.ball (0 : ℂ) (‖ζ₀‖ + 1) := by simp
  have hd : DifferentiableOn ℂ (n23_Hi s) (Metric.ball 0 (‖ζ₀‖ + 1)) := by
    have e : n23_Hi s = fun ζ ↦ ∑' n : ℕ, n23_P65_hiT s ζ n := rfl
    rw [e]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n ↦ (‖s‖ ^ 2) ^ n.choose 2 * ((‖ζ₀‖ + 1) * ‖s‖ ^ 3) ^ n /
        qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖)
      ((summable_pow_choose_two_mul_pow (pow_pos (norm_pos_iff.mpr hs0) 2)
        (pow_lt_one₀ (norm_nonneg s) hs two_ne_zero) _).div_const _) (fun n ↦ ?_) hU
      fun n ζ hζ ↦ ?_
    · simp only [n23_P65_hiT]
      exact ((((differentiable_id.neg).pow n).mul_const _).div_const _).differentiableOn
    · have hζ' : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := (mem_ball_zero_iff.mp hζ).le
      have h1 := qPochhammerInf_norm_pos (n23_P65_norm_four hs)
      refine (n23_P65_norm_hiT_le hs ζ n).trans ?_
      gcongr
  exact (hd ζ₀ hζ₀).differentiableAt (hU.mem_nhds hζ₀)

/-- The triple product `j(t; r) = Σ_k (−1)ᵏr^{k(k−1)/2}tᵏ`. -/
theorem n23_P65_hasSum_jrT (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {t : ℂ} (ht : t ≠ 0) :
    HasSum (n23_P65_jrT s t) (jTheta (s ^ 2) t) :=
  hasSum_jTheta (pow_ne_zero 2 hs0) (norm_sq_lt_one hs) ht

/-- The triple product converges absolutely. -/
theorem n23_P65_summable_norm_jrT (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {t : ℂ} (ht : t ≠ 0) :
    Summable fun k : ℤ ↦ ‖n23_P65_jrT s t k‖ := by
  refine (summable_norm_theta (pow_ne_zero 2 hs0) (norm_sq_lt_one hs) ht).congr fun k ↦ ?_
  rw [n23_P65_jrT, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one,
    one_zpow, one_mul]

/-- The Cauchy product `Hi(ζ)·j(t; r)` as a sum over `ℕ × ℤ`. -/
theorem n23_P65_hasSum_prod (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun y : ℕ × ℤ ↦ n23_P65_hiT s ζ y.1 * n23_P65_jrT s t y.2)
      (n23_Hi s ζ * jTheta (s ^ 2) t) :=
  (n23_P65_hasSum_Hi hs0 hs ζ).mul (n23_P65_hasSum_jrT hs0 hs ht)
    (summable_mul_of_summable_norm (n23_P65_summable_norm_hiT hs0 hs ζ)
      (n23_P65_summable_norm_jrT hs0 hs ht))

/-! ### The coefficient of `ζ^{2M}` -/

/-- The exponent `2n² + 4n − 4Mn + 4M² − 4M`. -/
def n23_P65_E (M : ℤ) (n : ℕ) : ℤ := 2 * n ^ 2 + 4 * n - 4 * M * n + 4 * M ^ 2 - 4 * M

/-- The term `(n, 2M − n)` of the product `Hi(−ζ)·j_r(ζ/s)`. -/
theorem n23_P65_term_L (hs0 : s ≠ 0) {ζ : ℂ} (hζ0 : ζ ≠ 0) (M : ℤ) (n : ℕ) :
    n23_P65_hiT s (-ζ) n * n23_P65_jrT s (ζ / s) (2 * M - n) =
      ζ ^ (2 * M) * (-1) ^ n * s ^ n23_P65_E M n / qPochhammer (s ^ 4) (s ^ 4) n := by
  have e1 : ζ ^ n * ζ ^ (2 * M - n) = ζ ^ (2 * M) := by
    rw [← zpow_natCast, ← zpow_add₀ hζ0]; congr 1; ring
  have e2 : (-1 : ℂ) ^ (2 * M - n) = (-1) ^ n := by
    rw [zpow_sub₀ (by norm_num), (Even.neg_one_zpow ⟨M, by ring⟩ : (-1 : ℂ) ^ (2 * M) = 1),
      one_div, ← zpow_natCast, ← zpow_neg, ← inv_zpow', inv_neg, inv_one]
  have he := zChoose2_mul_two (2 * M - n)
  have e3 : s ^ (n ^ 2 + 2 * n) * (s ^ 2) ^ zChoose2 (2 * M - n) * s⁻¹ ^ (2 * M - n) =
      s ^ n23_P65_E M n := by
    rw [← zpow_natCast, ← zpow_natCast s 2, ← zpow_mul, inv_zpow', ← zpow_add₀ hs0,
      ← zpow_add₀ hs0]
    congr 1; unfold n23_P65_E; push_cast; linear_combination he
  rw [n23_P65_hiT, n23_P65_jrT, neg_neg, div_eq_mul_inv ζ s, mul_zpow, ← e1, ← e2, ← e3]
  ring

/-- The term of Euler's series for `s^{4M²−4M}(s^{6−4M}; Q)∞`. -/
theorem n23_P65_term_R (hs0 : s ≠ 0) (ζ : ℂ) (M : ℤ) (n : ℕ) :
    ζ ^ (2 * M) * s ^ (4 * M ^ 2 - 4 * M) * (eulerCoeff (s ^ 4) n * (s ^ (6 - 4 * M)) ^ n) =
      ζ ^ (2 * M) * (-1) ^ n * s ^ n23_P65_E M n / qPochhammer (s ^ 4) (s ^ 4) n := by
  have h2 := n23_P65_two_choose n
  have e : (s ^ 4) ^ n.choose 2 * (s ^ (6 - 4 * M)) ^ n =
      s ^ (n23_P65_E M n - (4 * M ^ 2 - 4 * M)) := by
    rw [← pow_mul, ← zpow_natCast (s ^ (6 - 4 * M)), ← zpow_mul,
      ← zpow_natCast s (4 * n.choose 2), ← zpow_add₀ hs0]
    congr 1; unfold n23_P65_E
    have h2' : ((2 * n.choose 2 + n : ℕ) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by rw [h2]
    push_cast at h2' ⊢; linear_combination 2 * h2'
  have h3 : s ^ (4 * M ^ 2 - 4 * M) * s ^ (n23_P65_E M n - (4 * M ^ 2 - 4 * M)) =
      s ^ n23_P65_E M n := by rw [← zpow_add₀ hs0]; congr 1; ring
  rw [eulerCoeff, ← h3, ← e]
  ring

theorem n23_P65_hiT_neg (s ζ : ℂ) (n : ℕ) :
    n23_P65_hiT s ζ n = (-1) ^ n * n23_P65_hiT s (-ζ) n := by
  rw [n23_P65_hiT, n23_P65_hiT, neg_neg, neg_pow]; ring

theorem n23_P65_jrT_neg (s t : ℂ) (k : ℤ) :
    n23_P65_jrT s (-t) k = (-1) ^ k * n23_P65_jrT s t k := by
  rw [n23_P65_jrT, n23_P65_jrT, neg_eq_neg_one_mul t, mul_zpow]; ring

/-- The even part of `Hi(−ζ)·j_r(ζ/s)` as a Laurent series in `ζ²`, the inner sum over `n` by
Euler's identity: `Σ_M 2ζ^{2M}s^{4M²−4M}(s^{6−4M}; Q)∞`. -/
theorem n23_P65_hasSum_even (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    HasSum (fun M : ℤ ↦ 2 * (ζ ^ (2 * M) * s ^ (4 * M ^ 2 - 4 * M) *
      qPochhammerInf (s ^ (6 - 4 * M)) (s ^ 4)))
      (n23_Hi s (-ζ) * jTheta (s ^ 2) (ζ / s) + n23_Hi s ζ * jTheta (s ^ 2) (-ζ / s)) := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_P65_norm_four hs
  rw [neg_div]
  set x := ζ / s with hxd
  have hx0 : x ≠ 0 := div_ne_zero hζ0 hs0
  have h1 := n23_P65_hasSum_prod hs0 hs (-ζ) hx0
  have h2 := n23_P65_hasSum_prod hs0 hs ζ (neg_ne_zero.mpr hx0)
  have hS := h1.add h2
  set F : ℕ × ℤ → ℂ := fun y ↦
    n23_P65_hiT s (-ζ) y.1 * n23_P65_jrT s x y.2 + n23_P65_hiT s ζ y.1 * n23_P65_jrT s (-x) y.2
    with hF
  have hFe : ∀ y : ℕ × ℤ, F y =
      (1 + (-1) ^ ((y.1 : ℤ) + y.2)) * (n23_P65_hiT s (-ζ) y.1 * n23_P65_jrT s x y.2) :=
    fun y ↦ by
      simp only [hF]
      rw [n23_P65_hiT_neg s ζ, n23_P65_jrT_neg, zpow_add₀ (by norm_num), zpow_natCast]; ring
  set ψ : ℕ × ℤ → ℕ × ℤ := fun y ↦ (y.1, 2 * y.2 - y.1) with hψd
  have hinj : Function.Injective ψ := fun a b h ↦ by
    simp only [hψd, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by have := h.1; omega)
  have hzero : ∀ y ∉ Set.range ψ, F y = 0 := fun y hy ↦ by
    rw [hFe]
    rcases Int.even_or_odd ((y.1 : ℤ) + y.2) with ⟨M, hM⟩ | ho
    · exact absurd ⟨(y.1, M), by simp only [hψd]; ext <;> simp; omega⟩ hy
    · rw [ho.neg_one_zpow]; ring
  have hψS := (hinj.hasSum_iff hzero).mpr hS
  have hrow : HasSum (fun y : ℕ × ℤ ↦ 2 * (ζ ^ (2 * y.2) * s ^ (4 * y.2 ^ 2 - 4 * y.2) *
      (eulerCoeff (s ^ 4) y.1 * (s ^ (6 - 4 * y.2)) ^ y.1)))
      (n23_Hi s (-ζ) * jTheta (s ^ 2) x + n23_Hi s ζ * jTheta (s ^ 2) (-x)) := by
    refine hψS.congr_fun fun y ↦ ?_
    change _ = F (y.1, 2 * y.2 - y.1)
    rw [hFe]
    dsimp only
    rw [n23_P65_term_R hs0, ← n23_P65_term_L hs0 hζ0,
      show ((y.1 : ℤ) + (2 * y.2 - y.1)) = 2 * y.2 by ring,
      (Even.neg_one_zpow ⟨y.2, by ring⟩ : (-1 : ℂ) ^ (2 * y.2) = 1)]
    ring
  set g : ℤ × ℕ → ℂ := fun y ↦ 2 * (ζ ^ (2 * y.1) * s ^ (4 * y.1 ^ 2 - 4 * y.1) *
      (eulerCoeff (s ^ 4) y.2 * (s ^ (6 - 4 * y.1)) ^ y.2)) with hg
  have hsw : HasSum g (n23_Hi s (-ζ) * jTheta (s ^ 2) x + n23_Hi s ζ * jTheta (s ^ 2) (-x)) :=
    (Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hrow
  have hfib : ∀ M : ℤ, HasSum (fun n : ℕ ↦ g (M, n)) (2 * (ζ ^ (2 * M) *
      s ^ (4 * M ^ 2 - 4 * M) * qPochhammerInf (s ^ (6 - 4 * M)) (s ^ 4))) := fun M ↦ by
    have h := (hasSum_qPochhammerInf_euler hQ0 hQ (s ^ (6 - 4 * M))).mul_left
      (2 * (ζ ^ (2 * M) * s ^ (4 * M ^ 2 - 4 * M)))
    rw [show 2 * (ζ ^ (2 * M) * s ^ (4 * M ^ 2 - 4 * M) *
      qPochhammerInf (s ^ (6 - 4 * M)) (s ^ 4)) = 2 * (ζ ^ (2 * M) *
        s ^ (4 * M ^ 2 - 4 * M)) * qPochhammerInf (s ^ (6 - 4 * M)) (s ^ 4) by ring]
    refine h.congr_fun fun n ↦ ?_
    simp only [hg]
    ring
  exact hsw.prod_fiberwise hfib

/-! ### (1) of v90 §1 and the lemma -/

/-- (1) of v90 §1, cleared of denominators:
`Hi(−ζ)·j_r(ζ/s) + Hi(ζ)·j_r(−ζ/s) = 2ζ²·(r; Q)∞·Ψ(r, −rζ²)`. -/
theorem n23_P65_even_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    n23_Hi s (-ζ) * jTheta (s ^ 2) (ζ / s) + n23_Hi s ζ * jTheta (s ^ 2) (-ζ / s) =
      2 * ζ ^ 2 * qPochhammerInf (s ^ 2) (s ^ 4) * n23_Psi (s ^ 4) (s ^ 2) (s ^ 2 * -ζ ^ 2) := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_P65_norm_four hs
  have hμ0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hμ := n23_P65_ne_zpow hs0 hs
  have hw : s ^ 2 * -ζ ^ 2 ≠ 0 := mul_ne_zero hμ0 (neg_ne_zero.mpr (pow_ne_zero 2 hζ0))
  have hΨ := (n23_P64_hasSum_Psi hQ0 hQ hμ0 hμ hw).mul_left
    (2 * ζ ^ 2 * qPochhammerInf (s ^ 2) (s ^ 4))
  have hE := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (n23_P65_hasSum_even hs0 hs hζ0)
  refine hE.unique (hΨ.congr_fun fun m ↦ ?_)
  simp only [Function.comp_apply, Equiv.coe_addRight, n23_P64_psiTerm]
  have hk := n23_P65_key hs0 hs m
  have hA := n23_P64_pinf_ne hQ0 hQ hμ m
  have e1 : s ^ 2 * (s ^ 4) ^ m = s ^ (4 * m + 2) := by
    rw [← zpow_natCast s 4, ← zpow_mul, ← zpow_natCast s 2, ← zpow_add₀ hs0]
    congr 1; push_cast; ring
  have e6 : (6 : ℤ) - 4 * (m + 1) = 2 - 4 * m := by ring
  have ea : s ^ (4 * (m + 1) ^ 2 - 4 * (m + 1)) =
      s ^ (2 * m ^ 2) * s ^ (2 * m ^ 2) * s ^ (2 * m) * s ^ (2 * m) := by
    rw [← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0]; congr 1; ring
  have eb : (s ^ 4) ^ zTri m = s ^ (2 * m ^ 2) * s ^ (2 * m) := by
    rw [← zpow_natCast s 4, ← zpow_mul, ← zpow_add₀ hs0]
    congr 1; push_cast; linear_combination 2 * zTri_mul_two m
  have ec : (s ^ 2 * -ζ ^ 2) ^ m = (-1) ^ m * s ^ (2 * m) * ζ ^ (2 * m) := by
    rw [show s ^ 2 * -ζ ^ 2 = -1 * s ^ 2 * ζ ^ 2 by ring, mul_zpow, mul_zpow,
      ← zpow_natCast s 2, ← zpow_mul, ← zpow_natCast ζ 2, ← zpow_mul]
    norm_num
  have ed : ζ ^ (2 * (m + 1)) = ζ ^ (2 * m) * ζ ^ 2 := by
    rw [mul_add, zpow_add₀ hζ0]; norm_num
  rw [e1] at hA ⊢
  rw [e6, ea, eb, ec, ed]
  field_simp
  linear_combination (-1 : ℂ) * hk

/-- `j_r(x)·j_r(−x) = j(x²; Q)·(r; Q)∞²·J` for `x = ζ/s`
(`j_r(x)·j_r(−x) = j(x²; Q)·J_r²/J` and `J_r = J·(r; Q)∞`). -/
theorem n23_P65_jTheta_mul_neg (hs : ‖s‖ < 1) (ζ : ℂ) :
    jTheta (s ^ 2) (ζ / s) * jTheta (s ^ 2) (-ζ / s) =
      jTheta (s ^ 4) (ζ ^ 2 / s ^ 2) * qPochhammerInf (s ^ 2) (s ^ 4) ^ 2 *
        qPochhammerInf (s ^ 4) (s ^ 4) := by
  have hr := norm_sq_lt_one hs
  have hr2 : (s ^ 2) ^ 2 = s ^ 4 := by ring
  have m1 := qPochhammerInf_mul_neg hr (ζ / s)
  have m2 := qPochhammerInf_mul_neg hr (s ^ 2 / (ζ / s))
  have eo := qPochhammerInf_even_mul_odd hr (s ^ 2)
  rw [hr2, div_pow] at m1
  rw [hr2, div_pow, hr2, div_pow] at m2
  rw [hr2, show s ^ 2 * s ^ 2 = s ^ 4 by ring] at eo
  rw [jTheta, jTheta, jTheta, neg_div, div_neg]
  linear_combination (qPochhammerInf (s ^ 2 / (ζ / s)) (s ^ 2) *
      qPochhammerInf (-(s ^ 2 / (ζ / s))) (s ^ 2) * qPochhammerInf (s ^ 2) (s ^ 2) ^ 2) * m1 +
    (qPochhammerInf (ζ ^ 2 / s ^ 2) (s ^ 4) * qPochhammerInf (s ^ 2) (s ^ 2) ^ 2) * m2 +
    (qPochhammerInf (ζ ^ 2 / s ^ 2) (s ^ 4) * qPochhammerInf (s ^ 4 / (ζ ^ 2 / s ^ 2)) (s ^ 4) *
      (qPochhammerInf (s ^ 2) (s ^ 2) +
        qPochhammerInf (s ^ 2) (s ^ 4) * qPochhammerInf (s ^ 4) (s ^ 4))) * eo

/-- **Lemma P65 of v90** over `ℂ`, the connection formula at `μ = Q^{1/2}`:
`R_{Q^{1/2}}(z) = ½J·[Hi(−ζ)/j_r(−ζQ^{−1/4}) + Hi(ζ)/j_r(ζQ^{−1/4})]`, `z = −ζ²`.

Scope: `s = Q^{1/4}` is a complex number with `0 < |s| < 1`, `Q = s⁴`, `r = Q^{1/2} = s²`,
`ζ ≠ 0`, and `j_r(ζ/s) ≠ 0`, `j_r(−ζ/s) ≠ 0`: the two together say `θ₁(rz) ≠ 0`, i.e. `z = −ζ²`
is off the spiral of the direction `r` (`n23_P65_jTheta_mul_neg`); on the spiral the left side
is `0` in Lean (division by `0`) and the right side is not `0` in general.
`R_μ = n20_R Q μ` is the function of v89, `Hi = n23_Hi s` (`N23Defs`), `j_r = jTheta (s ^ 2)`,
`J = (Q; Q)∞`. The proof is the one of the text: Lemma P64, then (1) of v90 §1
(`n23_P65_even_eq`) by comparison of the Laurent coefficients (`n23_P65_hasSum_even`, Euler's
identity) and `n23_P65_key`.
[formalises: v90 Lemma P65] -/
theorem n23_lemmaP65 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (h1 : jTheta (s ^ 2) (ζ / s) ≠ 0) (h2 : jTheta (s ^ 2) (-ζ / s) ≠ 0) :
    n20_R (s ^ 4) (s ^ 2) (-ζ ^ 2) = qPochhammerInf (s ^ 4) (s ^ 4) / 2 *
      (n23_Hi s (-ζ) / jTheta (s ^ 2) (-ζ / s) + n23_Hi s ζ / jTheta (s ^ 2) (ζ / s)) := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_P65_norm_four hs
  have hμ0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hμ := n23_P65_ne_zpow hs0 hs
  have hz : -ζ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ)
  have hP := n23_P64_pinf_ne_zero hQ0 hQ hμ
  have hJ := qPochhammerInf_self_ne_zero hQ
  have hprod := n23_P65_jTheta_mul_neg hs ζ
  have hev := n23_P65_even_eq hs0 hs hζ
  have hx : ζ ^ 2 / s ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hζ) hμ0
  have hT : jTheta (s ^ 4) (ζ ^ 2 / s ^ 2) ≠ 0 := fun h0 ↦
    mul_ne_zero h1 h2 (by rw [hprod, h0]; ring)
  have hθ : n20_theta (s ^ 4) (s ^ 2 * -ζ ^ 2) =
      -(jTheta (s ^ 4) (ζ ^ 2 / s ^ 2) * s ^ 2 / ζ ^ 2) := by
    rw [n20_theta, show -(s ^ 2 * -ζ ^ 2) = s ^ 4 * (ζ ^ 2 / s ^ 2) by field_simp,
      jTheta_mul_q hQ0 hQ hx]
    field_simp
  have hsum : n23_Hi s (-ζ) / jTheta (s ^ 2) (-ζ / s) + n23_Hi s ζ / jTheta (s ^ 2) (ζ / s) =
      2 * ζ ^ 2 * qPochhammerInf (s ^ 2) (s ^ 4) * n23_Psi (s ^ 4) (s ^ 2) (s ^ 2 * -ζ ^ 2) /
        (jTheta (s ^ 4) (ζ ^ 2 / s ^ 2) * qPochhammerInf (s ^ 2) (s ^ 4) ^ 2 *
          qPochhammerInf (s ^ 4) (s ^ 4)) := by
    rw [← hev, ← hprod, div_add_div _ _ h2 h1]
    ring
  rw [n23_P64_R_eq hQ0 hQ hμ0 hμ hz, hθ, hsum]
  field_simp

end MockTheta.N23
