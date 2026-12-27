module

public import MockTheta.N77AC2P406b
public import QSeries.Modular.OddCharHatInv
public import QSeries.Modular.EichlerPeriod
public import QSeries.Modular.ThetaEichler
import Mathlib.Tactic

/-!
# v287 Lemma P406 (3): the `S`-law of the theta vector `h^{(p)}` and `(M^{(p)})² = I`

For a prime `p ≥ 5`, `ℓ_p = (p − 1)/2` and `1 ≤ j ≤ ℓ_p` (index `j = i + 1`, `i : Fin ℓ_p`),
`h_j^{(p)}(z) = Σ_{n≥1} n χ_j^{(p)}(n) e^{πin²z/(12p)}` (`n77_ac2_hP`), `M^{(p)}` is the matrix
`(M_{jk})` (`n77_ac2_MpMat`) and `ρ_p = −M^{(p)}` (`n77_ac2_rhoP`). We prove
`h(−1/z) = (−iz)^{3/2} M h(z) = −(−iz)^{3/2} ρ_p h(z)` for `Im z > 0`, `ρ_p² = M² = I`, and that
`(h^{(p)}, ρ_p)` satisfies the hypotheses of `v53` Proposition P7
(`QSeries.Modular.EichlerHyp`).

The `S`-law is `v51` Lemma P1 (i) (here `QSeries.Modular.oddCharTheta_S_hat`) with part (2).
For `M² = I` the text applies the law twice and then uses the linear independence of the
`h_j`; we argue on the coefficients instead: `(χ̂)^ = χ` (`QSeries.Modular.oddCharHat_oddCharHat`)
and part (2) twice give `χ_j = Σ_l (M²)_{jl} χ_l`, and evaluating at `m = 6l − p` with part (1)
gives `(M²)_{jl} = δ_{jl}`.
-/

@[expose] public section

open Complex QSeries.Modular Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `h^{(p)}(z) = (F_{χ_j^{(p)}}(z))_{j=1}^{ℓ_p}` at level `12p`. -/
def n77_ac2_hP (p : ℕ) (z : ℂ) : Fin ((p - 1) / 2) → ℂ := fun i ↦
  oddCharTheta (12 * p) (n77_ac2_chiC p (i + 1)) z

/-- The matrix `M^{(p)} = (M_{jk})_{j,k=1}^{ℓ_p}`. -/
def n77_ac2_MpMat (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℂ :=
  fun i k ↦ n77_ac2_Mp p (i + 1) (k + 1)

/-- `ρ_p = −M^{(p)}`. -/
def n77_ac2_rhoP (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℂ :=
  -n77_ac2_MpMat p

lemma n77_ac2_chiP_abs (p j : ℕ) (n : ℤ) : |n77_ac2_chiP p j n| ≤ 4 := by
  unfold n77_ac2_chiP n77_ac2_psiM n77_ac2_ind
  split_ifs <;> norm_num

lemma n77_ac2_chiC_norm (p j : ℕ) (n : ℤ) : ‖n77_ac2_chiC p j n‖ ≤ 4 := by
  rw [n77_ac2_chiC, Complex.norm_intCast]
  exact_mod_cast n77_ac2_chiP_abs p j n

lemma n77_ac2_chiC_zero (p j : ℕ) : n77_ac2_chiC p j 0 = 0 := by
  have h := n77_ac2_chiC_odd p j 0
  rw [neg_zero] at h
  linear_combination h / 2

lemma n77_ac2_sum_fin (p : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Icc 1 ((p - 1) / 2), f k = ∑ i : Fin ((p - 1) / 2), f (i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1))]
  induction (p - 1) / 2 with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- `F` is linear over finite sums of odd periodic coefficients. -/
lemma n77_ac2_theta_sum {M : ℕ} (hM : 0 < M) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (c : ι → ℤ → ℂ) (hc : ∀ i, Function.Periodic (c i) (M : ℤ)) {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta M (fun n ↦ ∑ i ∈ s, a i * c i n) z = ∑ i ∈ s, a i * oddCharTheta M (c i) z := by
  simp only [oddCharTheta]
  calc _ = ∑' n : ℕ, ∑ i ∈ s, a i * ((n : ℂ) * c i n * cexp (π * I * (n : ℂ) ^ 2 * z / M)) := by
        congr 1
        funext n
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by
        rw [Summable.tsum_finsetSum fun i _ ↦ (summable_oddChar_nat hM (hc i) hz).mul_left (a i)]
        exact sum_congr rfl fun i _ ↦ tsum_mul_left

/-- `ĉ` is linear over finite sums. -/
lemma n77_ac2_hat_sum (M : ℕ) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (c : ι → ℤ → ℂ) (m : ℤ) :
    oddCharHat M (fun n ↦ ∑ i ∈ s, a i * c i n) m = ∑ i ∈ s, a i * oddCharHat M (c i) m := by
  simp only [oddCharHat, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun b _ ↦ by ring

section prime

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
include hp hp5

lemma n77_ac2_hat_fin (i : Fin ((p - 1) / 2)) :
    oddCharHat (12 * p) (n77_ac2_chiC p (i + 1)) =
      fun m ↦ ∑ k : Fin ((p - 1) / 2), n77_ac2_MpMat p i k * n77_ac2_chiC p (k + 1) m := by
  funext m
  rw [(n77_ac2_lemmaP406_two hp hp5 (j := i + 1) (by omega) (by omega) m).2,
    n77_ac2_sum_fin p (fun k ↦ n77_ac2_Mp p (i + 1) k * n77_ac2_chiC p k m)]
  rfl

/-- The `S`-law `h(−1/z) = (−iz)^{3/2} M h(z)`. -/
lemma n77_ac2_hP_S {z : ℂ} (hz : 0 < z.im) :
    n77_ac2_hP p (-1 / z) =
      (-I * z) ^ ((3 : ℂ) / 2) • (n77_ac2_MpMat p).mulVec (n77_ac2_hP p z) := by
  have hM : 0 < 12 * p := by have := hp.pos; omega
  funext i
  simp only [n77_ac2_hP, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [oddCharTheta_S_hat hM (n77_ac2_chiC_periodic p _) (n77_ac2_chiC_odd p _) hz,
    n77_ac2_hat_fin hp hp5 i,
    n77_ac2_theta_sum hM _ _ _ (fun k ↦ n77_ac2_chiC_periodic p _) hz]

lemma n77_ac2_k12_ne {l : ℕ} : n77_ac2_k12 (6 * l - p) ≠ 0 := by
  have h2 := n77_ac2_p2 hp hp5
  have h3 := n77_ac2_p3 hp hp5
  unfold n77_ac2_k12
  split_ifs <;> omega

/-- `(M^{(p)})² = I`. -/
lemma n77_ac2_MpMat_sq : n77_ac2_MpMat p * n77_ac2_MpMat p = 1 := by
  have hM : 0 < 12 * p := by have := hp.pos; omega
  -- `χ_j = Σ_l (M²)_{jl} χ_l`
  have key : ∀ (i : Fin ((p - 1) / 2)) (m : ℤ), n77_ac2_chiC p (i + 1) m =
      ∑ l : Fin ((p - 1) / 2), (n77_ac2_MpMat p * n77_ac2_MpMat p) i l *
        n77_ac2_chiC p (l + 1) m := by
    intro i m
    rw [← oddCharHat_oddCharHat hM (n77_ac2_chiC_periodic p _) (n77_ac2_chiC_odd p _) m,
      n77_ac2_hat_fin hp hp5 i, n77_ac2_hat_sum]
    simp only [n77_ac2_hat_fin hp hp5, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  ext i l
  set m : ℤ := 6 * ((l : ℕ) + 1 : ℕ) - p with hm
  have hmod : m ≡ 6 * 1 * (((l : ℕ) + 1 : ℕ) : ℤ) [ZMOD p] :=
    Int.modEq_iff_dvd.2 ⟨1, by rw [hm]; ring⟩
  have hl := l.isLt
  have hval : ∀ r : Fin ((p - 1) / 2), n77_ac2_chiC p (r + 1) m =
      if r = l then ((1 * (-1) ^ ((l : ℕ) + 1) * n77_ac2_k12 p * n77_ac2_k12 m : ℤ) : ℂ)
      else 0 := by
    intro r
    have hr := r.isLt
    rw [n77_ac2_chiC, n77_ac2_chiP_eq hp hp5 (Or.inl rfl) (by omega) (by omega) (by omega)
      (by omega) hmod]
    by_cases h : r = l
    · subst h; simp
    · have h' : ¬ ((r : ℕ) + 1 = (l : ℕ) + 1) := fun e ↦ h (Fin.ext (by omega))
      simp only [h', h, ite_false, Int.cast_zero]
  have k := key i m
  simp only [hval, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at k
  have hs : ((1 * (-1) ^ ((l : ℕ) + 1) * n77_ac2_k12 p * n77_ac2_k12 m : ℤ) : ℂ) ≠ 0 := by
    have h1 := n77_ac2_k12_sq hp hp5
    have h2 : n77_ac2_k12 m ≠ 0 := n77_ac2_k12_ne hp hp5
    exact_mod_cast (by
      refine mul_ne_zero (mul_ne_zero (by simp) ?_) h2
      intro h0; rw [h0] at h1; simp at h1)
  rw [Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp only [ite_true] at k ⊢
    exact (mul_eq_left₀ hs).1 (by rw [mul_comm]; exact k.symm)
  · simp only [h, ite_false] at k ⊢
    exact (mul_eq_zero.1 k.symm).resolve_right hs

/-- `(h^{(p)}, ρ_p)` satisfies the hypotheses of `v53` Proposition P7. -/
theorem n77_ac2_hyp : EichlerHyp (n77_ac2_hP p) (n77_ac2_rhoP p) where
  holo := by
    have hM : 0 < 12 * p := by have := hp.pos; omega
    rw [differentiableOn_pi]
    intro i
    exact differentiableOn_theta (M := 12 * p) hM
      (a := fun n : ℕ ↦ n77_ac2_chiC p (i + 1) n) (fun n ↦ n77_ac2_chiC_norm p _ n)
  law := fun w hw ↦ by
    rw [n77_ac2_hP_S hp hp5 hw, n77_ac2_rhoP, Matrix.neg_mulVec, smul_neg, neg_neg]
  decay := by
    have hM : 0 < 12 * p := by have := hp.pos; omega
    have hMr : (0 : ℝ) < ((12 * p : ℕ) : ℝ) := by exact_mod_cast hM
    choose C hC0 hC using fun i : Fin ((p - 1) / 2) ↦
      oddCharTheta_norm_le hM (fun n ↦ n77_ac2_chiC_norm p ((i : ℕ) + 1) n) one_pos
    refine ⟨∑ i, C i, π / ((12 * p : ℕ) : ℝ), by positivity, fun w hw ↦ ?_⟩
    have hP : 0 ≤ Real.exp (-(π / ((12 * p : ℕ) : ℝ)) * w.im) := (Real.exp_pos _).le
    refine (pi_norm_le_iff_of_nonneg (by
      exact mul_nonneg (sum_nonneg fun i _ ↦ hC0 i) hP)).2 fun i ↦ ?_
    have a := hC i w hw
    rw [show -π * w.im / ((12 * p : ℕ) : ℝ) = -(π / ((12 * p : ℕ) : ℝ)) * w.im by ring] at a
    calc ‖n77_ac2_hP p w i‖ ≤ C i * Real.exp (-(π / ((12 * p : ℕ) : ℝ)) * w.im) := a
      _ ≤ (∑ i, C i) * Real.exp (-(π / ((12 * p : ℕ) : ℝ)) * w.im) :=
        mul_le_mul_of_nonneg_right
          (single_le_sum (f := C) (fun j _ ↦ hC0 j) (mem_univ i)) hP

/-- **v287 Lemma P406 (3)**: for a prime `p ≥ 5` and `Im z > 0`,
`h^{(p)}(−1/z) = (−iz)^{3/2} M^{(p)} h^{(p)}(z) = −(−iz)^{3/2} ρ_p h^{(p)}(z)` with
`ρ_p = −M^{(p)}`, and `ρ_p² = (M^{(p)})² = I`.
Scope: `M² = I` is proved from `(χ̂)^ = χ` and parts (1), (2) instead of the linear independence
of the `h_j`; principal powers; `n77_ac2_hyp` gives the hypotheses of `v53` Proposition P7.
[formalises: v287 Lemma P406 (3)] -/
theorem n77_ac2_lemmaP406_three :
    (∀ z : ℂ, 0 < z.im →
      n77_ac2_hP p (-1 / z) =
        (-I * z) ^ ((3 : ℂ) / 2) • (n77_ac2_MpMat p).mulVec (n77_ac2_hP p z) ∧
      n77_ac2_hP p (-1 / z) =
        -((-I * z) ^ ((3 : ℂ) / 2) • (n77_ac2_rhoP p).mulVec (n77_ac2_hP p z))) ∧
    n77_ac2_rhoP p * n77_ac2_rhoP p = 1 ∧ n77_ac2_MpMat p * n77_ac2_MpMat p = 1 :=
  ⟨fun z hz ↦ ⟨n77_ac2_hP_S hp hp5 hz, (n77_ac2_hyp hp hp5).law z hz⟩,
    by rw [n77_ac2_rhoP, neg_mul_neg]; exact n77_ac2_MpMat_sq hp hp5,
    n77_ac2_MpMat_sq hp hp5⟩

/-- **v287 Lemma P406**, parts (1)–(3) for `1 ≤ j ≤ ℓ_p`.
[formalises: v287 Lemma P406] -/
theorem n77_ac2_lemmaP406 {j : ℕ} (hj : 1 ≤ j) (hj2 : 2 * j < p) :
    (∀ m : ℤ, ∀ k : ℕ, ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → 1 ≤ k → 2 * k < p →
      m ≡ 6 * ε * k [ZMOD p] →
      n77_ac2_chiP p j m = if j = k then ε * (-1) ^ k * n77_ac2_k12 p * n77_ac2_k12 m else 0) ∧
    (∀ m : ℤ, 2 ∣ m ∨ 3 ∣ m ∨ (p : ℤ) ∣ m → n77_ac2_chiP p j m = 0) ∧
    (∀ m : ℤ, oddCharHat (12 * p) (n77_ac2_chiC p j) m =
        ∑ k ∈ Icc 1 ((p - 1) / 2), n77_ac2_Mp p j k * n77_ac2_chiC p k m) ∧
    (∀ z : ℂ, 0 < z.im →
      n77_ac2_hP p (-1 / z) =
        -((-I * z) ^ ((3 : ℂ) / 2) • (n77_ac2_rhoP p).mulVec (n77_ac2_hP p z))) ∧
    n77_ac2_rhoP p * n77_ac2_rhoP p = 1 :=
  ⟨(n77_ac2_lemmaP406_one hp hp5 hj hj2).2.1, (n77_ac2_lemmaP406_one hp hp5 hj hj2).2.2,
    fun m ↦ (n77_ac2_lemmaP406_two hp hp5 hj hj2 m).2,
    fun z hz ↦ ((n77_ac2_lemmaP406_three hp hp5).1 z hz).2,
    (n77_ac2_lemmaP406_three hp hp5).2.1⟩

end prime

end MockTheta.N77
