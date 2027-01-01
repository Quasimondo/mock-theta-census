module

public import MockTheta.N77R10Beta
public import MockTheta.N77R9K2
import Mathlib.Tactic

/-!
# v281 Theorem 318, whole

Positivity at `k = 1` (`n77_r10_pos_one`), Theorem 318 (2) at every rational cusp
(`n77_r10_thm318_two`) and the whole Theorem 318 (`n77_r10_thm318`), combining (1)
(`N77R9M21An.n77_r9_thm318_one`), the eta-quotient forms (`N77R9HEta.n77_r9_H_eta`), the `k = 2`
asymptotics (`N77R9K2.n77_r9_thm318_k2`) and the general cusps (`N77R10Exp`, `N77R10Beta`).
-/

open Complex Finset QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

/-- `z` is a positive real number. -/
def n77_r10_PosR (z : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ z = r

lemma n77_r10_PosR.mul {z w : ℂ} (hz : n77_r10_PosR z) (hw : n77_r10_PosR w) :
    n77_r10_PosR (z * w) := by
  obtain ⟨r, hr, rfl⟩ := hz; obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨r * s, mul_pos hr hs, by push_cast; ring⟩

lemma n77_r10_PosR.div {z w : ℂ} (hz : n77_r10_PosR z) (hw : n77_r10_PosR w) :
    n77_r10_PosR (z / w) := by
  obtain ⟨r, hr, rfl⟩ := hz; obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨r / s, div_pos hr hs, by push_cast; ring⟩

lemma n77_r10_PosR.pow {z : ℂ} (hz : n77_r10_PosR z) (n : ℕ) : n77_r10_PosR (z ^ n) := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r ^ n, pow_pos hr n, by push_cast; ring⟩

lemma n77_r10_PosR.ne {z : ℂ} (hz : n77_r10_PosR z) : z ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hz; exact_mod_cast hr.ne'

lemma n77_r10_PosR.prod {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, n77_r10_PosR (f i)) : n77_r10_PosR (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- `(b; r)_∞` over `ℂ` at real arguments is the real `(b; r)_∞`. -/
lemma n77_r10_poch_ofReal {b r : ℝ} (hr : |r| < 1) :
    qPochhammerInf (b : ℂ) (r : ℂ) = ((qPochhammerInf b r : ℝ) : ℂ) := by
  have h1 := tendsto_qPochhammer_qPochhammerInf (b : ℂ) (q := (r : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have h2 := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_qPochhammer_qPochhammerInf b (q := r) (by rwa [Real.norm_eq_abs]))
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp [qPochhammer, Complex.ofReal_prod]

/-- `((y^a; y^M))_∞ > 0` for real `0 < y < 1`, `a, M ≥ 1`. -/
lemma n77_r10_poch_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {a M : ℕ} (ha : 0 < a) (hM : 0 < M) :
    n77_r10_PosR (((y : ℂ) ^ a; (y : ℂ) ^ M)_∞) := by
  have hya : y ^ a < 1 := pow_lt_one₀ hy0.le hy1 ha.ne'
  have hyM : y ^ M < 1 := pow_lt_one₀ hy0.le hy1 hM.ne'
  have hM0 : 0 ≤ y ^ M := pow_nonneg hy0.le M
  refine ⟨qPochhammerInf (y ^ a) (y ^ M), ?_, ?_⟩
  · refine lt_of_le_of_ne (qPochhammerInf_real_mem (pow_nonneg hy0.le a) hya.le hM0 hyM).1
      (Ne.symm (qPochhammerInf_ne_zero _ (by rwa [Real.norm_of_nonneg hM0]) fun i h ↦ ?_))
    have : y ^ a * (y ^ M) ^ i ≤ y ^ a :=
      mul_le_of_le_one_right (pow_nonneg hy0.le a) (pow_le_one₀ hM0 hyM.le)
    linarith
  · rw [← n77_r10_poch_ofReal (by rwa [abs_of_nonneg hM0])]; push_cast; rfl

lemma n77_r10_cuspQ_one (h : ℤ) (t : ℝ) : cuspQ h 1 (t : ℂ) = ((Real.exp (-t) : ℝ) : ℂ) := by
  rw [cuspQ, show ((h : ℂ) / ((1 : ℕ) : ℂ)) = (h : ℂ) by simp, qOf_int, one_mul]
  push_cast; rfl

/-- **`k = 1`, `t > 0` real: `α₊ℋ(+1)` and `β₊ℋ(+1/p)` are positive reals** (no leading
cancellation). -/
theorem n77_r10_pos_one (h : ℤ) {t : ℝ} (ht : 0 < t) :
    n77_r10_PosR (n77_r10_AH h 1 t) ∧ n77_r10_PosR (n77_r10_BH h 1 t) := by
  simp only [n77_r10_AH, n77_r10_BH, n77_r10_cuspQ_one]
  set y := Real.exp (-t) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := by rw [hy, Real.exp_lt_one_iff]; linarith
  have hp1 : ‖(y : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hy0.le]
  have hp0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hP : ∀ a M : ℕ, 0 < a → 0 < M → n77_r10_PosR (((y : ℂ) ^ a; (y : ℂ) ^ M)_∞) :=
    fun a M ha hM ↦ n77_r10_poch_pos hy0 hy1 ha hM
  have hE : ∀ d : ℕ, 0 < d → n77_r10_PosR (n77_r9_E (y : ℂ) d) := fun d hd ↦ hP d d hd hd
  have h1p : n77_r10_PosR (1 - (y : ℂ)) := ⟨1 - y, by linarith, by push_cast; rfl⟩
  have hyP : n77_r10_PosR (y : ℂ) := ⟨y, hy0, rfl⟩
  obtain ⟨hα, hβ, -⟩ := n77_r9_M21_analytic hp1
  obtain ⟨hH1, hH1p, -⟩ := n77_r9_H_eta hp0 hp1
  -- `α₊`, `β₊`
  have hD : n77_r10_PosR (∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
      ((y : ℂ) ^ a; (y : ℂ) ^ 28)_∞) :=
    n77_r10_PosR.prod _ fun a ha ↦ hP a 28 (by fin_cases ha <;> norm_num) (by norm_num)
  have hαP : n77_r10_PosR (n74_n_α 1 (y : ℂ)) := by
    rw [show n74_n_α 1 (y : ℂ) = ((y : ℂ) ^ 14; (y : ℂ) ^ 28)_∞ /
      ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
        ((y : ℂ) ^ a; (y : ℂ) ^ 28)_∞ by rw [eq_div_iff hD.ne, hα]]
    exact (hP 14 28 (by norm_num) (by norm_num)).div hD
  have hD2 : n77_r10_PosR ((∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
      (((y : ℂ) ^ 2) ^ m; ((y : ℂ) ^ 2) ^ 14)_∞) *
      ((((y : ℂ) ^ 2) ^ 5; ((y : ℂ) ^ 2) ^ 14)_∞ *
        ((((y : ℂ) ^ 2) ^ 9; ((y : ℂ) ^ 2) ^ 14)_∞))) := by
    refine (n77_r10_PosR.prod _ fun m hm ↦ ?_).mul ?_
    · have hm0 : m ≠ 0 := (mem_filter.1 hm).2.1
      simp only [← pow_mul]; exact hP _ _ (by omega) (by norm_num)
    · simp only [← pow_mul]
      exact (hP _ _ (by norm_num) (by norm_num)).mul (hP _ _ (by norm_num) (by norm_num))
  have hβP : n77_r10_PosR (n74_n_β 1 (y : ℂ)) := by
    rw [show n74_n_β 1 (y : ℂ) = (y : ℂ) / ((∏ m ∈ (range 14).filter
        (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10), (((y : ℂ) ^ 2) ^ m; ((y : ℂ) ^ 2) ^ 14)_∞) *
        ((((y : ℂ) ^ 2) ^ 5; ((y : ℂ) ^ 2) ^ 14)_∞ * ((((y : ℂ) ^ 2) ^ 9; ((y : ℂ) ^ 2) ^ 14)_∞)))
      by rw [eq_div_iff hD2.ne, ← mul_assoc]; exact hβ]
    exact hyP.div hD2
  -- `ℋ(1)`, `ℋ(1/p)`
  have hH1P : n77_r10_PosR (n74_n_H (y : ℂ) 1) := by
    rw [show n74_n_H (y : ℂ) 1 = 2 * (1 - (y : ℂ)) * n77_r9_E (y : ℂ) 4 ^ 3 /
      n77_r9_E (y : ℂ) 2 ^ 2 by rw [eq_div_iff ((hE 2 two_pos).pow 2).ne, hH1]]
    have h2 : n77_r10_PosR 2 := ⟨2, two_pos, by norm_num⟩
    exact ((h2.mul h1p).mul ((hE 4 (by norm_num)).pow 3)).div ((hE 2 two_pos).pow 2)
  have hH1pP : n77_r10_PosR (n74_n_H (y : ℂ) (1 / (y : ℂ))) := by
    rw [show n74_n_H (y : ℂ) (1 / (y : ℂ)) = (1 - (y : ℂ)) * n77_r9_E (y : ℂ) 2 ^ 7 /
      (n77_r9_E (y : ℂ) 1 ^ 3 * n77_r9_E (y : ℂ) 4 ^ 3) by
        rw [eq_div_iff (((hE 1 one_pos).pow 3).mul ((hE 4 (by norm_num)).pow 3)).ne, hH1p]]
    exact (h1p.mul ((hE 2 two_pos).pow 7)).div (((hE 1 one_pos).pow 3).mul
      ((hE 4 (by norm_num)).pow 3))
  exact ⟨hαP.mul hH1P, hβP.mul hH1pP⟩

/-- **v281 Theorem 318 (2) at every rational cusp.** Let `p = e(h/k)e^{−t}` (`cuspQ h k t`,
`t = t_{v115}`), `gcd(h, k) = 1`, and write `U = π²/(6k²)`. `CuspRate f x b` means
`log‖f(t)‖ = x·Re(1/t) + b·log‖t‖ + O(1)` (and `f ≠ 0`) as `t → 0` in every sector
`κ‖t‖ ≤ Re t` (i.e. `|arg t| ≤ α₀ < π/2`; `Re(1/t) = cos α/|t|`).
* (a) even `k`: `ℋ(−1/p)` has rate `(U, 0)`, and `‖β₋(p)‖ ≤ 4k/κ` on the whole sector;
* (b) even `k`: `α₊ℋ(+1)`, `β₊ℋ(+1/p)` have rates `(xU, −1/2)` with
  `x = (5/7, −43/7)` (`k ≡ 2 (4)`, `7 ∤ k`), `(−43/7, 5/7)` (`k ≡ 0 (4)`, `7 ∤ k`), and for `7 ∣ k`:
  `(5/7, −163/7)`, `(−235/7, −67/7)`, `(−43/7, −43/7)` (`k ≡ 2 (4)`, `h ≡ ±2, ±1, ±3 (7)`) and
  `(−163/7, 5/7)`, `(−67/7, −235/7)`, `(−43/7, −43/7)` (`k ≡ 0 (4)`, same order);
* (c) odd `k ≥ 3`: `ℋ(−1/p)` has rate `(−U/2, 0)` (and both plus terms `(5U/7, −1/2)` if
  `7 ∤ k`); `k = 1`: `ℋ(−1/p)` has rate `(−π²/12, 1)`, both plus terms have rate `(5π²/42, 1/2)`
  (exponent `5/7`, prefactor `≍ |t|^{1/2}`) and are positive reals for real `t > 0`.

Scope: exponents are stated with an `O(1)` error and the power of `|t|` (stronger than the text's
exponent statements); the `k = 2` asymptotics with `1 + O(|t|)` are `n77_r9_thm318_k2`.
[formalises: v281 Theorem 318 (2)] -/
theorem n77_r10_thm318_two :
    -- (a)
    (∀ (h : ℤ) (k : ℕ), 2 ∣ k → 0 < k → Int.gcd h k = 1 →
      CuspRate (fun t ↦ n74_n_H (cuspQ h k t) (-1 / cuspQ h k t)) (π ^ 2 / (6 * k ^ 2) * 1) 0 ∧
      ∀ κ : ℝ, 0 < κ → ∀ t : ℂ, 0 < t.re → κ * ‖t‖ ≤ t.re →
        ‖n74_n_β (-1) (cuspQ h k t)‖ ≤ 4 * k / κ) ∧
    -- (b)
    (∀ (h : ℤ) (k : ℕ), Int.gcd h k = 1 → 0 < k →
      (k % 4 = 2 → ¬ 7 ∣ k →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2))) ∧
      (k % 4 = 0 → ¬ 7 ∣ k →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2))) ∧
      (k % 4 = 2 → 7 ∣ k → (h % 7 = 2 ∨ h % 7 = 5) →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-163 / 7)) (-(1 / 2))) ∧
      (k % 4 = 2 → 7 ∣ k → (h % 7 = 1 ∨ h % 7 = 6) →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-235 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-67 / 7)) (-(1 / 2))) ∧
      (k % 4 = 2 → 7 ∣ k → (h % 7 = 3 ∨ h % 7 = 4) →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2))) ∧
      (k % 4 = 0 → 7 ∣ k → (h % 7 = 2 ∨ h % 7 = 5) →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-163 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2))) ∧
      (k % 4 = 0 → 7 ∣ k → (h % 7 = 1 ∨ h % 7 = 6) →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-67 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-235 / 7)) (-(1 / 2))) ∧
      (k % 4 = 0 → 7 ∣ k → (h % 7 = 3 ∨ h % 7 = 4) →
        CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (-43 / 7)) (-(1 / 2)))) ∧
    -- (c)
    (∀ (h : ℤ) (k : ℕ), k % 2 = 1 → 3 ≤ k → Int.gcd h k = 1 →
      CuspRate (fun t ↦ n74_n_H (cuspQ h k t) (-1 / cuspQ h k t))
        (π ^ 2 / (6 * k ^ 2) * (-1 / 2)) 0 ∧
      (¬ 7 ∣ k → CuspRate (n77_r10_AH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)) ∧
        CuspRate (n77_r10_BH h k) (π ^ 2 / (6 * k ^ 2) * (5 / 7)) (-(1 / 2)))) ∧
    (∀ h : ℤ,
      CuspRate (fun t ↦ n74_n_H (cuspQ h 1 t) (-1 / cuspQ h 1 t))
        (π ^ 2 / (6 * (1 : ℕ) ^ 2) * (-1 / 2)) 1 ∧
      CuspRate (n77_r10_AH h 1) (π ^ 2 / (6 * (1 : ℕ) ^ 2) * (5 / 7)) (1 / 2) ∧
      CuspRate (n77_r10_BH h 1) (π ^ 2 / (6 * (1 : ℕ) ^ 2) * (5 / 7)) (1 / 2) ∧
      ∀ t : ℝ, 0 < t → n77_r10_PosR (n77_r10_AH h 1 t) ∧ n77_r10_PosR (n77_r10_BH h 1 t)) := by
  refine ⟨fun h k hk hk0 hcop ↦ ⟨n77_r10_Hm_even h hk hk0 hcop,
      fun κ hκ t ht hs ↦ n77_r10_betaMinus_bdd h hk hk0 hcop hκ ht hs⟩,
    fun h k hcop hk0 ↦ ⟨fun a b ↦ n77_r10_case_A h a b hcop,
      fun a b ↦ n77_r10_case_B h a hk0 b hcop, fun a b c ↦ n77_r10_case_C2 h a b c hcop,
      fun a b c ↦ n77_r10_case_C1 h a b c hcop, fun a b c ↦ n77_r10_case_C3 h a b c hcop,
      fun a b c ↦ n77_r10_case_D2 h a hk0 b c hcop, fun a b c ↦ n77_r10_case_D1 h a hk0 b c hcop,
      fun a b c ↦ n77_r10_case_D3 h a hk0 b c hcop⟩,
    fun h k hk hk3 hcop ↦ ⟨n77_r10_Hm_odd h hk hk3 hcop,
      fun h7 ↦ n77_r10_case_odd h hk hk3 h7 hcop⟩,
    fun h ↦ ⟨n77_r10_Hm_one h, (n77_r10_case_one h).1, (n77_r10_case_one h).2,
      fun t ht ↦ n77_r10_pos_one h ht⟩⟩

/-- **v281 Theorem 318, whole**: (1) the four identities of `v113` Observation M21
(`n77_r9_thm318_one`); (2) the eta-quotient forms of `ℋ(±1)`, `ℋ(±1/p)` (`n77_r9_H_eta`), the
`k = 2` asymptotics with `1 + O(|t|)` in the variable `t = 2t_{v115}`, `p = −e^{−t/2}`
(`n77_r9_thm318_k2`), and (2a)–(2c) at every rational cusp (`n77_r10_thm318_two`).

Scope: the statement is the conjunction of the types of the four combined theorems
(`type_of%`); exponents carry an `O(1)` error and the power of `|t|`.
[formalises: v281 Theorem 318] -/
theorem n77_r10_thm318 :
    type_of% @n77_r9_thm318_one ∧ type_of% @n77_r9_H_eta ∧ type_of% @n77_r9_thm318_k2 ∧
      type_of% @n77_r10_thm318_two :=
  ⟨n77_r9_thm318_one, n77_r9_H_eta, n77_r9_thm318_k2, n77_r10_thm318_two⟩

end MockTheta.N77
