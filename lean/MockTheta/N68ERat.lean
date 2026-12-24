module

public import MockTheta.N68EEuler
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1): `c_k^{int}(W; r) ∈ ℚ(W)` via Eulerian-type polynomials at `u₀ = W/(1 + W)`

Notation of `N63GLocal`/`N63GCoef`: `c_k^{int}(W; 0) = n63_g_cint N (Log W) k`,
`c_k^{int}(W; 1) = n63_g_cint1 N (Log W) k`; of `N68EEuler`: `P_m = eul_P m`,
`A_{N,m} = n68_e_ampP N m ∈ ℚ[X]` (the amplitude `a_m = A_{N,m}(u)`). Throughout `W ∉ (−∞, 0]`
(`0 < Re W ∨ Im W ≠ 0`, so `Log W` lies in the strip `|Im w| < π`).

* `n68_e_cint_eq`, `n68_e_cint1_eq`: **`c_k^{int}(W; r)` is Lemma P337's `c_k` at `u₀ = W/(1 + W)`**
  with `A₂ = −(1 + u₀)`, `A_j = −P_{j−2}(u₀)/j!` (`j ≥ 3`) and
  `B_{m,l} = (D_r^l A_{N,m})(u₀)/l!`, `D_r Q = rQ + X(1 − X)Q′` (`D_0 = eul_op`, `D_r = eul_opr r`);
* `n68_e_cint_rat`, `n68_e_cint1_rat`: **uniform rationality**: for all `N, k` there are
  `p ∈ ℚ[X]` and `n` with `c_k^{int}(W; r)·(1 + W)ⁿ(1 + 2W)ⁿ = p(W)` for every `W ∉ (−∞, 0]`
  with `1 + 2W ≠ 0`;
* `n68_e_cint_conj`, `n68_e_cint1_conj`: `c_k^{int}(W̄; r) = conj c_k^{int}(W; r)` for such `W`.
-/

@[expose] public section

open Complex Polynomial QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.N49 MockTheta.N51 MockTheta.N63

lemma n68_e_ne_zero {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) : W ≠ 0 := fun h ↦ by
  rw [h] at hW0; simp at hW0

lemma n68_e_one_add_ne {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) : 1 + W ≠ 0 := fun h ↦ by
  have : W = -1 := by linear_combination h
  rw [this] at hW0; norm_num at hW0

lemma n68_e_sig_log {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) :
    eul_sig (Complex.log W) = W / (1 + W) := by
  rw [eul_sig, Complex.exp_log (n68_e_ne_zero hW0)]

/-! ### The explicit description at `u₀ = W/(1 + W)` -/

lemma n68_e_A_eq {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (j : ℕ) :
    iteratedDeriv (j + 3) (n51_dV 0) (Complex.log W) / ((j + 3)! : ℂ) =
      -aeval (W / (1 + W)) (eul_P (j + 1)) / ((j + 3)! : ℂ) := by
  rw [n68_e_dV0 (n63_g_W_strip hW0), n68_e_sig_log hW0]

lemma n68_e_B_eq (N m l : ℕ) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) :
    iteratedDeriv l (n63_g_amp N m) (Complex.log W) =
      aeval (W / (1 + W)) (eul_op^[l] (n68_e_ampP N m)) := by
  rw [eul_iteratedDeriv n63_g_strip_open (fun v hv ↦ n68_e_strip_ne hv) (n68_e_ampP N m)
    (fun v hv ↦ n68_e_amp_eq N m hv) l _ (n63_g_W_strip hW0), n68_e_sig_log hW0]

lemma n68_e_B1_eq (N m l : ℕ) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) :
    iteratedDeriv l (fun v ↦ cexp (v - Complex.log W) * n63_g_amp N m v) (Complex.log W) =
      aeval (W / (1 + W)) ((eul_opr 1)^[l] (n68_e_ampP N m)) := by
  rw [eul_iteratedDeriv_exp n63_g_strip_open (fun v hv ↦ n68_e_strip_ne hv) 1 (Complex.log W)
    (n68_e_ampP N m) (fun v hv ↦ by rw [n68_e_amp_eq N m hv]; simp) l _ (n63_g_W_strip hW0),
    n68_e_sig_log hW0]
  simp

/-- **`c_k^{int}(W; 0)` is Lemma P337's `c_k` at `u₀ = W/(1 + W)`** (v248 Theorem 271 (1)):
`A₂ = −(1 + u₀)`, `A_j = −P_{j−2}(u₀)/j!` (only `j ≥ 3` enters) and
`B_{m,l} = ((X(1 − X)d/dX)^l A_{N,m})(u₀)/l!`, for `W ∉ (−∞, 0]`. -/
theorem n68_e_cint_eq (N : ℕ) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (k : ℕ) :
    n63_g_cint N (Complex.log W) k =
      lao_coeff N (-(1 + W / (1 + W))) (fun j ↦ -aeval (W / (1 + W)) (eul_P (j - 2)) / (j ! : ℂ))
        (fun m l ↦ aeval (W / (1 + W)) (eul_op^[l] (n68_e_ampP N m)) / (l ! : ℂ)) k := by
  rw [n63_g_cint, n68_e_dV0_two (n63_g_W_strip hW0), n68_e_sig_log hW0]
  simp only [n68_e_B_eq N _ _ hW0]
  exact eul_lao_coeff_congr _ _ _ (fun j ↦ by rw [n68_e_A_eq hW0]; rfl) k

/-- **`c_k^{int}(W; 1)` is Lemma P337's `c_k` at `u₀ = W/(1 + W)`** (v248 Theorem 271 (1)):
as `n68_e_cint_eq` with `B_{m,l} = ((1 + X(1 − X)d/dX)^l A_{N,m})(u₀)/l!`. -/
theorem n68_e_cint1_eq (N : ℕ) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (k : ℕ) :
    n63_g_cint1 N (Complex.log W) k =
      lao_coeff N (-(1 + W / (1 + W))) (fun j ↦ -aeval (W / (1 + W)) (eul_P (j - 2)) / (j ! : ℂ))
        (fun m l ↦ aeval (W / (1 + W)) ((eul_opr 1)^[l] (n68_e_ampP N m)) / (l ! : ℂ)) k := by
  rw [n63_g_cint1, n68_e_dV0_two (n63_g_W_strip hW0), n68_e_sig_log hW0]
  simp only [n68_e_B1_eq N _ _ hW0]
  exact eul_lao_coeff_congr _ _ _ (fun j ↦ by rw [n68_e_A_eq hW0]; rfl) k

/-! ### Uniform rationality -/

/-- The domain: `W ∉ (−∞, 0]` and `1 + 2W ≠ 0`. -/
def n68_e_dom : Set ℂ := {W | (0 < W.re ∨ W.im ≠ 0) ∧ 1 + 2 * W ≠ 0}

/-- The functions agreeing on `n68_e_dom` with `p(W)/((1 + W)(1 + 2W))ⁿ`, `p ∈ ℚ[X]`: a
`ℚ`-subalgebra of `ℂ → ℂ`. -/
def n68_e_rat : Subalgebra ℚ (ℂ → ℂ) where
  carrier := {F | ∃ p : ℚ[X], ∃ n : ℕ, ∀ W ∈ n68_e_dom,
    F W * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p}
  mul_mem' := by
    rintro F G ⟨p, n, hp⟩ ⟨q, n', hq⟩
    refine ⟨p * q, n + n', fun W hW ↦ ?_⟩
    simp only [Pi.mul_apply, map_mul, ← hp W hW, ← hq W hW, pow_add]
    ring
  add_mem' := by
    rintro F G ⟨p, n, hp⟩ ⟨q, n', hq⟩
    refine ⟨p * ((1 + X) ^ n' * (1 + 2 * X) ^ n') + q * ((1 + X) ^ n * (1 + 2 * X) ^ n),
      n + n', fun W hW ↦ ?_⟩
    simp only [Pi.add_apply, map_add, map_mul, map_pow, map_one, aeval_X, map_ofNat,
      ← hp W hW, ← hq W hW, pow_add]
    ring
  algebraMap_mem' := by
    intro c
    exact ⟨C c, 0, fun W _ ↦ by simp⟩

lemma n68_e_rat_congr {F G : ℂ → ℂ} (hF : F ∈ n68_e_rat) (h : ∀ W ∈ n68_e_dom, G W = F W) :
    G ∈ n68_e_rat := by
  obtain ⟨p, n, hp⟩ := hF
  exact ⟨p, n, fun W hW ↦ by rw [h W hW]; exact hp W hW⟩

lemma n68_e_rat_id : (fun W : ℂ ↦ W) ∈ n68_e_rat := ⟨X, 0, fun W _ ↦ by simp⟩

lemma n68_e_rat_inv1 : (fun W : ℂ ↦ (1 + W)⁻¹) ∈ n68_e_rat :=
  ⟨1 + 2 * X, 1, fun W hW ↦ by
    have h1 := n68_e_one_add_ne hW.1
    simp only [pow_one, map_add, map_one, map_mul, map_ofNat, aeval_X]
    field_simp⟩

lemma n68_e_rat_inv2 : (fun W : ℂ ↦ (1 + 2 * W)⁻¹) ∈ n68_e_rat :=
  ⟨1 + X, 1, fun W hW ↦ by
    have h2 := hW.2
    simp only [pow_one, map_add, map_one, aeval_X]
    field_simp⟩

lemma n68_e_rat_u0 : (fun W : ℂ ↦ W / (1 + W)) ∈ n68_e_rat := by
  simpa [div_eq_mul_inv] using eul_mem_mul n68_e_rat n68_e_rat_id n68_e_rat_inv1

lemma n68_e_rat_aeval_u0 (Q : ℚ[X]) : (fun W : ℂ ↦ aeval (W / (1 + W)) Q) ∈ n68_e_rat :=
  eul_mem_aeval n68_e_rat n68_e_rat_u0 Q

lemma n68_e_rat_alpha :
    (fun W : ℂ ↦ -1 / iteratedDeriv 2 (n51_dV 0) (Complex.log W)) ∈ n68_e_rat := by
  refine n68_e_rat_congr (F := fun W ↦ (1 + 1 * W) * (1 + 2 * W)⁻¹)
    (eul_mem_mul n68_e_rat (n68_e_rat.add_mem (n68_e_rat.one_mem)
      (by simpa using n68_e_rat_id)) n68_e_rat_inv2) fun W hW ↦ ?_
  have h1 := n68_e_one_add_ne hW.1
  have h2 := hW.2
  rw [n68_e_dV0_two (n63_g_W_strip hW.1), n68_e_sig_log hW.1]
  field_simp
  ring

lemma n68_e_rat_A (j : ℕ) :
    (fun W : ℂ ↦ iteratedDeriv (j + 3) (n51_dV 0) (Complex.log W) / ((j + 3)! : ℂ)) ∈
      n68_e_rat := by
  refine n68_e_rat_congr (F := fun W ↦
    -aeval (W / (1 + W)) ((eul_P (j + 1)).map (algebraMap ℤ ℚ)) / (((j + 3)! : ℕ) : ℂ))
    (eul_mem_div_nat n68_e_rat (n68_e_rat.neg_mem (n68_e_rat_aeval_u0 _)) _) fun W hW ↦ ?_
  rw [n68_e_A_eq hW.1, aeval_map_algebraMap]

/-- **Uniform rationality of `c_k^{int}(W; 0)`** (v248 Theorem 271 (1)): for all `N, k` there
are `p ∈ ℚ[X]` and `n` with `c_k^{int}(W; 0)·(1 + W)ⁿ(1 + 2W)ⁿ = p(W)` for all `W ∉ (−∞, 0]`
with `1 + 2W ≠ 0`. -/
theorem n68_e_cint_rat (N k : ℕ) : ∃ p : ℚ[X], ∃ n : ℕ, ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) →
    1 + 2 * W ≠ 0 →
      n63_g_cint N (Complex.log W) k * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p := by
  have h := eul_lao_coeff_mem n68_e_rat N (fun W ↦ iteratedDeriv 2 (n51_dV 0) (Complex.log W))
    (fun W j ↦ iteratedDeriv j (n51_dV 0) (Complex.log W) / (j ! : ℂ))
    (fun W m l ↦ iteratedDeriv l (n63_g_amp N m) (Complex.log W) / (l ! : ℂ))
    n68_e_rat_alpha n68_e_rat_A (fun m l ↦ n68_e_rat_congr (eul_mem_div_nat n68_e_rat
      (n68_e_rat_aeval_u0 (eul_op^[l] (n68_e_ampP N m))) _)
      fun W hW ↦ by rw [n68_e_B_eq N m l hW.1]) k
  obtain ⟨p, n, hp⟩ := h
  exact ⟨p, n, fun W hW0 hW2 ↦ hp W ⟨hW0, hW2⟩⟩

/-- **Uniform rationality of `c_k^{int}(W; 1)`** (v248 Theorem 271 (1)): as `n68_e_cint_rat`
for the amplitude `e^{w − w*}·a_m(w)`. -/
theorem n68_e_cint1_rat (N k : ℕ) : ∃ p : ℚ[X], ∃ n : ℕ, ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) →
    1 + 2 * W ≠ 0 →
      n63_g_cint1 N (Complex.log W) k * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p := by
  have h := eul_lao_coeff_mem n68_e_rat N (fun W ↦ iteratedDeriv 2 (n51_dV 0) (Complex.log W))
    (fun W j ↦ iteratedDeriv j (n51_dV 0) (Complex.log W) / (j ! : ℂ))
    (fun W m l ↦ iteratedDeriv l (fun v ↦ cexp (v - Complex.log W) * n63_g_amp N m v)
      (Complex.log W) / (l ! : ℂ))
    n68_e_rat_alpha n68_e_rat_A (fun m l ↦ n68_e_rat_congr (eul_mem_div_nat n68_e_rat
      (n68_e_rat_aeval_u0 ((eul_opr 1)^[l] (n68_e_ampP N m))) _)
      fun W hW ↦ by rw [n68_e_B1_eq N m l hW.1]) k
  obtain ⟨p, n, hp⟩ := h
  exact ⟨p, n, fun W hW0 hW2 ↦ hp W ⟨hW0, hW2⟩⟩

/-! ### Conjugation symmetry -/

lemma n68_e_aeval_conj (p : ℚ[X]) (W : ℂ) :
    aeval (starRingEnd ℂ W) p = starRingEnd ℂ (aeval W p) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a _ => simp

lemma n68_e_conj_hyp {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 1 + 2 * W ≠ 0) :
    (0 < (starRingEnd ℂ W).re ∨ (starRingEnd ℂ W).im ≠ 0) ∧ 1 + 2 * starRingEnd ℂ W ≠ 0 := by
  refine ⟨by simpa using hW0, fun h ↦ hW2 ?_⟩
  have : starRingEnd ℂ (1 + 2 * W) = 0 := by rw [map_add, map_mul, map_one, map_ofNat]; exact h
  exact (map_eq_zero _).1 this

lemma n68_e_conj_of_rat {c : ℂ → ℂ} {p : ℚ[X]} {n : ℕ}
    (hp : ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) → 1 + 2 * W ≠ 0 →
      c W * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p)
    {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 1 + 2 * W ≠ 0) :
    c (starRingEnd ℂ W) = starRingEnd ℂ (c W) := by
  obtain ⟨h0, h2⟩ := n68_e_conj_hyp hW0 hW2
  have e1 := hp _ h0 h2
  have e2 := congrArg (starRingEnd ℂ) (hp W hW0 hW2)
  rw [← n68_e_aeval_conj, ← e1] at e2
  have hD : (1 + starRingEnd ℂ W) ^ n * (1 + 2 * starRingEnd ℂ W) ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (n68_e_one_add_ne h0)) (pow_ne_zero _ h2)
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat] at e2
  exact (mul_right_cancel₀ hD e2).symm

/-- **Conjugation symmetry of `c_k^{int}(W; 0)`**: `c_k^{int}(W̄; 0) = conj c_k^{int}(W; 0)` for
`W ∉ (−∞, 0]` with `1 + 2W ≠ 0`. -/
theorem n68_e_cint_conj (N k : ℕ) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 1 + 2 * W ≠ 0) :
    n63_g_cint N (Complex.log (starRingEnd ℂ W)) k =
      starRingEnd ℂ (n63_g_cint N (Complex.log W) k) := by
  obtain ⟨p, n, hp⟩ := n68_e_cint_rat N k
  exact n68_e_conj_of_rat (c := fun W ↦ n63_g_cint N (Complex.log W) k) hp hW0 hW2

/-- **Conjugation symmetry of `c_k^{int}(W; 1)`**: `c_k^{int}(W̄; 1) = conj c_k^{int}(W; 1)` for
`W ∉ (−∞, 0]` with `1 + 2W ≠ 0`. -/
theorem n68_e_cint1_conj (N k : ℕ) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 1 + 2 * W ≠ 0) :
    n63_g_cint1 N (Complex.log (starRingEnd ℂ W)) k =
      starRingEnd ℂ (n63_g_cint1 N (Complex.log W) k) := by
  obtain ⟨p, n, hp⟩ := n68_e_cint1_rat N k
  exact n68_e_conj_of_rat (c := fun W ↦ n63_g_cint1 N (Complex.log W) k) hp hW0 hW2

end MockTheta.N68
