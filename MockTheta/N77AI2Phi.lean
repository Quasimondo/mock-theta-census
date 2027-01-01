module

public import MockTheta.N77AI1T333
public import QSeries.IndefTwo.CosetSum
public import QSeries.IndefTwo.ThetaHatLinLaws
import Mathlib.Tactic

/-!
# The completed order-11 theta vector `Φ` and its S-law

Lattice `A = diag(4, −132)`, `Q(r) = 2r₁² − 66r₂²`, so that at `r = (m/4, n/132)`
(`n77_ai2_r`) `Q(r) = m²/8 − n²/264`; `c₁ = (0, 1)`, `c₂ = (11, 2)`, `w = (1, 1/6)` with
`B(c₁, r) = −n`, `B(c₂, r) = 11m − 2n`, `B(r, w) = m − n/6`. For `i = 0, …, 4` the weight
`X_i(m, n) = (−4/m)·χ_{i+1}^{(11)}(n)` (`n77_ai2_X`) is `(4, 132)`-periodic and

  `Φ_i(τ) = Σ_{j<4, l<132} X_i(j, l)·Θ̂_w((j/4, l/132), 0; τ)` (`n77_ai2_Phi`).

* `n77_ai2_Phi_tsum`: `Φ_i(τ) = Σ_{x∈ℤ²} X_i(x)·[term of Θ̂_w at r(x)]`;
* `n77_ai2_Phi_S`: `Φ(−1/τ) = τ²·M^{(11)}Φ(τ)` (from `thetaHatLin_S`, the twist law, the Gauss
  sum of `(−4/·)` and v287 Lemma P406 (2)).
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `c₁ = (0, 1)`. -/
def n77_ai2_c1 : ℝ × ℝ := (0, 1)

/-- `c₂ = (11, 2)`. -/
def n77_ai2_c2 : ℝ × ℝ := (11, 2)

/-- `w = (1, 1/6)`. -/
def n77_ai2_w : ℝ × ℝ := (1, 1 / 6)

/-- `r(m, n) = (m/4, n/132)`. -/
def n77_ai2_r (x : ℤ × ℤ) : ℝ × ℝ := ((x.1 : ℝ) / ((4 : ℕ) : ℝ), (x.2 : ℝ) / ((132 : ℕ) : ℝ))

/-- `X_i(m, n) = (−4/m)·χ_{i+1}^{(11)}(n)`. -/
def n77_ai2_X (i : Fin ((11 - 1) / 2)) (x : ℤ × ℤ) : ℂ :=
  (n77_ai1_km4 x.1 : ℂ) * n77_ac2_chiC 11 (i + 1) x.2

/-- The coset `(j/4, l/132)`. -/
def n77_ai2_a (j l : ℕ) : ℝ × ℝ := ((j : ℝ) / ((4 : ℕ) : ℝ), (l : ℝ) / ((132 : ℕ) : ℝ))

/-- `Θ̂_w(a, b; τ)` on `diag(4, −132)` with `c₁`, `c₂`, `w`. -/
def n77_ai2_Th (a b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  thetaHatLin ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_w n77_ai2_c1 n77_ai2_c2 a b τ

/-- `Φ_i(τ) = Σ_{j<4, l<132} X_i(j, l)·Θ̂_w((j/4, l/132), 0; τ)`. -/
def n77_ai2_Phi (τ : ℂ) : Fin ((11 - 1) / 2) → ℂ := fun i ↦
  ∑ j : Fin 4, ∑ l : Fin 132, n77_ai2_X i ((j : ℕ), (l : ℕ)) *
    n77_ai2_Th (n77_ai2_a j l) 0 τ

/-! ### The lattice data -/

lemma n77_ai2_N1 : (0 : ℝ) < ((4 : ℕ) : ℝ) := by norm_num

lemma n77_ai2_N2 : (0 : ℝ) < ((132 : ℕ) : ℝ) := by norm_num

lemma n77_ai2_cone1 : NegCone ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c1 := by
  simp only [NegCone, Qf, n77_ai2_c1]; norm_num

lemma n77_ai2_cone2 : NegCone ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c2 := by
  simp only [NegCone, Qf, n77_ai2_c2]; norm_num

lemma n77_ai2_Qc1 : Qf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c1 = -66 := by
  simp only [Qf, n77_ai2_c1]; norm_num

lemma n77_ai2_Qc2 : Qf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c2 = -22 := by
  simp only [Qf, n77_ai2_c2]; norm_num

lemma n77_ai2_Bc1 (x : ℤ × ℤ) :
    Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c1 (n77_ai2_r x) = -x.2 := by
  simp only [Bf, n77_ai2_c1, n77_ai2_r]; push_cast; ring

lemma n77_ai2_Bc2 (x : ℤ × ℤ) :
    Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c2 (n77_ai2_r x) = 11 * x.1 - 2 * x.2 := by
  simp only [Bf, n77_ai2_c2, n77_ai2_r]; push_cast; ring

lemma n77_ai2_Bw (x : ℤ × ℤ) :
    Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) (n77_ai2_r x) n77_ai2_w = x.1 - x.2 / 6 := by
  simp only [Bf, n77_ai2_w, n77_ai2_r]; push_cast; ring

lemma n77_ai2_Qr (x : ℤ × ℤ) :
    Qf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) (n77_ai2_r x) = (x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264 := by
  simp only [Qf, n77_ai2_r]; push_cast; ring

lemma n77_ai2_Bc1w : Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c1 n77_ai2_w = -22 := by
  simp only [Bf, n77_ai2_c1, n77_ai2_w]; norm_num

lemma n77_ai2_Bc2w : Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c2 n77_ai2_w = 0 := by
  simp only [Bf, n77_ai2_c2, n77_ai2_w]; norm_num

/-! ### The weights -/

lemma n77_ai2_km4_add (m k : ℤ) : n77_ai1_km4 (k * 4 + m) = n77_ai1_km4 m := by
  unfold n77_ai1_km4
  have : (k * 4 + m) % 4 = m % 4 := by omega
  rw [this]

lemma n77_ai2_km4_neg (m : ℤ) : n77_ai1_km4 (-m) = -n77_ai1_km4 m := by
  unfold n77_ai1_km4
  split_ifs <;> omega

lemma n77_ai2_km4_abs (m : ℤ) : |(n77_ai1_km4 m : ℝ)| ≤ 1 := by
  unfold n77_ai1_km4
  split_ifs <;> norm_num

lemma n77_ai2_chi_add (i : ℕ) (n k : ℤ) :
    n77_ac2_chiC 11 i (k * 132 + n) = n77_ac2_chiC 11 i n := by
  have h := (n77_ac2_chiC_periodic 11 i).int_mul k n
  rw [add_comm]
  convert h using 2

lemma n77_ai2_X_periodic (i : Fin ((11 - 1) / 2)) (x n : ℤ × ℤ) :
    n77_ai2_X i (n.1 * ((4 : ℕ) : ℤ) + x.1, n.2 * ((132 : ℕ) : ℤ) + x.2) = n77_ai2_X i x := by
  simp only [n77_ai2_X]
  push_cast
  rw [n77_ai2_km4_add, n77_ai2_chi_add]

lemma n77_ai2_X_norm (i : Fin ((11 - 1) / 2)) (x : ℤ × ℤ) : ‖n77_ai2_X i x‖ ≤ 4 := by
  rw [n77_ai2_X, norm_mul]
  have h1 : ‖(n77_ai1_km4 x.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast n77_ai2_km4_abs x.1
  have h2 := n77_ac2_chiC_norm 11 (i + 1) x.2
  nlinarith [norm_nonneg (n77_ac2_chiC 11 (i + 1) x.2), norm_nonneg (n77_ai1_km4 x.1 : ℂ)]

/-! ### `Φ` as a sum over `ℤ²` -/

/-- `Σ_{j,l} X(j, l)·Σ_n T(lpt (j/4, l/132) n) = Σ_x X(x)·T(r(x))`. -/
lemma n77_ai2_coset (i : Fin ((11 - 1) / 2)) (T : ℝ × ℝ → ℂ)
    (hT : ∀ (j : Fin 4) (l : Fin 132), Summable fun n ↦ ‖T (lpt (n77_ai2_a j l) n)‖) :
    Summable (fun x : ℤ × ℤ ↦ n77_ai2_X i x * T (n77_ai2_r x)) ∧
    ∑ j : Fin 4, ∑ l : Fin 132, n77_ai2_X i ((j : ℕ), (l : ℕ)) *
        ∑' n, T (lpt (n77_ai2_a j l) n) =
      ∑' x : ℤ × ℤ, n77_ai2_X i x * T (n77_ai2_r x) :=
  ⟨summable_coset_char 4 132 (n77_ai2_X i) (n77_ai2_X_periodic i) T hT ⟨4, n77_ai2_X_norm i⟩,
    tsum_coset_char 4 132 (n77_ai2_X i) (n77_ai2_X_periodic i) T hT ⟨4, n77_ai2_X_norm i⟩⟩

/-- The term of `Θ̂_w` at `b = 0`. -/
def n77_ai2_lin (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  linTerm ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_w n77_ai2_c1 n77_ai2_c2 0 τ r

/-- The holomorphic term at `b = 0`. -/
def n77_ai2_hol (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  holLinTerm ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_w n77_ai2_c1 n77_ai2_c2 0 τ r

/-- The correction term of `c` at `b = 0`. -/
def n77_ai2_corr (c : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  corrLinTerm ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_w c 0 τ r

/-- `Φ_i(τ) = Σ_{x∈ℤ²} X_i(x)·[holomorphic term + correction of c₁ − correction of c₂](r(x))`,
with the three series absolutely convergent. -/
theorem n77_ai2_Phi_tsum {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((11 - 1) / 2)) :
    Summable (fun x ↦ n77_ai2_X i x * n77_ai2_hol τ (n77_ai2_r x)) ∧
    Summable (fun x ↦ n77_ai2_X i x * n77_ai2_corr n77_ai2_c1 τ (n77_ai2_r x)) ∧
    Summable (fun x ↦ n77_ai2_X i x * n77_ai2_corr n77_ai2_c2 τ (n77_ai2_r x)) ∧
    n77_ai2_Phi τ i = ∑' x, n77_ai2_X i x * n77_ai2_hol τ (n77_ai2_r x) +
      ∑' x, n77_ai2_X i x * n77_ai2_corr n77_ai2_c1 τ (n77_ai2_r x) -
      ∑' x, n77_ai2_X i x * n77_ai2_corr n77_ai2_c2 τ (n77_ai2_r x) := by
  have h0 := n77_ai2_coset i (n77_ai2_lin τ) fun j l ↦
    summable_norm_linTerm n77_ai2_N1 n77_ai2_N2 n77_ai2_cone1 n77_ai2_cone2 _ _ _ τ hτ
  have h1 := n77_ai2_coset i (n77_ai2_hol τ) fun j l ↦
    summable_norm_holLinTerm n77_ai2_N1 n77_ai2_N2 n77_ai2_cone1 n77_ai2_cone2 _ _ _ τ hτ
  have h2 := n77_ai2_coset i (n77_ai2_corr n77_ai2_c1 τ) fun j l ↦
    summable_norm_corrLinTerm n77_ai2_N1 n77_ai2_N2 n77_ai2_cone1.1 _ _ _ τ hτ
  have h3 := n77_ai2_coset i (n77_ai2_corr n77_ai2_c2 τ) fun j l ↦
    summable_norm_corrLinTerm n77_ai2_N1 n77_ai2_N2 n77_ai2_cone2.1 _ _ _ τ hτ
  refine ⟨h1.1, h2.1, h3.1, ?_⟩
  have e : n77_ai2_Phi τ i = ∑' x : ℤ × ℤ, n77_ai2_X i x * n77_ai2_lin τ (n77_ai2_r x) := by
    rw [← h0.2]; rfl
  rw [e, ← h1.1.tsum_add h2.1, ← (h1.1.add h2.1).tsum_sub h3.1]
  refine tsum_congr fun x ↦ ?_
  simp only [n77_ai2_lin, n77_ai2_hol, n77_ai2_corr, linTerm_eq_hol_add]
  ring

/-! ### The S-law -/

/-- `e(B((j′/4, l′/132), (j/4, l/132))) = e(j′j/4)·e(−l′l/132)`, and the twist law. -/
lemma n77_ai2_twist (j j' l l' : ℕ) (τ : ℂ) :
    n77_ai2_Th (n77_ai2_a j' l') (n77_ai2_a j l) τ =
      cexp (2 * π * I * (j' : ℂ) * (j : ℂ) / 4) *
        cexp (2 * π * I * ((-(l' : ℤ) : ℤ) : ℂ) * (l : ℂ) / 132) *
        n77_ai2_Th (n77_ai2_a j' l') 0 τ := by
  rw [n77_ai2_Th, thetaHatLin_twist]
  · congr 1
    rw [← Complex.exp_add]
    congr 1
    simp only [Bf, n77_ai2_a]
    push_cast
    ring
  · intro n
    refine ⟨n.1 * j - n.2 * l, ?_⟩
    simp only [Bf, n77_ai2_a]
    push_cast
    ring

lemma n77_ai2_expI (k : ℕ) : cexp (2 * π * I * (k : ℂ) / 4) = I ^ k := by
  rw [show (2 * π * I * (k : ℂ) / 4 : ℂ) = k * (π / 2 * I) by ring, Complex.exp_nat_mul,
    exp_pi_div_two_mul_I]

/-- The Gauss sum of `(−4/·)`: `Σ_{j<4} (−4/j)e(j′j/4) = 2i·(−4/j′)`. -/
lemma n77_ai2_g4 (j' : Fin 4) :
    ∑ j : Fin 4, (n77_ai1_km4 (j : ℕ) : ℂ) * cexp (2 * π * I * ((j' : ℕ) : ℂ) * ((j : ℕ) : ℂ) / 4) =
      2 * I * n77_ai1_km4 (j' : ℕ) := by
  have e : ∀ a b : ℕ, cexp (2 * π * I * (a : ℂ) * (b : ℂ) / 4) = I ^ (a * b) := fun a b ↦ by
    rw [← n77_ai2_expI]; push_cast; ring_nf
  simp only [e, Fin.sum_univ_four]
  fin_cases j' <;> simp [n77_ai1_km4] <;> ring

/-- v287 Lemma P406 (2) as a Fourier transform over `ℤ/132`:
`Σ_{l<132} χ_i(l)e(−l′l/132) = −i√132·Σ_k M_{ik}χ_k(l′)`. -/
lemma n77_ai2_G (i : Fin ((11 - 1) / 2)) (l' : ℤ) :
    ∑ l : Fin 132, n77_ac2_chiC 11 (i + 1) (l : ℕ) *
        cexp (2 * π * I * ((-l' : ℤ) : ℂ) * ((l : ℕ) : ℂ) / 132) =
      -I * ((√132 : ℝ) : ℂ) *
        ∑ k : Fin ((11 - 1) / 2), n77_ac2_MpMat 11 i k * n77_ac2_chiC 11 (k + 1) l' := by
  have h := congrFun (n77_ac2_hat_fin n77_ac2_prime11 (by norm_num) i) (-l')
  simp only [oddCharHat] at h
  have hs : ((√((12 * 11 : ℕ) : ℝ) : ℝ) : ℂ) = ((√132 : ℝ) : ℂ) := by norm_num
  have hs0 : ((√132 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √132 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  rw [hs] at h
  have hodd : ∀ k : Fin ((11 - 1) / 2), n77_ac2_chiC 11 (k + 1) (-l') =
      -n77_ac2_chiC 11 (k + 1) l' := fun k ↦ n77_ac2_chiC_odd 11 _ l'
  simp only [hodd, mul_neg, sum_neg_distrib] at h
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ n77_ac2_chiC 11 (i + 1) l *
    cexp (2 * π * I * ((-l' : ℤ) : ℂ) * (l : ℂ) / 132))]
  have e : ∑ a ∈ range (12 * 11), n77_ac2_chiC 11 (i + 1) a *
      cexp (2 * π * I * ((-l' : ℤ) : ℂ) * (a : ℂ) / ((12 * 11 : ℕ) : ℂ)) =
      ∑ a ∈ range 132, n77_ac2_chiC 11 (i + 1) a *
        cexp (2 * π * I * ((-l' : ℤ) : ℂ) * (a : ℂ) / 132) := by
    norm_num
  rw [e] at h
  set S := ∑ a ∈ range 132, n77_ac2_chiC 11 (i + 1) a *
    cexp (2 * π * I * ((-l' : ℤ) : ℂ) * (a : ℂ) / 132) with hS
  field_simp at h
  linear_combination I * h + S * I_sq

/-- **The S-law of `Φ`**: `Φ(−1/τ) = τ²·M^{(11)}Φ(τ)`. -/
theorem n77_ai2_Phi_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ai2_Phi (-1 / τ) = τ ^ 2 • (n77_ac2_MpMat 11).mulVec (n77_ai2_Phi τ) := by
  have hS : ∀ j l : ℕ, n77_ai2_Th (n77_ai2_a j l) 0 (-1 / τ) =
      τ ^ 2 / ((√((4 : ℕ) * (132 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ j' : Fin 4, ∑ l' : Fin 132,
        cexp (2 * π * I * ((j' : ℕ) : ℂ) * (j : ℂ) / 4) *
          cexp (2 * π * I * ((-((l' : ℕ) : ℤ) : ℤ) : ℂ) * (l : ℂ) / 132) *
          n77_ai2_Th (n77_ai2_a j' l') 0 τ := by
    intro j l
    rw [n77_ai2_Th, thetaHatLin_S 4 132 n77_ai2_cone1 n77_ai2_cone2 _ _ _ τ hτ]
    have hB : Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) (n77_ai2_a j l) 0 = 0 := by simp [Bf]
    rw [hB]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero, zero_add]
    congr 1
    refine sum_congr rfl fun j' _ ↦ sum_congr rfl fun l' _ ↦ ?_
    have := n77_ai2_twist j j' l l' τ
    simp only [n77_ai2_Th, n77_ai2_a] at this ⊢
    rw [this]
  have hsq : ((√((4 : ℕ) * (132 : ℕ) : ℝ) : ℝ) : ℂ) = 2 * ((√132 : ℝ) : ℂ) := by
    have : √((4 : ℕ) * (132 : ℕ) : ℝ) = 2 * √132 := by
      rw [show ((4 : ℕ) * (132 : ℕ) : ℝ) = 2 ^ 2 * 132 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [this]; push_cast; ring
  have hs0 : ((√132 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √132 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  funext i
  simp only [n77_ai2_Phi, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, hS, hsq]
  -- collect the characters
  have key : ∀ (j' : Fin 4) (l' : Fin 132),
      ∑ j : Fin 4, ∑ l : Fin 132, n77_ai2_X i ((j : ℕ), (l : ℕ)) *
        (cexp (2 * π * I * ((j' : ℕ) : ℂ) * ((j : ℕ) : ℂ) / 4) *
          cexp (2 * π * I * ((-((l' : ℕ) : ℤ) : ℤ) : ℂ) * ((l : ℕ) : ℂ) / 132)) =
      2 * ((√132 : ℝ) : ℂ) * ∑ k : Fin ((11 - 1) / 2), n77_ac2_MpMat 11 i k *
        n77_ai2_X k ((j' : ℕ), (l' : ℕ)) := by
    intro j' l'
    simp only [n77_ai2_X]
    have e1 : ∀ (j : Fin 4) (l : Fin 132),
        (n77_ai1_km4 ((j : ℕ) : ℤ) : ℂ) * n77_ac2_chiC 11 (i + 1) ((l : ℕ) : ℤ) *
          (cexp (2 * π * I * ((j' : ℕ) : ℂ) * ((j : ℕ) : ℂ) / 4) *
            cexp (2 * π * I * ((-((l' : ℕ) : ℤ) : ℤ) : ℂ) * ((l : ℕ) : ℂ) / 132)) =
        ((n77_ai1_km4 (j : ℕ) : ℂ) * cexp (2 * π * I * ((j' : ℕ) : ℂ) * ((j : ℕ) : ℂ) / 4)) *
          (n77_ac2_chiC 11 (i + 1) (l : ℕ) *
            cexp (2 * π * I * ((-((l' : ℕ) : ℤ) : ℤ) : ℂ) * ((l : ℕ) : ℂ) / 132)) :=
      fun j l ↦ by ring
    rw [sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ e1 j l, ← sum_mul_sum, n77_ai2_g4,
      n77_ai2_G]
    simp only [mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination (-2 * ((√132 : ℝ) : ℂ) * n77_ac2_MpMat 11 i k * n77_ai1_km4 (j' : ℕ) *
      n77_ac2_chiC 11 (k + 1) (l' : ℕ)) * I_sq
  have hL : ∀ F : Fin 4 → Fin 132 → Fin 4 → Fin 132 → ℂ,
      ∑ j, ∑ l, ∑ j', ∑ l', F j l j' l' = ∑ j', ∑ l', ∑ j, ∑ l, F j l j' l' := by
    intro F
    calc _ = ∑ j, ∑ j', ∑ l, ∑ l', F j l j' l' := sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j', ∑ j, ∑ l, ∑ l', F j l j' l' := Finset.sum_comm
      _ = ∑ j', ∑ j, ∑ l', ∑ l, F j l j' l' :=
          sum_congr rfl fun j' _ ↦ sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := sum_congr rfl fun j' _ ↦ Finset.sum_comm
  have hL3 : ∀ F : Fin 4 → Fin 132 → Fin ((11 - 1) / 2) → ℂ,
      ∑ j, ∑ l, ∑ k, F j l k = ∑ k, ∑ j, ∑ l, F j l k := by
    intro F
    calc _ = ∑ j, ∑ k, ∑ l, F j l k := sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc _ = τ ^ 2 / (2 * ((√132 : ℝ) : ℂ)) * ∑ j' : Fin 4, ∑ l' : Fin 132,
        (∑ j : Fin 4, ∑ l : Fin 132, n77_ai2_X i ((j : ℕ), (l : ℕ)) *
          (cexp (2 * π * I * ((j' : ℕ) : ℂ) * ((j : ℕ) : ℂ) / 4) *
            cexp (2 * π * I * ((-((l' : ℕ) : ℤ) : ℤ) : ℂ) * ((l : ℕ) : ℂ) / 132))) *
          n77_ai2_Th (n77_ai2_a j' l') 0 τ := by
        simp only [mul_sum, sum_mul]
        rw [hL]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
          sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        simp only [key, mul_sum, sum_mul]
        rw [hL3]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
        field_simp

end MockTheta.N77
