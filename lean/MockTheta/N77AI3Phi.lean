module

public import MockTheta.N77AI1T333
public import QSeries.IndefTwo.CosetSum
public import QSeries.Indefinite.ThetaHol
import Mathlib.Tactic

/-!
# The completed order-7 theta vector `Φ` (weight 1) and its S-law

Lattice `A = diag(14, −2)`, `Q(r) = 7r₁² − r₂²`, so that at `r = (x/14, y/2)` (`n77_ai3_r`)
`Q(r) = (x² − 7y²)/28`; `c₁ = (1, 7)`, `c₂ = (−1, 7)` with `B(c₁, r) = x − 7y`,
`B(c₂, r) = −x − 7y`. With `a = 1, 5, 3` (`n77_ai3_aOf`) and
`X⁰_a(x, y) = [x ≡ a (7)][x + y odd]·(−1)^{(x−a)/7}` (`n77_ai3_X0`), the weights
`X_i(x, y) = X⁰_{a_i}(x, y) − X⁰_{a_i}(−x, y)` (`n77_ai3_X`) are `(14, 2)`-periodic, and

  `Φ_i(τ) = Σ_{j<14, l<2} X_i(j, l)·ϑ̂^{c₁,c₂}_{(j/14, l/2), 0}(τ)` (`n77_ai3_Phi`).

* `n77_ai3_Phi_tsum`: `Φ_i(τ) = Σ_{x∈ℤ²} X_i(x)·[term of ϑ̂ at r(x)]`, split into the holomorphic
  part and the two correction series;
* `n77_ai3_Phi_S`: `Φ(−1/τ) = iτ·M^{(7)}Φ(τ)` (from `thetaHat_S`, the twist law and a finite
  Fourier identity over `ℤ/14 × ℤ/2` checked in `ℤ[ζ₁₄]` modulo `ζ⁷ = −1`).
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `c₁ = (1, 7)`. -/
def n77_ai3_c1 : ℝ × ℝ := (1, 7)

/-- `c₂ = (−1, 7)`. -/
def n77_ai3_c2 : ℝ × ℝ := (-1, 7)

/-- `r(x, y) = (x/14, y/2)`. -/
def n77_ai3_r (x : ℤ × ℤ) : ℝ × ℝ := ((x.1 : ℝ) / ((14 : ℕ) : ℝ), (x.2 : ℝ) / ((2 : ℕ) : ℝ))

/-- `a_i = 1, 5, 3`. -/
def n77_ai3_aOf (i : Fin ((7 - 1) / 2)) : ℤ := ![1, 5, 3] i

/-- `X⁰_a(x, y) = [x ≡ a (7)][x + y odd]·(−1)^{(x−a)/7}`. -/
def n77_ai3_X0 (a x y : ℤ) : ℤ :=
  if x % 7 = a % 7 ∧ (x + y) % 2 = 1 then (if x % 14 = a % 14 then 1 else -1) else 0

/-- `X_i(x, y) = X⁰_{a_i}(x, y) − X⁰_{a_i}(−x, y)` (integer valued). -/
def n77_ai3_XZ (i : Fin ((7 - 1) / 2)) (x : ℤ × ℤ) : ℤ :=
  n77_ai3_X0 (n77_ai3_aOf i) x.1 x.2 - n77_ai3_X0 (n77_ai3_aOf i) (-x.1) x.2

/-- `X_i` as a complex weight. -/
def n77_ai3_X (i : Fin ((7 - 1) / 2)) (x : ℤ × ℤ) : ℂ := (n77_ai3_XZ i x : ℂ)

/-- The coset `(j/14, l/2)`. -/
def n77_ai3_a (j l : ℕ) : ℝ × ℝ := ((j : ℝ) / ((14 : ℕ) : ℝ), (l : ℝ) / ((2 : ℕ) : ℝ))

/-- `ϑ̂^{c₁,c₂}_{a,b}` on `diag(14, −2)`. -/
def n77_ai3_Th (a b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  thetaHat ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 n77_ai3_c2 a b τ

/-- `Φ_i(τ) = Σ_{j<14, l<2} X_i(j, l)·ϑ̂_{(j/14, l/2), 0}(τ)`. -/
def n77_ai3_Phi (τ : ℂ) : Fin ((7 - 1) / 2) → ℂ := fun i ↦
  ∑ j : Fin 14, ∑ l : Fin 2, n77_ai3_X i ((j : ℕ), (l : ℕ)) * n77_ai3_Th (n77_ai3_a j l) 0 τ

/-! ### The lattice data -/

lemma n77_ai3_N1 : (0 : ℝ) < ((14 : ℕ) : ℝ) := by norm_num

lemma n77_ai3_N2 : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num

lemma n77_ai3_cone1 : NegCone ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 := by
  simp only [NegCone, Qf, n77_ai3_c1]; norm_num

lemma n77_ai3_cone2 : NegCone ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c2 := by
  simp only [NegCone, Qf, n77_ai3_c2]; norm_num

lemma n77_ai3_Qc1 : Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 = -42 := by
  simp only [Qf, n77_ai3_c1]; norm_num

lemma n77_ai3_Qc2 : Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c2 = -42 := by
  simp only [Qf, n77_ai3_c2]; norm_num

lemma n77_ai3_Bc1 (x : ℤ × ℤ) :
    Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 (n77_ai3_r x) = x.1 - 7 * x.2 := by
  simp only [Bf, n77_ai3_c1, n77_ai3_r]; push_cast; ring

lemma n77_ai3_Bc2 (x : ℤ × ℤ) :
    Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c2 (n77_ai3_r x) = -x.1 - 7 * x.2 := by
  simp only [Bf, n77_ai3_c2, n77_ai3_r]; push_cast; ring

lemma n77_ai3_Qr (x : ℤ × ℤ) :
    Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (n77_ai3_r x) = ((x.1 : ℝ) ^ 2 - 7 * (x.2 : ℝ) ^ 2) / 28 := by
  simp only [Qf, n77_ai3_r]; push_cast; ring

lemma n77_ai3_B0 (r : ℝ × ℝ) : Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r 0 = 0 := by simp [Bf]

/-! ### The weights -/

lemma n77_ai3_X0_periodic (a x y k l : ℤ) :
    n77_ai3_X0 a (k * 14 + x) (l * 2 + y) = n77_ai3_X0 a x y := by
  unfold n77_ai3_X0
  have h1 : (k * 14 + x) % 7 = x % 7 := by omega
  have h2 : (k * 14 + x + (l * 2 + y)) % 2 = (x + y) % 2 := by omega
  have h3 : (k * 14 + x) % 14 = x % 14 := by omega
  rw [h1, h2, h3]

lemma n77_ai3_X_periodic (i : Fin ((7 - 1) / 2)) (x n : ℤ × ℤ) :
    n77_ai3_X i (n.1 * ((14 : ℕ) : ℤ) + x.1, n.2 * ((2 : ℕ) : ℤ) + x.2) = n77_ai3_X i x := by
  simp only [n77_ai3_X, n77_ai3_XZ]
  push_cast
  rw [n77_ai3_X0_periodic, show -(n.1 * 14 + x.1) = (-n.1) * 14 + -x.1 by ring,
    n77_ai3_X0_periodic]

lemma n77_ai3_X0_abs (a x y : ℤ) : |n77_ai3_X0 a x y| ≤ 1 := by
  unfold n77_ai3_X0; split_ifs <;> norm_num

lemma n77_ai3_X_norm (i : Fin ((7 - 1) / 2)) (x : ℤ × ℤ) : ‖n77_ai3_X i x‖ ≤ 2 := by
  rw [n77_ai3_X, Complex.norm_intCast, n77_ai3_XZ]
  have h1 := n77_ai3_X0_abs (n77_ai3_aOf i) x.1 x.2
  have h2 := n77_ai3_X0_abs (n77_ai3_aOf i) (-x.1) x.2
  set A := n77_ai3_X0 (n77_ai3_aOf i) x.1 x.2
  set B := n77_ai3_X0 (n77_ai3_aOf i) (-x.1) x.2
  have : |A - B| ≤ 2 := (abs_sub _ _).trans (by linarith)
  exact_mod_cast this

/-! ### `Φ` as a sum over `ℤ²` -/

/-- `Σ_{j,l} X(j, l)·Σ_n T(lpt (j/14, l/2) n) = Σ_x X(x)·T(r(x))`. -/
lemma n77_ai3_coset (i : Fin ((7 - 1) / 2)) (T : ℝ × ℝ → ℂ)
    (hT : ∀ (j : Fin 14) (l : Fin 2), Summable fun n ↦ ‖T (lpt (n77_ai3_a j l) n)‖) :
    Summable (fun x : ℤ × ℤ ↦ n77_ai3_X i x * T (n77_ai3_r x)) ∧
    ∑ j : Fin 14, ∑ l : Fin 2, n77_ai3_X i ((j : ℕ), (l : ℕ)) *
        ∑' n, T (lpt (n77_ai3_a j l) n) =
      ∑' x : ℤ × ℤ, n77_ai3_X i x * T (n77_ai3_r x) :=
  ⟨summable_coset_char 14 2 (n77_ai3_X i) (n77_ai3_X_periodic i) T hT ⟨2, n77_ai3_X_norm i⟩,
    tsum_coset_char 14 2 (n77_ai3_X i) (n77_ai3_X_periodic i) T hT ⟨2, n77_ai3_X_norm i⟩⟩

/-- The term of `ϑ̂` at `b = 0` as a function of `r`. -/
def n77_ai3_hat (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((rhoC ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 τ.im r -
      rhoC ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c2 τ.im r : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r) *
    cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r 0)

/-- The holomorphic term at `b = 0`. -/
def n77_ai3_hol (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((Real.sign (Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 r) -
      Real.sign (Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c2 r) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r) *
    cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r 0)

/-- The correction term of `c` at `b = 0`. -/
def n77_ai3_corr (c : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((rhoC ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) c τ.im r -
      Real.sign (Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) c r) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r) *
    cexp (2 * π * I * Bf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) r 0)

/-- `Φ_i(τ) = Σ_{x∈ℤ²} X_i(x)·[holomorphic term + correction of c₁ − correction of c₂](r(x))`,
with the three series absolutely convergent. -/
theorem n77_ai3_Phi_tsum {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((7 - 1) / 2)) :
    Summable (fun x ↦ n77_ai3_X i x * n77_ai3_hol τ (n77_ai3_r x)) ∧
    Summable (fun x ↦ n77_ai3_X i x * n77_ai3_corr n77_ai3_c1 τ (n77_ai3_r x)) ∧
    Summable (fun x ↦ n77_ai3_X i x * n77_ai3_corr n77_ai3_c2 τ (n77_ai3_r x)) ∧
    n77_ai3_Phi τ i = ∑' x, n77_ai3_X i x * n77_ai3_hol τ (n77_ai3_r x) +
      ∑' x, n77_ai3_X i x * n77_ai3_corr n77_ai3_c1 τ (n77_ai3_r x) -
      ∑' x, n77_ai3_X i x * n77_ai3_corr n77_ai3_c2 τ (n77_ai3_r x) := by
  have h0 := n77_ai3_coset i (n77_ai3_hat τ) fun j l ↦
    summable_norm_thetaHatTerm n77_ai3_N1 n77_ai3_N2 n77_ai3_cone1 n77_ai3_cone2 _ _ τ hτ
  have h1 := n77_ai3_coset i (n77_ai3_hol τ) fun j l ↦
    summable_norm_thetaHolTerm n77_ai3_N1 n77_ai3_N2 n77_ai3_cone1 n77_ai3_cone2 _ _ τ hτ
  have h2 := n77_ai3_coset i (n77_ai3_corr n77_ai3_c1 τ) fun j l ↦
    summable_norm_corrTerm n77_ai3_N1 n77_ai3_N2 n77_ai3_cone1.1 _ _ τ hτ
  have h3 := n77_ai3_coset i (n77_ai3_corr n77_ai3_c2 τ) fun j l ↦
    summable_norm_corrTerm n77_ai3_N1 n77_ai3_N2 n77_ai3_cone2.1 _ _ τ hτ
  refine ⟨h1.1, h2.1, h3.1, ?_⟩
  have e : n77_ai3_Phi τ i = ∑' x : ℤ × ℤ, n77_ai3_X i x * n77_ai3_hat τ (n77_ai3_r x) := by
    rw [← h0.2]; rfl
  rw [e, ← h1.1.tsum_add h2.1, ← (h1.1.add h2.1).tsum_sub h3.1]
  refine tsum_congr fun x ↦ ?_
  simp only [n77_ai3_hat, n77_ai3_hol, n77_ai3_corr]
  push_cast
  ring

/-! ### Roots of unity of order 14 -/

/-- `ζ = e^{2πi/14}`. -/
def n77_ai3_z : ℂ := cexp (2 * π * I / 14)

lemma n77_ai3_z_pow (n : ℕ) : n77_ai3_z ^ n = cexp (2 * π * I * n / 14) := by
  rw [n77_ai3_z, ← Complex.exp_nat_mul]; congr 1; ring

lemma n77_ai3_z14 : n77_ai3_z ^ 14 = 1 := by
  rw [n77_ai3_z_pow]; push_cast
  rw [show 2 * π * I * 14 / 14 = 2 * π * I by ring, Complex.exp_two_pi_mul_I]

lemma n77_ai3_z7 : n77_ai3_z ^ 7 = -1 := by
  rw [n77_ai3_z_pow]; push_cast
  rw [show 2 * π * I * 7 / 14 = π * I by ring, Complex.exp_pi_mul_I]

/-- `δ(e, m) = [e ≡ m (14)] − [e ≡ m + 7 (14)]`. -/
def n77_ai3_dl (e m : ℕ) : ℤ := (if e % 14 = m then 1 else 0) - (if e % 14 = m + 7 then 1 else 0)

/-- `ζᵉ = Σ_{m<7} δ(e, m)ζᵐ`. -/
lemma n77_ai3_z_red (e : ℕ) :
    n77_ai3_z ^ e = ∑ m ∈ range 7, (n77_ai3_dl e m : ℂ) * n77_ai3_z ^ m := by
  have he : n77_ai3_z ^ e = n77_ai3_z ^ (e % 14) := by
    conv_lhs => rw [← Nat.div_add_mod e 14, pow_add, pow_mul, n77_ai3_z14, one_pow, one_mul]
  have h7 : ∀ m, n77_ai3_z ^ (m + 7) = -n77_ai3_z ^ m := fun m ↦ by
    rw [pow_add, n77_ai3_z7]; ring
  have hlt : e % 14 < 14 := Nat.mod_lt _ (by norm_num)
  rw [he]
  simp only [n77_ai3_dl, sum_range_succ, range_zero, sum_empty]
  interval_cases h : e % 14 <;> simp [h7]

end MockTheta.N77
