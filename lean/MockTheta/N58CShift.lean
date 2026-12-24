module

public import MockTheta.N58QShiftC
import Mathlib.Tactic

/-!
# The lattice-shift matrices `𝐌_n(z, q)` and the shifts of one level `𝐒(P)⁻¹·𝐒ᶜ(Σ_m·P)`

Notation of v37 §4: `𝐀(z) = n54_f_A q z`, and

  `𝐌_n(z, q) = 𝐀(z)·𝐀(zq) ⋯ 𝐀(zq^{n−1})` (`n ≥ 0`), `𝐌_{−n}(z, q) = 𝐌_n(zq^{−n}, q)⁻¹`.

* `n58_c_M`: `𝐌_n(z, q)` for `n ∈ ℤ` (arguments `q z n`);
* `n58_c_M_succ`, `n58_c_M_add`: `𝐌_{n+1}(z) = 𝐌_n(z)·𝐀(zqⁿ)`, `𝐌_{m+n}(z) = 𝐌_m(z)·𝐌_n(zq^m)`;
* `n58_c_S_M`, `n58_c_Sc_M`: `𝐒(b + nx) = 𝐒(b)·𝐌_n(e(b), e(x))`, the same for `𝐒ᶜ`;
* `n58_c_Cc_Sigma`: `𝐂ᶜ(a′ − 1, x′) = 𝐂(a, x)⁻¹` at `(x′, a′) = Σ_m·(x, a)` (proof of Lemma C);
* `n58_c_Phi_shift`: one level `Φ(β) = 𝐒(ξ, β)⁻¹·𝐒ᶜ(Σ_m·(ξ, β))` under `β → β + u + vξ`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular

/-- `𝐀(z)·𝐀(zq) ⋯ 𝐀(zq^{n−1})`, `n ∈ ℕ`. -/
def n58_c_Mn (q : ℂ) : ℂ → ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | _, 0 => 1
  | z, n + 1 => n54_f_A q z * n58_c_Mn q (z * q) n

/-- `𝐌_n(z, q)` for `n ∈ ℤ`: `𝐌_{−n}(z, q) = 𝐌_n(zq^{−n}, q)⁻¹`. -/
def n58_c_M (q z : ℂ) : ℤ → Matrix (Fin 3) (Fin 3) ℂ
  | (n : ℕ) => n58_c_Mn q z n
  | Int.negSucc n => (n58_c_Mn q (z * q ^ (-((n : ℤ) + 1))) (n + 1))⁻¹

lemma n58_c_A_det {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) : (n54_f_A q z).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [n54_f_A, hz, hq]

lemma n58_c_A_unit {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) : IsUnit (n54_f_A q z).det :=
  isUnit_iff_ne_zero.2 (n58_c_A_det hq hz)

lemma n58_c_Mn_succ {q : ℂ} (n : ℕ) (z : ℂ) :
    n58_c_Mn q z (n + 1) = n58_c_Mn q z n * n54_f_A q (z * q ^ n) := by
  induction n generalizing z with
  | zero => simp [n58_c_Mn]
  | succ k ih =>
    rw [n58_c_Mn, ih, n58_c_Mn, pow_succ']
    simp only [mul_assoc]

lemma n58_c_Mn_det {q : ℂ} (hq : q ≠ 0) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n58_c_Mn q z n).det ≠ 0 := by
  induction n generalizing z with
  | zero => simp [n58_c_Mn]
  | succ k ih =>
    rw [n58_c_Mn, Matrix.det_mul]
    exact mul_ne_zero (n58_c_A_det hq hz) (ih (mul_ne_zero hz hq))

lemma n58_c_M_zero (q z : ℂ) : n58_c_M q z 0 = 1 := rfl

lemma n58_c_M_one (q z : ℂ) : n58_c_M q z 1 = n54_f_A q z := by
  change n58_c_Mn q z 1 = _
  simp [n58_c_Mn]

lemma n58_c_M_det {q : ℂ} (hq : q ≠ 0) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    (n58_c_M q z n).det ≠ 0 := by
  rcases n with n | n
  · exact n58_c_Mn_det hq n hz
  · change (n58_c_Mn q _ (n + 1))⁻¹.det ≠ 0
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (n58_c_Mn_det hq _ (mul_ne_zero hz (zpow_ne_zero _ hq)))

lemma n58_c_M_unit {q : ℂ} (hq : q ≠ 0) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    IsUnit (n58_c_M q z n).det :=
  isUnit_iff_ne_zero.2 (n58_c_M_det hq hz n)

/-- `𝐌_{n+1}(z) = 𝐌_n(z)·𝐀(zqⁿ)` for all `n ∈ ℤ`. -/
lemma n58_c_M_succ {q : ℂ} (hq : q ≠ 0) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    n58_c_M q z (n + 1) = n58_c_M q z n * n54_f_A q (z * q ^ n) := by
  rcases n with n | n
  · change n58_c_Mn q z (n + 1) = n58_c_Mn q z n * _
    rw [n58_c_Mn_succ]
    rfl
  · rcases n with _ | k
    · change n58_c_M q z 0 = (n58_c_Mn q _ 1)⁻¹ * _
      simp only [n58_c_M_zero, n58_c_Mn, Matrix.mul_one]
      push_cast
      rw [Matrix.nonsing_inv_mul _ (n58_c_A_unit hq (mul_ne_zero hz (zpow_ne_zero _ hq)))]
    · have e : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [e]
      change (n58_c_Mn q _ (k + 1))⁻¹ = (n58_c_Mn q _ (k + 1 + 1))⁻¹ * _
      set w := z * q ^ (-((((k + 1 : ℕ)) : ℤ) + 1)) with hw
      have hw0 : w ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hq)
      have e2 : z * q ^ Int.negSucc (k + 1) = w := by rw [hw]; congr 2
      have e3 : z * q ^ (-((k : ℤ) + 1)) = w * q := by
        rw [hw, mul_assoc, ← zpow_add_one₀ hq]; congr 2
      rw [e2, e3, show n58_c_Mn q w (k + 1 + 1) = n54_f_A q w * n58_c_Mn q (w * q) (k + 1)
        from rfl, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (n58_c_A_unit hq hw0), Matrix.mul_one]

lemma n58_c_M_pred {q : ℂ} (hq : q ≠ 0) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    n58_c_M q z n = n58_c_M q z (n + 1) * (n54_f_A q (z * q ^ n))⁻¹ := by
  rw [n58_c_M_succ hq hz, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (n58_c_A_unit hq (mul_ne_zero hz (zpow_ne_zero _ hq))),
    Matrix.mul_one]

/-- **The cocycle law** `𝐌_{m+n}(z) = 𝐌_m(z)·𝐌_n(zq^m)`. -/
lemma n58_c_M_add {q : ℂ} (hq : q ≠ 0) {z : ℂ} (hz : z ≠ 0) (m n : ℤ) :
    n58_c_M q z (m + n) = n58_c_M q z m * n58_c_M q (z * q ^ m) n := by
  have hz' : z * q ^ m ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hq)
  have up : ∀ n : ℤ, n58_c_M q z (m + n) = n58_c_M q z m * n58_c_M q (z * q ^ m) n →
      n58_c_M q z (m + (n + 1)) = n58_c_M q z m * n58_c_M q (z * q ^ m) (n + 1) := by
    intro n ih
    rw [← add_assoc, n58_c_M_succ hq hz, ih, n58_c_M_succ hq hz', Matrix.mul_assoc, mul_assoc,
      ← zpow_add₀ hq]
  have down : ∀ n : ℤ,
      n58_c_M q z (m + (n + 1)) = n58_c_M q z m * n58_c_M q (z * q ^ m) (n + 1) →
      n58_c_M q z (m + n) = n58_c_M q z m * n58_c_M q (z * q ^ m) n := by
    intro n ih
    rw [n58_c_M_pred hq hz, add_assoc, ih, n58_c_M_pred hq hz' n, mul_assoc z, ← zpow_add₀ hq,
      Matrix.mul_assoc]
  induction n using Int.induction_on with
  | zero => simp [n58_c_M_zero]
  | succ i ih => exact up _ ih
  | pred i ih => exact down _ (by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih)

/-- **Iteration**: `Φ(β + δ) = Φ(β)·𝐌_k(f(β))` with `f(β + δ) = f(β)·q^k` gives
`Φ(β + uδ) = Φ(β)·𝐌_{ku}(f(β))`. -/
lemma n58_c_iter {Φ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {f : ℂ → ℂ} {q δ : ℂ} {k : ℤ}
    (hq : q ≠ 0) (hf0 : ∀ β, f β ≠ 0) (hf : ∀ β, f (β + δ) = f β * q ^ k)
    (hΦ : ∀ β, Φ (β + δ) = Φ β * n58_c_M q (f β) k) (u : ℤ) (β : ℂ) :
    Φ (β + u * δ) = Φ β * n58_c_M q (f β) (k * u) := by
  induction u using Int.induction_on generalizing β with
  | zero => simp [n58_c_M_zero]
  | succ i ih =>
    rw [show β + ((i : ℤ) + 1 : ℤ) * δ = (β + δ) + (i : ℤ) * δ by push_cast; ring, ih, hΦ, hf,
      Matrix.mul_assoc, ← n58_c_M_add hq (hf0 β)]
    congr 2; ring
  | pred i ih =>
    have h1 := ih (β - δ)
    have h2 := hΦ (β - δ)
    have h3 := hf (β - δ)
    rw [sub_add_cancel] at h2 h3
    have hu := n58_c_M_unit hq (hf0 (β - δ)) k
    have e : Φ (β - δ) = Φ β * (n58_c_M q (f (β - δ)) k)⁻¹ := by
      rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [show β + ((-(i : ℤ) - 1 : ℤ) : ℂ) * δ = (β - δ) + ((-(i : ℤ) : ℤ) : ℂ) * δ by
      push_cast; ring, h1, e, Matrix.mul_assoc, h3]
    congr 1
    rw [show k * -(i : ℤ) = k + k * (-(i : ℤ) - 1) by ring, n58_c_M_add hq (hf0 _),
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- `e(b + nx) = e(b)·e(x)ⁿ`, `e(w) = e^{2πiw}`. -/
lemma n58_c_e_shift (b x : ℂ) (n : ℤ) :
    cexp (2 * π * I * (b + n * x)) = cexp (2 * π * I * b) * qOf x ^ n := by
  rw [qOf, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring

/-- `F(b + x) = F(b)·𝐀(e(b))` for all `b` gives `F(b + nx) = F(b)·𝐌_n(e(b), e(x))`. -/
lemma n58_c_shift_M {F : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {x : ℂ}
    (hF : ∀ b, F (b + x) = F b * n54_f_A (qOf x) (cexp (2 * π * I * b))) (n : ℤ) (b : ℂ) :
    F (b + n * x) = F b * n58_c_M (qOf x) (cexp (2 * π * I * b)) n := by
  have h := n58_c_iter (Φ := F) (f := fun b ↦ cexp (2 * π * I * b)) (δ := x) (k := 1)
    (qOf_ne_zero x) (fun _ ↦ Complex.exp_ne_zero _)
    (fun β ↦ by simpa using n58_c_e_shift β x 1)
    (fun β ↦ by rw [hF, n58_c_M_one]) n b
  simpa using h

/-- `𝐒(b + nx) = 𝐒(b)·𝐌_n(e(b), e(x))` on `ℂ \ (−∞, 0]`. -/
lemma n58_c_S_M {x : ℂ} (hx : x ∈ slitPlane) (n : ℤ) (b : ℂ) :
    n33_S x (b + n * x) = n33_S x b * n58_c_M (qOf x) (cexp (2 * π * I * b)) n :=
  n58_c_shift_M (F := fun b ↦ n33_S x b) (fun b ↦ n58_S_A hx b) n b

/-- `𝐒ᶜ(b + nx) = 𝐒ᶜ(b)·𝐌_n(e(b), e(x))` on `ℂ \ [0, ∞)`. -/
lemma n58_c_Sc_M {x : ℂ} (hx : -x ∈ slitPlane) (n : ℤ) (b : ℂ) :
    n54_f_Sc x (b + n * x) = n54_f_Sc x b * n58_c_M (qOf x) (cexp (2 * π * I * b)) n :=
  n58_c_shift_M (F := fun b ↦ n54_f_Sc x b) (fun b ↦ n58_Sc_A hx b) n b

/-! ### One level -/

lemma n58_c_p_Sigma {ξ : ℂ} (m : ℤ) (hξ : ξ ≠ 0) :
    n21_p (-ξ / (2 * m * ξ - 1)) = n21_p ξ := by
  rw [n21_a_p_eq, n21_a_p_eq]
  have e : -(π * I / (-ξ / (2 * m * ξ - 1))) = -(π * I / ξ) + m * (2 * π * I) := by
    field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n58_c_T_Sigma {ξ : ℂ} (m : ℤ) (hξ : ξ ≠ 0) (hρ : 2 * m * ξ - 1 ≠ 0) (β : ℂ) :
    n27_d_T (-ξ / (2 * m * ξ - 1)) ((β + 1) / (2 * m * ξ - 1)) =
      n21_p ξ ^ 4 / n27_d_T ξ β := by
  rw [eq_div_iff (n58_T_ne ξ β), n27_d_T, n27_d_T, n58_c_p_Sigma m hξ, n21_a_p_eq,
    ← Complex.exp_nat_mul]
  rw [show ∀ A B C : ℂ, cexp A * cexp B * (cexp A * cexp C) = cexp (A + B + (A + C)) by
    intro A B C; simp only [Complex.exp_add]]
  congr 1
  push_cast
  generalize 2 * (m : ℂ) * ξ - 1 = ρ at hρ ⊢
  field_simp
  ring

/-- `𝐂ᶜ(a′ − 1, x′) = 𝐂(a, x)⁻¹` at `(x′, a′) = Σ_m·(x, a)`; note `a′ − 1 = (a + 1)/(2mx − 1) +
2mx′`, and `𝐂ᶜ` is unchanged by `a → a + x′`, so it is evaluated at `(a + 1)/(2mx − 1)`. -/
lemma n58_c_Cc_Sigma {ξ : ℂ} (m : ℤ) (hξ : ξ ≠ 0) (hρ : 2 * m * ξ - 1 ≠ 0) (β : ℂ) :
    n58_Cc (-ξ / (2 * m * ξ - 1)) ((β + 1) / (2 * m * ξ - 1)) = n58_Ci ξ β := by
  have hp := n58_c_p_Sigma m hξ
  have hT := n58_c_T_Sigma m hξ hρ β
  have hp0 := n21_p_ne ξ
  have hT0 := n58_T_ne ξ β
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n58_Cc, n58_Ci, hp, hT] <;> field_simp

/-- One level `Φ(β) = 𝐒(ξ, β)⁻¹·𝐒ᶜ(ξ′, β/(2mξ − 1))`, `ξ′ = −ξ/(2mξ − 1)`. -/
def n58_c_Phi (ξ : ℂ) (m : ℤ) (β : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n33_S ξ β)⁻¹ * n54_f_Sc (-ξ / (2 * m * ξ - 1)) (β / (2 * m * ξ - 1))

section level

variable {ξ : ℂ} {m : ℤ} (hξ : ξ ∈ slitPlane) (hρ : 2 * m * ξ - 1 ≠ 0)
  (hξ' : -(-ξ / (2 * m * ξ - 1)) ∈ slitPlane)
include hξ hρ hξ'

omit hρ in
/-- `a → a + x`: `Φ(β + vξ) = 𝐌_v(e(β), e(ξ))⁻¹·Φ(β)·𝐌_{−v}(e(β′), e(ξ′))`. -/
lemma n58_c_Phi_x (v : ℤ) (β : ℂ) :
    n58_c_Phi ξ m (β + v * ξ) = (n58_c_M (qOf ξ) (cexp (2 * π * I * β)) v)⁻¹ *
      n58_c_Phi ξ m β * n58_c_M (qOf (-ξ / (2 * m * ξ - 1)))
        (cexp (2 * π * I * (β / (2 * m * ξ - 1)))) (-v) := by
  unfold n58_c_Phi
  rw [n58_c_S_M hξ, Matrix.mul_inv_rev,
    show (β + v * ξ) / (2 * m * ξ - 1) =
      β / (2 * m * ξ - 1) + ((-v : ℤ) : ℂ) * (-ξ / (2 * m * ξ - 1)) by
      field_simp; push_cast; ring, n58_c_Sc_M hξ']
  simp only [Matrix.mul_assoc]

/-- `a → a + 1`: `Φ(β + 1) = Φ(β)·𝐌_{−2m}(e(β′), e(ξ′))`. -/
lemma n58_c_Phi_one (β : ℂ) :
    n58_c_Phi ξ m (β + 1) = n58_c_Phi ξ m β * n58_c_M (qOf (-ξ / (2 * m * ξ - 1)))
        (cexp (2 * π * I * (β / (2 * m * ξ - 1)))) (-2 * m) := by
  have hξ0 : ξ ≠ 0 := slitPlane_ne_zero hξ
  have h1 := n58_Sc_C hξ' ((β + 1) / (2 * m * ξ - 1))
  rw [n58_c_Cc_Sigma m hξ0 hρ] at h1
  have h2 : n54_f_Sc (-ξ / (2 * m * ξ - 1)) ((β + 1) / (2 * m * ξ - 1)) =
      n58_C ξ β * n54_f_Sc (-ξ / (2 * m * ξ - 1)) ((β + 1) / (2 * m * ξ - 1) + 1) := by
    rw [h1, ← Matrix.mul_assoc, n58_C_mul_Ci, Matrix.one_mul]
  have hCi : (n58_C ξ β)⁻¹ = n58_Ci ξ β := Matrix.inv_eq_right_inv (n58_C_mul_Ci ξ β)
  unfold n58_c_Phi
  rw [n58_S_C hξ, Matrix.mul_inv_rev, hCi, h2,
    show (β + 1) / (2 * m * ξ - 1) + 1 =
      β / (2 * m * ξ - 1) + ((-2 * m : ℤ) : ℂ) * (-ξ / (2 * m * ξ - 1)) by
      field_simp; push_cast; ring, n58_c_Sc_M hξ']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (n58_Ci ξ β), n58_Ci_mul_C, Matrix.one_mul]

/-- **One level of Lemma C**: `Φ(β + u + vξ) = 𝐌_v(e(β), e(ξ))⁻¹·Φ(β)·𝐌_{−v−2mu}(e(β′), e(ξ′))`,
`β′ = β/(2mξ − 1)`. -/
lemma n58_c_Phi_shift (u v : ℤ) (β : ℂ) :
    n58_c_Phi ξ m (β + u + v * ξ) = (n58_c_M (qOf ξ) (cexp (2 * π * I * β)) v)⁻¹ *
      n58_c_Phi ξ m β * n58_c_M (qOf (-ξ / (2 * m * ξ - 1)))
        (cexp (2 * π * I * (β / (2 * m * ξ - 1)))) (-v - 2 * m * u) := by
  have hξ0 : ξ ≠ 0 := slitPlane_ne_zero hξ
  set q' := qOf (-ξ / (2 * m * ξ - 1))
  have hq' : q' ≠ 0 := qOf_ne_zero _
  -- the shift by integers
  have hint : ∀ γ : ℂ, n58_c_Phi ξ m (γ + u) = n58_c_Phi ξ m γ *
      n58_c_M q' (cexp (2 * π * I * (γ / (2 * m * ξ - 1)))) (-2 * m * u) := by
    intro γ
    have h := n58_c_iter (Φ := n58_c_Phi ξ m) (f := fun γ ↦ cexp (2 * π * I *
      (γ / (2 * m * ξ - 1)))) (q := q') (δ := 1) (k := -2 * m) hq'
      (fun _ ↦ Complex.exp_ne_zero _) (fun γ ↦ ?_) (fun γ ↦ n58_c_Phi_one hξ hρ hξ' γ) u γ
    · simpa using h
    · rw [show (γ + 1) / (2 * m * ξ - 1) = (γ / (2 * m * ξ - 1) + (-1 : ℤ)) +
        ((-2 * m : ℤ) : ℂ) * (-ξ / (2 * m * ξ - 1)) by field_simp; push_cast; ring,
        n58_c_e_shift]
      congr 1
      rw [show 2 * π * I * (γ / (2 * m * ξ - 1) + ((-1 : ℤ) : ℂ)) =
        2 * π * I * (γ / (2 * m * ξ - 1)) + (-1 : ℤ) * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [add_assoc, add_comm (u : ℂ), ← add_assoc, hint, n58_c_Phi_x hξ hξ', Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 2
  rw [show (β + v * ξ) / (2 * m * ξ - 1) =
      β / (2 * m * ξ - 1) + ((-v : ℤ) : ℂ) * (-ξ / (2 * m * ξ - 1)) by
      field_simp; push_cast; ring, n58_c_e_shift,
    ← n58_c_M_add hq' (Complex.exp_ne_zero _)]
  congr 1; ring

end level

end MockTheta.N58
