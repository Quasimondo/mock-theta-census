module

public import MockTheta.N21Z
public import MockTheta.N21AKernel
import Mathlib.Tactic

/-!
# v29 Proposition C3: the dual Casoratian `K` of the trivial series `𝒲`

Notation of `N21Defs.lean`: `Im x > 0`, `b = x^{1/2}`, `p = e^{−πi/x}`, `I`, `J` the state and
kernel integrals of v12 over `L = e^{−iδ}ℝ`, `𝒲(T) = Σ_k (−T)ᵏp^{k²+k}(p; p²)_k` (`n21_W`).
Fix `a ∈ ℂ` and put `T = e^{πi(2a−1)/x}` (`= p·e^{2πia/x}`), and for `m ∈ ℤ`

  `Iₘ = I((a+m)/b)`, `wₘ = 𝒲(T·p^{−2m})`, `Kₘ = −Iₘ₋₁·wₘ + T·p^{1−2m}·Iₘ·wₘ₋₁`, `Jₘ = J((a+m)/b)`.

* `n54_d_W_rec`: (i) `𝒲(T) + Tp²·𝒲(p²T) − Tp³·𝒲(p⁴T) = 1`;
* `n54_d_C3_ii`: (ii) `Iₘ₋₁ = T·p^{−2m}·(Iₘ + Iₘ₊₁/p)`, from (B1) of v12;
* `n54_d_C3_iii`: (iii) `Kₘ + Kₘ₊₁ = −Iₘ`, from (i) and (ii) as in the text;
* `n54_d_C3_iv`: (iv) `Kₘ = Σ_{j≥1} (−1)ʲ·Iₘ₋ⱼ`, absolutely convergent (the strip form of (B2));
* `n54_d_C3_v`: (v) `Jₘ + Jₘ₊₁ = Iₘ` and `F(z) = i·P·e^{−πia}·(J₀ + K₀)` (Theorem Z);
* `n54_d_propC3`: all five together.
-/

@[expose] public section

open Complex MockTheta.Z9 MockTheta.N21 QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

variable {x : ℂ} {δ : ℝ}

/-! ### Definitions -/

/-- `T = e^{πi(2a−1)/x}` (v29 §3). -/
def n54_d_T (x a : ℂ) : ℂ := cexp (π * I * (2 * a - 1) / x)

/-- `Iₘ = I((a+m)/b)`. -/
def n54_d_Im (x : ℂ) (δ : ℝ) (a : ℂ) (m : ℤ) : ℂ := n21_I x δ ((a + m) / z9_b x)

/-- `Jₘ = J((a+m)/b)`. -/
def n54_d_Jm (x : ℂ) (δ : ℝ) (a : ℂ) (m : ℤ) : ℂ := n21_J x δ ((a + m) / z9_b x)

/-- `wₘ = 𝒲(T·p^{−2m})`. -/
def n54_d_w (x a : ℂ) (m : ℤ) : ℂ := n21_W (n21_p x) (n54_d_T x a * n21_p x ^ (-2 * m))

/-- `Kₘ = −Iₘ₋₁·wₘ + T·p^{1−2m}·Iₘ·wₘ₋₁`. -/
def n54_d_K (x : ℂ) (δ : ℝ) (a : ℂ) (m : ℤ) : ℂ :=
  -(n54_d_Im x δ a (m - 1) * n54_d_w x a m) +
    n54_d_T x a * n21_p x ^ (1 - 2 * m) * n54_d_Im x δ a m * n54_d_w x a (m - 1)

/-! ### Preliminaries -/

lemma n54_d_T_eq (hx : 0 < x.im) (a : ℂ) :
    n54_d_T x a = n21_p x * cexp (2 * π * I * a / x) := by
  have hx0 := z9_ne_zero hx
  rw [n54_d_T, n21_p_eq, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- `e^{2πi((a+m)/b)/b} = e^{2πia/x}·p^{−2m}` for `m ∈ ℤ`. -/
lemma n54_d_exp_shift (hx : 0 < x.im) (a : ℂ) (m : ℤ) :
    cexp (2 * π * I * ((a + m) / z9_b x) / z9_b x) =
      cexp (2 * π * I * a / x) * n21_p x ^ (-2 * m) := by
  have hx0 := z9_ne_zero hx
  rw [mul_div_assoc, n21_div_b_sq hx, n21_p_eq, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-- `p·e^{2πi((a+m)/b)/b} = T·p^{−2m}`: the parameter `t` of (B2) at `u = (a+m)/b`. -/
lemma n54_d_t_shift (hx : 0 < x.im) (a : ℂ) (m : ℤ) :
    n21_p x * cexp (2 * π * I * ((a + m) / z9_b x) / z9_b x) =
      n54_d_T x a * n21_p x ^ (-2 * m) := by
  rw [n54_d_exp_shift hx, n54_d_T_eq hx]; ring

lemma n54_d_div_add (x a : ℂ) (m : ℤ) (k : ℂ) :
    (a + m) / z9_b x + k / z9_b x = (a + (m + k)) / z9_b x := by
  rw [← add_div]; ring_nf

/-! ### (i) -/

/-- **(i)** of Proposition C3 (v29): `𝒲(T) + Tp²·𝒲(p²T) − Tp³·𝒲(p⁴T) = 1`, for `|p| < 1`. -/
theorem n54_d_W_rec {p : ℂ} (hp : ‖p‖ < 1) (T : ℂ) :
    n21_W p T + T * p ^ 2 * n21_W p (p ^ 2 * T) - T * p ^ 3 * n21_W p (p ^ 4 * T) = 1 := by
  set f : ℕ → ℂ := fun k ↦ (-T) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k with hf
  have h0 := ((n21_summable_W hp T).1).hasSum
  have h1 := ((n21_summable_W hp (p ^ 2 * T)).1).hasSum.mul_left (-(T * p ^ 2))
  have h2 := ((n21_summable_W hp (p ^ 4 * T)).1).hasSum.mul_left (T * p ^ 3)
  have hs := (hasSum_nat_add_iff' 1).mpr h0
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, zero_add,
    qPochhammer_zero, mul_one] at hs
  have key : HasSum (fun k : ℕ ↦ f (k + 1)) (n21_W p T - 1) := hs
  have hsum := h1.add h2
  have e : (fun k : ℕ ↦ f (k + 1)) = fun k ↦
      -(T * p ^ 2) * ((-(p ^ 2 * T)) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k) +
        T * p ^ 3 * ((-(p ^ 4 * T)) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k) := by
    funext k
    simp only [hf]
    rw [qPochhammer_succ']
    have e1 : (p : ℂ) ^ ((k + 1) ^ 2 + (k + 1)) = p ^ (k ^ 2 + k) * p ^ (2 * k) * p ^ 2 := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e1, neg_pow (p ^ 2 * T), neg_pow (p ^ 4 * T), mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, show 4 * k = 2 * k + 2 * k by ring, pow_add]
    ring
  rw [e] at key
  have := key.unique hsum
  simp only [n21_W] at this ⊢
  linear_combination this

/-! ### (ii) -/

/-- **(ii)** of Proposition C3 (v29): `Iₘ₋₁ = T·p^{−2m}·(Iₘ + Iₘ₊₁/p)`. -/
theorem n54_d_C3_ii (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ)
    (m : ℤ) :
    n54_d_Im x δ a (m - 1) = n54_d_T x a * n21_p x ^ (-2 * m) *
      (n54_d_Im x δ a m + n54_d_Im x δ a (m + 1) / n21_p x) := by
  have hp := n21_p_ne x
  have h := (n21_B1 hx hδ hδ' ((a + ((m - 1 : ℤ) : ℂ)) / z9_b x)).1
  rw [n54_d_exp_shift hx, n54_d_div_add, n54_d_div_add] at h
  simp only [n54_d_Im]
  rw [h, n54_d_T_eq hx]
  have e1 : (((m - 1 : ℤ) : ℂ) + 1) = ((m : ℤ) : ℂ) := by push_cast; ring
  have e2 : (((m - 1 : ℤ) : ℂ) + 2) = ((m + 1 : ℤ) : ℂ) := by push_cast; ring
  rw [e1, e2]
  have e3 : n21_p x ^ (-2 * (m - 1)) = n21_p x ^ (-2 * m) * n21_p x ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hp]; congr 1; push_cast; ring
  rw [e3]
  field_simp

/-! ### (iii) -/

/-- **(iii)** of Proposition C3 (v29): `Kₘ + Kₘ₊₁ = −Iₘ`. -/
theorem n54_d_C3_iii (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ)
    (m : ℤ) :
    n54_d_K x δ a m + n54_d_K x δ a (m + 1) = -n54_d_Im x δ a m := by
  have hp := n21_p_ne x
  set p := n21_p x
  set T := n54_d_T x a
  have hW := n54_d_W_rec (n21_p_norm_lt hx) (T * p ^ (-2 * (m + 1)))
  have hii := n54_d_C3_ii hx hδ hδ' a m
  have e1 : p ^ 2 * (T * p ^ (-2 * (m + 1))) = T * p ^ (-2 * m) := by
    rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ hp]; congr 2; push_cast; ring
  have e2 : p ^ 4 * (T * p ^ (-2 * (m + 1))) = T * p ^ (-2 * (m - 1)) := by
    rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ hp]; congr 2; push_cast; ring
  have e3 : T * p ^ (-2 * (m + 1)) * p ^ 2 = T * p ^ (-2 * m) := by rw [← e1]; ring
  have e4 : T * p ^ (-2 * (m + 1)) * p ^ 3 = T * p ^ (1 - 2 * m) := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]; congr 2; push_cast; ring
  rw [e1, e2, e3, e4] at hW
  have e5 : p ^ (1 - 2 * (m + 1)) = p ^ (-2 * m) / p := by
    rw [eq_div_iff hp, ← zpow_add_one₀ hp]; congr 1; ring
  have e6 : p ^ (1 - 2 * m) = p ^ (-2 * m) * p := by
    rw [← zpow_add_one₀ hp]; congr 1; ring
  simp only [n54_d_K, show m + 1 - 1 = m by ring]
  rw [e5]
  rw [e6] at hW ⊢
  simp only [n54_d_w] at hW ⊢
  linear_combination (-n54_d_Im x δ a m) * hW -
    n21_W p (T * p ^ (-2 * m)) * hii

/-! ### (iv) -/

/-- **(iv)** of Proposition C3 (v29): `Kₘ = Σ_{j≥1} (−1)ʲ·Iₘ₋ⱼ`, absolutely convergent (the sum
written with `j + 1`, `j ≥ 0`). -/
theorem n54_d_C3_iv (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ)
    (m : ℤ) :
    Summable (fun j : ℕ ↦ ‖n54_d_Im x δ a (m - (j + 1 : ℕ))‖) ∧
    HasSum (fun j : ℕ ↦ (-1) ^ (j + 1) * n54_d_Im x δ a (m - (j + 1 : ℕ)))
      (n54_d_K x δ a m) := by
  have hp := n21_p_ne x
  set u := (a + m) / z9_b x
  have hu : ∀ j : ℕ, u - (j + 1 : ℂ) / z9_b x = (a + ((m - (j + 1 : ℕ) : ℤ) : ℂ)) / z9_b x :=
    fun j ↦ by simp only [u]; rw [← sub_div]; push_cast; ring
  have hs := (n21_thmA hx hδ hδ' u).1.1
  have hstrip := n21_B2_strip hx hδ hδ' u
  simp only [hu] at hs hstrip
  refine ⟨hs, ?_⟩
  have hsum : Summable (fun j : ℕ ↦ (-1) ^ (j + 1) *
      n21_I x δ ((a + ((m - (j + 1 : ℕ) : ℤ) : ℂ)) / z9_b x)) :=
    Summable.of_norm (hs.congr fun j ↦ by simp)
  unfold n54_d_Im
  convert hsum.hasSum using 1
  rw [hstrip, n54_d_t_shift hx]
  simp only [n54_d_K, n54_d_w, n54_d_Im, u]
  have e1 : (a + m) / z9_b x - 1 / z9_b x = (a + ((m - 1 : ℤ) : ℂ)) / z9_b x := by
    rw [← sub_div]; push_cast; ring
  have e2 : n21_p x ^ 2 * (n54_d_T x a * n21_p x ^ (-2 * m)) =
      n54_d_T x a * n21_p x ^ (-2 * (m - 1)) := by
    rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ hp]; congr 2; push_cast; ring
  have e3 : n21_p x ^ (1 - 2 * m) = n21_p x * n21_p x ^ (-2 * m) := by
    rw [← zpow_one_add₀ hp]; congr 1; ring
  rw [e1, e2, e3]
  ring

/-! ### (v) -/

/-- **(v)** of Proposition C3 (v29): `Jₘ + Jₘ₊₁ = Iₘ`, and Theorem Z of v18 reads
`F(z) = i·P·e^{−πia}·(J₀ + K₀)`, `z = e^{2πia}`. -/
theorem n54_d_C3_v (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    (∀ m : ℤ, n54_d_Jm x δ a m + n54_d_Jm x δ a (m + 1) = n54_d_Im x δ a m) ∧
    n21_F (qOf x) (cexp (2 * π * I * a)) =
      I * n21_P x * cexp (-(π * I * a)) * (n54_d_Jm x δ a 0 + n54_d_K x δ a 0) := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · have h := n21_J_add_J hx hδ hδ' ((a + m) / z9_b x)
    rw [n54_d_div_add] at h
    simp only [n54_d_Jm, n54_d_Im]
    rw [← h]
    push_cast
    rfl
  · rw [(n21_thmZ hx hδ hδ' a).2.2.1]
    simp only [n54_d_Jm, n54_d_K, n54_d_Im, n54_d_w, ← n54_d_T_eq hx]
    push_cast
    simp only [add_zero, zpow_zero, mul_one, zpow_one]
    rw [show a + -1 = a - 1 by ring,
      show n54_d_T x a * n21_p x ^ (2 : ℤ) = n21_p x ^ 2 * n54_d_T x a by
        rw [zpow_two]; ring]
    ring

/-- **Proposition C3** of v29 (the dual Casoratian). Fix `a ∈ ℂ`, `T = e^{πi(2a−1)/x}`, and for
`m ∈ ℤ` put `Iₘ = I((a+m)/b)`, `wₘ = 𝒲(T·p^{−2m})`, `Kₘ = −Iₘ₋₁·wₘ + T·p^{1−2m}·Iₘ·wₘ₋₁`,
`Jₘ = J((a+m)/b)`. Then (i) `𝒲(T) + Tp²·𝒲(p²T) − Tp³·𝒲(p⁴T) = 1`; (ii) `Iₘ₋₁ =
T·p^{−2m}·(Iₘ + Iₘ₊₁/p)`; (iii) `Kₘ + Kₘ₊₁ = −Iₘ`; (iv) `Kₘ = Σ_{j≥1} (−1)ʲ·Iₘ₋ⱼ`;
(v) `Jₘ + Jₘ₊₁ = Iₘ` and `F(z) = i·P·e^{−πia}·(J₀ + K₀)`.

Scope: `I`, `J` are `n21_I x δ`, `n21_J x δ`, the integrals over `e^{−iδ}ℝ` for any
`0 < δ < π/2 − arg b`; `𝒲`, `P`, `F` are `n21_W (n21_p x)`, `n21_P x`, `n21_F (qOf x)`; (i) is
stated for every `T ∈ ℂ` and every `|p| < 1`; the sum in (iv) is written with `j + 1`, `j ≥ 0`,
and converges absolutely. (iv) is proved from the strip form of (B2) of v12, not by iterating
(iii); (iii) is proved from (i) and (ii) as in the text.
[formalises: v29 Proposition C3] -/
theorem n54_d_propC3 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    (∀ T : ℂ, n21_W (n21_p x) T + T * n21_p x ^ 2 * n21_W (n21_p x) (n21_p x ^ 2 * T) -
      T * n21_p x ^ 3 * n21_W (n21_p x) (n21_p x ^ 4 * T) = 1) ∧
    (∀ m : ℤ, n54_d_Im x δ a (m - 1) = n54_d_T x a * n21_p x ^ (-2 * m) *
      (n54_d_Im x δ a m + n54_d_Im x δ a (m + 1) / n21_p x)) ∧
    (∀ m : ℤ, n54_d_K x δ a m + n54_d_K x δ a (m + 1) = -n54_d_Im x δ a m) ∧
    (∀ m : ℤ, Summable (fun j : ℕ ↦ ‖n54_d_Im x δ a (m - (j + 1 : ℕ))‖) ∧
      HasSum (fun j : ℕ ↦ (-1) ^ (j + 1) * n54_d_Im x δ a (m - (j + 1 : ℕ)))
        (n54_d_K x δ a m)) ∧
    ((∀ m : ℤ, n54_d_Jm x δ a m + n54_d_Jm x δ a (m + 1) = n54_d_Im x δ a m) ∧
      n21_F (qOf x) (cexp (2 * π * I * a)) =
        I * n21_P x * cexp (-(π * I * a)) * (n54_d_Jm x δ a 0 + n54_d_K x δ a 0)) :=
  ⟨n54_d_W_rec (n21_p_norm_lt hx), n54_d_C3_ii hx hδ hδ' a, n54_d_C3_iii hx hδ hδ' a,
    n54_d_C3_iv hx hδ hδ' a, n54_d_C3_v hx hδ hδ' a⟩

end MockTheta.N54
