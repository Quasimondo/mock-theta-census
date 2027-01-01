module

public import MockTheta.N77R13Ratio
public import MockTheta.N77R13Saddle
public import MockTheta.N77R11CDefs
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-!
# v281 Lemma P391: the constant of the main term

At an odd cusp, with the amplitude `G_r(W) = exp(Λ_r(W) − (r + n + 3/2)W/(2k))` (`n77_r14_G`)
at the saddle `w* = 2 log φ` and `amp = 2^{1/2}5^{−1/4}k^{−1/2}` (`n77_r14_amp`):

  `Σ_{r<k} ζ^{c_r}·amp·G_r(w*) = A₀(h, k)·B_{h,k}(n)`   (`n77_r14_const`).

Here `e^{−w*/k} = u₀ = φ^{−2/k}`, the logarithms in `Λ_r` combine into the principal powers of
`A₀` (all factors have positive real part), and the remaining half-sum is real (conjugation
`η^b ↦ η^{k−b}`) with exponential `∏_{b<k}(1 − η^bu₀)(1 − u₀)/∏_{b<k}(1 − η^b) = φ^{−1}/k`.
-/

open Complex Finset QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real ComplexConjugate

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- The amplitude `G_r(W) = exp(Λ_r(W) − (r + n + 3/2)W/(2k))`. -/
def n77_r14_G (h : ℤ) (k n r : ℕ) (W : ℂ) : ℂ :=
  cexp (n77_r13_Lam h k r W - ((r : ℂ) + n + 3 / 2) * W / (2 * k))

/-- `amp = 2^{1/2}5^{−1/4}k^{−1/2}`. -/
def n77_r14_amp (k : ℕ) : ℝ := √2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ))

lemma n77_r14_re_lt_one {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : z.re < 1 := by
  have hle := (re_le_norm z).trans hz.le
  refine lt_of_le_of_ne hle fun he ↦ h1 ?_
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  have h3 : z.im = 0 := by rw [he] at h2; nlinarith
  exact Complex.ext he h3

lemma n77_r14_ne_zero_of_re {a : ℂ} (ha : 0 < a.re) : a ≠ 0 := fun h ↦ by
  rw [h, zero_re] at ha; exact lt_irrefl _ ha

/-- `log(a/b) = log a − log b` for `Re a, Re b > 0`. -/
lemma n77_r14_log_div {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have e : a / b = cexp (Complex.log a - Complex.log b) := by
    rw [Complex.exp_sub, Complex.exp_log (n77_r14_ne_zero_of_re ha),
      Complex.exp_log (n77_r14_ne_zero_of_re hb)]
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  rw [abs_lt] at h1 h2
  have hp := Real.pi_pos
  rw [e, Complex.log_exp] <;> rw [sub_im, log_im, log_im] <;> linarith

/-- `e^{−w*/k} = u₀`. -/
lemma n77_r14_x_ws (k : ℕ) : cexp (-((n77_r13_ws : ℂ) / k)) = ((n77_r10_u0 k : ℝ) : ℂ) := by
  rw [n77_r10_u0, Real.rpow_def_of_pos Real.goldenRatio_pos, ofReal_exp]
  congr 1; rw [n77_r13_ws]; push_cast; ring

lemma n77_r14_u0_pos (k : ℕ) : 0 < n77_r10_u0 k := Real.rpow_pos_of_pos Real.goldenRatio_pos _

lemma n77_r14_u0_lt {k : ℕ} (hk : k ≠ 0) : n77_r10_u0 k < 1 := by
  rw [n77_r11_u0]
  have h0 := n77_r11_x_pos k
  have h1 := n77_r11_x_lt k hk
  nlinarith

lemma n77_r14_u0_pow {k : ℕ} (hk : k ≠ 0) : n77_r10_u0 k ^ k = Real.goldenRatio⁻¹ ^ 2 := by
  rw [n77_r11_u0, ← pow_mul, mul_comm, pow_mul, n77_r11_x_pow k hk]

/-- `Re(1 − u₀η^b) > 0`. -/
lemma n77_r14_re_fac {h : ℤ} {k : ℕ} (hk : k ≠ 0) (b : ℕ) :
    0 < (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ b).re := by
  have hn : ‖n77_r12_eta h k ^ b‖ = 1 := by rw [norm_pow, n77_r12_norm_eta, one_pow]
  have h1 := (re_le_norm (n77_r12_eta h k ^ b)).trans hn.le
  have hu := n77_r14_u0_lt hk
  have hu0 := n77_r14_u0_pos k
  rw [sub_re, one_re, re_ofReal_mul]
  nlinarith

/-- `Re(1 − η^b) > 0` for `k ∤ b`. -/
lemma n77_r14_re_fac1 {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {b : ℕ}
    (hb0 : 0 < b) (hbk : b < k) : 0 < (1 - n77_r12_eta h k ^ b).re := by
  have hn : ‖n77_r12_eta h k ^ b‖ = 1 := by rw [norm_pow, n77_r12_norm_eta, one_pow]
  have hne := (n77_r12_eta_prim hk hc).pow_ne_one_of_pos_of_lt hb0.ne' hbk
  have := n77_r14_re_lt_one hn hne
  rw [sub_re, one_re]; linarith

/-- `conj(η^m) = η^{k−m}` for `m ≤ k`. -/
lemma n77_r14_conj_eta {h : ℤ} {k : ℕ} (hk : k ≠ 0) {m : ℕ} (hm : m ≤ k) :
    conj (n77_r12_eta h k ^ m) = n77_r12_eta h k ^ (k - m) := by
  have hn : ‖n77_r12_eta h k ^ m‖ = 1 := by rw [norm_pow, n77_r12_norm_eta, one_pow]
  have hns : normSq (n77_r12_eta h k ^ m) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  have hinv : (n77_r12_eta h k ^ m)⁻¹ = conj (n77_r12_eta h k ^ m) := by
    rw [Complex.inv_def, hns]; simp
  have hprod : n77_r12_eta h k ^ m * n77_r12_eta h k ^ (k - m) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hm, n77_r12_eta_pow_k hk]
  rw [← hinv]
  exact inv_eq_of_mul_eq_one_right hprod

/-- `∏_{j<k}(1 − u η^{j+1}) = 1 − u^k`. -/
lemma n77_r14_prod_fac {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) (u : ℂ) :
    ∏ j ∈ range k, (1 - u * n77_r12_eta h k ^ (j + 1)) = 1 - u ^ k := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hp := n77_r12_eta_prim hk hc
  have hpoly := X_pow_sub_C_eq_prod hp (Nat.pos_of_ne_zero hk0) (α := u) rfl
  have ev := congrArg (Polynomial.eval 1) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_pow] at ev
  rw [ev]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hm, prod_range_succ, prod_range_succ' _ m, ← hm, n77_r12_eta_pow_k hk0, pow_zero]
  congr 1
  · exact prod_congr rfl fun j _ ↦ by ring
  · ring

/-- `Σ_{j<k−1} f(j)` is real if `conj f(j) = f(k − 2 − j)`. -/
lemma n77_r14_sum_real {k : ℕ} (f : ℕ → ℂ)
    (hf : ∀ j < k - 1, conj (f j) = f (k - 1 - 1 - j)) :
    (∑ j ∈ range (k - 1), f j).im = 0 := by
  have e : conj (∑ j ∈ range (k - 1), f j) = ∑ j ∈ range (k - 1), f j := by
    rw [map_sum, ← sum_range_reflect f (k - 1)]
    exact sum_congr rfl fun j hj ↦ hf j (mem_range.1 hj)
  have := congrArg Complex.im e
  rw [conj_im] at this; linarith

lemma n77_r14_arg_ne_pi {z : ℂ} (hz : 0 < z.re) : z.arg ≠ π := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  intro he; rw [he, abs_of_pos Real.pi_pos] at h; linarith [Real.pi_pos]

/-- **The constant of the main term**: `Σ_{r<k} ζ^{c_r}·amp·G_r(w*) = A₀(h, k)B_{h,k}(n)`. -/
theorem n77_r14_const {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) (n : ℕ) :
    ∑ r ∈ range k, qOf ((h : ℂ) / k) ^ n77_r12_c n r *
        ((n77_r14_amp k : ℂ) * n77_r14_G h k n r (n77_r13_ws : ℂ)) =
      n77_r10_A0 h k * n77_r10_B h k n := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : 0 < k := Nat.pos_of_ne_zero hk0
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hu0 : 0 < n77_r10_u0 k := n77_r14_u0_pos k
  have hu1 : n77_r10_u0 k < 1 := n77_r14_u0_lt hk0
  have hζη : ∀ b : ℕ, qOf ((h : ℂ) / k) ^ (2 * b) = n77_r12_eta h k ^ b := fun b ↦ by
    rw [n77_r12_eta, ← pow_mul]
  have hfa : ∀ j : ℕ, 1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ j ≠ 0 :=
    fun j ↦ n77_r14_ne_zero_of_re (n77_r14_re_fac hk0 j)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun j ↦
      Complex.log (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (j + 1)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun j ↦ Complex.log (1 - n77_r12_eta h k ^ (j + 1)) :=
    ⟨_, rfl⟩
  have hexpa : ∀ j, cexp (a j) = 1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (j + 1) :=
    fun j ↦ by rw [ha]; exact Complex.exp_log (hfa _)
  have hexpb : ∀ j < k - 1, cexp (b j) = 1 - n77_r12_eta h k ^ (j + 1) := fun j hj ↦ by
    rw [hb]; exact Complex.exp_log (n77_r14_ne_zero_of_re (n77_r14_re_fac1 hk hc (by omega)
      (by omega)))
  -- `Λ_r(w*)` in terms of `a`, `b`
  have hLam : ∀ r : ℕ, n77_r13_Lam h k r (n77_r13_ws : ℂ) =
      ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) * a j -
        ∑ j ∈ range (k - 1), (1 / 2 - n77_r12_cw k j) * b j - ∑ i ∈ range r, a i := by
    intro r
    rw [n77_r13_Lam, n77_r14_x_ws, ha, hb]
  -- the split `P − S/2`
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = ∑ j ∈ range (k - 1), (1 - n77_r12_cw k j) * (a j - b j) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ j ∈ range (k - 1), (a j - b j) + a (k - 1) := ⟨_, rfl⟩
  have hcw : n77_r12_cw k (k - 1) = 1 := by
    rw [n77_r12_cw, Nat.sub_add_cancel hk1, div_self hkr.ne']; simp
  have hsplit : ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) * a j -
      ∑ j ∈ range (k - 1), (1 / 2 - n77_r12_cw k j) * b j = P - S / 2 := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm' : k - 1 = m := by omega
    rw [hm'] at hcw ⊢
    rw [hP, hS, hm', show range k = range (m + 1) by rw [hm], sum_range_succ, hcw]
    have e1 : ∑ j ∈ range m, (1 - n77_r12_cw k j) * (a j - b j) =
        ∑ j ∈ range m, (1 / 2 - n77_r12_cw k j) * a j -
          ∑ j ∈ range m, (1 / 2 - n77_r12_cw k j) * b j + (∑ j ∈ range m, (a j - b j)) / 2 := by
      rw [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e1]; ring
  -- `S` is real
  have hSim : S.im = 0 := by
    have hconj : ∀ j < k - 1, conj (a j - b j) = a (k - 1 - 1 - j) - b (k - 1 - 1 - j) := by
      intro j hj
      have e : k - 1 - 1 - j + 1 = k - (j + 1) := by omega
      have hjk : j + 1 ≤ k := by omega
      rw [ha, hb]; simp only
      rw [e, map_sub, ← Complex.log_conj _ (n77_r14_arg_ne_pi (n77_r14_re_fac hk0 _)),
        ← Complex.log_conj _ (n77_r14_arg_ne_pi (n77_r14_re_fac1 hk hc (b := j + 1) (by omega)
          (by omega))), map_sub, map_sub, map_one, map_mul, conj_ofReal,
        n77_r14_conj_eta hk0 hjk]
    have h1 : (∑ j ∈ range (k - 1), (a j - b j)).im = 0 := n77_r14_sum_real _ hconj
    have h2 : (a (k - 1)).im = 0 := by
      rw [ha]; simp only
      rw [Nat.sub_add_cancel hk1, n77_r12_eta_pow_k hk0, mul_one, ← ofReal_one, ← ofReal_sub,
        ← Complex.ofReal_log (by linarith), ofReal_im]
    rw [hS, add_im, h1, h2, add_zero]
  -- `e^S = φ^{−1}/k`
  have hSexp : cexp S = ((Real.goldenRatio⁻¹ / k : ℝ) : ℂ) := by
    have hp : IsPrimitiveRoot (n77_r12_eta h k) (k - 1 + 1) := by
      rw [Nat.sub_add_cancel hk1]; exact n77_r12_eta_prim hk hc
    have hprod1 : ∏ j ∈ range (k - 1), (1 - n77_r12_eta h k ^ (j + 1)) = k := by
      rw [hp.prod_one_sub_pow_eq_order]; exact_mod_cast Nat.sub_add_cancel hk1
    have hprod2 : (∏ j ∈ range (k - 1),
        (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (j + 1))) *
        (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (k - 1 + 1)) =
          1 - ((n77_r10_u0 k : ℝ) : ℂ) ^ k := by
      rw [← prod_range_succ (fun j ↦ 1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (j + 1)),
        Nat.sub_add_cancel hk1]
      exact n77_r14_prod_fac hk hc _
    have e1 : ∏ j ∈ range (k - 1), cexp (a j - b j) =
        (∏ j ∈ range (k - 1), (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (j + 1))) /
          ∏ j ∈ range (k - 1), (1 - n77_r12_eta h k ^ (j + 1)) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun j hj ↦ ?_
      rw [Complex.exp_sub, hexpa, hexpb j (mem_range.1 hj)]
    have huk : (1 : ℂ) - ((n77_r10_u0 k : ℝ) : ℂ) ^ k = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
      have e := congrArg (fun x : ℝ ↦ (x : ℂ)) n77_r13_gold_inv_sq
      rw [← ofReal_pow, n77_r14_u0_pow hk0]; push_cast at e ⊢; exact e
    rw [hS, Complex.exp_add, Complex.exp_sum, e1, hexpa, hprod1, div_mul_eq_mul_div, hprod2, huk]
    push_cast; ring
  have hSre : S = ((-Real.log Real.goldenRatio - Real.log k : ℝ) : ℂ) := by
    have h1 : Real.exp S.re = Real.goldenRatio⁻¹ / k := by
      have := congrArg Complex.re hSexp
      rwa [Complex.exp_re, hSim, Real.cos_zero, mul_one, ofReal_re] at this
    have h2 : S.re = -Real.log Real.goldenRatio - Real.log k := by
      rw [← Real.log_exp S.re, h1, Real.log_div (inv_pos.2 hφ0).ne' hkr.ne', Real.log_inv]
    exact Complex.ext (by rw [h2, ofReal_re]) (by rw [hSim, ofReal_im])
  -- `e^P` is the product in `A₀`
  have hPexp : cexp P = ∏ b ∈ Ico 1 k, ((1 - qOf ((h : ℂ) / k) ^ (2 * b) * n77_r10_u0 k) /
      (1 - qOf ((h : ℂ) / k) ^ (2 * b))) ^ (((1 - b / k : ℝ)) : ℂ) := by
    rw [hP, Complex.exp_sum, prod_Ico_eq_prod_range]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    have hnum := n77_r14_re_fac (h := h) hk0 (j + 1)
    have hden := n77_r14_re_fac1 hk hc (b := j + 1) (by omega) (by omega)
    rw [hζη, add_comm 1 j, mul_comm (n77_r12_eta h k ^ (j + 1)),
      Complex.cpow_def_of_ne_zero (div_ne_zero (n77_r14_ne_zero_of_re hnum)
        (n77_r14_ne_zero_of_re hden)), n77_r14_log_div hnum hden, ha, hb, mul_comm]
    congr 1
    simp only [n77_r12_cw]; push_cast; ring
  -- the amplitude at the saddle
  have hG : ∀ r : ℕ, n77_r14_G h k n r (n77_r13_ws : ℂ) = cexp P *
      ((Real.exp ((Real.log Real.goldenRatio + Real.log k) / 2 -
        ((r : ℝ) + n + 3 / 2) * Real.log Real.goldenRatio / k) : ℝ) : ℂ) /
        ∏ i ∈ range r, (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (i + 1)) := by
    intro r
    have hprod : ∏ i ∈ range r, (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (i + 1)) =
        cexp (∑ i ∈ range r, a i) := by
      rw [Complex.exp_sum]; exact prod_congr rfl fun i _ ↦ (hexpa i).symm
    rw [n77_r14_G, hLam, hsplit, hSre, hprod, ofReal_exp, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    rw [n77_r13_ws]; push_cast; ring
  have hden : ∀ r : ℕ, ∏ b ∈ Ico 1 (r + 1), (1 - qOf ((h : ℂ) / k) ^ (2 * b) * n77_r10_u0 k) =
      ∏ i ∈ range r, (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (i + 1)) := by
    intro r
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact prod_congr rfl fun i _ ↦ by rw [hζη, add_comm 1 i, mul_comm]
  rw [n77_r10_A0, n77_r10_B, mul_sum, mul_sum, ← hPexp]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [hG r, hden r]
  have hreal : n77_r14_amp k * Real.exp ((Real.log Real.goldenRatio + Real.log k) / 2 -
      ((r : ℝ) + n + 3 / 2) * Real.log Real.goldenRatio / k) =
      √2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.goldenRatio ^ ((1 / 2 : ℝ) - 1 / (2 * k)) *
        Real.goldenRatio ^ (-((n + 1 : ℝ) / k)) * Real.goldenRatio ^ (-((r : ℝ) / k)) := by
    rw [n77_r14_amp, Real.rpow_def_of_pos hkr, Real.rpow_def_of_pos hφ0,
      Real.rpow_def_of_pos hφ0, Real.rpow_def_of_pos hφ0]
    have key : Real.exp (Real.log k * -(1 / 2)) * Real.exp ((Real.log Real.goldenRatio +
        Real.log k) / 2 - ((r : ℝ) + n + 3 / 2) * Real.log Real.goldenRatio / k) =
        Real.exp (Real.log Real.goldenRatio * ((1 / 2 : ℝ) - 1 / (2 * k))) *
          Real.exp (Real.log Real.goldenRatio * -((n + 1 : ℝ) / k)) *
          Real.exp (Real.log Real.goldenRatio * -((r : ℝ) / k)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp; ring
    linear_combination (√2 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * key
  set D := ∏ i ∈ range r, (1 - ((n77_r10_u0 k : ℝ) : ℂ) * n77_r12_eta h k ^ (i + 1))
  have e := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  simp only [ofReal_mul] at e ⊢
  simp only [n77_r12_c] at *
  linear_combination (qOf ((h : ℂ) / k) ^ ((r + 1).choose 2 + r * (n + 1)) * cexp P / D) * e

end MockTheta.N77
