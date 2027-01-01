module

public import MockTheta.N68BGrow
public import MockTheta.N68ERat
public import MockTheta.N63GCor2
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1): the coefficients `c_k^{int}(W; r)` do not depend on the order `N`

`c_k^{int}(W; r) = n68_cint r N (Log W) k` is Lemma P337's `c_k` at the order-`N` truncations
(the amplitude to order `N`, the Taylor polynomials to order `2N + 1`); the text uses it without
an index `N`.

* `n68_c_curve`: on the curve `W = n46_W a`, `0 < a < 1`, the coefficients for two orders `N`,
  `N′ > k` agree, for every `0 ≤ κ ≤ 1`: both are the coefficients of the asymptotic expansion of
  the growing integral `I(κb + (a − 1)/b)` (`n68_b_grow`), which are unique
  (`QSeries.Analytic.apu_coeff_eq`);
* `n68_c_ext`: two functions with uniform rational representations (`N68ERat`) that agree on the
  infinite curve agree on the whole domain `W ∉ (−∞, 0]`, `W ≠ −½`;
* `n68_c_indep`: `c_k^{int}(W; 0)` and `c_k^{int}(W; 1)` (`n63_g_cint`, `n63_g_cint1`) are the
  same for all orders `N > k`, for every `W ∉ (−∞, 0]` with `W ≠ −½`.
-/

@[expose] public section

open Complex Set Filter Topology Polynomial QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N51 MockTheta.N63

lemma n68_c_W_eq {a : ℝ} : n46_W a ^ 2 + n46_W a = cexp (-(2 * π * I * a)) := by
  rw [n46_W_eq]; congr 1; ring

lemma n68_c_M_ne {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ} (hx : 0 < x) :
    n63_g_Mgrow a (n46_W a) x ≠ 0 := by
  have hpi := Real.pi_pos
  have hWi := n46_W_im_pos ha0 ha1
  have h1W : 1 + n46_W a ≠ 0 := n51_gW_one_ne hWi
  have h2W := n46_one_add_two_W_ne a
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_ne hxr
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  unfold n63_g_Mgrow
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (neg_ne_zero.2 I_ne_zero)) ?_)
    (Complex.exp_ne_zero _)
  · exact one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpc) hb)
  · rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    refine (div_ne_zero ?_ (div_ne_zero (neg_ne_zero.2 h2W) h1W)) h.1
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpc)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpc) I_ne_zero) hxc)

/-- **Uniqueness on the curve**: for `0 < a < 1`, `0 ≤ κ ≤ 1`, `W = n46_W a` and orders
`N, N′ > k`, `n68_cint κ N (Log W) k = n68_cint κ N′ (Log W) k`. -/
theorem n68_c_curve {a κ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {N N' k : ℕ} (hk : k < N) (hk' : k < N') :
    n68_cint κ N (Complex.log (n46_W a)) k = n68_cint κ N' (Complex.log (n46_W a)) k := by
  have hpi := Real.pi_pos
  have hWi := n46_W_im_pos ha0 ha1
  set W := n46_W a
  have hδ : (0 : ℝ) < π / 4 := by positivity
  have hδ2 : π / 4 < π / 2 := by linarith
  obtain ⟨C, x₁, hx₁, h⟩ := n68_b_grow ha0 ha1 n68_c_W_eq hWi hκ0 hκ1 hδ hδ2 (by omega : 1 ≤ N)
  obtain ⟨C', x₁', hx₁', h'⟩ :=
    n68_b_grow ha0 ha1 n68_c_W_eq hWi hκ0 hκ1 hδ hδ2 (by omega : 1 ≤ N')
  set g0 : ℂ := cexp (κ * Complex.log W)
  have hg0 : g0 ≠ 0 := Complex.exp_ne_zero _
  set n := min N N'
  set F : ℝ → ℂ := fun x ↦ n29_FI (π / 4) x ((a - 1 + κ * x) / z9_b x) /
    (g0 * n63_g_Mgrow a W x) with hF
  have key : ∀ (L : ℕ) (CL : ℝ), n ≤ L → ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖n29_FI (π / 4) x ((a - 1 + κ * x) / z9_b x) - g0 * n63_g_Mgrow a W x *
        ∑ k ∈ Finset.range L, n68_cint κ L (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        CL * x ^ L * ‖n63_g_Mgrow a W x‖ →
      ‖F x - ∑ k ∈ Finset.range L, n68_cint κ L (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        (|CL| / ‖g0‖) * x ^ n := by
    intro L CL hL x hx hx1 hb
    have hM := n68_c_M_ne ha0 ha1 hx
    have hgM : g0 * n63_g_Mgrow a W x ≠ 0 := mul_ne_zero hg0 hM
    have e : F x - ∑ k ∈ Finset.range L, n68_cint κ L (Complex.log W) k * (-2 * π * I * x) ^ k
        = (n29_FI (π / 4) x ((a - 1 + κ * x) / z9_b x) - g0 * n63_g_Mgrow a W x *
          ∑ k ∈ Finset.range L, n68_cint κ L (Complex.log W) k * (-2 * π * I * x) ^ k) /
          (g0 * n63_g_Mgrow a W x) := by
      simp only [hF]; rw [sub_div, mul_div_cancel_left₀ _ hgM]
    rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
    have hxn : x ^ L ≤ x ^ n := pow_le_pow_of_le_one hx.le hx1 hL
    have hg0p : 0 < ‖g0‖ := norm_pos_iff.2 hg0
    calc _ ≤ CL * x ^ L * ‖n63_g_Mgrow a W x‖ := hb
      _ ≤ |CL| * x ^ n * ‖n63_g_Mgrow a W x‖ := by
          have hCx : CL * x ^ L ≤ |CL| * x ^ n :=
            (mul_le_mul_of_nonneg_right (le_abs_self CL) (by positivity)).trans
              (mul_le_mul_of_nonneg_left hxn (abs_nonneg _))
          exact mul_le_mul_of_nonneg_right hCx (norm_nonneg _)
      _ = |CL| / ‖g0‖ * x ^ n * (‖g0‖ * ‖n63_g_Mgrow a W x‖) := by field_simp
  have hu : (-2 * π * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) I_ne_zero
    exact_mod_cast hpi.ne'
  exact apu_coeff_eq (F := F) (min_le_left _ _) (min_le_right _ _) hu
    (lt_min hx₁ one_pos) (lt_min hx₁' one_pos)
    (fun x hx hxx ↦ key N C (min_le_left _ _) x hx (hxx.trans (min_le_right _ _))
      (h x hx (hxx.trans (min_le_left _ _))))
    (fun x hx hxx ↦ key N' C' (min_le_right _ _) x hx (hxx.trans (min_le_right _ _))
      (h' x hx (hxx.trans (min_le_left _ _)))) k (lt_min hk hk')

/-- `a ↦ n46_W a` is injective on `(0, 1)`. -/
lemma n68_c_W_inj : InjOn n46_W (Ioo 0 1) := by
  intro a ha a' ha' h
  have e1 := n46_W_eq a
  have e2 := n46_W_eq a'
  rw [h, e2] at e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
  have hpi := Real.pi_pos
  have him := congrArg Complex.im hn
  simp at him
  have hn' : (n : ℝ) = a - a' := by
    have : 2 * π * ((n : ℝ) - (a - a')) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have h1 : (n : ℝ) < 1 := by rw [hn']; linarith [ha.2, ha'.1]
  have h2 : (-1 : ℝ) < n := by rw [hn']; linarith [ha.1, ha'.2]
  have : n = 0 := by
    have := (Int.cast_lt (R := ℝ)).1 (show (n : ℝ) < ((1 : ℤ) : ℝ) by simpa using h1)
    have := (Int.cast_lt (R := ℝ)).1 (show ((-1 : ℤ) : ℝ) < n by simpa using h2)
    omega
  rw [this] at hn'; simp at hn'; linarith

/-- **Extension from the curve**: two functions with uniform rational representations that agree
at every `n46_W a`, `0 < a < 1`, agree for all `W ∉ (−∞, 0]`, `W ≠ −½`. -/
theorem n68_c_ext {F G : ℂ → ℂ} {p q : ℚ[X]} {n m : ℕ}
    (hF : ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) → 1 + 2 * W ≠ 0 →
      F W * ((1 + W) ^ n * (1 + 2 * W) ^ n) = aeval W p)
    (hG : ∀ W : ℂ, (0 < W.re ∨ W.im ≠ 0) → 1 + 2 * W ≠ 0 →
      G W * ((1 + W) ^ m * (1 + 2 * W) ^ m) = aeval W q)
    (hc : ∀ a : ℝ, 0 < a → a < 1 → F (n46_W a) = G (n46_W a)) {W : ℂ}
    (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 1 + 2 * W ≠ 0) : F W = G W := by
  set D : ℕ → ℚ[X] := fun n ↦ (1 + X) ^ n * (1 + 2 * X) ^ n
  have hD : ∀ (n : ℕ) (V : ℂ), aeval V (D n) = (1 + V) ^ n * (1 + 2 * V) ^ n := fun n V ↦ by
    simp only [D, map_mul, map_pow, map_add, map_one, aeval_X, map_ofNat]
  set R : ℚ[X] := p * D m - q * D n
  have hR : ∀ V : ℂ, (0 < V.re ∨ V.im ≠ 0) → 1 + 2 * V ≠ 0 →
      aeval V R = (F V - G V) * ((1 + V) ^ n * (1 + 2 * V) ^ n) *
        ((1 + V) ^ m * (1 + 2 * V) ^ m) := fun V h0 h2 ↦ by
    simp only [R, map_sub, map_mul, hD, ← hF V h0 h2, ← hG V h0 h2]; ring
  have hR0 : R.map (algebraMap ℚ ℂ) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := n46_W '' Ioo 0 1) ?_
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image n68_c_W_inj)
    rintro _ ⟨a, ⟨ha0, ha1⟩, rfl⟩
    obtain ⟨h0, h2⟩ := n63_g_W_conds ha0 ha1
    have h2' : 1 + 2 * n46_W a ≠ 0 := n46_one_add_two_W_ne a
    change IsRoot _ _
    rw [IsRoot, eval_map_algebraMap, hR _ h0 h2', hc a ha0 ha1, sub_self]; ring
  have hR1 : aeval W R = 0 := by
    rw [aeval_def, ← eval_map, hR0, eval_zero]
  rw [hR W hW0 hW2] at hR1
  have h1W : 1 + W ≠ 0 := n68_e_one_add_ne hW0
  have hn0 : (1 + W) ^ n * (1 + 2 * W) ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h1W) (pow_ne_zero _ hW2)
  have hm0 : (1 + W) ^ m * (1 + 2 * W) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h1W) (pow_ne_zero _ hW2)
  exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hR1).resolve_right hm0)).resolve_right hn0)

/-- **`c_k^{int}(W; r)` does not depend on `N`**: for `r = 0, 1`, orders `N, N′ > k` and every
`W ∉ (−∞, 0]` with `W ≠ −½`, the order-`N` and order-`N′` coefficients agree. -/
theorem n68_c_indep {N N' k : ℕ} (hk : k < N) (hk' : k < N') {W : ℂ}
    (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 1 + 2 * W ≠ 0) :
    n63_g_cint N (Complex.log W) k = n63_g_cint N' (Complex.log W) k ∧
      n63_g_cint1 N (Complex.log W) k = n63_g_cint1 N' (Complex.log W) k := by
  constructor
  · obtain ⟨p, n, hp⟩ := n68_e_cint_rat N k
    obtain ⟨q, m, hq⟩ := n68_e_cint_rat N' k
    refine n68_c_ext (F := fun W ↦ n63_g_cint N (Complex.log W) k)
      (G := fun W ↦ n63_g_cint N' (Complex.log W) k) hp hq (fun a ha0 ha1 ↦ ?_) hW0 hW2
    have := n68_c_curve ha0 ha1 le_rfl zero_le_one hk hk' (κ := 0)
    simpa [n68_cint_zero] using this
  · obtain ⟨p, n, hp⟩ := n68_e_cint1_rat N k
    obtain ⟨q, m, hq⟩ := n68_e_cint1_rat N' k
    refine n68_c_ext (F := fun W ↦ n63_g_cint1 N (Complex.log W) k)
      (G := fun W ↦ n63_g_cint1 N' (Complex.log W) k) hp hq (fun a ha0 ha1 ↦ ?_) hW0 hW2
    have := n68_c_curve ha0 ha1 zero_le_one le_rfl hk hk' (κ := 1)
    simpa [n68_cint_one] using this

end MockTheta.N68
