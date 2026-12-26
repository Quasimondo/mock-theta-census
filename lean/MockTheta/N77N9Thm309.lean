module

public import MockTheta.N77N9Lam
public import MockTheta.N77C9M72
import Mathlib.Tactic

/-!
# v277 Lemma P379, Theorem 309: Cohen's `σ` at `e(−1/N)`, `N` even, to every order

At `ζ = e(−1/N)`, `τ = 2πi/N`, `N = 2M`, `E = ζ^{−1/24} = e(1/(24N))`:

    σ(ζ) + √2·N·e(−N/48)·E − σ̂_J(τ) = 2(Σ_{m<M−K}(−1)^m(ζ; ζ)_m − ½σ̂_J(τ))
                                      + 2(−1)^M(ζ; ζ)_{M−1}(E·Λ(N) − Σ_{k<K} a_k(ζ))

(`n77_n9_sigma_split`, from Lemma P378 (b), (c), (d) and Corollary 54 (b) of v193), so Lemma P379
gives `|σ(ζ) + √2N e(−N/48 + 1/(24N)) − σ̂_J(τ)| ≤ C_J N^{−J}` (`n77_n9_thm309`), and with
`J = 1`, `σ̂_1 = 2`: `σ(ζ) = −√2N e(−N/48) + 2 − (√2πi/12)e(−N/48) + O(1/N)`.
-/

@[expose] public section

open Filter Topology Finset Complex Metric QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N55 MockTheta.N75 MockTheta.RK

/-- **v277 Lemma P379**. At `ζ = e(−1/N)`, `τ = 2πi/N`, `N = 2M`, `K = ⌈M/2⌉`, for every `J`
there is `C_J` with: (a) `|Σ_{m<M−K}(−1)^m(ζ; ζ)_m − ½σ̂_J(τ)| ≤ C_J N^{−J}`;
(b) `|Σ_{k<K} a_k(ζ) − Ψ̂_J(τ)| ≤ C_J N^{−J}`; (c) `Ψ̂(τ) = e^{τ/24}Σ_m(2/π)(2m − 1)!!L_{2m+1}
(3τ/(4π²))^m` in `ℂ[[τ]]`, and `|ζ^{−1/24}Λ(N) − Ψ̂_J(τ)| ≤ C_J N^{−J}`. The series:
`σ̂ = Σ_j s_jτ^j`, `s_j = 2Σ_{m≤j}(−1)^m[τ^j]g_m`, `g_m(τ) = Π_{l≤m}(1 − e^{−lτ})` with
`[τ^j]g_m = 0` for `j < m`; `Ψ̂ = Σ_j ψ_jτ^j`, `ψ_j = Σ_k[τ^j]a_k(e^{−τ})` absolutely convergent.

Scope: `σ̂_J = n77_n9_sigHat J`, `Ψ̂_J = n77_n9_psiHat J`, coefficients `n77_n9_sc`, `n77_n9_pc`
through Taylor coefficients at `0`; the identity in (c) is stated coefficientwise,
`ψ_j = Σ_{i≤j}(1/24)^i/i!·λ_{j−i}` with `λ_m = n77_n9_lam m`, `L_{2m+1} = n75_r_Lc m` (`L₁` the
limit of the partial sums); `Λ = n75_Lam`, `ζ^{−1/24} = e(1/(24N))`; the estimate for `Λ` holds
for every `N ≥ 1` (also odd). (c) uses Theorems 202, 203 of v193 (formalised).
[formalises: v277 Lemma P379] -/
theorem n77_n9_P379 :
    (∀ J : ℕ, ∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖∑ m ∈ range (M / 2), (-1) ^ m *
          (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m -
        n77_n9_sigHat J (2 * π * I / (2 * M)) / 2‖ ≤ C / ((2 * M : ℕ) : ℝ) ^ J) ∧
    (∀ J : ℕ, ∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖∑ k ∈ range ((M + 1) / 2), n55d_am (cexp (-(2 * π * I) / (2 * M))) k -
        n77_n9_psiHat J (2 * π * I / (2 * M))‖ ≤ C / ((2 * M : ℕ) : ℝ) ^ J) ∧
    ((∀ j : ℕ, n77_n9_pc j =
        ∑ i ∈ range (j + 1), (1 / 24 : ℂ) ^ i / (i ! : ℂ) * n77_n9_lam (j - i)) ∧
      ∀ J : ℕ, ∃ C : ℝ, ∀ N : ℕ, 0 < N →
        ‖cexp (2 * π * I / (24 * N)) * n75_Lam N - n77_n9_psiHat J (2 * π * I / N)‖ ≤
          C / (N : ℝ) ^ J) ∧
    (∀ m j : ℕ, j < m → taylorCoeff (n77_n9_g m) j = 0) ∧
    (∀ j : ℕ, Summable fun k ↦ taylorCoeff (n77_n9_h k) j) :=
  ⟨n77_n9_P379a, n77_n9_P379b, ⟨n77_n9_pc_eq, n77_n9_lam_psiHat⟩,
    fun _ _ h ↦ n77_n9_g_coeff h, n77_n9_pc_summable⟩

/-! ### Theorem 309 -/

/-- The phase: `(−1)^M e((M − 1)/8)·w·e^{iπN/3} = e(−N/48)`. -/
lemma n77_n9_phase (M : ℕ) :
    (-1) ^ M * cexp (2 * π * I * (((M : ℂ) - 1) / 8)) *
        (cexp (π * I / 4) * cexp (π * I * (2 * M : ℕ) / 3)) =
      cexp (-(2 * π * I * (2 * M : ℕ) / 48)) := by
  have hm : ((-1 : ℂ)) ^ M = cexp (M * (π * I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hm]
  simp only [← Complex.exp_add]
  have e : (M : ℂ) * (π * I) + 2 * π * I * (((M : ℂ) - 1) / 8) +
      (π * I / 4 + π * I * (2 * M : ℕ) / 3) =
      -(2 * π * I * (2 * M : ℕ) / 48) + ((M : ℕ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `√2·N = 2√M·√N` for `N = 2M`. -/
lemma n77_n9_sqrt_eq (M : ℕ) :
    ((√2 * (2 * M : ℕ) : ℝ) : ℂ) = 2 * ((√(M : ℝ) : ℝ) : ℂ) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) := by
  have h2 : √((2 * M : ℕ) : ℝ) = √2 * √(M : ℝ) := by
    push_cast; exact Real.sqrt_mul (by norm_num) _
  have h : √2 * ((2 * M : ℕ) : ℝ) = 2 * √(M : ℝ) * √((2 * M : ℕ) : ℝ) := by
    rw [h2]; push_cast
    have : √(M : ℝ) * √(M : ℝ) = M := Real.mul_self_sqrt (Nat.cast_nonneg _)
    linear_combination (-2 * √2) * this
  exact_mod_cast h

/-- The splitting behind Theorem 309: `σ(ζ) + √2N e(−N/48)E − σ̂_J(τ) =
2(Σ_{m<M−K}(−1)^m(ζ; ζ)_m − ½σ̂_J(τ)) + 2(−1)^M(ζ; ζ)_{M−1}(EΛ(N) − Σ_{k<K}a_k(ζ))`. -/
lemma n77_n9_sigma_split {M : ℕ} (hM : 0 < M) (J : ℕ) :
    n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
          cexp (2 * π * I / (24 * (2 * M : ℕ))) - n77_n9_sigHat J (2 * π * I / (2 * M)) =
      2 * (∑ m ∈ range (M / 2), (-1) ^ m *
          (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m -
        n77_n9_sigHat J (2 * π * I / (2 * M)) / 2) +
      2 * (-1) ^ M * (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_(M - 1) *
        (cexp (2 * π * I / (24 * (2 * M : ℕ))) * n75_Lam (2 * M : ℕ) -
          ∑ k ∈ range ((M + 1) / 2), n55d_am (cexp (-(2 * π * I) / (2 * M))) k) := by
  set ζ := cexp (-(2 * π * I) / (2 * M)) with hζdef
  have hζ := n77_n9_prim hM
  have hb := n77_n9_P378b hζ hM
  have hs := n77_n9_P378c_split hζ hM (K := (M + 1) / 2) (by omega)
  rw [show M - (M + 1) / 2 = M / 2 by omega] at hs
  have hc := (n77_n9_P378c_poch hζ hM).1
  have hd := n77_n9_P378d hM
  rw [← hζdef] at hd
  have hB := n75_cor54b hM
  have hz : cexp (-(2 * π * I / (2 * M : ℕ))) = ζ := by
    rw [hζdef]; congr 1; push_cast; ring
  rw [hz] at hB
  have hph := n77_n9_phase M
  have hsq := n77_n9_sqrt_eq M
  have hneg : (-1 : ℂ) ^ (M - 1) = -(-1) ^ M := by
    conv_rhs => rw [show M = M - 1 + 1 by omega]
    ring
  rw [hb, hs, hc, hB, hneg, hsq]
  set E := cexp (2 * π * I / (24 * (2 * M : ℕ)))
  set w := cexp (π * I / 4)
  set u := cexp (π * I * (2 * M : ℕ) / 3)
  set e8 := cexp (2 * π * I * (((M : ℂ) - 1) / 8))
  set e48 := cexp (-(2 * π * I * (2 * M : ℕ) / 48))
  rw [hd]
  linear_combination (-2 * ((√(M : ℝ) : ℝ) : ℂ) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * E) * hph

/-- **Theorem 309** (the estimate): for every `J` there is `C_J` with
`|σ(ζ) + √2N e(−N/48 + 1/(24N)) − σ̂_J(τ)| ≤ C_J N^{−J}` for all even `N = 2M`. -/
theorem n77_n9_thm309_est (J : ℕ) : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
          cexp (2 * π * I / (24 * (2 * M : ℕ))) - n77_n9_sigHat J (2 * π * I / (2 * M))‖ ≤
      C / ((2 * M : ℕ) : ℝ) ^ J := by
  obtain ⟨Ca, hCa⟩ := n77_n9_P379a J
  obtain ⟨Cb, hCb⟩ := n77_n9_P379b (J + 1)
  obtain ⟨Cc, hCc⟩ := n77_n9_lam_psiHat (J + 1)
  refine ⟨2 * |Ca| + 2 * (|Cb| + |Cc|), fun M hM ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; push_cast; positivity
  have hNJ : 0 < N ^ J := pow_pos hN0 J
  rw [n77_n9_sigma_split hM J]
  have ha := hCa M hM
  have hb := hCb M hM
  have hc := hCc (2 * M) (by omega)
  have hτ : 2 * π * I / (((2 * M : ℕ) : ℝ) : ℂ) = 2 * π * I / (2 * M) := by push_cast; ring
  have hc' : ‖cexp (2 * π * I / (24 * (2 * M : ℕ))) * n75_Lam (2 * M : ℕ) -
      n77_n9_psiHat (J + 1) (2 * π * I / (2 * M))‖ ≤ Cc / N ^ (J + 1) := by
    rw [hN]; have := hc; push_cast at this ⊢; simpa [hτ] using this
  have hP : ‖(cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_(M - 1)‖ =
      √(M : ℝ) := by
    rw [n77_n9_P378d hM, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp]
    have : (2 * π * I * (((M : ℂ) - 1) / 8)).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]
  have hsqN : √(M : ℝ) ≤ N := by
    rw [hN]; push_cast
    calc √(M : ℝ) ≤ M := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [(by exact_mod_cast hM : (1 : ℝ) ≤ M)]
      _ ≤ 2 * M := by linarith
  set X := cexp (2 * π * I / (24 * (2 * M : ℕ))) * n75_Lam (2 * M : ℕ) -
    ∑ k ∈ range ((M + 1) / 2), n55d_am (cexp (-(2 * π * I) / (2 * M))) k
  have hX : ‖X‖ ≤ (|Cb| + |Cc|) / N ^ (J + 1) := by
    have e : X = (cexp (2 * π * I / (24 * (2 * M : ℕ))) * n75_Lam (2 * M : ℕ) -
        n77_n9_psiHat (J + 1) (2 * π * I / (2 * M))) -
        (∑ k ∈ range ((M + 1) / 2), n55d_am (cexp (-(2 * π * I) / (2 * M))) k -
          n77_n9_psiHat (J + 1) (2 * π * I / (2 * M))) := by simp only [X]; ring
    rw [e, add_comm |Cb|, add_div]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact hc'.trans (by gcongr; exact le_abs_self _)
    · exact hb.trans (by gcongr; exact le_abs_self _)
  calc _ ≤ ‖2 * (∑ m ∈ range (M / 2), (-1) ^ m *
          (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m -
        n77_n9_sigHat J (2 * π * I / (2 * M)) / 2)‖ +
      ‖2 * (-1) ^ M * (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_(M - 1) *
        X‖ := norm_add_le _ _
    _ ≤ 2 * (|Ca| / N ^ J) + 2 * √(M : ℝ) * ((|Cb| + |Cc|) / N ^ (J + 1)) := by
        have hs : ‖(2 : ℂ) * (-1) ^ M‖ = 2 := by simp
        rw [norm_mul, norm_mul, norm_mul, hs, Complex.norm_two, hP]
        gcongr
        exact ha.trans (by gcongr; exact le_abs_self _)
    _ ≤ 2 * (|Ca| / N ^ J) + 2 * N * ((|Cb| + |Cc|) / N ^ (J + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

/-- `σ̂_1 = 2`. -/
lemma n77_n9_sigHat_one (τ : ℂ) : n77_n9_sigHat 1 τ = 2 := by
  have hg : n77_n9_g 0 = fun _ ↦ 1 := by funext τ; simp [n77_n9_g]
  simp [n77_n9_sigHat, n77_n9_sc, hg, taylorCoeff]

/-- `|e(1/(24N)) − 1 − πi/(12N)| ≤ (π/(12N))²`. -/
lemma n77_n9_E_sub {N : ℝ} (hN : 1 ≤ N) :
    ‖cexp (2 * π * I / (24 * N)) - 1 - π * I / (12 * N)‖ ≤ (π / (12 * N)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hx : ‖2 * π * I / (24 * (N : ℂ))‖ = π / (12 * N) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    norm_num; field_simp; ring
  have h1 : π / (12 * N) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_lt_four]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := 2 * π * I / (24 * (N : ℂ)))
    (by rw [hx]; exact h1)
  rw [hx] at h
  have e : 2 * π * I / (24 * (N : ℂ)) = π * I / (12 * N) := by
    have : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN0.ne'
    field_simp; ring
  rw [e] at h; rw [e]; exact h

/-- **Theorem 309** at `J = 1`: `σ(e(−1/N)) = −√2N e(−N/48) + 2 − (√2πi/12)e(−N/48) + O(1/N)`. -/
theorem n77_n9_thm309_one : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) - 2 +
        (√2 : ℂ) * π * I / 12 * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤
      C / ((2 * M : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := n77_n9_thm309_est 1
  refine ⟨|C| + √2 * π ^ 2 / 144, fun M hM ↦ ?_⟩
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; push_cast; linarith [(by exact_mod_cast hM : (1 : ℝ) ≤ M)]
  have hN0 : 0 < N := by linarith
  have h := hC M hM
  rw [n77_n9_sigHat_one, pow_one] at h
  have hE := n77_n9_E_sub hN1
  set σ := n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M)
  set e48 := cexp (-(2 * π * I * (2 * M : ℕ) / 48))
  set E := cexp (2 * π * I / (24 * (N : ℂ)))
  have hE' : cexp (2 * π * I / (24 * (2 * M : ℕ))) = E := by simp only [E, hN]; push_cast; rfl
  rw [hE'] at h
  have he48 : ‖e48‖ = 1 := by
    simp only [e48]; rw [Complex.norm_exp]
    have : (-(2 * π * I * (2 * M : ℕ) / 48)).re = 0 := by simp
    rw [this, Real.exp_zero]
  have e : σ + ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * e48 - 2 + (√2 : ℂ) * π * I / 12 * e48 =
      (σ + ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * e48 * E - 2) -
        ((√2 * N : ℝ) : ℂ) * e48 * (E - 1 - π * I / (12 * N)) := by
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [hN]; push_cast; field_simp; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, he48, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ C / N + √2 * N * (π / (12 * N)) ^ 2 := by gcongr
    _ ≤ |C| / N + √2 * π ^ 2 / 144 / N := by
        gcongr
        · exact le_abs_self _
        · exact le_of_eq (by field_simp; ring)
    _ = _ := by rw [add_div]

/-- **v277 Theorem 309**. For every `J ≥ 0` there is `C_J` with
`|σ(e(−1/N)) + √2·N·e(−N/48 + 1/(24N)) − σ̂_J(2πi/N)| ≤ C_J·N^{−J}` for all even `N = 2M`;
in particular (`J = 1`) `σ(e(−1/N)) = −√2N e(−N/48) + 2 − (√2πi/12)e(−N/48) + O(1/N)`.

Scope: `σ = N6.n6_sigM ζ (2M)` (Cohen's terminating sum), `σ̂_J = n77_n9_sigHat J` (Lemma P379);
`e(−N/48 + 1/(24N))` as the product `e(−N/48)·e(1/(24N))`. Uses Corollary 54 (b) of v193 and
Theorems 202, 203 of v193 (formalised). Not formalised: the form `f(−1/N) = −√2N e(−N/48) +
[e^{−τ/24}σ̂(τ)]_J + O(N^{−J})` of §0 and the numerical checks.
[formalises: v277 Theorem 309] -/
theorem n77_n9_thm309 :
    (∀ J : ℕ, ∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
          ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
            cexp (2 * π * I / (24 * (2 * M : ℕ))) - n77_n9_sigHat J (2 * π * I / (2 * M))‖ ≤
        C / ((2 * M : ℕ) : ℝ) ^ J) ∧
    ∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
          ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) - 2 +
          (√2 : ℂ) * π * I / 12 * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤
        C / ((2 * M : ℕ) : ℝ) :=
  ⟨n77_n9_thm309_est, n77_n9_thm309_one⟩

end MockTheta.N77
