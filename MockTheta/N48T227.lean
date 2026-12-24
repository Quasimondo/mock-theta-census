module

public import MockTheta.N48Real
public import MockTheta.N48Star
public import MockTheta.N48Amp
public import MockTheta.N44T227
import Mathlib.Tactic

/-!
# v215 Lemma P259, Theorem 227 and Corollary 77 without hypotheses

The saddle point on the real line (`n48_real_saddle` for `N = 2`, `ξ = −1`, `c = ±z`, with the
amplitude expansion `n48_amp_hyp` and the amplitude bound `n48_bAA`) gives Lemma P259 (a) with
the constant `𝔠_± = (2/√3)^{1/2}e^{−iπ/8}(1 ∓ e^{iπ/6})^{−1/2}` (`n44_cc`); with (b)
(`n48_P259b`) these are the hypotheses of `N44.n44_T227` and `N44.n44_C77`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V215 MockTheta.V210 MockTheta.N44

/-- `q₀(w) = −½·log(1 − w)` for `N = 2`, `ξ = −1`. -/
lemma n48_qc_two (w : ℂ) : n48_qc 2 (-1) w 0 = -(Complex.log (1 - w) / 2) := by
  simp [n48_qc, n48_gam, n48_Lc, Finset.sum_range_succ]
  ring

lemma n48_cu0_two : ((n48_cu0 2 : ℝ) : ℂ) = -(π / 12) := by
  rw [n48_cu0]; push_cast; ring

/-- The constant of the saddle point for `N = 2`, `ξ = −1`, `c = s·z`, `s = ±1`, is `n44_cc`. -/
lemma n48_cK_two {s : ℂ} (hs : s = 1 ∨ s = -1) :
    n48_cK 2 (-1) (s * zq) = n44_cc (s * n44_w6) := by
  have hw : s * zq * cexp (I * ((n48_cu0 2 : ℝ) : ℂ)) = s * n44_w6 := by
    rw [n48_cu0_two, mul_assoc, zq, ← Complex.exp_add, n44_w6]; congr 2; ring
  have hne : 1 - s * n44_w6 ≠ 0 := by
    intro h
    have hre : (s * n44_w6) = 1 := (sub_eq_zero.1 h).symm
    rcases hs with rfl | rfl
    · have := congrArg Complex.re hre
      rw [one_mul, n44_w6, show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
      have : Real.cos (π / 6) = √3 / 2 := Real.cos_pi_div_six
      have h3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    · have := congrArg Complex.re hre
      rw [neg_one_mul, Complex.neg_re, n44_w6,
        show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six, Complex.one_re] at this
      have : 0 < √3 := by positivity
      linarith
  have hr : (((2 / √3 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 / √3) : ℝ) : ℂ) := by
    have h0 : (0 : ℝ) ≤ 2 / √3 := by positivity
    rw [Real.sqrt_eq_rpow (2 / √3), Complex.ofReal_cpow h0]; push_cast; rfl
  rw [n48_cK_eq, hw, n48_qc_two, n44_cc, n48_cu0_two, Complex.cpow_def_of_ne_zero hne, hr]
  rw [mul_assoc (((√(2 / √3) : ℝ) : ℂ)), ← Complex.exp_add, mul_assoc, ← Complex.exp_add,
    mul_assoc, ← Complex.exp_add]
  congr 2; ring

lemma n48_cK_pm : n48_cK 2 (-1) zq = n44_cc n44_w6 ∧ n48_cK 2 (-1) (-zq) = n44_cc (-n44_w6) := by
  have h1 := n48_cK_two (Or.inl rfl)
  have h2 := n48_cK_two (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- The saddle point for `c = s·z` in the form of Lemma P259 (a). -/
lemma n48_saddle_two (s : ℂ) (hs : s = 1 ∨ s = -1) (J : ℕ) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
      ∃ ε : ℂ, Gx (-1) (s * zq) (n44_tau t σ) = cexp (I * Vcl / (8 * n44_tau t σ)) *
        n44_cc (s * n44_w6) * (∑ j ∈ range J, n48_cb 2 (-1) (s * zq) j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J := by
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨t₀, C, ht₀, h⟩ := n48_real_saddle (c := s * zq) two_pos (by norm_num) n48_prim_neg_one
    (by rw [norm_mul, hs1, norm_zq, one_mul]) (by rw [mul_pow, hs2, zq_sq, one_mul])
    (fun _ hδ ↦ n48_amp_hyp two_pos (by norm_num) hδ) (n48_bAA two_pos (by norm_num)) J
  refine ⟨t₀, C, ht₀, fun t σ ht htt h0 h1 ↦ ?_⟩
  obtain ⟨ε, he, hε⟩ := h t σ ht htt h0 h1
  refine ⟨ε, ?_, hε⟩
  rw [he, n48_cK_two hs]
  congr 3; push_cast; ring

/-- **Lemma P259 (a)** of v215: for `c = ±z` (`z = e^{iπ/4}`) and every `J ≥ 1` there are `t₀`,
`C` such that for `0 < t ≤ t₀`, `0 ≤ σ ≤ λ`, `τ = t(1 + iσ)`:
`G_c(τ) = e^{iV/(8τ)}·𝔠_±·(Σ_{j<J} b^±_jτ^j + ε)`, `|ε| ≤ C|τ|^J`, with
`𝔠_± = (2/√3)^{1/2}e^{−iπ/8}(1 ∓ e^{iπ/6})^{−1/2}` and `b^±_0 = 1`.

[formalises: v215 Lemma P259 (a)]

Scope: `G_c = G^{−1}_c` is `V215.Gx (-1) c`, `λ = √15`, `V = Cl₂(π/3)` (`V210.Vcl`), principal
powers (`n44_cc`); `t₀`, `C` uniform in the two `c`; the coefficients `b^±_j` are the Laplace
coefficients `n48_cb` (`lapCoef`) of the amplitude, the recipe `(R)` is not formalised. -/
theorem n48_P259a : n44_Hyp259a (n48_cb 2 (-1) zq) (n48_cb 2 (-1) (-zq)) ∧
    n48_cb 2 (-1) zq 0 = 1 ∧ n48_cb 2 (-1) (-zq) 0 = 1 := by
  refine ⟨fun J _ ↦ ?_, n48_cb_zero _ _ _, n48_cb_zero _ _ _⟩
  obtain ⟨a, Ca, ha, hA⟩ := n48_saddle_two 1 (Or.inl rfl) J
  obtain ⟨b, Cb, hb, hB⟩ := n48_saddle_two (-1) (Or.inr rfl) J
  simp only [one_mul, neg_one_mul] at hA hB
  refine ⟨min a b, max Ca Cb, lt_min ha hb, fun t σ ht htt h0 h1 ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨ε, he, hε⟩ := hA t σ ht (htt.trans (min_le_left _ _)) h0 h1
    exact ⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨ε, he, hε⟩ := hB t σ ht (htt.trans (min_le_right _ _)) h0 h1
    exact ⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- **Lemma P259** of v215: (a) and (b) for `c = ±z`.

[formalises: v215 Lemma P259]

Scope: (a) is `n48_P259a` (the hypothesis `n44_Hyp259a` with Laplace coefficients `n48_cb`,
`b^±_0 = 1`; the recipe `(R)` is not formalised), (b) is `n48_P259b` (`n44_Hyp259b`); `t₀`, `C`
uniform in the two `c`; the text's `t^{−C}` with the same `C`. -/
theorem n48_P259 : (n44_Hyp259a (n48_cb 2 (-1) zq) (n48_cb 2 (-1) (-zq)) ∧
    n48_cb 2 (-1) zq 0 = 1 ∧ n48_cb 2 (-1) (-zq) 0 = 1) ∧ n44_Hyp259b :=
  ⟨n48_P259a, n48_P259b⟩

/-- The coefficients `d⁺_j` of Theorem 227. -/
def n48_dp227 (j : ℕ) : ℂ := n44_dp (n48_cb 2 (-1) zq) (n48_cb 2 (-1) (-zq)) j

/-- The coefficients `d⁻_j` of Theorem 227. -/
def n48_dm227 (j : ℕ) : ℂ := n44_dm (n48_cb 2 (-1) zq) (n48_cb 2 (-1) (-zq)) j

/-- **Theorem 227** of v215: for every `J ≥ 1` there are `t₀`, `C` such that for
`τ = t(1 + iσ)`, `0 < t ≤ t₀`: (a) for `0 ≤ σ ≤ λ`:
`𝒪(i·e^{−τ}) = e^{iV/(8τ)}(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈`, `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{V/(32t)}`; (b) for `−λ ≤ σ ≤ 0` the same with `e^{−iV/(8τ)}` and `d⁻_j`;
(c) `𝒪(−i·e^{−τ}) = conj 𝒪(i·e^{−τ̄})`.

[formalises: v215 Theorem 227]

Scope: `N44.n44_T227` with its hypotheses (Lemma P259) discharged by `n48_P259`;
`d^±_j` are `n44_dp`, `n44_dm` of the Laplace coefficients `n48_cb` (`b^±_0 = 1`) of
Lemma P259 (a); `λ = √15`, `V = Cl₂(π/3)` (`V210.Vcl`), `𝒪` is `V215.oeF`; (c) for every
complex `τ`. -/
theorem n48_T227 :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n48_dp227 j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n48_dm227 j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t)))) ∧
    ∀ τ : ℂ, oeF (-I * cexp (-τ)) = starRingEnd ℂ (oeF (I * cexp (-starRingEnd ℂ τ))) :=
  n44_T227 n48_P259a.1 n48_P259b

/-- **Corollary 77** of v215: for every `J ≥ 1`, as `t → 0⁺`,
`𝒪(i·e^{−t}) = e^{iV/(8t)}Σ_{j<J} d⁺_j t^j + e^{−iV/(8t)}Σ_{j<J} d⁻_j t^j + O(t^J)`, with
`d⁺₀ = i(3(2 + √3))^{−1/4}` and `d⁻₀ = (3(2 − √3))^{−1/4}`.

[formalises: v215 Corollary 77]

Scope: `N44.n44_C77` with its hypothesis Lemma P259 (a) discharged by `n48_P259a`; `d^±_j`
are those of Theorem 227 (`n48_dp227`, `n48_dm227`); `𝒪` is `V215.oeF`, `V = Cl₂(π/3)` is
`V210.Vcl`. -/
theorem n48_C77 :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖oeF (I * cexp (-(t : ℂ))) -
        (cexp (I * Vcl / (8 * (t : ℂ))) * ∑ j ∈ range J, n48_dp227 j * (t : ℂ) ^ j +
          cexp (-(I * Vcl) / (8 * (t : ℂ))) * ∑ j ∈ range J, n48_dm227 j * (t : ℂ) ^ j)‖ ≤
        C * t ^ J) ∧
    n48_dp227 0 = I * (((3 * (2 + √3)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) ∧
      n48_dm227 0 = (((3 * (2 - √3)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) := by
  have h := n44_C77 n48_P259a.1
  exact ⟨h.1, h.2 n48_P259a.2.1 n48_P259a.2.2⟩

end MockTheta.N48
