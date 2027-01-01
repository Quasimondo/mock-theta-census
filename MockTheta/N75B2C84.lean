module

public import MockTheta.N75B2Defs
import Mathlib.Tactic

/-!
# v219 Corollary 84, v220 Corollary 85, v221 Corollary 88: bookkeeping with Theorems 232–234

All three corollaries are logical consequences of the cited theorems and of Ramanujan's identity
(L1) `c(n) = (−1)ⁿV₁(n) − 2p(n)`:

* Corollary 84: `(−1)ⁿV₁ − C⁽⁴⁾_{J₄} = (c − C_J − C⁽⁴⁾_{J₄}) − (−2p − C_J)`, the first bracket being
  `O(e^{0.4999√n})` by Theorem 232;
* Corollary 85: `c − C_J − (−1)ⁿV₁ = −2p − C_J` (Theorem 233), and the identity above;
* Corollary 88: `(−2p − C_J − S₆) − (𝔄_Σ − C_J) = −2p − 𝔄_Σ − S₆ = O(n^{−1}e^{x})` (Theorem 234,
  `J = 1`), `x = √(Vn)/3`.
-/

@[expose] public section

open Complex Real Filter

noncomputable section

namespace MockTheta.N75

open MockTheta.V210

/-- If `a − b = O(g)`, then `a = O(g)` if and only if `b = O(g)`. -/
lemma n75_b2_O_iff {a b : ℕ → ℂ} {g : ℕ → ℝ}
    (h : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖a n - b n‖ ≤ K * g n) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖a n‖ ≤ K * g n) ↔
      ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖b n‖ ≤ K * g n := by
  obtain ⟨K, N, hK⟩ := h
  constructor
  · rintro ⟨K₁, N₁, h₁⟩
    refine ⟨K₁ + K, max N N₁, fun n hn ↦ ?_⟩
    have e : b n = a n - (a n - b n) := by ring
    have := hK n (le_of_max_le_left hn)
    have := h₁ n (le_of_max_le_right hn)
    rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
  · rintro ⟨K₁, N₁, h₁⟩
    refine ⟨K₁ + K, max N N₁, fun n hn ↦ ?_⟩
    have e : a n = b n + (a n - b n) := by ring
    have := hK n (le_of_max_le_left hn)
    have := h₁ n (le_of_max_le_right hn)
    rw [e]; refine (norm_add_le _ _).trans ?_; linarith

/-- If `a − b = O(g)` and `g = o(h)`, then `a = o(h)` if and only if `b = o(h)`. -/
lemma n75_b2_o_iff {a b : ℕ → ℂ} {g h : ℕ → ℝ}
    (hd : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖a n - b n‖ ≤ K * g n)
    (hgh : ∀ K ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, K * g n ≤ ε * h n) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ ε * h n) ↔
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ‖b n‖ ≤ ε * h n := by
  obtain ⟨K, N, hK⟩ := hd
  constructor
  · intro ha ε hε
    filter_upwards [ha (ε / 2) (by positivity), hgh K (ε / 2) (by positivity),
      eventually_ge_atTop N] with n h1 h2 h3
    have e : b n = a n - (a n - b n) := by ring
    have := hK n h3
    rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
  · intro hb ε hε
    filter_upwards [hb (ε / 2) (by positivity), hgh K (ε / 2) (by positivity),
      eventually_ge_atTop N] with n h1 h2 h3
    have e : a n = b n + (a n - b n) := by ring
    have := hK n h3
    rw [e]; refine (norm_add_le _ _).trans ?_; linarith

/-- `e^{0.4999√n} ≤ e^{c′√n}` for `c′ ≥ 0.4999`. -/
lemma n75_b2_exp_mono {c : ℝ} (hc : 0.4999 ≤ c) (n : ℕ) :
    Real.exp (0.4999 * √(n : ℝ)) ≤ Real.exp (c * √(n : ℝ)) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

/-- `(−1)ⁿV₁ − C⁽⁴⁾_{J₄} = (c − C_J − C⁽⁴⁾_{J₄}) − (−2p − C_J)` under (L1). -/
lemma n75_b2_split4 {V1 p : ℕ → ℝ} (hL1 : n75_b2_L1 V1 p) (n : ℕ) :
    (-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n =
      (N55.n55_c n - N71.n71_f_C n - n75_b2_C4 (n75_b2_J4 n) n) - (-2 * p n - N71.n71_f_C n) := by
  rw [hL1 n]; ring

/-- **Corollary 84** of v219, given Theorem 232 and (L1): for every `c′ ≥ 0.4999`,
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{c′√n})` if and only if `−2p(n) = C_{J(n)}(n) + O(e^{c′√n})`.

Scope: `V₁`, `p` are arbitrary real sequences with (L1) (`n75_b2_L1`); `C_J` is `N71.n71_f_C`,
`C⁽⁴⁾_{J₄}` is `n75_b2_C4 (n75_b2_J4 n)`; Theorem 232 is the hypothesis `n75_b2_T232`.
[formalises: v219 Corollary 84 (given Theorem 232)] -/
theorem n75_b2_C84 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_b2_T232) {c : ℝ}
    (hc : 0.4999 ≤ c) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (c * √(n : ℝ))) ↔
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - N71.n71_f_C n| ≤ K * Real.exp (c * √(n : ℝ)) := by
  obtain ⟨K, N, hK⟩ := H
  have hd : ∃ K' : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖(((-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n : ℝ) : ℂ) -
        ((2 * p n + N71.n71_f_C n : ℝ) : ℂ)‖ ≤ K' * Real.exp (c * √(n : ℝ)) := by
    refine ⟨|K|, N, fun n hn ↦ ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, n75_b2_split4 hL1 n,
      show N55.n55_c n - N71.n71_f_C n - n75_b2_C4 (n75_b2_J4 n) n - (-2 * p n - N71.n71_f_C n) -
        (2 * p n + N71.n71_f_C n) = N55.n55_c n - N71.n71_f_C n - n75_b2_C4 (n75_b2_J4 n) n by
        ring]
    exact (hK n hn).trans (mul_le_mul (le_abs_self K) (n75_b2_exp_mono hc n) (by positivity)
      (abs_nonneg K))
  have h := n75_b2_O_iff hd
  have e : ∀ n, |2 * p n + N71.n71_f_C n| = |-2 * p n - N71.n71_f_C n| := fun n ↦ by
    rw [← abs_neg]; ring_nf
  simp only [Complex.norm_real, Real.norm_eq_abs, e] at h
  exact h

/-- **Corollary 85 (a)** of v220, given Theorem 233 and (L1):
`c(n) = C_{J(n)}(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n})`.

Scope: `V₁`, `p` are arbitrary real sequences with (L1); Theorem 233 is `n75_b2_T233 p`.
[formalises: v220 Corollary 85 (a, given Theorem 233)] -/
theorem n75_b2_C85a (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_b2_T233 p) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) := by
  obtain ⟨K, N, hK⟩ := H
  refine ⟨K, N, fun n hn ↦ ?_⟩
  have e : N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n = -2 * p n - N71.n71_f_C n := by
    rw [hL1 n]; ring
  rw [e]; exact hK n hn

/-- **Corollary 85 (b)** of v220, given Theorems 232, 233 and (L1):
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{0.4999√n})`.

Scope: `V₁`, `p` are arbitrary real sequences with (L1); Theorems 232, 233 are hypotheses.
[formalises: v220 Corollary 85 (b, given Theorems 232 and 233)] -/
theorem n75_b2_C85b (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H2 : n75_b2_T232)
    (H3 : n75_b2_T233 p) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  (n75_b2_C84 V1 p hL1 H2 le_rfl).2 H3

/-- **Corollary 85** of v220, both parts, given Theorems 232, 233 and (L1): (a)
`c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n})`; (b) `(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`.

Scope: as in `n75_b2_C85a`, `n75_b2_C85b`.
[formalises: v220 Corollary 85 (given Theorems 232 and 233)] -/
theorem n75_b2_C85 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H2 : n75_b2_T232)
    (H3 : n75_b2_T233 p) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ))) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  ⟨n75_b2_C85a V1 p hL1 H3, n75_b2_C85b V1 p hL1 H2 H3⟩

/-! ### Corollary 88 -/

/-- Statement (i) of Corollary 88: `−2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})`. -/
def n75_b2_C88i (p : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |-2 * p n - N71.n71_f_C n - n75_b2_S6 n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n))

/-- Statement (ii) of Corollary 88: `𝔄_Σ(n) = C_J(n) + O(n^{−1}e^{x})`. -/
def n75_b2_C88ii (S : ℝ) : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖n75_b2_A S n - (N71.n71_f_C n : ℂ)‖ ≤ K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n))

/-- `K·n^{−1}e^{x} ≤ ε·n^{−1/2}e^{x}` far out. -/
lemma n75_b2_small (K ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n)) ≤ ε * ((√(n : ℝ))⁻¹ * Real.exp (n75_b2_x6 n)) := by
  have h1 : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ |K| / √(n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  filter_upwards [ht.eventually (ge_mem_nhds hε), eventually_ge_atTop 1] with n h2 h3
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hE := Real.exp_pos (n75_b2_x6 n)
  have key : K * (n : ℝ)⁻¹ ≤ (√(n : ℝ))⁻¹ * (|K| / √(n : ℝ)) := by
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ n by linarith)
    rw [show (√(n : ℝ))⁻¹ * (|K| / √(n : ℝ)) = |K| * (√(n : ℝ) * √(n : ℝ))⁻¹ by
      field_simp, hs]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  calc K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n)) = K * (n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n) := by
        ring
    _ ≤ (√(n : ℝ))⁻¹ * (|K| / √(n : ℝ)) * Real.exp (n75_b2_x6 n) := by gcongr
    _ ≤ (√(n : ℝ))⁻¹ * ε * Real.exp (n75_b2_x6 n) := by gcongr
    _ = _ := by ring

/-- The difference of (i) and (ii): `‖(−2p − C_J − S₆) − (𝔄_Σ − C_J)‖ = O(n^{−1}e^{x})`. -/
lemma n75_b2_C88_diff {p : ℕ → ℝ} (H : n75_b2_T234 p) {S : ℝ} (h1 : 20 ≤ S) (h2 : S ≤ 70) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((-2 * p n - N71.n71_f_C n - n75_b2_S6 n : ℝ) : ℂ) - (n75_b2_A S n - (N71.n71_f_C n : ℂ))‖ ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n)) := by
  obtain ⟨K, N, hK⟩ := H S h1 h2
  refine ⟨K, N, fun n hn ↦ ?_⟩
  convert hK n hn using 2
  push_cast; ring

/-- **Corollary 88** of v221, given Theorem 234 (with `J = 1`) and (L1): for `20 ≤ Σ ≤ 70`,
(i) `−2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})` and (ii) `𝔄_Σ(n) = C_J(n) + O(n^{−1}e^{x})` are
equivalent (`x = √(Vn)/3`, `J = ⌊√n/2⌋`); (ii) for one `Σ` in the range is (ii) for all; the same
equivalence holds with `o(n^{−1/2}e^{x})` in both; and by (L1), (i) is
`c(n) − (−1)ⁿV₁(n) = C_J(n) + S₆(n) + O(n^{−1}e^{x})`.

Scope: `V₁`, `p` arbitrary real sequences with (L1); `𝔄_Σ(n)` is the complex integral `n75_b2_A`
(its realness is not used), so (ii) is stated with `‖·‖`; of Theorem 234 only the case `J = 1`
(`n75_b2_T234`) is assumed, which is all the corollary uses; `o(·)` is written as
`∀ ε > 0, eventually ‖·‖ ≤ ε·n^{−1/2}e^{x}`.
[formalises: v221 Corollary 88 (given Theorem 234)] -/
theorem n75_b2_C88 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) (H : n75_b2_T234 p) :
    (∀ S : ℝ, 20 ≤ S → S ≤ 70 → (n75_b2_C88i p ↔ n75_b2_C88ii S)) ∧
    (∀ S S' : ℝ, 20 ≤ S → S ≤ 70 → 20 ≤ S' → S' ≤ 70 → (n75_b2_C88ii S ↔ n75_b2_C88ii S')) ∧
    (∀ S : ℝ, 20 ≤ S → S ≤ 70 →
      ((∀ ε > 0, ∀ᶠ n : ℕ in atTop, |-2 * p n - N71.n71_f_C n - n75_b2_S6 n| ≤
          ε * ((√(n : ℝ))⁻¹ * Real.exp (n75_b2_x6 n))) ↔
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ‖n75_b2_A S n - (N71.n71_f_C n : ℂ)‖ ≤
          ε * ((√(n : ℝ))⁻¹ * Real.exp (n75_b2_x6 n)))) ∧
    (n75_b2_C88i p ↔ ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - (-1) ^ n * V1 n - N71.n71_f_C n - n75_b2_S6 n| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n))) := by
  have hiii : ∀ S : ℝ, 20 ≤ S → S ≤ 70 → (n75_b2_C88i p ↔ n75_b2_C88ii S) := by
    intro S h1 h2
    have h := n75_b2_O_iff (n75_b2_C88_diff H h1 h2)
    simp only [Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  refine ⟨hiii, fun S S' h1 h2 h3 h4 ↦ (hiii S h1 h2).symm.trans (hiii S' h3 h4),
    fun S h1 h2 ↦ ?_, ?_⟩
  · have h := n75_b2_o_iff (n75_b2_C88_diff H h1 h2) n75_b2_small
    simp only [Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  · have e : ∀ n, N55.n55_c n - (-1) ^ n * V1 n - N71.n71_f_C n - n75_b2_S6 n =
        -2 * p n - N71.n71_f_C n - n75_b2_S6 n := fun n ↦ by rw [hL1 n]
    simp only [n75_b2_C88i, e]

end MockTheta.N75
