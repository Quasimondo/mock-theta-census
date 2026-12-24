module

public import QSeries.Indefinite.ShadowCancel
import Mathlib.Tactic

/-!
# The holomorphic parts `F_u`, `Θ_u` as sums over `ℤ²`, and grouping into `q`-series

Tools for identifying the holomorphic indefinite theta functions `F_u` (`diag(20, −8)`) and
`Θ_u` (`diag(10, −2)`) of `QSeries.Indefinite.ShadowTen`, `QSeries.Indefinite.ShadowFive` with
norm-cone `q`-series:

* `F10hol_eq`: `F_u = ½Σ_{(k,y)∈ℤ²} (−1)^y (sgn(3x − 10y) + sgn(3x + 10y)) q^{(x²−10y²)/10}`,
  `x = u + 10k`; `Th5hol_eq`: `Θ_u = ½Σ_{(m,y)} (−1)^y (sgn(x − 5y) + sgn(x + 5y))
  q^{(x²−5y²)/20}`, `x = 5y + u + 10m`;
* `tsum_progression`: a sum over `(k, y)` of `g(u + Dk, y)` is the sum over all `(x, y)` of
  `g(x, y)·[x ≡ u (mod D)]`, and its variant `tsum_progression5` for `x ≡ 5y + u (mod 10)`;
* `tsum_symm`: if `f(p) + f(−p) = V(p) + V(−p)` for all `p`, and `V(p) = f(p) + f(−p)` for
  `p₁ > 0`, `V(p) = 0` otherwise, then `Σf = ΣV` (the two-sided sum with `½(sgn + sgn)` equals the
  one-sided cone sum);
* `tsum_fiber`: grouping `Σ_p w(p) q^{μ(p)}`, `μ : ℤ² → ℕ`, into `Σ_n (Σ_{p∈S_n} w(p)) qⁿ` when
  the support of `w` in the fibre `μ = n` lies in the finite set `S_n`.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

/-! ### Dictionaries for the holomorphic terms -/

/-- `(sgn(3x − 10y) + sgn(3x + 10y))·q^{(x²−10y²)/10}`. -/
def hH10 (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((Int.sign (3 * p.1 - 10 * p.2) + Int.sign (3 * p.1 + 10 * p.2) : ℤ) : ℂ) *
    cexp (2 * π * I * τ * (((p.1 ^ 2 - 10 * p.2 ^ 2 : ℤ) : ℂ) / 10))

/-- `(sgn(x − 5y) + sgn(x + 5y))·q^{(x²−5y²)/20}`. -/
def hH5 (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((Int.sign (p.1 - 5 * p.2) + Int.sign (p.1 + 5 * p.2) : ℤ) : ℂ) *
    cexp (2 * π * I * τ * (((p.1 ^ 2 - 5 * p.2 ^ 2 : ℤ) : ℂ) / 20))

lemma holTerm10 (u δ : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    thetaHolTerm 20 8 c10₁ c10₂ (char10 u δ) 0 τ n = hH10 τ (u + 10 * n.1, δ + 2 * n.2) := by
  rw [thetaHolTerm, lpt_char10]
  set x : ℤ := u + 10 * n.1
  set y : ℤ := δ + 2 * n.2
  have h1 : Bf 20 8 c10₁ ((x : ℝ) / 10, (y : ℝ) / 2) = (1 / 10) * ((3 * x - 10 * y : ℤ) : ℝ) := by
    simp only [Bf, c10₁]; push_cast; ring
  have h2 : Bf 20 8 c10₂ ((x : ℝ) / 10, (y : ℝ) / 2) = -((1 / 10) * ((3 * x + 10 * y : ℤ) : ℝ)) :=
    by simp only [Bf, c10₂]; push_cast; ring
  have h0 : Bf 20 8 ((x : ℝ) / 10, (y : ℝ) / 2) 0 = 0 := by simp [Bf]
  rw [h1, h2, h0, dict10Q, Real.sign_neg, sign_pos_mul (by norm_num), sign_pos_mul (by norm_num),
    Real.sign_intCast, Real.sign_intCast]
  simp only [hH10, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

lemma holTerm5 (u δ : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    thetaHolTerm 10 2 c5₁ c5₂ (char10 u δ) 0 τ n = hH5 τ (u + 10 * n.1, δ + 2 * n.2) := by
  rw [thetaHolTerm, lpt_char10]
  set x : ℤ := u + 10 * n.1
  set y : ℤ := δ + 2 * n.2
  have h1 : Bf 10 2 c5₁ ((x : ℝ) / 10, (y : ℝ) / 2) = (1 / 10) * ((x - 5 * y : ℤ) : ℝ) := by
    simp only [Bf, c5₁]; push_cast; ring
  have h2 : Bf 10 2 c5₂ ((x : ℝ) / 10, (y : ℝ) / 2) = -((1 / 10) * ((x + 5 * y : ℤ) : ℝ)) := by
    simp only [Bf, c5₂]; push_cast; ring
  have h0 : Bf 10 2 ((x : ℝ) / 10, (y : ℝ) / 2) 0 = 0 := by simp [Bf]
  rw [h1, h2, h0, dict5Q, Real.sign_neg, sign_pos_mul (by norm_num), sign_pos_mul (by norm_num),
    Real.sign_intCast, Real.sign_intCast]
  simp only [hH5, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

/-- `F_u = ½Σ_{(k,y)} (−1)^y (sgn(3x − 10y) + sgn(3x + 10y)) q^{(x²−10y²)/10}`, `x = u + 10k`. -/
theorem F10hol_eq (u : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * hH10 τ (u + 10 * p.1, p.2)) ∧
      F10hol u τ = (∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * hH10 τ (u + 10 * p.1, p.2)) / 2 := by
  have s := fun δ ↦ summable_thetaHolTerm (by norm_num : (0 : ℝ) < 20) (by norm_num : (0 : ℝ) < 8)
    negCone10₁ negCone10₂ (char10 u δ) 0 τ hτ
  set G : ℤ × ℤ → ℂ := fun p ↦ hH10 τ (u + 10 * p.1, p.2)
  have hG0 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2) :=
    (s 0).congr fun n ↦ by rw [holTerm10]; simp [G]
  have hG1 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2 + 1) :=
    (s 1).congr fun n ↦ by rw [holTerm10]; simp [G, add_comm]
  obtain ⟨hs, hS⟩ := tsum_even_sub_odd hG0 hG1
  refine ⟨hs, ?_⟩
  rw [F10hol, thetaHol, thetaHol, ← hS]
  congr 2
  · exact tsum_congr fun n ↦ by rw [holTerm10]; simp [G]
  · exact tsum_congr fun n ↦ by rw [holTerm10]; simp [G, add_comm]

/-- `Θ_u = ½Σ_{(m,y)} (−1)^y (sgn(x − 5y) + sgn(x + 5y)) q^{(x²−5y²)/20}`, `x = 5y + u + 10m`. -/
theorem Th5hol_eq (u : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * hH5 τ (5 * p.2 + u + 10 * p.1, p.2)) ∧
      Th5hol u τ = (∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * hH5 τ (5 * p.2 + u + 10 * p.1, p.2)) / 2 := by
  have s := fun v δ ↦ summable_thetaHolTerm (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 2) negCone5₁ negCone5₂ (char10 v δ) 0 τ hτ
  set G : ℤ × ℤ → ℂ := fun p ↦ hH5 τ (5 * p.2 + u + 10 * p.1, p.2)
  have k0 : ∀ n : ℤ × ℤ, G (n.1, 2 * n.2) =
      thetaHolTerm 10 2 c5₁ c5₂ (char10 u 0) 0 τ (shear1 n) := by
    intro n; rw [holTerm5]; simp only [G, shear1, Equiv.coe_fn_mk]; congr 2 <;> ring
  have k1 : ∀ n : ℤ × ℤ, G (n.1, 2 * n.2 + 1) =
      thetaHolTerm 10 2 c5₁ c5₂ (char10 (u + 5) 1) 0 τ (shear1 n) := by
    intro n; rw [holTerm5]; simp only [G, shear1, Equiv.coe_fn_mk]; congr 2 <;> ring
  have hG0 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2) :=
    (shear1.summable_iff.2 (s u 0)).congr fun n ↦ (k0 n).symm
  have hG1 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2 + 1) :=
    (shear1.summable_iff.2 (s (u + 5) 1)).congr fun n ↦ (k1 n).symm
  obtain ⟨hs, hS⟩ := tsum_even_sub_odd hG0 hG1
  refine ⟨hs, ?_⟩
  rw [Th5hol, thetaHol, thetaHol, ← hS, ← shear1.tsum_eq,
    ← shear1.tsum_eq (thetaHolTerm _ _ _ _ _ _ _)]
  simp only [k0, k1]

/-! ### Sums over progressions, symmetrisation, fibres -/

/-- `Σ_{(k,y)} g(u + Dk, y) = Σ_{(x,y)} [x ≡ u (mod D)]·g(x, y)` for `D ≠ 0`. -/
lemma tsum_progression {D : ℤ} (hD : D ≠ 0) (u : ℤ) (g : ℤ × ℤ → ℂ) :
    ∑' p : ℤ × ℤ, g (u + D * p.1, p.2) =
      ∑' p : ℤ × ℤ, if (p.1 - u) % D = 0 then g p else 0 := by
  have hi : Function.Injective fun p : ℤ × ℤ ↦ (u + D * p.1, p.2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext
    · exact mul_left_cancel₀ hD (by linarith [h.1])
    · exact h.2
  rw [← hi.tsum_eq (f := fun p : ℤ × ℤ ↦ if (p.1 - u) % D = 0 then g p else 0)]
  · refine tsum_congr fun p ↦ ?_
    have : (u + D * p.1 - u) % D = 0 := by simp
    simp only [this, ↓reduceIte]
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hp.1
    exact ⟨(k, p.2), by ext <;> simp; linarith⟩

/-- `Σ_{(m,y)} g(5y + u + 10m, y) = Σ_{(x,y)} [x ≡ 5y + u (mod 10)]·g(x, y)`. -/
lemma tsum_progression5 (u : ℤ) (g : ℤ × ℤ → ℂ) :
    ∑' p : ℤ × ℤ, g (5 * p.2 + u + 10 * p.1, p.2) =
      ∑' p : ℤ × ℤ, if (p.1 - 5 * p.2 - u) % 10 = 0 then g p else 0 := by
  have hi : Function.Injective fun p : ℤ × ℤ ↦ (5 * p.2 + u + 10 * p.1, p.2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  rw [← hi.tsum_eq (f := fun p : ℤ × ℤ ↦ if (p.1 - 5 * p.2 - u) % 10 = 0 then g p else 0)]
  · refine tsum_congr fun p ↦ ?_
    have : (5 * p.2 + u + 10 * p.1 - 5 * p.2 - u) % 10 = 0 := by omega
    simp only [this, ↓reduceIte]
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    exact ⟨((p.1 - 5 * p.2 - u) / 10, p.2), by ext <;> simp only; omega⟩

/-- Symmetrisation: if `f(p) + f(−p) = V(p) + V(−p)` and `V` is `f + f∘neg` on `p₁ > 0` and `0`
elsewhere, then `V` is summable and `Σf = ΣV`. -/
lemma tsum_symm {f V : ℤ × ℤ → ℂ} (hf : Summable f) (h : ∀ p, f p + f (-p) = V p + V (-p))
    (hV : ∀ p, V p = if 0 < p.1 then f p + f (-p) else 0) :
    Summable V ∧ ∑' p, f p = ∑' p, V p := by
  have hfn : Summable fun p ↦ f (-p) := (Equiv.neg (ℤ × ℤ)).summable_iff.2 hf
  have hVs : Summable V := by
    have := (hf.add hfn).indicator {p : ℤ × ℤ | 0 < p.1}
    refine this.congr fun p ↦ ?_
    rw [hV p, Set.indicator_apply]
    rfl
  have hVn : Summable fun p ↦ V (-p) := (Equiv.neg (ℤ × ℤ)).summable_iff.2 hVs
  have e1 : ∑' p, f (-p) = ∑' p, f p := (Equiv.neg (ℤ × ℤ)).tsum_eq f
  have e2 : ∑' p, V (-p) = ∑' p, V p := (Equiv.neg (ℤ × ℤ)).tsum_eq V
  have e3 := hf.tsum_add hfn
  have e4 := hVs.tsum_add hVn
  rw [tsum_congr h, e4, e1, e2] at e3
  exact ⟨hVs, by linear_combination -e3 / 2⟩

/-- **Grouping into a `q`-series**: `Σ_p w(p)e(μ(p)τ) = Σ_n (Σ_{p∈Sₙ} w(p))e(nτ)` if the support of
`w` in each fibre `μ = n` lies in `Sₙ` and `μ = n` on `Sₙ`. -/
lemma tsum_fiber {w : ℤ × ℤ → ℂ} {μ : ℤ × ℤ → ℕ} (S : ℕ → Finset (ℤ × ℤ))
    (hS : ∀ p, w p ≠ 0 → p ∈ S (μ p)) (hμ : ∀ n, ∀ p ∈ S n, μ p = n) (τ : ℂ)
    (hs : Summable fun p ↦ w p * cexp (2 * π * I * τ * (μ p : ℂ))) :
    ∑' p, w p * cexp (2 * π * I * τ * (μ p : ℂ)) =
      ∑' n : ℕ, (∑ p ∈ S n, w p) * cexp (2 * π * I * τ * (n : ℂ)) := by
  set F : ℤ × ℤ → ℂ := fun p ↦ w p * cexp (2 * π * I * τ * (μ p : ℂ))
  have hs' : Summable fun c ↦ F (Equiv.sigmaFiberEquiv μ c) :=
    (Equiv.sigmaFiberEquiv μ).summable_iff.2 hs
  change ∑' p, F p = _
  rw [← (Equiv.sigmaFiberEquiv μ).tsum_eq, hs'.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  have e1 : ∀ c : {p // μ p = n}, F ((Equiv.sigmaFiberEquiv μ) ⟨n, c⟩) =
      w c * cexp (2 * π * I * τ * (n : ℂ)) := by
    rintro ⟨p, hp⟩
    simp only [F, Equiv.sigmaFiberEquiv_apply, hp]
  rw [tsum_congr e1, tsum_mul_right]
  congr 1
  rw [show (∑' c : {p // μ p = n}, w c) = ∑' c : ({p | μ p = n} : Set (ℤ × ℤ)), w c from rfl,
    tsum_subtype, tsum_eq_sum (s := S n)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Set.indicator_of_mem (by simpa using hμ n p hp)]
  · intro p hp
    rw [Set.indicator_apply]
    split_ifs with h
    · by_contra h'
      have := hS p h'
      rw [show μ p = n from h] at this
      exact hp this
    · rfl

end QSeries.Indefinite
