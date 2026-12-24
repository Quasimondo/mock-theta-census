module

public import QSeries.Indefinite.ShadowTen
import Mathlib.Tactic

/-!
# The shadow of the `ℚ(√5)` indefinite theta series: `ϑ̂ − ϑ = θ₄ × unary erfc-series`

For `A = diag(10, −2)`, `Q(r) = 5r₁² − r₂²`, `c₁ = (1/10, 1/2)`, `c₂ = (−1/10, 1/2)` and the
coordinates `r = (x/10, y/2)` one has `Q(r) = (x² − 5y²)/20`, `B(c₁, r) = (x − 5y)/10`,
`B(c₂, r) = −(x + 5y)/10` and `ρ^{c₁}(r√v) = E((x − 5y)√(v/20))`. For `u ∈ ℤ` put

  `Θ̂_u = (ϑ̂_{(u/10, 0),0} − ϑ̂_{((u+5)/10, 1/2),0})/2`,   `Θ_u` the same with `ϑ`
  (`Th5hat`, `Th5hol`),

i.e. `Θ_u = ½Σ_{x ≡ 5y + u (10)} (−1)^y (sgn(x − 5y) + sgn(x + 5y)) q^{(x² − 5y²)/20}`. For `u = 2`
and `u = 4` these are the completed functions `Θ̂_φ = θ₄φ̂₁₀`, `Θ̂_ψ = θ₄ψ̂₁₀` of v245 Theorem 265
(Step 1): their holomorphic parts are the norm-cone sums of v245 Lemma P332 (characteristics
`(1/5, 0)`, `(7/10, 1/2)` and `(2/5, 0)`, `(9/10, 1/2)`). With the unary series

  `H_{w₀}(τ) = Σ_{n∈ℤ} (−1)^n (sgn(5n + w₀) − E((5n + w₀)√(4v/5)))·q^{−(5n + w₀)²/5}`  (`H5`):

* `shadowFive_phi`: `Θ̂₂ − Θ₂ = θ₄·H₃`;
* `shadowFive_psi`: `Θ̂₄ − Θ₄ = θ₄·H₁`.

(`H₃ = −Σ_r (−1)^r sgn(5r − 2) erfc(|5r − 2|√(4πv/5)) q^{−(5r−2)²/5}`, the non-holomorphic part of
`φ̂₁₀` in v247, Step 1; similarly `H₁ = H₄` for `ψ̂₁₀`.)

Proof: as in `QSeries.Indefinite.ShadowTen`, `ϑ̂ − ϑ` is the sum over `(m, y) ∈ ℤ²` of
`(−1)^y (E − sgn)(t√(v/20)) q^{(x² − 5y²)/20}`, `x = 5y + t`, `t = u + 10m`, and
`x² − 5y² = 5(2y + t/2)² − t²/4`. For `t ≡ 0 (mod 4)`, `t = 4(5n + w₀)`, the sum over `y` is
`(−1)^{w₀+n}θ₄`; for `t ≡ 2 (mod 4)` it vanishes (the involution `y ↦ −t/2 − y` changes the sign
of `(−1)^y` and fixes the rest).
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

/-- `√v·(t/10)/√(1/5) = t·√(v/20)`. -/
lemma sqrt_scale5 (v t : ℝ) : √v * (t / 10) / √(-Qf 10 2 c5₁) = t * √(1 / 20 * v) := by
  have hQ : -Qf 10 2 c5₁ = 1 / 5 := by simp only [Qf, c5₁]; norm_num
  have h1 : √(1 / 5 : ℝ) * √(1 / 20) = 1 / 10 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 : ℝ) / 5 * (1 / 20) = (1 / 10) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : 0 < √(1 / 5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [hQ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 20), div_eq_iff h2.ne']
  linear_combination (-(t * √v)) * h1

/-- The correction term at `(x, y)`: `(E((x − 5y)√(v/20)) − sgn(x − 5y))·q^{(x²−5y²)/20}`. -/
def hT5 (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((erfE (((p.1 - 5 * p.2 : ℤ) : ℝ) * √(1 / 20 * τ.im)) -
    Real.sign ((p.1 - 5 * p.2 : ℤ) : ℝ) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * (((p.1 ^ 2 - 5 * p.2 ^ 2 : ℤ) : ℂ) / 20))

lemma dict5Q (x y : ℤ) :
    Qf 10 2 ((x : ℝ) / 10, (y : ℝ) / 2) = ((x ^ 2 - 5 * y ^ 2 : ℤ) : ℝ) / 20 := by
  simp only [Qf]; push_cast; ring

lemma corrTerm5₁ (u δ : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    corrTerm 10 2 c5₁ (char10 u δ) 0 τ n = hT5 τ (u + 10 * n.1, δ + 2 * n.2) := by
  rw [corrTerm, rhoC, lpt_char10]
  set x : ℤ := u + 10 * n.1
  set y : ℤ := δ + 2 * n.2
  have hB : Bf 10 2 c5₁ ((x : ℝ) / 10, (y : ℝ) / 2) = ((x - 5 * y : ℤ) : ℝ) / 10 := by
    simp only [Bf, c5₁]; push_cast; ring
  have h0 : Bf 10 2 ((x : ℝ) / 10, (y : ℝ) / 2) 0 = 0 := by simp [Bf]
  rw [hB, h0, dict5Q, sqrt_scale5, div_eq_inv_mul ((x - 5 * y : ℤ) : ℝ),
    sign_pos_mul (by norm_num)]
  simp only [hT5, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

lemma corrTerm5₂ (u δ : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    corrTerm 10 2 c5₂ (char10 u δ) 0 τ n = -hT5 τ (u + 10 * n.1, -(δ + 2 * n.2)) := by
  rw [corrTerm, rhoC, lpt_char10]
  set x : ℤ := u + 10 * n.1
  set y : ℤ := δ + 2 * n.2
  have hB : Bf 10 2 c5₂ ((x : ℝ) / 10, (y : ℝ) / 2) = -(((x - 5 * -y : ℤ) : ℝ) / 10) := by
    simp only [Bf, c5₂]; push_cast; ring
  have hQ2 : -Qf 10 2 c5₂ = -Qf 10 2 c5₁ := by simp only [Qf, c5₁, c5₂]; norm_num
  have h0 : Bf 10 2 ((x : ℝ) / 10, (y : ℝ) / 2) 0 = 0 := by simp [Bf]
  rw [hB, h0, dict5Q, hQ2, mul_neg, neg_div, sqrt_scale5, erfE_neg, Real.sign_neg,
    div_eq_inv_mul ((x - 5 * -y : ℤ) : ℝ), sign_pos_mul (by norm_num)]
  simp only [hT5, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

/-! ### `Θ̂_u`, `Θ_u` and the unary series -/

/-- `Θ̂_u = (ϑ̂_{(u/10,0),0} − ϑ̂_{((u+5)/10,1/2),0})/2` on `diag(10, −2)`, `c = (±1/10, 1/2)`. -/
def Th5hat (u : ℤ) (τ : ℂ) : ℂ :=
  (thetaHat 10 2 c5₁ c5₂ (char10 u 0) 0 τ - thetaHat 10 2 c5₁ c5₂ (char10 (u + 5) 1) 0 τ) / 2

/-- `Θ_u = (ϑ_{(u/10,0),0} − ϑ_{((u+5)/10,1/2),0})/2`, the holomorphic part of `Θ̂_u`. -/
def Th5hol (u : ℤ) (τ : ℂ) : ℂ :=
  (thetaHol 10 2 c5₁ c5₂ (char10 u 0) 0 τ - thetaHol 10 2 c5₁ c5₂ (char10 (u + 5) 1) 0 τ) / 2

/-- The term `(−1)^n (sgn t − E(t√(4v/5)))·q^{−t²/5}`, `t = 5n + w₀`, of `H_{w₀}`. -/
def H5Term (w0 : ℤ) (τ : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * ((Real.sign ((5 * n + w0 : ℤ) : ℝ) -
    erfE (((5 * n + w0 : ℤ) : ℝ) * √(4 / 5 * τ.im)) : ℝ) : ℂ) *
    cexp (-(2 * π * I * τ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5)))

/-- `H_{w₀}(τ) = Σ_n (−1)^n (sgn(5n + w₀) − E((5n + w₀)√(4v/5)))·q^{−(5n+w₀)²/5}`. -/
def H5 (w0 : ℤ) (τ : ℂ) : ℂ := ∑' n : ℤ, H5Term w0 τ n

lemma negCone5₁ : NegCone (10 : ℝ) 2 c5₁ := by exact_mod_cast negCone_c5₁

lemma negCone5₂ : NegCone (10 : ℝ) 2 c5₂ := by exact_mod_cast negCone_c5₂

/-- The shear `(n₁, n₂) ↦ (n₁ + n₂, n₂)`. -/
def shear1 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- `(m, y) ↦ (m + y, −y)`. -/
def refl5 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, -p.2)
  invFun p := (p.1 + p.2, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1) ^ k := by
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
  · rw [h.neg_one_zpow, h.neg.neg_one_zpow]

/-- `Θ̂_u − Θ_u` as a sum over `(m, y) ∈ ℤ²` of `(−1)^y` times the correction term at
`(5y + u + 10m, y)`. -/
lemma Th5_sub_eq (u : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * hT5 τ (5 * p.2 + u + 10 * p.1, p.2)) ∧
      Th5hat u τ - Th5hol u τ =
        ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * hT5 τ (5 * p.2 + u + 10 * p.1, p.2) := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e := fun v δ ↦ thetaHat_eq_hol_add h10 h2 negCone5₁ negCone5₂ (char10 v δ) 0 τ hτ
  have s1 := fun v δ ↦ summable_corrTerm h10 h2 negCone5₁.1 (char10 v δ) 0 τ hτ
  have s2 := fun v δ ↦ summable_corrTerm h10 h2 negCone5₂.1 (char10 v δ) 0 τ hτ
  set G : ℤ × ℤ → ℂ := fun p ↦ hT5 τ (5 * p.2 + u + 10 * p.1, p.2)
  have k0 : ∀ n : ℤ × ℤ, G (n.1, 2 * n.2) = corrTerm 10 2 c5₁ (char10 u 0) 0 τ (shear1 n) := by
    intro n; rw [corrTerm5₁]; simp only [G, shear1, Equiv.coe_fn_mk]; congr 2 <;> ring
  have k1 : ∀ n : ℤ × ℤ, G (n.1, 2 * n.2 + 1) =
      corrTerm 10 2 c5₁ (char10 (u + 5) 1) 0 τ (shear1 n) := by
    intro n; rw [corrTerm5₁]; simp only [G, shear1, Equiv.coe_fn_mk]; congr 2 <;> ring
  have hG0 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2) :=
    (shear1.summable_iff.2 (s1 u 0)).congr fun n ↦ (k0 n).symm
  have hG1 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2 + 1) :=
    (shear1.summable_iff.2 (s1 (u + 5) 1)).congr fun n ↦ (k1 n).symm
  obtain ⟨hs, hS⟩ := tsum_even_sub_odd hG0 hG1
  have c1 : thetaCorr 10 2 c5₁ (char10 u 0) 0 τ - thetaCorr 10 2 c5₁ (char10 (u + 5) 1) 0 τ =
      ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * G p := by
    rw [← hS, thetaCorr, thetaCorr, ← shear1.tsum_eq, ← shear1.tsum_eq (corrTerm _ _ _ _ _ _)]
    simp only [k0, k1]
  -- the `c₂`-series
  set G' : ℤ × ℤ → ℂ := fun p ↦ -hT5 τ (5 * p.2 + u + 10 * p.1, -p.2)
  have k0' : ∀ n : ℤ × ℤ, G' (n.1, 2 * n.2) =
      corrTerm 10 2 c5₂ (char10 u 0) 0 τ (shear1 n) := by
    intro n; rw [corrTerm5₂]; simp only [G', shear1, Equiv.coe_fn_mk]; congr 3 <;> ring
  have k1' : ∀ n : ℤ × ℤ, G' (n.1, 2 * n.2 + 1) =
      corrTerm 10 2 c5₂ (char10 (u + 5) 1) 0 τ (shear1 n) := by
    intro n; rw [corrTerm5₂]; simp only [G', shear1, Equiv.coe_fn_mk]; congr 3 <;> ring
  have hG0' : Summable fun n : ℤ × ℤ ↦ G' (n.1, 2 * n.2) :=
    (shear1.summable_iff.2 (s2 u 0)).congr fun n ↦ (k0' n).symm
  have hG1' : Summable fun n : ℤ × ℤ ↦ G' (n.1, 2 * n.2 + 1) :=
    (shear1.summable_iff.2 (s2 (u + 5) 1)).congr fun n ↦ (k1' n).symm
  obtain ⟨-, hS'⟩ := tsum_even_sub_odd hG0' hG1'
  have c2 : thetaCorr 10 2 c5₂ (char10 u 0) 0 τ - thetaCorr 10 2 c5₂ (char10 (u + 5) 1) 0 τ =
      -∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * G p := by
    rw [thetaCorr, thetaCorr, ← shear1.tsum_eq, ← shear1.tsum_eq (corrTerm _ _ _ _ _ _)]
    simp only [← k0', ← k1']
    rw [hS', ← tsum_neg, ← refl5.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp only [refl5, Equiv.coe_fn_mk, G', G, neg_neg, neg_one_zpow_neg, mul_neg]
    congr 4
    ring
  refine ⟨hs, ?_⟩
  rw [Th5hat, Th5hol, e u 0, e (u + 5) 1]
  linear_combination (1 / 2 : ℂ) * c1 - (1 / 2 : ℂ) * c2

/-- The class `t = u + 10(2n + j) ≡ 0 (mod 4)`, `t = 4(5n + w₀)`: the term is `θ₄`-term times
`H_{w₀}`-term. -/
lemma hT5_good {u j w0 : ℤ} (h : u + 10 * j = 4 * w0) (hw : Odd w0) (τ : ℂ) (p : ℤ × ℤ) :
    (-1 : ℂ) ^ p.1 * hT5 τ (5 * p.1 + u + 10 * (2 * p.2 + j), p.1) =
      th4Term τ (p.1 + (w0 + 5 * p.2)) * H5Term w0 τ p.2 := by
  obtain ⟨y, n⟩ := p
  obtain rfl : u = 4 * w0 - 10 * j := by linarith
  simp only [hT5, th4Term, H5Term]
  have h1 : 5 * y + (4 * w0 - 10 * j) + 10 * (2 * n + j) - 5 * y = 4 * (5 * n + w0) := by ring
  have h2 : (5 * y + (4 * w0 - 10 * j) + 10 * (2 * n + j)) ^ 2 - 5 * y ^ 2 =
      20 * (y + (w0 + 5 * n)) ^ 2 - 4 * (5 * n + w0) ^ 2 := by ring
  have h3 : Odd (y - (y + (w0 + 5 * n) + n)) := by
    have : y - (y + (w0 + 5 * n) + n) = -(w0 + 2 * (3 * n)) := by ring
    rw [this]; exact (hw.add_even (even_two_mul _)).neg
  rw [h1, h2, neg_one_zpow_of_odd h3, zpow_add₀ (by norm_num)]
  set W : ℤ := 5 * n + w0
  have hs : ((4 * W : ℤ) : ℝ) * √(1 / 20 * τ.im) = (W : ℝ) * √(4 / 5 * τ.im) := by
    rw [show (4 / 5 : ℝ) * τ.im = 4 ^ 2 * (1 / 20 * τ.im) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    push_cast; ring
  have hsg : Real.sign ((4 * W : ℤ) : ℝ) = Real.sign (W : ℝ) := by
    push_cast; exact sign_pos_mul (by norm_num) _
  have he : cexp (2 * π * I * τ * (((20 * (y + (w0 + 5 * n)) ^ 2 - 4 * W ^ 2 : ℤ) : ℂ) / 20)) =
      cexp (2 * π * I * τ * ((y + (w0 + 5 * n) : ℤ) : ℂ) ^ 2) *
        cexp (-(2 * π * I * τ * ((W : ℂ) ^ 2 / 5))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hs, hsg, he]
  push_cast
  ring

/-- The class `t = u + 10(2n + i) ≡ 2 (mod 4)`, `t = 2(o + 10n)` with `o` odd, contributes `0`. -/
lemma tsum_hT5_bad {u i o : ℤ} (h : u + 10 * i = 2 * o) (ho : Odd o) (τ : ℂ) :
    ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.1 * hT5 τ (5 * p.1 + u + 10 * (2 * p.2 + i), p.1) = 0 := by
  obtain rfl : u = 2 * o - 10 * i := by linarith
  set f : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.1 * hT5 τ (5 * p.1 + (2 * o - 10 * i) +
    10 * (2 * p.2 + i), p.1)
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (-(o + 10 * p.2) - p.1, p.2)
      invFun := fun p ↦ (-(o + 10 * p.2) - p.1, p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  have hf : ∀ p, f (σ p) = -f p := by
    rintro ⟨y, n⟩
    simp only [f, σ, Equiv.coe_fn_mk, hT5]
    have h1 : 5 * (-(o + 10 * n) - y) + (2 * o - 10 * i) + 10 * (2 * n + i) -
        5 * (-(o + 10 * n) - y) = 5 * y + (2 * o - 10 * i) + 10 * (2 * n + i) - 5 * y := by ring
    have h2 : (5 * (-(o + 10 * n) - y) + (2 * o - 10 * i) + 10 * (2 * n + i)) ^ 2 -
        5 * (-(o + 10 * n) - y) ^ 2 =
        (5 * y + (2 * o - 10 * i) + 10 * (2 * n + i)) ^ 2 - 5 * y ^ 2 := by ring
    have h3 : Odd ((-(o + 10 * n) - y) - y) := by
      have : (-(o + 10 * n) - y) - y = -(o + 2 * (5 * n + y)) := by ring
      rw [this]; exact (ho.add_even (even_two_mul _)).neg
    rw [h1, h2, neg_one_zpow_of_odd h3]
    ring
  have e : ∑' p, f p = -∑' p, f p := by
    rw [← tsum_neg, ← σ.tsum_eq]; exact tsum_congr hf
  have : (2 : ℂ) * ∑' p, f p = 0 := by linear_combination e
  simpa using this

/-- The parity classes of a summable function on `ℤ²` are summable. -/
lemma summable_classes {A : ℤ × ℤ → ℂ} (hA : Summable A) :
    Summable (fun n : ℤ × ℤ ↦ A (n.1, 2 * n.2 + 0)) ∧
      Summable (fun n : ℤ × ℤ ↦ A (n.1, 2 * n.2 + 1)) := by
  have hc : Summable (A ∘ evenOddEquiv2) := evenOddEquiv2.summable_iff.2 hA
  have h0 : Summable ((A ∘ evenOddEquiv2) ∘ Sum.inl) := hc.comp_injective Sum.inl_injective
  have h1 : Summable ((A ∘ evenOddEquiv2) ∘ Sum.inr) := hc.comp_injective Sum.inr_injective
  refine ⟨h0.congr fun n ↦ ?_, h1.congr fun n ↦ ?_⟩
  · simp only [Function.comp_apply, evenOddEquiv2_inl, add_zero]
  · simp only [Function.comp_apply, evenOddEquiv2_inr]

/-- Splitting a sum over `ℤ²` by the parity of the second coordinate, for summable `A`. -/
lemma tsum_split_even_odd {A : ℤ × ℤ → ℂ} (hA : Summable A) :
    ∑' p, A p = ∑' n : ℤ × ℤ, A (n.1, 2 * n.2 + 0) + ∑' n : ℤ × ℤ, A (n.1, 2 * n.2 + 1) := by
  obtain ⟨h0, h1⟩ := summable_classes hA
  simp only [add_zero] at h0 ⊢
  exact (summable_even_odd h0 h1).2.symm

/-- `Θ̂_u − Θ_u = θ₄·H_{w₀}` for the two classes `u + 10j = 4w₀`, `u + 10i = 2o`
(`{i, j} = {0, 1}`, `w₀`, `o` odd). -/
lemma Th5_shadow {u i j w0 o : ℤ} (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (hj : u + 10 * j = 4 * w0) (hw : Odd w0) (hi : u + 10 * i = 2 * o) (ho : Odd o)
    (τ : ℂ) (hτ : 0 < τ.im) : Th5hat u τ - Th5hol u τ = th4 τ * H5 w0 τ := by
  obtain ⟨hs, h⟩ := Th5_sub_eq u τ hτ
  set A : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.1 * hT5 τ (5 * p.1 + u + 10 * p.2, p.1)
  have hA : Summable A := ((Equiv.prodComm ℤ ℤ).summable_iff.2 hs).congr fun p ↦ rfl
  have e1 : ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * hT5 τ (5 * p.2 + u + 10 * p.1, p.2) = ∑' p, A p :=
    ((Equiv.prodComm ℤ ℤ).tsum_eq _).symm.trans (tsum_congr fun p ↦ rfl)
  have hgood : ∑' n : ℤ × ℤ, A (n.1, 2 * n.2 + j) = th4 τ * H5 w0 τ := by
    have hsj : Summable fun n : ℤ × ℤ ↦ A (n.1, 2 * n.2 + j) := by
      rcases hij with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (summable_classes hA).2
      · exact (summable_classes hA).1
    have hF := hsj.congr (hT5_good hj hw τ)
    rw [tsum_congr (hT5_good hj hw τ), th4, H5]
    exact tsum_mul_shift _ _ (fun n ↦ w0 + 5 * n) hF
  have hbad : ∑' n : ℤ × ℤ, A (n.1, 2 * n.2 + i) = 0 := tsum_hT5_bad hi ho τ
  rw [h, e1, tsum_split_even_odd hA]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hbad, hgood, zero_add]
  · rw [hbad, hgood, add_zero]

/-- **The shadow of `θ₄φ₁₀`** (v245 Theorem 265, Step 1; v247 Theorem 269, Step 1):
`Θ̂₂ − Θ₂ = θ₄·H₃`, i.e. the non-holomorphic part of the completion `Θ̂_φ` of `θ₄q^{1/5}φ₁₀` is
`θ₄(τ)·Σ_n (−1)^n (sgn(5n + 3) − E((5n + 3)√(4v/5)))·q^{−(5n+3)²/5}`. -/
theorem shadowFive_phi (τ : ℂ) (hτ : 0 < τ.im) : Th5hat 2 τ - Th5hol 2 τ = th4 τ * H5 3 τ :=
  Th5_shadow (i := 0) (j := 1) (o := 1) (Or.inl ⟨rfl, rfl⟩) (by norm_num) (by decide)
    (by norm_num) odd_one τ hτ

/-- **The shadow of `θ₄ψ₁₀`**: `Θ̂₄ − Θ₄ = θ₄·H₁`. -/
theorem shadowFive_psi (τ : ℂ) (hτ : 0 < τ.im) : Th5hat 4 τ - Th5hol 4 τ = th4 τ * H5 1 τ :=
  Th5_shadow (i := 1) (j := 0) (o := 7) (Or.inr ⟨rfl, rfl⟩) (by norm_num) odd_one
    (by norm_num) (by decide) τ hτ

end QSeries.Indefinite
