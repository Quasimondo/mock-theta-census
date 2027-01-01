module

public import QSeries.Indefinite.ThetaHol
import Mathlib.Tactic

/-!
# The shadow of the `ℚ(√10)` indefinite theta series: `ϑ̂ − ϑ = θ₄ × unary erfc-series`

For `A = diag(20, −8)`, `Q(r) = 10r₁² − 4r₂²`, `c₁ = (3/20, 1/4)`, `c₂ = (−3/20, 1/4)` and the
coordinates `r = (x/10, y/2)` one has `Q(r) = (x² − 10y²)/10`, `B(c₁, r) = (3x − 10y)/10`,
`B(c₂, r) = −(3x + 10y)/10` and `ρ^{c₁}(r√v) = E((3x − 10y)√(2v/5))`. For `u ∈ ℤ` put
`a_δ = (u/10, δ/2)` (`char10`) and

  `F̂_u = (ϑ̂_{a₀,0} − ϑ̂_{a₁,0})/2`,   `F_u = (ϑ_{a₀,0} − ϑ_{a₁,0})/2`      (`F10hat`, `F10hol`),

i.e. `F_u = ½Σ_{x≡u (10), y∈ℤ} (−1)^y (sgn(3x − 10y) + sgn(3x + 10y)) q^{(x² − 10y²)/10}`: for
`u = 1` and `u = −3` these are the right-hand sides `RHS_φ`, `RHS_ψ` of v247 Theorem 269
(Step 2). With `θ₄(τ) = Σ (−1)^k q^{k²}` (`th4`) and the unary series

  `G_{u₀}(τ) = Σ_{s∈ℤ} (sgn(10s + u₀) − E((10s + u₀)√(2v/5)))·q^{−(10s + u₀)²/10}`  (`G10`)

(`sgn(t) − E(t√(2v/5)) = sgn(t)·erfc(|t|√(2πv/5))`):

* `shadowTen_phi`: `F̂₁ − F₁ = θ₄·G₃`;
* `shadowTen_psi`: `F̂₋₃ − F₋₃ = θ₄·G₁`.

The proof (v247, Step 2 of the proof of Theorem 269): `ϑ̂ − ϑ` is the difference of the two
correction series (`thetaHat_eq_hol_add`); the `c₂`-series is the `c₁`-series reflected in
`y ↦ −y`, the two characteristics combine to the sum over all `y` with the sign `(−1)^y`
(`tsum_even_sub_odd`), and the substitution `x = 10k + 1`, `y = 3k − s` (resp. `x = 10k − 3`,
`y = 3k − 1 − s`) gives `3x − 10y = 10s + 3` (resp. `10s + 1`),
`x² − 10y² = 10(k + 3s + 1)² − (10s + 3)²` (resp. `10(k + 3s)² − (10s + 1)²`) and
`(−1)^y = −(−1)^{k+3s+1}` (resp. `−(−1)^{k+3s}`), so that the sum over `k` is `θ₄`
(`tsum_mul_shift`).
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

/-! ### `θ₄` -/

/-- The term `(−1)^k q^{k²}` of `θ₄`. -/
def th4Term (τ : ℂ) (k : ℤ) : ℂ := (-1 : ℂ) ^ k * cexp (2 * π * I * τ * (k : ℂ) ^ 2)

/-- `θ₄(τ) = Σ_{k∈ℤ} (−1)^k q^{k²}`, `q = e^{2πiτ}`. -/
def th4 (τ : ℂ) : ℂ := ∑' k : ℤ, th4Term τ k

lemma norm_th4Term (τ : ℂ) (k : ℤ) : ‖th4Term τ k‖ = rexp (-π * (2 * τ.im) * (1 * k + 0) ^ 2) := by
  rw [th4Term, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  congr 1
  have : (2 * π * I * τ * (k : ℂ) ^ 2).re = -2 * π * τ.im * (k : ℝ) ^ 2 := by
    simp [pow_two]
  rw [this]; ring

lemma summable_th4Term (τ : ℂ) (hτ : 0 < τ.im) : Summable (th4Term τ) :=
  Summable.of_norm ((summable_gauss1 (by linarith) one_ne_zero 0).congr fun k ↦
    (norm_th4Term τ k).symm)

/-- `(−1)^a = −(−1)^b` for `a − b` odd. -/
lemma neg_one_zpow_of_odd {a b : ℤ} (h : Odd (a - b)) : (-1 : ℂ) ^ a = -(-1 : ℂ) ^ b := by
  have e : a = b + (a - b) := by ring
  rw [e, zpow_add₀ (by norm_num), h.neg_one_zpow]
  ring

/-! ### The lattice `diag(20, −8)` in the coordinates `(x/10, y/2)` -/

/-- The characteristic `(u/10, δ/2)`. -/
def char10 (u δ : ℤ) : ℝ × ℝ := ((u : ℝ) / 10, (δ : ℝ) / 2)

lemma lpt_char10 (u δ : ℤ) (n : ℤ × ℤ) :
    lpt (char10 u δ) n = (((u + 10 * n.1 : ℤ) : ℝ) / 10, ((δ + 2 * n.2 : ℤ) : ℝ) / 2) := by
  simp only [lpt, char10]
  ext <;> simp <;> ring

/-- `√v·(t/10)/√(1/40) = t·√(2v/5)`. -/
lemma sqrt_scale10 (v t : ℝ) : √v * (t / 10) / √(-Qf 20 8 c10₁) = t * √(2 / 5 * v) := by
  have hQ : -Qf 20 8 c10₁ = 1 / 40 := by simp only [Qf, c10₁]; norm_num
  have h1 : √(1 / 40 : ℝ) * √(2 / 5) = 1 / 10 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 : ℝ) / 40 * (2 / 5) = (1 / 10) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : 0 < √(1 / 40 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [hQ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 5), div_eq_iff h2.ne']
  linear_combination (-(t * √v)) * h1

/-- The correction term at `(x, y)`: `(E((3x − 10y)√(2v/5)) − sgn(3x − 10y))·q^{(x²−10y²)/10}`. -/
def hT10 (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((erfE (((3 * p.1 - 10 * p.2 : ℤ) : ℝ) * √(2 / 5 * τ.im)) -
    Real.sign ((3 * p.1 - 10 * p.2 : ℤ) : ℝ) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * (((p.1 ^ 2 - 10 * p.2 ^ 2 : ℤ) : ℂ) / 10))

lemma dict10Q (x y : ℤ) :
    Qf 20 8 ((x : ℝ) / 10, (y : ℝ) / 2) = ((x ^ 2 - 10 * y ^ 2 : ℤ) : ℝ) / 10 := by
  simp only [Qf]; push_cast; ring

lemma corrTerm10₁ (u δ : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    corrTerm 20 8 c10₁ (char10 u δ) 0 τ n = hT10 τ (u + 10 * n.1, δ + 2 * n.2) := by
  rw [corrTerm, rhoC, lpt_char10]
  set x : ℤ := u + 10 * n.1
  set y : ℤ := δ + 2 * n.2
  have hB : Bf 20 8 c10₁ ((x : ℝ) / 10, (y : ℝ) / 2) = ((3 * x - 10 * y : ℤ) : ℝ) / 10 := by
    simp only [Bf, c10₁]; push_cast; ring
  have h0 : Bf 20 8 ((x : ℝ) / 10, (y : ℝ) / 2) 0 = 0 := by simp [Bf]
  rw [hB, h0, dict10Q, sqrt_scale10, div_eq_inv_mul ((3 * x - 10 * y : ℤ) : ℝ),
    sign_pos_mul (by norm_num)]
  simp only [hT10, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

lemma corrTerm10₂ (u δ : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    corrTerm 20 8 c10₂ (char10 u δ) 0 τ n = -hT10 τ (u + 10 * n.1, -(δ + 2 * n.2)) := by
  rw [corrTerm, rhoC, lpt_char10]
  set x : ℤ := u + 10 * n.1
  set y : ℤ := δ + 2 * n.2
  have hB : Bf 20 8 c10₂ ((x : ℝ) / 10, (y : ℝ) / 2) = -(((3 * x - 10 * -y : ℤ) : ℝ) / 10) := by
    simp only [Bf, c10₂]; push_cast; ring
  have hQ2 : -Qf 20 8 c10₂ = -Qf 20 8 c10₁ := by simp only [Qf, c10₁, c10₂]; norm_num
  have h0 : Bf 20 8 ((x : ℝ) / 10, (y : ℝ) / 2) 0 = 0 := by simp [Bf]
  rw [hB, h0, dict10Q, hQ2, mul_neg, neg_div, sqrt_scale10, erfE_neg, Real.sign_neg,
    div_eq_inv_mul ((3 * x - 10 * -y : ℤ) : ℝ), sign_pos_mul (by norm_num)]
  simp only [hT10, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

/-! ### `F̂_u`, `F_u` and the unary series -/

/-- `F̂_u = (ϑ̂_{(u/10,0),0} − ϑ̂_{(u/10,1/2),0})/2` on `diag(20, −8)` with `c = (±3/20, 1/4)`. -/
def F10hat (u : ℤ) (τ : ℂ) : ℂ :=
  (thetaHat 20 8 c10₁ c10₂ (char10 u 0) 0 τ - thetaHat 20 8 c10₁ c10₂ (char10 u 1) 0 τ) / 2

/-- `F_u = (ϑ_{(u/10,0),0} − ϑ_{(u/10,1/2),0})/2`, the holomorphic part of `F̂_u`. -/
def F10hol (u : ℤ) (τ : ℂ) : ℂ :=
  (thetaHol 20 8 c10₁ c10₂ (char10 u 0) 0 τ - thetaHol 20 8 c10₁ c10₂ (char10 u 1) 0 τ) / 2

/-- The term `(sgn t − E(t√(2v/5)))·q^{−t²/10}`, `t = 10s + u₀`, of `G_{u₀}`. -/
def G10Term (u0 : ℤ) (τ : ℂ) (s : ℤ) : ℂ :=
  ((Real.sign ((10 * s + u0 : ℤ) : ℝ) - erfE (((10 * s + u0 : ℤ) : ℝ) * √(2 / 5 * τ.im)) : ℝ) : ℂ) *
    cexp (-(2 * π * I * τ * (((10 * s + u0 : ℤ) : ℂ) ^ 2 / 10)))

/-- `G_{u₀}(τ) = Σ_s (sgn(10s + u₀) − E((10s + u₀)√(2v/5)))·q^{−(10s+u₀)²/10}`. -/
def G10 (u0 : ℤ) (τ : ℂ) : ℂ := ∑' s : ℤ, G10Term u0 τ s

lemma negCone10₁ : NegCone (20 : ℝ) 8 c10₁ := by exact_mod_cast negCone_c10₁

lemma negCone10₂ : NegCone (20 : ℝ) 8 c10₂ := by exact_mod_cast negCone_c10₂

/-- `F̂_u − F_u` as a sum over `(k, y) ∈ ℤ²` of `(−1)^y` times the correction term at
`(10k + u, y)`. -/
lemma F10_sub_eq (u : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * hT10 τ (u + 10 * p.1, p.2)) ∧
      F10hat u τ - F10hol u τ = ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * hT10 τ (u + 10 * p.1, p.2) := by
  have h20 : (0 : ℝ) < 20 := by norm_num
  have h8 : (0 : ℝ) < 8 := by norm_num
  have e := fun δ ↦ thetaHat_eq_hol_add h20 h8 negCone10₁ negCone10₂ (char10 u δ) 0 τ hτ
  have s1 := fun δ ↦ summable_corrTerm h20 h8 negCone10₁.1 (char10 u δ) 0 τ hτ
  have s2 := fun δ ↦ summable_corrTerm h20 h8 negCone10₂.1 (char10 u δ) 0 τ hτ
  set G : ℤ × ℤ → ℂ := fun p ↦ hT10 τ (u + 10 * p.1, p.2)
  have hG0 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2) :=
    (s1 0).congr fun n ↦ by rw [corrTerm10₁]; simp [G]
  have hG1 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2 + 1) :=
    (s1 1).congr fun n ↦ by rw [corrTerm10₁]; simp [G, add_comm]
  obtain ⟨hs, hS⟩ := tsum_even_sub_odd hG0 hG1
  have c1 : thetaCorr 20 8 c10₁ (char10 u 0) 0 τ - thetaCorr 20 8 c10₁ (char10 u 1) 0 τ =
      ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * G p := by
    rw [← hS, thetaCorr, thetaCorr]
    congr 1
    · exact tsum_congr fun n ↦ by rw [corrTerm10₁]; simp [G]
    · exact tsum_congr fun n ↦ by rw [corrTerm10₁]; simp [G, add_comm]
  -- the `c₂`-series, reflected in `y ↦ −y`
  set G' : ℤ × ℤ → ℂ := fun p ↦ -G (p.1, -p.2)
  have hG0' : Summable fun n : ℤ × ℤ ↦ G' (n.1, 2 * n.2) :=
    (s2 0).congr fun n ↦ by rw [corrTerm10₂]; simp [G', G]
  have hG1' : Summable fun n : ℤ × ℤ ↦ G' (n.1, 2 * n.2 + 1) :=
    (s2 1).congr fun n ↦ by rw [corrTerm10₂]; simp [G', G, add_comm]
  obtain ⟨-, hS'⟩ := tsum_even_sub_odd hG0' hG1'
  have c2 : thetaCorr 20 8 c10₂ (char10 u 0) 0 τ - thetaCorr 20 8 c10₂ (char10 u 1) 0 τ =
      -∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * G p := by
    rw [thetaCorr, thetaCorr]
    have a1 : ∑' n, corrTerm 20 8 c10₂ (char10 u 0) 0 τ n = ∑' n : ℤ × ℤ, G' (n.1, 2 * n.2) :=
      tsum_congr fun n ↦ by rw [corrTerm10₂]; simp [G', G]
    have a2 : ∑' n, corrTerm 20 8 c10₂ (char10 u 1) 0 τ n =
        ∑' n : ℤ × ℤ, G' (n.1, 2 * n.2 + 1) :=
      tsum_congr fun n ↦ by rw [corrTerm10₂]; simp [G', G, add_comm]
    rw [a1, a2, hS', ← tsum_neg]
    rw [← (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    have hp : (-1 : ℂ) ^ (-p.2) = (-1) ^ p.2 := by
      rcases Int.even_or_odd p.2 with h | h
      · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
      · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq,
      Equiv.neg_apply, G', neg_neg, hp, mul_neg]
  refine ⟨hs, ?_⟩
  rw [F10hat, F10hol, e 0, e 1]
  linear_combination (1 / 2 : ℂ) * c1 - (1 / 2 : ℂ) * c2

/-- The substitution `(k, s) ↦ (k, 3k + w − s)` of `ℤ²`. -/
def shear10 (w : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, 3 * p.1 + w - p.2)
  invFun p := (p.1, 3 * p.1 + w - p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The term of `F̂_u − F_u` after the substitution `x = 10k + u`, `y = 3k + w − s`. -/
lemma hT10_shear {u : ℤ} (hu : Odd u) (w : ℤ) (τ : ℂ) (p : ℤ × ℤ) :
    (-1 : ℂ) ^ (shear10 w p).2 * hT10 τ (u + 10 * (shear10 w p).1, (shear10 w p).2) =
      th4Term τ (p.1 + (3 * p.2 + (u - 3 * w))) * G10Term (3 * u - 10 * w) τ p.2 := by
  obtain ⟨k, s⟩ := p
  simp only [shear10, Equiv.coe_fn_mk, hT10, th4Term, G10Term]
  have h1 : 3 * (u + 10 * k) - 10 * (3 * k + w - s) = 10 * s + (3 * u - 10 * w) := by ring
  have h2 : (u + 10 * k) ^ 2 - 10 * (3 * k + w - s) ^ 2 =
      10 * (k + (3 * s + (u - 3 * w))) ^ 2 - (10 * s + (3 * u - 10 * w)) ^ 2 := by ring
  have h3 : Odd ((3 * k + w - s) - (k + (3 * s + (u - 3 * w)))) := by
    have : (3 * k + w - s) - (k + (3 * s + (u - 3 * w))) = 2 * (k + 2 * w - 2 * s) - u := by
      ring
    rw [this]
    exact Even.sub_odd (even_two_mul _) hu
  rw [h1, h2, neg_one_zpow_of_odd h3]
  set t : ℤ := 10 * s + (3 * u - 10 * w)
  set j : ℤ := k + (3 * s + (u - 3 * w))
  have he : cexp (2 * π * I * τ * (((10 * j ^ 2 - t ^ 2 : ℤ) : ℂ) / 10)) =
      cexp (2 * π * I * τ * (j : ℂ) ^ 2) * cexp (-(2 * π * I * τ * ((t : ℂ) ^ 2 / 10))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he]
  push_cast
  ring

/-- `F̂_u − F_u = θ₄·G_{3u−10w}` for odd `u` and any `w`. -/
theorem F10_shadow {u : ℤ} (hu : Odd u) (w : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    F10hat u τ - F10hol u τ = th4 τ * G10 (3 * u - 10 * w) τ := by
  obtain ⟨hs, h⟩ := F10_sub_eq u τ hτ
  set f : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.2 * hT10 τ (u + 10 * p.1, p.2) with hf
  have hs' : Summable fun p ↦ f (shear10 w p) := (shear10 w).summable_iff.2 hs
  have hF : Summable fun p : ℤ × ℤ ↦
      th4Term τ (p.1 + (3 * p.2 + (u - 3 * w))) * G10Term (3 * u - 10 * w) τ p.2 :=
    hs'.congr (hT10_shear hu w τ)
  rw [h, ← (shear10 w).tsum_eq f, tsum_congr (hT10_shear hu w τ), th4, G10]
  exact tsum_mul_shift _ _ (fun s ↦ 3 * s + (u - 3 * w)) hF

/-- **The shadow of `RHS_φ`** (v247 Theorem 269, Step 2): `F̂₁ − F₁ = θ₄·G₃`, i.e.
`½Σ_{x≡1 (10)} (−1)^y (E − sgn)(…)q^{(x²−10y²)/10} =
θ₄(τ)·Σ_s (sgn − E)(10s + 3)·q^{−(10s+3)²/10}`. -/
theorem shadowTen_phi (τ : ℂ) (hτ : 0 < τ.im) : F10hat 1 τ - F10hol 1 τ = th4 τ * G10 3 τ := by
  simpa using F10_shadow (u := 1) odd_one 0 τ hτ

/-- **The shadow of `RHS_ψ`** (v247 Theorem 269, Step 2): `F̂₋₃ − F₋₃ = θ₄·G₁`. -/
theorem shadowTen_psi (τ : ℂ) (hτ : 0 < τ.im) :
    F10hat (-3) τ - F10hol (-3) τ = th4 τ * G10 1 τ := by
  have := F10_shadow (u := -3) (by decide) (-1) τ hτ
  norm_num at this
  exact this

end QSeries.Indefinite
