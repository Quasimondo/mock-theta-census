module

public import QSeries.Indefinite.ThetaHatInstances
import Mathlib.Tactic

/-!
# The holomorphic indefinite theta function and the decomposition `ϑ̂ = ϑ + corrections`

For `A = diag(N₁, −N₂)` (`N₁, N₂ > 0`) and `c₁, c₂` with `Q(cᵢ) < 0`, Zwegers' holomorphic
indefinite theta function (thesis, §2.2) is

  `ϑ^{c₁,c₂}_{a,b}(τ) = Σ_{r∈a+ℤ²} (sgn B(c₁, r) − sgn B(c₂, r))·q^{Q(r)}·e(B(r, b))`

(`thetaHol`, with `Real.sign`, so `sgn 0 = 0`). For a single `c` with `Q(c) < 0` the
correction series

  `Σ_{r∈a+ℤ²} (ρ^c(r√v) − sgn B(c, r))·q^{Q(r)}·e(B(r, b))`      (`thetaCorr`)

converges absolutely: `|ρ^c − sgn| ≤ e^{−πvB(c,r)²/(−Q(c))}` and
`2Q(r) + B(c, r)²/(−Q(c))` is a positive definite form (it is `2Q(r_⊥) + B(c, r)²/(−2Q(c))`
for the decomposition `r = λc + r_⊥` along `c` and `c^⊥`; `corr_quad_lower`). Hence

* `summable_norm_corrTerm`: absolute convergence of `thetaCorr`;
* `thetaHat_eq_hol_add`: `ϑ̂^{c₁,c₂}_{a,b} = ϑ^{c₁,c₂}_{a,b} + Σ(ρ^{c₁} − sgn B(c₁,·)) −
  Σ(ρ^{c₂} − sgn B(c₂,·))`, and `summable_norm_thetaHolTerm`: the holomorphic series
  converges absolutely for all `c₁, c₂` in the negative cone (Zwegers, Prop. 2.4, where
  `B(c₁, c₂) < 0` holds automatically for `c₁, c₂` in the component `c₂ > 0`).

The decomposition of the correction series into a unary erfc-series times a unary theta series
(along `c` and `c^⊥`) depends on the index of `ℤc ⊕ (ℤ² ∩ c^⊥)` in `ℤ²` and is carried out for the
instances in `QSeries.Indefinite.ShadowTen` and `QSeries.Indefinite.ShadowFive`; the general
tools for it are here: `summable_even_odd`, `tsum_even_sub_odd` (splitting a sum over `ℤ²` by the
parity of the second coordinate), `tsum_mul_shift` (a sum over `ℤ²` of `f(k + φ(s))·g(s)` is
`(Σf)(Σg)`).
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

section Def

variable (N1 N2 : ℝ)

/-- The term `(sgn B(c₁, r) − sgn B(c₂, r))·q^{Q(r)}·e(B(r, b))`, `r = a + n`. -/
def thetaHolTerm (c1 c2 a b : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ℂ :=
  ((Real.sign (Bf N1 N2 c1 (lpt a n)) - Real.sign (Bf N1 N2 c2 (lpt a n)) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) * cexp (2 * π * I * Bf N1 N2 (lpt a n) b)

/-- **Zwegers' holomorphic indefinite theta function** `ϑ^{c₁,c₂}_{a,b}(τ)`. -/
def thetaHol (c1 c2 a b : ℝ × ℝ) (τ : ℂ) : ℂ := ∑' n, thetaHolTerm N1 N2 c1 c2 a b τ n

/-- The term `(ρ^c(r√v) − sgn B(c, r))·q^{Q(r)}·e(B(r, b))`, `r = a + n`. -/
def corrTerm (c a b : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ℂ :=
  ((rhoC N1 N2 c τ.im (lpt a n) - Real.sign (Bf N1 N2 c (lpt a n)) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) * cexp (2 * π * I * Bf N1 N2 (lpt a n) b)

/-- The correction series `Σ_{r∈a+ℤ²} (ρ^c(r√v) − sgn B(c, r))·q^{Q(r)}·e(B(r, b))`. -/
def thetaCorr (c a b : ℝ × ℝ) (τ : ℂ) : ℂ := ∑' n, corrTerm N1 N2 c a b τ n

end Def

variable {N1 N2 : ℝ}

/-- `2Q(r) + B(c, r)²/(−Q(c))` is positive definite for `Q(c) < 0`. -/
lemma corr_quad_lower (hN1 : 0 < N1) (hN2 : 0 < N2) {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0) :
    ∃ δ > 0, ∀ r : ℝ × ℝ,
      δ * (r.1 ^ 2 + r.2 ^ 2) ≤ 2 * Qf N1 N2 r + Bf N1 N2 c r ^ 2 / (-Qf N1 N2 c) := by
  set k := -Qf N1 N2 c with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  have hkd : 2 * k = N2 * c.2 ^ 2 - N1 * c.1 ^ 2 := by rw [hk, Qf]; ring
  set A := N1 + N1 ^ 2 * c.1 ^ 2 / k
  set Bc := -(N1 * N2 * c.1 * c.2) / k
  set C := -N2 + N2 ^ 2 * c.2 ^ 2 / k
  have hA : 0 < A := by positivity
  have hC : 0 < C := by
    have h1 : 0 < N1 * c.1 ^ 2 + N2 * c.2 ^ 2 := by nlinarith [sq_nonneg c.1]
    have : N2 < N2 ^ 2 * c.2 ^ 2 / k := by
      rw [lt_div_iff₀ hk0]; nlinarith
    linarith
  have hdet : A * C - Bc ^ 2 = N1 * N2 := by
    simp only [A, Bc, C]
    rw [hk]
    have hq0 : Qf N1 N2 c ≠ 0 := hc.ne
    field_simp
    simp only [Qf]
    ring
  have hpd : PD A Bc C := ⟨hA, hC, by nlinarith⟩
  refine ⟨N1 * N2 / (A + C), by positivity, fun r ↦ ?_⟩
  have h := hpd.lower r.1 r.2
  rw [hdet] at h
  refine h.trans_eq ?_
  simp only [A, Bc, C, Qf, Bf]
  field_simp
  ring

lemma norm_cexp_two_pi_I_real (x : ℝ) : ‖cexp (2 * π * I * x)‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma norm_cexp_tau_real (τ : ℂ) (x : ℝ) :
    ‖cexp (2 * π * I * τ * x)‖ = rexp (-2 * π * τ.im * x) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- The bound `‖(ρ^c − sgn)·q^{Q(r)}e(B(r,b))‖ ≤ e^{−πv(2Q(r) + B(c,r)²/(−Q(c)))}`. -/
lemma norm_corrTerm_le {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0) (a b : ℝ × ℝ) (τ : ℂ)
    (hτ : 0 < τ.im) (n : ℤ × ℤ) :
    ‖corrTerm N1 N2 c a b τ n‖ ≤ rexp (-π * τ.im * (2 * Qf N1 N2 (lpt a n) +
      Bf N1 N2 c (lpt a n) ^ 2 / (-Qf N1 N2 c))) := by
  rw [corrTerm, norm_mul, norm_mul, norm_cexp_two_pi_I_real, norm_cexp_tau_real, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have h := rhoC_sub_sign_le N1 N2 hc hτ (lpt a n)
  calc |rhoC N1 N2 c τ.im (lpt a n) - Real.sign (Bf N1 N2 c (lpt a n))| *
        rexp (-2 * π * τ.im * Qf N1 N2 (lpt a n)) ≤
      rexp (-π * (τ.im * Bf N1 N2 c (lpt a n) ^ 2 / (-Qf N1 N2 c))) *
        rexp (-2 * π * τ.im * Qf N1 N2 (lpt a n)) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **Absolute convergence of the correction series** for `Q(c) < 0`. -/
theorem summable_norm_corrTerm (hN1 : 0 < N1) (hN2 : 0 < N2) {c : ℝ × ℝ}
    (hc : Qf N1 N2 c < 0) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖corrTerm N1 N2 c a b τ n‖ := by
  obtain ⟨δ, hδ, hq⟩ := corr_quad_lower hN1 hN2 hc
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_gauss2 (mul_pos hτ hδ) one_ne_zero one_ne_zero a.1 a.2)
  refine (norm_corrTerm_le hc a b τ hτ n).trans ?_
  apply Real.exp_le_exp.2
  have h := hq (lpt a n)
  have e : (lpt a n).1 ^ 2 + (lpt a n).2 ^ 2 = (1 * n.1 + a.1) ^ 2 + (1 * n.2 + a.2) ^ 2 := by
    simp only [lpt, Prod.fst_add, Prod.snd_add]; ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h (mul_nonneg pi_pos.le hτ.le)
  nlinarith

lemma summable_corrTerm (hN1 : 0 < N1) (hN2 : 0 < N2) {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0)
    (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) : Summable (corrTerm N1 N2 c a b τ) :=
  (summable_norm_corrTerm hN1 hN2 hc a b τ hτ).of_norm

lemma thetaHolTerm_eq (c1 c2 a b : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) :
    thetaHolTerm N1 N2 c1 c2 a b τ n = thetaHatTerm N1 N2 c1 c2 a b τ n -
      corrTerm N1 N2 c1 a b τ n + corrTerm N1 N2 c2 a b τ n := by
  simp only [thetaHolTerm, thetaHatTerm, corrTerm]
  push_cast
  ring

/-- **Absolute convergence of the holomorphic series** `ϑ^{c₁,c₂}_{a,b}` for `c₁, c₂` in the
negative cone (Zwegers, Prop. 2.4). -/
theorem summable_norm_thetaHolTerm (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖thetaHolTerm N1 N2 c1 c2 a b τ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_norm_thetaHatTerm hN1 hN2 h1 h2 a b τ hτ).add
      (summable_norm_corrTerm hN1 hN2 h1.1 a b τ hτ)).add
      (summable_norm_corrTerm hN1 hN2 h2.1 a b τ hτ))
  rw [thetaHolTerm_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

lemma summable_thetaHolTerm (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (thetaHolTerm N1 N2 c1 c2 a b τ) :=
  (summable_norm_thetaHolTerm hN1 hN2 h1 h2 a b τ hτ).of_norm

/-- **`ϑ̂ = ϑ + corrections`**: `ϑ̂^{c₁,c₂}_{a,b} = ϑ^{c₁,c₂}_{a,b} + Σ(ρ^{c₁} − sgn B(c₁, ·))(…)
− Σ(ρ^{c₂} − sgn B(c₂, ·))(…)`. -/
theorem thetaHat_eq_hol_add (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat N1 N2 c1 c2 a b τ = thetaHol N1 N2 c1 c2 a b τ + thetaCorr N1 N2 c1 a b τ -
      thetaCorr N1 N2 c2 a b τ := by
  have s1 := summable_corrTerm hN1 hN2 h1.1 a b τ hτ
  have s2 := summable_corrTerm hN1 hN2 h2.1 a b τ hτ
  have s0 := summable_thetaHolTerm hN1 hN2 h1 h2 a b τ hτ
  rw [thetaHol, thetaCorr, thetaCorr, ← s0.tsum_add s1, ← (s0.add s1).tsum_sub s2, thetaHat]
  refine tsum_congr fun n ↦ ?_
  rw [thetaHolTerm_eq]
  ring

/-! ### Tools for sums over `ℤ²` -/

/-- `ℤ ⊕ ℤ ≃ ℤ`, `inl k ↦ 2k`, `inr k ↦ 2k + 1`. -/
def evenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun x := match x with
    | .inl k => 2 * k
    | .inr k => 2 * k + 1
  invFun y := if y % 2 = 0 then Sum.inl (y / 2) else Sum.inr (y / 2)
  left_inv x := by
    rcases x with k | k <;> dsimp only <;> split_ifs with h
    · congr 1; omega
    · omega
    · omega
    · congr 1; omega
  right_inv y := by
    dsimp only
    split_ifs with h
    · dsimp only; omega
    · dsimp only; omega

lemma evenOddEquiv_inl (k : ℤ) : evenOddEquiv (Sum.inl k) = 2 * k := rfl

lemma evenOddEquiv_inr (k : ℤ) : evenOddEquiv (Sum.inr k) = 2 * k + 1 := rfl

/-- `ℤ × ℤ ⊕ ℤ × ℤ ≃ ℤ × ℤ`, by the parity of the second coordinate. -/
def evenOddEquiv2 : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  (Equiv.prodSumDistrib ℤ ℤ ℤ).symm.trans ((Equiv.refl ℤ).prodCongr evenOddEquiv)

lemma evenOddEquiv2_inl (n : ℤ × ℤ) : evenOddEquiv2 (Sum.inl n) = (n.1, 2 * n.2) := rfl

lemma evenOddEquiv2_inr (n : ℤ × ℤ) : evenOddEquiv2 (Sum.inr n) = (n.1, 2 * n.2 + 1) := rfl

/-- A function on `ℤ²` is summable if it is on both parity classes of the second coordinate,
and its sum is the sum of the two class sums. -/
lemma summable_even_odd {G : ℤ × ℤ → ℂ} (h0 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2))
    (h1 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2 + 1)) :
    Summable G ∧ ∑' n : ℤ × ℤ, G (n.1, 2 * n.2) + ∑' n : ℤ × ℤ, G (n.1, 2 * n.2 + 1) =
      ∑' n, G n := by
  have hs : Summable (G ∘ evenOddEquiv2) := Summable.sum _ h0 h1
  refine ⟨evenOddEquiv2.summable_iff.1 hs, ?_⟩
  rw [← evenOddEquiv2.tsum_eq G, Summable.tsum_sum h0 h1]
  rfl

/-- `Σ_n G(n₁, 2n₂) − Σ_n G(n₁, 2n₂ + 1) = Σ_n (−1)^{n₂} G(n)`. -/
lemma tsum_even_sub_odd {G : ℤ × ℤ → ℂ} (h0 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2))
    (h1 : Summable fun n : ℤ × ℤ ↦ G (n.1, 2 * n.2 + 1)) :
    Summable (fun n : ℤ × ℤ ↦ (-1 : ℂ) ^ n.2 * G n) ∧
      ∑' n : ℤ × ℤ, G (n.1, 2 * n.2) - ∑' n : ℤ × ℤ, G (n.1, 2 * n.2 + 1) =
        ∑' n : ℤ × ℤ, (-1 : ℂ) ^ n.2 * G n := by
  have e0 : ∀ n : ℤ × ℤ, (-1 : ℂ) ^ (2 * n.2) * G (n.1, 2 * n.2) = G (n.1, 2 * n.2) := by
    intro n; rw [zpow_mul]; simp
  have e1 : ∀ n : ℤ × ℤ, (-1 : ℂ) ^ (2 * n.2 + 1) * G (n.1, 2 * n.2 + 1) =
      -G (n.1, 2 * n.2 + 1) := by
    intro n; rw [zpow_add₀ (by norm_num), zpow_mul]; simp
  have h := summable_even_odd (G := fun n : ℤ × ℤ ↦ (-1 : ℂ) ^ n.2 * G n)
    (by simpa only [e0] using h0) (by simpa only [e1] using h1.neg)
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  simp only [e0, e1, tsum_neg]
  ring

/-- For `F(k, s) = f(k + φ(s))·g(s)` summable on `ℤ²`:
`Σ_{(k,s)} F = (Σ_k f(k))·(Σ_s g(s))`. -/
lemma tsum_mul_shift (f g : ℤ → ℂ) (φ : ℤ → ℤ)
    (hF : Summable fun p : ℤ × ℤ ↦ f (p.1 + φ p.2) * g p.2) :
    ∑' p : ℤ × ℤ, f (p.1 + φ p.2) * g p.2 = (∑' k, f k) * ∑' s, g s := by
  have hF' : Summable fun p : ℤ × ℤ ↦ f (p.2 + φ p.1) * g p.1 :=
    (Equiv.prodComm ℤ ℤ).summable_iff.2 hF |>.congr fun p ↦ rfl
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hF'.tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  dsimp only
  rw [tsum_mul_right]
  congr 1
  exact (Equiv.addRight (φ s)).tsum_eq f

end QSeries.Indefinite
