module

public import QSeries.Modular.GaussEval
public import QSeries.Modular.ThetaResUnit
public import QSeries.Modular.ThetaSign
public import QSeries.Analytic.MaassLineIntegral
public import QSeries.Identities.Theta
import Mathlib.Tactic

/-!
# Signed unary theta series `Σ_n (−1)ⁿ e^{πi(Kn + ν)²w/K}` and their multipliers

`signedTheta K ν w = Σ_{n∈ℤ} (−1)ⁿ e^{πi(Kn + ν)²w/K}` (so `q^{(Kn+ν)²/(2K)}` at `w = τ`), e.g.
`ϑ₄(τ) = signedTheta 1 0 (2τ)`. We prove

* `signedTheta_eq_thetaRes`: `= θ_{2K,ν}(2w) − θ_{2K,ν+K}(2w)` (residue classes mod `2K`);
* `signedTheta_eq_thetaChar`: `= −i Θ_{(ν/K − 1/2, 0)}(Kw)` (theta function with characteristic),
  hence holomorphy (`differentiableAt_signedTheta`);
* `signedTheta_add_int`: `w ↦ w + j` multiplies by `e^{πiν²j/K}` if `Kj` is even;
* `signedTheta_moebius`: for `(a b; c d) ∈ SL(2, ℤ)`, `c = 4KMN > 0`, `N` even, `2K ∣ Mb`,
  `signedTheta K ν (M·γτ) = ε (−i(cτ + d)/L)^{1/2} 2K g(a, N) signedTheta K ν (Mτ)`,
  `L = 4K²N`, where `ε = 1` if `aν ≡ ν` and `ε = −1` if `aν ≡ ν + K (mod 2K)`
  (`thetaRes_moebius_unit`);
* `signedTheta_moebius_eval`: with `g(a, N) = e^{πi/4}√N·X` (e.g. `gaussQ_eval`), the
  multiplier is `εX(cτ + d)^{1/2}` (principal branch, `cpow_half_neg_I_mul_div`).
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `Σ_{n∈ℤ} (−1)ⁿ e^{πi(Kn + ν)²w/K}`. -/
def signedTheta (K : ℕ) (ν : ℤ) (w : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * w / K)

lemma signedTheta_term_even (K : ℕ) (ν m : ℤ) (w : ℂ) (hK : 0 < K) :
    (-1 : ℂ) ^ (2 * m) * cexp (π * I * ((K * (2 * m) + ν : ℤ) : ℂ) ^ 2 * w / K) =
      cexp (π * I * ((((2 * K : ℕ) : ℤ) * m + ν : ℤ) : ℂ) ^ 2 * (2 * w) / ((2 * K : ℕ) : ℂ)) := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul]
  congr 1; push_cast; field_simp

lemma signedTheta_term_odd (K : ℕ) (ν m : ℤ) (w : ℂ) (hK : 0 < K) :
    (-1 : ℂ) ^ (2 * m + 1) * cexp (π * I * ((K * (2 * m + 1) + ν : ℤ) : ℂ) ^ 2 * w / K) =
      -cexp (π * I * ((((2 * K : ℕ) : ℤ) * m + (ν + K) : ℤ) : ℂ) ^ 2 * (2 * w) /
        ((2 * K : ℕ) : ℂ)) := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [zpow_add₀ (by norm_num), zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow,
    one_mul, zpow_one, neg_one_mul, neg_inj]
  congr 1; push_cast; field_simp; ring

/-- `signedTheta K ν w = θ_{2K,ν}(2w) − θ_{2K,ν+K}(2w)`. -/
theorem hasSum_signedTheta {K : ℕ} (hK : 0 < K) (ν : ℤ) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * w / K))
      (thetaRes (2 * K) ν (2 * w) - thetaRes (2 * K) (ν + K) (2 * w)) := by
  have hK2 : 0 < 2 * K := by omega
  have hw2 : 0 < (2 * w).im := by simpa using hw
  rw [sub_eq_add_neg]
  refine QSeries.Identities.HasSum.int_even_odd ?_ ?_
  · simp_rw [signedTheta_term_even K ν _ w hK]
    exact hasSum_thetaRes hK2 ν hw2
  · simp_rw [signedTheta_term_odd K ν _ w hK]
    exact (hasSum_thetaRes hK2 (ν + K) hw2).neg

theorem signedTheta_eq_thetaRes {K : ℕ} (hK : 0 < K) (ν : ℤ) {w : ℂ} (hw : 0 < w.im) :
    signedTheta K ν w = thetaRes (2 * K) ν (2 * w) - thetaRes (2 * K) (ν + K) (2 * w) :=
  (hasSum_signedTheta hK ν hw).tsum_eq

/-- `signedTheta K ν w = −i Θ_{(ν/K − 1/2, 0)}(Kw)`. -/
theorem signedTheta_eq_thetaChar {K : ℕ} (hK : 0 < K) (ν : ℤ) (w : ℂ) :
    signedTheta K ν w = -I * thetaChar ((ν : ℂ) / K - 1 / 2) 0 (K * w) := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [thetaChar, oddTheta, jacobiTheta₂, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    signedTheta]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, neg_one_zpow_eq, neg_I_eq, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem differentiableAt_signedTheta {K : ℕ} (hK : 0 < K) (ν : ℤ) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (signedTheta K ν) w := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h : signedTheta K ν = fun w ↦ -I * thetaChar ((ν : ℂ) / K - 1 / 2) 0 (K * w) :=
    funext fun w ↦ signedTheta_eq_thetaChar hK ν w
  rw [h]
  have hKw : 0 < ((K : ℂ) * w).im := by simpa using mul_pos hK0 hw
  exact ((differentiableAt_thetaChar _ _ hKw).comp w
    ((differentiableAt_id.const_mul _))).const_mul _

/-- **Translation**: `signedTheta K ν (w + j) = e^{πiν²j/K} signedTheta K ν w` for even `Kj`. -/
theorem signedTheta_add_int {K : ℕ} (hK : 0 < K) (ν j : ℤ) (hj : Even ((K : ℤ) * j)) (w : ℂ) :
    signedTheta K ν (w + j) = cexp (π * I * ν ^ 2 * j / K) * signedTheta K ν w := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  obtain ⟨r, hr⟩ := hj
  rw [signedTheta, signedTheta, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  conv_rhs => rw [← cexp_add_int_mul _ (r * n ^ 2 + n * ν * j)]
  congr 1
  have hr' : ((K : ℤ) : ℂ) * (j : ℂ) = (r : ℂ) + r := by exact_mod_cast hr
  push_cast at hr' ⊢
  field_simp
  linear_combination ((K : ℂ) * (n : ℂ) ^ 2) * hr'

/-- The branch of the square root: `(−i·w/L)^{1/2} · e^{πi/4} √L = w^{1/2}` for `Im w > 0`,
`L > 0`. -/
theorem cpow_half_neg_I_mul_div {w : ℂ} (hw : 0 < w.im) {L : ℕ} (hL : 0 < L) :
    (-I * (w / L)) ^ (1 / 2 : ℂ) * (cexp (π * I / 4) * (Real.sqrt L : ℂ)) = w ^ (1 / 2 : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hL0 : (Real.sqrt L : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by exact_mod_cast hL)).ne'
  rw [show -I * (w / L) = (-I * w) / L by ring, cpow_half_div_natCast _ hL,
    QSeries.Analytic.cpow_eq_of_log (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0) hw0
      (QSeries.Analytic.log_neg_I_mul hw)]
  field_simp
  rw [mul_comm, ← mul_assoc, ← Complex.exp_add,
    show (π : ℂ) * I / 4 + -(π * I / 2 ^ 2) = 0 by ring, Complex.exp_zero, one_mul]

/-- **The multiplier of a signed theta series**: for `ad − bc = 1`, `c = 4KMN`, `N > 0` even,
`2K ∣ Mb`, and `ε = 1` if `2K ∣ aν − ν`, `ε = −1` if `2K ∣ aν − ν − K`,
`signedTheta K ν (M(aτ + b)/(cτ + d))` is
`ε (−i(cτ + d)/(4K²N))^{1/2} 2K g(a, N) signedTheta K ν (Mτ)`.
-/
theorem signedTheta_moebius {K M N : ℕ} (hK : 0 < K) (hM : 0 < M) (hN : 0 < N) (hNe : Even N)
    {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : c = 4 * K * M * N)
    (hb : (2 * K : ℤ) ∣ M * b) (ν : ℤ) {ε : ℂ}
    (hε : (ε = 1 ∧ (2 * K : ℤ) ∣ a * ν - ν) ∨ (ε = -1 ∧ (2 * K : ℤ) ∣ a * ν - ν - K))
    {τ : ℂ} (hτ : 0 < τ.im) :
    signedTheta K ν (M * ((a * τ + b) / (c * τ + d))) =
      ε * ((-I * ((c * τ + d) / ((4 * K * K * N : ℕ) : ℂ))) ^ (1 / 2 : ℂ) *
        ((2 * K : ℕ) * gaussQ a N)) * signedTheta K ν (M * τ) := by
  have hK2 : 0 < 2 * K := by omega
  have hcpos : 0 < c := by rw [hc]; positivity
  have hMτ : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast hM : (0 : ℝ) < M) hτ
  have h2Mτ : 0 < ((2 : ℂ) * (M * τ)).im := by simpa using hMτ
  have hγτ : 0 < ((M : ℂ) * ((a * τ + b) / (c * τ + d))).im := by
    have hsl : 0 < ((a * τ + b) / (c * τ + d)).im := by
      let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two]; linarith⟩
      have := UpperHalfPlane.im_pos (γ • (⟨τ, hτ⟩ : UpperHalfPlane))
      rw [← UpperHalfPlane.coe_im, coe_smul_eq] at this
      simpa [γ, dnm] using this
    simpa using mul_pos (by exact_mod_cast hM : (0 : ℝ) < M) hsl
  -- `a` is odd
  have hao : Odd a := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨k * d - b * (2 * K * M * N), by rw [← hdet, hk, hc]; ring⟩
      omega
    · exact h
  obtain ⟨α, hα⟩ := hao
  -- the residue classes
  set C : ℕ := 2 * K * N with hC
  have hCpos : 0 < C := by positivity
  have hdet' : a * d - (2 * M * b) * (C : ℤ) = 1 := by rw [← hdet, hc, hC]; push_cast; ring
  have hKC : 2 * (2 * K) ∣ C := by
    obtain ⟨N', hN'⟩ := hNe; exact ⟨N', by rw [hC, hN']; ring⟩
  have hKb : ((2 * (2 * K) : ℕ) : ℤ) ∣ 2 * M * b := by
    obtain ⟨r, hr⟩ := hb; exact ⟨r, by push_cast; linear_combination 2 * hr⟩
  have harg : (2 : ℂ) * (M * ((a * τ + b) / (c * τ + d))) =
      (a * (2 * (M * τ)) + ((2 * M * b : ℤ) : ℂ)) / ((C : ℂ) * (2 * (M * τ)) + d) := by
    rw [show (C : ℂ) * (2 * (M * τ)) + d = c * τ + d by rw [hc, hC]; push_cast; ring]
    field_simp
    push_cast; ring
  have hmob : ∀ μ μ' : ℤ, ((2 * K : ℕ) : ℤ) ∣ μ' - a * μ →
      thetaRes (2 * K) μ (2 * (M * ((a * τ + b) / (c * τ + d)))) =
        (-I * ((c * τ + d) / ((4 * K * K * N : ℕ) : ℂ))) ^ (1 / 2 : ℂ) *
          ((2 * K : ℕ) * gaussQ a N) * thetaRes (2 * K) μ' (2 * (M * τ)) := by
    intro μ μ' hμ
    rw [harg, thetaRes_moebius_unit hK2 μ μ' hdet' hCpos hKC (by exact_mod_cast hKb) hμ h2Mτ,
      show (C : ℂ) * (2 * (M * τ)) + d = c * τ + d by rw [hc, hC]; push_cast; ring,
      show ((2 * K : ℕ) : ℂ) * (C : ℂ) = ((4 * K * K * N : ℕ) : ℂ) by rw [hC]; push_cast; ring,
      show a * ((2 * K : ℕ) : ℤ) = a * ((2 * K : ℕ) : ℤ) from rfl,
      hC, gaussQ_mul_scale a (2 * K) hNe]
  rw [signedTheta_eq_thetaRes hK ν hγτ, signedTheta_eq_thetaRes hK ν hMτ]
  rcases hε with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · rw [hmob ν ν (by obtain ⟨r, hr⟩ := hd; exact ⟨-r, by push_cast; linear_combination -hr⟩),
      hmob (ν + K) (ν + K) (by
        obtain ⟨r, hr⟩ := hd; exact ⟨-r - α, by push_cast; linear_combination -hr - (K : ℤ) * hα⟩)]
    ring
  · rw [hmob ν (ν + K) (by obtain ⟨r, hr⟩ := hd; exact ⟨-r, by push_cast; linear_combination -hr⟩),
      hmob (ν + K) ν (by
        obtain ⟨r, hr⟩ := hd
        exact ⟨-r - α - 1, by push_cast; linear_combination -hr - (K : ℤ) * hα⟩)]
    ring

/-- The multiplier with an evaluated Gauss sum `g(a, N) = e^{πi/4}√N·X`:
`signedTheta K ν (M·γτ) = εX(cτ + d)^{1/2} signedTheta K ν (Mτ)`. -/
theorem signedTheta_moebius_eval {K M N : ℕ} (hK : 0 < K) (hM : 0 < M) (hN : 0 < N)
    (hNe : Even N) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : c = 4 * K * M * N)
    (hb : (2 * K : ℤ) ∣ M * b) (ν : ℤ) {ε X : ℂ}
    (hε : (ε = 1 ∧ (2 * K : ℤ) ∣ a * ν - ν) ∨ (ε = -1 ∧ (2 * K : ℤ) ∣ a * ν - ν - K))
    (hX : gaussQ a N = cexp (π * I / 4) * (Real.sqrt N : ℂ) * X) {τ : ℂ} (hτ : 0 < τ.im) :
    signedTheta K ν (M * ((a * τ + b) / (c * τ + d))) =
      ε * X * (c * τ + d) ^ (1 / 2 : ℂ) * signedTheta K ν (M * τ) := by
  have hcτ : 0 < ((c : ℂ) * τ + d).im := by
    have : (0 : ℝ) < c := by rw [hc]; push_cast; positivity
    simpa using mul_pos this hτ
  have hL : 0 < 4 * K * K * N := by positivity
  have hsq : (Real.sqrt ((4 * K * K * N : ℕ) : ℝ) : ℂ) = (2 * K : ℕ) * Real.sqrt N := by
    rw [show ((4 * K * K * N : ℕ) : ℝ) = ((2 * K : ℕ) : ℝ) ^ 2 * N by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    push_cast; ring
  rw [signedTheta_moebius hK hM hN hNe hdet hc hb ν hε hτ, hX,
    ← cpow_half_neg_I_mul_div hcτ hL, hsq]
  ring

end QSeries.Modular
