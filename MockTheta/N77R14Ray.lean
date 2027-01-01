module

public import MockTheta.N77R14Base
public import QSeries.Analytic.RaySumFormula
public import QSeries.Analytic.LaplaceAmp
import Mathlib.Tactic

/-!
# v281 Lemma P391: the two kernel rays

For the rays `z = ½ ∓ i/8 + ρ(1 ∓ i/3)` (`ρ ≥ 0`) of `hasSum_eq_ray_contour` (`η = 1/8`,
`m = 1/3`): on them `Re z = 3|Im z| + 1/8`, and with the kernel factor `κ`,
`|κ| ≤ e^{−2π|Im z|}/(1 − e^{−π/4})`,

  `|F_r(z)κ| ≤ C|(q; q)_∞||e^X|e^{−a/|t|}e^{−k²|t|ρ²/200}`   (`n77_r14_ray_pt`),

from the near bound where `|2k²tz| ≤ ε` and otherwise from `n77_r13_ratio` and the ray exponent
`n77_r13_ray_exp` (`Re(cH(W)) ≤ 0.6 − |W|²/400 + 2π·0.3162|W|`, `c = |t|/t`), where
`2π·0.3162|z| ≤ 2π|Im z| + 0.08π` on the rays. Integrating, both ray integrals are
`O(|t||(q; q)_∞||e^X|)` (`n77_r14_rays`).
-/

open Complex Finset Set Filter Topology MeasureTheory QSeries.Modular QSeries.Analytic
open MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- The near bound of `n77_r14_nearB` for given `c`, `ε`. -/
def n77_r14_NearP (h : ℤ) (k : ℕ) (c ε : ℝ) : Prop :=
  ∀ t : ℂ, n77_r10_Sec t → ‖t‖ ≤ c / (8 * k) → ∀ n r : ℕ, r < k → ∀ z : ℂ,
    0 ≤ (t * z).re → ‖z‖ ≤ ε / (2 * k ^ 2 * ‖t‖) →
    ‖n77_r12_F h k n r t z‖ ≤ (2 / c) ^ k *
      ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * Real.exp (0.14 / (k ^ 2 * ‖t‖))

/-- The kernel constant `1/(1 − e^{−π/4})`. -/
def n77_r14_Kc : ℝ := 1 / (1 - Real.exp (-(π / 4)))

lemma n77_r14_Kc_pos : 0 < n77_r14_Kc := by
  unfold n77_r14_Kc
  have : Real.exp (-(π / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  exact one_div_pos.2 (by linarith)

/-- On the rays, `0.3162|z| ≤ |Im z| + 0.04`. -/
lemma n77_r14_ray_norm {z : ℂ} (hz : z.re = 3 * |z.im| + 1 / 8) :
    0.3162 * ‖z‖ ≤ |z.im| + 0.04 := by
  have hy := abs_nonneg z.im
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + |z.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]; ring
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, h2, hz]
  nlinarith

set_option maxHeartbeats 1600000 in
-- the pointwise bound unfolds `n77_r13_ratio` on both rays at once
/-- **The ray integrand**, pointwise. -/
theorem n77_r14_ray_pt {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {c ε : ℝ}
    (hc0 : 0 < c) (hε : 0 < ε) (hεk : ε ≤ 1 / (1000 * k ^ 3)) (hN : n77_r14_NearP h k c ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n r : ℕ, r < k →
      ∀ z κ : ℂ, z.re = 3 * |z.im| + 1 / 8 → 1 / 8 ≤ |z.im| →
        ‖κ‖ ≤ Real.exp (-(2 * π * |z.im|)) * n77_r14_Kc →
        ‖n77_r12_F h k n r t z * κ‖ ≤ C * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
          ‖cexp (n77_r10_X k t)‖ * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) *
            Real.exp (-(k ^ 2 * ‖t‖ / 200 * (z.re - 1 / 2) ^ 2)) := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hkr : (0 : ℝ) < k := by linarith
  have hKc := n77_r14_Kc_pos
  obtain ⟨CE, hCE, d₀, hd₀, hrat⟩ := n77_r13_ratio hk hc hε
  obtain ⟨M, hM, hLam⟩ := n77_r14_Lam_bound hk hc hε
  have hε1 : ε ≤ 1 / 1000 := hεk.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hk1 3])
  refine ⟨max ((2 / c) ^ k * n77_r14_Kc) (Real.exp (0.26 + M + 1) * n77_r14_Kc),
    le_max_of_le_left (by positivity),
    min (min d₀ (c / (8 * k))) (min (1 / k) (1 / (CE + 1))),
    lt_min (lt_min hd₀ (by positivity)) (lt_min (by positivity) (by positivity)),
    fun t ht htd n r hr z κ hz hzi hκ ↦ ?_⟩
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have ht0 := ht.1
  have htd₀ : ‖t‖ < d₀ := htd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htc : ‖t‖ ≤ c / (8 * k) := htd.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htk : ‖t‖ ≤ 1 / k := htd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htE : ‖t‖ ≤ 1 / (CE + 1) := htd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT1 : ‖t‖ ≤ 1 := htk.trans (by rw [div_le_one hkr]; exact hk1)
  set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)
  set EX := ‖cexp (n77_r10_X k t)‖
  have hEX := n77_r14_eX_ge hk0 ht
  have hy := abs_nonneg z.im
  have hzre : |z.im| ≤ z.re / 3 := by rw [hz]; linarith
  obtain ⟨hg1, hg2, hg3⟩ := n77_r13_geom ht hzre
  have hρ : 0 ≤ z.re - 1 / 2 := by rw [hz]; linarith
  have hρz : z.re - 1 / 2 ≤ ‖z‖ := by linarith [re_le_norm z]
  have hκ' : ‖κ‖ ≤ n77_r14_Kc := by
    refine hκ.trans ?_
    have : Real.exp (-(2 * π * |z.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Real.pi_pos; nlinarith)
    nlinarith
  have htz : 0 ≤ (t * z).re := le_trans (by positivity) hg1
  -- the Gaussian factor is at least `e^{−k²|t||z|²/200}`
  have hgauss : Real.exp (-(k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2)) ≤
      Real.exp (-(k ^ 2 * ‖t‖ / 200 * (z.re - 1 / 2) ^ 2)) := by
    gcongr
  rcases le_or_gt ‖z‖ (ε / (2 * k ^ 2 * ‖t‖)) with hzε | hzε
  · -- near `0`
    have hF := hN t ht htc n r hr z htz hzε
    have hab := n77_r14_absorb hk0 ht (β := 0.24) (by norm_num)
    have hz' : ‖z‖ * (2 * k ^ 2 * ‖t‖) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hzε
    -- `e^{0.14/(k²T)} ≤ |e^X|e^{−0.04/(k²T)}e^{−k²T|z|²/200}`
    have hexp : Real.exp (0.14 / (k ^ 2 * ‖t‖)) ≤
        EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) * Real.exp (-(k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2)) := by
      have h1 : Real.exp (0.34 / (k ^ 2 * ‖t‖)) ≤ EX := hEX
      have h2 : k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2 ≤ 0.16 / (k ^ 2 * ‖t‖) := by
        rw [le_div_iff₀ (by positivity)]
        have : (‖z‖ * (2 * k ^ 2 * ‖t‖)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hz' 2
        have : ε ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hε.le hε1 2
        nlinarith
      have e : Real.exp (0.14 / (k ^ 2 * ‖t‖)) = Real.exp (0.34 / (k ^ 2 * ‖t‖)) *
          Real.exp (-(0.04 / k ^ 2 / ‖t‖)) * Real.exp (-(0.16 / (k ^ 2 * ‖t‖))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
      rw [e]
      gcongr
    calc ‖n77_r12_F h k n r t z * κ‖ = ‖n77_r12_F h k n r t z‖ * ‖κ‖ := norm_mul _ _
      _ ≤ (2 / c) ^ k * ‖Q‖ * Real.exp (0.14 / (k ^ 2 * ‖t‖)) * n77_r14_Kc := by gcongr
      _ ≤ (2 / c) ^ k * ‖Q‖ * (EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) *
            Real.exp (-(k ^ 2 * ‖t‖ / 200 * (z.re - 1 / 2) ^ 2))) * n77_r14_Kc := by
          gcongr; exact hexp.trans (by gcongr)
      _ = ((2 / c) ^ k * n77_r14_Kc) * ‖Q‖ * EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) *
            Real.exp (-(k ^ 2 * ‖t‖ / 200 * (z.re - 1 / 2) ^ 2)) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- away from `0`: the ratio
    set W : ℂ := 2 * k ^ 2 * t * z with hW
    have hWn : ‖W‖ = 2 * k ^ 2 * ‖t‖ * ‖z‖ := by
      rw [hW, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_two]
    have hWre : W.re = 2 * k ^ 2 * (t * z).re := by
      rw [hW, show (2 * k ^ 2 * t * z : ℂ) = ((2 * k ^ 2 : ℝ) : ℂ) * (t * z) by push_cast; ring,
        re_ofReal_mul]
    have hcone : 11 / 25 * ‖W‖ ≤ W.re := by rw [hWn, hWre]; nlinarith
    have hcone3 : 3 / 10 * ‖W‖ ≤ W.re := by linarith [norm_nonneg W]
    have hWε : ε ≤ ‖W‖ := by
      rw [hWn]; rw [div_lt_iff₀ (by positivity)] at hzε; linarith
    obtain ⟨E, hE, hFQ⟩ := hrat t ht htd₀ n r hr W hcone3 hWε
    have hzW : W / (2 * k ^ 2 * t) = z := by
      rw [hW]; field_simp
    rw [hzW] at hFQ
    have hQ0 : Q ≠ 0 := n77_r12_qq_ne h k (n77_r10_Sec_re ht)
    have hFe : n77_r12_F h k n r t z = Q * (((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) *
        cexp (n77_r13_H W / (2 * k ^ 2 * t) - ((r : ℂ) + n + 3 / 2) * W / (2 * k) -
          t * (n77_r12_c n r : ℂ) + n77_r13_Lam h k r W + E)) := by
      rw [← hFQ]; exact (mul_div_cancel₀ _ hQ0).symm
    -- the square root factor
    have hS : ‖((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ)‖ ≤ 1 := by
      rw [lm_norm_sqrt, Real.sqrt_le_one]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two, norm_mul,
        Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        div_le_one (by positivity)]
      have : k * ‖t‖ ≤ 1 := by rw [le_div_iff₀ hkr] at htk; linarith
      linarith [Real.pi_gt_three]
    -- the exponent
    obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = ((‖t‖ : ℝ) : ℂ) / t := ⟨_, rfl⟩
    have hccn : ‖cc‖ = 1 := by
      rw [hcc, norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, div_self hT.ne']
    have hcW : cc * W = ((2 * k ^ 2 * ‖t‖ : ℝ) : ℂ) * z := by
      rw [hcc, hW]; push_cast; field_simp
    have hcW2 : cc * W ^ 2 = ((4 * k ^ 4 * ‖t‖ : ℝ) : ℂ) * (t * z ^ 2) := by
      rw [hcc, hW]; push_cast; field_simp; ring
    have hcre : 0 ≤ (cc * W).re := by
      rw [hcW, re_ofReal_mul]; have : 0 ≤ z.re := by linarith
      exact mul_nonneg (by positivity) this
    have hcim : |(cc * W).im| ≤ 0.3163 * ‖W‖ := by
      rw [hcW, im_ofReal_mul, abs_mul, abs_of_pos (by positivity), hWn]
      have := mul_le_mul_of_nonneg_left hg2 (by positivity : (0 : ℝ) ≤ 2 * k ^ 2 * ‖t‖)
      linarith
    have hq : 0.1414 * ‖W‖ ^ 2 ≤ (cc * W ^ 2).re := by
      rw [hcW2, re_ofReal_mul, hWn]
      have := mul_le_mul_of_nonneg_left hg3 (by positivity : (0 : ℝ) ≤ 4 * k ^ 4 * ‖t‖)
      linarith
    have hray := n77_r13_ray_exp hccn hcone hcre hcim hq
    have hHre : (n77_r13_H W / (2 * k ^ 2 * t)).re =
        (cc * n77_r13_H W).re / (2 * k ^ 2 * ‖t‖) := by
      have e : n77_r13_H W / (2 * k ^ 2 * t) =
          (cc * n77_r13_H W) / ((2 * k ^ 2 * ‖t‖ : ℝ) : ℂ) := by
        have hTc : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
        rw [hcc]; push_cast; field_simp
      rw [e, div_ofReal_re]
    have hre1 : 0 ≤ (((r : ℂ) + n + 3 / 2) * W / (2 * k)).re := by
      rw [show ((r : ℂ) + n + 3 / 2) * W / (2 * k) = (((r + n + 3 / 2) / (2 * k) : ℝ) : ℂ) * W by
        push_cast; ring, re_ofReal_mul]
      have : 0 ≤ W.re := le_trans (by positivity) hcone
      positivity
    have hre2 : 0 ≤ (t * (n77_r12_c n r : ℂ)).re := by
      rw [mul_comm, show ((n77_r12_c n r : ℕ) : ℂ) = (((n77_r12_c n r : ℕ) : ℝ) : ℂ) by
        push_cast; rfl, re_ofReal_mul]
      have := (n77_r10_Sec_re ht).le; positivity
    have hre3 : (n77_r13_Lam h k r W).re ≤ M := (re_le_norm _).trans (hLam r hr W hcone3 hWε)
    have hre4 : E.re ≤ 1 := by
      refine (re_le_norm _).trans (hE.trans ?_)
      rw [le_div_iff₀ (by linarith)] at htE; nlinarith
    have hzn := n77_r14_ray_norm hz
    -- `Re(H/t') ≤ 0.3/(k²T) − k²T|z|²/200 + 2π·0.3162|z|`
    have hH : (n77_r13_H W / (2 * k ^ 2 * t)).re ≤ 0.3 / (k ^ 2 * ‖t‖) -
        k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2 + 2 * π * 0.3162 * ‖z‖ := by
      rw [hHre, div_le_iff₀ (by positivity)]
      have e1 : 0.3 / (k ^ 2 * ‖t‖) * (2 * k ^ 2 * ‖t‖) = 0.6 := by field_simp; norm_num
      have e2 : 2 * π * 0.3162 * ‖z‖ * (2 * k ^ 2 * ‖t‖) = 2 * π * 0.3162 * ‖W‖ := by
        rw [hWn]; ring
      have e3 : k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2 * (2 * k ^ 2 * ‖t‖) = ‖W‖ ^ 2 / 400 := by
        rw [hWn]; ring
      rw [add_mul, sub_mul, e1, e2, e3]; linarith
    have hexp_le : (n77_r13_H W / (2 * k ^ 2 * t) - ((r : ℂ) + n + 3 / 2) * W / (2 * k) -
        t * (n77_r12_c n r : ℂ) + n77_r13_Lam h k r W + E).re ≤
        0.3 / (k ^ 2 * ‖t‖) - k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2 + 2 * π * 0.3162 * ‖z‖ + M + 1 := by
      simp only [add_re, sub_re]; linarith
    have hκ2 : ‖κ‖ * Real.exp (2 * π * 0.3162 * ‖z‖) ≤ Real.exp 0.26 * n77_r14_Kc := by
      calc ‖κ‖ * Real.exp (2 * π * 0.3162 * ‖z‖) ≤
            Real.exp (-(2 * π * |z.im|)) * n77_r14_Kc * Real.exp (2 * π * 0.3162 * ‖z‖) := by
            gcongr
        _ = Real.exp (2 * π * (0.3162 * ‖z‖ - |z.im|)) * n77_r14_Kc := by
            rw [mul_comm _ n77_r14_Kc, mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp 0.26 * n77_r14_Kc := by
            gcongr
            have := Real.pi_lt_d2
            nlinarith [Real.pi_pos]
    -- `e^{0.3/(k²T)} ≤ |e^X|e^{−0.04/(k²T)}`
    have hX3 : Real.exp (0.3 / (k ^ 2 * ‖t‖)) ≤ EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) := by
      have e : Real.exp (0.3 / (k ^ 2 * ‖t‖)) = Real.exp (0.34 / (k ^ 2 * ‖t‖)) *
          Real.exp (-(0.04 / k ^ 2 / ‖t‖)) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      rw [e]; gcongr
    rw [hFe, norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    calc ‖Q‖ * (‖((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ)‖ * Real.exp (n77_r13_H W /
          (2 * k ^ 2 * t) - ((r : ℂ) + n + 3 / 2) * W / (2 * k) - t * (n77_r12_c n r : ℂ) +
            n77_r13_Lam h k r W + E).re) * ‖κ‖ ≤
        ‖Q‖ * (1 * Real.exp (0.3 / (k ^ 2 * ‖t‖) - k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2 +
          2 * π * 0.3162 * ‖z‖ + M + 1)) * ‖κ‖ := by gcongr
      _ = ‖Q‖ * Real.exp (0.3 / (k ^ 2 * ‖t‖)) * Real.exp (-(k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2)) *
          Real.exp (M + 1) * (‖κ‖ * Real.exp (2 * π * 0.3162 * ‖z‖)) := by
        have e : Real.exp (0.3 / (k ^ 2 * ‖t‖) - k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2 +
            2 * π * 0.3162 * ‖z‖ + M + 1) = Real.exp (0.3 / (k ^ 2 * ‖t‖)) *
              Real.exp (-(k ^ 2 * ‖t‖ / 200 * ‖z‖ ^ 2)) * Real.exp (M + 1) *
                Real.exp (2 * π * 0.3162 * ‖z‖) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [one_mul, e]; ring
      _ ≤ ‖Q‖ * (EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖))) *
          Real.exp (-(k ^ 2 * ‖t‖ / 200 * (z.re - 1 / 2) ^ 2)) * Real.exp (M + 1) *
            (Real.exp 0.26 * n77_r14_Kc) := by gcongr
      _ = (Real.exp (0.26 + M + 1) * n77_r14_Kc) * ‖Q‖ * EX *
          Real.exp (-(0.04 / k ^ 2 / ‖t‖)) *
            Real.exp (-(k ^ 2 * ‖t‖ / 200 * (z.re - 1 / 2) ^ 2)) := by
        rw [show (0.26 : ℝ) + M + 1 = 0.26 + (M + 1) by ring, Real.exp_add 0.26 (M + 1)]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The Gaussian ray integral: `|∫₀^∞ f| ≤ 1250k⁴(200π + 1)·A·T` if
`|f(ρ)| ≤ Ae^{−0.04/(k²T)}e^{−k²Tρ²/200}`. -/
lemma n77_r14_gauss_int {k : ℕ} (hk1 : (1 : ℝ) ≤ k) {T A : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hA : 0 ≤ A) {f : ℝ → ℂ} (hf : ∀ ρ : ℝ, 0 < ρ → ‖f ρ‖ ≤ A * Real.exp (-(0.04 / k ^ 2 / T)) *
      Real.exp (-(k ^ 2 * T / 200 * ρ ^ 2))) :
    ‖∫ ρ in Ioi (0 : ℝ), f ρ‖ ≤ 1250 * k ^ 4 * (200 * π + 1) * A * T := by
  have hkr : (0 : ℝ) < k := by linarith
  set b : ℝ := k ^ 2 * T / 200 with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨hgi, hgv⟩ := n77_r14_gauss hb0 0
  set K0 := A * Real.exp (-(0.04 / k ^ 2 / T)) with hK0
  have hK0n : 0 ≤ K0 := by positivity
  have hgi' : Integrable (fun ρ : ℝ ↦ K0 * Real.exp (-b * (ρ - 0) ^ 2)) := hgi.const_mul K0
  have h1 : ‖∫ ρ in Ioi (0 : ℝ), f ρ‖ ≤ ∫ ρ in Ioi (0 : ℝ), K0 * Real.exp (-b * (ρ - 0) ^ 2) := by
    refine norm_integral_le_of_norm_le hgi'.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ ?_)
    refine (hf ρ hρ).trans (le_of_eq ?_)
    rw [hK0, sub_zero, hb]; ring_nf
  have h2 : ∫ ρ in Ioi (0 : ℝ), K0 * Real.exp (-b * (ρ - 0) ^ 2) ≤
      ∫ ρ : ℝ, K0 * Real.exp (-b * (ρ - 0) ^ 2) :=
    setIntegral_le_integral hgi' (Eventually.of_forall fun ρ ↦ by positivity)
  have h2' : ∫ ρ : ℝ, K0 * Real.exp (-b * (ρ - 0) ^ 2) = K0 * Real.sqrt (π / b) := by
    rw [integral_const_mul, hgv]
  rw [h2'] at h2
  have h3 : Real.exp (-(0.04 / k ^ 2 / T)) ≤ 1250 * k ^ 4 * T ^ 2 := by
    refine (n77_r14_exp_neg_le (by positivity) hT).trans (le_of_eq ?_)
    field_simp; norm_num
  have h4 : Real.sqrt (π / b) ≤ (200 * π + 1) / T := by
    refine (n77_r14_sqrt_le (by positivity)).trans ?_
    rw [hb, le_div_iff₀ hT]
    have e : (π / (k ^ 2 * T / 200) + 1) * T = 200 * π / k ^ 2 + T := by field_simp
    rw [e]
    have : 200 * π / k ^ 2 ≤ 200 * π := by
      have hk2 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ hk1
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    linarith
  calc ‖∫ ρ in Ioi (0 : ℝ), f ρ‖ ≤ K0 * Real.sqrt (π / b) := h1.trans h2
    _ ≤ A * (1250 * k ^ 4 * T ^ 2) * ((200 * π + 1) / T) := by
        rw [hK0]; gcongr
    _ = 1250 * k ^ 4 * (200 * π + 1) * A * T := by field_simp

/-- **The two kernel rays** are `O(|t||(q; q)_∞||e^X|)`. -/
theorem n77_r14_rays {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {c ε : ℝ}
    (hc0 : 0 < c) (hε : 0 < ε) (hεk : ε ≤ 1 / (1000 * k ^ 3)) (hN : n77_r14_NearP h k c ε) :
    ∃ C : ℝ, ∃ δ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n r : ℕ, r < k →
      ‖∫ ρ in Ioi (0 : ℝ), n77_r12_F h k n r t ((((1 / 2 : ℝ) : ℂ) + ((-(1 / 8 : ℝ) : ℝ) : ℂ) * I) +
          ρ * (1 - ((1 / 3 : ℝ) : ℂ) * I)) * sumKer ((((1 / 2 : ℝ) : ℂ) +
            ((-(1 / 8 : ℝ) : ℝ) : ℂ) * I) + ρ * (1 - ((1 / 3 : ℝ) : ℂ) * I)) *
              (1 - ((1 / 3 : ℝ) : ℂ) * I)‖ ≤
        C * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
          ‖cexp (n77_r10_X k t)‖ ∧
      ‖∫ ρ in Ioi (0 : ℝ), n77_r12_F h k n r t ((((1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * I) +
          ρ * (1 + ((1 / 3 : ℝ) : ℂ) * I)) * (sumKer ((((1 / 2 : ℝ) : ℂ) +
            ((1 / 8 : ℝ) : ℂ) * I) + ρ * (1 + ((1 / 3 : ℝ) : ℂ) * I)) + 1) *
              (1 + ((1 / 3 : ℝ) : ℂ) * I)‖ ≤
        C * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
          ‖cexp (n77_r10_X k t)‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  obtain ⟨C, hC, δ, hδ, hpt⟩ := n77_r14_ray_pt hk hc hc0 hε hεk hN
  refine ⟨1250 * k ^ 4 * (200 * π + 1) * (2 * C), min δ 1, lt_min hδ one_pos,
    fun t ht htd n r hr ↦ ?_⟩
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have htδ : ‖t‖ < δ := htd.trans_le (min_le_left _ _)
  have hT1 : ‖t‖ ≤ 1 := htd.le.trans (min_le_right _ _)
  set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)
  set EX := ‖cexp (n77_r10_X k t)‖
  have hd : ∀ s : ℝ, s = 1 ∨ s = -1 → ‖(1 + ((s / 3 : ℝ) : ℂ) * I)‖ ≤ 2 := by
    intro s hs
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  have hA : 0 ≤ 2 * C * ‖Q‖ * EX := by positivity
  have key : ∀ A : ℝ, A = 2 * C * ‖Q‖ * EX →
      1250 * k ^ 4 * (200 * π + 1) * A * ‖t‖ =
        1250 * k ^ 4 * (200 * π + 1) * (2 * C) * ‖t‖ * ‖Q‖ * EX := by
    intro A hA; rw [hA]; ring
  constructor
  · rw [← key _ rfl]
    refine n77_r14_gauss_int hk1 hT hT1 hA fun ρ hρ ↦ ?_
    set z : ℂ := (((1 / 2 : ℝ) : ℂ) + ((-(1 / 8 : ℝ) : ℝ) : ℂ) * I) +
      ρ * (1 - ((1 / 3 : ℝ) : ℂ) * I) with hz
    have hre : z.re = 1 / 2 + ρ := by simp [hz]
    have him : z.im = -(1 / 8) - ρ / 3 := by simp [hz]; ring
    have habs : |z.im| = 1 / 8 + ρ / 3 := by
      rw [him, abs_of_neg (by linarith)]; ring
    have hK : ‖sumKer z‖ ≤ Real.exp (-(2 * π * |z.im|)) * n77_r14_Kc := by
      have := n77_r13_ker_lo (z := z) (by rw [him]; linarith)
      rw [n77_r14_Kc, mul_one_div, habs,
        show -(2 * π * (1 / 8 + ρ / 3)) = 2 * π * z.im by rw [him]; ring]
      exact this
    have hb := hpt t ht htδ n r hr z (sumKer z) (by rw [hre, habs]; ring) (by rw [habs]; linarith)
      hK
    have hdn : ‖(1 - ((1 / 3 : ℝ) : ℂ) * I)‖ ≤ 2 := by
      have := hd (-1) (Or.inr rfl)
      rw [show (1 - ((1 / 3 : ℝ) : ℂ) * I) = 1 + (((-1) / 3 : ℝ) : ℂ) * I by push_cast; ring]
      exact this
    rw [hre, show 1 / 2 + ρ - 1 / 2 = ρ by ring] at hb
    rw [norm_mul]
    calc ‖n77_r12_F h k n r t z * sumKer z‖ * ‖(1 - ((1 / 3 : ℝ) : ℂ) * I)‖ ≤
        (C * ‖Q‖ * EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) *
          Real.exp (-(k ^ 2 * ‖t‖ / 200 * ρ ^ 2))) * 2 :=
          mul_le_mul hb hdn (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [← key _ rfl]
    refine n77_r14_gauss_int hk1 hT hT1 hA fun ρ hρ ↦ ?_
    set z : ℂ := (((1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * I) +
      ρ * (1 + ((1 / 3 : ℝ) : ℂ) * I) with hz
    have hre : z.re = 1 / 2 + ρ := by simp [hz]
    have him : z.im = 1 / 8 + ρ / 3 := by simp [hz]; ring
    have habs : |z.im| = 1 / 8 + ρ / 3 := by rw [him, abs_of_pos (by linarith)]
    have hK : ‖sumKer z + 1‖ ≤ Real.exp (-(2 * π * |z.im|)) * n77_r14_Kc := by
      have := n77_r13_ker_hi (z := z) (by rw [him]; linarith)
      rw [n77_r14_Kc, mul_one_div, habs, ← him]
      exact this
    have hb := hpt t ht htδ n r hr z (sumKer z + 1) (by rw [hre, habs]; ring)
      (by rw [habs]; linarith) hK
    have hdn : ‖(1 + ((1 / 3 : ℝ) : ℂ) * I)‖ ≤ 2 := hd 1 (Or.inl rfl)
    rw [hre, show 1 / 2 + ρ - 1 / 2 = ρ by ring] at hb
    rw [norm_mul]
    calc ‖n77_r12_F h k n r t z * (sumKer z + 1)‖ * ‖(1 + ((1 / 3 : ℝ) : ℂ) * I)‖ ≤
        (C * ‖Q‖ * EX * Real.exp (-(0.04 / k ^ 2 / ‖t‖)) *
          Real.exp (-(k ^ 2 * ‖t‖ / 200 * ρ ^ 2))) * 2 :=
          mul_le_mul hb hdn (norm_nonneg _) (by positivity)
      _ = _ := by ring

end MockTheta.N77
