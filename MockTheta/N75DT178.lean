module

public import MockTheta.N75DGenb
public import MockTheta.N60CP171c
public import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic

/-!
# v177 Theorem 178: the sum over `m` at a root of unity of odd order

`ζ` is a primitive root of unity of odd order `N`, `q = ζe^{−t}`, integers `a ≥ 1`, `b`, `d` with
`a + d` even, `E₁(m) = (am² + dm)/2` (`n75_d_E1`), and
`I_n = Σ_m (−1)^m q^{E₁(m)+bmn}(−q)_m` (`n75_d_I178`, `n75_d_F178`).

With `m = r + Nk` (`r = j.val`, `j : ZMod N`): `(−1)^m = (−1)^{r+k}`,
`ζ^{E₁(m)+bmn} = ζ^{E₁(r)+brn}`
(`N ∣ E₁(r + Nk) − E₁(r)` since `N` is odd), `(−q)_{r+Nk} = P_r(k)` (`n57_Pr`), and the rest of
`q^{E₁(m)+bmn}` is `e^{−t(E₁(r)+brn)}·e^{−T((ak² + d_r k)/2 + (b/N)nk)}` with `T = N²t`,
`d_r = (2ar + d)/N`. So the sum over each residue class is the sum of Theorem 175 for the factor
`P = P_r` at `T` (`n75_d_block178`), and Lemma P171 gives the hypotheses of the abstract version
(`n75_d_Pr_hyp`, `n75_d_Pr_asy`). Then `L_n = Σ_r c_r·L_{n,r}` with `c_r = (−1)^r
ζ^{E₁(r)+brn}e^{−t(E₁(r)+brn)}` (`n75_d_L178`) is the text's `L_n` (the text's `g_{n,r}` is
`c_r` times the function `g` of the abstract version at `T`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `E₁(m) = (am² + dm)/2`. -/
def n75_d_E1 (a d : ℤ) (m : ℕ) : ℤ := (a * m ^ 2 + d * m) / 2

/-- The term `(−1)^m q^{E₁(m)+bmn}(−q)_m` at `q = ζe^{−t}`. -/
def n75_d_F178 (ζ : ℂ) (a b d : ℤ) (t : ℝ) (n m : ℕ) : ℂ :=
  (-1) ^ m * (ζ * (Real.exp (-t) : ℂ)) ^ (n75_d_E1 a d m + b * m * n) *
    qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) m

/-- `I_n = Σ_m (−1)^m q^{E₁(m)+bmn}(−q)_m`. -/
def n75_d_I178 (ζ : ℂ) (a b d : ℤ) (t : ℝ) (n : ℕ) : ℂ := ∑' m : ℕ, n75_d_F178 ζ a b d t n m

/-- `P_r` as a function of `T = N²t`. -/
def n75_d_Pr (N : ℕ) (ζ : ℂ) (r : ℕ) : ℝ → ℂ → ℂ := fun T k ↦ n57_Pr N ζ (T / N ^ 2) r k

/-- `d_r = (2ar + d)/N`. -/
def n75_d_dr (N : ℕ) (a d : ℤ) (r : ℕ) : ℝ := (2 * a * r + d) / N

/-- `c_r = (−1)^r ζ^{E₁(r)+brn} e^{−t(E₁(r)+brn)}`. -/
def n75_d_c178 (ζ : ℂ) (a b d : ℤ) (t : ℝ) (n r : ℕ) : ℂ :=
  (-1) ^ r * ζ ^ (n75_d_E1 a d r + b * r * n) *
    cexp (-(t * ((n75_d_E1 a d r + b * r * n : ℤ) : ℝ)))

/-- `L_n = Σ_r c_r·L_{n,r}`, `L_{n,r} = ½∫_{−τ₀}^{τ₀} g_{n,r}(−½ + iτ)/cosh(πτ) dτ` at `T = N²t`. -/
def n75_d_L178 (N : ℕ) [NeZero N] (ζ : ℂ) (a b d : ℤ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ j : ZMod N, n75_d_c178 ζ a b d t n j.val *
    n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n

/-- `A_n(v) = Σ_r (−1)^r ζ^{E₁(r)+brn} e^{−bvr} (−ζ; ζ)_r`. -/
def n75_d_A178 (N : ℕ) [NeZero N] (ζ : ℂ) (a b d : ℤ) (n : ℕ) (v : ℝ) : ℂ :=
  ∑ j : ZMod N, (-1) ^ j.val * ζ ^ (n75_d_E1 a d j.val + b * j.val * n) *
    (Real.exp (-(b * v * j.val)) : ℂ) * qPochhammer (-ζ) ζ j.val

/-! ### Lemma P171 as the hypotheses of the abstract Theorem 175 -/

section P171

variable {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
include hN hζ

lemma n75_d_N2_pos : (0 : ℝ) < N ^ 2 := by
  have : (0 : ℝ) < N := by exact_mod_cast hN.pos
  positivity

lemma n75_d_N2_div {T : ℝ} : (N : ℝ) ^ 2 * (T / N ^ 2) = T :=
  mul_div_cancel₀ T (n75_d_N2_pos hN hζ).ne'

lemma n75_d_N2_div' {T : ℝ} : (N : ℝ) ^ 2 * T / N ^ 2 = T :=
  mul_div_cancel_left₀ T (n75_d_N2_pos hN hζ).ne'

/-- Lemma P171 (a), (b) give `n75_d_y_Hyp P_r` for `r < N`. -/
lemma n75_d_Pr_hyp {r : ℕ} (hr : r < N) : n75_d_y_Hyp (n75_d_Pr N ζ r) := by
  have hN2 := n75_d_N2_pos hN hζ
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · have h := (n57_lemmaP171_a hN.pos hN hζ (t := T / N ^ 2) (by positivity) r).2
    rw [n75_d_N2_div hN hζ] at h
    exact h.differentiableOn.mono fun s hs ↦ hs.2
  · obtain ⟨C, hC, hb⟩ := (n60_lemmaP171_bc hN hζ).1 (2 * π / 3) (by linarith [Real.pi_pos])
    refine ⟨C, hC, fun T hT hT1 s hσ hθ ↦ ?_⟩
    have ht1 : T / N ^ 2 ≤ 1 := by
      rw [div_le_one hN2]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
      nlinarith
    have h := hb (T / N ^ 2) (by positivity) ht1 r hr s hσ (by rw [n75_d_N2_div hN hζ]; exact hθ)
    rw [n75_d_N2_div hN hζ] at h
    exact h

/-- Lemma P171 (c) in the variable `T = N²t`. -/
lemma n75_d_Pr_asy (r : ℕ) : ∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ t₀ → ∀ s : ℂ, ‖s‖ ≤ S →
      ‖n75_d_Pr N ζ r T s - qPochhammer (-ζ) ζ r * cexp (s * Real.log 2)‖ ≤ C * T := by
  intro S hS
  have hN2 := n75_d_N2_pos hN hζ
  have hN1 : (1 : ℝ) ≤ N ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
    nlinarith
  obtain ⟨C, t₀, hC, ht₀, h⟩ := (n60_lemmaP171_bc hN hζ).2 r S hS
  refine ⟨C, N ^ 2 * t₀, hC, by positivity, fun T hT hTt s hs ↦ ?_⟩
  have hTt' : T / N ^ 2 ≤ t₀ := by rw [div_le_iff₀ hN2]; linarith
  refine (h (T / N ^ 2) (by positivity) hTt' s hs).trans ?_
  have : T / N ^ 2 ≤ T := div_le_self hT.le hN1
  exact mul_le_mul_of_nonneg_left this hC.le

/-- `(−q)_{r+Nk} = P_r(k)`. -/
lemma n75_d_poch_block {t : ℝ} (ht : 0 < t) (r k : ℕ) :
    qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) (r + N * k) =
      n57_Pr N ζ t r k := by
  have hq := n57_norm_zq hN.pos hζ ht
  have h := qPochhammerInf_eq_qPochhammer_mul (-(ζ * (Real.exp (-t) : ℂ))) hq (r + N * k)
  have e : -(ζ * (Real.exp (-t) : ℂ)) * (ζ * (Real.exp (-t) : ℂ)) ^ (r + N * k) =
      -(cexp (-(N * t * (k : ℂ))) * (ζ * Real.exp (-t)) ^ (r + 1)) := by
    have hz : ζ ^ (N * k) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    have he : ((Real.exp (-t) : ℂ)) ^ (N * k) = cexp (-(N * t * (k : ℂ))) := by
      rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [show r + 1 = 1 + r by ring, pow_add, pow_add, mul_pow (ζ) _ (N * k), hz, one_mul, he,
      pow_one]
    ring
  rw [e] at h
  have hd := (n57_lemmaP171_a hN.pos hN hζ ht r).1 (k : ℂ) (by
    simp only [natCast_im, abs_zero]
    have := n75_d_N2_pos hN hζ
    positivity)
  rw [n57_Pr, h, mul_div_assoc, div_self hd, mul_one]

end P171

/-! ### The block decomposition -/

lemma n75_d_E1_two {a d : ℤ} (had : Even (a + d)) (m : ℕ) :
    2 * n75_d_E1 a d m = a * m ^ 2 + d * m := by
  unfold n75_d_E1
  have : (2 : ℤ) ∣ a * m ^ 2 + d * m := by
    rcases Int.even_or_odd (m : ℤ) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨a * m * j + d * j, by rw [hj]; ring⟩
    · obtain ⟨i, hi⟩ := had
      exact ⟨(2 * j + 1) * (a * j + i), by
        rw [hj]; have hd : d = i + i - a := by linarith
        subst hd; ring⟩
  exact Int.mul_ediv_cancel' this

lemma n75_d_E1_block {N : ℕ} (hN : Odd N) {a d : ℤ} (had : Even (a + d)) (r k : ℕ) :
    (N : ℤ) ∣ n75_d_E1 a d (r + N * k) - n75_d_E1 a d r := by
  have h1 := n75_d_E1_two had (r + N * k)
  have h2 := n75_d_E1_two had r
  have h3 : (N : ℤ) ∣ (n75_d_E1 a d (r + N * k) - n75_d_E1 a d r) * 2 :=
    ⟨a * N * k ^ 2 + 2 * a * k * r + d * k, by push_cast at h1; linear_combination h1 - h2⟩
  have hc : IsCoprime (N : ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime N 2 := hN.coprime_two_right
    exact_mod_cast this
  exact hc.dvd_of_dvd_mul_right h3

/-- **The block identity.** `F(r + Nk) = c_r·(−1)^k·g_{n,r}(k)` with `g` of the abstract
Theorem 175 for `P = P_r` at `T = N²t`, `a`, `b/N`, `d_r`. -/
lemma n75_d_block178 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b d : ℤ}
    (had : Even (a + d)) {t : ℝ} (ht : 0 < t) (n r k : ℕ) :
    n75_d_F178 ζ a b d t n (r + N * k) = n75_d_c178 ζ a b d t n r *
      ((-1) ^ k * n75_d_y_g (n75_d_Pr N ζ r) a (b / N) (n75_d_dr N a d r) (N ^ 2 * t) n k) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.pos.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  set E := n75_d_E1 a d (r + N * k) + b * ((r + N * k : ℕ) : ℤ) * n with hE
  set Er := n75_d_E1 a d r + b * r * n with hEr
  obtain ⟨j, hj⟩ := n75_d_E1_block hN had r k
  have hEj : E = Er + N * (j + b * k * n) := by
    rw [hE, hEr]; push_cast; linear_combination hj
  -- the sign
  have hs : ((-1 : ℂ)) ^ (r + N * k) = (-1) ^ r * (-1) ^ k := by
    rw [pow_add, pow_mul, hN.neg_one_pow]
  -- the root of unity
  have hz : ζ ^ E = ζ ^ Er := by
    rw [hEj, zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
  -- the real exponential
  have hx : ((Real.exp (-t) : ℂ)) ^ E = cexp (-(t * (Er : ℝ))) *
      cexp (-((N ^ 2 * t : ℝ) * ((a * (k : ℂ) ^ 2 + (n75_d_dr N a d r : ℝ) * k) / 2 +
        ((b / N : ℝ) : ℂ) * n * k))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have h1 := n75_d_E1_two had (r + N * k)
    have h2 := n75_d_E1_two had r
    have h1' : (2 : ℂ) * (n75_d_E1 a d (r + N * k) : ℂ) = a * ((r : ℂ) + N * k) ^ 2 +
        d * ((r : ℂ) + N * k) := by exact_mod_cast h1
    have h2' : (2 : ℂ) * (n75_d_E1 a d r : ℂ) = a * (r : ℂ) ^ 2 + d * r := by exact_mod_cast h2
    have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
    have hc1 : (n75_d_E1 a d (r + N * k) : ℂ) = (a * ((r : ℂ) + N * k) ^ 2 +
        d * ((r : ℂ) + N * k)) / 2 := by linear_combination h1' / 2
    have hc2 : (n75_d_E1 a d r : ℂ) = (a * (r : ℂ) ^ 2 + d * r) / 2 := by
      linear_combination h2' / 2
    rw [hE, hEr, n75_d_dr]
    push_cast
    rw [hc1, hc2]
    field_simp
    ring
  rw [n75_d_F178, hs, mul_zpow, hz, hx, n75_d_poch_block hN hζ ht, n75_d_c178, n75_d_y_g,
    n75_d_Pr, n75_d_N2_div' hN hζ, ← hEr]
  push_cast
  ring

end MockTheta.N75
