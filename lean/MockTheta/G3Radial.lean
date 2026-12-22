module

public import MockTheta.G3RadialDecay
import Mathlib.Tactic

/-!
# The g₃ paper, §4: Theorem 251 and Corollary 103 (radial limits of `g₃`)
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.G3

variable {m : ℕ} {Q₀ : ℂ} {B : ℕ}

lemma g3_e_re_gt {s : ℝ} (hs : |s| < 1 / 6) : 1 / 2 < (g3_e s).re := by
  rw [g3_e, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  nlinarith [Real.pi_pos]

lemma g3_Qht_sq {Qh₀ : ℂ} (hQh2 : Qh₀ ^ 2 = Q₀) (t : ℝ) : g3_Qht Qh₀ B t ^ 2 = g3_Qt Q₀ B t := by
  simp only [g3_Qht, g3_xt, g3_Qt, mul_pow, hQh2, ← ofReal_pow, ← Real.exp_nat_mul]
  congr 3; push_cast; ring

/-- If `x₀e^{−μt} = Qⁿ` (`Q = Q₀e^{−Bt}`, `t > 0`) then `x₀ = Q₀ⁿ` and `μ = nB`. -/
lemma g3_xt_eq_Qt_zpow {x₀ : ℂ} (hx : ‖x₀‖ = 1) (hQ1 : ‖Q₀‖ = 1) {μ t : ℝ} (ht : 0 < t) {n : ℤ}
    (hn : g3_xt x₀ μ t = g3_Qt Q₀ B t ^ n) : x₀ = Q₀ ^ n ∧ μ = n * B := by
  have hn' := congrArg norm hn
  rw [norm_zpow, g3_norm_Qt hQ1, g3_exp_zpow, g3_norm_xt hx, Real.exp_eq_exp] at hn'
  have hμ : μ = n * B := mul_right_cancel₀ ht.ne' (by linarith)
  refine ⟨?_, hμ⟩
  rw [g3_xt, g3_Qt, mul_zpow, ← ofReal_zpow, g3_exp_zpow,
    show (n : ℝ) * -(B * t) = -(μ * t) by rw [hμ]; ring] at hn
  exact mul_right_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hn

/-- The decomposition (4.3) in the normalized variables, for every `t > 0`. -/
theorem g3_decomp_norm (hJL : g3_JL7) {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| < 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh2 : Qh₀ ^ 2 = Q₀)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) (hpole : ∀ n : ℤ, ¬(X₀ = Q₀ ^ n ∧ A = n * B))
    {t : ℝ} (ht : 0 < t) :
    g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) - g3_Mf (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t) =
      -(g3_Xt X₀ A t)⁻¹ + (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t) +
        g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hQh : ‖Qh₀‖ = 1 := by
    have : ‖Qh₀‖ ^ 2 = 1 := by rw [← norm_pow, hQh2, hQ1]
    nlinarith [norm_nonneg Qh₀, sq_nonneg (‖Qh₀‖ - 1)]
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hXQ : ‖X₀ * Qh₀‖ = 1 := by rw [norm_mul, hX, hQh, one_mul]
  have hXQm : (X₀ * Qh₀) ^ m ≠ 1 := by
    rw [mul_pow, hXs, hQhm, mul_neg_one]; intro h
    have := g3_e_re_nonneg (s := s) (by linarith [abs_nonneg s])
    have h' : (-g3_e s).re = 1 := by rw [h]; simp
    rw [neg_re] at h'; linarith
  have hQn : ‖g3_Qt Q₀ B t‖ < 1 := by
    rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hQ0 : g3_Qt Q₀ B t ≠ 0 := by
    rw [← norm_ne_zero_iff, g3_norm_Qt hQ1]; exact (Real.exp_pos _).ne'
  have hQht0 : g3_Qht Qh₀ B t ≠ 0 := by
    rw [← norm_ne_zero_iff, g3_Qht, g3_norm_xt hQh]; exact (Real.exp_pos _).ne'
  have hx := g3_Xt_ne (A := A) hX t
  have hjx : g3_j (g3_Xt X₀ A t) (g3_Qt Q₀ B t) ≠ 0 := by
    refine g3_j_ne_zero hQn hQ0 hx fun n hn ↦ hpole n ?_
    obtain ⟨h1, h2⟩ := g3_xt_eq_Qt_zpow hX hQ1 ht hn
    exact ⟨h1, by exact_mod_cast h2⟩
  have hjxQ : g3_j (g3_Xt X₀ A t * g3_Qht Qh₀ B t) (g3_Qt Q₀ B t) ≠ 0 := by
    have e : g3_Xt X₀ A t * g3_Qht Qh₀ B t = g3_xt (X₀ * Qh₀) (A + B / 2) t :=
      g3_xt_mul _ _ _ _ _
    rw [e]
    refine g3_j_ne_zero hQn hQ0 (e ▸ mul_ne_zero hx hQht0) fun n hn ↦ hXQm ?_
    rw [(g3_xt_eq_Qt_zpow hXQ hQ1 ht hn).1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hq.pow_eq_one, one_zpow]
  have hw : ∀ n : ℤ, 1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n ≠ 0 :=
    fun n ↦ by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le (by positivity)
        (g3_wn_lower hq (by linarith [abs_nonneg s]) hXs hQhm A B t n)
  exact g3_decomp hJL hQn (g3_Qht_sq hQh2 t) hx hQht0 hjx hjxQ hw

/-- **Theorem 251 in the normalized variables.** Given the cited identity `g3_JL7`, for
`‖X₀‖ = 1`, `X₀^m = e(s)` with `|s| < 1/6`, `Q₀` a primitive `m`-th root of unity,
`Q_{h,0}² = Q₀`, `Q_{h,0}^m = −1`, `B > 0` and `X ≠ Qⁿ` (no `n ∈ ℤ` with `X₀ = Q₀ⁿ`, `A = nB`):
`g₃(X, Q) − M → G_m(X₀; Q₀)` as `t → 0⁺`. -/
theorem g3_thm251_norm (hJL : g3_JL7) {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| < 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh2 : Qh₀ ^ 2 = Q₀)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) (hpole : ∀ n : ℤ, ¬(X₀ = Q₀ ^ n ∧ A = n * B)) :
    Tendsto (fun t ↦ g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) -
      g3_Mf (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)) (𝓝[>] 0) (𝓝 (g3_G m Q₀ X₀)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hQh : ‖Qh₀‖ = 1 := by
    have : ‖Qh₀‖ ^ 2 = 1 := by rw [← norm_pow, hQh2, hQ1]
    nlinarith [norm_nonneg Qh₀, sq_nonneg (‖Qh₀‖ - 1)]
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have hc : 1 / 2 < (X₀ ^ m).re := by rw [hXs]; exact g3_e_re_gt hs
  have hw1 : ‖X₀ ^ m‖ = 1 := by rw [norm_pow, hX, one_pow]
  have h3 : 1 + X₀ ^ (3 * m) ≠ 0 := by
    rw [mul_comm, pow_mul]; exact g3_one_add_cube_ne hw1 hc
  have htail := g3_tail_limit (A := A) hm hq hX hB hc
  have hAL := g3_AL_tendsto hm hq hX hs hXs hQh hQhm A hB
  rw [← g3_G_eq_Ftail hm hq hX0 h3] at htail
  have hsum := htail.add hAL
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (g3_decomp_norm hJL hm hq hX hs hXs hQh2 hQhm A hB hpole ht).symm

/-! ### The original variables -/

lemma g3_e_int (n : ℤ) : g3_e n = 1 := by
  rw [g3_e, show ((2 * π * n : ℝ) : ℂ) * I = n * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

lemma g3_e_add_int (x : ℝ) (n : ℤ) : g3_e (x + n) = g3_e x := by
  rw [g3_e_add, g3_e_int, mul_one]

lemma g3_e_zpow (x : ℝ) (n : ℤ) : g3_e x ^ n = g3_e (n * x) := by
  rw [g3_e, g3_e, ← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma g3_e_pow (x : ℝ) (n : ℕ) : g3_e x ^ n = g3_e (n * x) := by
  rw [← zpow_natCast, g3_e_zpow]; norm_cast

lemma g3_e_eq_one_iff (x : ℝ) : g3_e x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [g3_e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * π * x : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) :=
      mul_right_cancel₀ I_ne_zero (by rw [hn]; push_cast; ring)
    have := ofReal_injective h2
    have hπ : (2 * π) ≠ 0 := by positivity
    field_simp at this
    linarith
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

lemma g3_e_prim {j : ℤ} {n : ℕ} (hn : 0 < n) (hc : IsCoprime j n) :
    IsPrimitiveRoot (g3_e (j / n)) n := by
  have := Complex.isPrimitiveRoot_exp_of_isCoprime j n hn.ne' hc
  convert this using 1; rw [g3_e]; congr 1; push_cast; ring

/-- `k′ = k/(k, B)`. -/
def g3_kp (k B : ℕ) : ℕ := k / Nat.gcd k B
/-- `B′ = B/(k, B)`. -/
def g3_Bp (k B : ℕ) : ℕ := B / Nat.gcd k B

/-- `ε = (−1)^{hB′−1}`. -/
def g3_eps (h : ℤ) (k B : ℕ) : ℂ := (-1 : ℂ) ^ (h * g3_Bp k B - 1)

/-- `α = {k′(a/b + Ah/k)}`. -/
def g3_alpha (a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (h : ℤ) (k : ℕ) : ℝ :=
  Int.fract (g3_kp k B * ((a : ℝ) / b + A * h / k))

/-- `X₀ = ζ_b^a ζ_k^{hA}`. -/
def g3_X0 (a : ℤ) (b : ℕ) (A : ℤ) (h : ℤ) (k : ℕ) : ℂ := g3_e ((a : ℝ) / b + A * h / k)

/-- `Q₀ = ζ_{k′}^{hB′}`. -/
def g3_Q0 (B : ℕ) (h : ℤ) (k : ℕ) : ℂ := g3_e (h * g3_Bp k B / g3_kp k B)

/-- `q = ζ_k^h e^{−t}`. -/
def g3_q (h : ℤ) (k : ℕ) (t : ℝ) : ℂ := g3_e (h / k) * (Real.exp (-t) : ℂ)

/-- `Q_h = ε q^{B/2}` with `q^{B/2} = e^{πihB′/k′} e^{−Bt/2}`. -/
def g3_Qh (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B)) * (Real.exp (-(B / 2 * t)) : ℂ)

lemma g3_kp_spec {k : ℕ} (hk : 0 < k) (B : ℕ) :
    0 < g3_kp k B ∧ g3_kp k B * Nat.gcd k B = k ∧ g3_Bp k B * Nat.gcd k B = B ∧
      Nat.Coprime (g3_kp k B) (g3_Bp k B) := by
  have hg : 0 < Nat.gcd k B := Nat.gcd_pos_of_pos_left _ hk
  refine ⟨Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _)) hg,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
    Nat.coprime_div_gcd_div_gcd hg⟩

lemma g3_coprime_hBp {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k) (B : ℕ) :
    IsCoprime (h * g3_Bp k B) (g3_kp k B) := by
  obtain ⟨-, h1, -, h3⟩ := g3_kp_spec hk B
  have hh : IsCoprime h (g3_kp k B : ℤ) := by
    rw [← h1, Nat.cast_mul] at hhk; exact hhk.of_mul_right_left
  exact hh.mul_left (Nat.isCoprime_iff_coprime.2 h3.symm)

/-- `(4.2)`: `Q_{h,0}^{k′} = −1` for `Q_{h,0} = ε e^{πihB′/k′}`. -/
lemma g3_Qh0_pow {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k) (B : ℕ) :
    (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))) ^ g3_kp k B = -1 := by
  obtain ⟨hk0, -, -, -⟩ := g3_kp_spec hk B
  have hc := g3_coprime_hBp hk hhk B
  set j : ℤ := h * g3_Bp k B
  set n := g3_kp k B
  have hn : (n : ℝ) ≠ 0 := by positivity
  have e1 : g3_e ((h : ℝ) * (g3_Bp k B : ℝ) / (2 * n)) ^ n = g3_e (1 / 2) ^ j := by
    rw [g3_e_pow, g3_e_zpow]; congr 1; simp only [j]; push_cast; field_simp
  rw [mul_pow, e1, g3_e_half, g3_eps, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
  apply Odd.neg_one_zpow
  rcases Int.even_or_odd j with hj | hj
  · have hno : Odd (n : ℤ) := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨r, hr⟩
      obtain ⟨u, hu⟩ := hj
      have := hc.isUnit_of_dvd' (x := 2) ⟨u, by rw [hu]; ring⟩ ⟨r, by rw [hr]; ring⟩
      rw [Int.isUnit_iff] at this; omega
    exact (Int.odd_mul.2 ⟨by simpa [Int.odd_sub] using hj, hno⟩).add_even hj
  · have : Even ((j - 1) * n) := (Int.even_mul.2 (Or.inl (by simpa [Int.even_sub] using hj)))
    exact this.add_odd hj

lemma g3_q_pow_B {h : ℤ} {k : ℕ} (hk : 0 < k) (B : ℕ) (t : ℝ) :
    g3_q h k t ^ B = g3_Qt (g3_Q0 B h k) B t := by
  obtain ⟨hk0, h1, h2, -⟩ := g3_kp_spec hk B
  have hg : (0 : ℝ) < Nat.gcd k B := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hk
  rw [g3_q, mul_pow, g3_e_pow, ← ofReal_pow, ← Real.exp_nat_mul, g3_Qt, g3_Q0]
  congr 2
  · have hk' : (k : ℝ) = g3_kp k B * Nat.gcd k B := by exact_mod_cast h1.symm
    have hB' : (B : ℝ) = g3_Bp k B * Nat.gcd k B := by exact_mod_cast h2.symm
    have : (g3_kp k B : ℝ) ≠ 0 := by positivity
    rw [hk', hB']; field_simp
  · ring_nf

lemma g3_X_eq {a : ℤ} {b : ℕ} (A h : ℤ) (k : ℕ) (t : ℝ) :
    g3_e ((a : ℝ) / b) * g3_q h k t ^ A = g3_Xt (g3_X0 a b A h k) A t := by
  rw [g3_q, mul_zpow, g3_e_zpow, ← ofReal_zpow, g3_exp_zpow, g3_Xt, g3_X0, ← mul_assoc,
    ← g3_e_add]
  congr 2
  · ring_nf
  · ring_nf

/-- The original variables satisfy the hypotheses of the normalized statements: `Q₀` is a
primitive `k′`-th root of unity, `‖X₀‖ = 1`, `X₀^{k′} = e(s)` with `|s| = ‖α‖ < 1/6`,
`Q_{h,0}² = Q₀`, `Q_{h,0}^{k′} = −1` (4.2), and `X ≠ Qⁿ` for `t > 0`. -/
lemma g3_orig_hyps {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (A : ℤ) {B : ℕ}
    (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    0 < g3_kp k B ∧ IsPrimitiveRoot (g3_Q0 B h k) (g3_kp k B) ∧ ‖g3_X0 a b A h k‖ = 1 ∧
      (∃ s : ℝ, |s| < 1 / 6 ∧ g3_X0 a b A h k ^ g3_kp k B = g3_e s ∧
        |s| = min (g3_alpha a b A B h k) (1 - g3_alpha a b A B h k)) ∧
      (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))) ^ 2 = g3_Q0 B h k ∧
      (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))) ^ g3_kp k B = -1 ∧
      ∀ N : ℤ, ¬(g3_X0 a b A h k = g3_Q0 B h k ^ N ∧ A = N * B) := by
  obtain ⟨hk0, h1, h2, -⟩ := g3_kp_spec hk B
  have hc := g3_coprime_hBp hk hhk B
  set n := g3_kp k B
  have hq' : IsPrimitiveRoot (g3_Q0 B h k) n := by
    have := g3_e_prim hk0 hc
    rw [g3_Q0]; convert this using 2; push_cast; ring
  set α := g3_alpha a b A B h k
  have hα0 : 0 ≤ α := Int.fract_nonneg _
  have hα1 : α < 1 := Int.fract_lt_one _
  set s : ℝ := if α < 1 / 2 then α else α - 1
  have hs : |s| < 1 / 6 := by
    simp only [s]
    split_ifs with h'
    · rw [abs_of_nonneg hα0]; rcases hα with h'' | h'' <;> linarith
    · rw [abs_of_neg (by linarith)]; rcases hα with h'' | h'' <;> linarith
  have hXs : g3_X0 a b A h k ^ n = g3_e s := by
    rw [g3_X0, g3_e_pow]
    have : g3_e α = g3_e s := by
      simp only [s]; split_ifs
      · rfl
      · rw [show α - 1 = α + ((-1 : ℤ) : ℝ) by push_cast; ring, g3_e_add_int]
    rw [← this, show α = Int.fract (n * ((a : ℝ) / b + A * h / k)) from rfl, Int.fract,
      sub_eq_add_neg, ← Int.cast_neg, g3_e_add_int]
  have hX : ‖g3_X0 a b A h k‖ = 1 := g3_norm_e _
  have hQh2 : (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * n))) ^ 2 = g3_Q0 B h k := by
    have he : g3_eps h k B ^ 2 = 1 := by
      rw [g3_eps, ← zpow_natCast, ← zpow_mul]
      exact Even.neg_one_zpow ⟨h * g3_Bp k B - 1, by push_cast; ring⟩
    rw [mul_pow, he, one_mul, g3_e_pow, g3_Q0]
    congr 1; have : (n : ℝ) ≠ 0 := by positivity
    change _ = _ / (n : ℝ)
    field_simp
    push_cast; ring
  have hQhm := g3_Qh0_pow hk hhk B
  have hpole : ∀ N : ℤ, ¬(g3_X0 a b A h k = g3_Q0 B h k ^ N ∧ A = N * B) := by
    rintro N ⟨hN1, hN2⟩
    have hg : (0 : ℝ) < Nat.gcd k B := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hk
    have hk' : (k : ℝ) = n * Nat.gcd k B := by exact_mod_cast h1.symm
    have hB' : (B : ℝ) = g3_Bp k B * Nat.gcd k B := by exact_mod_cast h2.symm
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hA : (A : ℝ) = N * B := by exact_mod_cast hN2
    rw [g3_Q0, g3_e_zpow, g3_X0, g3_e_add] at hN1
    have hb1 : g3_e ((a : ℝ) / b) = 1 := by
      have e2 : g3_e ((A : ℝ) * h / k) = g3_e (N * (h * g3_Bp k B / n)) := by
        congr 1; rw [hA, hk', hB']; field_simp
      rw [e2] at hN1
      have hne : g3_e (N * (h * g3_Bp k B / n)) ≠ 0 := by
        rw [← norm_ne_zero_iff, g3_norm_e]; norm_num
      exact mul_right_cancel₀ hne (by rw [hN1, one_mul])
    obtain ⟨M, hM⟩ := (g3_e_eq_one_iff _).1 hb1
    have hbR : (b : ℝ) ≠ 0 := by positivity
    have haM : a = M * b := by
      have : (a : ℝ) = M * b := by field_simp at hM; linarith
      exact_mod_cast this
    have hu := hab.isUnit_of_dvd' (x := (b : ℤ)) ⟨M, by rw [haM]; ring⟩ dvd_rfl
    rw [Int.isUnit_iff] at hu
    have hb1' : b = 1 := by omega
    exact hBA hb1' ⟨N, by rw [hN2]; ring⟩
  have hsα : |s| = min α (1 - α) := by
    simp only [s]
    split_ifs with h'
    · rw [abs_of_nonneg hα0, min_eq_left (by linarith)]
    · rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  exact ⟨hk0, hq', hX, ⟨s, hs, hXs, hsα⟩, hQh2, hQhm, hpole⟩

lemma g3_Qh_eq (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) :
    g3_Qh B h k t = g3_Qht (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))) B t := by
  rw [g3_Qh, g3_Qht, g3_xt]

/-- **v238 Lemma P319 (a)**, the exact decomposition (4.3): for every `t > 0`,
`g₃(X, Q) − M^ε(q) = −X⁻¹ + X⁻² g̃_t(X, Q) + AL_ε(X, Q)` with `X = ζ_b^a q^A`, `Q = q^B`,
`q = ζ_k^h e^{−t}`, `Q_h = εq^{B/2}`, `ε = (−1)^{hB′−1}`.

Scope: `a, A, h ∈ ℤ`, `b, B, k ∈ ℕ` positive, `(a, b) = 1`, `(h, k) = 1`, `B ∤ A` if `b = 1`,
`‖α‖ < 1/6`; `g̃_t` is `g3_gt` (indexed from `0`), `AL_ε` is `g3_AL`, `M^ε` is `g3_Mf`. The
identity of Jang–Löbrich (arXiv:1504.05365v3, proof of Lemma 3.6, p. 8, with `(q)∞²`) is the
explicit hypothesis `hJL : g3_JL7`, the cited result. Nothing else omitted.

[formalises: v238 Lemma P319 (a, (4.3))] -/
theorem lemmaP319_a_decomp (hJL : g3_JL7) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k)
    {t : ℝ} (ht : 0 < t) :
    g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
        g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t) =
      -(g3_e ((a : ℝ) / b) * g3_q h k t ^ A)⁻¹ + (g3_e ((a : ℝ) / b) * g3_q h k t ^ A)⁻¹ ^ 2 *
          g3_gt (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) +
        g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t) := by
  obtain ⟨hk0, hq, hX, ⟨s, hs, hXs, -⟩, hQh2, hQhm, hpole⟩ :=
    g3_orig_hyps hb hab A hBA hk hhk hα
  rw [g3_X_eq, g3_q_pow_B hk, g3_Qh_eq]
  exact g3_decomp_norm hJL hk0 hq hX hs hXs hQh2 hQhm A hB hpole ht

/-- **v238 Lemma P319 (a)**, the decay (4.5) of the Appell–Lerch term, with a loss
`e^{K/√t}`: there are `C, K > 0` with
`|AL_ε(X, Q)| ≤ C exp(−(2π²/(k′²Bt))(1/6 − ‖α‖) + K/√t)` for `0 < t ≤ 1`; in particular
`AL_ε(X, Q) → 0` as `t → 0⁺`.

Scope: assumptions as in `lemmaP319_a_decomp` (`hJL` is not needed here). The addendum's
(4.5) is `O(exp(−(2π²/(k′²Bt))(1/6 − ‖α‖)))`; the proof here avoids modular transformations
(it uses `(x; Q)∞ = exp(−Σ xⁿ/(n(1 − Qⁿ)))` and `Re Li₂(e(θ)) = π²B₂(θ)`) and loses the
factor `e^{K/√t}`, which does not affect the limit `0`. The decay rate itself is weaker than
the addendum's by that factor; nothing else omitted.

[formalises: v238 Lemma P319 (a, (4.5) up to a factor e^{K/√t})] -/
theorem lemmaP319_a_decay {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    (∃ C > 0, ∃ K > 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t)‖ ≤
        C * Real.exp (-(2 * π ^ 2 / (g3_kp k B ^ 2 * B * t)) *
          (1 / 6 - min (g3_alpha a b A B h k) (1 - g3_alpha a b A B h k)) + K / √t)) ∧
    Tendsto (fun t ↦ g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B)
      (g3_Qh B h k t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hk0, hq, hX, ⟨s, hs, hXs, hsα⟩, hQh2, hQhm, -⟩ :=
    g3_orig_hyps hb hab A hBA hk hhk hα
  have hQ1 : ‖g3_Q0 B h k‖ = 1 := hq.norm'_eq_one hk0.ne'
  have hQh : ‖g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))‖ = 1 := by
    have : ‖g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))‖ ^ 2 = 1 := by
      rw [← norm_pow, hQh2, hQ1]
    nlinarith [norm_nonneg (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))),
      sq_nonneg (‖g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))‖ - 1)]
  have e : ∀ t, g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t) =
      g3_AL (g3_Xt (g3_X0 a b A h k) A t) (g3_Qt (g3_Q0 B h k) B t)
        (g3_Qht (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))) B t) := fun t ↦ by
    rw [g3_X_eq, g3_q_pow_B hk, g3_Qh_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, K, hK, hb'⟩ := g3_AL_decay hk0 hq hX hs hXs hQh hQhm A hB
    refine ⟨C, hC, K, hK, fun t ht0 ht1 ↦ ?_⟩
    rw [e, ← hsα]; exact hb' t ht0 ht1
  · simp only [e]; exact g3_AL_tendsto hk0 hq hX hs hXs hQh hQhm A hB

/-- **v238 Lemma P319 (b)**, (4.6): `−X⁻¹ + X⁻² g̃_t(X, Q) → F_{k′}^{tail}(X₀; Q₀)` as `t → 0⁺`.

Scope: assumptions as in `lemmaP319_a_decomp`, without `hJL`. The proof is
the addendum's dominated convergence by blocks of length `k′`. Nothing omitted.

[formalises: v238 Lemma P319 (b)] -/
theorem lemmaP319_b {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    Tendsto (fun t ↦ -(g3_e ((a : ℝ) / b) * g3_q h k t ^ A)⁻¹ +
      (g3_e ((a : ℝ) / b) * g3_q h k t ^ A)⁻¹ ^ 2 *
        g3_gt (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B)) (𝓝[>] 0)
      (𝓝 (g3_Ftail (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨hk0, hq, hX, ⟨s, hs, hXs, -⟩, -, -, -⟩ := g3_orig_hyps hb hab A hBA hk hhk hα
  have hc : 1 / 2 < (g3_X0 a b A h k ^ g3_kp k B).re := by rw [hXs]; exact g3_e_re_gt hs
  refine (g3_tail_limit (A := A) hk0 hq hX hB hc).congr fun t ↦ ?_
  rw [g3_X_eq, g3_q_pow_B hk]

/-- **v238 Lemma P319 (a)**: the exact decomposition (4.3) (`lemmaP319_a_decomp`) and the decay
(4.5) of the Appell–Lerch term (`lemmaP319_a_decay`).

Scope: as in the parts: the identity (7) of Jang–Löbrich (arXiv:1504.05365v3, proof of
Lemma 3.6, p. 8) is the explicit hypothesis `g3_JL7` of the decomposition, and the decay bound
carries an extra factor `e^{K/√t}` compared with (4.5).

[formalises: v238 Lemma P319 (a, (4.3) and (4.5) up to a factor e^{K/√t})] -/
theorem lemmaP319_a :
    type_of% @lemmaP319_a_decomp ∧ type_of% @lemmaP319_a_decay :=
  ⟨@lemmaP319_a_decomp, @lemmaP319_a_decay⟩

/-- **v238 Lemma P319**, both parts: (a) (4.3) and (4.5) (`lemmaP319_a`), (b) (4.6)
(`lemmaP319_b`).

Scope: as in the parts (cited identity `g3_JL7` as hypothesis of (4.3); (4.5) with an extra
factor `e^{K/√t}`); the statements are those of the parts, quantified over all their arguments.

[formalises: v238 Lemma P319 (a, b; (4.5) up to a factor e^{K/√t})] -/
theorem lemmaP319 : type_of% @lemmaP319_a ∧ type_of% @lemmaP319_b :=
  ⟨@lemmaP319_a, @lemmaP319_b⟩

/-- **v238 Theorem 251.** Given the cited identity of Jang–Löbrich (`g3_JL7`): let `b, B, k > 0`,
`(a, b) = 1`, `(h, k) = 1`, `B ∤ A` if `b = 1`, `k′ = k/(k, B)`, `B′ = B/(k, B)`,
`α = {k′(a/b + Ah/k)}` with `‖α‖ < 1/6`, `ε = (−1)^{hB′−1}`, and `q = ζ_k^h e^{−t}`. Then
`g₃(ζ_b^a q^A, q^B) − M^ε(q) → G_{k′}(X₀; Q₀)` as `t → 0⁺`, with `M^ε` the form (4.1). -/
theorem g3_theorem251 (hJL : g3_JL7) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
      g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
      (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨hk0, hq, hX, ⟨s, hs, hXs, -⟩, hQh2, hQhm, hpole⟩ :=
    g3_orig_hyps hb hab A hBA hk hhk hα
  refine (g3_thm251_norm hJL hk0 hq hX hs hXs hQh2 hQhm A hB hpole).congr fun t ↦ ?_
  rw [g3_X_eq, g3_q_pow_B hk, g3_Qh_eq]

lemma g3_X0_pow {a : ℤ} {b : ℕ} (A : ℤ) (B : ℕ) (h : ℤ) (k : ℕ) :
    g3_X0 a b A h k ^ g3_kp k B = g3_e (g3_alpha a b A B h k) := by
  rw [g3_X0, g3_e_pow, g3_alpha, Int.fract, sub_eq_add_neg, ← Int.cast_neg, g3_e_add_int]

/-- **v238 Theorem 251**, the limit (4.8): under the assumptions of
`g3_theorem251`, `g₃(ζ_b^a q^A, q^B) − M^ε(q) → G_{k′}(X₀; Q₀)` as `t → 0⁺`, and
`G_{k′}(X₀; Q₀) = F_{k′}^{tail}(X₀; Q₀) = F_{k′}^{Sch}(X₀; Q₀)`, and `= F_{k′}^{fwd}(X₀; Q₀)`
when `α ≠ 0`.

Scope: `a, A, h ∈ ℤ`, `b, B, k ∈ ℕ` positive (the addendum's `B > 0`, `b > 0`), `(a, b) = 1`,
`(h, k) = 1`, `B ∤ A` if `b = 1`, `‖α‖ < 1/6` (as `α < 1/6 ∨ 5/6 < α`, `α = g3_alpha ∈ [0, 1)`);
the limit is the radial one, `q = ζ_k^h e^{−t}`, `t → 0⁺`; `M^ε(q)` is the expression (4.1)
(`g3_Mf` at `Q_h = εq^{B/2}`), its modularity (Jang–Löbrich Lemma 3.1) is not formalised. The
identity (7) of Jang–Löbrich (arXiv:1504.05365v3, proof of Lemma 3.6, p. 8) is the explicit
hypothesis `hJL : g3_JL7`, the cited result. At `α = 0` the expression `F^{fwd}` has
`Δ_{k′}(X₀) = 0` in a denominator, so the last equality is stated for `α ≠ 0`. The final
remark about `3 ∣ k′` is `theorem251_3k`; both together are `theorem251`. -/
theorem theorem251_main (hJL : g3_JL7) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
      g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
      (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) ∧
    g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_Ftail (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) ∧
    g3_Ftail (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) ∧
    (g3_alpha a b A B h k ≠ 0 → g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_Ffwd (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)) := by
  obtain ⟨hk0, hq, hX, ⟨s, hs, hXs, -⟩, -, -, -⟩ := g3_orig_hyps hb hab A hBA hk hhk hα
  have hX0 : g3_X0 a b A h k ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have h3 : 1 + g3_X0 a b A h k ^ (3 * g3_kp k B) ≠ 0 := by
    rw [mul_comm, pow_mul, hXs]
    exact g3_one_add_cube_ne (g3_norm_e s) (g3_e_re_gt hs)
  obtain ⟨e1, e2, e3⟩ := theorem250_pt hk0 hq hX0 h3
  refine ⟨g3_theorem251 hJL hb hab A hB hBA hk hhk hα, e1, e2, fun h0 ↦ e3 ?_⟩
  rw [g3_X0_pow]
  intro h1
  obtain ⟨N, hN⟩ := (g3_e_eq_one_iff _).1 h1
  have h0' : 0 ≤ g3_alpha a b A B h k := Int.fract_nonneg _
  have h1' : g3_alpha a b A B h k < 1 := Int.fract_lt_one _
  have : N = 0 := by
    have a1 : ((-1 : ℤ) : ℝ) < N := by push_cast; linarith
    have a2 : (N : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 a1; have := Int.cast_lt.1 a2; omega
  exact h0 (by rw [hN, this]; simp)

/-- The last clause of **v238 Theorem 251**: when `3 ∣ k′`, `k′ = 3ℓ`, the radial limit is the
corrected naive formula (3.1) of Jang–Löbrich Remark 2.7,
`G_{3ℓ}(X₀; Q₀) = (1 − X₀^{3ℓ} + X₀^{6ℓ})⁻¹ M_ℓ(X₀; Q₀)` (`corollary102_a`; here
`1 + X₀^{9ℓ} ≠ 0` because `‖α‖ < 1/6`). -/
theorem theorem251_3k (hJL : g3_JL7) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k)
    {ℓ : ℕ} (hℓ : g3_kp k B = 3 * ℓ) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
      g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
      (𝓝[>] 0) (𝓝 ((1 - g3_X0 a b A h k ^ (3 * ℓ) + g3_X0 a b A h k ^ (6 * ℓ))⁻¹ *
        g3_M ℓ (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨hk0, hq, hX, ⟨s, hs, hXs, -⟩, -, -, -⟩ := g3_orig_hyps hb hab A hBA hk hhk hα
  have h3 : 1 + g3_X0 a b A h k ^ (3 * g3_kp k B) ≠ 0 := by
    rw [mul_comm, pow_mul, hXs]
    exact g3_one_add_cube_ne (g3_norm_e s) (g3_e_re_gt hs)
  have hℓ0 : 0 < ℓ := by omega
  rw [hℓ] at hq h3
  have hlim := (theorem251_main hJL hb hab A hB hBA hk hhk hα).1
  rw [hℓ, (corollary102_a hℓ0 hq).1 _ h3] at hlim
  exact hlim

/-- **v238 Theorem 251**, whole: the limit (4.8) with the identification of
`G_{k′} = F^{tail} = F^{Sch} = F^{fwd}` (`theorem251_main`) and, for `3 ∣ k′`, the corrected
naive formula (3.1) as the limit (`theorem251_3k`).

Scope: as in `theorem251_main` (`‖α‖ < 1/6`, radial limits; the identity (7) of Jang–Löbrich,
arXiv:1504.05365v3, proof of Lemma 3.6, p. 8, is the explicit hypothesis `g3_JL7`; `M^ε` is the
expression (4.1), its modularity is not formalised; `= F^{fwd}` for `α ≠ 0`). The statements are
those of the parts, quantified over all their arguments.

[formalises: v238 Theorem 251] -/
theorem theorem251 : type_of% @theorem251_main ∧ type_of% @theorem251_3k :=
  ⟨@theorem251_main, @theorem251_3k⟩

/-! ### Corollary 103 -/

lemma g3_cos_lt_half {α : ℝ} (h1 : 1 / 6 < α) (h2 : α < 5 / 6) : (g3_e α).re < 1 / 2 := by
  rw [g3_e, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
  have hπ := Real.pi_pos
  rcases le_total α (1 / 2) with h | h
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · rw [show 2 * π * α = 2 * π - 2 * π * (1 - α) by ring, Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- `q^{B/2} = e^{πihB′/k′} e^{−Bt/2}`. -/
def g3_qhalf (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  g3_e (h * g3_Bp k B / (2 * g3_kp k B)) * (Real.exp (-(B / 2 * t)) : ℂ)

/-- The forms `M^ε` of (4.1) along the ray `q = ζ_k^h e^{−t}`, for `ε = ±1`. -/
def g3_Mpm (ε : ℂ) (a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (ε * g3_qhalf B h k t)

/-- **Cited (Jang–Löbrich, arXiv:1504.05365v3, Theorem 2.5)**, as used in the proof of
Corollary 103: for `α = {k′(a/b + Ah/k)} ∈ (1/6, 5/6)` (the convergent range) the radial
limit of `g₃(ζ_b^a q^A, q^B)` at `q → ζ_k^h` is `F_{k′}^{fwd}(X₀; Q₀)`. -/
def g3_JL25 : Prop :=
  ∀ (a : ℤ) (b : ℕ) (A : ℤ) (B : ℕ) (h : ℤ) (k : ℕ), 0 < b → IsCoprime a b → 0 < B →
    (b = 1 → ¬ (B : ℤ) ∣ A) → 0 < k → IsCoprime h k →
    1 / 6 < g3_alpha a b A B h k → g3_alpha a b A B h k < 5 / 6 →
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B)) (𝓝[>] 0)
      (𝓝 (g3_Ffwd (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))

/-- **v238 Corollary 103.** Given the cited results `g3_JL7` and `g3_JL25` of Jang–Löbrich:
under the assumptions of Theorem 251 and `α ∉ {1/6, 5/6}`, some `M ∈ {0, M⁺, M⁻}` has
`g₃(ζ_b^a q^A, q^B) − M(q) → F_{k′}^{Sch}(X₀; Q₀)` (`= G_{k′}(X₀; Q₀)` when `α ≠ 1/2`,
`g3_corollary103_G`). -/
theorem g3_corollary103 (hJL : g3_JL7) (hJL25 : g3_JL25) {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ}
    {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k)
    (hα : g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6) :
    ∃ M ∈ ({0, g3_Mpm 1 a b A B h k, g3_Mpm (-1) a b A B h k} : Set (ℝ → ℂ)),
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
        (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨hk0, -, -, -⟩ := g3_kp_spec hk B
  have hc := g3_coprime_hBp hk hhk B
  have hq : IsPrimitiveRoot (g3_Q0 B h k) (g3_kp k B) := by
    have := g3_e_prim hk0 hc
    rw [g3_Q0]; convert this using 2; push_cast; ring
  have hX : ‖g3_X0 a b A h k‖ = 1 := g3_norm_e _
  have hX0 : g3_X0 a b A h k ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  set α := g3_alpha a b A B h k
  have hα0 : 0 ≤ α := Int.fract_nonneg _
  have hα1 : α < 1 := Int.fract_lt_one _
  have hXm := g3_X0_pow (a := a) (b := b) A B h k
  have hΔ := g3_norm_Δ (m := g3_kp k B) hX
  rw [hXm] at hΔ
  by_cases hmid : 1 / 6 < α ∧ α < 5 / 6
  · refine ⟨0, by simp, ?_⟩
    have hlim := hJL25 a b A B h k hb hab hB hBA hk hhk hmid.1 hmid.2
    have hre := g3_cos_lt_half hmid.1 hmid.2
    have hΔne : g3_Δ (g3_kp k B) (g3_X0 a b A h k) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hΔ; linarith
    have hDne : 1 - g3_Δ (g3_kp k B) (g3_X0 a b A h k) ≠ 0 := by
      intro h0
      have h1 : g3_Δ (g3_kp k B) (g3_X0 a b A h k) = 1 := by linear_combination -h0
      rw [h1, norm_one] at hΔ; linarith
    rw [← g3_Ffwd_eq_FSch hk0 hq hX0 hΔne hDne]
    simpa using hlim
  · have hα' : α < 1 / 6 ∨ 5 / 6 < α := by
      rcases not_and_or.1 hmid with h' | h'
      · exact Or.inl (lt_of_le_of_ne (not_lt.1 h') hα.1)
      · exact Or.inr (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hα.2))
    have h251 := g3_theorem251 hJL hb hab A hB hBA hk hhk hα'
    have hre : 1 / 2 < (g3_e α).re := by
      have hs : |(if α < 1 / 2 then α else α - 1)| < 1 / 6 := by
        split_ifs with h'
        · rw [abs_of_nonneg hα0]; rcases hα' with h'' | h'' <;> linarith
        · rw [abs_of_neg (by linarith)]; rcases hα' with h'' | h'' <;> linarith
      have := g3_e_re_gt hs
      split_ifs at this
      · exact this
      · rwa [show α - 1 = α + ((-1 : ℤ) : ℝ) by push_cast; ring, g3_e_add_int] at this
    have hDne : 1 - g3_Δ (g3_kp k B) (g3_X0 a b A h k) ≠ 0 := by
      intro h0
      have h1 : g3_Δ (g3_kp k B) (g3_X0 a b A h k) = 1 := by linear_combination -h0
      rw [h1, norm_one] at hΔ; linarith
    rw [← g3_Ftail_eq_FSch hk0 hq hX0 hDne]
    have h3 : 1 + g3_X0 a b A h k ^ (3 * g3_kp k B) ≠ 0 := by
      rw [mul_comm, pow_mul, hXm]
      exact g3_one_add_cube_ne (g3_norm_e α) hre
    rw [← g3_G_eq_Ftail hk0 hq hX0 h3]
    have hε : g3_eps h k B = 1 ∨ g3_eps h k B = -1 := by
      rcases Int.even_or_odd (h * g3_Bp k B - 1) with he | ho
      · exact Or.inl (he.neg_one_zpow)
      · exact Or.inr (ho.neg_one_zpow)
    refine ⟨g3_Mpm (g3_eps h k B) a b A B h k, ?_, ?_⟩
    · rcases hε with he | he <;> rw [he] <;> simp
    · refine h251.congr fun t ↦ ?_
      simp only [g3_Mpm, g3_Qh, g3_qhalf, mul_assoc]

/-- Corollary 103 with `G_{k′}(X₀; Q₀)` (Lean's `g3_G`, defined with `(1 + x^{3k′})^{−1}`) as the
limit when moreover `α ≠ 1/2`. -/
theorem g3_corollary103_G (hJL : g3_JL7) (hJL25 : g3_JL25) {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ}
    {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k)
    (hα : g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 ∧
      g3_alpha a b A B h k ≠ 1 / 2) :
    ∃ M ∈ ({0, g3_Mpm 1 a b A B h k, g3_Mpm (-1) a b A B h k} : Set (ℝ → ℂ)),
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
        (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨M, hM, hlim⟩ := g3_corollary103 hJL hJL25 hb hab A hB hBA hk hhk ⟨hα.1, hα.2.1⟩
  obtain ⟨hk0, -, -, -⟩ := g3_kp_spec hk B
  have hc := g3_coprime_hBp hk hhk B
  have hq : IsPrimitiveRoot (g3_Q0 B h k) (g3_kp k B) := by
    have := g3_e_prim hk0 hc
    rw [g3_Q0]; convert this using 2; push_cast; ring
  have hX : ‖g3_X0 a b A h k‖ = 1 := g3_norm_e _
  have hX0 : g3_X0 a b A h k ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have h3 : 1 + g3_X0 a b A h k ^ (3 * g3_kp k B) ≠ 0 := by
    rw [mul_comm, pow_mul, g3_X0_pow, g3_e_pow]
    intro h0
    set α := g3_alpha a b A B h k
    have hα0 : 0 ≤ α := Int.fract_nonneg _
    have hα1 : α < 1 := Int.fract_lt_one _
    have h1 : g3_e ((3 : ℕ) * α - 1 / 2) = 1 := by
      rw [sub_eq_add_neg, g3_e_add, g3_e_neg, g3_e_half, inv_neg, inv_one, mul_neg_one]
      linear_combination -h0
    obtain ⟨N, hN⟩ := (g3_e_eq_one_iff _).1 h1
    push_cast at hN
    have hN0 : -1 < (N : ℝ) := by linarith
    have hN1 : (N : ℝ) < 3 := by linarith
    have : N = 0 ∨ N = 1 ∨ N = 2 := by
      have := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < N by exact_mod_cast hN0)
      have := Int.cast_lt.1 (show (N : ℝ) < ((3 : ℤ) : ℝ) by exact_mod_cast hN1)
      omega
    rcases this with rfl | rfl | rfl <;> push_cast at hN
    · exact hα.1 (by linarith)
    · exact hα.2.2 (by linarith)
    · exact hα.2.1 (by linarith)
  refine ⟨M, hM, ?_⟩
  rwa [(theorem250_pt hk0 hq hX0 h3).1, (theorem250_pt hk0 hq hX0 h3).2.1]

/-- **v238 Corollary 103**: given the cited results of Jang–Löbrich, for every `a, b, A, B`
as in Theorem 251 and every cusp `h/k` with `α = {k′(a/b + Ah/k)} ∉ {1/6, 5/6}` there is
`M ∈ {0, M⁺, M⁻}` (a fixed set of three functions of `q`, independent of `h, k`) with
`g₃(ζ_b^a q^A, q^B) − M(q) → F_{k′}^{Sch}(X₀; Q₀)` (`g3_corollary103`), and the limit is
`G_{k′}(X₀; Q₀)` when moreover `α ≠ 1/2` (`g3_corollary103_G`).

Scope: assumptions as in `theorem251` (with `α ∉ {1/6, 5/6}` in place of `‖α‖ < 1/6`); radial
limits `q = ζ_k^h e^{−t}`, `t → 0⁺`. Cited results as explicit hypotheses: `hJL : g3_JL7`,
identity (7) of Jang–Löbrich (arXiv:1504.05365v3, proof of Lemma 3.6, p. 8), and
`hJL25 : g3_JL25`, their Theorem 2.5 (the radial limit `F_{k′}^{fwd}(X₀; Q₀)` for
`α ∈ (1/6, 5/6)`). `G_{k′}` in the addendum is the rational function; Lean's `g3_G` is the
unreduced quotient with `1 + x^{3k′}` in the denominator, which vanishes at `α = 1/2`, so there
the limit is stated as `F_{k′}^{Sch}`, equal to `G_{k′}` in `K(X)` (`theorem250_ratFunc`). The
modularity of `M^±` (Jang–Löbrich Lemma 3.1: they are weakly holomorphic modular forms) is
cited, not formalised: `M^±` are the explicit functions (4.1). The remark on Rhoades'
Question 1.2 is not formalised.

[formalises: v238 Corollary 103 (limits; modularity of M^± cited, not formalised)] -/
theorem corollary103 :
    type_of% @g3_corollary103 ∧ type_of% @g3_corollary103_G :=
  ⟨@g3_corollary103, @g3_corollary103_G⟩

end MockTheta.G3
