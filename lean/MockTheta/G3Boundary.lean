module

public import MockTheta.G3Radial
public import MockTheta.G3FermatDeriv
import Mathlib.Tactic

/-!
# The g₃ paper, v242 §2–3: the boundary `‖α‖ = 1/6`

* `AL_ε(X, Q) → 0` at `‖α‖ = 1/6`, with rate `O(t^{1/2})` (Lemma P327 states
  `O(exp(−π²/(18k′²Bt)))`): the theta prefactor is `O(t^{1/2})` by the bounds of
  `MockTheta.G3RadialExact`, and the Appell–Lerch sum is `O(1)` by summation by parts against the
  phase `X₀^{k′} = e^{±iπ/3}` (shift `n ↦ n + k′`).
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.G3

variable {m B : ℕ} {Q₀ : ℂ}

/-! ### The theta prefactor -/

/-- The prefactor of `AL`: `‖j(X, Q)/(X³ (Q; Q)_∞ j(XQ_h, Q))‖ ≤ C √t exp(−(2π²/(m²Bt))(1/6 − |s|))`
for `0 < |s| ≤ 1/6`. -/
lemma g3_prefactor_bound {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| ≤ 1 / 6) (hs0 : s ≠ 0) (hXs : X₀ ^ m = g3_e s)
    (hQh : ‖Qh₀‖ = 1) (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g3_j (g3_Xt X₀ A t) (g3_Qt Q₀ B t) / (g3_Xt X₀ A t ^ 3 * (g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞ *
          g3_j (g3_Xt X₀ A t * g3_Qht Qh₀ B t) (g3_Qt Q₀ B t))‖ ≤
        C * √t * Real.exp (-(2 * π ^ 2 / (m ^ 2 * B * t)) * (1 / 6 - |s|)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hXQ : ‖X₀ * Qh₀‖ = 1 := by rw [norm_mul, hX, hQh, one_mul]
  have hXQm : (X₀ * Qh₀) ^ m = -g3_e s := by rw [mul_pow, hXs, hQhm, mul_neg_one]
  have hne : (X₀ * Qh₀) ^ m ≠ 1 := by
    rw [hXQm]; intro h
    have := g3_e_re_nonneg (s := s) (by linarith [abs_nonneg s])
    have h' : (-g3_e s).re = 1 := by rw [h]; simp
    rw [neg_re] at h'; linarith
  have hpole : ∀ n : ℤ, ¬(X₀ = Q₀ ^ n ∧ (A : ℝ) = n * B) := fun n ⟨h1, _⟩ ↦ by
    have : X₀ ^ m = 1 := by
      rw [h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one,
        one_zpow]
    rw [hXs] at this
    obtain ⟨N, hN⟩ := (g3_e_eq_one_iff s).1 this
    have h6 : |(N : ℝ)| ≤ 1 / 6 := hN ▸ hs
    have hN0 : N = 0 := by
      have : |(N : ℝ)| < 1 := by linarith
      have := abs_lt.1 this
      have h1 : (-1 : ℝ) < N := this.1
      have h2 : (N : ℝ) < 1 := this.2
      have : (-1 : ℤ) < N := by exact_mod_cast h1
      have : N < (1 : ℤ) := by exact_mod_cast h2
      omega
    exact hs0 (by rw [hN, hN0]; simp)
  have hP1 := g3_Pj_all hm hq hB hX (A : ℝ) hpole
  have hP3 := g3_Pj_all hm hq hB hXQ ((A : ℝ) + B / 2) fun n ⟨h1, _⟩ ↦ hne (by
    rw [h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow])
  obtain ⟨K1, t1, ht1, h1⟩ := hP1
  obtain ⟨K3, t3, ht3, h3⟩ := hP3
  obtain ⟨K2, h2⟩ := g3_poch_exact (x₀ := Q₀) hm hq hQ1 hB hBR
  rw [hq.pow_eq_one, g3_κ_QQ hm hq hB] at h2
  rw [hXs] at h1
  rw [hXQm] at h3
  obtain ⟨r1, r2, r3, r4, r5⟩ := g3_R_values (s := s) (by linarith)
  refine ⟨Real.exp (3 * |(A : ℝ)| + K1 + K2 + K3), by positivity,
    min (min t1 t3) (min 1 (1 / (B + m * B))), by positivity, fun t ht htt ↦ ?_⟩
  have ht1' : t ≤ t1 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht3' : t ≤ t3 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htone : t ≤ 1 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht2' : t ≤ 1 / (B + m * B) := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨p1, l1⟩ := h1 t ht ht1'
  obtain ⟨p3, l3⟩ := h3 t ht ht3'
  obtain ⟨p2, l2⟩ := h2 t ht ht2'
  rw [← g3_Qt_eq_xt] at p2 l2
  set D := (m : ℝ) * (m * B * t)
  set L := Real.log (1 / t)
  have hsq : √t = Real.exp (-(L / 2)) := by
    have e : 1 / t = Real.exp (L / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast
      rw [show (2 : ℝ) * (L / 2) = L by ring, Real.exp_log (by positivity)]
    have : 1 / √t = Real.exp (L / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (L / 2)).le, ← e, Real.sqrt_div' _ ht.le, Real.sqrt_one]
    rw [Real.exp_neg, ← this, one_div, inv_inv]
  have u1 := (g3_exp_bounds_of_log p1 (F := -((g3_R (g3_e s) + g3_R (g3_e s)⁻¹ + g3_R 1) / D) +
    L / 2) (by convert l1 using 2; ring)).2
  have u3 := (g3_exp_bounds_of_log p3 (F := -((g3_R (-g3_e s) + g3_R (-g3_e s)⁻¹ + g3_R 1) / D) +
    L / 2) (by convert l3 using 2; ring)).1
  have u2 := (g3_exp_bounds_of_log p2 (F := -(g3_R 1 / D) + 1 / 2 * L)
    (by convert l2 using 2; ring)).1
  have hXn : Real.exp (-(3 * |(A : ℝ)|)) ≤ ‖g3_Xt X₀ A t‖ ^ 3 := by
    rw [show ‖g3_Xt X₀ A t‖ = _ from g3_norm_xt hX (A : ℝ) t, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    have h1 : (A : ℝ) * t ≤ |(A : ℝ)| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.le
    have h2 : |(A : ℝ)| * t ≤ |(A : ℝ)| := by nlinarith [abs_nonneg (A : ℝ)]
    linarith
  have hXQh : g3_Xt X₀ A t * g3_Qht Qh₀ B t = g3_xt (X₀ * Qh₀) (A + B / 2) t :=
    g3_xt_mul _ _ _ _ _
  rw [hXQh, norm_div, norm_mul, norm_mul, norm_pow]
  set E1 := Real.exp (-((g3_R (g3_e s) + g3_R (g3_e s)⁻¹ + g3_R 1) / D) + L / 2 + K1)
  set E2 := Real.exp (-(g3_R 1 / D) + 1 / 2 * L - K2)
  set E3 := Real.exp (-((g3_R (-g3_e s) + g3_R (-g3_e s)⁻¹ + g3_R 1) / D) + L / 2 - K3)
  have hden : Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3 ≤
      ‖g3_Xt X₀ A t‖ ^ 3 * ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ *
        ‖g3_j (g3_xt (X₀ * Qh₀) (A + B / 2) t) (g3_Qt Q₀ B t)‖ := by
    gcongr
  have hdpos : 0 < Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3 := by positivity
  have u1' : ‖g3_j (g3_Xt X₀ A t) (g3_Qt Q₀ B t)‖ ≤ E1 := u1
  calc _ ≤ E1 / (Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3) :=
        div_le_div₀ (by positivity) u1' hdpos hden
    _ = _ := by
        have key : ∀ x y z w : ℝ, Real.exp x / (Real.exp y * Real.exp z * Real.exp w) =
            Real.exp (x - y - z - w) := by
          intros; simp only [Real.exp_sub]; field_simp
        simp only [E1, E2, E3]
        rw [key, hsq, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [r1, r2, r3, r4, r5]
        simp only [D]
        field_simp
        ring

/-! ### The Appell–Lerch sum at the boundary: summation by parts -/

lemma g3_abs_exp_sub_exp (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  have h1 := Real.add_one_le_exp (y - x)
  have h2 := Real.add_one_le_exp (x - y)
  rw [Real.exp_sub] at h1 h2
  have ex := Real.exp_pos x
  have ey := Real.exp_pos y
  rw [le_div_iff₀ ex] at h1
  rw [le_div_iff₀ ey] at h2
  rw [abs_le]
  constructor
  · rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith
  · rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith

/-- `Σ_{n∈ℤ} (1 + |n|) ρ^{|n|}`. -/
lemma g3_hasSum_abs_mul {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) * ρ ^ n.natAbs)
      ((1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹ + 2 * (ρ / (1 - ρ) ^ 2)) := by
  have hn : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg h0]; exact h1
  have hA := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have hA' : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ (n + 1)) (ρ / (1 - ρ) ^ 2) := by
    have := (hasSum_nat_add_iff' 1).2 hA
    simpa using this
  have hB : HasSum (fun n : ℤ ↦ (n.natAbs : ℝ) * ρ ^ n.natAbs)
      (ρ / (1 - ρ) ^ 2 + ρ / (1 - ρ) ^ 2) :=
    HasSum.of_nat_of_neg_add_one (by simpa using hA) (hA'.congr_fun fun n ↦ by
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega])
  have := (g3_hasSum_abs h0 h1).add hB
  convert this using 1
  · funext n; ring
  · ring

/-- The Gaussian factor `g(l) = exp(−(Al + (B/2)l²)t)` of the Appell–Lerch terms. -/
def g3_gr (A : ℤ) (B : ℕ) (t : ℝ) (l : ℤ) : ℝ := Real.exp (-((A * l + B / 2 * l ^ 2) * t))

/-- `ρ(l) = exp((A + B/2 − Bl)t)`, the modulus of `w_l`. -/
def g3_rho' (A : ℤ) (B : ℕ) (t : ℝ) (l : ℤ) : ℝ := Real.exp ((A + B / 2 - B * l) * t)

lemma g3_ofReal_exp_zpow (a : ℝ) (n : ℤ) :
    ((Real.exp a : ℝ) : ℂ) ^ n = (Real.exp (n * a) : ℂ) := by
  rw [← ofReal_zpow, g3_exp_zpow]

/-- The Appell–Lerch term as phase × Gaussian / (1 − phase × modulus). -/
lemma g3_ALterm_eq (Qh₀ X₀ : ℂ) (A : ℤ) (B : ℕ) (t : ℝ) (n : ℤ) :
    (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n) =
      (-X₀) ^ n * Qh₀ ^ (n ^ 2) * (g3_gr A B t n : ℂ) /
        (1 - X₀⁻¹ * Qh₀⁻¹ * Q₀ ^ n * (g3_rho' A B t n : ℂ)) := by
  simp only [g3_Xt, g3_Qht, g3_xt, g3_Qt, g3_gr, g3_rho']
  rw [neg_mul_eq_neg_mul, mul_zpow, mul_zpow, mul_zpow, mul_inv, mul_inv, g3_ofReal_exp_zpow,
    g3_ofReal_exp_zpow, g3_ofReal_exp_zpow, ← ofReal_inv, ← ofReal_inv, ← Real.exp_neg,
    ← Real.exp_neg]
  congr 1
  · rw [show (-((A * n + B / 2 * n ^ 2) * t) : ℝ) = n * -(A * t) + ((n ^ 2 : ℤ) : ℝ) * -(B / 2 * t)
      by push_cast; ring, Real.exp_add, ofReal_mul]; ring
  · congr 1
    rw [show ((A + B / 2 - B * n) * t : ℝ) = -(-(A * t)) + -(-(B / 2 * t)) + n * -(B * t) by ring,
      Real.exp_add, Real.exp_add, ofReal_mul, ofReal_mul]; ring

lemma g3_gr_le {A : ℤ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (l : ℤ) :
    g3_gr A B t l ≤ Real.exp ((|(A : ℝ)| + 1) ^ 2 / (2 * B)) * Real.exp (-(√t * l.natAbs)) := by
  rw [g3_gr, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [g3_gauss_le' (A := A) hB ht ht1 l])

lemma g3_exp_shift_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {n l : ℤ} {c : ℕ}
    (h : n.natAbs ≤ l.natAbs + c) :
    Real.exp (-(√t * l.natAbs)) ≤ Real.exp c * Real.exp (-(√t * n.natAbs)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have h' : (n.natAbs : ℝ) ≤ l.natAbs + c := by exact_mod_cast h
  have : √t * n.natAbs ≤ √t * l.natAbs + c := by
    calc √t * n.natAbs ≤ √t * (l.natAbs + c) := by gcongr
      _ = √t * l.natAbs + √t * c := by ring
      _ ≤ _ := by gcongr; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  linarith

/-- One step of the Gaussian: `|g(l+1) − g(l)| ≤ t(|A| + B(|l| + 1))(g(l) + g(l+1))`. -/
lemma g3_gr_step (A : ℤ) (B : ℕ) {t : ℝ} (ht : 0 < t) (l : ℤ) :
    |g3_gr A B t (l + 1) - g3_gr A B t l| ≤
      t * (|(A : ℝ)| + B * (l.natAbs + 1)) * (g3_gr A B t (l + 1) + g3_gr A B t l) := by
  refine (g3_abs_exp_sub_exp _ _).trans ?_
  rw [← g3_gr, ← g3_gr]
  refine mul_le_mul_of_nonneg_right ?_
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hl : |(l : ℝ)| = l.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  rw [show -((A * (l + 1) + B / 2 * (l + 1) ^ 2) * t) - -((A * l + B / 2 * l ^ 2) * t) =
    -(t * (A + B * (l + 1 / 2))) by ring, abs_neg, abs_mul, abs_of_pos ht]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ B)]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [hl]; norm_num

/-- `|g(n+m) − g(n)| ≤ K t (1 + |n|) e^{−√t|n|}`. -/
lemma g3_gr_shift_le {A : ℤ} (hB : 0 < B) (m : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℤ) :
    |g3_gr A B t (n + m) - g3_gr A B t n| ≤
      m * (2 * Real.exp ((|(A : ℝ)| + 1) ^ 2 / (2 * B)) * Real.exp (m + 1) *
        (|(A : ℝ)| + B * (m + 1))) * t * ((1 + n.natAbs) * Real.exp (-(√t * n.natAbs))) := by
  set K₀ := (|(A : ℝ)| + 1) ^ 2 / (2 * B)
  have htel : g3_gr A B t (n + m) - g3_gr A B t n =
      ∑ i ∈ range m, (g3_gr A B t (n + i + 1) - g3_gr A B t (n + i)) := by
    have h := Finset.sum_range_sub (fun i : ℕ ↦ g3_gr A B t (n + i)) m
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at h
    exact h.symm
  rw [htel]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ range m, |g3_gr A B t (n + i + 1) - g3_gr A B t (n + i)| ≤
      2 * Real.exp K₀ * Real.exp (m + 1) * (|(A : ℝ)| + B * (m + 1)) * t *
        ((1 + n.natAbs) * Real.exp (-(√t * n.natAbs))) := fun i hi ↦ by
    have hi' := mem_range.1 hi
    refine (g3_gr_step A B ht (n + i)).trans ?_
    have g1 := (g3_gr_le (A := A) hB ht ht1 (n + i + 1)).trans (mul_le_mul_of_nonneg_left
      (g3_exp_shift_le (c := m + 1) ht ht1 (n := n) (l := n + i + 1) (by omega)) (by positivity))
    have g2 := (g3_gr_le (A := A) hB ht ht1 (n + i)).trans (mul_le_mul_of_nonneg_left
      (g3_exp_shift_le (c := m + 1) ht ht1 (n := n) (l := n + i) (by omega)) (by positivity))
    push_cast at g1 g2
    have hl : ((n + i : ℤ).natAbs : ℝ) ≤ n.natAbs + m := by
      have : (n + i : ℤ).natAbs ≤ n.natAbs + m := by omega
      exact_mod_cast this
    have hE := Real.exp_pos (-(√t * n.natAbs))
    have hc : |(A : ℝ)| + B * ((n + i : ℤ).natAbs + 1) ≤
        (|(A : ℝ)| + B * (m + 1)) * (1 + n.natAbs) := by
      have hB0 : (0 : ℝ) ≤ B := by positivity
      have hA0 := abs_nonneg (A : ℝ)
      have hn0 : (0 : ℝ) ≤ n.natAbs := by positivity
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith [mul_nonneg hB0 (mul_nonneg hm0 hn0), mul_nonneg hA0 hn0]
    have hsum : g3_gr A B t (n + i + 1) + g3_gr A B t (n + i) ≤
        2 * Real.exp K₀ * Real.exp (m + 1) * Real.exp (-(√t * n.natAbs)) := by
      linarith
    have hpos : 0 ≤ g3_gr A B t (n + i + 1) + g3_gr A B t (n + i) :=
      add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    calc _ ≤ t * ((|(A : ℝ)| + B * (m + 1)) * (1 + n.natAbs)) *
          (2 * Real.exp K₀ * Real.exp (m + 1) * Real.exp (-(√t * n.natAbs))) := by
          gcongr
      _ = _ := by ring
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

set_option maxHeartbeats 1000000 in
-- one long estimate with many local definitions
/-- **The Appell–Lerch sum is bounded at the boundary.** For `X₀^m = e(s)` with `|s| ≤ 1/4`,
`e(s) ≠ 1`: the shift `n ↦ n + m` multiplies the phase `(−X₀)ⁿ Q_{h,0}^{n²}` by `e(s)`, so
`(1 − e(s)) Σ = e(s) Σ φ(n)(k(n, n+m) − k(n, n))` with `k` slowly varying. -/
lemma g3_ALsum_cancel {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    {s : ℝ} (hs : |s| ≤ 1 / 4) (hs1 : g3_e s ≠ 1) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) : ∃ C, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' n : ℤ, (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)‖ ≤ C := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have hQh0 : Qh₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hQh]; norm_num)
  have hQ0 : Q₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hQ1]; norm_num)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set ω := g3_e s
  have hω1 : 0 < ‖1 - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hs1))
  set K₀ := (|(A : ℝ)| + 1) ^ 2 / (2 * B)
  set K₁ := (m : ℝ) * (2 * Real.exp K₀ * Real.exp (m + 1) * (|(A : ℝ)| + B * (m + 1)))
  set K₂ := Real.exp K₀ * Real.exp (2 * |(A : ℝ)| + B + 1) * (B * m)
  set K := 2 ^ m * K₁ + 4 ^ m * K₂
  refine ⟨12 * K / ‖1 - ω‖, fun t ht ht1 ↦ ?_⟩
  -- notation
  set φ : ℤ → ℂ := fun n ↦ (-X₀) ^ n * Qh₀ ^ (n ^ 2)
  set ψ : ℤ → ℂ := fun n ↦ X₀⁻¹ * Qh₀⁻¹ * Q₀ ^ n
  set g := g3_gr A B t
  set ρ := g3_rho' A B t
  set kk : ℤ → ℤ → ℂ := fun n l ↦ (g l : ℂ) / (1 - ψ n * (ρ l : ℂ))
  set F : ℤ → ℂ := fun n ↦ (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
    (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)
  have hF : ∀ n, F n = φ n * kk n n := fun n ↦ by
    simp only [F, φ, kk, ψ, g, ρ]; rw [g3_ALterm_eq, mul_div_assoc]
  have hφn : ∀ n, ‖φ n‖ = 1 := fun n ↦ by
    simp only [φ]; rw [norm_mul, norm_zpow, norm_zpow, norm_neg, hX, hQh, one_zpow, one_zpow,
      one_mul]
  have hφ : ∀ n : ℤ, φ (n + m) = ω * φ n := fun n ↦ by
    simp only [φ]
    have e1 : (-X₀) ^ (n + m) = (-X₀) ^ n * ((-1) ^ m * ω) := by
      rw [zpow_add₀ (neg_ne_zero.2 hX0), zpow_natCast, neg_pow, hXs]
    have e2 : Qh₀ ^ ((n + m) ^ 2) = Qh₀ ^ (n ^ 2) * (-1) ^ m := by
      rw [show (n + m) ^ 2 = n ^ 2 + (m : ℤ) * (2 * n + m) by ring, zpow_add₀ hQh0, zpow_mul,
        zpow_natCast, hQhm]
      congr 1
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]; norm_num
    rw [e1, e2]
    have : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination ((-X₀) ^ n * Qh₀ ^ n ^ 2 * ω) * this
  have hψ : ∀ n : ℤ, ψ (n + m) = ψ n := fun n ↦ by
    simp only [ψ]; rw [zpow_add₀ hQ0, zpow_natCast, hq.pow_eq_one, mul_one]
  have hψn : ∀ n, ‖ψ n‖ = 1 := fun n ↦ by
    simp only [ψ]; rw [norm_mul, norm_mul, norm_zpow, norm_inv, norm_inv, hX, hQh, hQ1]; simp
  have hd : ∀ n l, 1 / 2 ^ m ≤ ‖1 - ψ n * (ρ l : ℂ)‖ := fun n l ↦ by
    apply g3_one_sub_lower
    have hQn : (Q₀ ^ n) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow]
    simp only [ψ]
    rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, hXs, hQhm, hQn, ← ofReal_pow, ← g3_e_neg]
    have h0 : 0 ≤ (ρ l) ^ m := pow_nonneg (Real.exp_pos _).le m
    have := g3_e_re_nonneg (s := -s) (by rwa [abs_neg])
    simp only [inv_neg, inv_one, mul_neg, mul_one, neg_mul, neg_re, re_mul_ofReal]
    nlinarith
  have hdpos : ∀ n l, 0 < ‖1 - ψ n * (ρ l : ℂ)‖ := fun n l ↦ lt_of_lt_of_le (by positivity) (hd n l)
  -- summability of `F`
  set ρ₀ := Real.exp (-√t)
  have hρ0 : 0 ≤ ρ₀ := (Real.exp_pos _).le
  have hρ1 : ρ₀ < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.sqrt_pos.2 ht])
  have hρpow : ∀ n : ℤ, Real.exp (-(√t * n.natAbs)) = ρ₀ ^ n.natAbs := fun n ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  have hFb : ∀ n, ‖F n‖ ≤ 2 ^ m * Real.exp K₀ * ρ₀ ^ n.natAbs := fun n ↦ by
    rw [hF, norm_mul, hφn, one_mul, norm_div, norm_real,
      Real.norm_of_nonneg (show 0 ≤ g n from (Real.exp_pos _).le), div_le_iff₀ (hdpos _ _)]
    have := g3_gr_le (A := A) hB ht ht1 n
    rw [hρpow] at this
    calc g n ≤ Real.exp K₀ * ρ₀ ^ n.natAbs := this
      _ = 2 ^ m * Real.exp K₀ * ρ₀ ^ n.natAbs * (1 / 2 ^ m) := by field_simp
      _ ≤ _ := by gcongr; exact hd n n
  have hFs : Summable F :=
    Summable.of_norm_bounded ((g3_hasSum_abs hρ0 hρ1).summable.mul_left _) hFb
  have hFs' : Summable fun n : ℤ ↦ F (n + m) :=
    (Equiv.addRight (m : ℤ)).summable_iff.2 hFs
  have hshift : ∑' n : ℤ, F (n + m) = ∑' n, F n := (Equiv.addRight (m : ℤ)).tsum_eq F
  have hdiff : (1 - ω) * ∑' n, F n = ∑' n : ℤ, ω * (φ n * (kk n (n + m) - kk n n)) := by
    rw [sub_mul, one_mul]
    nth_rewrite 1 [← hshift]
    rw [← tsum_mul_left, ← hFs'.tsum_sub (hFs.mul_left ω)]
    congr 1; funext n
    rw [hF, hF]
    simp only [kk, hψ, hφ]
    ring
  -- the majorant
  have hstep : ∀ n : ℤ, ‖ω * (φ n * (kk n (n + m) - kk n n))‖ ≤
      K * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs) := fun n ↦ by
    rw [norm_mul, norm_mul, g3_norm_e, hφn, one_mul, one_mul]
    set d := 1 - ψ n * (ρ n : ℂ)
    set d' := 1 - ψ n * (ρ (n + m) : ℂ)
    have hd0 := hdpos n n
    have hd0' := hdpos n (n + m)
    have e : kk n (n + m) - kk n n =
        ((g (n + m) - g n : ℝ) : ℂ) / d' + (g n : ℂ) * (ψ n * ((ρ (n + m) - ρ n : ℝ) : ℂ)) /
          (d * d') := by
      change (g (n + m) : ℂ) / d' - (g n : ℂ) / d = _
      have h1 : d ≠ 0 := norm_pos_iff.1 hd0
      have h2 : d' ≠ 0 := norm_pos_iff.1 hd0'
      have hdd : ψ n * ((ρ (n + m) - ρ n : ℝ) : ℂ) = d - d' := by
        simp only [d, d']; push_cast; ring
      rw [hdd]
      field_simp
      push_cast
      ring
    have hρm : ρ (n + m) = ρ n * Real.exp (-(B * m * t)) := by
      simp only [ρ, g3_rho']; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hρd : |ρ (n + m) - ρ n| ≤ ρ n * (B * m * t) := by
      have hle : Real.exp (-(B * m * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : (0 : ℝ) ≤ B * m * t := by positivity
        linarith)
      rw [hρm, show ρ n * Real.exp (-(B * m * t)) - ρ n = -(ρ n * (1 - Real.exp (-(B * m * t))))
        by ring, abs_neg, abs_of_nonneg (mul_nonneg (show 0 ≤ ρ n from (Real.exp_pos _).le)
          (by linarith))]
      refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ρ n from (Real.exp_pos _).le)
      linarith [Real.add_one_le_exp (-(B * m * t))]
    have hgρ : g n * ρ n = g (n + 1) * Real.exp ((2 * A + B) * t) := by
      simp only [g, ρ, g3_gr, g3_rho']; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast
      ring
    have hg1 := (g3_gr_le (A := A) hB ht ht1 (n + 1)).trans (mul_le_mul_of_nonneg_left
      (g3_exp_shift_le (c := 1) ht ht1 (n := n) (l := n + 1) (by omega)) (by positivity))
    have hA2 : Real.exp ((2 * A + B) * t) ≤ Real.exp (2 * |(A : ℝ)| + B) := by
      apply Real.exp_le_exp.2
      have : (2 * A + B : ℝ) ≤ 2 * |(A : ℝ)| + B := by linarith [le_abs_self (A : ℝ)]
      have h0 : (0 : ℝ) ≤ 2 * |(A : ℝ)| + B := by positivity
      nlinarith
    have hgs := g3_gr_shift_le (A := A) hB m ht ht1 n
    rw [hρpow] at hgs hg1
    have hg1' : g (n + 1) ≤ Real.exp K₀ * (Real.exp 1 * ρ₀ ^ n.natAbs) := by
      simpa using hg1
    have hg0 : 0 ≤ g n := (Real.exp_pos _).le
    have hgn1 : 0 ≤ g (n + 1) := (Real.exp_pos _).le
    have hpow0 : 0 ≤ ρ₀ ^ n.natAbs := pow_nonneg hρ0 _
    have hn0 : (0 : ℝ) ≤ n.natAbs := by positivity
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_real, norm_mul, norm_mul, norm_real, norm_real, hψn, one_mul,
      norm_mul, Real.norm_of_nonneg hg0, Real.norm_eq_abs, Real.norm_eq_abs]
    have b1 : |g (n + m) - g n| / ‖d'‖ ≤ 2 ^ m * (K₁ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs)) := by
      rw [div_le_iff₀ hd0']
      calc |g (n + m) - g n| ≤ K₁ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs) := hgs
        _ = 2 ^ m * (K₁ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs)) * (1 / 2 ^ m) := by field_simp
        _ ≤ _ := by gcongr; exact hd n (n + m)
    have b2 : g n * |ρ (n + m) - ρ n| / (‖d‖ * ‖d'‖) ≤
        4 ^ m * (K₂ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs)) := by
      rw [div_le_iff₀ (mul_pos hd0 hd0')]
      have hdd : 1 / 4 ^ m ≤ ‖d‖ * ‖d'‖ := by
        have := mul_le_mul (hd n n) (hd n (n + m)) (by positivity) (norm_nonneg _)
        refine le_trans (le_of_eq ?_) this
        rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
        field_simp
      have hK2 : g n * |ρ (n + m) - ρ n| ≤ K₂ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs) := by
        calc g n * |ρ (n + m) - ρ n| ≤ g n * (ρ n * (B * m * t)) := by gcongr
          _ = g (n + 1) * Real.exp ((2 * A + B) * t) * (B * m * t) := by rw [← hgρ]; ring
          _ ≤ (Real.exp K₀ * (Real.exp 1 * ρ₀ ^ n.natAbs)) * Real.exp (2 * |(A : ℝ)| + B) *
              (B * m * t) := by gcongr
          _ = K₂ * t * ρ₀ ^ n.natAbs := by
              simp only [K₂]; rw [Real.exp_add (2 * |(A : ℝ)| + B) 1]; ring
          _ ≤ _ := by
              have : 0 ≤ K₂ * t := by positivity
              nlinarith [mul_nonneg this (mul_nonneg hn0 hpow0)]
      calc _ ≤ K₂ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs) := hK2
        _ = 4 ^ m * (K₂ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs)) * (1 / 4 ^ m) := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ 2 ^ m * (K₁ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs)) +
          4 ^ m * (K₂ * t * ((1 + n.natAbs) * ρ₀ ^ n.natAbs)) := add_le_add b1 b2
      _ = _ := by simp only [K]; ring
  have hmaj := (g3_hasSum_abs_mul hρ0 hρ1).mul_left (K * t)
  have hbound := tsum_of_norm_bounded hmaj hstep
  rw [← hdiff, norm_mul] at hbound
  rw [le_div_iff₀ hω1, mul_comm]
  refine hbound.trans ?_
  -- the value of the majorant
  have hst := Real.sqrt_pos.2 ht
  have hu : (1 - ρ₀)⁻¹ ≤ 1 + 1 / √t := by
    have := one_div_one_sub_exp_neg_le hst; rwa [one_div] at this
  have hρ1' : 0 < 1 - ρ₀ := by linarith
  have hK : 0 ≤ K := by positivity
  set u := 1 / √t
  have hu1 : 1 ≤ u := by
    rw [le_div_iff₀ hst]; simpa using Real.sqrt_le_one.2 ht1
  have htu : t * u ^ 2 = 1 := by
    simp only [u]; rw [div_pow, Real.sq_sqrt ht.le]; field_simp
  have hinv0 : 0 ≤ (1 - ρ₀)⁻¹ := (inv_pos.2 hρ1').le
  have hsum : (1 - ρ₀)⁻¹ + ρ₀ * (1 - ρ₀)⁻¹ + 2 * (ρ₀ / (1 - ρ₀) ^ 2) ≤ 4 * u + 8 * u ^ 2 := by
    set v := (1 - ρ₀)⁻¹
    have h2 : ρ₀ / (1 - ρ₀) ^ 2 ≤ v ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_of_le_one_left (by positivity) hρ1.le
    have h3 : ρ₀ * v ≤ v := mul_le_of_le_one_left hinv0 hρ1.le
    have h5 : v ≤ 2 * u := by linarith
    have h4 : v ^ 2 ≤ (2 * u) ^ 2 := by gcongr
    linarith
  calc K * t * ((1 - ρ₀)⁻¹ + ρ₀ * (1 - ρ₀)⁻¹ + 2 * (ρ₀ / (1 - ρ₀) ^ 2)) ≤
        K * t * (4 * u + 8 * u ^ 2) := by gcongr
    _ ≤ 12 * K := by
        have : t * (4 * u + 8 * u ^ 2) ≤ 12 := by
          have : t * u ≤ 1 := by nlinarith
          nlinarith
        nlinarith

lemma g3_e_ne_one_of_abs {s : ℝ} (hs0 : s ≠ 0) (hs : |s| < 1) : g3_e s ≠ 1 := by
  intro h
  obtain ⟨N, hN⟩ := (g3_e_eq_one_iff s).1 h
  rw [hN] at hs hs0
  have h1 := abs_lt.1 hs
  have a1 : (-1 : ℤ) < N := by exact_mod_cast h1.1
  have a2 : N < (1 : ℤ) := by exact_mod_cast h1.2
  have : N = 0 := by omega
  exact hs0 (by rw [this]; simp)

/-- **`AL_ε → 0` at the boundary** `‖α‖ = 1/6`, in the normalized variables: `X₀^m = e(s)`,
`|s| = 1/6`; `‖AL‖ ≤ C √t` for `0 < t ≤ t₀`. -/
theorem g3_AL_boundary {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    {s : ℝ} (hs : |s| = 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1) (hQhm : Qh₀ ^ m = -1)
    (A : ℤ) (hB : 0 < B) :
    (∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)‖ ≤ C * √t) ∧
    Tendsto (fun t ↦ g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)) (𝓝[>] 0) (𝓝 0) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, abs_zero] at hs; norm_num at hs
  obtain ⟨C1, hC1, t₀, ht₀, h1⟩ := g3_prefactor_bound hm hq hX hs.le hs0 hXs hQh hQhm A hB
  obtain ⟨C2, h2⟩ := g3_ALsum_cancel hm hq hX (by rw [hs]; norm_num)
    (g3_e_ne_one_of_abs hs0 (by rw [hs]; norm_num)) hXs hQh hQhm A hB
  have hC2 : 0 ≤ C2 := (norm_nonneg _).trans (h2 1 one_pos le_rfl)
  have hbd : ∀ t : ℝ, 0 < t → t ≤ min t₀ 1 →
      ‖g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)‖ ≤ (C1 * (C2 + 1)) * √t := by
    intro t ht htt
    have a := h1 t ht (htt.trans (min_le_left _ _))
    have b := h2 t ht (htt.trans (min_le_right _ _))
    rw [hs, sub_self, mul_zero, Real.exp_zero, mul_one] at a
    rw [g3_AL, norm_mul]
    calc _ ≤ C1 * √t * C2 := mul_le_mul a b (norm_nonneg _) (by positivity)
      _ ≤ C1 * (C2 + 1) * √t := by nlinarith [Real.sqrt_nonneg t]
  refine ⟨⟨C1 * (C2 + 1), by positivity, min t₀ 1, by positivity, hbd⟩, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ ↦ C1 * (C2 + 1) * √t) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).const_mul (C1 * (C2 + 1))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsq
  have hmem : Set.Ioc (0 : ℝ) (min t₀ 1) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with t ht
  exact hbd t ht.1 ht.2

/-- As `g3_orig_hyps`, with `‖α‖ ≤ 1/6` (the boundary included). -/
lemma g3_orig_hyps_le {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (A : ℤ) {B : ℕ}
    (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k ≤ 1 / 6 ∨ 5 / 6 ≤ g3_alpha a b A B h k) :
    0 < g3_kp k B ∧ IsPrimitiveRoot (g3_Q0 B h k) (g3_kp k B) ∧ ‖g3_X0 a b A h k‖ = 1 ∧
      (∃ s : ℝ, |s| ≤ 1 / 6 ∧ g3_X0 a b A h k ^ g3_kp k B = g3_e s ∧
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
  have hs : |s| ≤ 1 / 6 := by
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

/-- **Lemma P327**, in the weak form proved here: at `α ∈ {1/6, 5/6}` there are `C, t₀ > 0` with
`|AL_ε(X, Q)| ≤ C t^{1/2}` for `0 < t ≤ t₀`; in particular `AL_ε(X, Q) → 0` as `t → 0⁺`.

Scope: `a, A, h ∈ ℤ`, `b, B, k ∈ ℕ` positive, `(a, b) = 1`, `(h, k) = 1`, `B ∤ A` if `b = 1`,
`ε = (−1)^{hB′−1}`; `AL_ε` is `g3_AL`. The addendum's rate `O(exp(−π²/(18k′²Bt)))` (Poisson
summation and a contour shift) is **not** proved: only the limit `0` with the rate `O(t^{1/2})`.
The proof: the theta prefactor is `O(t^{1/2})` (exponent `0` at `‖α‖ = 1/6`), and the sum is
`O(1)` by the shift `n ↦ n + k′`, which multiplies the phase by `X₀^{k′} = e(±1/6) ≠ 1`.

[formalises: v242 Lemma P327 (limit 0 with rate O(t^{1/2}), not the exponential rate)] -/
theorem lemmaP327_weak {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6) :
    (∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t)‖ ≤
        C * √t) ∧
    Tendsto (fun t ↦ g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B)
      (g3_Qh B h k t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hk0, hq, hX, ⟨s, -, hXs, hsα⟩, hQh2, hQhm, -⟩ :=
    g3_orig_hyps_le hb hab A hBA hk hhk (by rcases hα with h' | h' <;> rw [h'] <;> norm_num)
  have hs : |s| = 1 / 6 := by rw [hsα]; rcases hα with h' | h' <;> rw [h'] <;> norm_num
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
  obtain ⟨⟨C, hC, t₀, ht₀, hbd⟩, hlim⟩ := g3_AL_boundary hk0 hq hX hs hXs hQh hQhm A hB
  exact ⟨⟨C, hC, t₀, ht₀, fun t h0 h1 ↦ by rw [e]; exact hbd t h0 h1⟩, by simp only [e]; exact hlim⟩

end MockTheta.G3

end
