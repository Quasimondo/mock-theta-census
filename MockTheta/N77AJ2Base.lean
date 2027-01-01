module

public import MockTheta.N77AJ1AGRed
public import QSeries.AppellLerch.ThreeTerm
public import QSeries.AppellLerch.Special
public import QSeries.Analytic.QPochhammerDissect
import Mathlib.Tactic

/-!
# Tools for the level-`20` theta identities of Andrews–Garvan's reduction

For `q ∈ ℂ`, `0 < |q| < 1`, `N ≥ 1`:

* `n77_aj2_J q N s m = j(s qᵐ; q^N)` (`m ∈ ℤ`) and `n77_aj2_rel`: Weierstrass' three-term
  relation (`QSeries.AppellLerch.jTheta_three_term`) for monomial parameters `x = s_x qᵃ`,
  `zᵢ = sᵢ q^{kᵢ}`, `sᵢ = ±1`;
* the reduction of `j(s qᵐ; q^N)` to `0 ≤ m < N` (`n77_aj2_J_neg`, `n77_aj2_J_add`) and its
  product form (`n77_aj2_J_pos`, `n77_aj2_J_negs`, `n77_aj2_J_m1`);
* `q`-Pochhammer conversions to the atoms `(qʳ; q^M)_∞`: `n77_aj2_split`
  (`(a; Q) = (a; Q²)(aQ; Q²)`), `n77_aj2_negsplit` (`(−a; Q) = (a²; Q²)/(a; Q)`),
  `n77_aj2_dis` (`K`-dissection);
* `n77_aj2_nd`: the nondegeneracy conditions `s qᵏ ∉ (q^N)^ℤ`.
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic

variable {q : ℂ}

/-- `j(s qᵐ; q^N)`. -/
def n77_aj2_J (q : ℂ) (N : ℕ) (s : ℂ) (m : ℤ) : ℂ := jTheta (q ^ N) (s * q ^ m)

lemma n77_aj2_norm_pow (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) : ‖q ^ N‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hN.ne'

lemma n77_aj2_atom_ne (hq : ‖q‖ < 1) {r M : ℕ} (hr : 0 < r) (hM : 0 < M) :
    (q ^ r; q ^ M)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero_of_norm_lt (n77_aj2_norm_pow hq hr) (n77_aj2_norm_pow hq hM)

/-- Nondegeneracy: `s qᵏ ∉ (q^N)^ℤ` for `s = −1`, or `s = 1` and `N ∤ k`. -/
lemma n77_aj2_nd (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} {s : ℂ} {k : ℕ}
    (h : s = -1 ∨ (s = 1 ∧ ¬ (N : ℤ) ∣ k)) (t : ℤ) : s * q ^ k ≠ (q ^ N) ^ t := by
  rcases h with rfl | ⟨rfl, hk⟩
  · have := neg_zpow_ne_pow_pow hq0 hq k N t
    rwa [zpow_natCast, ← neg_one_mul] at this
  · have := zpow_ne_pow_pow hq0 hq hk t
    rwa [zpow_natCast, ← one_mul (q ^ k)] at this

lemma n77_aj2_inv {s : ℂ} (h : s ^ 2 = 1) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, h])

lemma n77_aj2_div {s₀ s₁ : ℂ} (hq0 : q ≠ 0) (h0 : s₀ ^ 2 = 1) (k₀ k₁ : ℕ) :
    s₁ * q ^ k₁ / (s₀ * q ^ k₀) = s₁ * s₀ * q ^ ((k₁ : ℤ) - k₀) := by
  rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_inv, n77_aj2_inv h0]
  ring

lemma n77_aj2_mul3 (sx s₀ s₁ : ℂ) (a k₀ k₁ : ℕ) :
    sx * q ^ a * (s₀ * q ^ k₀) * (s₁ * q ^ k₁) = sx * s₀ * s₁ * q ^ (((a + k₀ + k₁ : ℕ)) : ℤ) := by
  rw [zpow_natCast]; ring

lemma n77_aj2_mul2 (sx s₀ : ℂ) (a k₀ : ℕ) :
    sx * q ^ a * (s₀ * q ^ k₀) = sx * s₀ * q ^ (((a + k₀ : ℕ)) : ℤ) := by
  rw [zpow_natCast]; ring

/-- **Weierstrass' three-term relation for monomial parameters**: `x = s_x qᵃ`, `zᵢ = sᵢq^{kᵢ}`,
`sᵢ² = 1`, nome `q^N`. -/
theorem n77_aj2_rel (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {sx s₀ s₁ s₂ : ℂ}
    (hsx : sx ^ 2 = 1) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (a k₀ k₁ k₂ : ℕ)
    (h0 : ∀ t : ℤ, s₀ * q ^ k₀ ≠ (q ^ N) ^ t) (h1 : ∀ t : ℤ, s₁ * q ^ k₁ ≠ (q ^ N) ^ t)
    (h2 : ∀ t : ℤ, s₂ * q ^ k₂ ≠ (q ^ N) ^ t)
    (hx0 : ∀ t : ℤ, sx * s₀ * q ^ (a + k₀) ≠ (q ^ N) ^ t)
    (hx1 : ∀ t : ℤ, sx * s₁ * q ^ (a + k₁) ≠ (q ^ N) ^ t)
    (hx2 : ∀ t : ℤ, sx * s₂ * q ^ (a + k₂) ≠ (q ^ N) ^ t) :
    s₀ * q ^ k₀ * n77_aj2_J q N (s₁ * s₀) ((k₁ : ℤ) - k₀) *
        n77_aj2_J q N (sx * s₀ * s₁) ((a + k₀ + k₁ : ℕ) : ℤ) * n77_aj2_J q N s₂ (k₂ : ℤ) *
        n77_aj2_J q N (sx * s₂) ((a + k₂ : ℕ) : ℤ) +
      s₁ * q ^ k₁ * n77_aj2_J q N (s₂ * s₁) ((k₂ : ℤ) - k₁) *
        n77_aj2_J q N (sx * s₁ * s₂) ((a + k₁ + k₂ : ℕ) : ℤ) * n77_aj2_J q N s₀ (k₀ : ℤ) *
        n77_aj2_J q N (sx * s₀) ((a + k₀ : ℕ) : ℤ) +
      s₂ * q ^ k₂ * n77_aj2_J q N (s₀ * s₂) ((k₀ : ℤ) - k₂) *
        n77_aj2_J q N (sx * s₂ * s₀) ((a + k₂ + k₀ : ℕ) : ℤ) * n77_aj2_J q N s₁ (k₁ : ℤ) *
        n77_aj2_J q N (sx * s₁) ((a + k₁ : ℕ) : ℤ) = 0 := by
  have hne : ∀ {s : ℂ}, s ^ 2 = 1 → s ≠ 0 := fun h hs ↦ by rw [hs] at h; norm_num at h
  have hQ0 : q ^ N ≠ 0 := pow_ne_zero N hq0
  have hQ := n77_aj2_norm_pow hq hN
  have nz : ∀ {s : ℂ} (k : ℕ), s ^ 2 = 1 → s * q ^ k ≠ 0 := fun k h ↦
    mul_ne_zero (hne h) (pow_ne_zero k hq0)
  have hxq : sx * q ^ a ≠ 0 := nz a hsx
  have e := jTheta_three_term hQ0 hQ hxq (nz k₀ hs₀) (nz k₁ hs₁) (nz k₂ hs₂) h0 h1 h2
    (fun t ↦ by rw [n77_aj2_mul2, zpow_natCast]; exact hx0 t)
    (fun t ↦ by rw [n77_aj2_mul2, zpow_natCast]; exact hx1 t)
    (fun t ↦ by rw [n77_aj2_mul2, zpow_natCast]; exact hx2 t)
  rw [n77_aj2_div hq0 hs₀, n77_aj2_div hq0 hs₁, n77_aj2_div hq0 hs₂, n77_aj2_mul3, n77_aj2_mul3,
    n77_aj2_mul3, n77_aj2_mul2, n77_aj2_mul2, n77_aj2_mul2] at e
  simp only [n77_aj2_J, zpow_natCast]
  exact e

/-- `j(s q^{−r}; q^N) = −(s/qʳ)·j(s qʳ; q^N)` for `s² = 1`. -/
lemma n77_aj2_J_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ^ 2 = 1)
    {m : ℤ} (r : ℕ) (hm : m = -(r : ℤ)) :
    n77_aj2_J q N s m = -(s / q ^ r * n77_aj2_J q N s r) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hz : s * q ^ r ≠ 0 := mul_ne_zero hs0 (pow_ne_zero r hq0)
  have e : s * q ^ m = (s * q ^ r)⁻¹ := by
    rw [hm, zpow_neg, zpow_natCast, mul_inv, n77_aj2_inv hs]
  rw [n77_aj2_J, n77_aj2_J, e, jTheta_inv (n77_aj2_norm_pow hq hN) hz, zpow_natCast,
    div_eq_mul_inv, mul_inv, n77_aj2_inv hs]
  ring

/-- `j(s q^{N+r}; q^N) = −j(s qʳ; q^N)/(s qʳ)` for `s² = 1`. -/
lemma n77_aj2_J_add (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ^ 2 = 1)
    {m : ℤ} (r : ℕ) (hm : m = N + r) :
    n77_aj2_J q N s m = -(n77_aj2_J q N s r / (s * q ^ r)) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hz : s * q ^ r ≠ 0 := mul_ne_zero hs0 (pow_ne_zero r hq0)
  have e : s * q ^ m = q ^ N * (s * q ^ r) := by
    rw [hm, zpow_add₀ hq0, zpow_natCast, zpow_natCast]; ring
  rw [n77_aj2_J, n77_aj2_J, e, jTheta_mul_q (pow_ne_zero N hq0) (n77_aj2_norm_pow hq hN) hz,
    zpow_natCast]

/-- `j(qʳ; q^N) = (qʳ; q^N)(qᵗ; q^N)(q^N; q^N)` for `r + t = N`. -/
lemma n77_aj2_J_pos (hq0 : q ≠ 0) {N : ℕ} {m : ℤ} (r t : ℕ) (hm : m = r) (ht : r + t = N) :
    n77_aj2_J q N 1 m = (q ^ r; q ^ N)_∞ * (q ^ t; q ^ N)_∞ * (q ^ N; q ^ N)_∞ := by
  rw [n77_aj2_J, jTheta, hm, zpow_natCast, one_mul, ← ht, pow_add, mul_div_cancel_left₀ _
    (pow_ne_zero r hq0)]

/-- `j(−qʳ; q^N) = (−qʳ; q^N)(−qᵗ; q^N)(q^N; q^N)` for `r + t = N`. -/
lemma n77_aj2_J_negs (hq0 : q ≠ 0) {N : ℕ} {m : ℤ} (r t : ℕ) (hm : m = r) (ht : r + t = N) :
    n77_aj2_J q N (-1) m = (-q ^ r; q ^ N)_∞ * (-q ^ t; q ^ N)_∞ * (q ^ N; q ^ N)_∞ := by
  have hr := pow_ne_zero r hq0
  rw [n77_aj2_J, jTheta, hm, zpow_natCast, neg_one_mul, ← ht, pow_add,
    show q ^ r * q ^ t / -q ^ r = -q ^ t by field_simp]

/-- `j(−1; q^N) = 2(−q^N; q^N)²(q^N; q^N)`. -/
lemma n77_aj2_J_m1 (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : m = 0) :
    n77_aj2_J q N (-1) m = 2 * (-q ^ N; q ^ N)_∞ ^ 2 * (q ^ N; q ^ N)_∞ := by
  rw [n77_aj2_J, hm, zpow_zero, mul_one, jTheta_neg_one (n77_aj2_norm_pow hq hN)]

/-- `(qʳ; q^N)_∞ = (qʳ; q^M)_∞(qˢ; q^M)_∞` for `M = 2N`, `s = r + N`. -/
lemma n77_aj2_split (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) (M r s : ℕ) (hM : M = 2 * N)
    (hs : s = r + N) : (q ^ r; q ^ N)_∞ = (q ^ r; q ^ M)_∞ * (q ^ s; q ^ M)_∞ := by
  rw [qPochhammerInf_split_an _ (n77_aj2_norm_pow hq hN), hM, hs,
    show (q ^ N) ^ 2 = q ^ (2 * N) by ring, show q ^ r * q ^ N = q ^ (r + N) by ring]

/-- `(−qʳ; q^N)_∞ = (qᵘ; q^M)_∞/((qʳ; q^M)_∞(qˢ; q^M)_∞)` for `M = 2N`, `u = 2r`, `s = r + N`. -/
lemma n77_aj2_negsplit (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 0 < r) (M u s : ℕ)
    (hM : M = 2 * N) (hu : u = 2 * r) (hs : s = r + N) :
    (-q ^ r; q ^ N)_∞ = (q ^ u; q ^ M)_∞ / ((q ^ r; q ^ M)_∞ * (q ^ s; q ^ M)_∞) := by
  rw [← n77_aj2_split hq hN M r s hM hs]
  have h := qPochhammerInf_mul_neg_an (q ^ r) (n77_aj2_norm_pow hq hN)
  rw [eq_div_iff (qPochhammerInf_ne_zero_of_norm_lt (n77_aj2_norm_pow hq hr)
    (n77_aj2_norm_pow hq hN)), mul_comm, h, hM, hu, show (q ^ r) ^ 2 = q ^ (2 * r) by ring,
    show (q ^ N) ^ 2 = q ^ (2 * N) by ring]

/-- `K`-dissection: `(qᵃ; q^m)_∞ = ∏_{j<K} (q^{a+mj}; q^M)_∞` for `M = Km`. -/
lemma n77_aj2_dis (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) (a K M : ℕ) (hK : 0 < K) (hM : M = K * m) :
    (q ^ a; q ^ m)_∞ = ∏ j ∈ range K, (q ^ (a + m * j); q ^ M)_∞ := by
  rw [qPochhammerInf_dissect _ (n77_aj2_norm_pow hq hm) hK, hM]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [pow_add, pow_mul, ← pow_mul, ← pow_mul, mul_comm m K]

end MockTheta.N77
