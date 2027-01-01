module

public import MockTheta.N77U1P392c
public import QSeries.Analytic.RogersRamanujanProd
public import QSeries.Modular.RogersSlater
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

/-!
# v282 Theorem 323: `U₀`, `U₁` at `z = 1, q`, Watson's two-term identities, the lattice `z = qᵐ`

For `0 < |q| < 1`, with `G(q) = 1/((q; q⁵)_∞(q⁴; q⁵)_∞)`, `H(q) = 1/((q²; q⁵)_∞(q³; q⁵)_∞)`
(`n77_u1_G`, `n77_u1_H`), `ϑ₃(q) = Σ_{n∈ℤ} q^{n²}` and `ψ(q) = Σ_{n≥0} q^{n(n+1)/2}`:

* `n77_u1_thm323_1`: `U₀(1) = (−q; q)_∞G(−q)`, `U₁(1) = (−q; q)_∞qH(q⁴)`,
  `U₀(q) = (−q; q)_∞G(q⁴)`, `U₁(q) = (−q; q)_∞qH(−q)` — from Rogers' six series
  (`QSeries/Modular/RogersSlater.lean`) and the Rogers–Ramanujan identities, not through Bailey
  pairs as in the text;
* `n77_u1_thm323_2`: `B₀(1) = f₀ + 2ψ₀ = ϑ₃G(−q) + 2qψ(q²)H(q⁴)`,
  `B₀(q) = f₁ + 2ψ₁ = ϑ₃H(−q) + 2ψ(q²)G(q⁴)`;
* `n77_u1_thm323_3`: `B₀(qᵐ) = P_m B₀(1) + Q_m B₀(q)` and `𝓑(qᵐ) = q^{−m}B₀(q^{1−m})/2` for all
  `m ∈ ℤ`, with `P_m, Q_m ∈ ℤ[q^{±1}]` given by `X_{m+2} = q^{−m−1}(X_m + X_{m+1})`.
-/

@[expose] public section

open Complex Finset Filter Topology LaurentPolynomial
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Modular

/-- `G(q) = 1/((q; q⁵)_∞(q⁴; q⁵)_∞)`. -/
def n77_u1_G (q : ℂ) : ℂ := ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞)⁻¹

/-- `H(q) = 1/((q²; q⁵)_∞(q³; q⁵)_∞)`. -/
def n77_u1_H (q : ℂ) : ℂ := ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞)⁻¹

/-- `ϑ₃(0, q) = Σ_{n∈ℤ} q^{n²}`. -/
def n77_u1_th3 (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n ^ 2)

/-- `ψ(q) = Σ_{n≥0} q^{n(n+1)/2}`. -/
def n77_u1_psi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)

variable {q : ℂ}

lemma n77_u1_G_eq (hq : ‖q‖ < 1) : n77_u1_G q = ∑' j : ℕ, q ^ (j ^ 2) / (q; q)_j := by
  rw [n77_u1_G]; exact (eq_inv_of_mul_eq_one_right (rr_first_prod hq)).symm

lemma n77_u1_H_eq (hq : ‖q‖ < 1) : n77_u1_H q = ∑' j : ℕ, q ^ (j ^ 2 + j) / (q; q)_j := by
  rw [n77_u1_H]; exact (eq_inv_of_mul_eq_one_right (rr_second_prod hq)).symm

lemma n77_u1_odd_poch (hq : ‖q‖ < 1) : (q; q ^ 2)_∞ * (-q; q)_∞ = 1 := by
  have h1 := qPochhammerInf_split_sq q hq
  have h2 := qPochhammerInf_mul_neg_sq q hq
  have h3 := qPochhammerInf_self_ne_zero (norm_sq_lt_one hq)
  rw [h1, show q * q = q ^ 2 by ring] at h2
  apply mul_left_cancel₀ h3
  linear_combination h2

lemma n77_u1_norm_neg (hq : ‖q‖ < 1) : ‖-q‖ < 1 := by rwa [norm_neg]

lemma n77_u1_norm_four (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)

lemma n77_u1_rog (hq : ‖q‖ < 1) {S T : ℂ} (h : (q; q ^ 2)_∞ * S = T) : S = (-q; q)_∞ * T := by
  rw [← h, ← mul_assoc, mul_comm (-q; q)_∞, n77_u1_odd_poch hq, one_mul]

/-- **v282 Theorem 323 (1).** For `|q| < 1`: `U₀(1; q) = (−q; q)_∞G(−q)`,
`U₁(1; q) = (−q; q)_∞·qH(q⁴)`, `U₀(q; q) = (−q; q)_∞G(q⁴)`, `U₁(q; q) = (−q; q)_∞·qH(−q)`.

Scope: `U₀ = n77_u1_U0`, `U₁ = n77_u1_U1`, `G = n77_u1_G`, `H = n77_u1_H` (products); `q ≠ 0`
for `z = q` (the `U`-series contain `z^{−r}`). The proof uses Rogers' identities of
`QSeries/Modular/RogersSlater.lean` and the Rogers–Ramanujan identities instead of `v281`
Lemma P388, Bailey's lemma and the quintuple product.
[formalises: v282 Theorem 323 (1)] -/
theorem n77_u1_thm323_1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_U0 1 q = (-q; q)_∞ * n77_u1_G (-q) ∧
    n77_u1_U1 1 q = (-q; q)_∞ * (q * n77_u1_H (q ^ 4)) ∧
    n77_u1_U0 q q = (-q; q)_∞ * n77_u1_G (q ^ 4) ∧
    n77_u1_U1 q q = (-q; q)_∞ * (q * n77_u1_H (-q)) := by
  have hn := n77_u1_norm_neg hq
  have h4 := n77_u1_norm_four hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n77_u1_G_eq hn]
    refine n77_u1_rog hq ?_
    rw [← rogers_sum_even_Gneg hq, n77_u1_U0]
    congr 1; refine tsum_congr fun r ↦ ?_; simp
  · rw [n77_u1_H_eq h4]
    refine n77_u1_rog hq ?_
    rw [← rogers_sum_odd_H4 hq, mul_left_comm q, ← tsum_mul_left (a := q), n77_u1_U1]
    congr 1; refine tsum_congr fun r ↦ ?_
    rw [one_zpow, one_mul, show r ^ 2 + 2 * r + 1 = (r ^ 2 + 2 * r) + 1 by ring, pow_succ]
    ring
  · rw [n77_u1_G_eq h4]
    refine n77_u1_rog hq ?_
    rw [← rogers_sum_even_G4 hq, n77_u1_U0]
    congr 1; refine tsum_congr fun r ↦ ?_
    rw [zpow_neg, zpow_natCast, pow_add]
    field_simp
  · rw [n77_u1_H_eq hn]
    refine n77_u1_rog hq ?_
    rw [← rogers_sum_odd_Hneg hq, mul_left_comm q, ← tsum_mul_left (a := q), n77_u1_U1]
    congr 1; refine tsum_congr fun r ↦ ?_
    rw [zpow_neg, zpow_natCast, show r ^ 2 + 2 * r + 1 = (r ^ 2 + r) + r + 1 by ring, pow_add,
      pow_add]
    field_simp

/-! ### Part (2) -/

lemma n77_u1_psi_sq (q : ℂ) : n77_u1_psi (q ^ 2) = ∑' n : ℕ, q ^ (n ^ 2 + n) := by
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul]
  congr 1
  have := Nat.even_mul_succ_self n
  rw [Nat.mul_div_cancel' (even_iff_two_dvd.1 this)]
  ring

lemma n77_u1_th1_one (hq : ‖q‖ < 1) : n77_u1_Th1 1 q = 2 * n77_u1_psi (q ^ 2) := by
  rw [n77_u1_Th1, n77_u1_psi_sq]
  have hn : Summable fun n : ℕ ↦ q ^ (n ^ 2 + n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq)
      fun n ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_add_left _ _)
  have h1 : HasSum (fun n : ℕ ↦ (1 : ℂ) ^ (n : ℤ) * q ^ (((n : ℤ)) ^ 2 + n))
      (∑' n : ℕ, q ^ (n ^ 2 + n)) := by
    refine hn.hasSum.congr_fun fun n ↦ ?_
    rw [one_zpow, one_mul, show ((n : ℤ) ^ 2 + n) = ((n ^ 2 + n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℂ) ^ (-((n : ℤ) + 1)) *
      q ^ ((-((n : ℤ) + 1)) ^ 2 + -((n : ℤ) + 1))) (∑' n : ℕ, q ^ (n ^ 2 + n)) := by
    refine hn.hasSum.congr_fun fun n ↦ ?_
    rw [one_zpow, one_mul, show ((-((n : ℤ) + 1)) ^ 2 + -((n : ℤ) + 1)) = ((n ^ 2 + n : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast]
  rw [(HasSum.of_nat_of_neg_add_one (f := fun j : ℤ ↦ (1 : ℂ) ^ j * q ^ (j ^ 2 + j)) h1
    h2).tsum_eq]
  ring

lemma n77_u1_th0_one : n77_u1_Th0 1 q = n77_u1_th3 q := by
  simp [n77_u1_Th0, n77_u1_th3]

lemma n77_u1_th0_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_u1_Th0 q q = 2 * n77_u1_psi (q ^ 2) := by
  rw [← n77_u1_th1_one hq, n77_u1_Th0, n77_u1_Th1]
  refine tsum_congr fun j ↦ ?_
  rw [one_zpow, one_mul, ← zpow_add₀ hq0, add_comm]

lemma n77_u1_th1_q (hq0 : q ≠ 0) : n77_u1_Th1 q q = q⁻¹ * n77_u1_th3 q := by
  rw [n77_u1_th3, n77_u1_Th1, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ q ^ (n ^ 2)),
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [← zpow_add₀ hq0, show (j + 1) ^ 2 = (j + (j ^ 2 + j)) + 1 by ring, zpow_add_one₀ hq0]
  field_simp

/-- **v282 Theorem 323 (2)** (Watson 1937). For `0 < |q| < 1`:
`B₀(1; q) = f₀(q) + 2ψ₀(q) = ϑ₃(0, q)G(−q) + 2qψ(q²)H(q⁴)` and
`B₀(q; q) = f₁(q) + 2ψ₁(q) = ϑ₃(0, q)H(−q) + 2ψ(q²)G(q⁴)`.

Scope: `f₀ = f(1; q)`, `ψ₀ = qF(q; q)`, `f₁ = f(q; q)`, `ψ₁ = F(1; q)` with `f = n77_u1_f`,
`F(w; q) = n21_F q w`; `ϑ₃ = n77_u1_th3`, `ψ = n77_u1_psi`, `G`, `H` as products; `q ≠ 0`.
[formalises: v282 Theorem 323 (2)] -/
theorem n77_u1_thm323_2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_B0 1 q = n77_u1_f 1 q + 2 * (q * n21_F q q) ∧
    n77_u1_B0 1 q = n77_u1_th3 q * n77_u1_G (-q) + 2 * q * n77_u1_psi (q ^ 2) * n77_u1_H (q ^ 4) ∧
    n77_u1_B0 q q = n77_u1_f q q + 2 * n21_F q 1 ∧
    n77_u1_B0 q q = n77_u1_th3 q * n77_u1_H (-q) + 2 * n77_u1_psi (q ^ 2) * n77_u1_G (q ^ 4) := by
  obtain ⟨u1, u2, u3, u4⟩ := n77_u1_thm323_1 hq0 hq
  have hP := qPochhammerInf_neg_self_ne_zero hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n77_u1_B0_eq hq0 hq one_ne_zero, div_one, div_one]; ring
  · rw [(n77_u1_lemmaP392_3 hq0 hq one_ne_zero).1, u1, u2, n77_u1_th0_one, n77_u1_th1_one hq]
    field_simp
  · rw [n77_u1_B0_eq hq0 hq hq0, div_self hq0, mul_div_assoc, div_self hq0, mul_one]
  · rw [(n77_u1_lemmaP392_3 hq0 hq hq0).1, u3, u4, n77_u1_th0_q hq0 hq, n77_u1_th1_q hq0]
    field_simp
    ring

/-! ### Part (3): the lattice `z = qᵐ` -/

/-- Forward recursion: `(X_n, X_{n+1})` from `X_{n+2} = T^{−n−1}(X_n + X_{n+1})`. -/
def n77_u1_fwd (x₀ x₁ : ℤ[T;T⁻¹]) : ℕ → ℤ[T;T⁻¹] × ℤ[T;T⁻¹]
  | 0 => (x₀, x₁)
  | n + 1 => ((n77_u1_fwd x₀ x₁ n).2,
      T (-((n : ℤ) + 1)) * ((n77_u1_fwd x₀ x₁ n).1 + (n77_u1_fwd x₀ x₁ n).2))

/-- Backward recursion: `(X_{−n}, X_{−n+1})` from `X_{−n−1} = T^{−n}X_{−n+1} − X_{−n}`. -/
def n77_u1_bwd (x₀ x₁ : ℤ[T;T⁻¹]) : ℕ → ℤ[T;T⁻¹] × ℤ[T;T⁻¹]
  | 0 => (x₀, x₁)
  | n + 1 => (T (-(n : ℤ)) * (n77_u1_bwd x₀ x₁ n).2 - (n77_u1_bwd x₀ x₁ n).1,
      (n77_u1_bwd x₀ x₁ n).1)

/-- The two-sided sequence with `X₀ = x₀`, `X₁ = x₁` and `X_{m+2} = T^{−m−1}(X_m + X_{m+1})`. -/
def n77_u1_X (x₀ x₁ : ℤ[T;T⁻¹]) : ℤ → ℤ[T;T⁻¹]
  | Int.ofNat n => (n77_u1_fwd x₀ x₁ n).1
  | Int.negSucc n => (n77_u1_bwd x₀ x₁ (n + 1)).1

/-- `P_m` (`P₀ = 1`, `P₁ = 0`). -/
def n77_u1_Pm : ℤ → ℤ[T;T⁻¹] := n77_u1_X 1 0

/-- `Q_m` (`Q₀ = 0`, `Q₁ = 1`). -/
def n77_u1_Qm : ℤ → ℤ[T;T⁻¹] := n77_u1_X 0 1

lemma n77_u1_X_rec (x₀ x₁ : ℤ[T;T⁻¹]) (m : ℤ) :
    n77_u1_X x₀ x₁ (m + 2) = T (-m - 1) * (n77_u1_X x₀ x₁ m + n77_u1_X x₀ x₁ (m + 1)) := by
  rcases m with n | n
  · change (n77_u1_fwd x₀ x₁ (n + 2)).1 =
      _ * ((n77_u1_fwd x₀ x₁ n).1 + (n77_u1_fwd x₀ x₁ (n + 1)).1)
    simp only [n77_u1_fwd]
    congr 1
    simp only [Int.ofNat_eq_natCast]; ring_nf
  · rcases n with _ | n
    · change (n77_u1_fwd x₀ x₁ 1).1 = T 0 * ((n77_u1_bwd x₀ x₁ 1).1 + (n77_u1_fwd x₀ x₁ 0).1)
      simp [n77_u1_fwd, n77_u1_bwd]
    · rcases n with _ | n
      · change (n77_u1_fwd x₀ x₁ 0).1 = T 1 * ((n77_u1_bwd x₀ x₁ 2).1 + (n77_u1_bwd x₀ x₁ 1).1)
        simp only [n77_u1_fwd, n77_u1_bwd]
        push_cast
        rw [sub_add_cancel, ← mul_assoc, ← T_add]
        simp
      · have e1 : Int.negSucc (n + 2) + 2 = Int.negSucc n := by simp [Int.negSucc_eq]; ring
        have e2 : Int.negSucc (n + 2) + 1 = Int.negSucc (n + 1) := by simp [Int.negSucc_eq]; ring
        rw [e1, e2]
        change (n77_u1_bwd x₀ x₁ (n + 1)).1 = _ * ((n77_u1_bwd x₀ x₁ (n + 3)).1 +
          (n77_u1_bwd x₀ x₁ (n + 2)).1)
        have h3 : n77_u1_bwd x₀ x₁ (n + 3) = (T (-((n + 2 : ℕ) : ℤ)) *
            (n77_u1_bwd x₀ x₁ (n + 2)).2 - (n77_u1_bwd x₀ x₁ (n + 2)).1,
            (n77_u1_bwd x₀ x₁ (n + 2)).1) := rfl
        have h2 : (n77_u1_bwd x₀ x₁ (n + 2)).2 = (n77_u1_bwd x₀ x₁ (n + 1)).1 := rfl
        rw [h3]
        dsimp only
        rw [h2, sub_add_cancel, ← mul_assoc, ← T_add,
          show -Int.negSucc (n + 2) - 1 + -((n + 2 : ℕ) : ℤ) = 0 by simp [Int.negSucc_eq],
          T_zero, one_mul]

/-- Two sequences with `a_{m+2} = c_m(a_m + a_{m+1})`, `c_m ≠ 0`, agreeing at `0` and `1`, agree
on `ℤ`. -/
lemma n77_u1_two_sided {a b c : ℤ → ℂ} (hc : ∀ m, c m ≠ 0)
    (ha : ∀ m, a (m + 2) = c m * (a m + a (m + 1)))
    (hb : ∀ m, b (m + 2) = c m * (b m + b (m + 1))) (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    ∀ m, a m = b m := by
  have up : ∀ n : ℕ, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := ha n
      have := hb n
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, ha n, hb n, ih.1, ih.2]
  have down : ∀ n : ℕ, a (-n) = b (-n) ∧ a (-n + 1) = b (-n + 1) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have ea := ha (-((n : ℤ) + 1))
      have eb := hb (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 2 = -n + 1 by ring, show -((n : ℤ) + 1) + 1 = -n by ring] at ea eb
      have hcn := hc (-((n : ℤ) + 1))
      push_cast
      refine ⟨?_, by rw [show -((n : ℤ) + 1) + 1 = -n by ring]; exact ih.1⟩
      have ha' : a (-((n : ℤ) + 1)) = a (-n + 1) / c (-((n : ℤ) + 1)) - a (-n) := by
        rw [ea]; field_simp; ring
      have hb' : b (-((n : ℤ) + 1)) = b (-n + 1) / c (-((n : ℤ) + 1)) - b (-n) := by
        rw [eb]; field_simp; ring
      rw [ha', hb', ih.1, ih.2]
  intro m
  rcases m with n | n
  · exact (up n).1
  · have := (down (n + 1)).1
    simpa [Int.negSucc_eq] using this

/-- The evaluation `ℤ[T;T⁻¹] → ℂ`, `T ↦ q`. -/
def n77_u1_ev (hq0 : q ≠ 0) : ℤ[T;T⁻¹] →+* ℂ := eval₂ (Int.castRingHom ℂ) (Units.mk0 q hq0)

lemma n77_u1_ev_T (hq0 : q ≠ 0) (n : ℤ) : n77_u1_ev hq0 (T n) = q ^ n := by
  simp [n77_u1_ev, eval₂_T]

/-- **v282 Theorem 323 (3).** For `0 < |q| < 1` and every `m ∈ ℤ`:
`B₀(qᵐ; q) = P_m(q)B₀(1; q) + Q_m(q)B₀(q; q)` and `𝓑(qᵐ; q) = q^{−m}B₀(q^{1−m}; q)/2`, where
`P_m, Q_m ∈ ℤ[q^{±1}]` satisfy `(P₀, P₁) = (1, 0)`, `(Q₀, Q₁) = (0, 1)` and
`X_{m+2} = q^{−m−1}(X_m + X_{m+1})` for all `m ∈ ℤ`.

Scope: `P_m = n77_u1_Pm m`, `Q_m = n77_u1_Qm m` in `ℤ[T;T⁻¹]`, evaluated at `T = q`
(`n77_u1_ev`); the modularity remark is not formalised.
[formalises: v282 Theorem 323 (3)] -/
theorem n77_u1_thm323_3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_u1_Pm 0 = 1 ∧ n77_u1_Pm 1 = 0 ∧ n77_u1_Qm 0 = 0 ∧ n77_u1_Qm 1 = 1) ∧
    (∀ m : ℤ, n77_u1_Pm (m + 2) = T (-m - 1) * (n77_u1_Pm m + n77_u1_Pm (m + 1)) ∧
      n77_u1_Qm (m + 2) = T (-m - 1) * (n77_u1_Qm m + n77_u1_Qm (m + 1))) ∧
    ∀ m : ℤ, n77_u1_B0 (q ^ m) q =
        n77_u1_ev hq0 (n77_u1_Pm m) * n77_u1_B0 1 q + n77_u1_ev hq0 (n77_u1_Qm m) * n77_u1_B0 q q ∧
      n77_u1_BB (q ^ m) q = 1 / 2 * q ^ (-m) * n77_u1_B0 (q ^ (1 - m)) q := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun m ↦ ⟨n77_u1_X_rec 1 0 m, n77_u1_X_rec 0 1 m⟩, fun m ↦ ⟨?_, ?_⟩⟩
  · have hrec : ∀ m : ℤ, n77_u1_B0 (q ^ (m + 2)) q =
        q ^ (-m - 1) * (n77_u1_B0 (q ^ m) q + n77_u1_B0 (q ^ (m + 1)) q) := fun m ↦ by
      have h := (n77_u1_lemmaP392_2 hq0 hq (zpow_ne_zero m hq0)).1
      rw [show q * q ^ m = q ^ (m + 1) by rw [zpow_add_one₀ hq0]; ring,
        show q ^ 2 * q ^ m = q ^ (m + 2) by rw [zpow_add₀ hq0]; norm_cast; ring] at h
      rw [show q ^ (-m - 1) = (q ^ (m + 1))⁻¹ by rw [← zpow_neg]; ring_nf]
      have := zpow_ne_zero (m + 1) hq0
      field_simp
      linear_combination -h
    refine n77_u1_two_sided (a := fun m ↦ n77_u1_B0 (q ^ m) q)
      (b := fun m ↦ n77_u1_ev hq0 (n77_u1_Pm m) * n77_u1_B0 1 q +
        n77_u1_ev hq0 (n77_u1_Qm m) * n77_u1_B0 q q) (c := fun m ↦ q ^ (-m - 1))
      (fun m ↦ zpow_ne_zero _ hq0) hrec
      (fun m ↦ ?_) ?_ ?_ m
    rotate_left
    · change n77_u1_B0 (q ^ (0 : ℤ)) q = n77_u1_ev hq0 1 * _ + n77_u1_ev hq0 0 * _
      simp
    · change n77_u1_B0 (q ^ (1 : ℤ)) q = n77_u1_ev hq0 0 * _ + n77_u1_ev hq0 1 * _
      simp
    simp only [n77_u1_Pm, n77_u1_Qm]
    rw [n77_u1_X_rec 1 0 m, n77_u1_X_rec 0 1 m]
    simp only [map_mul, map_add, n77_u1_ev_T]
    ring
  · rw [(n77_u1_lemmaP392_1 hq0 hq (zpow_ne_zero m hq0)).2.2.2.1,
      show q / q ^ m = q ^ (1 - m) by rw [zpow_sub₀ hq0, zpow_one], zpow_neg]
    ring

/-- **v282 Theorem 323.** Parts (1), (2), (3) together.

Scope: as in `n77_u1_thm323_1`, `n77_u1_thm323_2`, `n77_u1_thm323_3`.
[formalises: v282 Theorem 323] -/
theorem n77_u1_thm323 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_u1_U0 1 q = (-q; q)_∞ * n77_u1_G (-q) ∧
      n77_u1_U1 1 q = (-q; q)_∞ * (q * n77_u1_H (q ^ 4)) ∧
      n77_u1_U0 q q = (-q; q)_∞ * n77_u1_G (q ^ 4) ∧
      n77_u1_U1 q q = (-q; q)_∞ * (q * n77_u1_H (-q))) ∧
    (n77_u1_B0 1 q = n77_u1_f 1 q + 2 * (q * n21_F q q) ∧
      n77_u1_B0 1 q =
        n77_u1_th3 q * n77_u1_G (-q) + 2 * q * n77_u1_psi (q ^ 2) * n77_u1_H (q ^ 4) ∧
      n77_u1_B0 q q = n77_u1_f q q + 2 * n21_F q 1 ∧
      n77_u1_B0 q q =
        n77_u1_th3 q * n77_u1_H (-q) + 2 * n77_u1_psi (q ^ 2) * n77_u1_G (q ^ 4)) ∧
    ((n77_u1_Pm 0 = 1 ∧ n77_u1_Pm 1 = 0 ∧ n77_u1_Qm 0 = 0 ∧ n77_u1_Qm 1 = 1) ∧
      (∀ m : ℤ, n77_u1_Pm (m + 2) = T (-m - 1) * (n77_u1_Pm m + n77_u1_Pm (m + 1)) ∧
        n77_u1_Qm (m + 2) = T (-m - 1) * (n77_u1_Qm m + n77_u1_Qm (m + 1))) ∧
      ∀ m : ℤ, n77_u1_B0 (q ^ m) q = n77_u1_ev hq0 (n77_u1_Pm m) * n77_u1_B0 1 q +
          n77_u1_ev hq0 (n77_u1_Qm m) * n77_u1_B0 q q ∧
        n77_u1_BB (q ^ m) q = 1 / 2 * q ^ (-m) * n77_u1_B0 (q ^ (1 - m)) q) :=
  ⟨n77_u1_thm323_1 hq0 hq, n77_u1_thm323_2 hq0 hq, n77_u1_thm323_3 hq0 hq⟩

end MockTheta.N77
