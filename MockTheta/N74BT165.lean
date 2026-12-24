module

public import MockTheta.N74BT170
public import MockTheta.N74BC38
import Mathlib.Tactic

/-!
# v171 Theorem 165: the class of d1151 at roots of unity of even order

`𝔉(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n)` is the case `(a, b, c) = (2, −1, 2)`,
`s₁ = s₂ = +1` of Theorem 170 of v174. The maximiser of `H_even` is `(log 2, log 2)` (Lemma P165
(b) with `N = 1`), so `x₁ = x₂ = x° = 2^{−1/N}`, `μ = π²/6`, `Ξ_f = Ξ_{d,e}` and
`x₁^{d/2}x₂^{e/2} = 2^{−(d+e)/(2N)}`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

lemma n74_b_HN_one (u v : ℝ) : n74_b_HN 1 u v = n74_b_He 2 (-1) 2 u v := by
  simp only [n74_b_HN, n74_b_gN, n74_b_He, n74_b_Q]; push_cast; ring

/-- The maximiser of `H_even` for `(2, −1, 2)` is `(log 2, log 2)`, with value `π²/6`. -/
lemma n74_b_pstar_d1151 :
    n74_b_pstar 2 (-1) 2 = (Real.log 2, Real.log 2) ∧
      n74_b_He 2 (-1) 2 (Real.log 2) (Real.log 2) = π ^ 2 / 6 := by
  obtain ⟨hb1, hb2⟩ := n74_b_P165b (N := 1) one_pos
  have hu : n74_b_uo 1 = Real.log 2 := by simp [n74_b_uo]
  rw [hu, n74_b_HN_one] at hb2
  simp only [Nat.cast_one, one_pow, mul_one] at hb2
  refine ⟨?_, hb2⟩
  obtain ⟨h1, h2, h3⟩ := n74_b_pstar_spec (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have k1 := h3 _ _ hlog hlog
  have k2 := hb1 (n74_b_pstar 2 (-1) 2).1 (n74_b_pstar 2 (-1) 2).2 h1.le h2.le
  rw [hu, n74_b_HN_one] at k2
  simp only [Nat.cast_one, one_pow, mul_one] at k2
  have hQ := n74_b_Q_nonneg (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    (Real.log 2 - (n74_b_pstar 2 (-1) 2).1) (Real.log 2 - (n74_b_pstar 2 (-1) 2).2)
  have hsq : ((n74_b_pstar 2 (-1) 2).1 - Real.log 2) ^ 2 +
      ((n74_b_pstar 2 (-1) 2).2 - Real.log 2) ^ 2 ≤ 0 := by linarith
  have e1 : (n74_b_pstar 2 (-1) 2).1 = Real.log 2 := by
    nlinarith [sq_nonneg ((n74_b_pstar 2 (-1) 2).1 - Real.log 2),
      sq_nonneg ((n74_b_pstar 2 (-1) 2).2 - Real.log 2)]
  have e2 : (n74_b_pstar 2 (-1) 2).2 = Real.log 2 := by
    nlinarith [sq_nonneg ((n74_b_pstar 2 (-1) 2).1 - Real.log 2),
      sq_nonneg ((n74_b_pstar 2 (-1) 2).2 - Real.log 2)]
  exact Prod.ext e1 e2

lemma n74_b_x1_d1151 (M : ℕ) : n74_b_x1 M 2 (-1) 2 = n74_b_xo (2 * M) := by
  rw [n74_b_x1, n74_b_pstar_d1151.1, n74_b_xo, n74_b_uo]

lemma n74_b_x2_d1151 (M : ℕ) : n74_b_x2 M 2 (-1) 2 = n74_b_xo (2 * M) := by
  rw [n74_b_x2, n74_b_pstar_d1151.1, n74_b_xo, n74_b_uo]

/-- `x₁^{d/2}x₂^{e/2}Ξ_f(ζ) = 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ)` for the class of d1151. -/
lemma n74_b_L_d1151 (M : ℕ) (ζ : ℂ) (k l : ℕ) :
    (n74_b_x1 M 2 (-1) 2 : ℂ) ^ (k : ℤ) * (n74_b_x2 M 2 (-1) 2 : ℂ) ^ (l : ℤ) *
      n74_b_Xif M ζ 1 1 2 (-1) 2 k l =
        (n74_b_xo (2 * M) : ℂ) ^ (k + l) * n74_b_Xi (2 * M) ζ k l := by
  rw [n74_b_x1_d1151, n74_b_x2_d1151]
  have hx : (n74_b_xo (2 * M) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [zpow_natCast, zpow_natCast, ← pow_add]
  congr 1
  unfold n74_b_Xif n74_b_Xi
  simp only [n74_b_x1_d1151, n74_b_x2_d1151]
  refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
  have hE : kf_E 2 (-1) 2 (2 * k) (2 * l) c₁ c₂ =
      (c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2 + k * c₁ + l * c₂ := by
    unfold kf_E
    rw [show 2 * (c₁ : ℤ) ^ 2 + 2 * -1 * c₁ * c₂ + 2 * (c₂ : ℤ) ^ 2 + 2 * k * c₁ + 2 * l * c₂ =
      2 * ((c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2 + k * c₁ + l * c₂) by ring]
    omega
  have hX : (n74_b_xo (2 * M) : ℂ) ^ (2 * (c₁ : ℤ) + -1 * c₂) *
      (n74_b_xo (2 * M) : ℂ) ^ (-1 * (c₁ : ℤ) + 2 * c₂) = (n74_b_xo (2 * M) : ℂ) ^ (c₁ + c₂) := by
    rw [← zpow_add₀ hx, ← zpow_natCast]; congr 1; push_cast; ring
  rw [hE, ← hX]
  simp only [one_pow, one_mul, Nat.cast_ofNat, Int.cast_ofNat]
  push_cast
  ring

/-- **v171 Theorem 165.** For even `d = 2k, e = 2l ≥ 0`, at `q = ζe^{−t}`, `ζ` a primitive root
of unity of even order `N = 2M`, `t → 0`: `c·t²·e^{π²/(6N²t)} ≤ |E₂|`,
`|𝔉(d, e)| ≤ (C/t⁴)·e^{π²/(6N²t)}`, and `𝔉(d, e)/E₂ → 2^{−(d+e)/(2N)}·Ξ_{d,e}(ζ)`.

Scope: `𝔉(d, e)` is `n74_b_f ζ t 1 1 2 (−1) 2 d e 1 1`, `E₂ = Σ τ_{Nb₁,Nb₂}` is
`n74_b_E2 M ζ t 2 (−1) 2`, `Ξ_{d,e}` is `n74_b_Xi` and `2^{−1/N}` is `n74_b_xo N` (Corollary 38
file); the lower bound holds eventually as `t → 0⁺`, the upper bound for `0 < t ≤ 1`. Proved as
the case `(2, −1, 2)` of Theorem 170 of v174 (`n74_b_theorem170`), with the maximiser
`(log 2, log 2)` from Lemma P165 (b).
[formalises: v171 Theorem 165] -/
theorem n74_b_theorem165 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (k l : ℕ) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₀ * t ^ 2 * Real.exp (π ^ 2 / (6 * ((2 * M : ℕ) : ℝ) ^ 2 * t)) ≤
        ‖n74_b_E2 M ζ t 2 (-1) 2‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n74_b_f ζ t 1 1 2 (-1) 2 (2 * k) (2 * l) 1 1‖ ≤
        C / t ^ 4 * Real.exp (π ^ 2 / (6 * ((2 * M : ℕ) : ℝ) ^ 2 * t))) ∧
    Tendsto (fun t ↦ n74_b_f ζ t 1 1 2 (-1) 2 (2 * k) (2 * l) 1 1 / n74_b_E2 M ζ t 2 (-1) 2)
      (𝓝[>] 0) (𝓝 ((n74_b_xo (2 * M) : ℂ) ^ (k + l) * n74_b_Xi (2 * M) ζ k l)) := by
  have h1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  obtain ⟨-, hHm, ⟨c₀, hc₀, hlow⟩, hlim, -, -⟩ := n74_b_theorem170 hζ hM h1 h1
    (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) k l
  have hμ : n74_b_Hmax (2 * M) 2 (-1) 2 1 1 = π ^ 2 / 6 := by
    rw [hHm, n74_b_pstar_d1151.1, n74_b_pstar_d1151.2]
  have hexp : ∀ t : ℝ, n74_b_Hmax (2 * M) 2 (-1) 2 1 1 / (((2 * M : ℕ) : ℝ) ^ 2 * t) =
      π ^ 2 / (6 * ((2 * M : ℕ) : ℝ) ^ 2 * t) := fun t ↦ by rw [hμ, div_div]; ring_nf
  obtain ⟨C, hC, hup⟩ := n74_b_theorem167 (by omega : 0 < 2 * M) hζ h1 h1 (2 * k) (2 * l)
    (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (Or.inl rfl)
  refine ⟨⟨c₀, hc₀, by simpa only [hexp] using hlow⟩, ⟨C, hC, fun t ht ht1 ↦ ?_⟩, ?_⟩
  · have := (hup t ht ht1).2; rwa [hexp] at this
  · have := n74_b_L_d1151 M ζ k l
    push_cast at this hlim
    rwa [this] at hlim

end MockTheta.N74
