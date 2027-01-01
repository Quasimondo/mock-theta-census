module

public import MockTheta.N35Step
public import MockTheta.N35Check
public import MockTheta.N25C110
public import QSeries.Indefinite.DeltaVanish
import Mathlib.Tactic

/-!
# v247 Theorem 269 and Corollary 110 without hypotheses

`n35_delta_phi` writes `Δ_φ = L̂_φ − R̂_φ = q^{1/10}·Σ_k d_φ(k)q^k` with
`d_φ = θ₄·(a_φ − cone10φ)`. The coefficients are polynomially bounded (through the form
`c₃(2k) − (θ₄·cone10φ)(k)` of `MockTheta.N32.n32_delta_phi`), and `d_φ(k) = 0` for `k ≤ 288`
by the kernel check `n35_hfin288φ` and `n35_conv_θ4_eq_zero_iff`. The valence step
`QSeries.Indefinite.delta_vanish` (`Δ²` is projectively invariant under `Γ(80)` of weight `3`
and vanishes at `i∞` to order `> 576`) gives `d_φ = 0`, hence `a_φ = cone10φ`; likewise for
`ψ`. This removes the hypotheses `n25_HypVal269` of `MockTheta.N25.n25_theorem269` and
`n25_HypT269` of `MockTheta.N25.n25_corollary110`.
-/

@[expose] public section

noncomputable section

open Complex Real MockTheta.N25 MockTheta.N32 QSeries.Modular QSeries.Indefinite

namespace MockTheta.N35

lemma n35_polyBd_mono {c : ℕ → ℂ} {K : ℝ} {D D' : ℕ} (hD : D ≤ D')
    (h : ∀ n, ‖c n‖ ≤ K * ((n : ℝ) + 1) ^ D) : ∀ n, ‖c n‖ ≤ K * ((n : ℝ) + 1) ^ D' := by
  have hK := qser_bound_nonneg h
  intro n
  refine (h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ hD) hK)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma n35_polyBdC_sub {c e : ℕ → ℂ} (hc : PolyBdC c) (he : PolyBdC e) :
    PolyBdC fun n ↦ c n - e n := by
  obtain ⟨K1, D1, h1⟩ := hc
  obtain ⟨K2, D2, h2⟩ := he
  have h1' := n35_polyBd_mono (Nat.le_add_right D1 D2) h1
  have h2' := n35_polyBd_mono (Nat.le_add_left D2 D1) h2
  exact ⟨K1 + K2, D1 + D2, fun n ↦ (norm_sub_le _ _).trans (by linarith [h1' n, h2' n])⟩

lemma n35_polyBdC_two_mul {c : ℕ → ℂ} (hc : PolyBdC c) : PolyBdC fun k ↦ c (2 * k) := by
  obtain ⟨K, D, h⟩ := hc
  have hK := qser_bound_nonneg h
  refine ⟨K * 2 ^ D, D, fun k ↦ (h (2 * k)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ D) hK
  push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma n35_polyBdC_int {a : ℕ → ℤ} (ha : n32_PolyBd a) : PolyBdC fun n ↦ (a n : ℂ) := by
  obtain ⟨K, D, h⟩ := ha
  exact polyBdC_intCast K D h

lemma n35_polyBdC_conv {a b : ℕ → ℤ} (ha : n32_PolyBd a) (hb : n32_PolyBd b) :
    PolyBdC fun n ↦ (n25_conv a b n : ℂ) := by
  have h := polyBdC_conv (n35_polyBdC_int ha) (n35_polyBdC_int hb)
  simpa [n25_conv] using h

lemma n35_dφ_eq (k : ℕ) : n35_dφ k = n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n + 1)) (2 * k) -
    n25_conv n25_θ4c n25_cone10φ k := by
  rw [n35_c3_even_phi, n35_conv_sub]; rfl

lemma n35_dψ_eq (k : ℕ) : n35_dψ k = n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n - 1)) (2 * k) -
    n25_conv n25_θ4c n25_cone10ψ k := by
  rw [n35_c3_even_psi, n35_conv_sub]; rfl

lemma n35_polyBd_dφ : PolyBdC fun k ↦ (n35_dφ k : ℂ) := by
  have h := n35_polyBdC_sub
    (n35_polyBdC_two_mul (n35_polyBdC_conv n32_polyBd_θ3c n32_polyBd_cone5_phi))
    (n35_polyBdC_conv n32_polyBd_θ4c n32_polyBd_cone10φ)
  simpa [n35_dφ_eq] using h

lemma n35_polyBd_dψ : PolyBdC fun k ↦ (n35_dψ k : ℂ) := by
  have h := n35_polyBdC_sub
    (n35_polyBdC_two_mul (n35_polyBdC_conv n32_polyBd_θ3c n32_polyBd_cone5_psi))
    (n35_polyBdC_conv n32_polyBd_θ4c n32_polyBd_cone10ψ)
  simpa [n35_dψ_eq] using h

/-- **`d_φ = 0`** (the valence step). -/
theorem n35_dφ_zero : ∀ k, n35_dφ k = 0 := by
  have h := delta_vanish (u := 2) (ε := 1) (u' := 1) (w0 := 3) (Or.inr rfl) (by norm_num)
    shadowFive_phi shadowTen_phi (s := 1) (Or.inl rfl) n35_polyBd_dφ
    (fun τ hτ ↦ by rw [n35_delta_phi τ hτ]; push_cast; rw [mul_one]; rfl)
    (fun n hn ↦ by
      have := (n35_conv_θ4_eq_zero_iff _ 288).2 (fun m hm ↦ sub_eq_zero.2 (n35_hfin288φ m hm))
        n (by omega)
      simp [n35_dφ, this])
  intro k
  exact_mod_cast h k

/-- **`d_ψ = 0`** (the valence step). -/
theorem n35_dψ_zero : ∀ k, n35_dψ k = 0 := by
  have h := delta_vanish (u := 4) (ε := -1) (u' := -3) (w0 := 1) (Or.inl rfl) (by norm_num)
    shadowFive_psi shadowTen_psi (s := -1) (Or.inr rfl) n35_polyBd_dψ
    (fun τ hτ ↦ by
      rw [n35_delta_psi τ hτ]; push_cast
      rw [show 2 * π * I * τ * -1 / 10 = -(2 * π * I * τ / 10) by ring]; rfl)
    (fun n hn ↦ by
      have := (n35_conv_θ4_eq_zero_iff _ 288).2 (fun m hm ↦ sub_eq_zero.2 (n35_hfin288ψ m hm))
        n (by omega)
      simp [n35_dψ, this])
  intro k
  exact_mod_cast h k

/-- **v247 Theorem 269**: for all `m`,
`(θ₄(0, q)φ₁₀,even(q))[m] = Σ_{x² − 10y² = 10m + 1, x > 0, |10y| < 3x} (−1)^y χ₁₀*(x)` and
`(θ₄(0, q)ψ₁₀,even(q))[m] = Σ_{x² − 10y² = 10m − 1, x > 0, |10y| < 3x} (−1)^y χ̃₁₀*(x)`.

Scope: both identities of the text, coefficient by coefficient, in the form `n25_HypT269` of
`MockTheta.N25C110` (`n25_faφ m`, `n25_faψ m` are the Cauchy products of `θ₄[i]` with
`c(φ₁₀; 2j)`, `c(ψ₁₀; 2j)`; `n25_cone10φ m`, `n25_cone10ψ m` are the cone sums as finite sums
over a box containing all the points). No hypotheses: Zwegers's completions, the cancellation
of the shadows, the multipliers on `Γ(80)` and the projective valence bound are formalised in
`QSeries.Indefinite`/`QSeries.Modular`; the coefficients are checked for `m ≤ 288` in the kernel.
The text uses the valence formula on `Γ′` with bound `36`; here the level is `Γ(80)` and the
bound `288`.

[formalises: v247 Theorem 269] -/
theorem n35_theorem269 : n25_HypT269 := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · have := (n35_conv_θ4_eq_zero_iff_all _).1 n35_dφ_zero m
    exact sub_eq_zero.1 this
  · have := (n35_conv_θ4_eq_zero_iff_all _).1 n35_dψ_zero m
    exact sub_eq_zero.1 this

/-- **v247 Corollary 110**. With `a_φ(m)`, `a_ψ(m)` the coefficients of `θ₄(0, q)φ₁₀,even(q)` and
`θ₄(0, q)ψ₁₀,even(q)` (`n25_faφ`, `n25_faψ`):

1. `a_φ(m) = 0` for `m ≡ 1, 2 (mod 4)` and `a_ψ(m) = 0` for `m ≡ 2, 3 (mod 4)`;
2. `a_φ(4k + 3)` and `a_ψ(4k)` are even for all `k`, and for all `k`
   `c(φ₁₀; 8k + 6) ≡ (θ₃ · A_{φ,3})[k] (mod 8)`, `c(ψ₁₀; 8k) ≡ (θ₃ · A_{ψ,0})[k] (mod 8)`,
   where `A_{φ,3} = Σ_j a_φ(4j + 3) q^j`, `A_{ψ,0} = Σ_j a_ψ(4j) q^j`.

Scope: all clauses of the corollary, without hypotheses (`n25_corollary110` applied to
`n35_theorem269`); power series are encoded by their coefficient sequences in `ℤ` as in
`MockTheta.N25C110`, and `A_{φ,3}, A_{ψ,0} ∈ 2ℤ⟦q⟧` is stated as `Even` for every coefficient.

[formalises: v247 Corollary 110] -/
theorem n35_corollary110 :
    ((∀ m, m % 4 = 1 ∨ m % 4 = 2 → n25_faφ m = 0) ∧
      (∀ m, m % 4 = 2 ∨ m % 4 = 3 → n25_faψ m = 0)) ∧
    ((∀ k, Even (n25_faφ (4 * k + 3))) ∧ (∀ k, Even (n25_faψ (4 * k))) ∧
      (∀ k, n25_cφ (8 * k + 6) ≡
        n25_conv n25_θ3c (fun j ↦ n25_faφ (4 * j + 3)) k [ZMOD 8]) ∧
      (∀ k, n25_cψ (8 * k) ≡ n25_conv n25_θ3c (fun j ↦ n25_faψ (4 * j)) k [ZMOD 8])) :=
  n25_corollary110 n35_theorem269

end MockTheta.N35
