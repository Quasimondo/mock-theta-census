module

public import MockTheta.N77AC2T332c
import Mathlib.Tactic

/-!
# v286 Corollary 155: convergent-both-sides representations of the ten fifth-order functions

`H₀ = (h₁ + h₄)/2`, `H₁ = (h₂ + h₃)/2` (`n77_ac2_H0`, `n77_ac2_H1`); the representations `M⋆` of
the table (`n77_ac2_F0S`, …, `n77_ac2_f1S`; `χ₀⋆`, `χ₁⋆` are `n77_ac2_chi0S`, `n77_ac2_chi1S`) use
`h_a`, `J₀`, `J₁` at `q` and `q²` and the Euler series `𝓔₁₀(a)`, `𝓔⁻₁₀(a)`.

* `n77_ac2_cor155_out`: the values at `1/q` (the third column; unconditional);
* `n77_ac2_cor155_rhs`: inside the disc each `M⋆(q)` equals the right side of the corresponding
  Andrews–Garvan identity (`Φ`, `Ψ` plus a modular product; unconditional);
* `n77_ac2_cor155_given`: hence `M⋆ = M` inside, given the ten Andrews–Garvan identities
  (`n77_ac2_AG10`, with `n77_ac2_AG0`, `n77_ac2_AG1`; proved through Hickerson; hypotheses).
-/

@[expose] public section

open Finset Filter Topology QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `H₀ = (h₁ + h₄)/2`. -/
def n77_ac2_H0 (q : ℂ) : ℂ := (n77_ac2_h 1 q + n77_ac2_h 4 q) / 2

/-- `H₁ = (h₂ + h₃)/2`. -/
def n77_ac2_H1 (q : ℂ) : ℂ := (n77_ac2_h 2 q + n77_ac2_h 3 q) / 2

/-- `F₀⋆ = 1 + H₀ − q⁻¹J₁(q²)𝓔₁₀(2)𝓔₁₀(5)𝓔₁₀(8)`. -/
def n77_ac2_F0S (q : ℂ) : ℂ := 1 + n77_ac2_H0 q -
  q⁻¹ * n77_ac2_J1 (q ^ 2) * n77_ac2_E 10 2 q * n77_ac2_E 10 5 q * n77_ac2_E 10 8 q

/-- `F₁⋆ = H₁ + J₀(q²)𝓔₁₀(4)𝓔₁₀(5)𝓔₁₀(6)`. -/
def n77_ac2_F1S (q : ℂ) : ℂ := n77_ac2_H1 q +
  n77_ac2_J0 (q ^ 2) * n77_ac2_E 10 4 q * n77_ac2_E 10 5 q * n77_ac2_E 10 6 q

/-- `φ₀(−q)⋆ = −H₀ + J₀(q²)𝓔⁻₁₀(5)𝓔₁₀(2)𝓔₁₀(3)𝓔₁₀(7)𝓔₁₀(8)`. -/
def n77_ac2_phi0S (q : ℂ) : ℂ := -n77_ac2_H0 q + n77_ac2_J0 (q ^ 2) * n77_ac2_Em 10 5 q *
  n77_ac2_E 10 2 q * n77_ac2_E 10 3 q * n77_ac2_E 10 7 q * n77_ac2_E 10 8 q

/-- `φ₁(−q)⋆ = qH₁ − q⁻¹J₁(q²)𝓔⁻₁₀(5)𝓔₁₀(1)𝓔₁₀(4)𝓔₁₀(6)𝓔₁₀(9)`. -/
def n77_ac2_phi1S (q : ℂ) : ℂ := q * n77_ac2_H1 q - q⁻¹ * n77_ac2_J1 (q ^ 2) *
  n77_ac2_Em 10 5 q * n77_ac2_E 10 1 q * n77_ac2_E 10 4 q * n77_ac2_E 10 6 q * n77_ac2_E 10 9 q

/-- `ψ₀⋆ = H₀(q²) + qJ₀(q²)𝓔⁻₁₀(1)𝓔⁻₁₀(9)𝓔₁₀(3)𝓔₁₀(4)𝓔₁₀(6)𝓔₁₀(7)`. -/
def n77_ac2_psi0S (q : ℂ) : ℂ := n77_ac2_H0 (q ^ 2) + q * n77_ac2_J0 (q ^ 2) *
  n77_ac2_Em 10 1 q * n77_ac2_Em 10 9 q * n77_ac2_E 10 3 q * n77_ac2_E 10 4 q *
  n77_ac2_E 10 6 q * n77_ac2_E 10 7 q

/-- `ψ₁⋆ = qH₁(q²) + q⁻²J₁(q²)𝓔⁻₁₀(3)𝓔⁻₁₀(7)𝓔₁₀(1)𝓔₁₀(2)𝓔₁₀(8)𝓔₁₀(9)`. -/
def n77_ac2_psi1S (q : ℂ) : ℂ := q * n77_ac2_H1 (q ^ 2) + (q ^ 2)⁻¹ * n77_ac2_J1 (q ^ 2) *
  n77_ac2_Em 10 3 q * n77_ac2_Em 10 7 q * n77_ac2_E 10 1 q * n77_ac2_E 10 2 q *
  n77_ac2_E 10 8 q * n77_ac2_E 10 9 q

/-- `f₀⋆ = −2H₀(q²) + q⁻²J₁(q²)𝓔⁻₁₀(5)²𝓔₁₀(1)𝓔₁₀(2)𝓔₁₀(8)𝓔₁₀(9)`. -/
def n77_ac2_f0S (q : ℂ) : ℂ := -2 * n77_ac2_H0 (q ^ 2) + (q ^ 2)⁻¹ * n77_ac2_J1 (q ^ 2) *
  n77_ac2_Em 10 5 q ^ 2 * n77_ac2_E 10 1 q * n77_ac2_E 10 2 q * n77_ac2_E 10 8 q *
  n77_ac2_E 10 9 q

/-- `f₁⋆ = −2qH₁(q²) + J₀(q²)𝓔⁻₁₀(5)²𝓔₁₀(3)𝓔₁₀(4)𝓔₁₀(6)𝓔₁₀(7)`. -/
def n77_ac2_f1S (q : ℂ) : ℂ := -2 * q * n77_ac2_H1 (q ^ 2) + n77_ac2_J0 (q ^ 2) *
  n77_ac2_Em 10 5 q ^ 2 * n77_ac2_E 10 3 q * n77_ac2_E 10 4 q * n77_ac2_E 10 6 q *
  n77_ac2_E 10 7 q

/-! ### Outside the disc -/

lemma n77_ac2_q2_facts {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ 2 ≠ 0 ∧ ‖q ^ 2‖ < 1 :=
  ⟨pow_ne_zero 2 hq0, n77_ac2_norm_pow_lt hq (by norm_num)⟩

/-- **v286 Corollary 155** outside the disc: for `0 < ‖q‖ < 1` the ten representations at `1/q`
take the values of the third column (the continued-law values of v53 Theorem 35), with `q` in
the role of `Q`; the Euler series `𝓔₁₀(a)`, `𝓔⁻₁₀(a)` (`0 < a < 10`) converge at `q` and `1/q`.
Scope: `q ≠ 0`; the convergence of the `h_a` at `q`, `1/q` is in `n77_ac2_theorem332_four_out`.
[formalises: v286 Corollary 155 (outside the disc)] -/
theorem n77_ac2_cor155_out {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
    n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) ∧
    n77_ac2_F0S q⁻¹ = 1 - 1 / 2 * n77_ac1_FA q ∧
    n77_ac2_F1S q⁻¹ = -(1 / 2) * (q * n77_ac1_FB q) ∧
    n77_ac2_phi0S q⁻¹ = 1 / 2 * n77_ac1_FA q ∧
    n77_ac2_phi1S q⁻¹ = -(1 / 2) * n77_ac1_FB q ∧
    n77_ac2_psi0S q⁻¹ = -(1 / 2) * n77_ac1_FA (q ^ 2) ∧
    n77_ac2_psi1S q⁻¹ = -(1 / 2) * (q * n77_ac1_FB (q ^ 2)) ∧
    n77_ac2_f0S q⁻¹ = n77_ac1_FA (q ^ 2) ∧
    n77_ac2_f1S q⁻¹ = q * n77_ac1_FB (q ^ 2) ∧
    (∀ a : ℕ, 0 < a → a < 10 →
      HasSum (fun n : ℕ ↦ q ^ (a * n) / (q ^ 10; q ^ 10)_n) (n77_ac2_E 10 a q) ∧
      HasSum (fun n : ℕ ↦ q⁻¹ ^ (a * n) / (q⁻¹ ^ 10; q⁻¹ ^ 10)_n) (n77_ac2_E 10 a q⁻¹) ∧
      HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (10 * n.choose 2 + a * n) / (q ^ 10; q ^ 10)_n)
        (n77_ac2_Em 10 a q) ∧
      HasSum (fun n : ℕ ↦ (-1) ^ n * q⁻¹ ^ (10 * n.choose 2 + a * n) / (q⁻¹ ^ 10; q⁻¹ ^ 10)_n)
        (n77_ac2_Em 10 a q⁻¹)) := by
  obtain ⟨c0, c1, -⟩ := n77_ac2_theorem332_four_out hq0 hq
  obtain ⟨-, -, z0, z1⟩ := n77_ac2_theorem332_three hq0 hq
  obtain ⟨q20, q2n⟩ := n77_ac2_q2_facts hq0 hq
  obtain ⟨-, -, y0, y1⟩ := n77_ac2_theorem332_three q20 q2n
  obtain ⟨t14, t23, -⟩ := n77_ac2_theorem332_two hq0 hq
  obtain ⟨s14, s23, -⟩ := n77_ac2_theorem332_two q20 q2n
  have hH0 : n77_ac2_H0 q⁻¹ = -(1 / 2) * n77_ac1_FA q := by
    rw [n77_ac2_H0, ← n77_ac2_ht, ← n77_ac2_ht, t14]; ring
  have hH1 : n77_ac2_H1 q⁻¹ = -(1 / 2) * (q * n77_ac1_FB q) := by
    rw [n77_ac2_H1, ← n77_ac2_ht, ← n77_ac2_ht, t23]; ring
  have hH0' : n77_ac2_H0 (q⁻¹ ^ 2) = -(1 / 2) * n77_ac1_FA (q ^ 2) := by
    rw [inv_pow, n77_ac2_H0, ← n77_ac2_ht, ← n77_ac2_ht, s14]; ring
  have hH1' : n77_ac2_H1 (q⁻¹ ^ 2) = -(1 / 2) * (q ^ 2 * n77_ac1_FB (q ^ 2)) := by
    rw [inv_pow, n77_ac2_H1, ← n77_ac2_ht, ← n77_ac2_ht, s23]; ring
  have y0' : n77_ac2_J0 (q⁻¹ ^ 2) = 0 := by rw [inv_pow, y0]
  have y1' : n77_ac2_J1 (q⁻¹ ^ 2) = 0 := by rw [inv_pow, y1]
  refine ⟨c0, c1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha ha10 ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [n77_ac2_F0S, hH0, y1']; ring
  · rw [n77_ac2_F1S, hH1, y0']; ring
  · rw [n77_ac2_phi0S, hH0, y0']; ring
  · rw [n77_ac2_phi1S, hH1, y1']; field_simp; ring
  · rw [n77_ac2_psi0S, hH0', y0']; ring
  · rw [n77_ac2_psi1S, hH1', y1']; field_simp; ring
  · rw [n77_ac2_f0S, hH0', y1']; ring
  · rw [n77_ac2_f1S, hH1', y0']; field_simp; ring
  · have h := n77_ac2_E_in hq (m := 10) (a := a) ha (by norm_num)
    rw [n77_ac2_E, h.tsum_eq]; exact h
  · have h := n77_ac2_E_out hq0 hq (m := 10) (a := a) ha10.le (by norm_num)
    rw [n77_ac2_E, h.tsum_eq]; exact h
  · have h := n77_ac2_Em_in hq (m := 10) (a := a) (by norm_num)
    rw [n77_ac2_Em, h.tsum_eq]; exact h
  · have h := n77_ac2_Em_out hq0 hq (m := 10) (a := a) ha10
    rw [n77_ac2_Em, h.tsum_eq]; exact h

/-! ### Inside the disc -/

/-- Ramanujan's `F₀(q) = Σ q^{2n²}/(q; q²)_n`. -/
def n77_ac2_F0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (2 * n ^ 2) / (q; q ^ 2)_n

/-- Ramanujan's `F₁(q) = Σ q^{2n²+2n}/(q; q²)_{n+1}`. -/
def n77_ac2_F1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / (q; q ^ 2)_(n + 1)

/-- Ramanujan's `φ₀(q) = Σ q^{n²}(−q; q²)_n`. -/
def n77_ac2_phi0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) * (-q; q ^ 2)_n

/-- Ramanujan's `φ₁(q) = Σ q^{(n+1)²}(−q; q²)_n`. -/
def n77_ac2_phi1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ ((n + 1) ^ 2) * (-q; q ^ 2)_n

/-- Ramanujan's `ψ₀(q) = Σ q^{(n+1)(n+2)/2}(−q; q)_n`. -/
def n77_ac2_psi0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ ((n + 2).choose 2) * (-q; q)_n

/-- Ramanujan's `ψ₁(q) = Σ q^{n(n+1)/2}(−q; q)_n`. -/
def n77_ac2_psi1f (q : ℂ) : ℂ := ∑' n : ℕ, q ^ ((n + 1).choose 2) * (-q; q)_n

/-- Ramanujan's `f₀(q) = Σ q^{n²}/(−q; q)_n`. -/
def n77_ac2_f0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) / (-q; q)_n

/-- Ramanujan's `f₁(q) = Σ q^{n²+n}/(−q; q)_n`. -/
def n77_ac2_f1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2 + n) / (-q; q)_n

/-- The right sides of Andrews–Garvan (3.1)_R–(3.10)_R for the eight functions other than
`χ₀`, `χ₁`, in the order `F₀, F₁, φ₀(−q), φ₁(−q), ψ₀, ψ₁, f₀, f₁`, with `P a = (q^a; q¹⁰)_∞`. -/
def n77_ac2_AGrhs (q : ℂ) : Fin 8 → ℂ :=
  let P : ℕ → ℂ := fun a ↦ (q ^ a; q ^ 10)_∞
  ![1 + n77_ac2_Phi q - q * P 10 / (P 4 * P 5 * P 6),
    n77_ac2_Psi q + P 10 / (P 2 * P 5 * P 8),
    -n77_ac2_Phi q + P 4 * P 5 * P 6 * P 10 / (P 2 ^ 2 * P 3 * P 7 * P 8 ^ 2),
    q * n77_ac2_Psi q - q * (P 2 * P 5 * P 8 * P 10 / (P 1 * P 4 ^ 2 * P 6 ^ 2 * P 9)),
    n77_ac2_Phi (q ^ 2) + q * (P 1 * P 9 * P 10 / (P 2 * P 3 * P 7 * P 8)),
    q * n77_ac2_Psi (q ^ 2) + P 3 * P 7 * P 10 / (P 1 * P 4 * P 6 * P 9),
    -2 * n77_ac2_Phi (q ^ 2) + P 5 ^ 2 * P 10 / (P 1 * P 4 * P 6 * P 9),
    -2 * q * n77_ac2_Psi (q ^ 2) + P 5 ^ 2 * P 10 / (P 2 * P 3 * P 7 * P 8)]

/-- The eight representations `F₀⋆, …, f₁⋆` as a vector. -/
def n77_ac2_starVec (q : ℂ) : Fin 8 → ℂ :=
  ![n77_ac2_F0S q, n77_ac2_F1S q, n77_ac2_phi0S q, n77_ac2_phi1S q, n77_ac2_psi0S q,
    n77_ac2_psi1S q, n77_ac2_f0S q, n77_ac2_f1S q]

/-- The eight functions `F₀, F₁, φ₀(−q), φ₁(−q), ψ₀, ψ₁, f₀, f₁` as a vector. -/
def n77_ac2_funVec (q : ℂ) : Fin 8 → ℂ :=
  ![n77_ac2_F0 q, n77_ac2_F1 q, n77_ac2_phi0 (-q), n77_ac2_phi1 (-q), n77_ac2_psi0 q,
    n77_ac2_psi1f q, n77_ac2_f0 q, n77_ac2_f1 q]

/-- Andrews–Garvan's identities (3.1)_R–(3.10)_R for the eight functions other than `χ₀`, `χ₁`
(proved through Hickerson's mock theta conjectures; not formalised; a hypothesis). -/
def n77_ac2_AG8 (q : ℂ) : Prop := ∀ i : Fin 8, n77_ac2_funVec q i = n77_ac2_AGrhs q i

/-- Inside the disc, every representation `M⋆(q)` of the table equals the right side of the
corresponding Andrews–Garvan identity (`Φ`, `Ψ` at `q` or `q²` plus the modular product).
Scope: `0 < ‖q‖ < 1`; unconditional (uses Theorem 332 (1), (3) at `q` and `q²` and Euler). -/
theorem n77_ac2_cor155_rhs {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : Fin 8) :
    n77_ac2_starVec q i = n77_ac2_AGrhs q i := by
  obtain ⟨q20, q2n⟩ := n77_ac2_q2_facts hq0 hq
  obtain ⟨i1, i4, i2, i3⟩ := n77_ac2_theorem332_one hq0 hq
  obtain ⟨k1, k4, k2, k3⟩ := n77_ac2_theorem332_one q20 q2n
  obtain ⟨y0, y1, -, -⟩ := n77_ac2_theorem332_three q20 q2n
  simp only [← pow_mul, Nat.reduceMul] at y0 y1
  have h10 := n77_ac2_norm_pow_lt hq (show 0 < 10 by norm_num)
  have hne : ∀ a : ℕ, 0 < a → (q ^ a; q ^ 10)_∞ ≠ 0 := fun a ha ↦
    qPochhammerInf_ne_zero_of_norm_lt (n77_ac2_norm_pow_lt hq ha) h10
  have hE : ∀ a : ℕ, 0 < a → n77_ac2_E 10 a q = ((q ^ a; q ^ 10)_∞)⁻¹ := fun a ha ↦
    (n77_ac2_E_in hq ha (by norm_num)).tsum_eq
  have hEm : ∀ a : ℕ, n77_ac2_Em 10 a q = (q ^ a; q ^ 10)_∞ := fun a ↦
    (n77_ac2_Em_in hq (m := 10) (a := a) (by norm_num)).tsum_eq
  have y1' : n77_ac2_J1 (q ^ 2) = q ^ 2 * ((q ^ 2; q ^ 10)_∞ * (q ^ 8; q ^ 10)_∞ *
      (q ^ 10; q ^ 10)_∞ / ((q ^ 4; q ^ 10)_∞ * (q ^ 6; q ^ 10)_∞)) := by
    rw [← y1]; field_simp
  have n1 := hne 1 (by norm_num)
  have n2 := hne 2 (by norm_num)
  have n3 := hne 3 (by norm_num)
  have n4 := hne 4 (by norm_num)
  have n5 := hne 5 (by norm_num)
  have n6 := hne 6 (by norm_num)
  have n7 := hne 7 (by norm_num)
  have n8 := hne 8 (by norm_num)
  have n9 := hne 9 (by norm_num)
  rw [pow_one] at n1
  have hH0 : n77_ac2_H0 q = n77_ac2_Phi q := by rw [n77_ac2_H0, i1, i4]; ring
  have hH1 : n77_ac2_H1 q = n77_ac2_Psi q := by rw [n77_ac2_H1, i2, i3]; ring
  have hH0' : n77_ac2_H0 (q ^ 2) = n77_ac2_Phi (q ^ 2) := by rw [n77_ac2_H0, k1, k4]; ring
  have hH1' : n77_ac2_H1 (q ^ 2) = n77_ac2_Psi (q ^ 2) := by rw [n77_ac2_H1, k2, k3]; ring
  fin_cases i <;>
    simp only [n77_ac2_starVec, n77_ac2_AGrhs, n77_ac2_F0S, n77_ac2_F1S, n77_ac2_phi0S,
      n77_ac2_phi1S, n77_ac2_psi0S, n77_ac2_psi1S, n77_ac2_f0S, n77_ac2_f1S, hH0, hH1, hH0',
      hH1', y0, y1', hEm, hE 1 one_pos, hE 2 (by norm_num), hE 3 (by norm_num),
      hE 4 (by norm_num), hE 5 (by norm_num), hE 6 (by norm_num), hE 7 (by norm_num),
      hE 8 (by norm_num), hE 9 (by norm_num), pow_one, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one] <;>
    field_simp

/-- **v286 Corollary 155** inside the disc, given Andrews–Garvan's ten identities
(`hA0`, `hA1` for `χ₀`, `χ₁`, `hA8` for the other eight): for `0 < ‖q‖ < 1`, `M⋆(q) = M(q)` for
all ten fifth-order functions `M` (`φ₀`, `φ₁` at `−q`, as in the table).
Scope: `q ≠ 0`; the ten identities (Andrews–Garvan 1989 (3.1)_R–(3.10)_R, through Hickerson's
mock theta conjectures) are hypotheses; everything else is proved.
[formalises: v286 Corollary 155 (inside the disc, given Andrews-Garvan identities)] -/
theorem n77_ac2_cor155_in {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hA0 : n77_ac2_AG0 q)
    (hA1 : n77_ac2_AG1 q) (hA8 : n77_ac2_AG8 q) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i := by
  obtain ⟨c0, c1⟩ := n77_ac2_theorem332_four_in hq0 hq hA0 hA1
  exact ⟨c0, c1, fun i ↦ by rw [n77_ac2_cor155_rhs hq0 hq, hA8]⟩

/-- **v286 Corollary 155**, given Andrews–Garvan's ten identities inside the disc: the
representations equal the functions inside and take the continued-law values at `1/q`.
Scope: `0 < ‖q‖ < 1`; the ten identities are hypotheses (used only inside the disc).
[formalises: v286 Corollary 155 (given Andrews-Garvan identities)] -/
theorem n77_ac2_cor155_given {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hA0 : n77_ac2_AG0 q)
    (hA1 : n77_ac2_AG1 q) (hA8 : n77_ac2_AG8 q) :
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i) ∧
    n77_ac2_starVec q⁻¹ = ![1 - 1 / 2 * n77_ac1_FA q, -(1 / 2) * (q * n77_ac1_FB q),
      1 / 2 * n77_ac1_FA q, -(1 / 2) * n77_ac1_FB q, -(1 / 2) * n77_ac1_FA (q ^ 2),
      -(1 / 2) * (q * n77_ac1_FB (q ^ 2)), n77_ac1_FA (q ^ 2), q * n77_ac1_FB (q ^ 2)] ∧
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
    n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) := by
  obtain ⟨c0, c1, e0, e1, e2, e3, e4, e5, e6, e7, -⟩ := n77_ac2_cor155_out hq0 hq
  refine ⟨n77_ac2_cor155_in hq0 hq hA0 hA1 hA8, ?_, c0, c1⟩
  ext i
  fin_cases i <;> simp [n77_ac2_starVec, e0, e1, e2, e3, e4, e5, e6, e7]

end MockTheta.N77
