module

public import MockTheta.IrrMockThm
public import MockTheta.IrrMockB2
public import MockTheta.IrrMockGDeg
import Mathlib.Tactic

/-!
# v240 Theorem 255: `μ ≤ 3` for `ψ(±1/b)`, `φ(±1/b)`, `ν(±1/b)`

Each value is `r₁ + r₂ H_{u₀}(z₀; q²)` at `q = 1/b` (`IrrMockSeries.lean`), the divisors
`gZp`, `gZm`, `gZ2` (by Lemma P323 (b2), `IrrMockB2.lean`) have `deg/M² → 1/3`
(`IrrMockGDeg.lean`), and `irr_of_H` gives `μ ≤ 1 + (5 − 1/3)/(2 + 1/3) = 3`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- **v240 Lemma P323 (b)**, collected: at `Q = q²`, `u₀ = ±q^{u_p}`, `z₀ = ±q^{z_p}`
(`u_p, z_p ∈ {1, 2}`), (b1) the degrees of `A_{M,M}`, `B_{M,M}` are at most `D(M)`, and at
`q = x ∈ (0, 1/2]` (in particular `x = 1/b`) `B ξ − A = W_M R_M(q^{2M} z₀)` with
`|B| ≤ 4096 (M + 1)` and `x^{E(M)}/64 ≤ |W_M R_M| ≤ 64 x^{E(M)}`; (b2) if `d ∣ 2p` and
`Φ_d ∣ (z₀; q²)_p`, then `Φ_d^{⌊M/p⌋}` divides `A_{M,M}` and `B_{M,M}`.
[formalises: v240 Lemma P323 (b)] -/
theorem lemmaP323b {us zs : ℤ} (hus : us = 1 ∨ us = -1) (hzs : zs = 1 ∨ zs = -1) {up zp : ℕ}
    (hup : up = 1 ∨ up = 2) (hzp : zp = 1 ∨ zp = 2) {M : ℕ} (hM : 1 ≤ M) :
    ((AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M).natDegree ≤ DH up zp M ∧
      (BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M).natDegree ≤ DH up zp M) ∧
    (∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      BH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M M * Hs (x ^ 2) (us * x ^ up) (zs * x ^ zp) -
        AH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M M =
        WH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M *
          RH (x ^ 2) (us * x ^ up) M ((x ^ 2) ^ M * (zs * x ^ zp)) ∧
      |BH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M M| ≤ 4096 * (M + 1) ∧
      x ^ EH up zp M / 64 ≤ |WH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M *
          RH (x ^ 2) (us * x ^ up) M ((x ^ 2) ^ M * (zs * x ^ zp))| ∧
      |WH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M *
          RH (x ^ 2) (us * x ^ up) M ((x ^ 2) ^ M * (zs * x ^ zp))| ≤ 64 * x ^ EH up zp M) ∧
    (∀ d p : ℕ, 1 ≤ p → d ∣ 2 * p →
      cyclotomic d ℤ ∣ apoch (C zs * X ^ zp) ((X : ℤ[X]) ^ 2) 0 p →
      cyclotomic d ℤ ^ (M / p) ∣ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M ∧
        cyclotomic d ℤ ^ (M / p) ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M) := by
  have hup1 : 1 ≤ up := by omega
  have hzp1 : 1 ≤ zp := by omega
  refine ⟨⟨natDegree_AH_le us zs hup1 hzp1, natDegree_BH_le us zs hup1 hzp1⟩,
    fun x hx0 hx ↦ ?_, fun d p hp hd hz ↦ cyc_pow_dvd_AH_BH_quasi hp hd us zs hus hzs hz le_rfl⟩
  have hsmall : ∀ (s : ℤ) (e : ℕ), (s = 1 ∨ s = -1) → (e = 1 ∨ e = 2) →
      |(s : ℝ) * x ^ e| ≤ x := fun s e hs he ↦ by
    have : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [abs_mul, this, one_mul, abs_pow, abs_of_pos hx0]
    rcases he with rfl | rfl
    · simp
    · nlinarith
  have hsR : ∀ s : ℤ, (s = 1 ∨ s = -1) → ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := fun s hs ↦ by
    rcases hs with rfl | rfl <;> simp
  have hb := WH_RH_bounds hx0 hx (hsR us hus) (hsR zs hzs) hup hzp hM
    (fun Q u _ _ hm ↦ rH_eq Q u hm)
  exact ⟨BH_Hs_sub_AH hx0 hx (hsmall us up hus hup) (hsmall zs zp hzs hzp) M M,
    abs_BH_le hx0 hx (hsmall us up hus hup) (hsmall zs zp hzs hzp) M, hb.1, hb.2⟩

/-- **v240 Theorem 255** — for every integer `b ≥ 2`, the six values `ψ(±1/b)`, `φ(±1/b)`,
`ν(±1/b)` of Ramanujan's third-order mock theta functions are irrational with
irrationality exponent at most `3`.
[formalises: v240 Theorem 255] -/
theorem theorem255 {b : ℤ} (hb : 2 ≤ b) :
    (Irrational (psi3 (b : ℝ)⁻¹) ∧ IrrExpLe (psi3 (b : ℝ)⁻¹) 3) ∧
    (Irrational (psi3 (-(b : ℝ)⁻¹)) ∧ IrrExpLe (psi3 (-(b : ℝ)⁻¹)) 3) ∧
    (Irrational (phi3 (b : ℝ)⁻¹) ∧ IrrExpLe (phi3 (b : ℝ)⁻¹) 3) ∧
    (Irrational (phi3 (-(b : ℝ)⁻¹)) ∧ IrrExpLe (phi3 (-(b : ℝ)⁻¹)) 3) ∧
    (Irrational (nu3 (b : ℝ)⁻¹) ∧ IrrExpLe (nu3 (b : ℝ)⁻¹) 3) ∧
    (Irrational (nu3 (-(b : ℝ)⁻¹)) ∧ IrrExpLe (nu3 (-(b : ℝ)⁻¹)) 3) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hb0' : b ≠ 0 := by omega
  have hx0 : 0 < (b : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx : (b : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbR
  have e3 : (1 : ℝ) + (5 - 1 / 3) / (2 + 1 / 3) = 3 := by norm_num
  have hc0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hc5 : (1 / 3 : ℝ) < 5 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := irr_of_H hb (us := -1) (up := 2) (Or.inr rfl)
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) gZp gZp_monic
      (gZp_dvd (-1) (Or.inr rfl))
      (fun hx M ↦ abs_log_gZp_le hx M) tendsto_gZp hc0 hc5
      (ξ' := psi3 (b : ℝ)⁻¹) b 1 0 hb0' one_ne_zero
      (by rw [psi3_eq hx0 hx]; push_cast; field_simp; ring)
    rwa [e3] at h
  · have h := irr_of_H hb (us := -1) (up := 2) (Or.inr rfl)
      (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) gZm gZm_monic
      (gZm_dvd (-1) (Or.inr rfl))
      (fun hx M ↦ abs_log_gZm_le hx M) tendsto_gZm hc0 hc5
      (ξ' := psi3 (-(b : ℝ)⁻¹)) b (-1) 0 hb0' (by norm_num)
      (by rw [psi3_neg_eq hx0 hx]; push_cast; field_simp; ring)
    rwa [e3] at h
  · have h := irr_of_H hb (us := 1) (up := 1) (Or.inl rfl)
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) gZ2 gZ2_monic
      (gZ2_dvd 1 (Or.inl rfl))
      (fun hx M ↦ abs_log_gZ2_le hx M) tendsto_gZ2 hc0 hc5
      (ξ' := phi3 (b : ℝ)⁻¹) b 1 b hb0' one_ne_zero
      (by rw [phi3_eq hx0 hx]; push_cast; field_simp; ring)
    rwa [e3] at h
  · have h := irr_of_H hb (us := -1) (up := 1) (Or.inr rfl)
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) gZ2 gZ2_monic
      (gZ2_dvd (-1) (Or.inr rfl))
      (fun hx M ↦ abs_log_gZ2_le hx M) tendsto_gZ2 hc0 hc5
      (ξ' := phi3 (-(b : ℝ)⁻¹)) b (-1) b hb0' (by norm_num)
      (by rw [phi3_neg_eq hx0 hx]; push_cast; field_simp; ring)
    rwa [e3] at h
  · have h := irr_of_H hb (us := 1) (up := 1) (Or.inl rfl)
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) gZm gZm_monic
      (gZm_dvd 1 (Or.inl rfl))
      (fun hx M ↦ abs_log_gZm_le hx M) tendsto_gZm hc0 hc5
      (ξ' := nu3 (b : ℝ)⁻¹) 1 1 0 one_ne_zero one_ne_zero
      (by rw [nu3_eq hx0 hx]; push_cast; ring_nf)
    rwa [e3] at h
  · have h := irr_of_H hb (us := -1) (up := 1) (Or.inr rfl)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) gZp gZp_monic
      (gZp_dvd (-1) (Or.inr rfl))
      (fun hx M ↦ abs_log_gZp_le hx M) tendsto_gZp hc0 hc5
      (ξ' := nu3 (-(b : ℝ)⁻¹)) 1 1 0 one_ne_zero one_ne_zero
      (by rw [nu3_neg_eq hx0 hx]; push_cast; ring_nf)
    rwa [e3] at h

end MockTheta.V239
