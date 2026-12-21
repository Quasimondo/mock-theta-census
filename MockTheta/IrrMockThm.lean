module

public import MockTheta.IrrAbstract
public import MockTheta.IrrMockReal
public import MockTheta.IrrMockSeries
public import MockTheta.IrrMockDegree
public import MockTheta.IrrMockPsi3Div
import Mathlib.Tactic

/-!
# v240 Theorem 256 (and the assembly for Theorem 255)

`irr_of_H`: for `ξ = H_{u₀}(z₀; q²)` at `q = 1/b`, `u₀ = ±q^{u_p}`, `z₀ = ±q^{z_p}`
(`u_p, z_p ∈ {1, 2}`), a monic common divisor `g_M` of `A_{M,M}`, `B_{M,M}` with
`deg g_M/M² → c₀` gives `μ(ξ') ≤ 1 + (5 − c₀)/(2 + c₀)` for every `ξ'` with `u ξ' = v ξ + w`
(Lemma P323 (b1) and the assembly `irr_of_pade`). Theorem 256: `c₀ = 1` for `Ψ₃`, so
`μ(Ψ₃(1/b)) ≤ 7/3`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- `(a M² + c M)/M² → a`. -/
lemma mt_tendsto_quad (a c : ℝ) :
    Tendsto (fun M : ℕ ↦ (a * (M : ℝ) ^ 2 + c * M) / (M : ℝ) ^ 2) atTop (𝓝 a) := by
  have h := (tendsto_inv_M.const_mul c).const_add a
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-- The assembly for `ξ = H_{u₀}(z₀; q²)`, `q = 1/b` (see the module docstring). Its
hypotheses are discharged by all of Lemma P323 (b1): the degrees `natDegree_AH_le`,
`natDegree_BH_le`, the identity `BH_Hs_sub_AH`, and the sizes `abs_BH_le`, `WH_RH_bounds`.
[formalises: v240 Lemma P323 (b1)] -/
theorem irr_of_H {b : ℤ} (hb : 2 ≤ b) {us zs : ℤ} (hus : us = 1 ∨ us = -1)
    (hzs : zs = 1 ∨ zs = -1) {up zp : ℕ} (hup : up = 1 ∨ up = 2) (hzp : zp = 1 ∨ zp = 2)
    (G : ℕ → ℤ[X]) (hGm : ∀ M, (G M).Monic)
    (hGd : ∀ M, G M ∣ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M ∧
      G M ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M)
    (hGv : ∀ {x : ℝ}, |x| ≤ 1 / 2 → ∀ M, (G M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((G M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + log M))
    {c0 : ℝ} (hc : Tendsto (fun M : ℕ ↦ ((G M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 c0))
    (hc0 : 0 ≤ c0) (hc5 : c0 < 5)
    {ξ' : ℝ} (u v w : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (u : ℝ) * ξ' = v * Hs ((b : ℝ)⁻¹ ^ 2) (us * (b : ℝ)⁻¹ ^ up) (zs * (b : ℝ)⁻¹ ^ zp)
      + w) :
    Irrational ξ' ∧ IrrExpLe ξ' (1 + (5 - c0) / (2 + c0)) := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < x := inv_pos.2 (by linarith)
  have hx : x ≤ 1 / 2 := by rw [hxdef, one_div]; exact inv_anti₀ (by norm_num) hbR
  have hxa : |x| ≤ 1 / 2 := by rw [abs_of_pos hx0]; exact hx
  have hx1 : x ≤ 1 := by linarith
  have hsgn : ∀ s : ℤ, (s = 1 ∨ s = -1) → |(s : ℝ)| = 1 := fun s hs ↦ by
    rcases hs with rfl | rfl <;> simp
  have hsmall : ∀ (s : ℤ) (e : ℕ), (s = 1 ∨ s = -1) → (e = 1 ∨ e = 2) →
      |(s : ℝ) * x ^ e| ≤ x := fun s e hs he ↦ by
    rw [abs_mul, hsgn s hs, one_mul, abs_pow, abs_of_pos hx0]
    rcases he with rfl | rfl
    · simp
    · nlinarith
  have hsR : ∀ s : ℤ, (s = 1 ∨ s = -1) → ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := fun s hs ↦ by
    rcases hs with rfl | rfl <;> simp
  set Ap : ℕ → ℤ[X] := fun M ↦ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M
  set Bp : ℕ → ℤ[X] := fun M ↦ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M
  set ev : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
  have hevA : ∀ M, (Ap M).eval₂ (Int.castRingHom ℝ) x =
      AH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M M := fun M ↦ by
    change ev (Ap M) = _
    simp only [Ap, map_AH, map_pow, map_mul, ev, coe_eval₂RingHom, eval₂_X, eval₂_C]
    rfl
  have hevB : ∀ M, (Bp M).eval₂ (Int.castRingHom ℝ) x =
      BH (x ^ 2) (us * x ^ up) (zs * x ^ zp) M M := fun M ↦ by
    change ev (Bp M) = _
    simp only [Bp, map_BH, map_pow, map_mul, ev, coe_eval₂RingHom, eval₂_X, eval₂_C]
    rfl
  have hup1 : 1 ≤ up := by omega
  have hzp1 : 1 ≤ zp := by omega
  have hK : (1 : ℝ) ≤ 4096 := by norm_num
  have hr : ∀ (Q u : ℝ) (M m : ℕ), M < m → rH Q u M m = if m ≤ 2 * M then 0 else
      u ^ M * Q ^ (M ^ 2) * apoch Q Q (m - 2 * M - 1) M * apoch u Q 0 (m - M) :=
    fun Q u _ _ hm ↦ rH_eq Q u hm
  have hcastD : ∀ M : ℕ, (DH up zp M : ℝ) =
      5 * (M : ℝ) ^ 2 + ((2 * up + 2 * zp - 1 : ℕ) : ℝ) * M := fun M ↦ by
    simp only [DH]; push_cast; ring
  have hcastE : ∀ M : ℕ, (EH up zp M : ℝ) =
      7 * (M : ℝ) ^ 2 + ((2 * up + 3 * zp + 1 : ℕ) : ℝ) * M + zp := fun M ↦ by
    simp only [EH]; push_cast; ring
  have hD : Tendsto (fun M : ℕ ↦ (DH up zp M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 5) :=
    (mt_tendsto_quad 5 _).congr fun M ↦ by rw [hcastD]
  have hE : Tendsto (fun M : ℕ ↦ (EH up zp M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 7) := by
    have h := (mt_tendsto_quad 7 ((2 * up + 3 * zp + 1 : ℕ) : ℝ)).add
      ((tendsto_inv_M.pow 2).const_mul (zp : ℝ))
    rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [hcastE]; field_simp
  have key := irr_of_pade hb (ξ := Hs (x ^ 2) (us * x ^ up) (zs * x ^ zp)) Ap Bp G
    (DH up zp) (EH up zp) hK hGm (fun M ↦ (hGd M).1) (fun M ↦ (hGd M).2)
    (fun M ↦ natDegree_AH_le us zs hup1 hzp1) (fun M ↦ natDegree_BH_le us zs hup1 hzp1)
    (fun M _ ↦ by
      rw [hevB]
      exact (abs_BH_le hx0 hx (hsmall us up hus hup) (hsmall zs zp hzs hzp) M))
    (fun M hM ↦ by
      rw [hevA, hevB, BH_Hs_sub_AH hx0 hx (hsmall us up hus hup) (hsmall zs zp hzs hzp)]
      refine le_trans ?_ (WH_RH_bounds hx0 hx (hsR us hus) (hsR zs hzs) hup hzp hM hr).1
      gcongr; norm_num)
    (fun M hM ↦ by
      rw [hevA, hevB, BH_Hs_sub_AH hx0 hx (hsmall us up hus hup) (hsmall zs zp hzs hzp)]
      refine (WH_RH_bounds hx0 hx (hsR us hus) (hsR zs hzs) hup hzp hM hr).2.trans ?_
      gcongr; norm_num)
    (fun M ↦ by
      refine ⟨(hGv hxa M).1, (hGv hxa M).2.trans ?_⟩
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have := log_nonneg this
      gcongr; norm_num)
    hD hE hc (by linarith) (by linarith) u v w hu hv huv
  convert key using 3; ring

/-- **v240 Theorem 256** — for every integer `b ≥ 2`, Ramanujan's false theta value
`Ψ₃(1/b) = Σ_{k ≥ 0} (−1)^k (b^{−k(3k+2)} + b^{−(k+1)(3k+1)})` is irrational and
`μ(Ψ₃(1/b)) ≤ 7/3`.
[formalises: v240 Theorem 256] -/
theorem theorem256 {b : ℤ} (hb : 2 ≤ b) :
    Irrational (Psi3 (b : ℝ)⁻¹) ∧ IrrExpLe (Psi3 (b : ℝ)⁻¹) (7 / 3) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < (b : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx : (b : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbR
  have hX : ((X : ℤ[X]) = C 1 * X ^ 1) := by simp
  have hdeg : Tendsto (fun M : ℕ ↦ ((gPsi M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [natDegree_gPsi]; push_cast; field_simp
  have h := irr_of_H hb (us := 1) (zs := 1) (up := 1) (zp := 1) (Or.inl rfl) (Or.inl rfl)
    (Or.inl rfl) (Or.inl rfl) gPsi gPsi_monic (fun M ↦ by rw [← hX]; exact gPsi_dvd M)
    (fun hx M ↦ abs_log_gPsi_le hx M) hdeg zero_le_one (by norm_num) 1 1 0 one_ne_zero
    one_ne_zero (ξ' := Psi3 (b : ℝ)⁻¹) (by rw [Psi3_eq hx0 hx]; simp)
  convert h using 2; norm_num

end MockTheta.V239
