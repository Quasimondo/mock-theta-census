module

public import MockTheta.N40Par
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# v244 Theorem 263 given only the mod-4 form of Lemma P330

`n25_theorem263` (`N25T263`) takes v244 Lemma P330 (`n25_HypP330`, an exact class number
relation) as a hypothesis. Its proof uses the relation only modulo `4`, and only through
`Σ_k (−1)^k H(D − 60k²)` (Lemma P331 removes the odd `y`). Here the same proof runs with the
weaker, purely arithmetic hypothesis `n40_ParP330` (reduced forms and small divisors,
`N40Par`); `n40_parP330_of_hyp` shows that it follows from Lemma P330.

* `n40_d_core`: `[qⁿ](θ₄ψ) − Σ_k (−1)^k H(D_n − 60k²) ≡ Σ_{𝓕(D_n)} (σ₁ − σ₂) (mod 4)`, the
  analogue of `n25_d_core`, with `n40_dhN_sum_mod` in place of P330 and P331;
* `n40_theorem263`: (M0), (M1), (M0′), (M1′) given `n40_ParP330`.
-/

@[expose] public section

open Finset PowerSeries
open scoped LaurentSeries

namespace MockTheta.N40

open MockTheta.T4 MockTheta.T2 MockTheta.Z4 MockTheta.PropN MockTheta.N25

/-- `[qⁿ](θ₄ψ) − Σ_k (−1)^k H(D_n − 60k²) ≡ Σ_{𝓕(D_n)} (σ₁ − σ₂) (mod 4)`, given
`n40_ParP330`. -/
lemma n40_d_core {c dc : ℤ} (hcd : n25_dcd c dc) (hP : n40_ParP330) (a : ℕ → ℤ) (G : ℚ⸨X⸩)
    (hG : ∀ d, G.coeff d = ((n25_dext a d : ℤ) : ℚ))
    (hθ : theta4 * G = t4_N c (fun r ↦ (((10 * r + c).sign : ℤ) : ℚ⸨X⸩)))
    (n D : ℕ) (hD : (D : ℤ) = 60 * n + dc) :
    ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs *
        (n25_dext a (n - k ^ 2) - n25_dhN (60 * (n - k ^ 2) + dc)) ≡
      ∑ p ∈ n25_dFD D, (n25_dσ1 c p - n25_dσ2 p) [ZMOD 4] := by
  have hD60 : D % 60 = 11 ∨ D % 60 = 59 := by
    rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hb : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 4] := by
    have e : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) =
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) :=
      sum_congr rfl fun k _ ↦ by rw [hD]; ring_nf
    have hM : D < 60 * (n + 1) ^ 2 := by
      have : (D : ℤ) < 60 * ((n : ℤ) + 1) ^ 2 := by
        rw [hD]; rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> nlinarith
      exact_mod_cast this
    rw [e]
    exact (n40_dhN_sum_mod hD60 hM).trans (hP D hD60)
  have e3 : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext a (n - k ^ 2) =
      ∑ p ∈ n25_dFD D, n25_dσ1 c p := by
    have t1 := n25_d_theta_coeff G (n25_dext a) hG (fun d hd ↦ n25_dext_neg a hd) n
    have t2 := n25_d_coeff_N_FD hcd (fun r ↦ (((10 * r + c).sign : ℤ) : ℚ⸨X⸩))
      (fun r ↦ (10 * r + c).sign) (fun r ↦ (map_intCast _ _).symm) (fun r ↦ t4_v_sign _) n D hD
    rw [hθ, t2] at t1
    simp only [n25_dσ1]
    exact_mod_cast t1.symm
  have split : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs *
      (n25_dext a (n - k ^ 2) - n25_dhN (60 * (n - k ^ 2) + dc)) =
      ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext a (n - k ^ 2) -
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ mul_sub _ _ _
  rw [split, e3, sum_sub_distrib]
  exact Int.ModEq.sub (Int.ModEq.refl _) hb

/-- **v244 Theorem 263 given `n40_ParP330`**: for `n ≥ 1`,
(M0) `c(ψ₀; n) ≡ H(60n − 1) + 2A₀(60n − 1) (mod 4)` and
(M0′) `c(ψ₀; n) + c(F₃(1, 1); n) ≡ H(60n − 1) + R₀(60n − 1) (mod 4)`; for `n ≥ 0`,
(M1) `c(ψ₁; n) ≡ H(60n + 11) + 2B₁(60n + 11) (mod 4)` and
(M1′) `c(ψ₁; n) + c(F₁(1, 1); n) ≡ H(60n + 11) + R₁(60n + 11) (mod 4)`.

The statement is that of `n25_theorem263`; the hypothesis is the elementary congruence
`n40_ParP330` (P330 modulo `4` with `H ≡ τ/2 (mod 2)` inserted), which is implied by v244
Lemma P330 (`n40_parP330_of_hyp`) but is not proved here. -/
theorem n40_theorem263 (hP : n40_ParP330) :
    (∀ n : ℕ, 1 ≤ n → ∃ h : ℤ, n25_H (60 * (n : ℤ) - 1) = h ∧
      n25_dcψ0 n ≡ h + 2 * (n25_dA0 (60 * n - 1) : ℤ) [ZMOD 4] ∧
      n25_dcψ0 n + n25_dcF3 n ≡
        h + ((n25_dA0 (60 * n - 1) : ℤ) + n25_dB0 (60 * n - 1)) [ZMOD 4]) ∧
    ∀ n : ℕ, ∃ h : ℤ, n25_H (60 * (n : ℤ) + 11) = h ∧
      n25_dcψ1 n ≡ h + 2 * (n25_dB1 (60 * n + 11) : ℤ) [ZMOD 4] ∧
      n25_dcψ1 n + n25_dcF1 n ≡
        h + ((n25_dA1 (60 * n + 11) : ℤ) + n25_dB1 (60 * n + 11)) [ZMOD 4] := by
  obtain ⟨hψ0, hψ1, -, -⟩ := lemmaP329_b (K := ℚ)
  obtain ⟨⟨-, hF3⟩, hF1⟩ := n25_lemmaP312_a
  have hext : ∀ (a : ℕ → ℤ) (dc : ℤ), dc < 60 → ∀ m : ℤ,
      n25_dext (fun n ↦ a n - n25_dhN (60 * (n : ℤ) + dc)) m =
        n25_dext a m - n25_dhN (60 * m + dc) := by
    intro a dc hdc m
    simp only [n25_dext]
    split_ifs with hm
    · rw [n25_dhN_nonpos (by omega)]; rfl
    · rw [Int.toNat_of_nonneg (by omega)]
  constructor
  · have key := n25_d_invert (fun n ↦ n25_dcψ0 n - n25_dhN (60 * (n : ℤ) + -1))
      (fun n ↦ if n = 0 then 0 else (n25_dA0 (60 * n - 1) : ℤ)) fun n ↦ by
        simp only [hext n25_dcψ0 (-1) (by norm_num)]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have h0 : n25_dcψ0 0 = 0 := by simp [n25_dcψ0, n25_dpsi0, n25_dposPoch]
          simp [n25_dext, h0, n25_dhN_nonpos]
        · rw [ite_eq_right (by omega)]
          exact (n40_d_core (Or.inl ⟨rfl, rfl⟩) hP n25_dcψ0 t4_ψ0 n25_d_coeff_ψ0 hψ0 n
            (60 * n - 1) (by omega)).trans (n25_d_sum_diff1 n (60 * n - 1) (by omega))
    intro n hn
    have k := key n
    have f3 := hF3 n hn
    rw [ite_eq_right (by omega)] at k
    refine ⟨n25_dhN (60 * (n : ℤ) + -1), ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg]; exact n25_d_H_eq _ (by omega)
    · unfold Int.ModEq at k ⊢; omega
    · unfold Int.ModEq at k ⊢; omega
  · have key := n25_d_invert (fun n ↦ n25_dcψ1 n - n25_dhN (60 * (n : ℤ) + 11))
      (fun n ↦ (n25_dB1 (60 * n + 11) : ℤ)) fun n ↦ by
        simp only [hext n25_dcψ1 11 (by norm_num)]
        exact (n40_d_core (Or.inr ⟨rfl, rfl⟩) hP n25_dcψ1 t4_ψ1 n25_d_coeff_ψ1 hψ1 n
          (60 * n + 11) (by omega)).trans (n25_d_sum_diff3 n (60 * n + 11) (by omega))
    intro n
    have k := key n
    have f1 := hF1 n
    refine ⟨n25_dhN (60 * (n : ℤ) + 11), n25_d_H_eq _ (by omega), ?_, ?_⟩
    · unfold Int.ModEq at k ⊢; omega
    · unfold Int.ModEq at k ⊢; omega

end MockTheta.N40
