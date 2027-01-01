module

public import MockTheta.N42Par
public import MockTheta.N40T263
public import MockTheta.N38Main
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# v235 Theorem 246, Corollary 100, v244 Corollary 106 from P330 outside `n25_kOne`

The proofs of v235 Theorem 246 (2), Corollary 100 and v244 Corollary 106 (`N38Main`,
`N25Main2`) use v244 Theorem 263 only at `D = 60n − 1`, `60n + 11` with `¬ n25_kOne D`. Theorem
263 at `n` is obtained from P330 at `D_n − 60k²` (`0 ≤ k² ≤ n`) by inverting `θ₄`; the terms
with `k ≠ 0` enter with the factor `2` of `1/θ₄ = Σ p̄(m)qᵐ` (`p̄(m)` even for `m ≥ 1`), so only
P330 modulo `2` is needed there, and P330 modulo `2` holds for every `D`
(`n42_parP330_mod_two`). Hence:

* `n42_invert`: the inversion with the congruence modulo `4` only on a subset;
* `n42_theorem263W`: (M0), (M0′), (M1), (M1′) of Theorem 263 for `¬ n25_kOne D`, given
  `n42_ParP330W` (P330 modulo `4` for `¬ n25_kOne D` only);
* `n42_theorem246`, `n42_corollary100`, `n42_corollary106`: the statements of `n38_theorem246`,
  `n38_corollary100`, `n38_corollary106` given only `n42_ParP330W`.
-/

@[expose] public section

open Finset PowerSeries
open scoped LaurentSeries

namespace MockTheta.N42

open MockTheta.T4 MockTheta.T2 MockTheta.Z4 MockTheta.PropN MockTheta.N25 MockTheta.N40
  MockTheta.N38

/-- `n40_d_core` with the class number sum congruence modulo `m` as a hypothesis. -/
lemma n42_d_core {c dc : ℤ} (a : ℕ → ℤ) (G : ℚ⸨X⸩) (hcd : n25_dcd c dc)
    (hG : ∀ d, G.coeff d = ((n25_dext a d : ℤ) : ℚ))
    (hθ : theta4 * G = t4_N c (fun r ↦ (((10 * r + c).sign : ℤ) : ℚ⸨X⸩)))
    (n D : ℕ) (hD : (D : ℤ) = 60 * n + dc) (m : ℤ)
    (hb : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD m]) :
    ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs *
        (n25_dext a (n - k ^ 2) - n25_dhN (60 * (n - k ^ 2) + dc)) ≡
      ∑ p ∈ n25_dFD D, (n25_dσ1 c p - n25_dσ2 p) [ZMOD m] := by
  have hb' : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD m] := by
    have e : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) =
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) :=
      sum_congr rfl fun k _ ↦ by rw [hD]; ring_nf
    rw [e]
    exact hb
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
  exact Int.ModEq.sub (Int.ModEq.refl _) hb'

/-- The class number sum modulo `2` (all `D`) and modulo `4` (for `¬ n25_kOne D`, given
`n42_ParP330W`), for `D ≡ 11, 59 (mod 60)`, `60(M+1)² > D`. -/
lemma n42_hb {D M : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) (hM : D < 60 * (M + 1) ^ 2) :
    (∑ k ∈ Icc (-(M : ℤ)) M, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 2]) ∧
    (n42_ParP330W → ¬ n25_kOne D →
      ∑ k ∈ Icc (-(M : ℤ)) M, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) ≡
        ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 4]) := by
  have h := n40_dhN_sum_mod hD hM
  refine ⟨?_, fun hW h1 ↦ h.trans (hW D hD h1)⟩
  have h2 := n42_parP330_mod_two hD
  unfold Int.ModEq at h h2 ⊢
  omega

/-- **Inversion of `θ₄` modulo `4` on a subset**: if `Σ_{|k| ≤ n} (−1)^k d(n − k²)` is even for
all `n` and `≡ 2w(n) (mod 4)` for `n` with `P n`, then `d(n) ≡ 2w(n) (mod 4)` for `P n`. -/
lemma n42_invert (d w : ℕ → ℤ) (P : ℕ → Prop)
    (h2 : ∀ n : ℕ, ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext d (n - k ^ 2) ≡
      0 [ZMOD 2])
    (h4 : ∀ n : ℕ, P n → ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext d (n - k ^ 2) ≡
      2 * w n [ZMOD 4]) : ∀ n, P n → d n ≡ 2 * w n [ZMOD 4] := by
  have hs : ∀ n : ℕ, ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext d (n - k ^ 2) =
      d n + 2 * ∑ j ∈ range n,
        (-1) ^ ((j : ℤ) + 1).natAbs * n25_dext d (n - ((j : ℤ) + 1) ^ 2) := by
    intro n
    rw [n25_d_sum_symm (fun k ↦ (-1) ^ k.natAbs * n25_dext d (n - k ^ 2))
      (fun k ↦ by simp only [Int.natAbs_neg, neg_sq]) n]
    simp only [Int.natAbs_zero, pow_zero, one_mul]
    rw [show (n : ℤ) - 0 ^ 2 = n by ring, n25_dext_natCast]
  have hev : ∀ n, d n ≡ 0 [ZMOD 2] := by
    intro n
    have := h2 n
    rw [hs n] at this
    unfold Int.ModEq at this ⊢
    omega
  intro n hn
  have h := h4 n hn
  rw [hs n] at h
  have hT : (2 : ℤ) ∣ ∑ j ∈ range n,
      (-1) ^ ((j : ℤ) + 1).natAbs * n25_dext d (n - ((j : ℤ) + 1) ^ 2) := by
    refine dvd_sum fun j _ ↦ Dvd.dvd.mul_left ?_ _
    rw [n25_dext]
    split_ifs
    · exact dvd_zero _
    · exact Int.dvd_of_emod_eq_zero (hev _)
  obtain ⟨t, ht⟩ := hT
  rw [ht] at h
  unfold Int.ModEq at h ⊢
  omega

/-- **v244 Theorem 263 outside `n25_kOne`, given `n42_ParP330W`**: (M0), (M0′) for `n ≥ 1` with
`¬ n25_kOne (60n − 1)`, and (M1), (M1′) for `¬ n25_kOne (60n + 11)` (statements of
`n40_theorem263`). -/
theorem n42_theorem263W (hW : n42_ParP330W) :
    (∀ n : ℕ, 1 ≤ n → ¬ n25_kOne (60 * n - 1) → ∃ h : ℤ, n25_H (60 * (n : ℤ) - 1) = h ∧
      n25_dcψ0 n ≡ h + 2 * (n25_dA0 (60 * n - 1) : ℤ) [ZMOD 4] ∧
      n25_dcψ0 n + n25_dcF3 n ≡
        h + ((n25_dA0 (60 * n - 1) : ℤ) + n25_dB0 (60 * n - 1)) [ZMOD 4]) ∧
    ∀ n : ℕ, ¬ n25_kOne (60 * n + 11) → ∃ h : ℤ, n25_H (60 * (n : ℤ) + 11) = h ∧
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
  · -- the sums for `ψ₀`, modulo `m ∣ 4`, from the class number sum modulo `m`
    have hsum : ∀ (n : ℕ) (m : ℤ), m ∣ 4 → (1 ≤ n →
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (((60 * n - 1 : ℕ) : ℤ) - 60 * k ^ 2)
          ≡ ∑ p ∈ n25_dFD (60 * n - 1), n25_dσ2 p [ZMOD m]) →
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext
          (fun n ↦ n25_dcψ0 n - n25_dhN (60 * (n : ℤ) + -1)) (n - k ^ 2) ≡
          2 * (if n = 0 then 0 else (n25_dA0 (60 * n - 1) : ℤ)) [ZMOD m] := by
      intro n m hm hb
      simp only [hext n25_dcψ0 (-1) (by norm_num)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 : n25_dcψ0 0 = 0 := by simp [n25_dcψ0, n25_dpsi0, n25_dposPoch]
        simp [n25_dext, h0, n25_dhN_nonpos]
      · rw [ite_eq_right (by omega)]
        exact (n42_d_core n25_dcψ0 t4_ψ0 (Or.inl ⟨rfl, rfl⟩) n25_d_coeff_ψ0 hψ0 n
          (60 * n - 1) (by omega) m (hb hn)).trans
            ((n25_d_sum_diff1 n (60 * n - 1) (by omega)).of_dvd hm)
    have hM : ∀ n : ℕ, 1 ≤ n → 60 * n - 1 < 60 * (n + 1) ^ 2 := fun n _ ↦ by
      have : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    have key := n42_invert (fun n ↦ n25_dcψ0 n - n25_dhN (60 * (n : ℤ) + -1))
      (fun n ↦ if n = 0 then 0 else (n25_dA0 (60 * n - 1) : ℤ))
      (fun n ↦ 1 ≤ n ∧ ¬ n25_kOne (60 * n - 1))
      (fun n ↦ (hsum n 2 (by norm_num) fun hn ↦
        (n42_hb (by omega) (hM n hn)).1).trans (by unfold Int.ModEq; omega))
      (fun n hn ↦ hsum n 4 dvd_rfl fun _ ↦
        (n42_hb (by omega) (hM n hn.1)).2 hW hn.2)
    intro n hn h1
    have k := key n ⟨hn, h1⟩
    have f3 := hF3 n hn
    rw [ite_eq_right (by omega)] at k
    refine ⟨n25_dhN (60 * (n : ℤ) + -1), ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg]; exact n25_d_H_eq _ (by omega)
    · unfold Int.ModEq at k ⊢; omega
    · unfold Int.ModEq at k ⊢; omega
  · have hsum : ∀ (n : ℕ) (m : ℤ), m ∣ 4 →
        (∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs *
          n25_dhN (((60 * n + 11 : ℕ) : ℤ) - 60 * k ^ 2)
          ≡ ∑ p ∈ n25_dFD (60 * n + 11), n25_dσ2 p [ZMOD m]) →
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext
          (fun n ↦ n25_dcψ1 n - n25_dhN (60 * (n : ℤ) + 11)) (n - k ^ 2) ≡
          2 * (n25_dB1 (60 * n + 11) : ℤ) [ZMOD m] := by
      intro n m hm hb
      simp only [hext n25_dcψ1 11 (by norm_num)]
      exact (n42_d_core n25_dcψ1 t4_ψ1 (Or.inr ⟨rfl, rfl⟩) n25_d_coeff_ψ1 hψ1 n
        (60 * n + 11) (by omega) m hb).trans
          ((n25_d_sum_diff3 n (60 * n + 11) (by omega)).of_dvd hm)
    have hM : ∀ n : ℕ, 60 * n + 11 < 60 * (n + 1) ^ 2 := fun n ↦ by nlinarith
    have key := n42_invert (fun n ↦ n25_dcψ1 n - n25_dhN (60 * (n : ℤ) + 11))
      (fun n ↦ (n25_dB1 (60 * n + 11) : ℤ)) (fun n ↦ ¬ n25_kOne (60 * n + 11))
      (fun n ↦ (hsum n 2 (by norm_num) (n42_hb (by omega) (hM n)).1).trans
        (by unfold Int.ModEq; omega))
      (fun n hn ↦ hsum n 4 dvd_rfl ((n42_hb (by omega) (hM n)).2 hW hn))
    intro n h1
    have k := key n h1
    have f1 := hF1 n
    refine ⟨n25_dhN (60 * (n : ℤ) + 11), n25_d_H_eq _ (by omega), ?_, ?_⟩
    · unfold Int.ModEq at k ⊢; omega
    · unfold Int.ModEq at k ⊢; omega

/-- Theorem 246 (2) for the four sequences, given `n42_ParP330W`. -/
theorem n42_theorem246_2 (hW : n42_ParP330W) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  obtain ⟨hM0, hM1⟩ := n42_theorem263W hW
  obtain ⟨hf0, hf1, -, -⟩ := n25_lemmaP311_a
  have h0 : ∀ n : ℕ, 1 ≤ n → n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) := by
    intro n hn h1
    obtain ⟨h, hh, hc, -⟩ := hM0 n hn h1
    refine n25_k_t246_point n25_l_hypT n38_kHypH (Or.inl ⟨by omega, rfl⟩) ⟨h, ?_, hc⟩ h1
    rw [← hh]
    congr 1
    omega
  have h1 : ∀ n : ℕ, n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) := by
    intro n h1
    obtain ⟨h, hh, hc, -⟩ := hM1 n h1
    refine n25_k_t246_point n25_l_hypT n38_kHypH (Or.inr ⟨by omega, rfl⟩) ⟨h, ?_, hc⟩ h1
    rw [← hh]
    congr 1
  refine ⟨h0, h1, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [hf0 m]
    exact h0 (2 * m + 1) (by omega)
  · rw [hf1 m]
    exact h1 (2 * m)

/-- **v235 Theorem 246, given P330 modulo `4` outside `n25_kOne`**: the statement of
`n38_theorem246` (both parts, four sequences, as `n25_Law246 c D`) with the hypothesis
`n42_ParP330W` (implied by `n40_ParP330`, `n42_parP330W_of`, hence by v244 Lemma P330). -/
theorem n42_theorem246 (hW : n42_ParP330W) :
    (∀ n : ℕ, 1 ≤ n → n25_Law246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_Law246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_Law246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_Law246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  obtain ⟨a0, a1, af0, af1⟩ := n42_theorem246_2 hW
  obtain ⟨e0, e1⟩ := n25_i_T246_1_exists
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := e0 n hn _ (Or.inl rfl)
    exact ⟨h1, h2, a0 n hn⟩
  · obtain ⟨h1, h2⟩ := e1 n _ (Or.inl rfl)
    exact ⟨h1, h2, a1 n⟩
  · obtain ⟨h1, h2⟩ := e0 (2 * m + 1) (by omega) _ (Or.inr ⟨by omega, rfl⟩)
    exact ⟨h1, h2, af0 m⟩
  · obtain ⟨h1, h2⟩ := e1 (2 * m) _ (Or.inr ⟨by omega, rfl⟩)
    exact ⟨h1, h2, af1 m⟩

/-- **v235 Corollary 100, given `n42_ParP330W`**: the statement of `n38_corollary100`. -/
theorem n42_corollary100 (hW : n42_ParP330W) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_k_corollary100 (n42_theorem246_2 hW)

/-- **v244 Corollary 106, given `n42_ParP330W`**: the statement of `n38_corollary106`. -/
theorem n42_corollary106 (hW : n42_ParP330W) :
    (∀ n : ℕ, 1 ≤ n → (Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1)) ∧
      n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) ∧ n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, (Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11)) ∧
      n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) ∧ n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, (Odd (coeff (2 * m + 1) n25_gf0) ↔ n25_kOne (60 * (2 * m + 1) - 1)) ∧
      n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1) ∧
      n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, (Odd (coeff (2 * m) n25_gf1) ↔ n25_kOne (60 * (2 * m) + 11)) ∧
      n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) ∧
      n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  have h246 := n42_theorem246_2 hW
  obtain ⟨b0, b1, bf0, bf1⟩ := n25_k_corollary100 h246
  obtain ⟨a0, a1, af0, af1⟩ := h246
  obtain ⟨hf0, hf1, -, -⟩ := n25_lemmaP311_a
  refine ⟨fun n hn ↦ ⟨n25_odd_psi0 n hn, a0 n hn, b0 n hn⟩,
    fun n ↦ ⟨n25_odd_psi1 n, a1 n, b1 n⟩, fun m ↦ ⟨?_, af0 m, bf0 m⟩, fun m ↦ ⟨?_, af1 m, bf1 m⟩⟩
  · rw [hf0 m]
    exact n25_odd_psi0 (2 * m + 1) (by omega)
  · rw [hf1 m]
    exact n25_odd_psi1 (2 * m)

end MockTheta.N42
