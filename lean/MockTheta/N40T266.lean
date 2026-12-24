module

public import MockTheta.N40Par
public import MockTheta.N25C111
public import MockTheta.N25Main
import Mathlib.Tactic

/-!
# v245 Theorem 266 and v247 Corollary 111 given only the elementary congruences

`n25_e_theorem266`, `n25_e_corollary111` (`N25T266`, `N25C111`) take v245 Lemma P333 and the
congruence of v247 Theorem 270 (1) as hypotheses (`n25_HypP333`, `n25_HypT270`). Their proofs use
P333 only through `σ₁^{χ₅}(D) ≡ 4(H(D) + 2S + nh₅(D)) (mod 16)` and Theorem 270 only through
part (2) modulo `2`. Here the same proofs run with the weaker, purely arithmetic hypotheses
`n40_ParP333`, `n40_ParT270` (`N40Par`; implied by the exact statements, `n40_parP333_of_hyp`,
`n40_parT270_of_hyp`):

* `n40_e_core`: the analogue of `n25_e_core`, with the congruence modulo `16`;
* `n40_e_theorem266`, `n40_e_corollary111`: for an abstract sequence `c` (as in `N25`);
* `n40_theorem266`, `n40_corollary111`: the instances `φ₁₀`, `ψ₁₀` (statements of
  `n25_theorem266`, `n25_corollary111`).
-/

@[expose] public section

open Finset

namespace MockTheta.N40

open MockTheta.Z4 MockTheta.N25 QSeries.Arithmetic.GoldenInt

/-- The common part of the proofs of Theorem 266 and Corollary 111 for `D = M(n) ≡ 3 (mod 4)`:
`H(D) = h ∈ ℤ`, `h ≡ τ(D)/2 (mod 2)`, `σ₁^{χ₅}(D) ≡ 4(h + 2S + nh₅(D)) (mod 16)` (from
`n40_ParP333`) and `c(n) ≡ n25_cone5 D + 4S + 2Σ_{r odd, r² ≤ n} c(n − r²) (mod 8)`, where
`S = Σ_{m ≥ 1} H(D − 20m²) ∈ ℤ` (as `n25_e_core`). -/
lemma n40_e_core {c : ℕ → ℤ} {M : ℕ → ℕ}
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (hlaw : n25_Mod4Law c M)
    (hP : n40_ParP333) {n : ℕ} (h4 : M n % 4 = 3) :
    ∃ h S : ℤ, n25_H (M n : ℤ) = h ∧ h ≡ (z4_small (M n)).card [ZMOD 2] ∧
      n25_σχ5 (M n) ≡ 4 * (h + 2 * S + n25_nh5 (M n)) [ZMOD 16] ∧
      (8 : ℤ) ∣ c n - (n25_cone5 (M n) + 4 * S +
        2 * ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2)) := by
  have h5 := n25_e_M_mod5 hM (n := n) (by omega)
  have hnD := n25_e_le_M hM (n := n) (by omega)
  refine ⟨(z4_red (M n)).card, ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
    ((z4_red (M n - 5 * y ^ 2)).card : ℤ), n25_e_H_eq h4 h5, n25_e_card_red_mod h4 h5, ?_, ?_⟩
  · have eS : ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
        ((z4_red (M n - 5 * y ^ 2)).card : ℤ) =
        ∑ y ∈ (Icc 1 (M n)).filter (fun y ↦ y % 2 = 0),
          ((z4_red (M n - 5 * y ^ 2)).card : ℤ) := by
      refine sum_subset (fun y hy ↦ ?_) (fun y hy hy' ↦ ?_)
      · rw [mem_filter, mem_Icc] at hy ⊢
        have := Nat.sqrt_le_self n
        exact ⟨⟨hy.1.1, by omega⟩, hy.2⟩
      · rw [mem_filter, mem_Icc] at hy hy'
        have h1 : n.sqrt < y := by
          by_contra hle
          exact hy' ⟨⟨hy.1.1, by omega⟩, hy.2⟩
        rw [Nat.sqrt_lt, ← sq] at h1
        have h0 : M n - 5 * y ^ 2 = 0 := by
          rcases hM with h' | h' <;> have := h' n <;> omega
        rw [h0, n25_e_red_zero]
        rfl
    rw [eS]; exact n40_e_P333 hP h4 h5
  · have e := hconv n
    rw [n25_e_conv_θ4, ← sum_filter_add_sum_filter_not (Icc 1 n.sqrt) (fun r ↦ r % 2 = 0)] at e
    have e1 : ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 0), (-1) ^ r * c (n - r ^ 2) =
        ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 0), c (n - r ^ 2) :=
      sum_congr rfl fun r hr ↦ by
        rw [Even.neg_one_pow (Nat.even_iff.2 (mem_filter.1 hr).2), one_mul]
    have e2 : ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ ¬ r % 2 = 0), (-1) ^ r * c (n - r ^ 2) =
        -∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2) := by
      rw [← sum_neg_distrib, filter_congr (q := fun r ↦ r % 2 = 1) (fun r _ ↦ by omega)]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [Odd.neg_one_pow (Nat.odd_iff.2 (mem_filter.1 hr).2), neg_one_mul]
    have key : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 0), c (n - r ^ 2) -
        2 * ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
          ((z4_red (M n - 5 * y ^ 2)).card : ℤ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine dvd_sum fun r hr ↦ ?_
      rw [mem_filter, mem_Icc, Nat.le_sqrt, ← sq] at hr
      obtain ⟨⟨hr1, hr2⟩, hr3⟩ := hr
      obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
      have hk : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [hk] at hr2 ⊢
      generalize k ^ 2 = t at hr2 ⊢
      rcases n25_e_M_sub hM hr2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have := n25_e_law_three hlaw (n := n - 4 * t) (by omega) (n25_e_M_mod5 hM h2)
        rwa [h1] at this
      · rw [h3, n25_e_red_zero, h1, Nat.sub_self, n25_e_c_zero hconv h2]
        simp
    rw [e1, e2] at e
    obtain ⟨t, ht⟩ := key
    exact ⟨-t - ∑ y ∈ (Icc 1 n.sqrt).filter (fun y ↦ y % 2 = 0),
      ((z4_red (M n - 5 * y ^ 2)).card : ℤ), by linarith⟩

/-- v245 Theorem 266 for an abstract sequence, given `n40_ParP333`: for `D = M(n) ≡ 7 (mod 8)`,
`H(D) = h ∈ ℤ`, `σ₁^{χ₅}(D) = 2s`, and
`c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄c)[n] (mod 8)` (hypotheses as in
`n25_e_theorem266`, with `n40_ParP333` in place of Lemma P333). -/
theorem n40_e_theorem266 (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (hlaw : n25_Mod4Law c M)
    (hP : n40_ParP333) (n : ℕ) (h8 : M n % 8 = 7) :
    ∃ h s : ℤ, n25_H (M n : ℤ) = h ∧ n25_σχ5 (M n) = 2 * s ∧
      c n ≡ 2 * h + s + 2 * n25_nh5 (M n) + n25_cone5 (M n) [ZMOD 8] := by
  have h4 : M n % 4 = 3 := by omega
  have h5 := n25_e_M_mod5 hM (n := n) (by omega)
  obtain ⟨h, S, hh, hmod, hσ, hc⟩ := n40_e_core hM hconv hlaw hP h4
  have hodd : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2) := by
    refine dvd_sum fun r hr ↦ ?_
    rw [mem_filter, mem_Icc, Nat.le_sqrt, ← sq] at hr
    obtain ⟨⟨-, hr2⟩, hr3⟩ := hr
    obtain ⟨w, hw⟩ := n25_e_odd_sq hr3
    rw [hw] at hr2 ⊢
    rcases n25_e_M_sub hM hr2 with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · exact n25_e_law_two hlaw (by omega) (n25_e_M_mod5 hM h2)
    · rw [h1, Nat.sub_self, n25_e_c_zero hconv h2]
      exact dvd_zero _
  have hpar : (2 : ℤ) ∣ h + n25_nh5 (M n) := by
    have a1 := n25_e_nh5_mod_seven h8
    have a2 := n25_e_card_nhSet_mod h4 h5
    have a3 := hmod.dvd
    omega
  obtain ⟨w, hw⟩ := (Int.modEq_iff_dvd.1 hσ.symm)
  refine ⟨h, 2 * (h + 2 * S + n25_nh5 (M n)) + 8 * w, hh, by linarith, ?_⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨u, hu⟩ := hpar
  obtain ⟨v, hv⟩ := hc
  exact ⟨u - t - v + w, by linarith⟩

/-- v247 Corollary 111 for an abstract sequence, given `n40_ParP333` and `n40_ParT270`: for
`D = M(n) ≡ 3 (mod 8)`, `H(D) = h ∈ ℤ`, `σ₁^{χ₅}(D) = 2s`, and
`c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄c)[n] (mod 8)` (hypotheses as in
`n25_e_corollary111`). -/
theorem n40_e_corollary111 (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (hlaw : n25_Mod4Law c M)
    (hP : n40_ParP333) (hT : n40_ParT270) (n : ℕ) (h8 : M n % 8 = 3) :
    ∃ h s : ℤ, n25_H (M n : ℤ) = h ∧ n25_σχ5 (M n) = 2 * s ∧
      c n ≡ 2 * h + s + 2 * n25_nh5 (M n) + n25_cone5 (M n) [ZMOD 8] := by
  have h4 : M n % 4 = 3 := by omega
  have h5 := n25_e_M_mod5 hM (n := n) (by omega)
  obtain ⟨h, S, hh, -, hσ, hc⟩ := n40_e_core hM hconv hlaw hP h4
  obtain ⟨a, h', ha, hh', hah⟩ := n40_F10hol_mod hT h8 h5
  obtain rfl : h = h' := by
    rw [hh] at hh'
    exact_mod_cast hh'
  have hodd : ∀ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1),
      ∃ m : ℤ, z4_H3 ((M n - 5 * r ^ 2) / 2) = m ∧ (4 : ℤ) ∣ c (n - r ^ 2) - 2 * m := by
    intro r hr
    rw [mem_filter, mem_Icc, Nat.le_sqrt, ← sq] at hr
    obtain ⟨⟨-, hr2⟩, hr3⟩ := hr
    obtain ⟨w, hw⟩ := n25_e_odd_sq hr3
    rw [hw] at hr2 ⊢
    rcases n25_e_M_sub hM hr2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨m, hm, hm'⟩ := n25_e_law_six hlaw (n := n - (8 * w + 1)) (by omega)
      rw [h1] at hm
      exact ⟨m, hm, hm'⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [h3]
        simp [z4_H3, n25_e_red_zero]
      · rw [h1, Nat.sub_self, n25_e_c_zero hconv h2]
        simp
  choose! g hg using hodd
  have hA : n25_e_F10hol (M n) =
      ((∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), g r : ℤ) : ℚ) := by
    rw [n25_e_F10hol, n25_e_F10_index hM h8, Int.cast_sum]
    exact sum_congr rfl fun r hr ↦ (hg r hr).1
  have haA : a = ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), g r := by
    rw [ha] at hA
    exact_mod_cast hA
  have hO : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2) -
      2 * a := by
    rw [haA, mul_sum, ← sum_sub_distrib]
    exact dvd_sum fun r hr ↦ (hg r hr).2
  obtain ⟨w, hw⟩ := (Int.modEq_iff_dvd.1 hσ.symm)
  refine ⟨h, 2 * (h + 2 * S + n25_nh5 (M n)) + 8 * w, hh, by linarith, ?_⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := hO
  obtain ⟨u, hu⟩ := hah.dvd
  obtain ⟨v, hv⟩ := hc
  exact ⟨u - t - v + w, by linarith⟩

/-- **v245 Theorem 266 given `n40_ParP333`.** For `n = 8k + 6`, `D = 40k + 31`, `f = φ₁₀`
(`k ≥ 0`), and for `n = 8k`, `D = 40k − 1`, `f = ψ₁₀` (`k ≥ 1`):
`c(f; n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8)`. The statement is that of
`n25_theorem266`; the hypothesis is the elementary congruence `n40_ParP333`, implied by v245
Lemma P333 (`n40_parP333_of_hyp`) but not proved here. -/
theorem n40_theorem266 (hP : n40_ParP333) :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 31 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 31) = 2 * s ∧
      n25_cφ (8 * k + 6) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 31) +
        n25_conv n25_θ4c n25_cφ (8 * k + 6) [ZMOD 8]) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ h s : ℤ, n25_H ((40 * k - 1 : ℕ) : ℤ) = h ∧
      n25_σχ5 (40 * k - 1) = 2 * s ∧
      n25_cψ (8 * k) ≡ 2 * h + s + 2 * n25_nh5 (40 * k - 1) +
        n25_conv n25_θ4c n25_cψ (8 * k) [ZMOD 8]) := by
  constructor
  · intro k
    have hD : 5 * (8 * k + 6) + 1 = 40 * k + 31 := by ring
    have h := n40_e_theorem266 n25_cφ (fun n ↦ 5 * n + 1) (Or.inl fun _ ↦ rfl) n25_a_conv_phi
      n25_law_phi hP (8 * k + 6) (by show (5 * (8 * k + 6) + 1) % 8 = 7; omega)
    rw [n25_a_conv_phi]
    simpa only [hD] using h
  · intro k hk
    have hD : 5 * (8 * k) - 1 = 40 * k - 1 := by omega
    have h := n40_e_theorem266 n25_cψ (fun n ↦ 5 * n - 1) (Or.inr fun _ ↦ rfl) n25_a_conv_psi
      n25_law_psi hP (8 * k) (by show (5 * (8 * k) - 1) % 8 = 7; omega)
    rw [n25_a_conv_psi]
    simpa only [hD] using h

/-- **v247 Corollary 111 given `n40_ParP333` and `n40_ParT270`.** For `n = 8k + 2`,
`D = 40k + 11`, `f = φ₁₀`, and for `n = 8k + 4`, `D = 40k + 19`, `f = ψ₁₀` (`k ≥ 0`):
`c(f; n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8)`. The statement is that of
`n25_corollary111`; the hypotheses are implied by v245 Lemma P333 and v247 Theorem 270 (1)
(`n40_parP333_of_hyp`, `n40_parT270_of_hyp`) but not proved here. -/
theorem n40_corollary111 (hP : n40_ParP333) (hT : n40_ParT270) :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 11 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 11) = 2 * s ∧
      n25_cφ (8 * k + 2) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 11) +
        n25_conv n25_θ4c n25_cφ (8 * k + 2) [ZMOD 8]) ∧
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 19 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 19) = 2 * s ∧
      n25_cψ (8 * k + 4) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 19) +
        n25_conv n25_θ4c n25_cψ (8 * k + 4) [ZMOD 8]) := by
  constructor
  · intro k
    have hD : 5 * (8 * k + 2) + 1 = 40 * k + 11 := by ring
    have h := n40_e_corollary111 n25_cφ (fun n ↦ 5 * n + 1) (Or.inl fun _ ↦ rfl) n25_a_conv_phi
      n25_law_phi hP hT (8 * k + 2) (by show (5 * (8 * k + 2) + 1) % 8 = 3; omega)
    rw [n25_a_conv_phi]
    simpa only [hD] using h
  · intro k
    have hD : 5 * (8 * k + 4) - 1 = 40 * k + 19 := by omega
    have h := n40_e_corollary111 n25_cψ (fun n ↦ 5 * n - 1) (Or.inr fun _ ↦ rfl) n25_a_conv_psi
      n25_law_psi hP hT (8 * k + 4) (by show (5 * (8 * k + 4) - 1) % 8 = 3; omega)
    rw [n25_a_conv_psi]
    simpa only [hD] using h

end MockTheta.N40
