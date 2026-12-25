module

public import MockTheta.N25T263
public import MockTheta.N25T270
public import MockTheta.N25EBase
public import MockTheta.N25ECount
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# The class number relations P330, P333, T270 (1) modulo `4`, `16`, `2`: elementary forms

The arithmetic part of v244 Theorem 263, v245 Theorem 266 and v247 Corollary 111 uses the class
number relations v244 Lemma P330, v245 Lemma P333 and the congruence of v247 Theorem 270 (1)
(`n25_HypP330`, `n25_HypP333`, `n25_HypT270`; proved in the text by holomorphic projection of
`θ·ℋ̂` and the valence formula, not formalised). The proofs need much less: P330 modulo `4`,
P333 (times `4`) modulo `16`, and Theorem 270 (2) modulo `2`. With `H(N) ≡ τ(N)/2 (mod 2)` for
`N ≡ 3 (mod 4)` (`Z4.z4_H3_mod`, `N25.n25_e_card_red_mod`), what remains is stated here with
reduced forms (`z4_red`) and small divisors (`z4_small N = {d ∣ N : d² < N}`) only:

* `n40_ParP330`: for `D ≡ 11, 59 (mod 60)`,
  `#red(D) + 2Σ_{k ≥ 1} #small(D − 60k²) ≡ Σ_{(x,y)∈𝓕(D)} (−1)^{y−1}(3y − x) (mod 4)`;
* `n40_ParP333`: for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`,
  `σ₁^{χ₅}(D) ≡ 4#red(D) + 8Σ_{y ≥ 2 even} #small(D − 5y²) + 4nh₅(D) (mod 16)`;
* `n40_ParT270`: for `D ≡ 3 (mod 8)`, `D ≡ ±1 (mod 5)`,
  `Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) ≡ #small(D) (mod 2)`.

Each follows from the corresponding exact statement (`n40_parP330_of_hyp`, `n40_parP333_of_hyp`,
`n40_parT270_of_hyp`), and each suffices for the consequences (`N40T263`, `N40T266`). All three
were checked numerically (`D < 30000`, `D < 10000`, `D < 30000`).

Here also: `n40_dhN_sum_mod` (the signed sum `Σ_{|k| ≤ M} (−1)^k H(D − 60k²)` modulo `4`),
`n40_e_P333` (P333 in the form used by `n25_e_core`, modulo `16`) and `n40_F10hol_mod`
(Theorem 270 (2) from `n40_ParT270`).
-/

@[expose] public section

open Finset

namespace MockTheta.N40

open MockTheta.Z4 MockTheta.N25

/-! ## The three statements -/

/-- v244 Lemma P330 modulo `4`, with `H(D − 60k²) ≡ τ(D − 60k²)/2 (mod 2)` inserted: for
`D ≡ 11, 59 (mod 60)`, `#red(D) + 2Σ_{k ≥ 1} #small(D − 60k²) ≡ Σ_{𝓕(D)} (−1)^{y−1}(3y − x)
(mod 4)` (`ℕ`-subtraction; the terms with `60k² > D` are `0`). -/
def n40_ParP330 : Prop :=
  ∀ D : ℕ, (D % 60 = 11 ∨ D % 60 = 59) →
    ((z4_red D).card : ℤ) + 2 * ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 4]

/-- v245 Lemma P333 times `4`, modulo `16`, with `H(D − 20m²) ≡ τ(D − 20m²)/2 (mod 2)`
inserted: for `D ≡ 3 (mod 4)`, `D ≡ ±1 (mod 5)`,
`σ₁^{χ₅}(D) ≡ 4#red(D) + 8Σ_{y ≥ 2 even} #small(D − 5y²) + 4nh₅(D) (mod 16)`. -/
def n40_ParP333 : Prop :=
  ∀ D : ℕ, D % 4 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
    n25_σχ5 D ≡ 4 * ((z4_red D).card : ℤ) +
      8 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0), ((z4_small (D - 5 * y ^ 2)).card : ℤ) +
      4 * n25_nh5 D [ZMOD 16]

/-- v247 Theorem 270 (2) (Observation M101 (2) of v245) with `3H(N) ≡ τ(N)/2 (mod 2)`
inserted: for `D ≡ 3 (mod 8)`, `D ≡ ±1 (mod 5)`,
`Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) ≡ #small(D) (mod 2)`. -/
def n40_ParT270 : Prop :=
  ∀ D : ℕ, D % 8 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
    ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
      ((z4_small ((D - 5 * j ^ 2) / 2)).card : ℤ) ≡ (z4_small D).card [ZMOD 2]

/-! ## Reduced forms and small divisors modulo `2` -/

lemma n40_small_zero : z4_small 0 = ∅ := by simp [z4_small]

/-- `#red(N) ≡ #small(N) (mod 2)` for `N ≡ 3 (mod 4)`, `N ≡ ±1 (mod 5)`, and for `N = 0`. -/
lemma n40_red_small {N : ℕ} (h : N = 0 ∨ (N % 4 = 3 ∧ (N % 5 = 1 ∨ N % 5 = 4))) :
    ((z4_red N).card : ℤ) ≡ (z4_small N).card [ZMOD 2] := by
  rcases h with rfl | ⟨h4, h5⟩
  · rw [n25_e_red_zero, n40_small_zero]; rfl
  · exact n25_e_card_red_mod h4 h5

/-! ## P330 -/

/-- The sum over `Icc 1 M` of `#small(D − 60k²)` does not depend on `M` once `60(M+1)² > D`. -/
lemma n40_small_sum_eq {D M : ℕ} (hM : D < 60 * (M + 1) ^ 2) :
    ∑ k ∈ Icc 1 M, ((z4_small (D - 60 * k ^ 2)).card : ℤ) =
      ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ) := by
  have hz : ∀ k : ℕ, D ≤ 60 * k ^ 2 → ((z4_small (D - 60 * k ^ 2)).card : ℤ) = 0 := by
    intro k hk
    rw [show D - 60 * k ^ 2 = 0 by omega, n40_small_zero]; rfl
  have h1 : ∀ N : ℕ, M ≤ N → D ≤ N →
      ∑ k ∈ Icc 1 N, ((z4_small (D - 60 * k ^ 2)).card : ℤ) =
        ∑ k ∈ Icc 1 M, ((z4_small (D - 60 * k ^ 2)).card : ℤ) := by
    intro N hMN _
    refine (sum_subset (Icc_subset_Icc le_rfl hMN) fun k hk hk' ↦ hz k ?_).symm
    rw [mem_Icc] at hk hk'
    have : M + 1 ≤ k := by omega
    have : (M + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have h2 : ∀ N : ℕ, D ≤ N →
      ∑ k ∈ Icc 1 N, ((z4_small (D - 60 * k ^ 2)).card : ℤ) =
        ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ) := by
    intro N hDN
    refine (sum_subset (Icc_subset_Icc le_rfl hDN) fun k hk hk' ↦ hz k ?_).symm
    rw [mem_Icc] at hk hk'
    have : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    omega
  rw [← h1 (M + D) (by omega) (by omega), h2 (M + D) (by omega)]

/-- For `D ≡ 11, 59 (mod 60)` and `60(M+1)² > D`:
`Σ_{|k| ≤ M} (−1)^k #red(D − 60k²) ≡ #red(D) + 2Σ_{k ≥ 1} #small(D − 60k²) (mod 4)`. -/
lemma n40_dhN_sum_mod {D M : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) (hM : D < 60 * (M + 1) ^ 2) :
    ∑ k ∈ Icc (-(M : ℤ)) M, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) ≡
      ((z4_red D).card : ℤ) + 2 * ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ)
        [ZMOD 4] := by
  rw [n25_d_sum_symm _ (fun k ↦ by simp only [Int.natAbs_neg, neg_sq]) M,
    ← n40_small_sum_eq hM]
  have h0 : (-1 : ℤ) ^ (0 : ℤ).natAbs * n25_dhN ((D : ℤ) - 60 * 0 ^ 2) = (z4_red D).card := by
    simp [n25_dhN]
  rw [h0]
  refine Int.ModEq.add_left _ (Int.ModEq.mul_left' (c := 2) (n := 2) ?_)
  have e : Icc 1 M = (range M).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hk; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [e, sum_map]
  refine Int.ModEq.sum fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  have hj : (((j + 1 : ℕ) : ℤ)).natAbs = j + 1 := Int.natAbs_natCast _
  push_cast at hj ⊢
  rw [hj]
  by_cases hlt : 60 * (j + 1) ^ 2 < D
  · have e2 : ((D : ℤ) - 60 * ((j : ℤ) + 1) ^ 2) = ((D - 60 * (j + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast [hlt.le]; ring
    rw [e2, n25_dhN, Int.toNat_natCast]
    have hr := n40_red_small (N := D - 60 * (j + 1) ^ 2) (Or.inr ⟨by omega, by omega⟩)
    rcases neg_one_pow_eq_or ℤ (j + 1) with h | h <;> rw [h]
    · simpa using hr
    · refine (Int.ModEq.trans ?_ hr)
      rw [Int.modEq_iff_dvd]
      exact ⟨((z4_red (D - 60 * (j + 1) ^ 2)).card : ℤ), by ring⟩
  · rw [n25_dhN_nonpos (by nlinarith), show D - 60 * (j + 1) ^ 2 = 0 by omega,
      n40_small_zero]
    simp

/-- v244 Lemma P330 implies `n40_ParP330`. -/
theorem n40_parP330_of_hyp (hP : n25_HypP330) : n40_ParP330 := by
  intro D hD
  obtain ⟨a, b, ha, hb, hab⟩ := (n25_lemmaP331 D hD).2
  have e1 : a = ∑ p ∈ n25_dFD D, n25_dσ2 p := by
    have := ha.symm.trans (hP D (by omega) (by omega))
    simp only [n25_dσ2]
    exact_mod_cast this
  have e2 : b = ∑ k ∈ Icc (-(D : ℤ)) D, (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) := by
    have : ((b : ℤ) : ℚ) = ((∑ k ∈ Icc (-(D : ℤ)) D,
        (-1) ^ k.natAbs * n25_dhN ((D : ℤ) - 60 * k ^ 2) : ℤ) : ℚ) := by
      rw [← hb]
      push_cast
      refine sum_congr rfl fun k _ ↦ ?_
      rw [n25_d_H_eq _ (by omega), n25_dhN]
    exact_mod_cast this
  have hM : D < 60 * (D + 1) ^ 2 := by nlinarith
  rw [← e1]
  exact (n40_dhN_sum_mod hD hM).symm.trans (e2 ▸ hab.symm)

/-! ## P333 -/

/-- `n40_ParP333` in the form of `n25_e_P333`, modulo `16`:
`σ₁^{χ₅}(D) ≡ 4(#red(D) + 2Σ_{y ≥ 2 even} #red(D − 5y²) + nh₅(D)) (mod 16)`. -/
lemma n40_e_P333 (hP : n40_ParP333) {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    n25_σχ5 D ≡ 4 * (((z4_red D).card : ℤ) +
      2 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0), ((z4_red (D - 5 * y ^ 2)).card : ℤ) +
      n25_nh5 D) [ZMOD 16] := by
  refine (hP D h4 h5).trans ?_
  have key : 8 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0),
      ((z4_small (D - 5 * y ^ 2)).card : ℤ) ≡
      8 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0), ((z4_red (D - 5 * y ^ 2)).card : ℤ)
        [ZMOD 16] := by
    refine Int.ModEq.mul_left' (c := 8) (n := 2) (Int.ModEq.sum fun y hy ↦ ?_)
    rw [mem_filter] at hy
    obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    have hk : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [hk]
    exact (n40_red_small (by omega)).symm
  have := Int.ModEq.add_right (4 * n25_nh5 D) (Int.ModEq.add_left (4 * ((z4_red D).card : ℤ)) key)
  refine this.trans (Int.ModEq.refl _ |>.trans (by ring_nf; rfl))

/-- v245 Lemma P333 implies `n40_ParP333`. -/
theorem n40_parP333_of_hyp (hP : n25_HypP333) : n40_ParP333 := by
  intro D h4 h5
  rw [n25_e_P333 hP h4 h5]
  have key : 8 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0),
      ((z4_red (D - 5 * y ^ 2)).card : ℤ) ≡
      8 * ∑ y ∈ (Icc 1 D).filter (fun y ↦ y % 2 = 0), ((z4_small (D - 5 * y ^ 2)).card : ℤ)
        [ZMOD 16] := by
    refine Int.ModEq.mul_left' (c := 8) (n := 2) (Int.ModEq.sum fun y hy ↦ ?_)
    rw [mem_filter] at hy
    obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    have hk : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [hk]
    exact n40_red_small (by omega)
  have := Int.ModEq.add_right (4 * n25_nh5 D) (Int.ModEq.add_left (4 * ((z4_red D).card : ℤ)) key)
  exact (Int.ModEq.refl _ |>.trans (by ring_nf; rfl)).trans this

/-! ## Theorem 270 (2) -/

/-- The holomorphic part of `3c_D(F₁₀)` for `D ≡ 3 (mod 8)` is an integer `a` with
`a ≡ Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) (mod 2)`. -/
lemma n40_F10hol_small {D : ℕ} (h8 : D % 8 = 3) :
    ∃ a : ℤ, n25_e_F10hol D = a ∧
      a ≡ ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
        ((z4_small ((D - 5 * j ^ 2) / 2)).card : ℤ) [ZMOD 2] := by
  have hj : ∀ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
      ∃ m : ℤ, z4_H3 ((D - 5 * j ^ 2) / 2) = m ∧
        m ≡ (z4_small ((D - 5 * j ^ 2) / 2)).card [ZMOD 2] := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨w, hw⟩ := n25_e_odd_sq hj.2.1
    refine z4_H3_mod ?_
    have := hj.2.2
    rw [hw] at this ⊢
    omega
  choose! g hg using hj
  refine ⟨∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D), g j, ?_,
    Int.ModEq.sum fun j hj ↦ (hg j hj).2⟩
  rw [n25_e_F10hol, Int.cast_sum]
  exact sum_congr rfl fun j hj ↦ (hg j hj).1

/-- Theorem 270 (2) from `n40_ParT270`: for `D ≡ 3 (mod 8)`, `D ≡ ±1 (mod 5)`, the holomorphic
part `Σ_{j ≥ 1 odd, 5j² < D} 3H((D − 5j²)/2)` of `3c_D(F₁₀)` is an integer `a`, `H(D) = h ∈ ℤ`,
and `a ≡ h + nh₅(D) (mod 2)`. -/
lemma n40_F10hol_mod (hT : n40_ParT270) {D : ℕ} (h8 : D % 8 = 3)
    (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2] := by
  obtain ⟨a, ha, has⟩ := n40_F10hol_small h8
  refine ⟨a, (z4_red D).card, ha, n25_e_H_eq (by omega) h5, ?_⟩
  have h1 := has.trans ((hT D h8 h5).trans (n25_e_card_red_mod (by omega) h5).symm)
  obtain ⟨t, ht⟩ := n25_e_nh5_even h8
  rw [ht]
  refine h1.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨t, by ring⟩

/-- The congruence of v247 Theorem 270 (1) implies `n40_ParT270`. -/
theorem n40_parT270_of_hyp (hT : n25_HypT270) : n40_ParT270 := by
  intro D h8 h5
  obtain ⟨-, -, hnh, a, h, ha, hh, hah⟩ := n25_theorem270_two hT D h8 h5
  obtain ⟨a', ha', has⟩ := n40_F10hol_small h8
  obtain rfl : a = a' := by rw [ha] at ha'; exact_mod_cast ha'
  obtain rfl : h = (z4_red D).card := by
    rw [n25_e_H_eq (by omega) h5] at hh; exact_mod_cast hh.symm
  obtain ⟨t, ht⟩ := hnh
  refine has.symm.trans (hah.trans ?_)
  rw [ht]
  refine (Int.ModEq.add_right _ (n25_e_card_red_mod (by omega) h5)).trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by ring⟩

end MockTheta.N40
