module

public import MockTheta.N77PT304D
public import MockTheta.N77PP369
public import MockTheta.N77PT304E
public import MockTheta.N77PT304F
public import MockTheta.N77PT304G
public import MockTheta.N77PT304H
public import MockTheta.N77PT304I
public import MockTheta.N77PT304K
public import MockTheta.N77PT304M
public import MockTheta.N77PT304O
public import MockTheta.N77PT304Q
public import MockTheta.N77PT304S
public import MockTheta.N77PT304U
import Mathlib.Tactic

/-!
# v273 Theorem 304 for all odd `r ≤ 99`; v272 Corollary 139 (b); v273 Corollary 140

The certificates for `61 ≤ r ≤ 99` are in `N77PT304E`–`N77PT304U` (for `r ≥ 89` with `V`, `c`
stored as data, the kernel computation of `V` needing too much memory there).
-/

@[expose] public section

namespace MockTheta.N77

open Finset Polynomial QSeries.RamanujanSum

/-- Theorem 304 in the form of `n77_pp_DvdR`: for every odd `r` with `3 ≤ r ≤ 99`, no prime `ℓ ∤ r`
divides `R_r` in `ℤ[ρ]`, except `ℓ = 2` for `r = 3, 7` (where `2 ∣ R_r`). The certificates are
`U·A_r + V·B_r ≡ c (mod Φ_r)` with `c` of content 1 (2 for `r = 3, 7`), checked in the kernel. -/
theorem n77_pp_t304 {r ℓ : ℕ} (hodd : Odd r) (h3 : 3 ≤ r) (h99 : r ≤ 99) (hℓ : ℓ.Prime)
    (h2 : ℓ = 2 → r ≠ 3 ∧ r ≠ 7) (hlr : ¬ ℓ ∣ r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) :
    ¬ n77_pp_DvdR r ℓ ρ := by
  interval_cases r
  all_goals first
    | exact absurd hodd (by decide)
    | exact n77_pp_t304_3 hℓ (fun e ↦ (h2 e).1 rfl) hlr hρ
    | exact n77_pp_t304_7 hℓ (fun e ↦ (h2 e).2 rfl) hlr hρ
    | exact n77_pp_t304_5 hℓ hlr hρ
    | exact n77_pp_t304_9 hℓ hlr hρ
    | exact n77_pp_t304_11 hℓ hlr hρ
    | exact n77_pp_t304_13 hℓ hlr hρ
    | exact n77_pp_t304_15 hℓ hlr hρ
    | exact n77_pp_t304_17 hℓ hlr hρ
    | exact n77_pp_t304_19 hℓ hlr hρ
    | exact n77_pp_t304_21 hℓ hlr hρ
    | exact n77_pp_t304_23 hℓ hlr hρ
    | exact n77_pp_t304_25 hℓ hlr hρ
    | exact n77_pp_t304_27 hℓ hlr hρ
    | exact n77_pp_t304_29 hℓ hlr hρ
    | exact n77_pp_t304_31 hℓ hlr hρ
    | exact n77_pp_t304_33 hℓ hlr hρ
    | exact n77_pp_t304_35 hℓ hlr hρ
    | exact n77_pp_t304_37 hℓ hlr hρ
    | exact n77_pp_t304_39 hℓ hlr hρ
    | exact n77_pp_t304_41 hℓ hlr hρ
    | exact n77_pp_t304_43 hℓ hlr hρ
    | exact n77_pp_t304_45 hℓ hlr hρ
    | exact n77_pp_t304_47 hℓ hlr hρ
    | exact n77_pp_t304_49 hℓ hlr hρ
    | exact n77_pp_t304_51 hℓ hlr hρ
    | exact n77_pp_t304_53 hℓ hlr hρ
    | exact n77_pp_t304_55 hℓ hlr hρ
    | exact n77_pp_t304_57 hℓ hlr hρ
    | exact n77_pp_t304_59 hℓ hlr hρ
    | exact n77_pp_t304_61 hℓ hlr hρ
    | exact n77_pp_t304_63 hℓ hlr hρ
    | exact n77_pp_t304_65 hℓ hlr hρ
    | exact n77_pp_t304_67 hℓ hlr hρ
    | exact n77_pp_t304_69 hℓ hlr hρ
    | exact n77_pp_t304_71 hℓ hlr hρ
    | exact n77_pp_t304_73 hℓ hlr hρ
    | exact n77_pp_t304_75 hℓ hlr hρ
    | exact n77_pp_t304_77 hℓ hlr hρ
    | exact n77_pp_t304_79 hℓ hlr hρ
    | exact n77_pp_t304_81 hℓ hlr hρ
    | exact n77_pp_t304_83 hℓ hlr hρ
    | exact n77_pp_t304_85 hℓ hlr hρ
    | exact n77_pp_t304_87 hℓ hlr hρ
    | exact n77_pp_t304_89 hℓ hlr hρ
    | exact n77_pp_t304_91 hℓ hlr hρ
    | exact n77_pp_t304_93 hℓ hlr hρ
    | exact n77_pp_t304_95 hℓ hlr hρ
    | exact n77_pp_t304_97 hℓ hlr hρ
    | exact n77_pp_t304_99 hℓ hlr hρ

/-- `g_r = gcd_{0 ≤ i < r} Tr(R_r ρ^{−i})` (v273 Lemma P369), with
`Tr(R_r ρ^{−i}) = trZ r (R_r X^{(r−1)i})` (`n77_pp_tr_eq`). -/
noncomputable def n77_pp_g (r : ℕ) : ℤ :=
  (range r).gcd fun i ↦ trZ r (Z2.zf_Rgen r * X ^ ((r - 1) * i))

/-- For a prime `ℓ ∤ r`: `ℓ ∣ g_r` iff `ℓ ∣ R_r` in `ℤ[ρ]` (Lemma P369). -/
lemma n77_pp_dvd_g_iff {r ℓ : ℕ} (hr : 0 < r) (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ r) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ r) : (ℓ : ℤ) ∣ n77_pp_g r ↔ n77_pp_DvdR r ℓ ρ := by
  rw [n77_pp_g, Finset.dvd_gcd_iff, n77_pp_DvdR, n77_pp_lemmaP369 hr hℓ hlr hρ]
  simp only [mem_range, n77_pp_tr_eq hr]
  refine forall₂_congr fun i _ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; push_cast; ring⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by exact_mod_cast ht⟩⟩

/-- **Theorem 304** (v273): for every odd `r` with `3 ≤ r ≤ 99`, every prime divisor `ℓ` of
`g_r` divides `r`, or `ℓ = 2` and `r ∈ {3, 7}`. In particular the odd primes of `g_r` divide `r`:
no odd prime `ℓ ∤ r` divides `R_r` in `ℤ[ρ]` (Lemma P369).

Scope: `g_r` is `n77_pp_g r` (the traces as the integers `trZ`, `n77_pp_tr_eq`). The exact values
of the table (the powers of the primes of `r`, and `2 ∣ g_3, g_7`) are not formalised here.

[formalises: v273 Theorem 304 (the odd primes of g_r divide r)] -/
theorem n77_pp_theorem304 {r ℓ : ℕ} (hodd : Odd r) (h3 : 3 ≤ r) (h99 : r ≤ 99) (hℓ : ℓ.Prime)
    (hg : (ℓ : ℤ) ∣ n77_pp_g r) : ℓ ∣ r ∨ (ℓ = 2 ∧ (r = 3 ∨ r = 7)) := by
  by_contra hc
  push Not at hc
  have hρ := Complex.isPrimitiveRoot_exp r (by omega)
  refine n77_pp_t304 hodd h3 h99 hℓ (fun e ↦ ?_) hc.1 hρ
    ((n77_pp_dvd_g_iff (by omega) hℓ hc.1 hρ).1 hg)
  have := hc.2 e
  omega

/-- Condition (c) of Theorem 303 for odd `3 ≤ r ≤ 99` and odd primes `ℓ ∤ r`. -/
lemma n77_pp_condC_of {{r ℓ : ℕ}} (hodd : Odd r) (h3 : 3 ≤ r) (h99 : r ≤ 99) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hlr : ¬ ℓ ∣ r) : @n77_pp_CondC r ℓ ⟨hℓ⟩ := by
  have := Fact.mk hℓ
  have hρ := Complex.isPrimitiveRoot_exp r (by omega)
  have e := n77_pp_equiv (by omega) hlr hρ
  exact e.2.1 (e.1.1 (n77_pp_t304 hodd h3 h99 hℓ (fun e ↦ absurd e hℓ2) hlr hρ))

/-- The 14 pairs `(r, ℓ)` of v261 §3 at which `ℓ ∣ N_r`. -/
def n77_pp_pairs14 : List (ℕ × ℕ) :=
  [(5, 29), (15, 419), (21, 41), (21, 167), (21, 211), (23, 47), (25, 349), (27, 53), (27, 109),
    (27, 271), (41, 163), (49, 197), (57, 7), (69, 137)]

/-- **Corollary 139 (b)** (v272): at each of the 14 pairs `(r, ℓ)` of v261 §3 at which `ℓ ∣ N_r`,
condition (c) of Theorem 303 holds (for some primitive `r`-th root of unity `x₀` of `𝔽̄_ℓ` the
polynomials `A_r`, `B_r` formed with `x₀` are coprime).

Scope: the consequence "every odd `h ≤ 9999` is certified through its first prime in the order of
v261" is not formalised in this form (every odd `h ≤ 9999` is `N17.n17_corollary125_4`).

[formalises: v272 Corollary 139 (b, condition c at the 14 pairs)] -/
theorem n77_pp_corollary139b :
    ∀ q ∈ n77_pp_pairs14, ∃ hℓ : q.2.Prime, @n77_pp_CondC q.1 q.2 ⟨hℓ⟩ := by
  intro q hq
  simp only [n77_pp_pairs14, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, n77_pp_condC_of (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Corollary 140** (v273): let `h ≥ 3` be odd with a prime `ℓ`, `ℓ^a ∥ h` (`a ≥ 1`), such that
`r = h/ℓ^a ≤ 99`. Then for every primitive `h`-th root of unity `p` there is no pair `T`, `T'` with
`𝒲_{[h]}(T; p) = 0`, `𝒲_{[h]}(T'; p⁻¹) = 0`, `T T' = 1`; in particular `𝒲_{[h]}(T; p) ≠ 0` for
`|T| = 1`; also `φ₀(−p) ≠ 0`, `φ₁(−p) ≠ 0`.

Scope: `h = r ℓ^a` with `ℓ ∤ r` expresses `ℓ^a ∥ h`; `𝒲_{[h]}(T; p)` is `Z2.zf_W h p T`, `φ₀(−ζ)`,
`φ₁(−ζ)` are `Z2.zf_phi0 h ζ`, `Z2.zf_phi1 h ζ`. The case `r = 1` uses `R_1 = 1` (no reference to
Corollary 125 needed); `h ≥ 3` follows from the hypotheses.

[formalises: v273 Corollary 140] -/
theorem n77_pp_corollary140 {{h r ℓ a : ℕ}} (hodd : Odd h) (hℓ : ℓ.Prime) (ha : 1 ≤ a)
    (hh : h = r * ℓ ^ a) (hlr : ¬ ℓ ∣ r) (h99 : r ≤ 99) {{p : ℂ}} (hp : IsPrimitiveRoot p h) :
    (¬ ∃ T T' : ℂ, Z2.zf_W h p T = 0 ∧ Z2.zf_W h p⁻¹ T' = 0 ∧ T * T' = 1) ∧
      (∀ T : ℂ, ‖T‖ = 1 → Z2.zf_W h p T ≠ 0) ∧ Z2.zf_phi0 h p ≠ 0 ∧ Z2.zf_phi1 h p ≠ 0 := by
  subst hh
  have hr : Odd r := Nat.Odd.of_mul_left hodd
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_left r)
  exact n77_pp_noZero_of hr hℓ hℓ2 hlr ha
    (fun h3 _ hρ ↦ n77_pp_t304 hr h3 h99 hℓ (fun e ↦ absurd e hℓ2) hlr hρ) hp

end MockTheta.N77
