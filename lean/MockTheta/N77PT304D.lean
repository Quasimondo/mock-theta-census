module

public import MockTheta.N77PT304A
public import MockTheta.N77PT304B
public import MockTheta.N77PT304C
public import MockTheta.N17Cor125
import Mathlib.Tactic

/-!
# v273 Theorem 304 for `r ≤ 59`, Corollary 139 (a) of v272, Corollary 140 of v273 for `r ≤ 59`

Theorem 304 is proved through the certificates of `N77PT304A`–`N77PT304C`, Corollaries 139 (a)
and 140 then follow from Theorem 303 (`n77_pp_noPair`).
-/

@[expose] public section

open Polynomial

namespace MockTheta.N77

/-- **Theorem 304** (v273) for odd `3 ≤ r ≤ 59`: no odd prime `ℓ ∤ r` divides `R_r` in `ℤ[ρ]`.

Scope: `ℓ ∣ R_r` in `ℤ[ρ]` is `n77_pp_DvdR r ℓ ρ` (independent of `ρ`, `n77_pp_dvd_indep`). Proved
by Bezout certificates `U·A_r + V·B_r ≡ c (mod Φ_r)` with `c` of content 1 (2 for `r = 3, 7`),
checked in the kernel (`N77PT304A`–`N77PT304C`). The table of `g_r` is not formalised.

[formalises: v273 Theorem 304 (the odd primes of g_r divide r, for r ≤ 59)] -/
theorem n77_pp_t304_le59 {r ℓ : ℕ} (hodd : Odd r) (h3 : 3 ≤ r) (h59 : r ≤ 59) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hlr : ¬ ℓ ∣ r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) : ¬ n77_pp_DvdR r ℓ ρ := by
  interval_cases r
  all_goals first
    | exact absurd hodd (by decide)
    | exact n77_pp_t304_3 hℓ hℓ2 hlr hρ
    | exact n77_pp_t304_7 hℓ hℓ2 hlr hρ
    | exact n77_pp_t304_5 hℓ hlr hρ | exact n77_pp_t304_9 hℓ hlr hρ
    | exact n77_pp_t304_11 hℓ hlr hρ | exact n77_pp_t304_13 hℓ hlr hρ
    | exact n77_pp_t304_15 hℓ hlr hρ | exact n77_pp_t304_17 hℓ hlr hρ
    | exact n77_pp_t304_19 hℓ hlr hρ | exact n77_pp_t304_21 hℓ hlr hρ
    | exact n77_pp_t304_23 hℓ hlr hρ | exact n77_pp_t304_25 hℓ hlr hρ
    | exact n77_pp_t304_27 hℓ hlr hρ | exact n77_pp_t304_29 hℓ hlr hρ
    | exact n77_pp_t304_31 hℓ hlr hρ | exact n77_pp_t304_33 hℓ hlr hρ
    | exact n77_pp_t304_35 hℓ hlr hρ | exact n77_pp_t304_37 hℓ hlr hρ
    | exact n77_pp_t304_39 hℓ hlr hρ | exact n77_pp_t304_41 hℓ hlr hρ
    | exact n77_pp_t304_43 hℓ hlr hρ | exact n77_pp_t304_45 hℓ hlr hρ
    | exact n77_pp_t304_47 hℓ hlr hρ | exact n77_pp_t304_49 hℓ hlr hρ
    | exact n77_pp_t304_51 hℓ hlr hρ | exact n77_pp_t304_53 hℓ hlr hρ
    | exact n77_pp_t304_55 hℓ hlr hρ | exact n77_pp_t304_57 hℓ hlr hρ
    | exact n77_pp_t304_59 hℓ hlr hρ

/-- `R_1 = 1` is divisible by no prime. -/
lemma n77_pp_not_dvdR_one {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ n77_pp_DvdR 1 ℓ 1 := by
  refine (n77_pp_norm_test one_pos (IsPrimitiveRoot.one)).2.2 ?_
  rw [Z2.zf_N_one]
  exact fun h ↦ hℓ.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

/-- `φ₀(−ζ) ≠ 0` and `φ₁(−ζ) ≠ 0` once `𝒲_{[h]}(·; ζ)` has no zero on the circle. -/
lemma n77_pp_phi_of {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) (hpos : 0 < h)
    (hW : ∀ T : ℂ, ‖T‖ = 1 → Z2.zf_W h ζ T ≠ 0) :
    Z2.zf_phi0 h ζ ≠ 0 ∧ Z2.zf_phi1 h ζ ≠ 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hpos.ne'
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hpos.ne'
  refine ⟨?_, ?_⟩
  · rw [Z2.zf_phi0_eq hζ0]
    exact hW _ (by rw [norm_inv, hn, inv_one])
  · rw [Z2.zf_phi1_eq]
    exact mul_ne_zero (neg_ne_zero.2 hζ0) (hW _ hn)

/-- The consequence of `ℓ ∤ R_r` (`r ≥ 3`) or `r = 1` at `h = r ℓ^a`, `ℓ` an odd prime. -/
lemma n77_pp_noZero_of {r ℓ a : ℕ} (hr : Odd r) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hlr : ¬ ℓ ∣ r)
    (ha : 1 ≤ a) (hR : 3 ≤ r → ∀ ρ : ℂ, IsPrimitiveRoot ρ r → ¬ n77_pp_DvdR r ℓ ρ) {p : ℂ}
    (hp : IsPrimitiveRoot p (r * ℓ ^ a)) :
    (¬ ∃ T T' : ℂ, Z2.zf_W (r * ℓ ^ a) p T = 0 ∧ Z2.zf_W (r * ℓ ^ a) p⁻¹ T' = 0 ∧ T * T' = 1) ∧
      (∀ T : ℂ, ‖T‖ = 1 → Z2.zf_W (r * ℓ ^ a) p T ≠ 0) ∧
      Z2.zf_phi0 (r * ℓ ^ a) p ≠ 0 ∧ Z2.zf_phi1 (r * ℓ ^ a) p ≠ 0 := by
  have hℓodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
  have hodd : Odd (r * ℓ ^ a) := hr.mul (hℓodd.pow)
  have hr1 : 1 ≤ r := hr.pos
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; rcases hℓodd with ⟨k, hk⟩; omega
  have h3 : 3 ≤ r * ℓ ^ a :=
    le_trans hℓ3 (le_trans (Nat.le_self_pow (by omega) ℓ) (Nat.le_mul_of_pos_left _ hr1))
  have hh : r * ℓ ^ a = ℓ ^ a * r := mul_comm _ _
  have key : (¬ ∃ T T' : ℂ, Z2.zf_W (r * ℓ ^ a) p T = 0 ∧ Z2.zf_W (r * ℓ ^ a) p⁻¹ T' = 0 ∧
      T * T' = 1) ∧ ∀ T : ℂ, ‖T‖ = 1 → Z2.zf_W (r * ℓ ^ a) p T ≠ 0 := by
    rcases Nat.lt_or_ge r 3 with h | h
    · have : r = 1 := by rcases hr with ⟨k, hk⟩; omega
      subst this
      exact n77_pp_noPair hodd h3 hℓ hh hlr IsPrimitiveRoot.one (n77_pp_not_dvdR_one hℓ) hp
    · have hρ := Complex.isPrimitiveRoot_exp r (by omega)
      exact n77_pp_noPair hodd h3 hℓ hh hlr hρ (hR h _ hρ) hp
  exact ⟨key.1, key.2, n77_pp_phi_of hp (by omega) key.2⟩

/-- **Corollary 139 (a)** (v272): for `h = r ℓ^a` with `r` odd, `1 ≤ r ≤ 15`, `ℓ` an odd prime
not dividing `r`, `a ≥ 1`, and every primitive `h`-th root of unity `p`, `𝒲_{[h]}(T; p)` has no
zero on `|T| = 1`; also `φ₀(−p) ≠ 0`, `φ₁(−p) ≠ 0`.

Scope: `𝒲_{[h]}(T; p)` is `Z2.zf_W h p T`, `φ₀(−ζ)`, `φ₁(−ζ)` are `Z2.zf_phi0 h ζ`,
`Z2.zf_phi1 h ζ` (as in `N17.n17_corollary127`). Also: there is no pair `T`, `T'` of zeros of
`𝒲_{[h]}(·; p)`, `𝒲_{[h]}(·; p⁻¹)` with `T T' = 1`. Via Theorem 303 and Theorem 304 (which is
the route of v273; the text of v272 argues with the norms `N_r`).

[formalises: v272 Corollary 139 (a)] -/
theorem n77_pp_corollary139a {r ℓ a : ℕ} (hr : Odd r) (hr15 : r ≤ 15) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hlr : ¬ ℓ ∣ r) (ha : 1 ≤ a) {p : ℂ} (hp : IsPrimitiveRoot p (r * ℓ ^ a)) :
    (¬ ∃ T T' : ℂ, Z2.zf_W (r * ℓ ^ a) p T = 0 ∧ Z2.zf_W (r * ℓ ^ a) p⁻¹ T' = 0 ∧ T * T' = 1) ∧
      (∀ T : ℂ, ‖T‖ = 1 → Z2.zf_W (r * ℓ ^ a) p T ≠ 0) ∧
      Z2.zf_phi0 (r * ℓ ^ a) p ≠ 0 ∧ Z2.zf_phi1 (r * ℓ ^ a) p ≠ 0 :=
  n77_pp_noZero_of hr hℓ hℓ2 hlr ha
    (fun h3 _ hρ ↦ n77_pp_t304_le59 hr h3 (by omega) hℓ hℓ2 hlr hρ) hp

end MockTheta.N77
