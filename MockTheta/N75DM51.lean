module

public import MockTheta.R175T
import Mathlib.Tactic

/-!
# v175 Observation M51 (a) for `N = 2` and `N = 4`

The zeros of `T_s(k; p)` (`rk_Ts`, Lemma P169) at the primitive roots of unity `p` of order
`N = 2` and `N = 4`, for `0 ≤ s < N`: exactly the cases of Theorem 173 (iv), i.e. `s = 0` with
`k` odd, and for `4 ∣ N` also `s = N − 1` with `k ≡ N/2` or `N/2 − 1 mod N`. The values are
computed with the recurrence and the periodicity of Lemma P169.
-/

@[expose] public section

namespace MockTheta.N75

open MockTheta.RK

lemma n75_d_T_mod {p : ℂ} {M : ℕ} (hp : IsPrimitiveRoot p (2 * M)) (hM : 0 < M) (s : ℕ)
    (k : ℤ) : rk_Ts p s k = rk_Ts p s (k % (2 * M : ℕ)) := by
  have hper : Function.Periodic (rk_Ts p s) ((2 * M : ℕ) : ℤ) := fun x ↦
    (lemmaP169.2.2.2 hp hM).1 s x
  have h := hper.sub_zsmul_eq (k / ((2 * M : ℕ) : ℤ)) (x := k)
  rw [Int.emod_def, show ((2 * M : ℕ) : ℤ) * (k / ((2 * M : ℕ) : ℤ)) =
    (k / ((2 * M : ℕ) : ℤ)) • ((2 * M : ℕ) : ℤ) by rw [smul_eq_mul, mul_comm], h]

lemma n75_d_T_rec {p : ℂ} (hp : p ≠ 0) (s : ℕ) (k : ℤ) :
    rk_Ts p (s + 1) k = rk_Ts p s (k - 1) - p ^ (k - 1) * rk_Ts p s (k - 2) :=
  lemmaP169.2.1 hp s k

lemma n75_d_T0 (p : ℂ) (k : ℤ) :
    rk_Ts p 0 k = if Even k then (-1) ^ (k / 2) * p ^ ((k / 2) ^ 2) else 0 :=
  lemmaP169.1 p k

/-- `N = 2`, `p = −1`: `T_s(k) = 0` for `s < 2` exactly when `s = 0` and `k` is odd. -/
lemma n75_d_M51_two {p : ℂ} (hp : IsPrimitiveRoot p 2) (s : ℕ) (hs : s < 2) (k : ℤ) :
    rk_Ts p s k = 0 ↔ s = 0 ∧ k % 2 = 1 := by
  have hp1 : p = -1 := hp.eq_neg_one_of_two_right
  have hp' : IsPrimitiveRoot p (2 * 1) := by simpa using hp
  have hmod : ∀ s : ℕ, ∀ k : ℤ, rk_Ts p s k = rk_Ts p s (k % 2) := fun s k ↦ by
    rw [n75_d_T_mod hp' one_pos]; norm_num
  have hp0 : p ≠ 0 := by rw [hp1]; norm_num
  have t00 : rk_Ts p 0 0 = 1 := by rw [n75_d_T0]; simp
  have t01 : rk_Ts p 0 1 = 0 := by rw [n75_d_T0, ite_eq_right_iff.2 (fun h ↦ absurd h (by decide))]
  have t0m1 : rk_Ts p 0 (-1) = 0 := by rw [hmod]; norm_num [t01]
  have t0m2 : rk_Ts p 0 (-2) = 1 := by rw [hmod]; norm_num [t00]
  have t10 : rk_Ts p 1 0 = 1 := by
    rw [n75_d_T_rec hp0, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num,
      t0m1, t0m2, zpow_neg_one, hp1]
    norm_num
  have t11 : rk_Ts p 1 1 = 1 := by
    rw [n75_d_T_rec hp0, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num,
      t00, t0m1, zpow_zero]
    ring
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have e1 : ((1 : ℂ) = 0) ↔ False := ⟨fun h ↦ one_ne_zero h, False.elim⟩
  interval_cases s <;> rw [hmod] <;> rcases hk with h | h <;> rw [h] <;>
    simp only [t00, t01, t10, t11, e1, true_iff, false_iff] <;>
    first | omega | simp

/-- `N = 4`, `p = ±i`: `T_s(k) = 0` for `s < 4` exactly when `s = 0` and `k` is odd, or `s = 3`
and `k ≡ 1, 2 mod 4`. -/
lemma n75_d_M51_four {p : ℂ} (hp : IsPrimitiveRoot p 4) (s : ℕ) (hs : s < 4) (k : ℤ) :
    rk_Ts p s k = 0 ↔ (s = 0 ∧ k % 2 = 1) ∨ (s = 3 ∧ (k % 4 = 1 ∨ k % 4 = 2)) := by
  have hp' : IsPrimitiveRoot p (2 * 2) := by simpa using hp
  have hmod : ∀ s : ℕ, ∀ k : ℤ, rk_Ts p s k = rk_Ts p s (k % 4) := fun s k ↦ by
    rw [n75_d_T_mod hp' two_pos]; norm_num
  have hp0 : p ≠ 0 := hp.ne_zero (by norm_num)
  have hp2 : p ^ 2 = -1 := by
    have h4 : (p ^ 2) * (p ^ 2) = 1 := by rw [← pow_add]; exact hp.pow_eq_one
    have h2 : p ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    rcases mul_self_eq_one_iff.1 h4 with h | h
    · exact absurd h h2
    · exact h
  have hinv : p⁻¹ = -p := by
    have h : p * (-p) = 1 := by linear_combination (-1 : ℂ) * hp2
    exact (eq_inv_of_mul_eq_one_right h).symm
  have hm : ∀ s : ℕ, ∀ k : ℤ, rk_Ts p s (k - 4) = rk_Ts p s k := fun s k ↦ by
    rw [hmod s (k - 4), hmod s k]; congr 1; omega
  -- `s = 0`
  have t00 : rk_Ts p 0 0 = 1 := by rw [n75_d_T0]; simp
  have t01 : rk_Ts p 0 1 = 0 := by rw [n75_d_T0, ite_eq_right_iff.2 (fun h ↦ absurd h (by decide))]
  have t02 : rk_Ts p 0 2 = -p := by rw [n75_d_T0]; norm_num
  have t03 : rk_Ts p 0 3 = 0 := by rw [n75_d_T0, ite_eq_right_iff.2 (fun h ↦ absurd h (by decide))]
  have t0m1 : rk_Ts p 0 (-1) = 0 := by rw [← t03, ← hm 0 3]; norm_num
  have t0m2 : rk_Ts p 0 (-2) = -p := by rw [← t02, ← hm 0 2]; norm_num
  -- the recurrence at `k = 0, 1, 2, 3`
  have r0 : ∀ s : ℕ, rk_Ts p (s + 1) 0 = rk_Ts p s (-1) - p⁻¹ * rk_Ts p s (-2) := fun s ↦ by
    rw [n75_d_T_rec hp0, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num,
      zpow_neg_one]
  have r1 : ∀ s : ℕ, rk_Ts p (s + 1) 1 = rk_Ts p s 0 - rk_Ts p s (-1) := fun s ↦ by
    rw [n75_d_T_rec hp0, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num,
      zpow_zero, one_mul]
  have r2 : ∀ s : ℕ, rk_Ts p (s + 1) 2 = rk_Ts p s 1 - p * rk_Ts p s 0 := fun s ↦ by
    rw [n75_d_T_rec hp0, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num,
      zpow_one]
  have r3 : ∀ s : ℕ, rk_Ts p (s + 1) 3 = rk_Ts p s 2 - p * p * rk_Ts p s 1 := fun s ↦ by
    rw [n75_d_T_rec hp0, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num,
      zpow_two]
  -- `s = 1`
  have t10 : rk_Ts p 1 0 = 1 := by
    rw [r0, t0m1, t0m2, hinv]; linear_combination (-1 : ℂ) * hp2
  have t11 : rk_Ts p 1 1 = 1 := by rw [r1, t00, t0m1]; ring
  have t12 : rk_Ts p 1 2 = -p := by rw [r2, t01, t00]; ring
  have t13 : rk_Ts p 1 3 = -p := by rw [r3, t02, t01]; ring
  have t1m1 : rk_Ts p 1 (-1) = -p := by rw [← t13, ← hm 1 3]; norm_num
  have t1m2 : rk_Ts p 1 (-2) = -p := by rw [← t12, ← hm 1 2]; norm_num
  -- `s = 2`
  have t20 : rk_Ts p 2 0 = 1 - p := by
    rw [r0, t1m1, t1m2, hinv]; linear_combination (-1 : ℂ) * hp2
  have t21 : rk_Ts p 2 1 = 1 + p := by rw [r1, t10, t1m1]; ring
  have t22 : rk_Ts p 2 2 = 1 - p := by rw [r2, t11, t10]; ring
  have t23 : rk_Ts p 2 3 = 1 - p := by
    rw [r3, t12, t11]; linear_combination (-1 : ℂ) * hp2
  have t2m1 : rk_Ts p 2 (-1) = 1 - p := by rw [← t23, ← hm 2 3]; norm_num
  have t2m2 : rk_Ts p 2 (-2) = 1 - p := by rw [← t22, ← hm 2 2]; norm_num
  -- `s = 3`
  have t30 : rk_Ts p 3 0 = 2 := by
    rw [r0, t2m1, t2m2, hinv]; linear_combination (-1 : ℂ) * hp2
  have t31 : rk_Ts p 3 1 = 0 := by rw [r1, t20, t2m1]; ring
  have t32 : rk_Ts p 3 2 = 0 := by rw [r2, t21, t20]; linear_combination hp2
  have t33 : rk_Ts p 3 3 = 2 := by
    rw [r3, t22, t21]; linear_combination (-(1 + p)) * hp2
  have e1 : ((1 : ℂ) = 0) ↔ False := ⟨fun h ↦ one_ne_zero h, False.elim⟩
  have e2 : ((2 : ℂ) = 0) ↔ False := ⟨fun h ↦ two_ne_zero h, False.elim⟩
  have e3 : (-p = 0) ↔ False := ⟨fun h ↦ hp0 (neg_eq_zero.1 h), False.elim⟩
  have e4 : ((1 : ℂ) - p = 0) ↔ False := ⟨fun h ↦ by
    have : p = 1 := by linear_combination -h
    rw [this] at hp2; norm_num at hp2, False.elim⟩
  have e5 : ((1 : ℂ) + p = 0) ↔ False := ⟨fun h ↦ by
    have : p = -1 := by linear_combination h
    rw [this] at hp2; norm_num at hp2, False.elim⟩
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  interval_cases s <;> rw [hmod] <;> rcases hk with h | h | h | h <;> rw [h] <;>
    simp only [t00, t01, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33,
      e1, e2, e3, e4, e5, true_iff, false_iff] <;>
      first | omega | (simp; omega) | simp

/-- **Observation M51** (a) of v175 for `N = 2` and `N = 4`: at a primitive root of unity `p` of
order `N` (so at `ζ̄` for every primitive `ζ` of that order), for `0 ≤ s < N`, `T_s(k; p) = 0`
exactly in the cases of Theorem 173 (iv): `s = 0` with `k` odd, and for `N = 4` also `s = 3` with
`k ≡ 1, 2 mod 4`.

Scope: over `ℂ`; `T_s(k; p) = rk_Ts p s k` of Lemma P169; the pairs `(i, j)` of Theorem 173 (iv)
correspond to `k = −i`, `s ≡ −(i + j) mod N`. Not formalised: the orders `6 ≤ N ≤ 120` (the
exact computation in `ℤ[ζ_N]`), the census list of zeros (d1243, d1187, …), parts (b) and (c).
[formalises: v175 Observation M51 (a for N = 2 and N = 4)] -/
theorem n75_d_obsM51 :
    (∀ p : ℂ, IsPrimitiveRoot p 2 → ∀ s : ℕ, s < 2 → ∀ k : ℤ,
      rk_Ts p s k = 0 ↔ s = 0 ∧ k % 2 = 1) ∧
    (∀ p : ℂ, IsPrimitiveRoot p 4 → ∀ s : ℕ, s < 4 → ∀ k : ℤ,
      rk_Ts p s k = 0 ↔ (s = 0 ∧ k % 2 = 1) ∨ (s = 3 ∧ (k % 4 = 1 ∨ k % 4 = 2))) :=
  ⟨fun _ hp s hs k ↦ n75_d_M51_two hp s hs k, fun _ hp s hs k ↦ n75_d_M51_four hp s hs k⟩

end MockTheta.N75
