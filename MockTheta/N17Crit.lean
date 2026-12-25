module

public import MockTheta.N1Cert
public import QSeries.Cyclotomic.ReduceModPrime
import Mathlib.Tactic

/-!
# v261 Theorem 293 for one prime above `ℓ`: the criterion with a factor of `Φ_r` modulo `ℓ`

Let `h = r·ℓ^a` (`ℓ` prime, `r` odd, `h ≥ 3`), `p` a primitive `h`-th root of unity and `g ∈ ℤ[X]`.
Suppose

* `g` has a root `x₀` of order exactly `r` in some field of characteristic `ℓ`, and
* in every commutative ring with `ℓ = 0`, `g(x) = 0`, `xu = 1`, the equations `𝒲_{[r]}(t; x) = 0`
  and `t^{(r−1)/2}𝒲_{[r]}(1/t; u) = 0` force `1 = 0`.

Then `𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1` (`n17_noZero`).

This is the proof of Theorem 293 of v261 with one freedom used that the text does not use: the
prime `𝔓 ∋ ℓ` of the algebraic integers may be chosen, so `p_r` may be reduced to a root of any one
irreducible factor `g` of `Φ_r` modulo `ℓ`, and it is enough that `A_r`, `B_r` are coprime over
`𝔽_ℓ[x]/(g)` for one factor (the text asks for all factors, `ℓ ∤ N_r`). The certificates are
smaller (degree `ord_r(ℓ)` instead of `φ(r)`), and pairs such as `(r, ℓ) = (5, 29)` pass.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.N17

open MockTheta.N1

/-- **Theorem 293** (v261) for one factor `g` of `Φ_r` modulo `ℓ`: if `g` has a root of order `r`
in a field of characteristic `ℓ` and `A_r`, `B_r` have no common root over rings with `ℓ = 0`,
`g(x) = 0`, then `𝒲_{[h]}(T; p) ≠ 0` for `h = rℓ^a ≥ 3`, `r` odd, `|T| = 1` and `p` a primitive
`h`-th root of unity. -/
theorem n17_noZero {r ℓ a : ℕ} (hℓ : ℓ.Prime) (hr : Odd r) (h3 : 3 ≤ r * ℓ ^ a) (g : ℤ[X])
    (hk : ∃ (k : Type) (_ : Field k) (x0 : k), IsPrimitiveRoot x0 r ∧ (ℓ : k) = 0 ∧
      g.eval₂ (Int.castRingHom k) x0 = 0)
    (hC : ∀ (R : Type) [CommRing R] (x u t : R), (ℓ : R) = 0 →
      g.eval₂ (Int.castRingHom R) x = 0 → x * u = 1 → n1_W r x t = 0 → n1_B r u t = 0 →
      (1 : R) = 0)
    {p : ℂ} (hp : IsPrimitiveRoot p (r * ℓ ^ a)) {T : ℂ} (hTn : ‖T‖ = 1) :
    Z2.zf_W (r * ℓ ^ a) p T ≠ 0 := by
  intro hT
  set h := r * ℓ ^ a with hh
  have hr0 : 0 < r := hr.pos
  have hL0 : 0 < ℓ ^ a := pow_pos hℓ.pos a
  have hrh : r ≤ h := Nat.le_mul_of_pos_right r hL0
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by omega)
  obtain ⟨hTi, hTi'⟩ := Z2.zf_circle_int hp h3 hTn hT
  have hT' := Z2.zf_W_conj hpn hTn hT
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hT0 : T ≠ 0 := by rintro rfl; simp at hTn
  obtain ⟨k, _, x0, hx0, hk0, hg0⟩ := hk
  set S := integralClosure ℤ ℂ
  let P : S := ⟨p, hpi⟩
  obtain ⟨D, _, _, f, hℓD, hf⟩ :
      ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (f : S →+* D),
      ((ℓ : D) = 0) ∧ ∀ q : ℤ[X], q.eval₂ (Int.castRingHom k) x0 = 0 →
        q.eval₂ (Int.castRingHom D) (f P) = 0 :=
    QSeries.Cyclotomic.exists_reduction_of_primitiveRoot hℓ hr0 hp hpi hx0 hk0
  let Pi : S := ⟨p⁻¹, hpi'⟩
  let TT : S := ⟨T, hTi⟩
  let Ti : S := ⟨T⁻¹, hTi'⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hPPi : P * Pi = 1 := hval (by simp [P, Pi, mul_inv_cancel₀ hp0])
  have hTTi : TT * Ti = 1 := hval (by simp [TT, Ti, mul_inv_cancel₀ hT0])
  have hWS : n1_W h P TT = 0 := hval (by
    rw [show S.val (n1_W h P TT) = n1_W h p T from n1_W_map S.val.toRingHom h P TT]; exact hT)
  have hWS' : n1_W h Pi Ti = 0 := hval (by
    rw [show S.val (n1_W h Pi Ti) = n1_W h p⁻¹ T⁻¹ from n1_W_map S.val.toRingHom h Pi Ti]
    exact hT')
  -- `Φ_r(f(p)) = 0`, so `f(p)^r = 1`
  have hΦ : n1_ev r (f P) = 0 := by
    refine hf _ ?_
    have := (hx0.isRoot_cyclotomic hr0).eq_zero
    rwa [← map_cyclotomic r (Int.castRingHom k), eval_map] at this
  have hx1 : f P * f Pi = 1 := by rw [← map_mul, hPPi, map_one]
  have hxr : f P ^ r = 1 := n1_pow_eq_one hΦ
  have hur : f Pi ^ r = 1 := by
    have : (f P * f Pi) ^ r = 1 := by rw [hx1, one_pow]
    rwa [mul_pow, hxr, one_mul] at this
  have hA : n1_W r (f P) (f TT) = 0 := by
    obtain ⟨y, hy⟩ := n1_W_sub_dvd P TT hr hrh
    have := congrArg f hy
    rw [map_sub, hWS, map_mul, map_sub, map_pow, map_one, hxr, sub_self, zero_mul, map_zero,
      zero_sub, n1_W_map] at this
    exact neg_eq_zero.1 this
  have hA' : n1_W r (f Pi) (f Ti) = 0 := by
    obtain ⟨y, hy⟩ := n1_W_sub_dvd Pi Ti hr hrh
    have := congrArg f hy
    rw [map_sub, hWS', map_mul, map_sub, map_pow, map_one, hur, sub_self, zero_mul, map_zero,
      zero_sub, n1_W_map] at this
    exact neg_eq_zero.1 this
  have hB : n1_B r (f Pi) (f TT) = 0 := by
    rw [n1_B_eq r (v := f Ti) (by rw [← map_mul, hTTi, map_one]), hA', mul_zero]
  exact zero_ne_one (hC D (f P) (f Pi) (f TT) hℓD (hf g hg0) hx1 hA hB).symm

end MockTheta.N17

end
