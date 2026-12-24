module

public import MockTheta.Z3T267
public import MockTheta.Z2Cor99
import Mathlib.Tactic

/-!
# v246 Theorem 267 with the equivalence of Observation M97

For an odd prime power `m = p^a` and `ζ = e^{2πih/m}`, `gcd(h, m) = 1`: on `|z| = 1` with
`|w| < 1`, `A(h/m; z) = 0` iff `p = 5` and (`z = 1`, `h ≡ ±2`) or (`z = ζ`, `h ≡ ±1 (mod 5)`).
The direction "⇒ `z ∈ {1, ζ}`" is `theorem267`; at `z = 1` and `z = ζ` the saddle is `w = 1/φ`,
the vanishing does not depend on the root `y`, and Corollary 99 (c) gives the classes of `h`.
-/

@[expose] public section

open Polynomial Finset MockTheta.Z2

noncomputable section

namespace MockTheta.Z3

/-- `c_r` at `z = ζ^j` is `ζ^{jr} c_r` at `z = 1`. -/
lemma z3_cc_pow (ζ y : ℂ) (j r : ℕ) : zf_cc ζ (ζ ^ j) y r = ζ ^ (j * r) * zf_cc ζ 1 y r := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih =>
    simp only [zf_cc, ih, mul_add, mul_one, pow_add]
    ring

/-- `A(h/m; ζ^j) = W_0(ζ^j) = W_j(1)`. -/
lemma z3_Wc_pow (m : ℕ) (ζ y : ℂ) (j : ℕ) : zf_Wc m ζ (ζ ^ j) y 0 = zf_Wc m ζ 1 y j := by
  simp only [zf_Wc, zero_mul, zpow_zero, mul_one, z3_cc_pow]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm, ← zpow_natCast, Nat.cast_mul]

/-- On `w² + w = 1`, `|w| < 1` is the saddle `w = 1/φ`. -/
lemma z3_w_eq {w : ℂ} (hw : w ^ 2 + w = 1) (hw1 : ‖w‖ < 1) : w = zf_wφ := by
  have hφ := zf_wφ_eq 1
  rw [one_pow, inv_one] at hφ
  have hf : (w - zf_wφ) * (w + 1 + zf_wφ) = 0 := by linear_combination hw - hφ
  rcases mul_eq_zero.1 hf with h | h
  · linear_combination h
  · exfalso
    have he : w = -(1 + (zf_wφ : ℂ)) := by linear_combination h
    have hp := zf_wφ_pos
    rw [he, norm_neg, show (1 + (zf_wφ : ℂ)) = ((1 + zf_wφ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hw1
    linarith

/-- At `z = 1`, `w = 1/φ`, the vanishing of `W₀` and `W₁` does not depend on the root `y`. -/
lemma z3_W_y {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {y y0 : ℂ}
    (hy : y ^ m = zf_wφ) (hy0 : y0 ^ m = zf_wφ) :
    (zf_Wc m ζ 1 y 0 = 0 ↔ zf_Wc m ζ 1 y0 0 = 0) ∧
      (zf_Wc m ζ 1 y 1 = 0 ↔ zf_Wc m ζ 1 y0 1 = 0) := by
  have hw := zf_wφ_eq m
  refine ⟨(zf_thm245_c hζ hodd hw one_ne_zero hy zf_two_w_ne).1.trans
    (zf_thm245_c hζ hodd hw one_ne_zero hy0 zf_two_w_ne).1.symm, ?_⟩
  obtain ⟨y', hy'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 - (zf_wφ : ℂ)) hodd.pos
  exact (zf_thm245_e hζ hodd hw one_ne_zero hy zf_two_w_ne hy').trans
    (zf_thm245_e hζ hodd hw one_ne_zero hy0 zf_two_w_ne hy').symm

/-- The converse of M97 (a) with the classes of `h mod 5` (Corollary 99 (c)): if the zeros of
`A(h/m; z)` on `|z| = 1` with `|w| < 1` lie in `{1, ζ}`, they are exactly `z = 1` for `5 ∣ m`,
`h ≡ ±2` and `z = ζ` for `5 ∣ m`, `h ≡ ±1 (mod 5)`. -/
lemma z3_M97_iff {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)))
    (hA : ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
      zf_Wc m ζ z y 0 = 0 → z = 1 ∨ z = ζ)
    {z w y : ℂ} (hz : ‖z‖ = 1) (hw : w ^ 2 + w = (z ^ m)⁻¹) (hy : y ^ m = w) (hw1 : ‖w‖ < 1) :
    zf_Wc m ζ z y 0 = 0 ↔ m % 5 = 0 ∧
      ((z = 1 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (z = ζ ∧ (h % 5 = 1 ∨ h % 5 = 4))) := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  set y0 : ℝ := zf_wφ ^ ((m : ℝ)⁻¹) with hy0d
  have hy0p : 0 < y0 := Real.rpow_pos_of_pos zf_wφ_pos _
  have hy0 : y0 ^ m = zf_wφ := Real.rpow_inv_natCast_pow zf_wφ_pos.le hm.ne'
  have hy0c : (y0 : ℂ) ^ m = zf_wφ := by exact_mod_cast hy0
  have c1 := zf_cor99_c1 hodd hcop hζd hy0p hy0
  have c2 := zf_cor99_c2 hodd hcop hζd hy0
  -- the two candidate points
  have k1 : z = 1 → (zf_Wc m ζ z y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) := by
    rintro rfl
    rw [one_pow, inv_one] at hw
    have hwe := z3_w_eq hw hw1
    rw [hwe] at hy
    rw [(z3_W_y hζ hodd hy hy0c).1, c1]
  have k2 : z = ζ → (zf_Wc m ζ z y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 1 ∨ h % 5 = 4)) := by
    rintro rfl
    rw [hζ.pow_eq_one, inv_one] at hw
    have hwe := z3_w_eq hw hw1
    rw [hwe] at hy
    have e1 := z3_Wc_pow m z y 1
    rw [pow_one, Nat.cast_one] at e1
    rw [e1, (z3_W_y hζ hodd hy hy0c).2, c2]
  constructor
  · intro hW
    rcases hA hz hw hy hw1 hW with e | e
    · obtain ⟨h0, hh⟩ := (k1 e).1 hW
      exact ⟨h0, Or.inl ⟨e, hh⟩⟩
    · obtain ⟨h0, hh⟩ := (k2 e).1 hW
      exact ⟨h0, Or.inr ⟨e, hh⟩⟩
  · rintro ⟨h0, ⟨e, hh⟩ | ⟨e, hh⟩⟩
    · exact (k1 e).2 ⟨h0, hh⟩
    · exact (k2 e).2 ⟨h0, hh⟩

/-- M97 (b) as an equivalence, from `z3_M97_iff` at `z = ζ^j`. -/
lemma z3_M97b_iff {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hm1 : 1 < m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)))
    (hA : ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
      zf_Wc m ζ z y 0 = 0 → z = 1 ∨ z = ζ)
    (j : ℕ) {w y : ℂ} (hw : w ^ 2 + w = ((ζ ^ j) ^ m)⁻¹) (hy : y ^ m = w) (hw1 : ‖w‖ < 1) :
    zf_Wc m ζ (ζ ^ j) y 0 = 0 ↔ m % 5 = 0 ∧
      ((j % m = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (j % m = 1 ∧ (h % 5 = 1 ∨ h % 5 = 4))) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m (by omega) hcop
  have hn : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
  have hred : ζ ^ j = ζ ^ (j % m) := by
    conv_lhs => rw [← Nat.mod_add_div j m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have e0 : ζ ^ j = 1 ↔ j % m = 0 := by
    rw [hred]
    exact ⟨fun h ↦ hζ.pow_inj (Nat.mod_lt _ (by omega)) (by omega) (h.trans (pow_zero ζ).symm),
      fun h ↦ by rw [h, pow_zero]⟩
  have e1 : ζ ^ j = ζ ↔ j % m = 1 := by
    rw [hred]
    exact ⟨fun h ↦ hζ.pow_inj (Nat.mod_lt _ (by omega)) hm1 (h.trans (pow_one ζ).symm),
      fun h ↦ by rw [h, pow_one]⟩
  rw [z3_M97_iff hodd hcop hζd hA hn hw hy hw1, e0, e1]

/-- **Theorem 267** (v246), with the equivalence of Observation M97. Let `m = p^a` be an odd prime
power, `ζ` a primitive `m`-th root of unity, `η = ζ^{(m+1)/2}`. Then `gcd(Q_m, Q*_m)` is `u + 1`
for `m = 3` (`Q_3 = Q*_3 = u + 1`), `(u − η)(u − η⁻¹)` for `p = 5` (`Q_m = (u − η)(u − η⁻¹)G`,
`Q*_m = (u − η)(u − η⁻¹)G*`, `G ⟂ G*`), and `1` for `p ≥ 7` or `p = 3`, `a ≥ 2`. Consequently
Observation M97 (a) and (b) hold for every odd prime power `m`: for `ζ = e^{2πih/m}`,
`gcd(h, m) = 1`, on `|z| = 1` with `|w| < 1`, `A(h/m; z) = 0` if and only if `p = 5` and either
(`z = 1`, `h ≡ ±2 (mod 5)`) or (`z = ζ`, `h ≡ ±1 (mod 5)`); and `W_j = A(h/m; ζ^j) = 0` if and only
if `p = 5` and either (`j ≡ 0 (mod m)`, `h ≡ ±2`) or (`j ≡ 1 (mod m)`, `h ≡ ±1`).

Scope: over `ℂ`. Dictionary: `A(h/m; z)` is `zf_Wc m ζ z y 0`, the sum `W₀ = Σ_{r<m} c_r` of
Theorem 245 at the cyclic data `w² + w = z^{−m}`, `y^m = w` (whether it vanishes does not
depend on the root `y`); `W_j = A(h/m; ζ^j)` is `zf_Wc m ζ (ζ^j) y 0`, which equals `W_j` at
`z = 1` (`z3_Wc_pow`). `j ∈ ℕ` covers `j ∈ ℤ`. The direction "`W_j = 0` ⇒ `p = 5`, `j ≡ 0, 1`"
is also kept without `|w| < 1` (either saddle). The gcd for `p = 5` is
the coprime-cofactor decomposition; the proof uses no Newton polygons but reduces rescaled roots
`(u ∓ 1)/ϖ^{p−1}`, `ϖ^p = ζ − 1`, modulo a prime of `ℤ̄` above `p`; the classes of `h` come from
Corollary 99 (c) (`corollary99_abcd`).
[formalises: v246 Theorem 267] -/
theorem theorem267_full :
    ((∀ {ζ : ℂ}, IsPrimitiveRoot ζ 3 → zf_Q 3 ζ = X + 1 ∧ zf_Qs 3 ζ = X + 1) ∧
    (∀ {a : ℕ}, 1 ≤ a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (5 ^ a) → ∃ G Gs : ℂ[X],
      zf_Q (5 ^ a) ζ = (X - C (ζ ^ ((5 ^ a + 1) / 2))) * (X - C (ζ ^ ((5 ^ a + 1) / 2))⁻¹) * G ∧
      zf_Qs (5 ^ a) ζ = (X - C (ζ ^ ((5 ^ a + 1) / 2))) *
        (X - C (ζ ^ ((5 ^ a + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs) ∧
    (∀ {p a : ℕ}, p.Prime → 7 ≤ p ∨ (p = 3 ∧ 2 ≤ a) → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a) →
      IsCoprime (zf_Q (p ^ a) ζ) (zf_Qs (p ^ a) ζ)) ∧
    (∀ {p a : ℕ}, p.Prime → p ≠ 2 → 1 ≤ a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a) →
      (∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w → ‖w‖ < 1 →
        zf_Wc (p ^ a) ζ z y 0 = 0 → p = 5 ∧ (z = 1 ∨ z = ζ)) ∧
      (∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w →
        zf_Wc (p ^ a) ζ (ζ ^ j) y 0 = 0 → p = 5 ∧ (j % p ^ a = 0 ∨ j % p ^ a = 1)))) ∧
    (∀ {p a h : ℕ}, p.Prime → p ≠ 2 → 1 ≤ a → h.Coprime (p ^ a) → ∀ {ζ : ℂ},
      ζ = Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / ((p ^ a : ℕ) : ℂ))) →
      (∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w → ‖w‖ < 1 →
        (zf_Wc (p ^ a) ζ z y 0 = 0 ↔ p = 5 ∧
          ((z = 1 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (z = ζ ∧ (h % 5 = 1 ∨ h % 5 = 4))))) ∧
      (∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w → ‖w‖ < 1 →
        (zf_Wc (p ^ a) ζ (ζ ^ j) y 0 = 0 ↔ p = 5 ∧
          ((j % p ^ a = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨
            (j % p ^ a = 1 ∧ (h % 5 = 1 ∨ h % 5 = 4)))))) := by
  refine ⟨theorem267, fun {p a h} hp hp2 ha hcop ζ hζd ↦ ?_⟩
  have hmodd : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hm1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  have hζ : IsPrimitiveRoot ζ (p ^ a) :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h _ (by omega) hcop
  have hA : ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w →
      ‖w‖ < 1 → zf_Wc (p ^ a) ζ z y 0 = 0 → z = 1 ∨ z = ζ := fun hz hw hy hw1 hW ↦
    ((theorem267.2.2.2 hp hp2 ha hζ).1 hz hw hy hw1 hW).2
  have h5 : p ^ a % 5 = 0 ↔ p = 5 := by
    constructor
    · intro h0
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1
        (Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))).symm
    · rintro rfl
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
  refine ⟨fun hz hw hy hw1 ↦ ?_, fun j w y hw hy hw1 ↦ ?_⟩
  · rw [z3_M97_iff hmodd hcop hζd hA hz hw hy hw1, h5]
  · rw [z3_M97b_iff hmodd hm1 hcop hζd hA j hw hy hw1, h5]

end MockTheta.Z3
