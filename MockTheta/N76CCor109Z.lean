module

public import MockTheta.N76CCor109a
public import MockTheta.N76CCor109b
public import MockTheta.N76CCor109c
public import MockTheta.N76CCor109d
public import MockTheta.N76CCor109e
public import MockTheta.Z3M97
import Mathlib.Tactic

/-!
# v246 Corollary 109 and v234 Observation M97

* `n76_corollary109`: `(★)` for every odd `3 ≤ m ≤ 501` and every primitive `m`-th root of
  unity `ζ`, from the kernel certificates `n76_c109_ra`, …, `n76_c109_re` and
  `n76_c109_star`; and, in consequence, Observation M97 (a), (b) of v234 for these `m`;
* `n76_cm97`: Observation M97 of v234 for odd prime powers, `m = 5p^a`, `3p^a` (`p ≥ 7`;
  Theorems 267, 268 of v246), (b) for `5 ∤ m` (Theorem 268 (1)), and every odd
  `3 ≤ m ≤ 501` (Corollary 109); this contains the numerical ranges `m ≤ 27` of (a) and
  `m ≤ 99` of (b). (First version by helper N76B, extended here by Corollary 109.)
-/

@[expose] public section

open Polynomial Finset MockTheta.Z2 MockTheta.Z3

namespace MockTheta.N76

/-- Every odd `5 ≤ m ≤ 501` has a certificate. -/
theorem n76_c109_cert_all {m : ℕ} (hodd : Odd m) (h5 : 5 ≤ m) (h501 : m ≤ 501) :
    ∃ p q : ℕ, p.Prime ∧ n76_c109_chk m p q = true := by
  obtain ⟨k, hk⟩ := hodd
  rcases Nat.lt_or_ge m 297 with h | h
  · exact n76_c109_ra m ⟨k, hk⟩ h5 (by omega)
  rcases Nat.lt_or_ge m 371 with h' | h'
  · exact n76_c109_rb m ⟨k, hk⟩ h (by omega)
  rcases Nat.lt_or_ge m 421 with h'' | h''
  · exact n76_c109_rc m ⟨k, hk⟩ (by omega) (by omega)
  rcases Nat.lt_or_ge m 461 with h''' | h'''
  · exact n76_c109_rd m ⟨k, hk⟩ (by omega) (by omega)
  · exact n76_c109_re m ⟨k, hk⟩ h''' h501

/-- `(★)` for odd `5 ≤ m ≤ 501`. -/
theorem n76_c109_star_le {m : ℕ} (hodd : Odd m) (h5 : 5 ≤ m) (h501 : m ≤ 501) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    (¬ 5 ∣ m → IsCoprime (zf_Q m ζ) (zf_Qs m ζ)) ∧
    (5 ∣ m → ∃ G Gs : ℂ[X],
      zf_Q m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * G ∧
      zf_Qs m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * Gs ∧
      IsCoprime G Gs) := by
  obtain ⟨p, q, hp, hc⟩ := n76_c109_cert_all hodd h5 h501
  have : Fact p.Prime := ⟨hp⟩
  exact n76_c109_star hodd hc hζ

/-- `(★)` puts the zeros of `A(h/m; z)` on `|z| = 1` into `{1, ζ}` (any saddle `w`), as in
the proof of `zf_M97_5`. -/
lemma n76_c109_hA {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m)
    (h1 : ¬ 5 ∣ m → IsCoprime (zf_Q m ζ) (zf_Qs m ζ))
    (h2 : 5 ∣ m → ∃ G Gs : ℂ[X],
      zf_Q m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * G ∧
      zf_Qs m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * Gs ∧
      IsCoprime G Gs)
    {z w y : ℂ} (hz : ‖z‖ = 1) (hw : w ^ 2 + w = (z ^ m)⁻¹) (hy : y ^ m = w)
    (hW : zf_Wc m ζ z y 0 = 0) : z = 1 ∨ z = ζ := by
  have h0 : ζ ≠ 0 := hζ.ne_zero hodd.pos.ne'
  have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz; exact zero_ne_one hz
  obtain ⟨hQ, hQs⟩ := (zf_P334_1 hζ hodd).2.2.2 hz hw hy hW
  set η := ζ ^ ((m + 1) / 2)
  by_cases h5 : 5 ∣ m
  · obtain ⟨G, Gs, hG, hGs, hc⟩ := h2 h5
    have hη0 : η ≠ 0 := pow_ne_zero _ h0
    rw [hG] at hQ
    rw [hGs] at hQs
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hQ hQs
    have hF : (η / z - η) * (η / z - η⁻¹) = 0 := by
      by_contra hF
      obtain ⟨u, v, huv⟩ := hc
      have e := congrArg (eval (η / z)) huv
      rw [eval_add, eval_mul, eval_mul, (mul_eq_zero.1 hQ).resolve_left hF,
        (mul_eq_zero.1 hQs).resolve_left hF, mul_zero, mul_zero, add_zero, eval_one] at e
      exact zero_ne_one e
    rcases mul_eq_zero.1 hF with h | h
    · left
      have : η / z = η := by linear_combination h
      have h' := (div_eq_iff hz0).1 this
      exact (mul_left_cancel₀ hη0 (by linear_combination -h') : z = 1)
    · right
      have hηη : η * η = ζ := by
        rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by obtain ⟨d, hd⟩ := hodd; omega,
          pow_succ, hζ.pow_eq_one, one_mul]
      have : η / z = η⁻¹ := by linear_combination h
      have h' := (div_eq_iff hz0).1 this
      have hi := mul_inv_cancel₀ hη0
      linear_combination (-η) * h' - z * hi + hηη
  · exfalso
    obtain ⟨u, v, huv⟩ := h1 h5
    have e := congrArg (eval (η / z)) huv
    rw [eval_add, eval_mul, eval_mul, hQ, hQs, mul_zero, mul_zero, add_zero, eval_one] at e
    exact zero_ne_one e

/-- The odd `m` covered by Theorems 267, 268 of v246: odd prime powers, `5p^a`, `3p^a`
(`p ≥ 7` prime, `a ≥ 1`). -/
def n76_cm97_cls (m : ℕ) : Prop :=
  (∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ a ∧ m = p ^ a) ∨
    ∃ p a : ℕ, p.Prime ∧ 7 ≤ p ∧ 0 < a ∧ (m = p ^ a * 5 ∨ m = p ^ a * 3)

/-- For `m` in the class, the zeros of `A(h/m; z)` on `|z| = 1` with `|w| < 1` lie in `{1, ζ}`. -/
lemma n76_cm97_hA_cls {m : ℕ} (hc : n76_cm97_cls m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {z w y : ℂ} (hz : ‖z‖ = 1) (hw : w ^ 2 + w = (z ^ m)⁻¹) (hy : y ^ m = w) (hw1 : ‖w‖ < 1)
    (hW : zf_Wc m ζ z y 0 = 0) : z = 1 ∨ z = ζ := by
  rcases hc with ⟨p, a, hp, hp2, ha, rfl⟩ | ⟨p, a, hp, hp7, ha, rfl | rfl⟩
  · exact ((theorem267_full.1.2.2.2 hp hp2 ha hζ).1 hz hw hy hw1 hW).2
  · exact (theorem268.2.2.1 hp hp7 ha hζ).1 hz hw hy hW
  · exact absurd hW (theorem268.2.2.2.2.1 hp hp7 ha hζ hz hw hy hw1)

/-- For odd `3 ≤ m ≤ 501` the zeros of `A(h/m; z)` on `|z| = 1` with `|w| < 1` lie in
`{1, ζ}` (`m = 3` by Theorem 267, `m ≥ 5` by `(★)`). -/
lemma n76_cm97_hA_le {m : ℕ} (hodd : Odd m) (h3 : 3 ≤ m) (h501 : m ≤ 501) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {z w y : ℂ} (hz : ‖z‖ = 1) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hy : y ^ m = w) (hw1 : ‖w‖ < 1) (hW : zf_Wc m ζ z y 0 = 0) : z = 1 ∨ z = ζ := by
  rcases Nat.lt_or_ge m 5 with h | h
  · have hm : m = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
    subst hm
    exact n76_cm97_hA_cls (Or.inl ⟨3, 1, Nat.prime_three, by norm_num, le_rfl, rfl⟩) hζ hz hw hy
      hw1 hW
  · obtain ⟨h1, h2⟩ := n76_c109_star_le hodd h h501 hζ
    exact n76_c109_hA hζ hodd h1 h2 hz hw hy hW

/-- **Corollary 109** (v246). For every odd `3 ≤ m ≤ 501` and every primitive `m`-th root of
unity `ζ`, `(★)` holds: `gcd(Q_m, Q*_m) = u + 1` for `m = 3`, `(u − η)(u − η^{−1})` for `5 ∣ m`
(`η = ζ^{(m+1)/2}`), and `1` otherwise. In particular Observation M97 (a) and (b) of v234 hold
for all odd `3 ≤ m ≤ 501`: for `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, on `|z| = 1` with `|w| < 1`,
`A(h/m; z) = 0` iff `5 ∣ m` and (`z = 1`, `h ≡ ±2`) or (`z = ζ`, `h ≡ ±1 (mod 5)`), and
`W_j = A(h/m; ζ^j) = 0` iff `5 ∣ m` and (`j ≡ 0`, `h ≡ ±2`) or (`j ≡ 1 (mod m)`, `h ≡ ±1`).

Scope: over `ℂ`; a gcd statement `gcd(A, B) = F` is stated as in `theorem268`: `A = F G`,
`B = F G*`, `G ⟂ G*` (for `F = 1`: `A ⟂ B`; for `m = 3`: `Q_3 = Q*_3 = u + 1`). The
certificates: for each odd `5 ≤ m ≤ 501` a prime `p > m` and `q` of order `m` mod `p` with a
Bézout identity `s Q_m + t Q*_m = F_m` in `𝔽_p[u]` checked by `decide +kernel`
(`n76_c109_chk`, files `N76CCor109a`–`e`); the text's search over `p ≡ 1 (mod m)` is replaced
by the stored pairs `(p, q)`, and its resultant argument by the Bézout identity, lifted through
a prime of the algebraic integers above `p` with `ζ ≡ q` (`n76_c109_star`). M97 is as in
`theorem267_full`: `A(h/m; z)` is `zf_Wc m ζ z y 0` at the cyclic data `w² + w = z^{−m}`,
`y^m = w`, `W_j` is `zf_Wc m ζ (ζ^j) y 0`, `j ∈ ℕ`.
[formalises: v246 Corollary 109] -/
theorem n76_corollary109 :
    (∀ {ζ : ℂ}, IsPrimitiveRoot ζ 3 → zf_Q 3 ζ = X + 1 ∧ zf_Qs 3 ζ = X + 1) ∧
    (∀ {m : ℕ}, Odd m → 5 ≤ m → m ≤ 501 → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ m →
      (¬ 5 ∣ m → IsCoprime (zf_Q m ζ) (zf_Qs m ζ)) ∧
      (5 ∣ m → ∃ G Gs : ℂ[X],
        zf_Q m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * G ∧
        zf_Qs m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * Gs ∧
        IsCoprime G Gs)) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 3 ≤ m → m ≤ 501 → h.Coprime m →
      ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) →
      ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
        (zf_Wc m ζ z y 0 = 0 ↔ m % 5 = 0 ∧
          ((z = 1 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (z = ζ ∧ (h % 5 = 1 ∨ h % 5 = 4))))) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 3 ≤ m → m ≤ 501 → h.Coprime m →
      ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) →
      ∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
        (zf_Wc m ζ (ζ ^ j) y 0 = 0 ↔ m % 5 = 0 ∧
          ((j % m = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (j % m = 1 ∧ (h % 5 = 1 ∨ h % 5 = 4))))) := by
  refine ⟨fun hζ ↦ theorem267_full.1.1 hζ, fun hodd h5 h501 _ hζ ↦ n76_c109_star_le hodd h5 h501 hζ,
    fun {m h ζ} hodd h3 h501 hcop hζd z w y hz hw hy hw1 ↦ ?_,
    fun {m h ζ} hodd h3 h501 hcop hζd j w y hw hy hw1 ↦ ?_⟩
  · have hζ : IsPrimitiveRoot ζ m :=
      hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
    exact z3_M97_iff hodd hcop hζd (fun hz hw hy hw1 hW ↦ n76_cm97_hA_le hodd h3 h501 hζ hz hw hy
      hw1 hW) hz hw hy hw1
  · have hζ : IsPrimitiveRoot ζ m :=
      hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
    exact z3_M97b_iff hodd (by omega) hcop hζd (fun hz hw hy hw1 hW ↦ n76_cm97_hA_le hodd h3 h501
      hζ hz hw hy hw1 hW) j hw hy hw1

/-- **Observation M97** of v234. Let `m ≥ 3` be odd, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`, and
`A(h/m; z) = W₀` at the cyclic data `w² + w = z^{−m}`, `y^m = w`.
(a) For odd `3 ≤ m ≤ 27` (and more generally for odd `m ≤ 501`, odd prime powers, and `m = 5p^a`,
`3p^a` with `p ≥ 7` prime): on `|z| = 1` with `|w| < 1`, `A(h/m; z) = 0` iff `5 ∣ m` and
(`z = 1`, `h ≡ ±2`) or (`z = ζ`, `h ≡ ±1 (mod 5)`).
(b) For odd `3 ≤ m ≤ 99` (and more generally for `m` as in (a) or `5 ∤ m`): `W_j = A(h/m; ζ^j)`
(with `|w| < 1`) vanishes iff `5 ∣ m` and (`j ≡ 0`, `h ≡ ±2`) or (`j ≡ 1 (mod m)`,
`h ≡ ±1 (mod 5)`), the zeros of Corollary 99 (c).

Scope: the observation is numerical (odd `m ≤ 27` in (a), `m ≤ 99` in (b)); here it is proved
for the classes above, the proved part named in the text: Theorems 267, 268 and Corollary 109 of
v246 (`n76_corollary109`). The zero counts (32 in (a), 344 in (b)) follow from the
characterisation but are not counted, and the remark on the root with `|w| = 1` at `m = 3` is
not treated. `A(h/m; z)` is `zf_Wc m ζ z y 0`, `W_j` is `zf_Wc m ζ (ζ^j) y 0`, `j ∈ ℕ`.
[formalises: v234 Observation M97 (a and b, without the zero counts)] -/
theorem n76_cm97 :
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → (n76_cm97_cls m ∨ (3 ≤ m ∧ m ≤ 501)) → h.Coprime m →
      ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) →
      ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
        (zf_Wc m ζ z y 0 = 0 ↔ m % 5 = 0 ∧
          ((z = 1 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (z = ζ ∧ (h % 5 = 1 ∨ h % 5 = 4))))) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 1 < m → (n76_cm97_cls m ∨ ¬ 5 ∣ m ∨ m ≤ 501) →
      h.Coprime m → ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) →
      ∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
        (zf_Wc m ζ (ζ ^ j) y 0 = 0 ↔ m % 5 = 0 ∧
          ((j % m = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (j % m = 1 ∧ (h % 5 = 1 ∨ h % 5 = 4))))) := by
  have hA : ∀ {m : ℕ} {ζ : ℂ}, Odd m → (n76_cm97_cls m ∨ (3 ≤ m ∧ m ≤ 501)) →
      IsPrimitiveRoot ζ m → ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w →
        ‖w‖ < 1 → zf_Wc m ζ z y 0 = 0 → z = 1 ∨ z = ζ := by
    intro m ζ hodd hc hζ z w y hz hw hy hw1 hW
    rcases hc with hc | ⟨h3, h501⟩
    · exact n76_cm97_hA_cls hc hζ hz hw hy hw1 hW
    · exact n76_cm97_hA_le hodd h3 h501 hζ hz hw hy hw1 hW
  refine ⟨fun {m h ζ} hodd hc hcop hζd z w y hz hw hy hw1 ↦ ?_,
    fun {m h ζ} hodd hm1 hc hcop hζd j w y hw hy hw1 ↦ ?_⟩
  · have hζ : IsPrimitiveRoot ζ m :=
      hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
    exact z3_M97_iff hodd hcop hζd (fun hz hw hy hw1 hW ↦ hA hodd hc hζ hz hw hy hw1 hW)
      hz hw hy hw1
  · have hζ : IsPrimitiveRoot ζ m :=
      hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
    rcases hc with hc | h5 | h501
    · exact z3_M97b_iff hodd hm1 hcop hζd
        (fun hz hw hy hw1 hW ↦ hA hodd (Or.inl hc) hζ hz hw hy hw1 hW) j hw hy hw1
    · have hz : (ζ ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hne := (theorem268.1 hζ hodd).1 h5 |>.2 hz hw hy
      have h5' : m % 5 ≠ 0 := fun h ↦ h5 (Nat.dvd_of_mod_eq_zero h)
      exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h.1 h5'⟩
    · have h3 : 3 ≤ m := by obtain ⟨k, hk⟩ := hodd; omega
      exact z3_M97b_iff hodd hm1 hcop hζd
        (fun hz hw hy hw1 hW ↦ hA hodd (Or.inr ⟨h3, h501⟩) hζ hz hw hy hw1 hW) j hw hy hw1

end MockTheta.N76
