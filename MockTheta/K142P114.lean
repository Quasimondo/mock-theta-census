module

public import MockTheta.K137Basic
import Mathlib.Tactic

/-!
# Lemma P114 of v142: the finitized characters `X_L(r, s)`

`Y_L(u, v) = Σ_{k∈ℤ} Q^{20k²+uk}·[L; v − 5k]` (`kf_Y`, a finite sum, written as a `finsum`) and,
for `L ≡ r − s (mod 2)`, `X_L(r, s) = Y_L(5r − 4s, (L−r+s)/2) − Q^{rs}·Y_L(5r + 4s, (L−r−s)/2)`
(`kf_X`; the divisions are exact under the parity hypothesis). Over a field `K`, `Q ≠ 0`; `L` is
an integer (the statements are for `L ≥ 0`, resp. `L ≥ 1`, `L ≥ 2`).
-/

@[expose] public section

open Finset

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-- `Y_L(u, v) = Σ_{k∈ℤ} Q^{20k²+uk}·[L; v − 5k]`. -/
noncomputable def kf_Y (Q : K) (L u v : ℤ) : K :=
  ∑ᶠ k : ℤ, Q ^ (20 * k ^ 2 + u * k) * kf_gb Q L (v - 5 * k)

/-- `X_L(r, s) = Y_L(5r − 4s, (L−r+s)/2) − Q^{rs}·Y_L(5r + 4s, (L−r−s)/2)`. -/
noncomputable def kf_X (Q : K) (L r s : ℤ) : K :=
  kf_Y Q L (5 * r - 4 * s) ((L - r + s) / 2) -
    Q ^ (r * s) * kf_Y Q L (5 * r + 4 * s) ((L - r - s) / 2)

lemma kf_Y_fin (Q : K) (L v : ℤ) (x : ℤ → K) :
    (Function.support fun k : ℤ ↦ x k * kf_gb Q L (v - 5 * k)).Finite := by
  refine (Set.finite_Icc (-(|v| + |L|)) (|v| + |L|)).subset fun k hk ↦ ?_
  have h : kf_gb Q L (v - 5 * k) ≠ 0 := fun h ↦ hk (by simp [h])
  have := kf_gb_ne_zero Q h
  simp only [Set.mem_Icc]
  constructor <;> cases abs_cases v <;> cases abs_cases L <;> omega

/-! ## (a) -/

/-- **Lemma P114 (a)**, the first identity: `Y_L(u, v) = Y_L(−u, L − v)`. -/
theorem kf_Y_refl (Q : K) (L u v : ℤ) : kf_Y Q L u v = kf_Y Q L (-u) (L - v) := by
  unfold kf_Y
  rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply]
  rw [kf_gb_symm Q L (v - 5 * -k)]
  congr 2 <;> ring

/-- **Lemma P114 (a)**, the second identity: `Y_L(u, v) = Q^{20+u}·Y_L(u + 40, v − 5)`. -/
theorem kf_Y_shift (Q : K) (hQ : Q ≠ 0) (L u v : ℤ) :
    kf_Y Q L u v = Q ^ (20 + u) * kf_Y Q L (u + 40) (v - 5) := by
  unfold kf_Y
  rw [mul_finsum, ← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
  refine finsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, ← zpow_add₀ hQ]
  congr 2 <;> ring

/-- **Lemma P114 (a)**, the third identity: for `L ≥ 1`,
`Y_L(u, v) = Y_{L−1}(u, v − 1) + Q^v·Y_{L−1}(u − 5, v)`. -/
theorem kf_Y_pascal (Q : K) (hQ : Q ≠ 0) {L : ℤ} (hL : 1 ≤ L) (u v : ℤ) :
    kf_Y Q L u v = kf_Y Q (L - 1) u (v - 1) + Q ^ v * kf_Y Q (L - 1) (u - 5) v := by
  unfold kf_Y
  rw [mul_finsum,
    ← finsum_add_distrib (kf_Y_fin Q (L - 1) (v - 1) _) ?_]
  · refine finsum_congr fun k ↦ ?_
    rw [show L = (L - 1) + 1 by ring, kf_gb_pascal Q (by omega), show L - 1 + 1 - 1 = L - 1 by ring,
      show v - 5 * k - 1 = v - 1 - 5 * k by ring]
    have e : Q ^ (v - 5 * k) * Q ^ (20 * k ^ 2 + u * k) =
        Q ^ v * Q ^ (20 * k ^ 2 + (u - 5) * k) := by
      rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; congr 1; ring
    linear_combination kf_gb Q (L - 1) (v - 5 * k) * e
  · exact (kf_Y_fin Q (L - 1) v (fun k ↦ Q ^ (20 * k ^ 2 + (u - 5) * k))).subset fun k hk ↦ by
      simp only [Function.mem_support] at hk ⊢
      intro h; exact hk (by rw [h, mul_zero])

/-! ## (d) -/

lemma kf_Y_zero_top (Q : K) (u v : ℤ) (hv : ¬(5 : ℤ) ∣ v) : kf_Y Q 0 u v = 0 := by
  unfold kf_Y
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  have : v - 5 * k ≠ 0 := fun h ↦ hv ⟨k, by omega⟩
  simp [kf_gb_zero_top, this]

lemma kf_Y_zero_zero (Q : K) (u : ℤ) : kf_Y Q 0 u 0 = 1 := by
  unfold kf_Y
  rw [finsum_eq_single _ 0 fun k hk ↦ by
    simp [kf_gb_zero_top, hk]]
  simp [kf_gb_zero_top]

/-- **Lemma P114 (d)**, the first claim: `Y₀(u, v) = Q^{20k²+uk}` if `v = 5k`. -/
lemma kf_Y_zero_five (Q : K) (u k : ℤ) : kf_Y Q 0 u (5 * k) = Q ^ (20 * k ^ 2 + u * k) := by
  unfold kf_Y
  rw [finsum_eq_single _ k fun j hj ↦ by
    simp [kf_gb_zero_top, show 5 * k - 5 * j ≠ 0 by omega]]
  simp [kf_gb_zero_top]

lemma kf_Y_congr (Q : K) (L : ℤ) {u u' v v' : ℤ} (hu : u = u') (hv : v = v') :
    kf_Y Q L u v = kf_Y Q L u' v' := by
  rw [hu, hv]

/-- `X_L(r, s)` with the halves written out: if `L − r + s = 2t`, then
`X_L(r, s) = Y_L(5r − 4s, t) − Q^{rs}·Y_L(5r + 4s, t − s)`. -/
lemma kf_X_of (Q : K) {L r s t : ℤ} (h : L - r + s = 2 * t) :
    kf_X Q L r s = kf_Y Q L (5 * r - 4 * s) t - Q ^ (r * s) * kf_Y Q L (5 * r + 4 * s) (t - s) := by
  unfold kf_X
  rw [show (L - r + s) / 2 = t by omega, show (L - r - s) / 2 = t - s by omega]

/-! ## (b) -/

/-- **Lemma P114 (b)**, `X_L(−r, −s) = X_L(r, s)` (for `L ≡ r − s mod 2`). -/
theorem kf_X_neg (Q : K) {L r s : ℤ} (hp : 2 ∣ L - r + s) : kf_X Q L (-r) (-s) = kf_X Q L r s := by
  obtain ⟨t, ht⟩ := hp
  rw [kf_X_of Q (t := L - t) (by omega), kf_X_of Q ht, neg_mul_neg]
  have h1 : kf_Y Q L (5 * -r - 4 * -s) (L - t) = kf_Y Q L (5 * r - 4 * s) t := by
    rw [kf_Y_refl]; exact kf_Y_congr Q L (by ring) (by ring)
  have h2 : kf_Y Q L (5 * -r + 4 * -s) (L - t - -s) = kf_Y Q L (5 * r + 4 * s) (t - s) := by
    rw [kf_Y_refl]; exact kf_Y_congr Q L (by ring) (by ring)
  rw [h1, h2]

/-- **Lemma P114 (b)**, `X_L(r, −s) = −Q^{−rs}·X_L(r, s)`. -/
theorem kf_X_neg_right (Q : K) (hQ : Q ≠ 0) (L r s : ℤ) :
    kf_X Q L r (-s) = -(Q ^ (-(r * s)) * kf_X Q L r s) := by
  unfold kf_X
  rw [show L - r + -s = L - r - s by ring, show L - r - -s = L - r + s by ring,
    show 5 * r - 4 * -s = 5 * r + 4 * s by ring, show 5 * r + 4 * -s = 5 * r - 4 * s by ring,
    show r * -s = -(r * s) by ring]
  have e : Q ^ (-(r * s)) * Q ^ (r * s) = 1 := by
    rw [← zpow_add₀ hQ, neg_add_cancel, zpow_zero]
  linear_combination (-kf_Y Q L (5 * r + 4 * s) ((L - r - s) / 2)) * e

/-- **Lemma P114 (b)**, `X_L(0, s) = 0` (for `L ≡ s mod 2`). -/
theorem kf_X_zero_left (Q : K) {L s : ℤ} (hp : 2 ∣ L + s) : kf_X Q L 0 s = 0 := by
  obtain ⟨t, ht⟩ := hp
  rw [kf_X_of Q (t := t) (by omega), kf_Y_refl Q L _ t]
  rw [show (0 : ℤ) * s = 0 by ring, zpow_zero, one_mul, sub_eq_zero]
  exact kf_Y_congr Q L (by ring) (by omega)

/-- **Lemma P114 (b)**, `X_L(r, 0) = 0`. -/
theorem kf_X_zero_right (Q : K) (L r : ℤ) : kf_X Q L r 0 = 0 := by
  simp [kf_X]

/-- **Lemma P114 (b)**, `X_L(r, 5) = 0`. -/
theorem kf_X_five (Q : K) (hQ : Q ≠ 0) (L r : ℤ) : kf_X Q L r 5 = 0 := by
  unfold kf_X
  rw [show (L - r - 5) / 2 = (L - r + 5) / 2 - 5 by omega, kf_Y_shift Q hQ,
    show 20 + (5 * r - 4 * 5) = r * 5 by ring, show 5 * r - 4 * 5 + 40 = 5 * r + 4 * 5 by ring,
    sub_self]

/-- **Lemma P114 (b)**: the symmetries and zeros of `X_L`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; the congruence `L ≡ r − s mod 2` under which the addendum
defines `X_L(r, s)` is an explicit hypothesis where a statement needs it (`kf_X` uses integer
division, so it is defined for all `L, r, s`) (for the first and third claims).

[formalises: v142 Lemma P114 (b)] -/
theorem kf_lemmaP114b (Q : K) (hQ : Q ≠ 0) :
    (∀ L r s : ℤ, 2 ∣ L - r + s → kf_X Q L (-r) (-s) = kf_X Q L r s) ∧
    (∀ L r s : ℤ, kf_X Q L r (-s) = -(Q ^ (-(r * s)) * kf_X Q L r s)) ∧
    (∀ L s : ℤ, 2 ∣ L + s → kf_X Q L 0 s = 0) ∧ (∀ L r : ℤ, kf_X Q L r 0 = 0) ∧
    (∀ L r : ℤ, kf_X Q L r 5 = 0) :=
  ⟨fun _ _ _ hp ↦ kf_X_neg Q hp, kf_X_neg_right Q hQ, fun _ _ hp ↦ kf_X_zero_left Q hp,
    kf_X_zero_right Q, kf_X_five Q hQ⟩

/-! ## (c) -/

/-- **Lemma P114 (c)**, (R1): for `L ≥ 1` and `L ≡ r − s mod 2`,
`X_L(r, s) = X_{L−1}(4 − r, 5 − s) + Q^{(L−r+s)/2}·X_{L−1}(r − 1, s)`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; nothing is left out.

[formalises: v142 Lemma P114 (c)] -/
theorem kf_R1 (Q : K) (hQ : Q ≠ 0) {L r s : ℤ} (hL : 1 ≤ L) (hp : 2 ∣ L - r + s) :
    kf_X Q L r s = kf_X Q (L - 1) (4 - r) (5 - s) +
      Q ^ ((L - r + s) / 2) * kf_X Q (L - 1) (r - 1) s := by
  obtain ⟨t, ht⟩ := hp
  rw [kf_X_of Q ht, kf_X_of Q (t := t + r - s) (by omega), kf_X_of Q (t := t) (by omega),
    show (L - r + s) / 2 = t by omega]
  have p1 : kf_Y Q L (5 * r - 4 * s) t = kf_Y Q (L - 1) (5 * r - 4 * s) (t - 1) +
      Q ^ t * kf_Y Q (L - 1) (5 * (r - 1) - 4 * s) t := by
    rw [kf_Y_pascal Q hQ hL,
      kf_Y_congr Q (L - 1) (u := 5 * r - 4 * s - 5) (u' := 5 * (r - 1) - 4 * s) (by ring) rfl]
  have p2 : kf_Y Q L (5 * r + 4 * s) (t - s) = kf_Y Q (L - 1) (5 * r + 4 * s) (t - s - 1) +
      Q ^ (t - s) * kf_Y Q (L - 1) (5 * (r - 1) + 4 * s) (t - s) := by
    rw [kf_Y_pascal Q hQ hL,
      kf_Y_congr Q (L - 1) (u := 5 * r + 4 * s - 5) (u' := 5 * (r - 1) + 4 * s) (by ring) rfl]
  have hD : kf_Y Q (L - 1) (5 * (4 - r) - 4 * (5 - s)) (t + r - s) =
      kf_Y Q (L - 1) (5 * r - 4 * s) (t - 1) := by
    rw [kf_Y_refl]; exact kf_Y_congr Q _ (by ring) (by omega)
  have hC : Q ^ ((4 - r) * (5 - s)) *
      kf_Y Q (L - 1) (5 * (4 - r) + 4 * (5 - s)) (t + r - s - (5 - s)) =
      Q ^ (r * s) * kf_Y Q (L - 1) (5 * r + 4 * s) (t - s - 1) := by
    have h : kf_Y Q (L - 1) (5 * r + 4 * s) (t - s - 1) = Q ^ (20 - 5 * r - 4 * s) *
        kf_Y Q (L - 1) (5 * (4 - r) + 4 * (5 - s)) (t + r - s - (5 - s)) := by
      rw [kf_Y_refl, kf_Y_shift Q hQ]
      congr 1
      · congr 1; ring
      · exact kf_Y_congr Q _ (by ring) (by omega)
    rw [h, show (4 - r) * (5 - s) = r * s + (20 - 5 * r - 4 * s) by ring, zpow_add₀ hQ]
    ring
  have e1 : Q ^ (r * s) * Q ^ (t - s) = Q ^ t * Q ^ ((r - 1) * s) := by
    rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; congr 1; ring
  linear_combination p1 - Q ^ (r * s) * p2 - hD + hC -
    kf_Y Q (L - 1) (5 * (r - 1) + 4 * s) (t - s) * e1

/-! ## (d) -/

/-- **Lemma P114 (d)**: `X₀(r, s) = δ_{rs}` for `1 ≤ r, s ≤ 4` (with `r ≡ s mod 2`). -/
theorem kf_X_zero (Q : K) {r s : ℤ} (hr : 1 ≤ r) (hr' : r ≤ 4) (hs : 1 ≤ s) (hs' : s ≤ 4)
    (hp : 2 ∣ s - r) : kf_X Q 0 r s = if r = s then 1 else 0 := by
  unfold kf_X
  rw [kf_Y_zero_top Q _ _ (by omega : ¬(5 : ℤ) ∣ (0 - r - s) / 2), mul_zero, sub_zero]
  split_ifs with h
  · subst h
    rw [show (0 - r + r) / 2 = 5 * 0 by omega, kf_Y_zero_five]
    simp
  · exact kf_Y_zero_top Q _ _ (by omega)

/-- **Lemma P114 (d)**: `Y₀(u, 5k) = Q^{20k²+uk}`, `Y₀(u, v) = 0` for `5 ∤ v`, and
`X₀(r, s) = δ_{rs}` for `1 ≤ r, s ≤ 4`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; the congruence `L ≡ r − s mod 2` under which the addendum
defines `X_L(r, s)` is an explicit hypothesis where a statement needs it (`kf_X` uses integer
division, so it is defined for all `L, r, s`) (here `r ≡ s mod 2`).

[formalises: v142 Lemma P114 (d)] -/
theorem kf_lemmaP114d (Q : K) :
    (∀ u k : ℤ, kf_Y Q 0 u (5 * k) = Q ^ (20 * k ^ 2 + u * k)) ∧
    (∀ u v : ℤ, ¬(5 : ℤ) ∣ v → kf_Y Q 0 u v = 0) ∧
    (∀ r s : ℤ, 1 ≤ r → r ≤ 4 → 1 ≤ s → s ≤ 4 → 2 ∣ s - r →
      kf_X Q 0 r s = if r = s then 1 else 0) :=
  ⟨kf_Y_zero_five Q, kf_Y_zero_top Q, fun _ _ h1 h2 h3 h4 hp ↦ kf_X_zero Q h1 h2 h3 h4 hp⟩

/-! ## (e) -/

/-- **Lemma P114 (e)** (i): `X_L(1, s) = X_{L−1}(3, 5 − s)` for `L ≥ 1`, `L ≡ 1 − s mod 2`. -/
theorem kf_Xe1 (Q : K) (hQ : Q ≠ 0) {L s : ℤ} (hL : 1 ≤ L) (hp : 2 ∣ L - 1 + s) :
    kf_X Q L 1 s = kf_X Q (L - 1) 3 (5 - s) := by
  rw [kf_R1 Q hQ hL hp, show (4 : ℤ) - 1 = 3 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    kf_X_zero_left Q (by omega), mul_zero, add_zero]

/-- **Lemma P114 (e)** (ii): `X_L(2, s) = X_{L−1}(2, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s)`. -/
theorem kf_Xe2 (Q : K) (hQ : Q ≠ 0) {L s : ℤ} (hL : 1 ≤ L) (hp : 2 ∣ L - 2 + s) :
    kf_X Q L 2 s = kf_X Q (L - 1) 2 (5 - s) + Q ^ ((L - 2 + s) / 2) * kf_X Q (L - 1) 1 s := by
  rw [kf_R1 Q hQ hL hp, show (4 : ℤ) - 2 = 2 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num]

/-- **Lemma P114 (e)** (iii): `X_L(3, s) = X_{L−1}(1, 5 − s) + Q^{(L−3+s)/2}·X_{L−1}(2, s)`. -/
theorem kf_Xe3 (Q : K) (hQ : Q ≠ 0) {L s : ℤ} (hL : 1 ≤ L) (hp : 2 ∣ L - 3 + s) :
    kf_X Q L 3 s = kf_X Q (L - 1) 1 (5 - s) + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 1) 2 s := by
  rw [kf_R1 Q hQ hL hp, show (4 : ℤ) - 3 = 1 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num]

/-- **Lemma P114 (e)** (iv): `X_L(4, s) = Q^{(L−4+s)/2}·X_{L−1}(3, s)
= Q^{(L−4+s)/2}·X_L(1, 5 − s)`. -/
theorem kf_Xe4 (Q : K) (hQ : Q ≠ 0) {L s : ℤ} (hL : 1 ≤ L) (hp : 2 ∣ L - 4 + s) :
    kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q (L - 1) 3 s ∧
      kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q L 1 (5 - s) := by
  have h : kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q (L - 1) 3 s := by
    rw [kf_R1 Q hQ hL hp, show (4 : ℤ) - 4 = 0 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num,
      kf_X_zero_left Q (by omega), zero_add]
  refine ⟨h, ?_⟩
  rw [h, kf_Xe1 Q hQ hL (by omega), sub_sub_cancel]

/-- **Lemma P114 (e)**: (i)–(iv) for `L ≥ 1`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; the congruence `L ≡ r − s mod 2` under which the addendum
defines `X_L(r, s)` is an explicit hypothesis where a statement needs it (`kf_X` uses integer
division, so it is defined for all `L, r, s`).

[formalises: v142 Lemma P114 (e)] -/
theorem kf_lemmaP114e (Q : K) (hQ : Q ≠ 0) (L s : ℤ) (hL : 1 ≤ L) :
    (2 ∣ L - 1 + s → kf_X Q L 1 s = kf_X Q (L - 1) 3 (5 - s)) ∧
    (2 ∣ L - 2 + s →
      kf_X Q L 2 s = kf_X Q (L - 1) 2 (5 - s) + Q ^ ((L - 2 + s) / 2) * kf_X Q (L - 1) 1 s) ∧
    (2 ∣ L - 3 + s →
      kf_X Q L 3 s = kf_X Q (L - 1) 1 (5 - s) + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 1) 2 s) ∧
    (2 ∣ L - 4 + s → kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q (L - 1) 3 s ∧
      kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q L 1 (5 - s)) :=
  ⟨kf_Xe1 Q hQ hL, kf_Xe2 Q hQ hL, kf_Xe3 Q hQ hL, kf_Xe4 Q hQ hL⟩

/-! ## (f) -/

/-- **Lemma P114 (f)**, (S): for `L ≥ 2`, `L ≡ s + 1 mod 2`, the three sequences
`x₁(L) = X_L(1, s)`, `x₂(L) = X_L(2, 5 − s)`, `x₃(L) = X_L(3, s)` satisfy (S). -/
theorem kf_XS (Q : K) (hQ : Q ≠ 0) {L s : ℤ} (hL : 2 ≤ L) (hp : 2 ∣ L - 1 + s) :
    kf_X Q L 1 s = kf_X Q (L - 2) 1 s + Q ^ ((L + 1 - s) / 2) * kf_X Q (L - 2) 2 (5 - s) ∧
    kf_X Q L 2 (5 - s) = kf_X Q (L - 2) 2 (5 - s) + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 1 s +
      Q ^ ((L + 3 - s) / 2) * kf_X Q (L - 2) 3 s ∧
    kf_X Q L 3 s = kf_X Q (L - 2) 3 s + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 2 (5 - s) +
      Q ^ (L - 3 + s) * kf_X Q (L - 2) 1 s := by
  have hL1 : 1 ≤ L - 1 := by omega
  have l2 : L - 1 - 1 = L - 2 := by ring
  -- the values at `L − 1`
  have a1 : kf_X Q (L - 1) 2 s = kf_X Q (L - 2) 2 (5 - s) +
      Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 1 s := by
    rw [kf_Xe2 Q hQ hL1 (by omega), l2, show (L - 1 - 2 + s) / 2 = (L - 3 + s) / 2 by ring_nf]
  have a2 : kf_X Q (L - 1) 1 (5 - s) = kf_X Q (L - 2) 3 s := by
    rw [kf_Xe1 Q hQ hL1 (by omega), l2, sub_sub_cancel]
  have a3 : kf_X Q (L - 1) 3 (5 - s) = kf_X Q (L - 2) 1 s +
      Q ^ ((L + 1 - s) / 2) * kf_X Q (L - 2) 2 (5 - s) := by
    rw [kf_Xe3 Q hQ hL1 (by omega), l2, sub_sub_cancel,
      show (L - 1 - 3 + (5 - s)) / 2 = (L + 1 - s) / 2 by ring_nf]
  refine ⟨?_, ?_, ?_⟩
  · rw [kf_Xe1 Q hQ (by omega) hp, a3]
  · rw [kf_Xe2 Q hQ (by omega) (by omega), sub_sub_cancel, a1, a2,
      show (L - 2 + (5 - s)) / 2 = (L + 3 - s) / 2 by ring_nf]
  · rw [kf_Xe3 Q hQ (by omega) (by omega), a1, a2]
    obtain ⟨t, ht⟩ : 2 ∣ L - 3 + s := by omega
    rw [show (L - 3 + s) / 2 = t by omega, ht, show 2 * t = t + t by ring, zpow_add₀ hQ]
    ring

/-- **Lemma P114 (f)**, (D): for `L ≥ 2`, `L ≡ s mod 2`,
`X_L(2, s) − X_{L−2}(2, s) = Q^{(L+2−s)/2}·X_{L−2}(1, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s)`. -/
theorem kf_XD (Q : K) (hQ : Q ≠ 0) {L s : ℤ} (hL : 2 ≤ L) (hp : 2 ∣ L - 2 + s) :
    kf_X Q L 2 s - kf_X Q (L - 2) 2 s = Q ^ ((L + 2 - s) / 2) * kf_X Q (L - 2) 1 (5 - s) +
      Q ^ ((L - 2 + s) / 2) * kf_X Q (L - 1) 1 s := by
  rw [kf_Xe2 Q hQ (by omega) hp, kf_Xe2 Q hQ (by omega) (by omega), sub_sub_cancel,
    show L - 1 - 1 = L - 2 by ring, show (L - 1 - 2 + (5 - s)) / 2 = (L + 2 - s) / 2 by ring_nf]
  ring

/-- **Lemma P114 (f)**: (S) for `L ≡ s + 1` and (D) for `L ≡ s mod 2`, `L ≥ 2`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; the congruence `L ≡ r − s mod 2` under which the addendum
defines `X_L(r, s)` is an explicit hypothesis where a statement needs it (`kf_X` uses integer
division, so it is defined for all `L, r, s`).

[formalises: v142 Lemma P114 (f)] -/
theorem kf_lemmaP114f (Q : K) (hQ : Q ≠ 0) (L s : ℤ) (hL : 2 ≤ L) :
    (2 ∣ L - 1 + s →
      (kf_X Q L 1 s = kf_X Q (L - 2) 1 s + Q ^ ((L + 1 - s) / 2) * kf_X Q (L - 2) 2 (5 - s) ∧
      kf_X Q L 2 (5 - s) = kf_X Q (L - 2) 2 (5 - s) +
        Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 1 s + Q ^ ((L + 3 - s) / 2) * kf_X Q (L - 2) 3 s ∧
      kf_X Q L 3 s = kf_X Q (L - 2) 3 s + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 2 (5 - s) +
        Q ^ (L - 3 + s) * kf_X Q (L - 2) 1 s)) ∧
    (2 ∣ L - 2 + s → kf_X Q L 2 s - kf_X Q (L - 2) 2 s =
      Q ^ ((L + 2 - s) / 2) * kf_X Q (L - 2) 1 (5 - s) +
        Q ^ ((L - 2 + s) / 2) * kf_X Q (L - 1) 1 s) :=
  ⟨kf_XS Q hQ hL, kf_XD Q hQ hL⟩

/-- **Lemma P114 (a)**: the three identities for `Y_L`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; nothing is left out.

[formalises: v142 Lemma P114 (a)] -/
theorem kf_lemmaP114a (Q : K) (hQ : Q ≠ 0) :
    (∀ L u v : ℤ, kf_Y Q L u v = kf_Y Q L (-u) (L - v)) ∧
    (∀ L u v : ℤ, kf_Y Q L u v = Q ^ (20 + u) * kf_Y Q L (u + 40) (v - 5)) ∧
    (∀ L u v : ℤ, 1 ≤ L →
      kf_Y Q L u v = kf_Y Q (L - 1) u (v - 1) + Q ^ v * kf_Y Q (L - 1) (u - 5) v) :=
  ⟨kf_Y_refl Q, kf_Y_shift Q hQ, fun _ _ _ hL ↦ kf_Y_pascal Q hQ hL _ _⟩

/-- **Lemma P114** (whole): parts (a)–(f).

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`), `L, r, s, u, v ∈
ℤ`; `Y_L`, `X_L` are `kf_Y`, `kf_X`; the congruence `L ≡ r − s mod 2` under which the addendum
defines `X_L(r, s)` is an explicit hypothesis where a statement needs it (`kf_X` uses integer
division, so it is defined for all `L, r, s`).

[formalises: v142 Lemma P114] -/
theorem kf_lemmaP114 (Q : K) (hQ : Q ≠ 0) :
    ((∀ L u v : ℤ, kf_Y Q L u v = kf_Y Q L (-u) (L - v)) ∧
      (∀ L u v : ℤ, kf_Y Q L u v = Q ^ (20 + u) * kf_Y Q L (u + 40) (v - 5)) ∧
      (∀ L u v : ℤ, 1 ≤ L →
        kf_Y Q L u v = kf_Y Q (L - 1) u (v - 1) + Q ^ v * kf_Y Q (L - 1) (u - 5) v)) ∧
    ((∀ L r s : ℤ, 2 ∣ L - r + s → kf_X Q L (-r) (-s) = kf_X Q L r s) ∧
      (∀ L r s : ℤ, kf_X Q L r (-s) = -(Q ^ (-(r * s)) * kf_X Q L r s)) ∧
      (∀ L s : ℤ, 2 ∣ L + s → kf_X Q L 0 s = 0) ∧ (∀ L r : ℤ, kf_X Q L r 0 = 0) ∧
      (∀ L r : ℤ, kf_X Q L r 5 = 0)) ∧
    (∀ L r s : ℤ, 1 ≤ L → 2 ∣ L - r + s → kf_X Q L r s = kf_X Q (L - 1) (4 - r) (5 - s) +
      Q ^ ((L - r + s) / 2) * kf_X Q (L - 1) (r - 1) s) ∧
    ((∀ u k : ℤ, kf_Y Q 0 u (5 * k) = Q ^ (20 * k ^ 2 + u * k)) ∧
      (∀ u v : ℤ, ¬(5 : ℤ) ∣ v → kf_Y Q 0 u v = 0) ∧
      (∀ r s : ℤ, 1 ≤ r → r ≤ 4 → 1 ≤ s → s ≤ 4 → 2 ∣ s - r →
        kf_X Q 0 r s = if r = s then 1 else 0)) ∧
    (∀ L s : ℤ, 1 ≤ L →
      (2 ∣ L - 1 + s → kf_X Q L 1 s = kf_X Q (L - 1) 3 (5 - s)) ∧
      (2 ∣ L - 2 + s →
        kf_X Q L 2 s = kf_X Q (L - 1) 2 (5 - s) + Q ^ ((L - 2 + s) / 2) * kf_X Q (L - 1) 1 s) ∧
      (2 ∣ L - 3 + s →
        kf_X Q L 3 s = kf_X Q (L - 1) 1 (5 - s) + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 1) 2 s) ∧
      (2 ∣ L - 4 + s → kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q (L - 1) 3 s ∧
        kf_X Q L 4 s = Q ^ ((L - 4 + s) / 2) * kf_X Q L 1 (5 - s))) ∧
    (∀ L s : ℤ, 2 ≤ L →
      (2 ∣ L - 1 + s →
        (kf_X Q L 1 s = kf_X Q (L - 2) 1 s + Q ^ ((L + 1 - s) / 2) * kf_X Q (L - 2) 2 (5 - s) ∧
        kf_X Q L 2 (5 - s) = kf_X Q (L - 2) 2 (5 - s) +
          Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 1 s + Q ^ ((L + 3 - s) / 2) * kf_X Q (L - 2) 3 s ∧
        kf_X Q L 3 s = kf_X Q (L - 2) 3 s + Q ^ ((L - 3 + s) / 2) * kf_X Q (L - 2) 2 (5 - s) +
          Q ^ (L - 3 + s) * kf_X Q (L - 2) 1 s)) ∧
      (2 ∣ L - 2 + s → kf_X Q L 2 s - kf_X Q (L - 2) 2 s =
        Q ^ ((L + 2 - s) / 2) * kf_X Q (L - 2) 1 (5 - s) +
          Q ^ ((L - 2 + s) / 2) * kf_X Q (L - 1) 1 s)) :=
  ⟨kf_lemmaP114a Q hQ, kf_lemmaP114b Q hQ, fun _ _ _ hL hp ↦ kf_R1 Q hQ hL hp,
    kf_lemmaP114d Q, kf_lemmaP114e Q hQ, kf_lemmaP114f Q hQ⟩

end MockTheta.K4
