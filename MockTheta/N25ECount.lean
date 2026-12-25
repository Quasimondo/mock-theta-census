module

public import MockTheta.N25Defs
public import MockTheta.Z5C71
import Mathlib.Tactic

/-!
# v245 Theorem 266: the number of terms of `nh₅(D)`

For `D ≡ 3 (mod 4)` the index set of `nh₅(D) = Σ_{20k² − x² = D, k > 0, 0 < x < 4k} (5k − x)`
(`n25_e_nhSet D`) has `r(D)/2` elements, `r(D) = Σ_{d∣D} χ₅(d)` the number of ideals of norm `D`
of `ℤ[φ]`, `φ = (1 + √5)/2` (`n25_e_card_nhSet`):

* the points `γ = m + aφ = (b + a√5)/2` of norm `−D` in the fundamental domain `a ≥ 1`,
  `−a ≤ b < a` of v208 Lemma P236 (i) (`n25_e_U D`) correspond to the ideals of norm `D`
  (`MockTheta.Z5.C71.eqvD`);
* exactly one of `γ`, `γε²`, `γε⁻²` (`ε² = (3 + √5)/2`) lies in `ℤ[√5]` (the classes of
  `ℤ[φ]/2 = 𝔽₄`), which gives the bijection `n25_e_f` (inverse `n25_e_g`) onto
  `n25_e_T D = {(x, y) : 5y² − x² = D, y > 0, −2y < x < 2y}`, a fundamental domain for
  `ε⁶ = 9 + 4√5` on `ℤ[√5]`;
* in `n25_e_T D`, `y = 2k` is even and `x ≠ 0` is odd, and `x ↦ −x` halves the set.

Consequences: `#n25_e_nhSet D ≡ τ(D)/2 (mod 2)` for `D ≡ ±1 (mod 5)` (`n25_e_card_nhSet_mod`),
the parities of `k`, `x` in `20k² − x² = D` for `D ≡ 7, 3 (mod 8)` and of `nh₅(D)`.
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open MockTheta.V208 MockTheta.Z5.C71 MockTheta.Z4 QSeries.Arithmetic.GoldenInt

/-! ## The index set of `nh₅` -/

/-- The index set of `nh₅(D)`: `(k, x)` with `20k² − x² = D`, `k > 0`, `0 < x < 4k`. -/
def n25_e_nhSet (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) D) ×ˢ (Icc (1 : ℤ) (4 * D))).filter
    (fun p : ℤ × ℤ ↦ 20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧ p.2 < 4 * p.1)

lemma n25_e_nh5_eq (D : ℕ) : n25_nh5 D = ∑ p ∈ n25_e_nhSet D, (5 * p.1 - p.2) := rfl

/-- The box in `n25_nh5` is no restriction. -/
lemma n25_e_mem_nhSet {D : ℕ} (k x : ℤ) : (k, x) ∈ n25_e_nhSet D ↔
    20 * k ^ 2 - x ^ 2 = D ∧ 0 < k ∧ 0 < x ∧ x < 4 * k := by
  simp only [n25_e_nhSet, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    exact ⟨h5, by omega, by omega, h6⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hk : k ≤ D := by nlinarith
    exact ⟨⟨⟨by omega, hk⟩, by omega, by omega⟩, h1, h4⟩

/-- In `20k² − x² = D`: `k` even, `x` odd for `D ≡ 7 (mod 8)`; `k`, `x` odd for
`D ≡ 3 (mod 8)`. -/
lemma n25_e_nh_parity {D : ℕ} {k x : ℤ} (hE : 20 * k ^ 2 - x ^ 2 = D) :
    (D % 8 = 7 → k % 2 = 0 ∧ x % 2 = 1) ∧ (D % 8 = 3 → k % 2 = 1 ∧ x % 2 = 1) := by
  obtain ⟨x', rfl | rfl⟩ := Int.even_or_odd' x
  · have : (D : ℤ) = 2 * (10 * k ^ 2 - 2 * x' ^ 2) := by linear_combination -hE
    omega
  · obtain ⟨w, hw⟩ := Int.even_mul_succ_self x'
    obtain ⟨k', rfl | rfl⟩ := Int.even_or_odd' k
    · have : (D : ℤ) = 8 * (10 * k' ^ 2 - w) - 1 := by linear_combination -hE - 4 * hw
      omega
    · have : (D : ℤ) = 8 * (10 * k' ^ 2 + 10 * k' + 2 - w) + 3 := by
        linear_combination -hE - 4 * hw
      omega

/-- `nh₅(D) ≡ #(terms) (mod 2)` for `D ≡ 7 (mod 8)`: every term `5k − x` is odd. -/
lemma n25_e_nh5_mod_seven {D : ℕ} (h8 : D % 8 = 7) :
    (2 : ℤ) ∣ n25_nh5 D - (n25_e_nhSet D).card := by
  rw [n25_e_nh5_eq, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
  refine dvd_sum fun p hp ↦ ?_
  obtain ⟨k, x⟩ := p
  rw [n25_e_mem_nhSet] at hp
  have := (n25_e_nh_parity hp.1).1 h8
  push_cast
  omega

/-- `nh₅(D)` is even for `D ≡ 3 (mod 8)`: every term `5k − x` is even. -/
lemma n25_e_nh5_even {D : ℕ} (h8 : D % 8 = 3) : (2 : ℤ) ∣ n25_nh5 D := by
  rw [n25_e_nh5_eq]
  refine dvd_sum fun p hp ↦ ?_
  obtain ⟨k, x⟩ := p
  rw [n25_e_mem_nhSet] at hp
  have := (n25_e_nh_parity hp.1).2 h8
  omega

/-! ## The fundamental domain of Lemma P236 (i) and the ideals of norm `D` -/

/-- The points of norm `−D` in the domain of v208 Lemma P236 (i), `γ = m + aφ ↔ (m, a)`. -/
def n25_e_U (D : ℕ) : Set (ℤ × ℤ) := {p | domI p ∧ nrmK p = -(D : ℤ)}

/-- `{(x, y) : 5y² − x² = D, y > 0, −2y < x < 2y}`. -/
def n25_e_T (D : ℕ) : Set (ℤ × ℤ) :=
  {q | 5 * q.2 ^ 2 - q.1 ^ 2 = (D : ℤ) ∧ 0 < q.2 ∧ -(2 * q.2) < q.1 ∧ q.1 < 2 * q.2}

/-- `#n25_e_U D` is the number of ideals of norm `D` of `ℤ[φ]`. -/
lemma n25_e_ncard_U {D : ℕ} (hD : D ≠ 0) : (n25_e_U D).ncard = rI D := by
  obtain ⟨e, he⟩ : ∃ e : {p // domI p} ≃ {I : Ideal ZPhi // I ≠ ⊥},
      ∀ p, Ideal.absNorm (e p).1 = (nrmK p.1).natAbs :=
    ⟨eqvD domI lemmaP236_i (fun _ ↦ nrmK_ne_zero_of_domI), absNorm_eqvD _ _ _⟩
  have hne : ∀ I : Ideal ZPhi, Ideal.absNorm I = D → I ≠ ⊥ := fun I h h' ↦ by
    rw [h', Ideal.absNorm_bot] at h
    exact hD h.symm
  have hnorm : ∀ p : {p // domI p}, Ideal.absNorm (e p).1 = D ↔ nrmK p.1 = -(D : ℤ) :=
    fun p ↦ by
      rw [he]
      have := p.2.1
      omega
  rw [rI, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨(e ⟨p.1, p.2.1⟩).1, (hnorm _).2 p.2.2⟩
      invFun := fun I ↦ ⟨(e.symm ⟨I.1, hne I.1 I.2⟩).1, (e.symm ⟨I.1, hne I.1 I.2⟩).2,
        (hnorm _).1 (by rw [Equiv.apply_symm_apply]; exact I.2)⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        simp
      right_inv := fun I ↦ by
        apply Subtype.ext
        simp }

/-! ## From `ℤ[φ]` to `ℤ[√5]` -/

/-- `γ = (b + a√5)/2 ↦ x + y√5`, the one of `γ`, `γε²`, `γε⁻²` that lies in `ℤ[√5]`
(`ε² = (3 + √5)/2`), in the coordinates `γ = m + aφ`, `b = 2m + a`. -/
def n25_e_f (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 % 2 = 0 then (p.1 + p.2 / 2, p.2 / 2)
  else if p.1 % 2 = 0 then ((3 * p.1 + 4 * p.2) / 2, (p.1 + 2 * p.2) / 2)
  else ((3 * p.1 - p.2) / 2, (p.2 - p.1) / 2)

/-- The inverse of `n25_e_f`: `x + y√5 ↦` the one of `γ`, `γε⁻²`, `γε²` with `−a ≤ b < a`. -/
def n25_e_g (q : ℤ × ℤ) : ℤ × ℤ :=
  if -q.2 ≤ q.1 ∧ q.1 < q.2 then (q.1 - q.2, 2 * q.2)
  else if q.2 ≤ q.1 then (2 * q.1 - 4 * q.2, 3 * q.2 - q.1)
  else (q.1 + q.2, 3 * q.2 + q.1)

/-- In `5y² − x² = D ≡ 3 (mod 4)`: `y` even, `x` odd. -/
lemma n25_e_T_parity {D : ℕ} (h4 : D % 4 = 3) {x y : ℤ} (hE : 5 * y ^ 2 - x ^ 2 = D) :
    y % 2 = 0 ∧ x % 2 = 1 := by
  obtain ⟨x', rfl | rfl⟩ := Int.even_or_odd' x <;> obtain ⟨y', rfl | rfl⟩ := Int.even_or_odd' y
  · have : (D : ℤ) = 4 * (5 * y' ^ 2 - x' ^ 2) := by linear_combination -hE
    omega
  · have : (D : ℤ) = 4 * (5 * y' ^ 2 + 5 * y' - x' ^ 2 + 1) + 1 := by linear_combination -hE
    omega
  · omega
  · have : (D : ℤ) = 4 * (5 * y' ^ 2 + 5 * y' - x' ^ 2 - x' + 1) := by linear_combination -hE
    omega

lemma n25_e_ncard_UT {D : ℕ} (h4 : D % 4 = 3) : (n25_e_U D).ncard = (n25_e_T D).ncard := by
  have hmaps : Set.MapsTo n25_e_f (n25_e_U D) (n25_e_T D) := by
    rintro ⟨m, a⟩ ⟨⟨-, ha, hb1, hb2⟩, hN⟩
    simp only [nrmK] at hN
    dsimp only at ha hb1 hb2
    simp only [n25_e_f, n25_e_T, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
      rw [show 2 * a' / 2 = a' by omega]
      exact ⟨by linear_combination -hN, by omega, by omega, by omega⟩
    · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      rw [show (3 * (2 * m') + 4 * (2 * a' + 1)) / 2 = 3 * m' + 4 * a' + 2 by omega,
        show (2 * m' + 2 * (2 * a' + 1)) / 2 = m' + 2 * a' + 1 by omega]
      exact ⟨by linear_combination -hN, by omega, by omega, by omega⟩
    · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' + 1 := ⟨m / 2, by omega⟩
      rw [show (3 * (2 * m' + 1) - (2 * a' + 1)) / 2 = 3 * m' - a' + 1 by omega,
        show (2 * a' + 1 - (2 * m' + 1)) / 2 = a' - m' by omega]
      have hne : m' + a' + 1 ≠ 0 := by
        intro h0
        obtain rfl : m' = -a' - 1 := by omega
        have : (D : ℤ) = 4 * (a' ^ 2 + a') + 1 := by linear_combination hN
        omega
      exact ⟨by linear_combination -hN, by omega, by omega, by omega⟩
  have hmaps' : Set.MapsTo n25_e_g (n25_e_T D) (n25_e_U D) := by
    rintro ⟨x, y⟩ ⟨hE, hy, hx1, hx2⟩
    dsimp only at hE hy hx1 hx2
    have hD : (0 : ℤ) < D := by omega
    simp only [n25_e_g, n25_e_U, Set.mem_ofPred_eq, domI]
    split_ifs with h1 h2
    · have hN : nrmK (x - y, 2 * y) = -(D : ℤ) := by
        simp only [nrmK]; linear_combination -hE
      exact ⟨⟨by rw [hN]; omega, by omega, by omega, by omega⟩, hN⟩
    · have hN : nrmK (2 * x - 4 * y, 3 * y - x) = -(D : ℤ) := by
        simp only [nrmK]; linear_combination -hE
      exact ⟨⟨by rw [hN]; omega, by omega, by omega, by omega⟩, hN⟩
    · have hN : nrmK (x + y, 3 * y + x) = -(D : ℤ) := by
        simp only [nrmK]; linear_combination -hE
      exact ⟨⟨by rw [hN]; omega, by omega, by omega, by omega⟩, hN⟩
  have hleft : Set.LeftInvOn n25_e_g n25_e_f (n25_e_U D) := by
    rintro ⟨m, a⟩ ⟨⟨-, ha, hb1, hb2⟩, -⟩
    dsimp only at ha hb1 hb2
    simp only [n25_e_f]
    split_ifs with h1 h2 <;> simp only [n25_e_g] <;> split_ifs <;>
      simp only [Prod.mk.injEq] <;> omega
  have hright : Set.RightInvOn n25_e_g n25_e_f (n25_e_T D) := by
    rintro ⟨x, y⟩ ⟨hE, hy, hx1, hx2⟩
    dsimp only at hE hy hx1 hx2
    obtain ⟨hy2, hx2'⟩ := n25_e_T_parity h4 hE
    simp only [n25_e_g]
    split_ifs with h1 h2 <;> simp only [n25_e_f] <;> split_ifs <;>
      simp only [Prod.mk.injEq] <;> omega
  have hbij : Set.BijOn n25_e_f (n25_e_U D) (n25_e_T D) :=
    Set.InvOn.bijOn ⟨hleft, hright⟩ hmaps hmaps'
  rw [← hbij.image_eq, hbij.injOn.ncard_image]

/-! ## The count -/

lemma n25_e_ncard_T {D : ℕ} (h4 : D % 4 = 3) :
    (n25_e_T D).ncard = 2 * (n25_e_nhSet D).card := by
  have e : n25_e_T D = ↑((n25_e_nhSet D).image (fun p : ℤ × ℤ ↦ (p.2, 2 * p.1)) ∪
      (n25_e_nhSet D).image (fun p : ℤ × ℤ ↦ (-p.2, 2 * p.1))) := by
    ext ⟨x, y⟩
    simp only [n25_e_T, Set.mem_ofPred_eq, coe_union, coe_image, Set.mem_union, Set.mem_image,
      mem_coe, Prod.exists, Prod.mk.injEq, n25_e_mem_nhSet]
    constructor
    · rintro ⟨hE, hy, hx1, hx2⟩
      obtain ⟨hy2, hx2'⟩ := n25_e_T_parity h4 hE
      obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
      rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with hneg | hpos
      · exact Or.inr ⟨k, -x, ⟨by linear_combination hE, by omega, by omega, by omega⟩,
          by omega, rfl⟩
      · exact Or.inl ⟨k, x, ⟨by linear_combination hE, by omega, by omega, by omega⟩, rfl, rfl⟩
    · rintro (⟨k, x', ⟨h1, h2, h3, h5⟩, rfl, rfl⟩ | ⟨k, x', ⟨h1, h2, h3, h5⟩, rfl, rfl⟩)
      · exact ⟨by linear_combination h1, by omega, by omega, by omega⟩
      · exact ⟨by linear_combination h1, by omega, by omega, by omega⟩
  rw [e, Set.ncard_coe_finset, card_union_of_disjoint, card_image_of_injective,
    card_image_of_injective]
  · ring
  · rintro ⟨k, x⟩ ⟨k', x'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨k, x⟩ ⟨k', x'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_image, Prod.exists, Prod.mk.injEq, n25_e_mem_nhSet] at h1 h2
    obtain ⟨k, x', ⟨-, -, h3, -⟩, rfl, -⟩ := h1
    obtain ⟨k', x'', ⟨-, -, h3', -⟩, h4', -⟩ := h2
    omega

/-- **The number of terms of `nh₅(D)`** for `D ≡ 3 (mod 4)`:
`2·#{(k, x) : 20k² − x² = D, k > 0, 0 < x < 4k} = Σ_{d∣D} χ₅(d)`. -/
theorem n25_e_card_nhSet {D : ℕ} (h4 : D % 4 = 3) :
    (2 * (n25_e_nhSet D).card : ℤ) = rD D := by
  rw [← rI_eq_rD (by omega), ← n25_e_ncard_U (by omega), n25_e_ncard_UT h4, n25_e_ncard_T h4]
  push_cast
  ring

lemma n25_e_chi5_pair {d e : ℕ} (h : d * e % 5 = 1 ∨ d * e % 5 = 4) :
    chi5 d + chi5 e = 2 ∨ chi5 d + chi5 e = -2 := by
  have h1 := Nat.mul_mod d e 5
  have hd := Nat.mod_lt d (show 0 < 5 by norm_num)
  have he := Nat.mod_lt e (show 0 < 5 by norm_num)
  unfold chi5
  generalize d % 5 = x at *
  generalize e % 5 = y at *
  interval_cases x <;> interval_cases y <;> simp_all

/-- `#{(k, x) : 20k² − x² = D, k > 0, 0 < x < 4k} ≡ τ(D)/2 (mod 2)` for `D ≡ 3 (mod 4)`,
`D ≡ ±1 (mod 5)`. -/
lemma n25_e_card_nhSet_mod {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    (2 : ℤ) ∣ ((n25_e_nhSet D).card : ℤ) - (z4_small D).card := by
  have e := n25_e_card_nhSet h4
  have hp := z4_pair_mod (z4_ne_sq h4) (fun d ↦ chi5 d) 4 1 2 fun d e hde ↦ by
    rcases n25_e_chi5_pair (d := d) (e := e) (by rw [hde]; exact h5) with h | h <;> rw [h] <;>
      norm_num
  rw [one_mul] at hp
  change (4 : ℤ) ∣ rD D - 2 * (z4_small D).card at hp
  omega

end MockTheta.N25
