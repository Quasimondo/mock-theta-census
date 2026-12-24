module

public import MockTheta.N25P312
public import MockTheta.N25P331
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# v244 Theorem 263: the mod-4 congruences (M0), (M1) for `ψ₀`, `ψ₁`, given Lemma P330

For `n ≥ 1`: `c(ψ₀; n) ≡ H(60n − 1) + 2A₀(60n − 1) (mod 4)`, and for `n ≥ 0`:
`c(ψ₁; n) ≡ H(60n + 11) + 2B₁(60n + 11) (mod 4)`, together with the equivalent forms (M0′),
(M1′) (`n25_theorem263`), given v244 Lemma P330 (`n25_HypP330`: holomorphic projection of
`θ₄(15τ)ℋ̂(τ)` and the valence formula on `X₀(1200)`; a named hypothesis).

Proof as in the text (§4), with `D = 60n − 1` (`c = 1`) or `D = 60n + 11` (`c = 3`):

* `[qⁿ](θ₄ψ) = Σ_{𝓕(D)} sgn(10r + c)(−1)^s` (v244 Lemma P329 (b), `n25_d_coeff_N_FD`);
* `Σ_k (−1)^k H(D − 60k²) ≡ Σ_y (−1)^y H(D − 15y²) = Σ_{𝓕(D)} (−1)^{y−1}(3y − x) (mod 4)`
  (Lemma P331 and the hypothesis P330); the left side is `[qⁿ](θ₄ Σ_m H(D_m)q^m)`;
* pointwise on `𝓕(D)`, `sgn(10r + c)(−1)^s − (−1)^{y−1}(3y − x) ≡ 2 (mod 4)` on the points
  counted by `A₀` (resp. `B₁`) and `≡ 0` on the others (`n25_d_pt1`, `n25_d_pt3`);
* so `Σ_k (−1)^k d(n − k²) ≡ 2A₀(D_n)` for `d(m) = c(ψ₀; m) − H(D_m)`, and the factor `θ₄` is
  removed by induction on `n` (`n25_d_invert`; this replaces the multiplication by `θ₄` with
  `θ₄² ≡ 1`, `2θ₄ ≡ 2 (mod 4)` of the text);
* (M0′), (M1′) follow from v235 Lemma P312 (a) (`n25_lemmaP312_a`).
-/

@[expose] public section

open Finset PowerSeries
open scoped LaurentSeries

namespace MockTheta.N25

open MockTheta.T4 MockTheta.T2 MockTheta.Z4 MockTheta.PropN

/-! ## Lemma P330 as a hypothesis -/

/-- **v244 Lemma P330** as a hypothesis: for `D ≡ 3 (mod 4)` with `(D/5) = +1`,
`Σ_{y∈ℤ} (−1)^y H(D − 15y²) = Σ_{(x,y)∈𝓕(D)} (−1)^{y−1}(3y − x)` (the sum over `|y| ≤ D`;
`H(N) = 0` for `N ≤ 0`, and `D − 15y² ≠ 0`). In v244 it is proved by the holomorphic projection
of `θ₄(15τ)ℋ̂(τ)` (Zagier's completion of the class number generating function, Shimura's theta
transformation laws, regularised holomorphic projection at weight `2`) and the valence formula
on `X₀(1200)`; none of this is formalised. Checked numerically for all such `D < 4000`. -/
def n25_HypP330 : Prop :=
  ∀ D : ℕ, D % 4 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
    ∑ y ∈ Icc (-(D : ℤ)) D, (-1 : ℚ) ^ y.natAbs * n25_H (D - 15 * y ^ 2) =
      ∑ p ∈ n25_dFD D, (-1 : ℚ) ^ (p.2 - 1).natAbs * (3 * p.2 - p.1)

/-! ## The two signs on `𝓕(D)` -/

/-- The number of reduced forms of discriminant `−N` (`0` for `N ≤ 0`); it is `H(N)` for
`N ≡ 2 (mod 3)` (`n25_d_H_eq`). -/
def n25_dhN (N : ℤ) : ℤ := ((z4_red N.toNat).card : ℤ)

lemma n25_dhN_nonpos {N : ℤ} (hN : N ≤ 0) : n25_dhN N = 0 := by
  rw [n25_dhN, show N.toNat = 0 by omega, n25_d_red_zero]; rfl

/-- `σ₁ = sgn(10r + c)(−1)^s` at the point `(r, s)` of the cone belonging to `p ∈ 𝓕(D)`. -/
def n25_dσ1 (c : ℤ) (p : ℤ × ℤ) : ℤ :=
  (10 * (n25_dΦ c p).1 + c).sign * (-1) ^ (n25_dΦ c p).2.natAbs

/-- `σ₂ = (−1)^{y−1}(3y − x)`. -/
def n25_dσ2 (p : ℤ × ℤ) : ℤ := (-1) ^ (p.2 - 1).natAbs * (3 * p.2 - p.1)

/-- On `𝓕(60n − 1)`: `σ₁ − σ₂ ≡ 2 (mod 4)` for `x ≡ ±1, ±4 (mod 30)`, and `≡ 0` otherwise. -/
lemma n25_d_pt1 {x y n : ℤ} (h : 15 * y ^ 2 - x ^ 2 = 60 * n + -1) (hx : 0 < x)
    (hxy : x < 3 * y) : n25_dσ1 1 (x, y) - n25_dσ2 (x, y) ≡
      (if x % 30 = 1 ∨ x % 30 = 4 ∨ x % 30 = 26 ∨ x % 30 = 29 then 2 else 0) [ZMOD 4] := by
  obtain ⟨h2, h3, h51, -⟩ := n25_d_res (Or.inl ⟨rfl, rfl⟩) h
  have hR := n25_d_res30_1 h3 (h51 rfl)
  have hT := n25_d_table1 h2
  obtain ⟨hX, hY⟩ := n25_dΦ_XY (Or.inl ⟨rfl, rfl⟩) h
  rw [n25_dσ1, n25_dσ2, Int.ModEq]
  dsimp only
  generalize (n25_dΦ 1 (x, y)).1 = r at hX ⊢
  generalize (n25_dΦ 1 (x, y)).2 = s at hY ⊢
  have hm : ((-1 : ℤ) ^ s.natAbs - (6 * s + 1)) % 4 = 0 := by
    rw [n25_d_neg_one_pow_natAbs]; split_ifs <;> omega
  generalize (-1 : ℤ) ^ s.natAbs = m at hm ⊢
  have hP : (y % 2 = 1 ∧ (-1 : ℤ) ^ (y - 1).natAbs = 1) ∨
      (y % 2 = 0 ∧ (-1 : ℤ) ^ (y - 1).natAbs = -1) := by
    rw [n25_d_neg_one_pow_natAbs]; split_ifs <;> omega
  generalize (-1 : ℤ) ^ (y - 1).natAbs = eP at hP ⊢
  have hsg : (10 * r + 1 = 5 * y - x ∧ (10 * r + 1).sign = 1) ∨
      (10 * r + 1 = -(5 * y - x) ∧ (10 * r + 1).sign = -1) := by
    rcases hX with hX | hX
    · exact Or.inl ⟨hX, Int.sign_eq_one_of_pos (by omega)⟩
    · exact Or.inr ⟨hX, Int.sign_eq_neg_one_of_neg (by omega)⟩
  generalize (10 * r + 1).sign = eX at hsg ⊢
  rcases hR with hR | hR | hR | hR | hR | hR | hR | hR <;>
    rcases hsg with ⟨hX', rfl⟩ | ⟨hX', rfl⟩ <;> rcases hP with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> omega

/-- On `𝓕(60n + 11)`: `σ₁ − σ₂ ≡ 2 (mod 4)` for `x ≡ ±8, ±13 (mod 30)`, and `≡ 0`
otherwise. -/
lemma n25_d_pt3 {x y n : ℤ} (h : 15 * y ^ 2 - x ^ 2 = 60 * n + 11) (hx : 0 < x)
    (hxy : x < 3 * y) : n25_dσ1 3 (x, y) - n25_dσ2 (x, y) ≡
      (if x % 30 = 8 ∨ x % 30 = 13 ∨ x % 30 = 17 ∨ x % 30 = 22 then 2 else 0) [ZMOD 4] := by
  obtain ⟨h2, h3, -, h51⟩ := n25_d_res (Or.inr ⟨rfl, rfl⟩) h
  have hR := n25_d_res30_3 h3 (h51 rfl)
  have hT := n25_d_table3 h2
  obtain ⟨hX, hY⟩ := n25_dΦ_XY (Or.inr ⟨rfl, rfl⟩) h
  rw [n25_dσ1, n25_dσ2, Int.ModEq]
  dsimp only
  generalize (n25_dΦ 3 (x, y)).1 = r at hX ⊢
  generalize (n25_dΦ 3 (x, y)).2 = s at hY ⊢
  have hm : ((-1 : ℤ) ^ s.natAbs - (6 * s + 1)) % 4 = 0 := by
    rw [n25_d_neg_one_pow_natAbs]; split_ifs <;> omega
  generalize (-1 : ℤ) ^ s.natAbs = m at hm ⊢
  have hP : (y % 2 = 1 ∧ (-1 : ℤ) ^ (y - 1).natAbs = 1) ∨
      (y % 2 = 0 ∧ (-1 : ℤ) ^ (y - 1).natAbs = -1) := by
    rw [n25_d_neg_one_pow_natAbs]; split_ifs <;> omega
  generalize (-1 : ℤ) ^ (y - 1).natAbs = eP at hP ⊢
  have hsg : (10 * r + 3 = 5 * y - x ∧ (10 * r + 3).sign = 1) ∨
      (10 * r + 3 = -(5 * y - x) ∧ (10 * r + 3).sign = -1) := by
    rcases hX with hX | hX
    · exact Or.inl ⟨hX, Int.sign_eq_one_of_pos (by omega)⟩
    · exact Or.inr ⟨hX, Int.sign_eq_neg_one_of_neg (by omega)⟩
  generalize (10 * r + 3).sign = eX at hsg ⊢
  rcases hR with hR | hR | hR | hR | hR | hR | hR | hR <;>
    rcases hsg with ⟨hX', rfl⟩ | ⟨hX', rfl⟩ <;> rcases hP with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> omega

lemma n25_d_sum_two (S : Finset (ℤ × ℤ)) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ∑ p ∈ S, (if P p then (2 : ℤ) else 0) = 2 * ((S.filter P).card : ℤ) := by
  rw [card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- `Σ_{𝓕(60n−1)} (σ₁ − σ₂) ≡ 2A₀ (mod 4)`. -/
lemma n25_d_sum_diff1 (n D : ℕ) (hD : (D : ℤ) = 60 * n + -1) :
    ∑ p ∈ n25_dFD D, (n25_dσ1 1 p - n25_dσ2 p) ≡ 2 * (n25_dA0 D : ℤ) [ZMOD 4] := by
  rw [n25_dA0, ← n25_d_sum_two]
  refine Int.ModEq.sum fun p hp ↦ ?_
  obtain ⟨x, y⟩ := p
  rw [n25_d_mem_FD, hD] at hp
  exact n25_d_pt1 hp.1 hp.2.2.1 hp.2.2.2

/-- `Σ_{𝓕(60n+11)} (σ₁ − σ₂) ≡ 2B₁ (mod 4)`. -/
lemma n25_d_sum_diff3 (n D : ℕ) (hD : (D : ℤ) = 60 * n + 11) :
    ∑ p ∈ n25_dFD D, (n25_dσ1 3 p - n25_dσ2 p) ≡ 2 * (n25_dB1 D : ℤ) [ZMOD 4] := by
  rw [n25_dB1, ← n25_d_sum_two]
  refine Int.ModEq.sum fun p hp ↦ ?_
  obtain ⟨x, y⟩ := p
  rw [n25_d_mem_FD, hD] at hp
  exact n25_d_pt3 hp.1 hp.2.2.1 hp.2.2.2

/-! ## The coefficient of `qⁿ` of `θ₄·(ψ − Σ_m H(D_m)q^m)` -/

/-- `[qⁿ](θ₄ψ) − Σ_k (−1)^k H(D_n − 60k²) ≡ Σ_{𝓕(D_n)} (σ₁ − σ₂) (mod 4)`, given Lemma P330. -/
lemma n25_d_core {c dc : ℤ} (hcd : n25_dcd c dc) (hP : n25_HypP330) (a : ℕ → ℤ) (G : ℚ⸨X⸩)
    (hG : ∀ d, G.coeff d = ((n25_dext a d : ℤ) : ℚ))
    (hθ : theta4 * G = t4_N c (fun r ↦ (((10 * r + c).sign : ℤ) : ℚ⸨X⸩)))
    (n D : ℕ) (hD : (D : ℤ) = 60 * n + dc) :
    ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs *
        (n25_dext a (n - k ^ 2) - n25_dhN (60 * (n - k ^ 2) + dc)) ≡
      ∑ p ∈ n25_dFD D, (n25_dσ1 c p - n25_dσ2 p) [ZMOD 4] := by
  have hD60 : D % 60 = 11 ∨ D % 60 = 59 := by
    rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  obtain ⟨a', b', ha', hb', hab⟩ := (n25_lemmaP331 D hD60).2
  have h330 := hP D (by omega) (by omega)
  have e1 : a' = ∑ p ∈ n25_dFD D, n25_dσ2 p := by
    have := ha'.symm.trans h330
    simp only [n25_dσ2]
    exact_mod_cast this
  have e2 : b' = ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) := by
    have hsub : Icc (-(n : ℤ)) n ⊆ Icc (-(D : ℤ)) D := by
      refine Icc_subset_Icc ?_ ?_ <;> rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
    rw [sum_subset hsub fun k _ hk ↦ ?_]
    · have : ((b' : ℤ) : ℚ) = ((∑ k ∈ Icc (-(D : ℤ)) D,
          (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) : ℤ) : ℚ) := by
        rw [← hb']
        push_cast
        refine sum_congr rfl fun k _ ↦ ?_
        rw [show (D : ℤ) - 60 * k ^ 2 = 60 * ((n : ℤ) - k ^ 2) + dc by rw [hD]; ring,
          n25_d_H_eq _ (by rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega), n25_dhN]
      exact_mod_cast this
    · rw [mem_Icc, not_and_or] at hk
      have hlt : (n : ℤ) < k ^ 2 := by
        rcases hk with hk | hk
        · nlinarith [mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -k - 1 by omega)]
        · nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k - 1 by omega)]
      rw [n25_dhN_nonpos (by rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega), mul_zero]
  have e3 : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext a (n - k ^ 2) =
      ∑ p ∈ n25_dFD D, n25_dσ1 c p := by
    have t1 := n25_d_theta_coeff G (n25_dext a) hG (fun d hd ↦ n25_dext_neg a hd) n
    have t2 := n25_d_coeff_N_FD hcd (fun r ↦ (((10 * r + c).sign : ℤ) : ℚ⸨X⸩))
      (fun r ↦ (10 * r + c).sign) (fun r ↦ (map_intCast _ _).symm) (fun r ↦ t4_v_sign _) n D hD
    rw [hθ, t2] at t1
    simp only [n25_dσ1]
    exact_mod_cast t1.symm
  have split : ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs *
      (n25_dext a (n - k ^ 2) - n25_dhN (60 * (n - k ^ 2) + dc)) =
      ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext a (n - k ^ 2) -
        ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dhN (60 * (n - k ^ 2) + dc) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ mul_sub _ _ _
  rw [split, e3, ← e2, sum_sub_distrib, ← e1]
  exact Int.ModEq.sub (Int.ModEq.refl _) hab.symm

/-! ## Removing the factor `θ₄` -/

/-- If `Σ_k (−1)^k d(n − k²) ≡ 2w(n) (mod 4)` for all `n`, then `d(n) ≡ 2w(n) (mod 4)`. -/
lemma n25_d_invert (d w : ℕ → ℤ)
    (h : ∀ n : ℕ, ∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * n25_dext d (n - k ^ 2) ≡
      2 * w n [ZMOD 4]) : ∀ n, d n ≡ 2 * w n [ZMOD 4] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := h n
    rw [n25_d_sum_symm (fun k ↦ (-1) ^ k.natAbs * n25_dext d (n - k ^ 2))
      (fun k ↦ by simp only [Int.natAbs_neg, neg_sq]) n] at hn
    simp only [Int.natAbs_zero, pow_zero, one_mul] at hn
    rw [show (n : ℤ) - 0 ^ 2 = n by ring, n25_dext_natCast] at hn
    have hev : (2 : ℤ) ∣ ∑ j ∈ range n,
        (-1) ^ ((j : ℤ) + 1).natAbs * n25_dext d (n - ((j : ℤ) + 1) ^ 2) := by
      refine dvd_sum fun j _ ↦ Dvd.dvd.mul_left ?_ _
      rw [n25_dext]
      split_ifs with hneg
      · exact dvd_zero _
      · have hlt : ((n : ℤ) - ((j : ℤ) + 1) ^ 2).toNat < n := by
          have : (0 : ℤ) < ((j : ℤ) + 1) ^ 2 := by positivity
          omega
        have := ih _ hlt
        rw [Int.modEq_iff_dvd] at this
        obtain ⟨t, ht⟩ := this
        exact ⟨w _ - 2 * t, by linear_combination -ht⟩
    obtain ⟨t, ht⟩ := hev
    rw [Int.modEq_iff_dvd] at hn ⊢
    obtain ⟨u, hu⟩ := hn
    exact ⟨u + t, by rw [ht] at hu; linear_combination hu⟩

/-! ## Theorem 263 -/

/-- **Theorem 263** (v244; Observation M98 of v235), given Lemma P330: for `n ≥ 1`,
(M0) `c(ψ₀; n) ≡ H(60n − 1) + 2A₀(60n − 1) (mod 4)` and
(M0′) `c(ψ₀; n) + c(F₃(1, 1); n) ≡ H(60n − 1) + R₀(60n − 1) (mod 4)`; for `n ≥ 0`,
(M1) `c(ψ₁; n) ≡ H(60n + 11) + 2B₁(60n + 11) (mod 4)` and
(M1′) `c(ψ₁; n) + c(F₁(1, 1); n) ≡ H(60n + 11) + R₁(60n + 11) (mod 4)`.

Scope: v244 Lemma P330 is the named hypothesis `n25_HypP330` (holomorphic projection and the
valence formula; not formalised). The coefficients are those of the series
`n25_dpsi0, n25_dpsi1, n25_dF3, n25_dF1 : ℤ⟦X⟧` (`n25_dcψ0`, …); `H` is `n25_H` (reduced forms
with weights, `Z4.z4_H3 / 3`), and the statement includes that `H(60n − 1)`, `H(60n + 11)` are
integers `h`; `A₀, B₀, A₁, B₁` are the counts on `𝓕(D)` (`n25_dA0`, …) and `R₀ = A₀ + B₀`,
`R₁ = A₁ + B₁` as in the text's notation; `60n − 1` is a natural number (`n ≥ 1`). Lemmas P329
(b), P331 and v235 Lemma P312 (a) are used in their formalised forms (`T4.lemmaP329_b`,
`n25_lemmaP331`, `n25_lemmaP312_a`); the last step of the text (multiplying by `θ₄`, with
`θ₄² ≡ 1`, `2θ₄ ≡ 2 mod 4`) is replaced by an induction on `n`.
[formalises: v244 Theorem 263 (given Lemma P330)] -/
theorem n25_theorem263 (hP : n25_HypP330) :
    (∀ n : ℕ, 1 ≤ n → ∃ h : ℤ, n25_H (60 * (n : ℤ) - 1) = h ∧
      n25_dcψ0 n ≡ h + 2 * (n25_dA0 (60 * n - 1) : ℤ) [ZMOD 4] ∧
      n25_dcψ0 n + n25_dcF3 n ≡
        h + ((n25_dA0 (60 * n - 1) : ℤ) + n25_dB0 (60 * n - 1)) [ZMOD 4]) ∧
    ∀ n : ℕ, ∃ h : ℤ, n25_H (60 * (n : ℤ) + 11) = h ∧
      n25_dcψ1 n ≡ h + 2 * (n25_dB1 (60 * n + 11) : ℤ) [ZMOD 4] ∧
      n25_dcψ1 n + n25_dcF1 n ≡
        h + ((n25_dA1 (60 * n + 11) : ℤ) + n25_dB1 (60 * n + 11)) [ZMOD 4] := by
  obtain ⟨hψ0, hψ1, -, -⟩ := lemmaP329_b (K := ℚ)
  obtain ⟨⟨-, hF3⟩, hF1⟩ := n25_lemmaP312_a
  have hext : ∀ (a : ℕ → ℤ) (dc : ℤ), dc < 60 → ∀ m : ℤ,
      n25_dext (fun n ↦ a n - n25_dhN (60 * (n : ℤ) + dc)) m =
        n25_dext a m - n25_dhN (60 * m + dc) := by
    intro a dc hdc m
    simp only [n25_dext]
    split_ifs with hm
    · rw [n25_dhN_nonpos (by omega)]; rfl
    · rw [Int.toNat_of_nonneg (by omega)]
  constructor
  · have key := n25_d_invert (fun n ↦ n25_dcψ0 n - n25_dhN (60 * (n : ℤ) + -1))
      (fun n ↦ if n = 0 then 0 else (n25_dA0 (60 * n - 1) : ℤ)) fun n ↦ by
        simp only [hext n25_dcψ0 (-1) (by norm_num)]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have h0 : n25_dcψ0 0 = 0 := by simp [n25_dcψ0, n25_dpsi0, n25_dposPoch]
          simp [n25_dext, h0, n25_dhN_nonpos]
        · rw [ite_eq_right (by omega)]
          exact (n25_d_core (Or.inl ⟨rfl, rfl⟩) hP n25_dcψ0 t4_ψ0 n25_d_coeff_ψ0 hψ0 n
            (60 * n - 1) (by omega)).trans (n25_d_sum_diff1 n (60 * n - 1) (by omega))
    intro n hn
    have k := key n
    have f3 := hF3 n hn
    rw [ite_eq_right (by omega)] at k
    refine ⟨n25_dhN (60 * (n : ℤ) + -1), ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg]; exact n25_d_H_eq _ (by omega)
    · unfold Int.ModEq at k ⊢; omega
    · unfold Int.ModEq at k ⊢; omega
  · have key := n25_d_invert (fun n ↦ n25_dcψ1 n - n25_dhN (60 * (n : ℤ) + 11))
      (fun n ↦ (n25_dB1 (60 * n + 11) : ℤ)) fun n ↦ by
        simp only [hext n25_dcψ1 11 (by norm_num)]
        exact (n25_d_core (Or.inr ⟨rfl, rfl⟩) hP n25_dcψ1 t4_ψ1 n25_d_coeff_ψ1 hψ1 n
          (60 * n + 11) (by omega)).trans (n25_d_sum_diff3 n (60 * n + 11) (by omega))
    intro n
    have k := key n
    have f1 := hF1 n
    refine ⟨n25_dhN (60 * (n : ℤ) + 11), n25_d_H_eq _ (by omega), ?_, ?_⟩
    · unfold Int.ModEq at k ⊢; omega
    · unfold Int.ModEq at k ⊢; omega

end MockTheta.N25
