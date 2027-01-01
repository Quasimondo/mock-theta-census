module

public import MockTheta.Theorem226
import Mathlib.Tactic

/-!
# v213 Corollary 76: the fields of the coefficients

For `r` with `r² ∈ ℚ`, call `(u, v)` a conjugate pair if `u = c + e·r` and `v = c − e·r` with
`c, e ∈ ℚ`. Sums, products, rational multiples and (for `u, v ≠ 0`) inverses of conjugate pairs are
conjugate pairs; so the recipe (S) with rational `A`, `B` maps a conjugate pair `(y, ȳ)` to a
conjugate pair. At `y = (√5 − 1)/2` (`r = √5`) and `y = e^{−2πi/3}` (`r = √−3`) the conjugate is
`ȳ = −1 − y`, and with the parity `a_j(½, ¼; −1 − y) = (−1)^j·a_j(½, ¼; y)` the coefficient is
rational for even `j` and a rational multiple of `r` for odd `j`.
-/

@[expose] public section

open Complex Real PowerSeries

noncomputable section

namespace MockTheta.V213

open MockTheta.V190

/-! ### Conjugate pairs -/

/-- `u = c + e·r` and `v = c − e·r` with `c, e ∈ ℚ`. -/
def QR (r u v : ℂ) : Prop := ∃ c e : ℚ, u = c + e * r ∧ v = c - e * r

namespace QR

variable {r u v u' v' : ℂ} {d : ℚ}

lemma rat (r : ℂ) (q : ℚ) : QR r q q := ⟨q, 0, by simp, by simp⟩

lemma add (h1 : QR r u v) (h2 : QR r u' v') : QR r (u + u') (v + v') := by
  obtain ⟨c, e, rfl, rfl⟩ := h1
  obtain ⟨c', e', rfl, rfl⟩ := h2
  exact ⟨c + c', e + e', by push_cast; ring, by push_cast; ring⟩

lemma neg (h : QR r u v) : QR r (-u) (-v) := by
  obtain ⟨c, e, rfl, rfl⟩ := h
  exact ⟨-c, -e, by push_cast; ring, by push_cast; ring⟩

lemma ratMul (q : ℚ) (h : QR r u v) : QR r (q * u) (q * v) := by
  obtain ⟨c, e, rfl, rfl⟩ := h
  exact ⟨q * c, q * e, by push_cast; ring, by push_cast; ring⟩

lemma mul (hr : r ^ 2 = d) (h1 : QR r u v) (h2 : QR r u' v') : QR r (u * u') (v * v') := by
  obtain ⟨c, e, rfl, rfl⟩ := h1
  obtain ⟨c', e', rfl, rfl⟩ := h2
  refine ⟨c * c' + d * e * e', c * e' + e * c', ?_, ?_⟩ <;> push_cast <;>
    linear_combination ((e : ℂ) * e') * hr

lemma inv (hr : r ^ 2 = d) (h : QR r u v) (hu : u ≠ 0) (hv : v ≠ 0) : QR r u⁻¹ v⁻¹ := by
  obtain ⟨c, e, rfl, rfl⟩ := h
  have hN : (c + e * r) * (c - e * r) = ((c ^ 2 - d * e ^ 2 : ℚ) : ℂ) := by
    push_cast; linear_combination (-(e : ℂ) ^ 2) * hr
  have hN0 : ((c ^ 2 - d * e ^ 2 : ℚ) : ℂ) ≠ 0 := hN ▸ mul_ne_zero hu hv
  refine ⟨c / (c ^ 2 - d * e ^ 2), -e / (c ^ 2 - d * e ^ 2), ?_, ?_⟩
  · have : (c + e * r : ℂ)⁻¹ = (c - e * r) / ((c ^ 2 - d * e ^ 2 : ℚ) : ℂ) := by
      rw [← hN]; field_simp
    rw [this]; push_cast; ring
  · have : (c - e * r : ℂ)⁻¹ = (c + e * r) / ((c ^ 2 - d * e ^ 2 : ℚ) : ℂ) := by
      rw [← hN]; field_simp
    rw [this]; push_cast; ring

lemma pow (hr : r ^ 2 = d) (h : QR r u v) (n : ℕ) : QR r (u ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using rat r 1
  | succ n ih => simpa [pow_succ] using ih.mul hr h

lemma sum {ι : Type*} (s : Finset ι) {f g : ι → ℂ} (h : ∀ i ∈ s, QR r (f i) (g i)) :
    QR r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rat r 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end QR

/-- The coefficients of `F` and `G` are conjugate pairs. -/
def QS (r : ℂ) (F G : ℂ⟦X⟧) : Prop := ∀ n, QR r (coeff n F) (coeff n G)

namespace QS

variable {r : ℂ} {d : ℚ} {F G F' G' : ℂ⟦X⟧}

lemma add (h1 : QS r F G) (h2 : QS r F' G') : QS r (F + F') (G + G') := fun n ↦ by
  simpa using (h1 n).add (h2 n)

lemma mul (hr : r ^ 2 = d) (h1 : QS r F G) (h2 : QS r F' G') : QS r (F * F') (G * G') :=
  fun n ↦ by
    simp only [coeff_mul]
    exact QR.sum _ fun p _ ↦ (h1 p.1).mul hr (h2 p.2)

lemma ofC {a b : ℂ} (h : QR r a b) : QS r (PowerSeries.C a) (PowerSeries.C b) := fun n ↦ by
  by_cases hn : n = 0
  · simpa [hn, coeff_C] using h
  · simpa [hn, coeff_C] using QR.rat r 0

lemma one : QS r 1 1 := by simpa using ofC (QR.rat r 1)

lemma pow (hr : r ^ 2 = d) (h : QS r F G) (k : ℕ) : QS r (F ^ k) (G ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => simpa [pow_succ] using ih.mul hr h

lemma mk {f g : ℕ → ℂ} (h : ∀ n, QR r (f n) (g n)) : QS r (PowerSeries.mk f) (PowerSeries.mk g) :=
  fun n ↦ by simpa [coeff_mk] using h n

lemma eRecA' (hr : r ^ 2 = d) {q q' : ℕ → ℂ⟦X⟧} (hq : ∀ m, QS r (q m) (q' m)) (k : ℕ) :
    QS r (eRecA q k) (eRecA q' k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simpa [eRecA_zero] using one
    · intro n
      simp only [eRecA_succ, PowerSeries.coeff_smul, map_sum, smul_eq_mul]
      have e1 : ((k : ℂ) + 1)⁻¹ = (((k + 1 : ℚ)⁻¹ : ℚ) : ℂ) := by push_cast; ring
      rw [e1]
      refine QR.ratMul _ (QR.sum _ fun i hi ↦ ?_)
      have e2 : ((i : ℂ) + 1) = ((i + 1 : ℚ) : ℂ) := by push_cast; ring
      rw [e2]
      exact QR.ratMul _ (((hq _).mul hr (ih _ (by have := Finset.mem_range.1 hi; omega))) n)

end QS

variable {r : ℂ} {d : ℚ}

lemma QR.eRec (hr : r ^ 2 = d) {q q' : ℕ → ℂ} (hq : ∀ m, QR r (q m) (q' m)) (k : ℕ) :
    QR r (eRec q k) (eRec q' k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simpa [eRec_zero] using QR.rat r 1
    · simp only [eRec_succ]
      have e1 : ∀ x : ℂ, x / ((k : ℂ) + 1) = (((k + 1 : ℚ)⁻¹ : ℚ) : ℂ) * x := fun x ↦ by
        push_cast; ring
      rw [e1, e1]
      refine QR.ratMul _ (QR.sum _ fun i hi ↦ ?_)
      have e2 : ((i : ℂ) + 1) = ((i + 1 : ℚ) : ℂ) := by push_cast; ring
      rw [e2]
      exact ((QR.rat r _).mul hr (hq _)).mul hr (ih _ (by have := Finset.mem_range.1 hi; omega))

lemma QS.expS' (hr : r ^ 2 = d) {F G : ℂ⟦X⟧} (h : QS r F G) : QS r (expS F) (expS G) :=
  fun n ↦ by
    simp only [expS, coeff_mk]
    refine QR.eRec hr (fun m ↦ ?_) n
    by_cases hm : m = 0
    · simpa [hm] using QR.rat r 0
    · simpa [hm] using h m

lemma QR.fgauss (hr : r ^ 2 = d) {χ χ' : ℂ⟦X⟧} {amp amp' : ℕ → ℂ⟦X⟧} {D D' : ℂ}
    (hχ : QS r χ χ') (ha : ∀ k, QS r (amp k) (amp' k)) (hD : QR r D D') (hD0 : D ≠ 0)
    (hD0' : D' ≠ 0) (j : ℕ) : QR r (V213.fgauss χ amp D j) (V213.fgauss χ' amp' D' j) := by
  unfold V213.fgauss
  refine QR.sum _ fun x _ ↦ ?_
  have hinv := (hD.pow hr x.2.2).inv hr (pow_ne_zero _ hD0) (pow_ne_zero _ hD0')
  have e : ∀ (u : ℂ) (D : ℂ), u / (x.2.1.factorial : ℂ) * ((2 * x.2.2 - 1).doubleFactorial : ℂ) /
      D ^ x.2.2 = (((x.2.1.factorial : ℚ)⁻¹ * (2 * x.2.2 - 1).doubleFactorial : ℚ) : ℂ) * u *
        (D ^ x.2.2)⁻¹ := fun u D ↦ by push_cast; ring
  rw [e, e]
  exact (QR.ratMul _ (((hχ.pow hr _).mul hr (ha _)) _)).mul hr hinv

/-! ### The recipe (S) -/

section Recipe

variable {r y y' : ℂ} {d : ℚ} (hr : r ^ 2 = d) (hy : QR r y y')
include hr hy

lemma QR.pN (n : ℕ) : QR r (pN n y) (pN n y') := by
  unfold MockTheta.V190.pN
  refine QR.sum _ fun i _ ↦ ?_
  have : dN n i = ((∑ k ∈ Finset.range (i + 1),
      ((-1 : ℚ) ^ (i - k) * i.choose k) * (1 + k) ^ n : ℚ) : ℂ) := by
    simp only [dN, MockTheta.V190.DN]; push_cast; rfl
  rw [this]
  exact (QR.rat r _).mul hr (hy.pow hr _)

lemma QS.PS (n : ℕ) : QS r (PS y n) (PS y' n) := QS.mk fun p ↦ by
  have e : ∀ x : ℂ, x / (p.factorial : ℂ) = (((p.factorial : ℚ)⁻¹ : ℚ) : ℂ) * x := fun x ↦ by
    push_cast; ring
  rw [e, e]; exact QR.ratMul _ (QR.pN hr hy _)

lemma QS.chiS : QS r (chiS y) (chiS y') := QS.mk fun m ↦ by
  by_cases hm : m < 3
  · simpa [hm] using QR.rat r 0
  · simp only [hm, ↓reduceIte]
    have e : ∀ x : ℂ, -x / (m.factorial : ℂ) = ((-(m.factorial : ℚ)⁻¹ : ℚ) : ℂ) * x :=
      fun x ↦ by push_cast; ring
    rw [e, e]; exact QR.ratMul _ (QR.pN hr hy _)

lemma QS.ampS (B : ℚ) (k : ℕ) : QS r (ampS B y k) (ampS B y' k) := by
  refine QS.mul hr (QS.expS' hr (QS.mk fun m ↦ ?_)) (QS.eRecA' hr (fun m ↦ ?_) k)
  · by_cases hm : m = 0
    · simpa [hm] using QR.rat r 0
    · simp only [hm, ↓reduceIte]
      have e : ∀ x : ℂ, ((if m = 1 then (B : ℂ) else 0) + x / 2) / (m.factorial : ℂ) =
          (((m.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (((if m = 1 then B else 0 : ℚ) : ℂ) +
            (((1 / 2 : ℚ) : ℂ) * x)) := fun x ↦ by split_ifs <;> push_cast <;> ring
      rw [e, e]
      exact QR.ratMul _ ((QR.rat r _).add (QR.ratMul _ (QR.pN hr hy _)))
  · refine QS.add (QS.ofC ?_) (QS.mul hr (QS.ofC ?_) (QS.PS hr hy _))
    · have : (if m = 1 then (-1 / 24 : ℂ) else 0) = ((if m = 1 then -1 / 24 else 0 : ℚ) : ℂ) := by
        split_ifs <;> push_cast <;> ring
      rw [this]; exact QR.rat r _
    · have : (if m % 2 = 1 then -bc ((m + 1) / 2) else 0) =
          ((if m % 2 = 1 then -(bernoulli (2 * ((m + 1) / 2)) / (2 * ((m + 1) / 2)).factorial)
            else 0 : ℚ) : ℂ) := by
        split_ifs <;> simp [bc]
      rw [this]; exact QR.rat r _

lemma QR.aS (A B : ℚ) (j : ℕ) (hD : (A : ℂ) + y ≠ 0) (hD' : (A : ℂ) + y' ≠ 0) :
    QR r (aS A B y j) (aS A B y' j) :=
  QR.fgauss hr (QS.chiS hr hy) (fun k ↦ QS.ampS hr hy B k) ((QR.rat r A).add hy) hD hD' j

end Recipe

/-! ### The two points -/

lemma field_of_parity {r F F' x : ℂ} {j : ℕ} (hr0 : r ≠ 0) (hF : QR r F F')
    (hp : F' = (-1) ^ j * F) (hx : x = 2 ^ j * F) :
    (Even j → ∃ q : ℚ, x = q) ∧ (Odd j → ∃ q : ℚ, x = q * r) := by
  obtain ⟨c, e, rfl, rfl⟩ := hF
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [hj.neg_one_pow, one_mul] at hp
    have h1 : (e : ℂ) * r = 0 := by linear_combination (-1 / 2 : ℂ) * hp
    have he : (e : ℂ) = 0 := (mul_eq_zero.1 h1).resolve_right hr0
    exact ⟨2 ^ j * c, by rw [hx, he]; push_cast; ring⟩
  · rw [hj.neg_one_pow] at hp
    have hc : (c : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * hp
    exact ⟨2 ^ j * e, by rw [hx, hc]; push_cast; ring⟩

lemma exp_two_pi_div_three : cexp (-(2 * π / 3 * I)) = -1 / 2 - ((√3 : ℝ) : ℂ) / 2 * I := by
  rw [show -(2 * π / 3 * I) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

/-- **Corollary 76**, the fields: `α_j = a_j` is rational for even `j` and a rational multiple of
`√5` for odd `j`; `β_j = b_j` is rational for even `j` and a rational multiple of `√−3 = i√3` for
odd `j`.

[formalises: v213 Corollary 76 (the fields of α_j and β_j)]

Scope: `a_j`, `b_j` are the coefficients of the proved expansions (`aP`, `bP`), equal to `α_j`,
`β_j` by `corollary75`. The proof is that of the addendum with the Galois conjugation replaced by
conjugate pairs `(c + e·r, c − e·r)`, `c, e ∈ ℚ`, which the recipe (S) preserves. -/
theorem corollary76_fields (j : ℕ) :
    (Even j → (∃ q : ℚ, aP j = q) ∧ ∃ q : ℚ, bP j = q) ∧
      (Odd j → (∃ q : ℚ, aP j = q * ((√5 : ℝ) : ℂ)) ∧
        ∃ q : ℚ, bP j = q * (((√3 : ℝ) : ℂ) * I)) := by
  -- the point (√5 − 1)/2
  set r5 : ℂ := ((√5 : ℝ) : ℂ)
  have hr5 : r5 ^ 2 = ((5 : ℚ) : ℂ) := by
    simp only [r5]; rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hr50 : r5 ≠ 0 := ofReal_ne_zero.2 (by positivity)
  set y5 : ℂ := (((√5 - 1) / 2 : ℝ) : ℂ)
  have hy5 : QR r5 y5 (-1 - y5) :=
    ⟨-1 / 2, 1 / 2, by simp only [y5, r5]; push_cast; ring, by simp only [y5, r5]; push_cast; ring⟩
  have hF5 := QR.aS hr5 hy5 (1 / 2) (1 / 4) j
    (by simp only [y5]; push_cast; intro h; apply hr50; linear_combination 2 * h)
    (by simp only [y5]; push_cast; intro h; apply hr50; linear_combination -2 * h)
  have hα := field_of_parity hr50 (by simpa using hF5) ((corollary76 j).1 y5)
    (corollary75 j).1
  -- the point e^{−2πi/3}
  set r3 : ℂ := ((√3 : ℝ) : ℂ) * I
  have hr3 : r3 ^ 2 = ((-3 : ℚ) : ℂ) := by
    simp only [r3]; rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num), I_sq]; push_cast; ring
  have hr30 : r3 ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (by positivity)) I_ne_zero
  set y3 : ℂ := cexp (-(2 * π / 3 * I))
  have hy3e : y3 = -1 / 2 + (-1 / 2) * r3 := by
    simp only [y3, r3]; rw [exp_two_pi_div_three]; ring
  have hy3 : QR r3 y3 (-1 - y3) :=
    ⟨-1 / 2, -1 / 2, by rw [hy3e]; push_cast; ring, by rw [hy3e]; push_cast; ring⟩
  have hF3 := QR.aS hr3 hy3 (1 / 2) (1 / 4) j
    (by rw [hy3e]; push_cast; intro h; apply hr30; linear_combination -2 * h)
    (by rw [hy3e]; push_cast; intro h; apply hr30; linear_combination 2 * h)
  have hβ := field_of_parity hr30 (by simpa using hF3) ((corollary76 j).1 y3)
    (corollary75 j).2
  exact ⟨fun hj ↦ ⟨hα.1 hj, hβ.1 hj⟩, fun hj ↦ ⟨hα.2 hj, hβ.2 hj⟩⟩

/-- **Corollary 76** in full: the duality at `(½, ¼)`, the parity of `c_j`, and the fields of the
coefficients `a_j = α_j`, `b_j = β_j`.

[formalises: v213 Corollary 76]

Scope: the conjunction of `corollary76` (the two identities; the one for `c_j` for
`y₀ ≠ 0, −1, −2`) and `corollary76_fields`. -/
theorem corollary76_full (j : ℕ) :
    ((∀ y : ℂ, aS (1 / 2) (1 / 4) (-1 - y) j = (-1) ^ j * aS (1 / 2) (1 / 4) y j) ∧
      ∀ y0 : ℂ, y0 ≠ 0 → y0 ≠ -1 → y0 ≠ -2 → cR (-y0 / (1 + y0)) j = (-1) ^ j * cR y0 j) ∧
    (Even j → (∃ q : ℚ, aP j = q) ∧ ∃ q : ℚ, bP j = q) ∧
      (Odd j → (∃ q : ℚ, aP j = q * ((√5 : ℝ) : ℂ)) ∧
        ∃ q : ℚ, bP j = q * (((√3 : ℝ) : ℂ) * I)) :=
  ⟨corollary76 j, corollary76_fields j⟩

end MockTheta.V213
