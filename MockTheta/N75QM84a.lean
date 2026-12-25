module

public import MockTheta.N75QT220
public import MockTheta.N75QFour
public import MockTheta.N75QRow
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Tactic

/-!
# v209 Observation M84 (a): the criterion for linear independence

For the vector `G = (u, 𝔳 + 𝔴, 𝔳 − 𝔴)` of `MockTheta.N75QT220`:

* `n75_q_cf_eq`: the coefficient of the component `p` at the frequency `D/(16(2k + 1)(2k + 2))`
  is `n75_q_Mc/2`, an integer computed row by row (`MockTheta.N75QRow`);
* `n75_q_cf_zero`: it vanishes unless `D ≡ n75_q_Dk (mod 16(2k + 1)(2k + 2))` (the coset `κ + ℤ`
  of the component);
* `n75_q_indep_of_ok`: a table that gives for every component a partner (the other component
  of its coset, or itself) and two frequencies of its coset, with a nonzero coefficient resp. a
  nonzero `2 × 2` determinant, and no third component in that coset (`n75_q_ok k = true`),
  proves that the components are linearly independent.
-/

@[expose] public section

open Complex Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N73 MockTheta.V209
  MockTheta.ZwegersS MockTheta.N64
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- `16(2k + 1)(2k + 2)`: the frequencies lie in `ℤ/(16(2k + 1)(2k + 2))`. -/
def n75_q_Ln (k : ℕ) : ℕ := 16 * (2 * k + 1) * (2 * k + 2)

/-- A box size with `2|D| ≤ s²`. -/
def n75_q_bz (D : ℤ) : ℕ := Nat.sqrt (2 * D.natAbs) + 1

lemma n75_q_bz_spec (D : ℤ) : 2 * |D| ≤ (n75_q_bz D : ℤ) * n75_q_bz D := by
  have h := Nat.lt_succ_sqrt (2 * D.natAbs)
  have e : ((2 * D.natAbs : ℕ) : ℤ) = 2 * |D| := by push_cast; ring
  unfold n75_q_bz
  rw [← e]
  exact_mod_cast h.le

/-- `2c` of the component `(a, i, t)` at the frequency `D/(16(2k + 1)(2k + 2))`. -/
def n75_q_Mc (k a i t : ℕ) (D : ℤ) : ℤ :=
  if a = 0 then n75_q_ctL k (2 * (i : ℤ)) (2 * (2 * (t : ℤ) + 1)) D 0 1 (n75_q_bz D)
  else if a = 1 then
    n75_q_ctL k (2 * (i : ℤ) + 1) (2 * (t : ℤ) + 1) D 1 1 (n75_q_bz D) +
      n75_q_ctL k (2 * (i : ℤ) + 1) (2 * ((2 * k - t : ℕ) : ℤ) + 1) D (-1)
        (-n64_sgn ((k : ℤ) - t)) (n75_q_bz D)
  else
    n75_q_ctL k (2 * (i : ℤ) + 1) (2 * (t : ℤ) + 1) D 1 (-1) (n75_q_bz D) +
      n75_q_ctL k (2 * (i : ℤ) + 1) (2 * ((2 * k - t : ℕ) : ℤ) + 1) D (-1)
        (n64_sgn ((k : ℤ) - t)) (n75_q_bz D)

/-- `16(2k + 1)(2k + 2)·κ` of the component `(a, i, t)`. -/
def n75_q_Dk (k a i t : ℕ) : ℤ :=
  if a = 0 then (2 * k + 1) * (2 * (i : ℤ)) ^ 2 - (2 * k + 2) * (2 * (2 * (t : ℤ) + 1)) ^ 2
  else (2 * k + 1) * (2 * (i : ℤ) + 1) ^ 2 - (2 * k + 2) * (2 * (t : ℤ) + 1) ^ 2 +
    if a = 1 then 0 else 8 * (2 * k + 1) * (2 * k + 2)

variable {k : ℕ}

/-- The triple of natural numbers of a component. -/
def n75_q_tr (p : n75_q_I k) : ℕ × ℕ × ℕ := ((p.1 : ℕ), (p.2.1 : ℕ), (p.2.2 : ℕ))

lemma n75_q_tr_inj {p q : n75_q_I k} (h : n75_q_tr p = n75_q_tr q) : p = q := by
  simp only [n75_q_tr, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

lemma n75_q_Ln_cast : ((n75_q_Ln k : ℕ) : ℝ) = 16 * (2 * k + 1) * (2 * k + 2) := by
  simp [n75_q_Ln]

lemma n75_q_kap_eq (p : n75_q_I k) :
    n75_q_kap k p = (n75_q_Dk k p.1 p.2.1 p.2.2 : ℝ) / (n75_q_Ln k : ℝ) := by
  rw [n75_q_Ln_cast]
  obtain ⟨a, x⟩ := p
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  match a with
  | 0 =>
    simp only [n75_q_kap, n75_q_kapc, n75_q_aE, n75_q_Dk, Fin.val_zero, if_true]
    rw [ev_eq_od, QQ_od]; push_cast; field_simp
  | 1 =>
    simp only [n75_q_kap, n75_q_kapc, n75_q_y1, n75_q_Dk, Fin.val_one, one_ne_zero, if_false,
      if_true]
    rw [QQ_od]; push_cast; field_simp; ring
  | 2 =>
    simp only [n75_q_kap, n75_q_kapc, n75_q_y1, n75_q_Dk, Fin.val_two, OfNat.ofNat_ne_zero,
      if_false, OfNat.ofNat_ne_one]
    rw [QQ_od]; push_cast; field_simp; ring

lemma n75_q_hQL (p : n75_q_I k) (j : n75_q_J) (hj : n75_q_cc k p.1 p.2 j ≠ 0) :
    ∃ z : ℤ, n75_q_QQc k p.1 p.2 j * (n75_q_Ln k : ℕ) = z := by
  obtain ⟨z, hz⟩ := (n75_q_hyp p).hcos j hj
  refine ⟨n75_q_Dk k p.1 p.2.1 p.2.2 + z * n75_q_Ln k, ?_⟩
  rw [hz, n75_q_kap_eq]
  have : ((n75_q_Ln k : ℕ) : ℝ) ≠ 0 := by rw [n75_q_Ln_cast]; positivity
  push_cast; field_simp

/-- **Outside its coset a component has no coefficients.** -/
lemma n75_q_cf_zero (p : n75_q_I k) (D : ℤ)
    (hD : (D - n75_q_Dk k p.1 p.2.1 p.2.2) % (n75_q_Ln k : ℤ) ≠ 0) :
    n75_q_cf (n75_q_cc k p.1 p.2) (n75_q_QQc k p.1 p.2) ((D : ℝ) / (n75_q_Ln k : ℝ)) = 0 := by
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  by_cases hc : n75_q_cc k p.1 p.2 j = 0
  · simp [hc]
  refine ite_eq_right_iff.2 fun hq ↦ absurd ?_ hD
  obtain ⟨z, hz⟩ := (n75_q_hyp p).hcos j hc
  rw [n75_q_kap_eq, hq] at hz
  have hL : ((n75_q_Ln k : ℕ) : ℝ) ≠ 0 := by rw [n75_q_Ln_cast]; positivity
  have : ((D - n75_q_Dk k p.1 p.2.1 p.2.2 : ℤ) : ℝ) = ((z * n75_q_Ln k : ℤ) : ℝ) := by
    push_cast
    field_simp at hz
    linarith
  rw [Int.cast_inj.1 this]
  exact Int.mul_emod_left _ _

/-! ### The coefficients as integers -/

lemma n75_q_term (X₀ Y₀ D a b : ℤ) (n : ℤ × ℤ) (s : ℂ) (hs : s = (a : ℂ) + b * (-1) ^ (n.1 + n.2)) :
    (if QQ k (pt (od k X₀ Y₀) n) = (D : ℝ) / (n75_q_Ln k : ℝ) then
      ((rhoA k (pt (od k X₀ Y₀) n) + rhoP k (pt (od k X₀ Y₀) n) : ℝ) : ℂ) * s else 0) =
      (n75_q_ct k X₀ Y₀ D a b n : ℂ) / 2 := by
  rw [hs, ← n75_q_ct_eq, n75_q_Ln_cast]

lemma n75_q_summ_ct (X₀ Y₀ D a b : ℤ) :
    Summable fun n ↦ (n75_q_ct k X₀ Y₀ D a b n : ℂ) / 2 :=
  summable_of_ne_finset_zero (s := n64_box k X₀ Y₀ (n75_q_bz D)) fun n hn ↦ by
    by_contra h
    exact hn (n64_mem_box (n75_q_bz_spec D) n (n75_q_ct_cterm (a := a) (b := b) fun h0 ↦
      h (by simp [h0])))

lemma n75_q_tsum_ct (X₀ Y₀ D a b : ℤ) :
    ∑' n, (n75_q_ct k X₀ Y₀ D a b n : ℂ) / 2 = (n75_q_ctL k X₀ Y₀ D a b (n75_q_bz D) : ℂ) / 2 := by
  rw [tsum_div_const, n75_q_ct_sum (n75_q_bz_spec D)]

lemma n75_q_cf_U (x : n75_q_Ix k) (D : ℤ) :
    n75_q_cf (n75_q_cU k x) (n75_q_QU k x) ((D : ℝ) / (n75_q_Ln k : ℝ)) =
      (n75_q_ctL k (2 * ((x.1 : ℕ) : ℤ)) (2 * (2 * ((x.2 : ℕ) : ℤ) + 1)) D 0 1 (n75_q_bz D) : ℂ) /
        2 := by
  have h1 : ∀ n, (fun j ↦ if n75_q_QU k x j = (D : ℝ) / (n75_q_Ln k : ℝ) then n75_q_cU k x j
      else 0) (Sum.inl n) = (n75_q_ct k (2 * ((x.1 : ℕ) : ℤ)) (2 * (2 * ((x.2 : ℕ) : ℤ) + 1)) D
        0 1 n : ℂ) / 2 := fun n ↦ by
    simp only [n75_q_QU, n75_q_cU, Sum.elim_inl, n75_q_w, n75_q_aE]
    simp only [ev_eq_od]
    exact n75_q_term _ _ _ _ _ n _ (by simp)
  have h2 : ∀ n, (fun j ↦ if n75_q_QU k x j = (D : ℝ) / (n75_q_Ln k : ℝ) then n75_q_cU k x j
      else 0) (Sum.inr n) = 0 := fun n ↦ by
    simp [n75_q_QU, n75_q_cU]
  rw [n75_q_cf, Summable.tsum_sum
    (by simpa only [Function.comp_def, h1] using n75_q_summ_ct _ _ _ _ _)
    (by simpa only [Function.comp_def, h2] using summable_zero)]
  simp only [h1, h2, tsum_zero, add_zero]
  exact n75_q_tsum_ct _ _ _ _ _

lemma n75_q_cf_S (e : ℕ) (x : n75_q_Ix k) (D b1 b2 : ℤ)
    (hb1 : (b1 : ℂ) = (-1) ^ e * (-1 : ℂ) ^ (0 : ℤ))
    (hb2 : (b2 : ℂ) = -((-1) ^ e * (-1 : ℂ) ^ ((k : ℤ) - (x.2 : ℕ)))) :
    n75_q_cf (n75_q_cS k e x) (n75_q_QS k x) ((D : ℝ) / (n75_q_Ln k : ℝ)) =
      ((n75_q_ctL k (2 * ((x.1 : ℕ) : ℤ) + 1) (2 * ((x.2 : ℕ) : ℤ) + 1) D 1 b1 (n75_q_bz D) +
        n75_q_ctL k (2 * ((x.1 : ℕ) : ℤ) + 1) (2 * ((2 * k - (x.2 : ℕ) : ℕ) : ℤ) + 1) D (-1) b2
          (n75_q_bz D) : ℤ) : ℂ) / 2 := by
  have h1 : ∀ n, (fun j ↦ if n75_q_QS k x j = (D : ℝ) / (n75_q_Ln k : ℝ) then n75_q_cS k e x j
      else 0) (Sum.inl n) = (n75_q_ct k (2 * ((x.1 : ℕ) : ℤ) + 1) (2 * ((x.2 : ℕ) : ℤ) + 1) D
        1 b1 n : ℂ) / 2 := fun n ↦ by
    simp only [n75_q_QS, n75_q_cS, Sum.elim_inl, n75_q_w, n75_q_y1]
    exact n75_q_term _ _ _ _ _ n _ (by rw [hb1]; push_cast; ring)
  have h2 : ∀ n, (fun j ↦ if n75_q_QS k x j = (D : ℝ) / (n75_q_Ln k : ℝ) then n75_q_cS k e x j
      else 0) (Sum.inr n) = (n75_q_ct k (2 * ((x.1 : ℕ) : ℤ) + 1)
        (2 * ((2 * k - (x.2 : ℕ) : ℕ) : ℤ) + 1) D (-1) b2 n : ℂ) / 2 := fun n ↦ by
    simp only [n75_q_QS, n75_q_cS, Sum.elim_inr, n75_q_w, n75_q_y2]
    exact n75_q_term _ _ _ _ _ n _ (by rw [hb2]; push_cast; ring)
  rw [n75_q_cf, Summable.tsum_sum
    (by simpa only [Function.comp_def, h1] using n75_q_summ_ct _ _ _ _ _)
    (by simpa only [Function.comp_def, h2] using n75_q_summ_ct _ _ _ _ _)]
  simp only [h1, h2]
  rw [n75_q_tsum_ct, n75_q_tsum_ct]
  push_cast; ring

/-- **The coefficient of a component** is `n75_q_Mc/2`. -/
lemma n75_q_cf_eq (p : n75_q_I k) (D : ℤ) :
    n75_q_cf (n75_q_cc k p.1 p.2) (n75_q_QQc k p.1 p.2) ((D : ℝ) / (n75_q_Ln k : ℝ)) =
      (n75_q_Mc k p.1 p.2.1 p.2.2 D : ℂ) / 2 := by
  obtain ⟨a, x⟩ := p
  match a with
  | 0 =>
    simp only [n75_q_cc, n75_q_QQc, n75_q_Mc, Fin.val_zero, if_true]
    exact n75_q_cf_U x D
  | 1 =>
    simp only [n75_q_cc, n75_q_QQc, n75_q_Mc, Fin.val_one, one_ne_zero, if_false, if_true]
    refine n75_q_cf_S 0 x D 1 _ (by simp) ?_
    push_cast; rw [n64_sgn_cast]; ring
  | 2 =>
    simp only [n75_q_cc, n75_q_QQc, n75_q_Mc, Fin.val_two, OfNat.ofNat_ne_zero, if_false,
      OfNat.ofNat_ne_one]
    refine n75_q_cf_S 1 x D (-1) _ (by simp) ?_
    rw [n64_sgn_cast]; ring

/-! ### The criterion -/

/-- All triples `(a, i, t)`, `a < 3`, `i < 2k + 2`, `t < k`. -/
def n75_q_allN (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun a ↦ (List.range (2 * k + 2)).flatMap fun i ↦
    (List.range k).map fun t ↦ (a, i, t)

lemma n75_q_mem_allN (p : n75_q_I k) : n75_q_tr p ∈ n75_q_allN k := by
  simp only [n75_q_allN, List.mem_flatMap, List.mem_range, List.mem_map, n75_q_tr]
  exact ⟨p.1, p.1.2, p.2.1, p.2.1.2, p.2.2, p.2.2.2, rfl⟩

/-- The check of one entry `(p, q, F, G)` of the table. -/
def n75_q_ok1 (k : ℕ) (p q : ℕ × ℕ × ℕ) (F G : ℤ) : Bool :=
  decide (q.1 < 3 ∧ q.2.1 < 2 * k + 2 ∧ q.2.2 < k) && decide (F ≠ 0) && decide (G ≠ 0) &&
    (n75_q_allN k).all (fun r ↦ decide (r = p) || decide (r = q) ||
      (decide ((F - n75_q_Dk k r.1 r.2.1 r.2.2) % (n75_q_Ln k : ℤ) ≠ 0) &&
        decide ((G - n75_q_Dk k r.1 r.2.1 r.2.2) % (n75_q_Ln k : ℤ) ≠ 0))) &&
    if q = p then decide (n75_q_Mc k p.1 p.2.1 p.2.2 F ≠ 0)
    else decide (n75_q_Mc k p.1 p.2.1 p.2.2 F * n75_q_Mc k q.1 q.2.1 q.2.2 G -
      n75_q_Mc k q.1 q.2.1 q.2.2 F * n75_q_Mc k p.1 p.2.1 p.2.2 G ≠ 0)

/-- The check of a table: it lists every component once, and every entry passes. -/
def n75_q_ok (k : ℕ) (T : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℤ × ℤ)) : Bool :=
  decide (T.map Prod.fst = n75_q_allN k) && T.all fun e ↦ n75_q_ok1 k e.1 e.2.1 e.2.2.1 e.2.2.2

/-- A linear relation between the components gives the relation between their coefficients. -/
lemma n75_q_rel (g : n75_q_I k → ℂ)
    (hg : ∀ τ : ℂ, 0 < τ.im → ∑ p, g p * n75_q_G k p τ = 0) {D : ℤ} (hD : D ≠ 0) :
    ∑ p, g p * ((n75_q_Mc k p.1 p.2.1 p.2.2 D : ℂ) / 2) = 0 := by
  have hL : 0 < n75_q_Ln k := by unfold n75_q_Ln; positivity
  have := n75_q_rel_coef (μ := n75_q_mu k) Finset.univ (cc := fun p ↦ n75_q_cc k p.1 p.2)
    (QQ := fun p ↦ n75_q_QQc k p.1 p.2) n75_q_hyp hL n75_q_hQL g
    (fun τ hτ ↦ by simpa only [n75_q_G_eq _ hτ] using hg τ hτ) (f := (D : ℝ) / (n75_q_Ln k : ℝ))
    ⟨D, by field_simp⟩ (div_ne_zero (Int.cast_ne_zero.2 hD) (by positivity))
  simpa only [n75_q_cf_eq] using this

/-- **The criterion**: with a valid table the components are linearly independent. -/
theorem n75_q_indep_of_ok {T : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℤ × ℤ)}
    (hT : n75_q_ok k T = true) (g : n75_q_I k → ℂ)
    (hg : ∀ τ : ℂ, 0 < τ.im → ∑ p, g p * n75_q_G k p τ = 0) (p : n75_q_I k) : g p = 0 := by
  simp only [n75_q_ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hT
  obtain ⟨hmap, hall⟩ := hT
  have hm := n75_q_mem_allN p
  rw [← hmap, List.mem_map] at hm
  obtain ⟨⟨p3, q3, F, G⟩, he, hp3⟩ := hm
  simp only at hp3
  have h1 := hall _ he
  simp only [n75_q_ok1, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h1
  obtain ⟨⟨⟨⟨hq, hF⟩, hG⟩, hcos⟩, hdet⟩ := h1
  subst hp3
  set q : n75_q_I k := (⟨q3.1, hq.1⟩, ⟨q3.2.1, hq.2.1⟩, ⟨q3.2.2, hq.2.2⟩)
  have hqt : n75_q_tr q = q3 := rfl
  -- the other components vanish at `F` and `G`
  have hvan : ∀ r : n75_q_I k, r ≠ p → r ≠ q → ∀ D ∈ ({F, G} : Finset ℤ),
      g r * ((n75_q_Mc k r.1 r.2.1 r.2.2 D : ℂ) / 2) = 0 := by
    intro r hrp hrq D hD
    have hc := hcos (n75_q_tr r) (n75_q_mem_allN r)
    have hr1 : ¬ n75_q_tr r = n75_q_tr p := fun h ↦ hrp (n75_q_tr_inj h)
    have hr2 : ¬ n75_q_tr r = q3 := fun h ↦ hrq (n75_q_tr_inj (h.trans hqt.symm))
    simp only [hr1, hr2, false_or] at hc
    rw [← n75_q_cf_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · rw [n75_q_cf_zero r _ hc.1, mul_zero]
    · rw [n75_q_cf_zero r _ hc.2, mul_zero]
  have hRF := n75_q_rel g hg hF
  have hRG := n75_q_rel g hg hG
  by_cases hqp : q3 = n75_q_tr p
  · rw [if_pos hqp, decide_eq_true_eq] at hdet
    have hqp' : q = p := n75_q_tr_inj (hqt.trans hqp)
    rw [Finset.sum_eq_single p (fun r _ hr ↦ hvan r hr (hqp' ▸ hr) F (by simp))
      (by simp)] at hRF
    have hM : (n75_q_Mc k p.1 p.2.1 p.2.2 F : ℂ) / 2 ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.2 hdet) two_ne_zero
    exact (mul_eq_zero.1 hRF).resolve_right hM
  · rw [if_neg hqp, decide_eq_true_eq] at hdet
    have hqp' : q ≠ p := fun h ↦ hqp (by rw [← hqt, h])
    have hsub : ∀ D ∈ ({F, G} : Finset ℤ), ∑ r, g r * ((n75_q_Mc k r.1 r.2.1 r.2.2 D : ℂ) / 2) =
        g p * ((n75_q_Mc k p.1 p.2.1 p.2.2 D : ℂ) / 2) +
          g q * ((n75_q_Mc k q.1 q.2.1 q.2.2 D : ℂ) / 2) := by
      intro D hD
      rw [← Finset.sum_pair (f := fun r ↦ g r * ((n75_q_Mc k r.1 r.2.1 r.2.2 D : ℂ) / 2))
        hqp'.symm]
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact hvan r hr.1 hr.2 D hD
    rw [hsub F (by simp)] at hRF
    rw [hsub G (by simp)] at hRG
    have hdet' : ((n75_q_Mc k p.1 p.2.1 p.2.2 F * n75_q_Mc k q.1 q.2.1 q.2.2 G -
        n75_q_Mc k q.1 q.2.1 q.2.2 F * n75_q_Mc k p.1 p.2.1 p.2.2 G : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 hdet
    have key : g p * ((n75_q_Mc k p.1 p.2.1 p.2.2 F * n75_q_Mc k q.1 q.2.1 q.2.2 G -
        n75_q_Mc k q.1 q.2.1 q.2.2 F * n75_q_Mc k p.1 p.2.1 p.2.2 G : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination (2 * (n75_q_Mc k q.1 q.2.1 q.2.2 G : ℂ)) * hRF -
        (2 * (n75_q_Mc k q.1 q.2.1 q.2.2 F : ℂ)) * hRG
    exact (mul_eq_zero.1 key).resolve_right hdet'

/-! ### Linear independence -/

/-- The 6k(k + 1) functions `u_{α,β}`, `𝔳_{j,l}`, `𝔴_{j,l}` on the upper half-plane. -/
def n75_q_B (k : ℕ) (p : n75_q_I k) (τ : UpperHalfPlane) : ℂ :=
  match p.1 with
  | 0 => uK k p.2.1 p.2.2 τ
  | 1 => vK k p.2.1 p.2.2 τ
  | 2 => wK k p.2.1 p.2.2 τ

/-- From the criterion: `u`, `𝔳`, `𝔴` are linearly independent. -/
theorem n75_q_linIndep_of_ok {T : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℤ × ℤ)}
    (hT : n75_q_ok k T = true) : LinearIndependent ℂ (n75_q_B k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set g' : n75_q_I k → ℂ := fun p ↦ match p.1 with
    | 0 => g p
    | 1 => (g (1, p.2) + g (2, p.2)) / 2
    | 2 => (g (1, p.2) - g (2, p.2)) / 2
  have hrel : ∀ τ : ℂ, 0 < τ.im → ∑ p, g' p * n75_q_G k p τ = 0 := by
    intro τ hτ
    have h0 := congrFun hg (UpperHalfPlane.mk τ hτ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [← h0, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [g', n75_q_G, n75_q_Gc, n75_q_B, UpperHalfPlane.coe_mk]
    ring
  have h0 := n75_q_indep_of_ok hT g' hrel
  intro p
  obtain ⟨a, x⟩ := p
  have e1 := h0 (1, x)
  have e2 := h0 (2, x)
  simp only [g'] at e1 e2
  match a with
  | 0 => simpa [g'] using h0 (0, x)
  | 1 => linear_combination e1 + e2
  | 2 => linear_combination e1 - e2

end MockTheta.N75
