module

public import MockTheta.N5M30cLead
import Mathlib.Tactic

/-!
# v144 Observation M30 (c): where the truncated rules first differ

`MockTheta.N3.n3_m30c_bounds` proves that the boxes `s ≤ 18`, `κ ≤ 16` (`F₁`) and `s ≤ 18`,
`1 ≤ κ ≤ 16` (`F₃`) of the rules of `F₁(5, ℓ)`, `F₃(5, ℓ)` agree with `−𝒩⁻_{(11,β)}`,
`+𝒩⁻_{(1,β)}` below `Q²⁷` and `Q¹⁶`. Here the first nonzero coefficient of each difference.

The difference is minus the sum of the terms outside the box. Each term (a tuple `d` of the rule
and a power `xᵏ`) is `α·s^{ord} + …` with an explicit `α` (`n5_lead_G1`, `n5_lead_G3`), and the
terms with `ord ≤ 58` lie in a finite box of tuples (`n5_bound`). So the coefficient of `s^N`
of the difference, `N ≤ 58`, is `−Σ α` over the finitely many terms outside the box with
`ord = N`, provided no term outside the box has `ord < N` (`n5_assemble`, `n5_F1_gen`,
`n5_F3_gen`). Both facts are finite integer computations (`n5_chk`, `n5_Z`), done by
`decide +kernel`.

Result: for `F₃` the first difference is at `Q¹⁶` for every `ℓ`; for `F₁` it is at `Q²⁷` for
`ℓ = 1, 2`, at `Q²⁸` for `ℓ = 3, 4` and at `Q²⁹` for `ℓ = 5`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero QSeries.Identities
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.N5

open MockTheta.V152 MockTheta.ZS MockTheta.RS MockTheta.N3

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## The box of tuples -/

/-- The tuple with increments `(a, b, c, e)`. -/
def n5_toD (x : ℕ × ℕ × ℕ × ℕ) : Fin (3 + 1) → ℕ := ![x.1, x.2.1, x.2.2.1, x.2.2.2]

lemma n5_toD_inj : Function.Injective n5_toD := by
  rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [n5_toD] at h0 h1 h2 h3
  simp_all

/-- The increments of the tuples with `n₃ ≤ 5`, `n₄ ≤ 8` (`n_i = d₁ + … + d_i`). -/
def n5_box : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range 6 ×ˢ range 6 ×ˢ range 6 ×ˢ range 9).filter fun x ↦
    x.1 + x.2.1 + x.2.2.1 ≤ 5 ∧ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 ≤ 8

/-- The tuples with `n₃ ≤ 5`, `n₄ ≤ 8`. -/
def n5_D4 : Finset (Fin (3 + 1) → ℕ) := n5_box.image n5_toD

lemma n5_nN (d : Fin (3 + 1) → ℕ) :
    nN (extD d) 0 = d 0 ∧ nN (extD d) 1 = d 0 + d 1 ∧ nN (extD d) 2 = d 0 + d 1 + d 2 ∧
      nN (extD d) 3 = d 0 + d 1 + d 2 + d 3 := by
  simp [nN, extD, sum_range_succ]

lemma n5_mem_D4 (d : Fin (3 + 1) → ℕ) (h1 : d 0 + d 1 + d 2 ≤ 5)
    (h2 : d 0 + d 1 + d 2 + d 3 ≤ 8) : d ∈ n5_D4 := by
  refine mem_image.2 ⟨(d 0, d 1, d 2, d 3), ?_, ?_⟩
  · simp only [n5_box, mem_filter, mem_product, mem_range]; omega
  · funext i; fin_cases i <;> rfl

/-- `P d p`: the tuple `d` contributes to `T[s, κ]`, `p = (s, κ)`, i.e. `c_{k−1} = s + κ`. -/
def n5_P (ℓ b : ℕ) (d : Fin (3 + 1) → ℕ) (p : ℕ × ℕ) : Prop :=
  cN ℓ b (extD d) 3 = (p.1 : ℤ) + p.2

instance (ℓ b : ℕ) (d : Fin (3 + 1) → ℕ) (p : ℕ × ℕ) : Decidable (n5_P ℓ b d p) := by
  unfold n5_P; infer_instance

/-- The order (in `s`) of the term of `d` and `xᵏ`, `p = (s, κ)`; `w = 1` for `F₁` (the factor
`u_{−κ}`), `w = 0` for `F₃` (`Q^{−κ−1}u_{−κ−1}`). -/
def n5_ord (ℓ b w : ℕ) (d : Fin (3 + 1) → ℕ) (p : ℕ × ℕ) : ℤ :=
  -expo ℓ b 3 (extD d) p.2 + w * (2 * (p.2 : ℤ))

lemma n5_chi (ℓ i : ℕ) : 0 ≤ chiR ℓ i ∧ chiR ℓ i ≤ 1 := by
  unfold chiR; split_ifs <;> norm_num

/-- Terms of order at most `58` come from the box `n5_D4`, `s ≤ 14`, `κ ≤ 50`. -/
lemma n5_bound (ℓ b w : ℕ) (hb : b ≤ 1) (d : Fin (3 + 1) → ℕ) (p : ℕ × ℕ)
    (hP : n5_P ℓ b d p) (h : n5_ord ℓ b w d p ≤ 58) : d ∈ n5_D4 ∧ p.1 < 15 ∧ p.2 < 51 := by
  have e1 := n3_expo3 ℓ b hb (extD d) p.2
  have e2 := n3_cN3 ℓ b (extD d)
  obtain ⟨m0, m1, m2, m3⟩ := n3_mono (extD d)
  unfold n5_P at hP
  unfold n5_ord at h
  rw [hP, show (p.1 : ℤ) + p.2 - p.2 = p.1 by ring] at e1
  rw [hP] at e2
  obtain ⟨c0, c0'⟩ := n5_chi ℓ 0
  obtain ⟨c1, c1'⟩ := n5_chi ℓ 1
  obtain ⟨c2, c2'⟩ := n5_chi ℓ 2
  obtain ⟨c3, c3'⟩ := n5_chi ℓ 3
  set n0 : ℤ := (nN (extD d) 0 : ℤ)
  set n1 : ℤ := (nN (extD d) 1 : ℤ)
  set n2 : ℤ := (nN (extD d) 2 : ℤ)
  set n3 : ℤ := (nN (extD d) 3 : ℤ)
  have hs : (0 : ℤ) ≤ p.1 := by positivity
  have hk : (0 : ℤ) ≤ p.2 := by positivity
  have hw : (0 : ℤ) ≤ w := by positivity
  have q0 := n3_cons n0 0
  have q1 := n3_cons n1 0
  have q2 := n3_cons n2 0
  have q3 := n3_cons n3 1
  have r0 : 0 ≤ chiR ℓ 0 * n0 := mul_nonneg c0 m0
  have r1 : 0 ≤ chiR ℓ 1 * n1 := mul_nonneg c1 (m0.trans m1)
  have r2 : 0 ≤ chiR ℓ 2 * n2 := mul_nonneg c2 (m0.trans (m1.trans m2))
  have r3 : 0 ≤ chiR ℓ 3 * n3 := mul_nonneg c3 (m0.trans (m1.trans (m2.trans m3)))
  have hwk : 0 ≤ (w : ℤ) * (2 * p.2) := by positivity
  have sq := sq_nonneg ((p.1 : ℤ) - n3)
  have sq3 := sq_nonneg (n3 - 1)
  have hT : -expo ℓ b 3 (extD d) p.2 ≤ 58 := by linarith
  rw [e1] at hT
  have hn2 : n2 ≤ 5 := by
    by_contra hc
    have a1 : 0 ≤ (n2 - 6) * (n2 + 5) := mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ (n3 - 6) * (n3 + 4) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hn3 : n3 ≤ 8 := by
    by_contra hc
    have a2 : 0 ≤ (n3 - 9) * (n3 + 7) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hs' : (p.1 : ℤ) < 15 := by
    by_contra hc
    have a2 : 0 ≤ ((p.1 : ℤ) - n3 - 7) * ((p.1 : ℤ) - n3 + 7) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨d0, d1, d2, d3⟩ := n5_nN d
  have hn2' : (nN (extD d) 2 : ℤ) ≤ 5 := hn2
  have hn3' : (nN (extD d) 3 : ℤ) ≤ 8 := hn3
  refine ⟨n5_mem_D4 d (by omega) (by omega),
    by exact_mod_cast hs', ?_⟩
  have : (p.2 : ℤ) < 51 := by linarith
  exact_mod_cast this

/-! ## Assembling the coefficient -/

/-- **The assembly.** `f = Σ_p f_p` with `f_p = Σ_{d : P d p} G d p`; the terms `G d p` have
order at least `ord d p`, and those with `p ∉ B`, `ord ≤ N` lie in `D4 × Ps`. Then the box
`Σ_{p∈B} f_p − f` agrees up to `O(s^{N+1})` with minus the finite sum of the terms outside `B`
with `ord ≤ N`. -/
lemma n5_assemble {f : ℕ × ℕ → K⸨X⸩} {A : K⸨X⸩} (hf : HasSum f A) (B : Finset (ℕ × ℕ))
    (P : (Fin (3 + 1) → ℕ) → ℕ × ℕ → Prop) [∀ d p, Decidable (P d p)]
    (G : (Fin (3 + 1) → ℕ) → ℕ × ℕ → K⸨X⸩)
    (hG : ∀ p, HasSum (fun d : {d // P d p} ↦ G d.1 p) (f p))
    (ord : (Fin (3 + 1) → ℕ) → ℕ × ℕ → ℤ) (hv : ∀ d p, Valued.v (G d p) ≤ exp (-ord d p))
    (N : ℤ) (D4 : Finset (Fin (3 + 1) → ℕ)) (Ps : Finset (ℕ × ℕ))
    (hbd : ∀ d p, P d p → p ∉ B → ord d p ≤ N → d ∈ D4 ∧ p ∈ Ps) :
    Valued.v ((∑ p ∈ B, f p - A) + ∑ p ∈ Ps, ∑ d ∈ D4,
      (if P d p ∧ p ∉ B ∧ ord d p ≤ N then G d p else 0)) ≤ exp (-(N + 1)) := by
  classical
  set H : ℕ × ℕ → K⸨X⸩ := fun p ↦ ∑ d ∈ D4, (if P d p ∧ p ∉ B ∧ ord d p ≤ N then G d p else 0)
    with hH
  have hHB : ∀ p ∈ B, H p = 0 := fun p hp ↦
    sum_eq_zero fun d _ ↦ ite_eq_right fun h ↦ h.2.1 hp
  have hHP : ∀ p ∉ Ps, H p = 0 := fun p hp ↦
    sum_eq_zero fun d _ ↦ ite_eq_right fun h ↦ hp (hbd d p h.1 h.2.1 h.2.2).2
  have hHs : HasSum H (∑ p ∈ Ps, H p) := hasSum_sum_of_ne_finset_zero hHP
  have h1 := hf.summable.sum_add_tsum_compl (s := B)
  rw [hf.tsum_eq] at h1
  have hHc : HasSum (fun x : ((B : Set (ℕ × ℕ))ᶜ : Set (ℕ × ℕ)) ↦ H x) (∑ p ∈ Ps, H p) := by
    refine (hasSum_subtype_iff_indicator (f := H) (s := ((B : Set (ℕ × ℕ))ᶜ))).mpr ?_
    convert hHs using 1
    funext p
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_notMem (by simpa using hp), hHB p hp]
    · rw [Set.indicator_of_mem (by simpa using hp)]
  have hfc : Summable fun x : ((B : Set (ℕ × ℕ))ᶜ : Set (ℕ × ℕ)) ↦ f x :=
    hf.summable.subtype _
  have key : ∑ p ∈ B, f p - A + ∑ p ∈ Ps, H p =
      -∑' x : ((B : Set (ℕ × ℕ))ᶜ : Set (ℕ × ℕ)), (f x - H x) := by
    rw [hfc.hasSum.sub hHc |>.tsum_eq, ← h1]; ring
  rw [key, Valuation.map_neg]
  refine n3_v_le_of_tsum _ fun x ↦ ?_
  have hxB : (x : ℕ × ℕ) ∉ B := fun h ↦ x.2 (Finset.mem_coe.2 h)
  -- the terms of `f x` minus those counted in `H x`
  have hT : HasSum (fun d : {d // P d x} ↦
      if (x : ℕ × ℕ) ∉ B ∧ ord d.1 x ≤ N then G d.1 x else 0) (H x) := by
    have : HasSum (fun d : {d // P d x} ↦
        if (x : ℕ × ℕ) ∉ B ∧ ord d.1 x ≤ N then G d.1 x else 0)
        (∑ d ∈ D4.subtype (fun d ↦ P d x),
          if (x : ℕ × ℕ) ∉ B ∧ ord d.1 x ≤ N then G d.1 x else 0) :=
      hasSum_sum_of_ne_finset_zero (fun d hd ↦ by
        rw [ite_eq_right]
        intro h
        exact hd (mem_subtype.2 (hbd d.1 x d.2 h.1 h.2).1))
    convert this using 1
    rw [sum_subtype_eq_sum_filter
      (f := fun d ↦ if (x : ℕ × ℕ) ∉ B ∧ ord d x ≤ N then G d x else 0), sum_filter, hH]
    refine sum_congr rfl fun d _ ↦ ?_
    by_cases hd : P d x
    · simp only [hd, true_and, ite_true]
    · simp only [hd, false_and, ite_false]
  refine n3_v_le_of_hasSum ((hG x).sub hT) _ fun d ↦ ?_
  by_cases ho : ord d.1 x ≤ N
  · rw [ite_eq_left ⟨hxB, ho⟩, sub_self, map_zero]; exact zero_le
  · rw [ite_eq_right (fun h ↦ ho h.2), sub_zero]
    exact (hv d.1 x).trans (exp_le_exp.2 (by omega))

/-- From the assembly: the box has order at least `N` and its coefficient of `s^N` is minus that
of the finite sum. -/
lemma n5_coeff {D Φ : K⸨X⸩} {N : ℤ} (h : Valued.v (D + Φ) ≤ exp (-(N + 1)))
    (hΦ : Valued.v Φ ≤ exp (-N)) : Valued.v D ≤ exp (-N) ∧ D.coeff N = -Φ.coeff N := by
  refine ⟨?_, ?_⟩
  · have := Valuation.map_sub_le Valued.v (h.trans (exp_le_exp.2 (by omega))) hΦ
    rwa [add_sub_cancel_right] at this
  · have := v_le_iff_coeff.1 h N (by omega)
    rw [HahnSeries.coeff_add] at this
    linear_combination this

/-! ## The finite sums as integers -/

/-- Reindexing `Σ_{(s,κ)} Σ_d` with `c_{k−1}(d) = s + κ` as `Σ_d Σ_s` with `κ = c_{k−1} − s`. -/
lemma n5_reindex (ℓ b : ℕ) (g : (Fin (3 + 1) → ℕ) → ℕ × ℕ → ℤ) :
    ∑ p ∈ range 15 ×ˢ range 51, ∑ d ∈ n5_D4, (if n5_P ℓ b d p then g d p else 0) =
      ∑ x ∈ n5_box, ∑ s ∈ range 15,
        (if 0 ≤ cN ℓ b (extD (n5_toD x)) 3 - s ∧ (cN ℓ b (extD (n5_toD x)) 3 - s).toNat < 51
          then g (n5_toD x) (s, (cN ℓ b (extD (n5_toD x)) 3 - s).toNat) else 0) := by
  rw [sum_comm, n5_D4, sum_image fun x _ y _ h ↦ n5_toD_inj h]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_product]
  refine sum_congr rfl fun s _ ↦ ?_
  set c := cN ℓ b (extD (n5_toD x)) 3
  by_cases hc : 0 ≤ c - s ∧ (c - s).toNat < 51
  · rw [ite_eq_left hc, sum_eq_single_of_mem (c - s).toNat (mem_range.2 hc.2)]
    · rw [ite_eq_left (by unfold n5_P; omega)]
    · intro κ _ hκ
      rw [ite_eq_right (by unfold n5_P; omega)]
  · rw [ite_eq_right hc]
    refine sum_eq_zero fun κ hκ ↦ ite_eq_right ?_
    unfold n5_P
    intro h
    exact hc ⟨by omega, by rw [mem_range] at hκ; omega⟩

/-- The integer `2·Σ α` over the terms of `F₁` (`b = 0`, `w = 1`) or `F₃` (`b = 1`, `w = 0`)
outside the box `s ≤ S`, `κ ≤ Kc` with order at most `N`. -/
def n5_Z (ℓ b w S Kc : ℕ) (N : ℤ) : ℤ :=
  ∑ x ∈ n5_box, ∑ s ∈ range 15,
    (if 0 ≤ cN ℓ b (extD (n5_toD x)) 3 - s ∧ (cN ℓ b (extD (n5_toD x)) 3 - s).toNat < 51 then
      (if (s, (cN ℓ b (extD (n5_toD x)) 3 - s).toNat) ∉ range (S + 1) ×ˢ range (Kc + 1) ∧
          n5_ord ℓ b w (n5_toD x) (s, (cN ℓ b (extD (n5_toD x)) 3 - s).toNat) ≤ N then
        (if b = 0 then 1 else -1) *
          n5_leadI ℓ b 3 (extD (n5_toD x)) (cN ℓ b (extD (n5_toD x)) 3 - s).toNat *
            n5_lam ((cN ℓ b (extD (n5_toD x)) 3 - s).toNat + b)
      else 0)
    else 0)

/-- No term outside the box `s ≤ S`, `κ ≤ Kc` in the finite range has order below `N`. -/
def n5_chk (ℓ b w S Kc : ℕ) (N : ℤ) : Prop :=
  ∀ x ∈ n5_box, ∀ s ∈ range 15, 0 ≤ cN ℓ b (extD (n5_toD x)) 3 - s →
    (s, (cN ℓ b (extD (n5_toD x)) 3 - s).toNat) ∉ range (S + 1) ×ˢ range (Kc + 1) →
      N ≤ n5_ord ℓ b w (n5_toD x) (s, (cN ℓ b (extD (n5_toD x)) 3 - s).toNat)

instance (ℓ b w S Kc : ℕ) (N : ℤ) : Decidable (n5_chk ℓ b w S Kc N) := by
  unfold n5_chk; infer_instance

/-- From the check: every term outside the box has order at least `N` (`N ≤ 58`). -/
lemma n5_ord_ge {ℓ b w S Kc : ℕ} {N : ℤ} (hb : b ≤ 1) (hN : N ≤ 58)
    (hc : n5_chk ℓ b w S Kc N) (d : Fin (3 + 1) → ℕ) (p : ℕ × ℕ) (hP : n5_P ℓ b d p)
    (hp : p ∉ range (S + 1) ×ˢ range (Kc + 1)) : N ≤ n5_ord ℓ b w d p := by
  by_contra hlt
  obtain ⟨hd, hs, -⟩ := n5_bound ℓ b w hb d p hP (by omega)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
  have hP' := hP
  unfold n5_P at hP'
  have hκ : p.2 = (cN ℓ b (extD (n5_toD x)) 3 - p.1).toNat := by omega
  have := hc x hx p.1 (mem_range.2 hs) (by omega)
  rw [← hκ] at this
  exact hlt (this hp)

/-! ## The same in integer arithmetic (for the kernel) -/

/-- `(c₁, c₂, c₃, c₄)` of the tuple with increments `x` (`c_{i+1}` is `cN ℓ b e i`). -/
def n5_cs (ℓ b : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let n0 : ℤ := x.1
  let n1 : ℤ := n0 + x.2.1
  let n2 : ℤ := n1 + x.2.2.1
  let n3 : ℤ := n2 + x.2.2.2
  let c0 : ℤ := 2 * n0 + chiR ℓ 0 - b
  let c1 : ℤ := c0 + 2 * n1 + chiR ℓ 1 - b
  let c2 : ℤ := c1 + 2 * n2 + chiR ℓ 2 - b
  (c0, c1, c2, c2 + 2 * n3 + chiR ℓ 3 - b)

/-- `n5_ord` of the tuple with increments `x` at `(s, c₄ − s)`. -/
def n5_ordZ (ℓ b w : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (s : ℤ) : ℤ :=
  let n0 : ℤ := x.1
  let n1 : ℤ := n0 + x.2.1
  let n2 : ℤ := n1 + x.2.2.1
  let n3 : ℤ := n2 + x.2.2.2
  2 * ((n0 ^ 2 - n0 + chiR ℓ 0 * n0) + (n1 ^ 2 - n1 + chiR ℓ 1 * n1) +
    (n2 ^ 2 - n2 + chiR ℓ 2 * n2)) + (n3 ^ 2 - 2 * n3) + (s - n3) ^ 2 + s +
    2 * chiR ℓ 3 * n3 + w * (2 * ((n5_cs ℓ b x).2.2.2 - s))

/-- `n5_leadI` of the tuple with increments `x`. -/
def n5_leadZ (ℓ b : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (κ : ℤ) : ℤ :=
  if 0 ≤ (n5_cs ℓ b x).2.2.2 ∧ 0 ≤ κ ∧ κ ≤ (n5_cs ℓ b x).2.2.2 ∧
      (0 ≤ (n5_cs ℓ b x).1 ∧ 0 ≤ (n5_cs ℓ b x).2.1 ∧ 0 ≤ (n5_cs ℓ b x).2.2.1) then
    (-1) ^ ((n5_cs ℓ b x).2.2.2 + κ).toNat else 0

/-- `n5_Z` in integer arithmetic. -/
def n5_ZZ (ℓ b w S Kc : ℕ) (N : ℤ) : ℤ :=
  ∑ x ∈ n5_box, ∑ s ∈ range 15,
    (if 0 ≤ (n5_cs ℓ b x).2.2.2 - s ∧ (n5_cs ℓ b x).2.2.2 - s < 51 ∧
        ((S : ℤ) < s ∨ (Kc : ℤ) < (n5_cs ℓ b x).2.2.2 - s) ∧ n5_ordZ ℓ b w x s ≤ N then
      (if b = 0 then 1 else -1) * n5_leadZ ℓ b x ((n5_cs ℓ b x).2.2.2 - s) *
        n5_lam (((n5_cs ℓ b x).2.2.2 - s).toNat + b)
    else 0)

/-- `n5_chk` in integer arithmetic. -/
def n5_chkZ (ℓ b w S Kc : ℕ) (N : ℤ) : Prop :=
  ∀ x ∈ n5_box, ∀ s ∈ range 15, 0 ≤ (n5_cs ℓ b x).2.2.2 - s →
    ((S : ℤ) < s ∨ (Kc : ℤ) < (n5_cs ℓ b x).2.2.2 - s) → N ≤ n5_ordZ ℓ b w x s

instance (ℓ b w S Kc : ℕ) (N : ℤ) : Decidable (n5_chkZ ℓ b w S Kc N) := by
  unfold n5_chkZ; infer_instance

lemma n5_cN_eq (ℓ b : ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    cN ℓ b (extD (n5_toD x)) 0 = (n5_cs ℓ b x).1 ∧
    cN ℓ b (extD (n5_toD x)) 1 = (n5_cs ℓ b x).2.1 ∧
    cN ℓ b (extD (n5_toD x)) 2 = (n5_cs ℓ b x).2.2.1 ∧
    cN ℓ b (extD (n5_toD x)) 3 = (n5_cs ℓ b x).2.2.2 := by
  obtain ⟨d0, d1, d2, d3⟩ := n5_nN (n5_toD x)
  simp only [cN, sum_range_succ, sum_range_zero, d0, d1, d2, d3, n5_cs]
  simp only [n5_toD]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

lemma n5_ord_eq (ℓ b w : ℕ) (hb : b ≤ 1) (x : ℕ × ℕ × ℕ × ℕ) (s κ : ℕ)
    (h : cN ℓ b (extD (n5_toD x)) 3 = (s : ℤ) + κ) :
    n5_ord ℓ b w (n5_toD x) (s, κ) = n5_ordZ ℓ b w x s := by
  have e1 := n3_expo3 ℓ b hb (extD (n5_toD x)) κ
  obtain ⟨d0, d1, d2, d3⟩ := n5_nN (n5_toD x)
  have hc := (n5_cN_eq ℓ b x).2.2.2
  rw [h] at e1
  unfold n5_ord n5_ordZ
  simp only
  rw [e1, ← hc, h, d0, d1, d2, d3]
  simp only [n5_toD]
  simp

lemma n5_leadI_eq (ℓ b : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (κ : ℤ) :
    n5_leadI ℓ b 3 (extD (n5_toD x)) κ = n5_leadZ ℓ b x κ := by
  obtain ⟨c0, c1, c2, c3⟩ := n5_cN_eq ℓ b x
  have hr : (∀ i ∈ range 3, 0 ≤ cN ℓ b (extD (n5_toD x)) i) ↔
      (0 ≤ (n5_cs ℓ b x).1 ∧ 0 ≤ (n5_cs ℓ b x).2.1 ∧ 0 ≤ (n5_cs ℓ b x).2.2.1) := by
    rw [← c0, ← c1, ← c2]
    constructor
    · intro h; exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩
    · rintro ⟨h0, h1, h2⟩ i hi
      rw [mem_range] at hi
      interval_cases i <;> assumption
  unfold n5_leadI n5_leadZ
  rw [c3]
  simp only [hr]

lemma n5_chk_of (ℓ b w S Kc : ℕ) (N : ℤ) (hb : b ≤ 1) (h : n5_chkZ ℓ b w S Kc N) :
    n5_chk ℓ b w S Kc N := by
  intro x hx s hs h0 hB
  have hc := (n5_cN_eq ℓ b x).2.2.2
  rw [n5_ord_eq ℓ b w hb x s _ (by omega)]
  refine h x hx s hs (by omega) ?_
  simp only [mem_product, mem_range, not_and_or, not_lt] at hB
  omega

lemma n5_Z_eq (ℓ b w S Kc : ℕ) (N : ℤ) (hb : b ≤ 1) :
    n5_Z ℓ b w S Kc N = n5_ZZ ℓ b w S Kc N := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun s _ ↦ ?_
  have hc := (n5_cN_eq ℓ b x).2.2.2
  rw [hc]
  by_cases h0 : 0 ≤ (n5_cs ℓ b x).2.2.2 - s ∧ ((n5_cs ℓ b x).2.2.2 - s).toNat < 51
  · rw [ite_eq_left h0, n5_ord_eq ℓ b w hb x s _ (by omega), n5_leadI_eq,
      show (((n5_cs ℓ b x).2.2.2 - s).toNat : ℤ) = (n5_cs ℓ b x).2.2.2 - s by omega]
    have e : ((s, ((n5_cs ℓ b x).2.2.2 - s).toNat) ∉ range (S + 1) ×ˢ range (Kc + 1)) ↔
        ((S : ℤ) < s ∨ (Kc : ℤ) < (n5_cs ℓ b x).2.2.2 - s) := by
      simp only [mem_product, mem_range, not_and_or, not_lt]; omega
    by_cases h1 : ((S : ℤ) < s ∨ (Kc : ℤ) < (n5_cs ℓ b x).2.2.2 - s) ∧ n5_ordZ ℓ b w x s ≤ N
    · rw [ite_eq_left (show (s, ((n5_cs ℓ b x).2.2.2 - s).toNat) ∉ range (S + 1) ×ˢ range (Kc + 1) ∧
          n5_ordZ ℓ b w x s ≤ N from ⟨e.2 h1.1, h1.2⟩),
        ite_eq_left (show 0 ≤ (n5_cs ℓ b x).2.2.2 - s ∧ (n5_cs ℓ b x).2.2.2 - s < 51 ∧
          (((S : ℤ) < s ∨ (Kc : ℤ) < (n5_cs ℓ b x).2.2.2 - s) ∧ n5_ordZ ℓ b w x s ≤ N) from
          ⟨h0.1, by omega, h1⟩)]
    · rw [ite_eq_right (show ¬((s, ((n5_cs ℓ b x).2.2.2 - s).toNat) ∉
          range (S + 1) ×ˢ range (Kc + 1) ∧
          n5_ordZ ℓ b w x s ≤ N) from fun h ↦ h1 ⟨e.1 h.1, h.2⟩),
        ite_eq_right (show ¬(0 ≤ (n5_cs ℓ b x).2.2.2 - s ∧ (n5_cs ℓ b x).2.2.2 - s < 51 ∧
          (((S : ℤ) < s ∨ (Kc : ℤ) < (n5_cs ℓ b x).2.2.2 - s) ∧ n5_ordZ ℓ b w x s ≤ N)) from
          fun h ↦ h1 h.2.2)]
  · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 ⟨h.1, by omega⟩)]

end MockTheta.N5
