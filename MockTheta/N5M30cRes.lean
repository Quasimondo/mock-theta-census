module

public import MockTheta.N5M30c
public import MockTheta.Corollary28
import Mathlib.Tactic

/-!
# v144 Observation M30 (c): the first differences, and the whole observation

With the machinery of `MockTheta/N5M30c.lean`: for `k = 5` and each `ℓ = 1, …, 5`, the cut
`s ≤ 18`, `κ ≤ 16` of the rule of `F₁(5, ℓ)` (`κ ≤ 15` in the index `κ − 1` of `F₃`) differs
from `−𝒩⁻_{(11,β)}` (from `+𝒩⁻_{(1,β)}`) first at an explicit power of `s = Q^{1/2}`, with an
explicit nonzero coefficient.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero QSeries.Identities
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.N5

open MockTheta.V152 MockTheta.ZS MockTheta.RS MockTheta.N3

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The tuples with a given `c_{k−1}` are finitely many. -/
lemma n5_finite (ℓ b : ℕ) (hb : b ≤ 1) (c : ℤ) :
    {d : Fin (3 + 1) → ℕ | cN ℓ b (extD d) 3 = c}.Finite := by
  refine (Set.Finite.pi (t := fun _ ↦ Set.Iic (c + 4).toNat)
    fun _ ↦ Set.finite_Iic _).subset fun d hd i _ ↦ ?_
  have h1 := n3_cN3 ℓ b (extD d)
  obtain ⟨m0, m1, m2, m3⟩ := n3_mono (extD d)
  have hl := le_nN d i
  obtain ⟨c0, -⟩ := n5_chi ℓ 0
  obtain ⟨c1, -⟩ := n5_chi ℓ 1
  obtain ⟨c2, -⟩ := n5_chi ℓ 2
  obtain ⟨c3, -⟩ := n5_chi ℓ 3
  have hd' : cN ℓ b (extD d) 3 = c := hd
  have : ((d i : ℕ) : ℤ) ≤ nN (extD d) 3 := by exact_mod_cast hl
  have hb' : (b : ℤ) ≤ 1 := by exact_mod_cast hb
  simp only [Set.mem_Iic]
  omega

lemma n5_hasSum_sub (ℓ b : ℕ) (hb : b ≤ 1) (p : ℕ × ℕ) :
    HasSum (fun d : {d : Fin (3 + 1) → ℕ // n5_P ℓ b d p} ↦
      (polF (K := K) ℓ b 3 (extD d.1)).coeff p.2) (Tgen (K := K) ℓ b 3 ((p.1 : ℤ) + p.2) p.2) := by
  have : Finite {d : Fin (3 + 1) → ℕ // n5_P ℓ b d p} :=
    (n5_finite ℓ b hb ((p.1 : ℤ) + p.2)).to_subtype
  let := Fintype.ofFinite {d : Fin (3 + 1) → ℕ // n5_P ℓ b d p}
  exact (hasSum_fintype _).summable.hasSum

/-- The common final step: from the assembly to the coefficient, for a family `G` whose terms
are `α·s^{ord} + …` with `α = z/2`, `z` the integrand of `n5_Z`. -/
lemma n5_final {f : ℕ × ℕ → K⸨X⸩} {A : K⸨X⸩} (hf : HasSum f A) (ℓ b w S Kc : ℕ) (hb : b ≤ 1)
    (N : ℤ) (hN : N ≤ 58) (hc : n5_chkZ ℓ b w S Kc N)
    (G : (Fin (3 + 1) → ℕ) → ℕ × ℕ → K⸨X⸩)
    (hG : ∀ p, HasSum (fun d : {d // n5_P ℓ b d p} ↦ G d.1 p) (f p))
    (hL : ∀ d p, IsLead (G d p) (n5_ord ℓ b w d p)
      ((((if b = 0 then 1 else -1) * n5_leadI ℓ b 3 (extD d) p.2 * n5_lam (p.2 + b) : ℤ) : K) /
        2)) :
    Valued.v (∑ p ∈ range (S + 1) ×ˢ range (Kc + 1), f p - A) ≤ exp (-N) ∧
      (∑ p ∈ range (S + 1) ×ˢ range (Kc + 1), f p - A).coeff N =
        -((n5_ZZ ℓ b w S Kc N : ℤ) : K) / 2 := by
  classical
  have hge := n5_ord_ge hb hN (n5_chk_of ℓ b w S Kc N hb hc)
  have hA := n5_assemble hf (range (S + 1) ×ˢ range (Kc + 1)) (n5_P ℓ b) G hG (n5_ord ℓ b w)
    (fun d p ↦ (hL d p).v_le) N n5_D4 (range 15 ×ˢ range 51) fun d p hP hp ho ↦ by
      obtain ⟨h1, h2, h3⟩ := n5_bound ℓ b w hb d p hP (by omega)
      exact ⟨h1, mem_product.2 ⟨mem_range.2 h2, mem_range.2 h3⟩⟩
  have hΦ : Valued.v (∑ p ∈ range 15 ×ˢ range 51, ∑ d ∈ n5_D4,
      (if n5_P ℓ b d p ∧ p ∉ range (S + 1) ×ˢ range (Kc + 1) ∧ n5_ord ℓ b w d p ≤ N then G d p
        else 0)) ≤ exp (-N) := by
    refine Valuation.map_sum_le _ fun p _ ↦ Valuation.map_sum_le _ fun d _ ↦ ?_
    split_ifs with h
    · exact (hL d p).v_le.trans (exp_le_exp.2 (by have := hge d p h.1 h.2.1; omega))
    · rw [map_zero]; exact zero_le
  obtain ⟨hv, hco⟩ := n5_coeff hA hΦ
  refine ⟨hv, ?_⟩
  rw [hco, HahnSeries.coeff_sum, ← n5_Z_eq ℓ b w S Kc N hb, n5_Z, ← n5_reindex ℓ b
    (fun d p ↦ if p ∉ range (S + 1) ×ˢ range (Kc + 1) ∧ n5_ord ℓ b w d p ≤ N then
      (if b = 0 then 1 else -1) * n5_leadI ℓ b 3 (extD d) p.2 * n5_lam (p.2 + b) else 0),
    neg_div]
  congr 1
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [HahnSeries.coeff_sum, sum_div]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases h : n5_P ℓ b d p ∧ p ∉ range (S + 1) ×ˢ range (Kc + 1) ∧ n5_ord ℓ b w d p ≤ N
  · have he : n5_ord ℓ b w d p = N := le_antisymm h.2.2 (hge d p h.1 h.2.1)
    rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2, ← he, (hL d p).coeff]
    push_cast; ring
  · rw [ite_eq_right h, HahnSeries.coeff_zero]
    by_cases h1 : n5_P ℓ b d p
    · rw [ite_eq_left h1, ite_eq_right (fun h' ↦ h ⟨h1, h'⟩)]; simp
    · rw [ite_eq_right h1]; simp

/-- **`F₁`**: the cut `s ≤ S`, `κ ≤ Kc` of `Σ T_ℓ[s, κ]·u_{−κ}` plus `𝒩⁻_{(11,β)}` has order at
least `N` and its coefficient of `s^N` is `−n5_ZZ/2`, given the check `n5_chkZ`. -/
theorem n5_F1_gen (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (S Kc : ℕ) (N : ℤ)
    (hN : N ≤ 58) (hc : n5_chkZ ℓ 0 1 S Kc N) :
    Valued.v (∑ s ∈ range (S + 1), ∑ κ ∈ range (Kc + 1),
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * 𝓛 (uK κ) + 𝓛 (NminusG 5 11 (11 - 2 * ℓ))) ≤
        exp (-N) ∧
    (∑ s ∈ range (S + 1), ∑ κ ∈ range (Kc + 1),
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * 𝓛 (uK κ) + 𝓛 (NminusG 5 11 (11 - 2 * ℓ))).coeff N =
        -((n5_ZZ ℓ 0 1 S Kc N : ℤ) : K) / 2 := by
  have hR : ruleB (K := K) 3 ℓ 1 = -𝓛 (NminusG 5 11 (11 - 2 * ℓ)) := by
    rw [(corollary27 (K := K) h2 3 ℓ hℓ1 (by omega)).2.1.1]; norm_num
  rw [← sum_product (range (S + 1)) (range (Kc + 1))
    (fun p : ℕ × ℕ ↦ Tgen (K := K) ℓ 0 3 ((p.1 : ℤ) + p.2) p.2 * 𝓛 (uK p.2)),
    ← sub_neg_eq_add, ← hR]
  refine n5_final (n3_F1_hasSum 3 ℓ) ℓ 0 1 S Kc (by norm_num) N hN hc
    (fun d p ↦ (polF (K := K) ℓ 0 3 (extD d)).coeff p.2 * 𝓛 (uK p.2))
    (fun p ↦ (n5_hasSum_sub ℓ 0 (by norm_num) p).mul_right _) fun d p ↦ ?_
  refine (n5_lead_G1 h2 ℓ 3 (extD d) p.2).congr rfl (by unfold n5_ord; push_cast; ring) ?_
  push_cast; ring_nf

/-- **`F₃`**: the cut `s ≤ S`, `1 ≤ κ ≤ Kc + 1` of `Σ T³_ℓ[s, κ]·u_{−κ}` minus `𝒩⁻_{(1,β)}` has
order at least `N` and its coefficient of `s^N` is `−n5_ZZ/2`, given the check `n5_chkZ`. -/
theorem n5_F3_gen (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (S Kc : ℕ) (N : ℤ)
    (hN : N ≤ 58) (hc : n5_chkZ ℓ 1 0 S Kc N) :
    Valued.v (∑ s ∈ range (S + 1), ∑ κ ∈ range (Kc + 1),
      T3 (K := K) ℓ 3 s (κ + 1) * 𝓛 (uK (κ + 1)) - 𝓛 (NminusG 5 1 (11 - 2 * ℓ))) ≤
        exp (-N) ∧
    (∑ s ∈ range (S + 1), ∑ κ ∈ range (Kc + 1),
      T3 (K := K) ℓ 3 s (κ + 1) * 𝓛 (uK (κ + 1)) - 𝓛 (NminusG 5 1 (11 - 2 * ℓ))).coeff N =
        -((n5_ZZ ℓ 1 0 S Kc N : ℤ) : K) / 2 := by
  have hR : R3 (K := K) 3 ℓ = 𝓛 (NminusG 5 1 (11 - 2 * ℓ)) := by
    rw [(corollary27 (K := K) h2 3 ℓ hℓ1 (by omega)).2.1.2]; norm_num
  rw [← sum_product (range (S + 1)) (range (Kc + 1))
    (fun p : ℕ × ℕ ↦ T3 (K := K) ℓ 3 p.1 (p.2 + 1) * 𝓛 (uK (p.2 + 1))), ← hR]
  refine n5_final (R3_hasSum 3 ℓ) ℓ 1 0 S Kc le_rfl N hN hc
    (fun d p ↦ -((sL : K⸨X⸩) ^ 2) ^ (-((p.2 : ℤ) + 1)) * (polF (K := K) ℓ 1 3 (extD d)).coeff p.2 *
      𝓛 (uK (p.2 + 1))) (fun p ↦ ?_) fun d p ↦ ?_
  · have hT : T3 (K := K) ℓ 3 p.1 (p.2 + 1) =
        -((sL : K⸨X⸩) ^ 2) ^ (-((p.2 : ℤ) + 1)) * Tgen (K := K) ℓ 1 3 ((p.1 : ℤ) + p.2) p.2 := by
      rw [T3]; push_cast; ring_nf
    rw [hT]
    exact (((n5_hasSum_sub ℓ 1 le_rfl p).mul_left
      (-((sL : K⸨X⸩) ^ 2) ^ (-((p.2 : ℤ) + 1)))).mul_right (𝓛 (uK (p.2 + 1)))).congr_fun
        fun d ↦ by ring
  · refine (n5_lead_G3 h2 ℓ 3 (extD d) p.2).congr rfl (by unfold n5_ord; push_cast; ring) ?_
    push_cast; ring

/-! ## The instances `k = 5`, `ℓ = 1, …, 5` -/

/-- The power of `s` where the cut rule of `F₁(5, ℓ)` first differs from `−𝒩⁻_{(11,β)}`:
`54` (`Q²⁷`) for `ℓ = 1, 2`, `56` (`Q²⁸`) for `ℓ = 3, 4`, `58` (`Q²⁹`) for `ℓ = 5`. -/
def n5_N1 (ℓ : ℕ) : ℤ := if ℓ ≤ 2 then 54 else if ℓ ≤ 4 then 56 else 58

/-- Minus twice the first difference of `F₁(5, ℓ)`: `33, −33, 66, −33, 33`. -/
def n5_c1 (ℓ : ℕ) : ℤ :=
  if ℓ = 1 then 33 else if ℓ = 2 then -33 else if ℓ = 3 then 66 else if ℓ = 4 then -33 else 33

/-- Minus twice the first difference (at `s³²`) of `F₃(5, ℓ)`: `−(−1)^ℓ·33`. -/
def n5_c3 (ℓ : ℕ) : ℤ := if ℓ % 2 = 1 then 33 else -33

set_option maxRecDepth 100000 in
lemma n5_data1 : n5_chkZ 1 0 1 18 16 54 ∧ n5_ZZ 1 0 1 18 16 54 = 33 ∧
    n5_chkZ 1 1 0 18 15 32 ∧ n5_ZZ 1 1 0 18 15 32 = 33 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
lemma n5_data2 : n5_chkZ 2 0 1 18 16 54 ∧ n5_ZZ 2 0 1 18 16 54 = -33 ∧
    n5_chkZ 2 1 0 18 15 32 ∧ n5_ZZ 2 1 0 18 15 32 = -33 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
lemma n5_data3 : n5_chkZ 3 0 1 18 16 56 ∧ n5_ZZ 3 0 1 18 16 56 = 66 ∧
    n5_chkZ 3 1 0 18 15 32 ∧ n5_ZZ 3 1 0 18 15 32 = 33 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
lemma n5_data4 : n5_chkZ 4 0 1 18 16 56 ∧ n5_ZZ 4 0 1 18 16 56 = -33 ∧
    n5_chkZ 4 1 0 18 15 32 ∧ n5_ZZ 4 1 0 18 15 32 = -33 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
lemma n5_data5 : n5_chkZ 5 0 1 18 16 58 ∧ n5_ZZ 5 0 1 18 16 58 = 33 ∧
    n5_chkZ 5 1 0 18 15 32 ∧ n5_ZZ 5 1 0 18 15 32 = 33 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma n5_data (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) :
    n5_chkZ ℓ 0 1 18 16 (n5_N1 ℓ) ∧ n5_ZZ ℓ 0 1 18 16 (n5_N1 ℓ) = n5_c1 ℓ ∧
      n5_chkZ ℓ 1 0 18 15 32 ∧ n5_ZZ ℓ 1 0 18 15 32 = n5_c3 ℓ := by
  interval_cases ℓ
  · exact n5_data1
  · exact n5_data2
  · exact n5_data3
  · exact n5_data4
  · exact n5_data5

lemma n5_c_ne (ℓ : ℕ) : n5_c1 ℓ ≠ 0 ∧ n5_c3 ℓ ≠ 0 := by
  unfold n5_c1 n5_c3; constructor <;> split_ifs <;> norm_num

/-- **Observation M30 (c)** (v144), the first differences: for `k = 5` and every `1 ≤ ℓ ≤ 5`,
in `K((s))`, `Q = s²`, with the cut `s ≤ 18`, `κ ≤ 16`: the difference
`Σ_{s≤18, κ≤16} T_ℓ[s, κ]·u_{−κ} + 𝒩⁻_{(11,β)}` vanishes below `s^{N₁(ℓ)}` and its coefficient of
`s^{N₁(ℓ)}` is `−c₁(ℓ)/2 ≠ 0`, where `N₁ = 54, 54, 56, 56, 58` and `c₁ = 33, −33, 66, −33, 33`
for `ℓ = 1, …, 5`; the difference `Σ_{s≤18, 1≤κ≤16} T³_ℓ[s, κ]·u_{−κ} − 𝒩⁻_{(1,β)}` vanishes
below `s³²` and its coefficient of `s³²` is `−c₃(ℓ)/2 ≠ 0`, `c₃ = (−1)^{ℓ+1}·33`. So the first
differences come from the cut, as the text says, and for `F₃` the agreement ends at `Q¹⁶` for
every `ℓ`.

Scope: `K` a field of characteristic `0` (the values hold for `2 ≠ 0`; they are nonzero unless
the characteristic is `2`, `3` or `11`); notation as in `MockTheta.N3.n3_m30c_bounds`. Deviation
from the text: "with the cut `s ≤ 18`, `κ ≤ 16` the agreement ends at `Q²⁷`" holds for `F₁` only
for `ℓ = 1, 2`; for `ℓ = 3, 4` it ends at `Q²⁸` and for `ℓ = 5` at `Q²⁹` (the text reports the
first difference over all `ℓ`; `Q²⁷` is attained for `ℓ = 1`, see the bounds). The proof: the
difference is minus the terms outside the cut; their leading terms are explicit
(`n5_lead_G1`, `n5_lead_G3`) and only finitely many have order at most `58` (`n5_bound`); the
two finite computations `n5_chkZ`, `n5_ZZ` are done by `decide +kernel`.

[formalises: v144 Observation M30 (c, the first differences)] -/
theorem n5_m30c_first {K : Type*} [Field K] [CharZero K] (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) :
    (∀ n : ℤ, n < n5_N1 ℓ → (∑ s ∈ range 19, ∑ κ ∈ range 17,
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * HahnSeries.ofPowerSeries ℤ K (uK κ) +
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 11 (11 - 2 * ℓ))).coeff n = 0) ∧
    (∑ s ∈ range 19, ∑ κ ∈ range 17,
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * HahnSeries.ofPowerSeries ℤ K (uK κ) +
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 11 (11 - 2 * ℓ))).coeff (n5_N1 ℓ) =
      -(n5_c1 ℓ : K) / 2 ∧ (n5_c1 ℓ : K) ≠ 0 ∧
    (∀ n : ℤ, n < 32 → (∑ s ∈ range 19, ∑ κ ∈ range 16,
      T3 (K := K) ℓ 3 s (κ + 1) * HahnSeries.ofPowerSeries ℤ K (uK (κ + 1)) -
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 1 (11 - 2 * ℓ))).coeff n = 0) ∧
    (∑ s ∈ range 19, ∑ κ ∈ range 16,
      T3 (K := K) ℓ 3 s (κ + 1) * HahnSeries.ofPowerSeries ℤ K (uK (κ + 1)) -
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 1 (11 - 2 * ℓ))).coeff 32 =
      -(n5_c3 ℓ : K) / 2 ∧ (n5_c3 ℓ : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨k1, z1, k3, z3⟩ := n5_data ℓ hℓ1 hℓ
  have hN : n5_N1 ℓ ≤ 58 := by unfold n5_N1; split_ifs <;> norm_num
  obtain ⟨v1, e1⟩ := n5_F1_gen (K := K) h2 ℓ hℓ1 hℓ 18 16 (n5_N1 ℓ) hN k1
  obtain ⟨v3, e3⟩ := n5_F3_gen (K := K) h2 ℓ hℓ1 hℓ 18 15 32 (by norm_num) k3
  obtain ⟨n1, n3⟩ := n5_c_ne ℓ
  rw [z1] at e1
  rw [z3] at e3
  exact ⟨v_le_iff_coeff.1 v1, e1, by exact_mod_cast n1, v_le_iff_coeff.1 v3, e3,
    by exact_mod_cast n3⟩

/-- **Observation M30 (c)** (v144), whole: the bounds (`MockTheta.N3.n3_m30c_bounds`) and the
first differences (`n5_m30c_first`).

Scope: the conjunction of the two statements, each as stated and scoped there, quantified over
all their arguments (the bounds over fields with `2 ≠ 0`, the first differences over fields of
characteristic `0`). The deviation of `n5_m30c_first` applies: for `F₁` with `ℓ = 3, 4, 5` the
agreement with the cut ends at `Q²⁸`, `Q²⁸`, `Q²⁹`, not at `Q²⁷`.

[formalises: v144 Observation M30 (c)] -/
theorem n5_m30c : type_of% @MockTheta.N3.n3_m30c_bounds ∧ type_of% @n5_m30c_first :=
  ⟨@MockTheta.N3.n3_m30c_bounds, @n5_m30c_first⟩

/-- **Observation M30** (v144), whole: (a) and (b) for every `k ≥ 2` (Corollary 28 of v153) and
(c) for `k = 5`.

Scope: the conjunction of `MockTheta.V152.corollary28` (which carries the tag for (a, b)) and
`n5_m30c`, each as stated and scoped there, quantified over all their arguments. The text's "(c) is
a numerical statement"; the deviation for `F₁` with `ℓ = 3, 4, 5` noted at `n5_m30c_first`
applies.

[formalises: v144 Observation M30] -/
theorem n5_m30 : type_of% @MockTheta.V152.corollary28 ∧ type_of% @n5_m30c :=
  ⟨@MockTheta.V152.corollary28, @n5_m30c⟩

end MockTheta.N5
