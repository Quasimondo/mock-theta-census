module

public import MockTheta.K141T136
import Mathlib.Tactic

/-!
# Theorem 136 (d) of v141: the two minors

`Λ_{1,1}Λ_{2,2} − Λ_{1,2}Λ_{2,1} = 1 + O(Q)` and `Λ_{1,3}Λ_{2,4} − Λ_{1,4}Λ_{2,3} = −1 + O(Q)`.
Proved from Theorem 138 (`(Q)∞Λ_{ℓ,j} = η_{ℓ,j}N(ρ_j, 2ℓ)`), `N(ρ, σ) ≡ 1` and `(Q)∞ ≡ 1` mod `Q`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

open MockTheta.V73 MockTheta.V152 MockTheta.PropN MockTheta.Paths MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K] {q : K⸨X⸩} {e : ℤ}

/-- `(q; q)∞ ≡ 1 mod q`. -/
lemma kf_v_poch_sub_one (hB : IsBase q e) : Valued.v ((q; q)_∞ - 1) ≤ exp (-e) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_qPochhammerInf q hB.isTopNil)
  have h0 : ∑ i ∈ range 1, qPochhammerInfInner (-q) q i = 1 := by
    simp [qPochhammerInfInner]
  rw [h0] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun k ↦ ?_
  rw [qPochhammerInfInner, bInv_eq_inv (hB.poch_ne_zero _), map_mul, map_inv₀, hB.v_poch,
    inv_one, one_mul, map_mul, map_pow, Valuation.map_neg, ← map_pow]
  rw [hB.v_pow]
  refine mul_le_of_le_one_right' (hB.v_pow_le_one _) |>.trans (exp_le_exp.2 ?_)
  push_cast; nlinarith [hB.1]

lemma kf_N_term (hB : IsBase q e) (ρ σ : ℤ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ 4) (h3 : 1 ≤ σ) (h4 : σ ≤ 8)
    (n : ℤ) : Valued.v (q ^ (n * (45 * n + 9 * ρ - 5 * σ)) - q ^ ((5 * n + ρ) * (9 * n + σ)) -
      if n = 0 then 1 else 0) ≤ exp (-e) := by
  have he := hB.1
  have hb : 1 ≤ (5 * n + ρ) * (9 * n + σ) := by
    rcases le_or_gt 0 n with hn | hn
    · nlinarith
    · nlinarith
  have hvb : Valued.v (q ^ ((5 * n + ρ) * (9 * n + σ))) ≤ exp (-e) := by
    rw [hB.v_zpow, exp_le_exp]; nlinarith
  split_ifs with hn
  · subst hn
    rw [zero_mul, zpow_zero, sub_sub_cancel_left, Valuation.map_neg]
    exact hvb
  · have ha : 1 ≤ n * (45 * n + 9 * ρ - 5 * σ) := by
      rcases lt_or_gt_of_ne hn with hn | hn
      · nlinarith
      · nlinarith
    rw [sub_zero]
    refine Valuation.map_sub_le _ ?_ hvb
    rw [hB.v_zpow, exp_le_exp]; nlinarith

/-- `N(ρ, σ) ≡ 1 mod q` for `1 ≤ ρ ≤ 4`, `1 ≤ σ ≤ 8`. -/
lemma kf_v_N_sub_one (hB : IsBase q e) (ρ σ : ℤ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ 4) (h3 : 1 ≤ σ)
    (h4 : σ ≤ 8) : Valued.v (kf_N q ρ σ - 1) ≤ exp (-e) := by
  have h := (kf_N_hasSum hB ρ σ).sub (hasSum_ite_eq (0 : ℤ) (1 : K⸨X⸩))
  have h' := (Equiv.intEquivNat.symm.hasSum_iff).2 h
  exact LaurentSeries.valuation_le_of_hasSum h' _ fun n ↦ kf_N_term hB ρ σ h1 h2 h3 h4 _

lemma kf_v_le_one_of (hB : IsBase q e) {x : K⸨X⸩} (h : Valued.v (x - 1) ≤ exp (-e)) :
    Valued.v x ≤ 1 := by
  rw [show x = (x - 1) + 1 by ring]
  exact Valuation.map_add_le _ (h.trans (by rw [← exp_zero, exp_le_exp]; linarith [hB.1]))
    (map_one _).le

lemma kf_v_eq_one_of (hB : IsBase q e) {x : K⸨X⸩} (h : Valued.v (x - 1) ≤ exp (-e)) :
    Valued.v x = 1 := by
  have h1 : Valued.v (x - 1) < Valued.v (1 : K⸨X⸩) := by
    rw [map_one]; exact h.trans_lt (by rw [← exp_zero, exp_lt_exp]; linarith [hB.1])
  rw [Valuation.map_eq_of_sub_lt _ h1, map_one]

/-- `x·y ≡ 1` if `x ≡ 1` and `y ≡ 1`. -/
lemma kf_v_mul_sub_one (hB : IsBase q e) {x y : K⸨X⸩} (hx : Valued.v (x - 1) ≤ exp (-e))
    (hy : Valued.v (y - 1) ≤ exp (-e)) : Valued.v (x * y - 1) ≤ exp (-e) := by
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  refine Valuation.map_add_le _ ?_ hy
  rw [map_mul]; exact mul_le_of_le_one_right' (kf_v_le_one_of hB hy) |>.trans hx

lemma kf_v_q2_mul (hB : IsBase q e) {x y : K⸨X⸩} (hx : Valued.v (x - 1) ≤ exp (-e))
    (hy : Valued.v (y - 1) ≤ exp (-e)) : Valued.v (q ^ 2 * x * y) ≤ exp (-e) := by
  rw [mul_assoc, map_mul, map_mul]
  refine (mul_le_of_le_one_right' (mul_le_one' (kf_v_le_one_of hB hx)
    (kf_v_le_one_of hB hy))).trans ?_
  rw [hB.v_pow, exp_le_exp]; push_cast; nlinarith [hB.1]

/-- **Theorem 136 (d)** (v141), for every base `q`: the two minors are `1 + O(q)` and
`−1 + O(q)`, so in particular nonzero. -/
theorem kf_thm136d_base (hB : IsBase q e) :
    Valued.v (kf_Lam q 1 1 * kf_Lam q 2 2 - kf_Lam q 1 2 * kf_Lam q 2 1 - 1) ≤ exp (-e) ∧
    Valued.v (kf_Lam q 1 3 * kf_Lam q 2 4 - kf_Lam q 1 4 * kf_Lam q 2 3 + 1) ≤ exp (-e) := by
  have hP := kf_v_poch_sub_one hB
  have hP1 := kf_v_eq_one_of hB hP
  have hPne : (q; q)_∞ ≠ 0 := fun h ↦ by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hL : ∀ ℓ j, 1 ≤ ℓ → ℓ ≤ 4 → 1 ≤ j → j ≤ 4 →
      kf_Lam q ℓ j = kf_eta q ℓ j * kf_N q (kf_rho j) (2 * ℓ) / (q; q)_∞ := fun ℓ j a b c d ↦ by
    rw [← kf_theorem138 hB ℓ j a b c d]; field_simp
  have hN : ∀ ρ σ : ℤ, 1 ≤ ρ → ρ ≤ 4 → 1 ≤ σ → σ ≤ 8 → Valued.v (kf_N q ρ σ - 1) ≤ exp (-e) :=
    fun ρ σ a b c d ↦ kf_v_N_sub_one hB ρ σ a b c d
  have hP2 := kf_v_mul_sub_one hB hP hP
  have hPP : Valued.v ((q; q)_∞ * (q; q)_∞) = 1 := by rw [map_mul, hP1, one_mul]
  rw [hL 1 1 le_rfl (by norm_num) le_rfl (by norm_num), hL 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), hL 1 2 le_rfl (by norm_num) (by norm_num) (by norm_num),
    hL 2 1 (by norm_num) (by norm_num) le_rfl (by norm_num), hL 1 3 le_rfl (by norm_num)
    (by norm_num) (by norm_num), hL 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hL 1 4 le_rfl (by norm_num) (by norm_num) (by norm_num), hL 2 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  simp only [kf_eta, kf_rho]
  norm_num
  constructor
  · rw [show kf_N q 1 2 / (q; q)_∞ * (kf_N q 3 4 / (q; q)_∞) -
        -(q * kf_N q 3 2) / (q; q)_∞ * (-(q * kf_N q 1 4) / (q; q)_∞) - 1 =
        ((kf_N q 1 2 * kf_N q 3 4 - 1) - q ^ 2 * kf_N q 3 2 * kf_N q 1 4 -
          ((q; q)_∞ * (q; q)_∞ - 1)) / ((q; q)_∞ * (q; q)_∞) by field_simp; ring,
      map_div₀, hPP, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _
      (kf_v_mul_sub_one hB (hN 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (hN 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      (kf_v_q2_mul hB (hN 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (hN 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))) hP2
  · rw [show -kf_N q 2 2 / (q; q)_∞ * (kf_N q 4 4 / (q; q)_∞) -
        -(q ^ 2 * kf_N q 4 2) / (q; q)_∞ * (kf_N q 2 4 / (q; q)_∞) + 1 =
        (-(kf_N q 2 2 * kf_N q 4 4 - 1) + q ^ 2 * kf_N q 4 2 * kf_N q 2 4 +
          ((q; q)_∞ * (q; q)_∞ - 1)) / ((q; q)_∞ * (q; q)_∞) by field_simp; ring,
      map_div₀, hPP, div_one]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_
      (kf_v_q2_mul hB (hN 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (hN 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))) hP2
    rw [Valuation.map_neg]
    exact kf_v_mul_sub_one hB (hN 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (hN 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

local notation "𝐐" => ((sL : K⸨X⸩) ^ 2)

/-- **Theorem 136 (d)** (v141): `Λ_{1,1}Λ_{2,2} − Λ_{1,2}Λ_{2,1} = 1 + O(Q)` and
`Λ_{1,3}Λ_{2,4} − Λ_{1,4}Λ_{2,3} = −1 + O(Q)`; in particular both minors are nonzero.

Scope: in `K⸨X⸩` with `Q = s²`, `Λ_{ℓ,j}` the sums `kf_Lam` of Theorem 136 (c); `O(Q)` is
`v ≤ exp(−2)` (order at least `1` in `Q`). Proved through Theorem 138 (`kf_theorem138`), not by
the computation of the addendum's script. The consequence "dimension exactly 2" is stated as the
nonvanishing of the minors.

[formalises: v141 Theorem 136 (d)] -/
theorem kf_thm136d :
    Valued.v (kf_Lam 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 - 1) ≤ exp (-2) ∧
    Valued.v (kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 + 1) ≤ exp (-2) ∧
    kf_Lam (K := K) 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 ≠ 0 ∧
    kf_Lam (K := K) 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 ≠ 0 := by
  have hB := kf_isBase (K := K)
  obtain ⟨h1, h2⟩ := kf_thm136d_base hB
  refine ⟨h1, h2, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := kf_v_eq_one_of hB h1
    rw [h, map_zero] at this; exact zero_ne_one this
  · have := kf_v_eq_one_of hB (x := -(kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3))
      (by rw [show -(kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3) - 1 =
        -(kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 + 1) by ring,
        Valuation.map_neg]; exact h2)
    rw [h, neg_zero, map_zero] at this; exact zero_ne_one this

/-! ## Theorem 136 (c) in the form `R = Σ_κ h_κ·u_{−κ}`, and (d) as "dimension exactly 2" -/

/-- `Q^{i²−i}K(i, 0)/(Q)_{2i}`. -/
noncomputable def kf_xe (i : ℕ) : K⸨X⸩ :=
  𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_K 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i)

/-- `Q^{i²−i}J(i, 0)/(Q)_{2i}`. -/
noncomputable def kf_ye (i : ℕ) : K⸨X⸩ :=
  𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_Jm 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i)

/-- `Q^{i²}U_i/(Q)_{2i+1}`, `U_i = K°(i, 0)`. -/
noncomputable def kf_xo (i : ℕ) : K⸨X⸩ :=
  𝐐 ^ ((i : ℤ) ^ 2) * kf_Ko 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1)

/-- `Q^{i²}(V_i − (1 + Q)U_i)/(Q)_{2i+1}`, `V_i = K°(i, 1)`. -/
noncomputable def kf_yo (i : ℕ) : K⸨X⸩ :=
  𝐐 ^ ((i : ℤ) ^ 2) * (kf_Ko 𝐐 i 1 - (1 + 𝐐) * kf_Ko 𝐐 i 0) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1)

/-- `h_κ(ℓ)` of Theorem 136 (c): `h_{2i} = Λ_{ℓ,1}x_i + Λ_{ℓ,2}y_i`,
`h_{2i+1} = Λ_{ℓ,3}x°_i + Λ_{ℓ,4}y°_i` (`x, y, x°, y°` = `kf_xe`, `kf_ye`, `kf_xo`, `kf_yo`). -/
noncomputable def kf_hk (ℓ κ : ℕ) : K⸨X⸩ :=
  if κ % 2 = 0 then kf_Lam 𝐐 ℓ 1 * kf_xe (κ / 2) + kf_Lam 𝐐 ℓ 2 * kf_ye (κ / 2)
  else kf_Lam 𝐐 ℓ 3 * kf_xo (κ / 2) + kf_Lam 𝐐 ℓ 4 * kf_yo (κ / 2)

lemma kf_h_even (ℓ i : ℕ) :
    kf_hk (K := K) ℓ (2 * i) = kf_Lam 𝐐 ℓ 1 * kf_xe i + kf_Lam 𝐐 ℓ 2 * kf_ye i := by
  simp [kf_hk]

lemma kf_h_odd (ℓ i : ℕ) :
    kf_hk (K := K) ℓ (2 * i + 1) = kf_Lam 𝐐 ℓ 3 * kf_xo i + kf_Lam 𝐐 ℓ 4 * kf_yo i := by
  have h : (2 * i + 1) % 2 ≠ 0 := by omega
  simp only [kf_hk, h, ↓reduceIte]
  rw [show (2 * i + 1) / 2 = i by omega]

/-- **Theorem 136 (c)**, the form with `h_κ`: `R_{4,ℓ} = Σ_κ h_κ(ℓ)·u_{−κ}`. -/
theorem kf_thm136c_h (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    HasSum (fun κ : ℕ ↦ kf_hk (K := K) ℓ κ * uZ (-(κ : ℤ))) (ruleB 2 ℓ 1) := by
  obtain ⟨hc, hR⟩ := kf_thm136c (K := K) ℓ hℓ1 hℓ
  have h1 := (hc 1 le_rfl (by norm_num)).2
  have h2 := (hc 2 (by norm_num) (by norm_num)).2
  have h3 := (hc 3 (by norm_num) (by norm_num)).2
  have h4 := (hc 4 (by norm_num) le_rfl).2
  have hE := (h1.mul_left (kf_Lam 𝐐 ℓ 1)).add (h2.mul_left (kf_Lam 𝐐 ℓ 2))
  have hO := (h3.mul_left (kf_Lam 𝐐 ℓ 3)).add (h4.mul_left (kf_Lam 𝐐 ℓ 4))
  have hS : HasSum (Sum.elim
      (fun i ↦ kf_Lam 𝐐 ℓ 1 * kf_Lx 1 i + kf_Lam 𝐐 ℓ 2 * kf_Lx (K := K) 2 i)
      (fun i ↦ kf_Lam 𝐐 ℓ 3 * kf_Lx 3 i + kf_Lam 𝐐 ℓ 4 * kf_Lx (K := K) 4 i))
      ((kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2) +
      (kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL (K := K) 4)) :=
    HasSum.sum (f := Sum.elim
      (fun i ↦ kf_Lam 𝐐 ℓ 1 * kf_Lx 1 i + kf_Lam 𝐐 ℓ 2 * kf_Lx (K := K) 2 i)
      (fun i ↦ kf_Lam 𝐐 ℓ 3 * kf_Lx 3 i + kf_Lam 𝐐 ℓ 4 * kf_Lx (K := K) 4 i)) hE hO
  rw [hR, show kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2 +
      kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL (K := K) 4 =
      (kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2) +
      (kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL (K := K) 4) by ring]
  have he : ∀ i, kf_hk (K := K) ℓ (2 * i) * uZ (-((2 * i : ℕ) : ℤ)) =
      kf_Lam 𝐐 ℓ 1 * kf_Lx 1 i + kf_Lam 𝐐 ℓ 2 * kf_Lx 2 i := fun i ↦ by
    rw [kf_h_even]
    simp only [kf_Lx, kf_xe, kf_ye]
    ring
  have ho : ∀ i, kf_hk (K := K) ℓ (2 * i + 1) * uZ (-((2 * i + 1 : ℕ) : ℤ)) =
      kf_Lam 𝐐 ℓ 3 * kf_Lx 3 i + kf_Lam 𝐐 ℓ 4 * kf_Lx 4 i := fun i ↦ by
    rw [kf_h_odd]
    simp only [kf_Lx, kf_xo, kf_yo]
    ring
  rw [← Equiv.natSumNatEquivNat.hasSum_iff]
  refine hS.congr_fun fun x ↦ ?_
  rcases x with i | i
  · exact he i
  · exact ho i

lemma kf_xy_minor_even : kf_xe (K := K) 0 * kf_ye 1 - kf_xe 1 * kf_ye 0 ≠ 0 := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have hJ := (kf_thm131c (𝐐 : K⸨X⸩) hQ).2.2.1
  have e : kf_xe (K := K) 0 * kf_ye 1 - kf_xe 1 * kf_ye 0 = -(1 / ((𝐐 : K⸨X⸩); 𝐐)_2) := by
    have h2 := kf_Qs_poch_ne (K := K) 2
    simp only [kf_xe, kf_ye, Nat.cast_zero, Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, sub_self, zpow_zero, mul_zero, mul_one,
      qPochhammer_zero, one_mul, div_one]
    rw [hJ 0 le_rfl, hJ 1 (by norm_num), kf_K00, kf_K01, kf_K10, kf_K11]
    field_simp
    ring
  rw [e]
  exact neg_ne_zero.2 (one_div_ne_zero (kf_Qs_poch_ne 2))

lemma kf_xy_minor_odd : kf_xo (K := K) 0 * kf_yo 1 - kf_xo 1 * kf_yo 0 ≠ 0 := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have hc := kf_thm132c (𝐐 : K⸨X⸩) hQ
  have e : kf_xo (K := K) 0 * kf_yo 1 - kf_xo 1 * kf_yo 0 =
      𝐐 / (((𝐐 : K⸨X⸩); 𝐐)_1 * ((𝐐 : K⸨X⸩); 𝐐)_3) := by
    have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
    have h1 := kf_Qs_poch_ne (K := K) 1
    have h3 := kf_Qs_poch_ne (K := K) 3
    simp only [kf_xo, kf_yo, Nat.cast_zero, Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, zpow_zero, zpow_one, mul_zero, mul_one, zero_add,
      one_mul, show 2 * 1 + 1 = 3 from rfl]
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]
    field_simp
    ring
  rw [e]
  exact div_ne_zero hQ (mul_ne_zero (kf_Qs_poch_ne 1) (kf_Qs_poch_ne 3))

/-- Two sequences with a nonzero `2 × 2` minor are linearly independent. -/
lemma kf_indep2 {x y : ℕ → K⸨X⸩} (h : x 0 * y 1 - x 1 * y 0 ≠ 0) (a b : K⸨X⸩)
    (hab : ∀ i, a * x i + b * y i = 0) : a = 0 ∧ b = 0 := by
  have h0 := hab 0
  have h1 := hab 1
  constructor
  · refine (mul_eq_zero.1 (?_ : (x 0 * y 1 - x 1 * y 0) * a = 0)).resolve_left h
    linear_combination y 1 * h0 - y 0 * h1
  · refine (mul_eq_zero.1 (?_ : (x 0 * y 1 - x 1 * y 0) * b = 0)).resolve_left h
    linear_combination x 0 * h1 - x 1 * h0

/-- If `(x, y)` are independent and `det M ≠ 0`, the rows `M_{1,1}x + M_{1,2}y`,
`M_{2,1}x + M_{2,2}y` are independent. -/
lemma kf_rows_indep {x y : ℕ → K⸨X⸩} (h : x 0 * y 1 - x 1 * y 0 ≠ 0) {m11 m12 m21 m22 : K⸨X⸩}
    (hm : m11 * m22 - m12 * m21 ≠ 0) (a b : K⸨X⸩)
    (hab : ∀ i, a * (m11 * x i + m12 * y i) + b * (m21 * x i + m22 * y i) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2⟩ := kf_indep2 h (a * m11 + b * m21) (a * m12 + b * m22) fun i ↦ by
    linear_combination hab i
  constructor
  · refine (mul_eq_zero.1 (?_ : (m11 * m22 - m12 * m21) * a = 0)).resolve_left hm
    linear_combination m22 * h1 - m21 * h2
  · refine (mul_eq_zero.1 (?_ : (m11 * m22 - m12 * m21) * b = 0)).resolve_left hm
    linear_combination m11 * h2 - m12 * h1

/-- **Theorem 136 (d)**, dimension: for each parity of `κ` the vectors `(h_κ(ℓ))_κ`,
`ℓ = 1, …, 4`, span a space of dimension exactly `2`: all lie in the span of the two sequences
`x, y` (resp. `x°, y°`), these are independent, and the rows `ℓ = 1, 2` are independent. -/
theorem kf_thm136d_dim :
    ((∀ ℓ i : ℕ, kf_hk (K := K) ℓ (2 * i) = kf_Lam 𝐐 ℓ 1 * kf_xe i + kf_Lam 𝐐 ℓ 2 * kf_ye i) ∧
      (∀ a b : K⸨X⸩, (∀ i, a * kf_xe i + b * kf_ye i = 0) → a = 0 ∧ b = 0) ∧
      ∀ a b : K⸨X⸩, (∀ i, a * kf_hk (K := K) 1 (2 * i) + b * kf_hk 2 (2 * i) = 0) →
        a = 0 ∧ b = 0) ∧
    ((∀ ℓ i : ℕ, kf_hk (K := K) ℓ (2 * i + 1) = kf_Lam 𝐐 ℓ 3 * kf_xo i + kf_Lam 𝐐 ℓ 4 * kf_yo i) ∧
      (∀ a b : K⸨X⸩, (∀ i, a * kf_xo i + b * kf_yo i = 0) → a = 0 ∧ b = 0) ∧
      ∀ a b : K⸨X⸩, (∀ i, a * kf_hk (K := K) 1 (2 * i + 1) + b * kf_hk 2 (2 * i + 1) = 0) →
        a = 0 ∧ b = 0) := by
  obtain ⟨-, -, d1, d2⟩ := kf_thm136d (K := K)
  refine ⟨⟨kf_h_even, kf_indep2 kf_xy_minor_even, fun a b hab ↦ ?_⟩,
    ⟨kf_h_odd, kf_indep2 kf_xy_minor_odd, fun a b hab ↦ ?_⟩⟩
  · exact kf_rows_indep kf_xy_minor_even d1 a b fun i ↦ by
      rw [← kf_h_even, ← kf_h_even]; exact hab i
  · exact kf_rows_indep kf_xy_minor_odd d2 a b fun i ↦ by
      rw [← kf_h_odd, ← kf_h_odd]; exact hab i

/-- **Theorem 136** (v141), all four parts, for `k = 4` and `ℓ = 1, …, 4`: (a) summability and
grouping of the rule; (b) the coefficients `T_ℓ[s, κ]` as functions of `s` (the table `kf_gab`);
(c) the collapse `R_{4,ℓ} = Σ_j Λ_{ℓ,j}𝔏_j`, and equivalently `R_{4,ℓ} = Σ_κ h_κ(ℓ)u_{−κ}`
(`kf_thm136c_h`); (d) the two minors are `±1 + O(Q)`, and for each parity of `κ` the vectors
`(h_κ(ℓ))_κ` span a space of dimension exactly `2` (`kf_thm136d_dim`: every row lies in the span
of two independent sequences, and the rows `ℓ = 1, 2` are independent).

Scope: in `K⸨X⸩` with `Q = s²`; as in the parts `kf_thm136a`, `kf_thm136b`, `kf_thm136c`,
`kf_thm136d` (`R_{4,ℓ} = ruleB 2 ℓ 1`, `T_ℓ[s, κ] = kf_T`, `Λ_{ℓ,j} = kf_Lam`, `𝔏_j = kf_frakL`).
As Observation M27 (d) of v136: the four single sums of (d) are `𝔏₁ = Σ w_iu_{−2i}`,
`𝔏₃ = −(Q)₁Σ v_iu_{−2i−1}`, and `𝔏₂`, `𝔏₄` are the sums with the weights `w_i − Q⁻¹(Q)₂w′_i` and
`−(Q)₃Q⁻²v′_i + (1 + Q)(Q)₁v_i` (`J(i, 0) = K(i, 0) − K(i, 1)`, `V_i − (1 + Q)U_i`), an
invertible change of basis; the coefficients `λ, λ′, μ, μ′` are the corresponding combinations of
the `Λ_{ℓ,j}`, which are the sums over `s` of (c) (`kf_thm136c`).

[formalises: v141 Theorem 136]
[formalises: v136 Observation M27 (d)] -/
theorem kf_thm136 :
    (∀ ℓ : ℕ, (∀ (e : ℕ → ℕ) (j : ℤ), j ≤ cN ℓ 0 e 2 → expo ℓ 0 2 e j ≤ 0) ∧
      Summable (ruleBt (K := K) (K' := 2) ℓ 1) ∧
      HasSum (fun p : ℕ × ℕ ↦ kf_T (K := K) ℓ p.1 p.2 * uZ (-(p.2 : ℤ))) (ruleB 2 ℓ 1)) ∧
    (∀ ℓ s i : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      (kf_T ℓ s (2 * i) = if (s + ℓ) % 2 = 1 then
        (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
          (𝐐 ^ ((i : ℤ) ^ 2 - i) * ((kf_gab 𝐐 ℓ s).2.1 * kf_K 𝐐 i 0 +
            (kf_gab 𝐐 ℓ s).2.2 * kf_Jm 𝐐 i 0) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i))
      else 0) ∧
      (kf_T ℓ s (2 * i + 1) = if (s + ℓ) % 2 = 0 then
        (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
          (𝐐 ^ ((i : ℤ) ^ 2) * ((kf_gab 𝐐 ℓ s).2.1 * kf_Ko 𝐐 i 0 +
            (kf_gab 𝐐 ℓ s).2.2 * kf_Ko 𝐐 i 1) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1))
      else 0)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      HasSum (fun s : ℕ ↦ kf_Lt (𝐐 : K⸨X⸩) ℓ j s / ((𝐐 : K⸨X⸩); 𝐐)_s) (kf_Lam 𝐐 ℓ j) ∧
      HasSum (kf_Lx (K := K) j) (kf_frakL j)) ∧
      ruleB 2 ℓ 1 = kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2 +
        kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL 4) ∧
    (Valued.v (kf_Lam 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 - 1) ≤ exp (-2) ∧
      Valued.v (kf_Lam 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 + 1) ≤ exp (-2) ∧
      kf_Lam (K := K) 𝐐 1 1 * kf_Lam 𝐐 2 2 - kf_Lam 𝐐 1 2 * kf_Lam 𝐐 2 1 ≠ 0 ∧
      kf_Lam (K := K) 𝐐 1 3 * kf_Lam 𝐐 2 4 - kf_Lam 𝐐 1 4 * kf_Lam 𝐐 2 3 ≠ 0) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      HasSum (fun κ : ℕ ↦ kf_hk (K := K) ℓ κ * uZ (-(κ : ℤ))) (ruleB 2 ℓ 1)) ∧
    type_of% (kf_thm136d_dim (K := K)) :=
  ⟨kf_thm136a, fun ℓ s i h1 h2 ↦ kf_thm136b ℓ s i h1 h2, kf_thm136c, kf_thm136d,
    kf_thm136c_h, kf_thm136d_dim⟩

end MockTheta.K4
