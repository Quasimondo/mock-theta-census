module

public import MockTheta.N25JDefs
public import QSeries.Identities.SeriesInT
import Mathlib.Tactic

/-!
# v235 Lemma P311 (b): from the single sums to the cone of `5a² − 6b²`

In `K⸨X⸩` (`q = X`, any field `K`), for `F₁ = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}` (`n25_jF1`) and
`F₀ − 1 = Σ_{n≥0} q^{2(n+1)²}/(q; q²)_{n+1}` (`n25_jF0`), this file has the passage from the
single sums

  `Σ_{m≥0} (1 − q^{m+1}) q^{m(3m+5)/2} W³_m`,  `−Σ_{m≥0} q(1 − q^{m+1}) q^{m(3m+5)/2} W¹_m`,
  `W^c_m = Σ_{r≤m} (−1)^j q^{−j(5j+c)}`, `j = ι(r)` (`n25_jW`),

to the Hecke–Rogers double sums over the cone of `5a² − 6b²` (`n25_jN`) and to the integer
coefficients (`n25_jcone`):

* `n25_j_hasSum_F1`, `n25_j_hasSum_F0`: the two series converge;
* `n25_j_F1_bridge`, `n25_j_F0_bridge`: they are the images of `n25_jgF1`, `n25_jgF0 : ℤ⟦X⟧`;
* `n25_j_cone_F1`, `n25_j_cone_F0`: a sum `L` of the single sum is the sum of the family
  `−(−3/a)χ₂₀(b)q^{(5a²−6b²−71)/120}`, resp. `(−3/a)χ₂₀(b)q^{(5a²−6b²+1)/120}`, over the cone
  `a, b > 0` odd, `6b < 5a`, `3 ∤ a`, `b ≡ ±3`, resp. `±1 (mod 10)`;
* `n25_j_coeff_F1`, `n25_j_coeff_F0`: the coefficient of `qⁿ` of such a sum is
  `−n25_jcone 3 (120n + 71)`, resp. `n25_jcone 1 (120n − 1)`;
* `n25_j_conv_F1`, `n25_j_conv_F0`: the same for the Cauchy products `n25_conv n25_θ4c n25_jcF1`,
  `n25_conv n25_θ4c n25_jcF0` of the integer coefficient sequences.

Proof. Expanding `1 − q^{m+1}` and `W^c_m` gives a family over two copies of the pairs `(r, s)`,
`m = r + s` (`n25_jd_core`, in the style of `n25_a_core`); the terms have valuation at most
`e^{1−(r+s)}` because `m(3m+5)/2 − j(5j+c) ≥ m − 1` for `r ≤ m` (`n25_jd_v`). The two copies are
mapped to the cone by `a = 6m + 5`, resp. `a = 6m + 7`, and `b = |10j + c|` (`n25_jd_i`,
`n25_jd_b`): this map is injective, its image is the cone (`n25_jd_N_zero`, `n25_jd_cone`),
`(−3/a) = −1`, resp. `+1`, `χ₂₀(b) = (−1)^j` (`n25_jd_χ20`) and
`120(m(3m+5)/2 − j(5j+c)) = 5(6m+5)² − 6(10j+c)² − 125 + 6c²` (`n25_jd_N_inl`, `n25_jd_N_inr`).
On the cone `5a² − 6b² ≡ 5 − 6c² (mod 120)` (`n25_jd_mod`), and the points with
`5a² − 6b² = D` have `a, b ≤ 2D` (`n25_jd_cone_iff`).
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

namespace MockTheta.N25

open MockTheta.Theorem31 MockTheta.PropN MockTheta.V104 MockTheta.V105 MockTheta.T2 MockTheta.T4

variable {K : Type*} [Field K]

/-! ## The series `F₁`, `F₀ − 1` -/

/-- `F₁ ∈ K⸨X⸩` is the image of `n25_jgF1 ∈ ℤ⟦X⟧`. -/
theorem n25_j_F1_bridge : (n25_jF1 : K⸨X⸩) = n25_aι n25_jgF1 :=
  (n25_a_bridge (fun n ↦ 2 * n * (n + 1)) (fun n ↦ by nlinarith) n25_jgF1
    fun m ↦ by rw [n25_jgF1, PowerSeries.coeff_mk]).tsum_eq

/-- `F₀ − 1 ∈ K⸨X⸩` is the image of `n25_jgF0 ∈ ℤ⟦X⟧`. -/
theorem n25_j_F0_bridge : (n25_jF0 : K⸨X⸩) = n25_aι n25_jgF0 :=
  (n25_a_bridge (fun n ↦ 2 * (n + 1) ^ 2) (fun n ↦ by nlinarith) n25_jgF0
    fun m ↦ by rw [n25_jgF0, PowerSeries.coeff_mk]).tsum_eq

/-- The series `F₁` converges in `K⸨X⸩`. -/
theorem n25_j_hasSum_F1 :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (2 * n * (n + 1)) / (pp; pp ^ 2)_(n + 1)) n25_jF1 := by
  have h := n25_a_bridge (K := K) (fun n ↦ 2 * n * (n + 1)) (fun n ↦ by nlinarith) n25_jgF1
    fun m ↦ by rw [n25_jgF1, PowerSeries.coeff_mk]
  rwa [← n25_j_F1_bridge] at h

/-- The series `F₀ − 1` converges in `K⸨X⸩`. -/
theorem n25_j_hasSum_F0 :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (2 * (n + 1) ^ 2) / (pp; pp ^ 2)_(n + 1)) n25_jF0 := by
  have h := n25_a_bridge (K := K) (fun n ↦ 2 * (n + 1) ^ 2) (fun n ↦ by nlinarith) n25_jgF0
    fun m ↦ by rw [n25_jgF0, PowerSeries.coeff_mk]
  rwa [← n25_j_F0_bridge] at h

/-! ## Sums over the pairs `(r, s)`, `m = r + s` -/

/-- `Σ_{r,s≥0} w(r + s) u(r) = Σ_{m≥0} w(m) Σ_{r≤m} u(r)`. -/
lemma n25_jd_fibre (w u : ℕ → K⸨X⸩) (C : ℤ)
    (hv : ∀ r s : ℕ, Valued.v (w (r + s) * u r) ≤ exp (-((r + s : ℕ) : ℤ) + C)) :
    ∃ S, HasSum (fun x : ℕ × ℕ ↦ w (x.1 + x.2) * u x.1) S ∧
      HasSum (fun m ↦ w m * ∑ r ∈ range (m + 1), u r) S := by
  set G : ℕ × ℕ → K⸨X⸩ := fun x ↦ w (x.1 + x.2) * u x.1 with hG
  have hGs : Summable G :=
    QSeries.Identities.summable_prod_of_valuation_le C fun x ↦ hv x.1 x.2
  refine ⟨_, hGs.hasSum, ?_⟩
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hGs.hasSum).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  convert hsig using 1
  funext N
  refine Eq.trans ?_ (Finset.sum_coe_sort (antidiagonal N) G).symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j)), mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  simp only [hG]
  rw [show i + (N - i) = N by omega]

/-- Two copies of the pairs `(r, s)`: a family `g` that is `w₊(r + s)u(r)` on the image of the
first copy of `ℕ × ℕ`, `w₋(r + s)u(r)` on the image of the second and `0` elsewhere has the sum
`Σ_m (w₊(m) + w₋(m)) Σ_{r≤m} u(r)`. -/
lemma n25_jd_core {ι : Type*} (g : ι → K⸨X⸩) (i : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ι)
    (hi : Function.Injective i) (hz : ∀ x, x ∉ Set.range i → g x = 0) (wp wm u : ℕ → K⸨X⸩)
    (C : ℤ) (hp : ∀ r s : ℕ, Valued.v (wp (r + s) * u r) ≤ exp (-((r + s : ℕ) : ℤ) + C))
    (hm : ∀ r s : ℕ, Valued.v (wm (r + s) * u r) ≤ exp (-((r + s : ℕ) : ℤ) + C))
    (gp : ∀ r s, g (i (Sum.inl (r, s))) = wp (r + s) * u r)
    (gm : ∀ r s, g (i (Sum.inr (r, s))) = wm (r + s) * u r) {L : K⸨X⸩}
    (h : HasSum (fun m ↦ wp m * ∑ r ∈ range (m + 1), u r + wm m * ∑ r ∈ range (m + 1), u r) L) :
    HasSum g L := by
  obtain ⟨Sp, hp1, hp2⟩ := n25_jd_fibre wp u C hp
  obtain ⟨Sm, hm1, hm2⟩ := n25_jd_fibre wm u C hm
  have hL : L = Sp + Sm := h.unique (hp2.add hm2)
  rw [hL, ← hi.hasSum_iff hz]
  refine HasSum.sum ?_ ?_
  · convert hp1 using 1
    funext x
    exact gp x.1 x.2
  · convert hm1 using 1
    funext x
    exact gm x.1 x.2

/-! ## The indices -/

/-- The term `(−1)^j q^{−j(5j+c)}`, `j = ι(r)`, of `W^c_m`. -/
noncomputable def n25_jd_u (c : ℤ) (r : ℕ) : K⸨X⸩ :=
  (-1) ^ n25_jι r * (pp : K⸨X⸩) ^ (-(n25_jι r * (5 * n25_jι r + c)))

lemma n25_jd_W (c : ℤ) (m : ℕ) : n25_jW (K := K) c m = ∑ r ∈ range (m + 1), n25_jd_u c r := rfl

/-- `b = |10ι(r) + c|` for `c = 1, 3`: `5r + c` for even `r`, `5r + 5 − c` for odd `r`. -/
def n25_jd_b (c : ℤ) (r : ℕ) : ℤ := if r % 2 = 0 then 5 * r + c else 5 * r + 5 - c

lemma n25_jd_ι_cases (r : ℕ) : (∃ k : ℕ, r = 2 * k ∧ n25_jι r = k) ∨
    ∃ k : ℕ, r = 2 * k + 1 ∧ n25_jι r = -(k : ℤ) - 1 := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, rfl, by unfold n25_jι; split_ifs <;> omega⟩
  · exact Or.inr ⟨k, rfl, by unfold n25_jι; split_ifs <;> omega⟩

lemma n25_jd_b_eq (c : ℤ) (r : ℕ) : n25_jd_b c r = 10 * n25_jι r + c ∨
    n25_jd_b c r = -(10 * n25_jι r + c) := by
  unfold n25_jd_b n25_jι
  split_ifs <;> omega

lemma n25_jd_b_sq (c : ℤ) (r : ℕ) : n25_jd_b c r ^ 2 = (10 * n25_jι r + c) ^ 2 := by
  rcases n25_jd_b_eq c r with h | h
  · rw [h]
  · rw [h]
    ring

/-- `m(3m + 5)` is even. -/
lemma n25_jd_E (m : ℕ) : 2 * (m * (3 * m + 5) / 2) = m * (3 * m + 5) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact ⟨k * (6 * k + 5), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 4), by ring⟩

/-- `χ₂₀(|10j + c|) = (−1)^j` for `c = 1, 3`. -/
lemma n25_jd_χ20 {c : ℤ} (hc : c = 1 ∨ c = 3) (r : ℕ) :
    ((n25_jχ20 (n25_jd_b c r) : ℤ) : K⸨X⸩) = (-1) ^ n25_jι r := by
  rcases Int.even_or_odd' (n25_jι r) with ⟨t, ht | ht⟩
  · have hb : n25_jd_b c r % 20 = c ∨ n25_jd_b c r % 20 = 20 - c := by
      unfold n25_jι at ht
      unfold n25_jd_b
      split_ifs at ht ⊢ <;> omega
    have he : Even (n25_jι r) := ⟨t, by omega⟩
    rw [he.neg_one_zpow, n25_jχ20, ite_eq_left (by omega), Int.cast_one]
  · have hb : n25_jd_b c r % 20 = 10 + c ∨ n25_jd_b c r % 20 = 10 - c := by
      unfold n25_jι at ht
      unfold n25_jd_b
      split_ifs at ht ⊢ <;> omega
    have ho : Odd (n25_jι r) := ⟨t, ht⟩
    rw [ho.neg_one_zpow, n25_jχ20, ite_eq_right (by omega), ite_eq_left (by omega), Int.cast_neg,
      Int.cast_one]

/-- The points `(a, b) = (6m + 5, |10j + c|)` (first copy) and `(6m + 7, |10j + c|)` (second
copy), `m = r + s`, `j = ι(r)`. -/
def n25_jd_i (c : ℤ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℤ × ℤ
  | Sum.inl (r, s) => (6 * ((r : ℤ) + s) + 5, n25_jd_b c r)
  | Sum.inr (r, s) => (6 * ((r : ℤ) + s) + 7, n25_jd_b c r)

lemma n25_jd_i_inj {c : ℤ} (hc : c = 1 ∨ c = 3) : Function.Injective (n25_jd_i c) := by
  have hb : ∀ r r' : ℕ, n25_jd_b c r = n25_jd_b c r' → r = r' := fun r r' h ↦ by
    unfold n25_jd_b at h
    split_ifs at h <;> omega
  rintro (⟨r, s⟩ | ⟨r, s⟩) (⟨r', s'⟩ | ⟨r', s'⟩) h <;>
    simp only [n25_jd_i, Prod.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] <;>
    (have := hb _ _ h.2; omega)

/-- The points of the two copies lie on the cone. -/
lemma n25_jd_cone {c : ℤ} (hc : c = 1 ∨ c = 3) (r s : ℕ) (a : ℤ)
    (ha : a = 6 * ((r : ℤ) + s) + 5 ∨ a = 6 * ((r : ℤ) + s) + 7) :
    n25_jCone c (a, n25_jd_b c r) := by
  unfold n25_jCone n25_jd_b
  dsimp only
  split_ifs <;> omega

/-- The cone is the image of the two copies. -/
lemma n25_jd_N_zero {c : ℤ} (hc : c = 1 ∨ c = 3) (κ : ℤ) (p : ℤ × ℤ)
    (h : p ∉ Set.range (n25_jd_i c)) : n25_jN (K := K) c κ p = 0 := by
  obtain ⟨a, b⟩ := p
  rw [n25_jN, ite_eq_right]
  intro hC
  obtain ⟨ha, hb, ha2, hb2, hab, ha3, hbc⟩ := hC
  dsimp only at ha hb ha2 hb2 hab ha3 hbc
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n25_jd_b c r = b := by
    rcases hbc with h1 | h1
    · refine ⟨((b - c) / 5).toNat, ?_⟩
      unfold n25_jd_b
      split_ifs <;> omega
    · refine ⟨((b + c) / 5 - 1).toNat, ?_⟩
      unfold n25_jd_b
      split_ifs <;> omega
  have hr' : b = 5 * r + c ∨ b = 5 * r + 5 - c := by
    rw [← hr, n25_jd_b]
    split_ifs <;> simp
  have ha6 : a % 6 = 5 ∨ a % 6 = 1 := by omega
  rcases ha6 with h6 | h6
  · exact h ⟨Sum.inl (r, ((a - 5) / 6).toNat - r), Prod.ext
      (show 6 * ((r : ℤ) + ((((a - 5) / 6).toNat - r : ℕ) : ℤ)) + 5 = a by omega) hr⟩
  · exact h ⟨Sum.inr (r, ((a - 7) / 6).toNat - r), Prod.ext
      (show 6 * ((r : ℤ) + ((((a - 7) / 6).toNat - r : ℕ) : ℤ)) + 7 = a by omega) hr⟩

lemma n25_jd_N_val (c κ a b χ e : ℤ) (hC : n25_jCone c (a, b))
    (hχ : n25_jχ3 a * n25_jχ20 b = χ) (he : 5 * a ^ 2 - 6 * b ^ 2 + κ = 120 * e) :
    n25_jN (K := K) c κ (a, b) = ((χ : ℤ) : K⸨X⸩) * pp ^ e := by
  rw [n25_jN, ite_eq_left hC]
  change ((n25_jχ3 a * n25_jχ20 b : ℤ) : K⸨X⸩) * pp ^ ((5 * a ^ 2 - 6 * b ^ 2 + κ) / 120) = _
  rw [hχ, he, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- The term at `(6m + 5, |10j + c|)`: `−(−1)^j q^{E+δ−j(5j+c)}`, `2E = m(3m + 5)`,
`120δ = 125 − 6c² + κ`. -/
lemma n25_jd_N_inl {c κ : ℤ} (hc : c = 1 ∨ c = 3) (δ E : ℕ) (hκ : 125 - 6 * c ^ 2 + κ = 120 * δ)
    (r s : ℕ) (hE : 2 * E = (r + s) * (3 * (r + s) + 5)) :
    n25_jN (K := K) c κ (n25_jd_i c (Sum.inl (r, s))) =
      -((pp : K⸨X⸩) ^ (E + δ) * n25_jd_u c r) := by
  have hb := n25_jd_b_sq c r
  have hEz : (2 : ℤ) * E = ((r : ℤ) + s) * (3 * ((r : ℤ) + s) + 5) := by exact_mod_cast hE
  rw [n25_jd_i, n25_jd_N_val c κ _ _ (-(n25_jχ20 (n25_jd_b c r)))
    (((E + δ : ℕ) : ℤ) + -(n25_jι r * (5 * n25_jι r + c)))
    (n25_jd_cone hc r s _ (Or.inl rfl)) ?_ ?_]
  · rw [Int.cast_neg, n25_jd_χ20 hc, n25_jd_u, zpow_add₀ pp_ne_zero, zpow_natCast]
    ring
  · rw [n25_jχ3, ite_eq_right (by omega), ite_eq_left (by omega)]
    ring
  · rw [hb]
    push_cast
    linear_combination (-60 : ℤ) * hEz + hκ

/-- The term at `(6m + 7, |10j + c|)`: `(−1)^j q^{E+m+δ−j(5j+c)}`, `2E = m(3m + 5)`,
`120δ = 245 − 6c² + κ`. -/
lemma n25_jd_N_inr {c κ : ℤ} (hc : c = 1 ∨ c = 3) (δ E : ℕ) (hκ : 245 - 6 * c ^ 2 + κ = 120 * δ)
    (r s : ℕ) (hE : 2 * E = (r + s) * (3 * (r + s) + 5)) :
    n25_jN (K := K) c κ (n25_jd_i c (Sum.inr (r, s))) =
      (pp : K⸨X⸩) ^ (E + (r + s) + δ) * n25_jd_u c r := by
  have hb := n25_jd_b_sq c r
  have hEz : (2 : ℤ) * E = ((r : ℤ) + s) * (3 * ((r : ℤ) + s) + 5) := by exact_mod_cast hE
  rw [n25_jd_i, n25_jd_N_val c κ _ _ (n25_jχ20 (n25_jd_b c r))
    (((E + (r + s) + δ : ℕ) : ℤ) + -(n25_jι r * (5 * n25_jι r + c)))
    (n25_jd_cone hc r s _ (Or.inr rfl)) ?_ ?_]
  · rw [n25_jd_χ20 hc, n25_jd_u, zpow_add₀ pp_ne_zero, zpow_natCast]
    ring
  · rw [n25_jχ3, ite_eq_left (by omega)]
    ring
  · rw [hb]
    push_cast
    linear_combination (-60 : ℤ) * hEz + hκ

/-- `v(q^e (−1)^j q^{−j(5j+c)}) ≤ e^{1−(r+s)}` for `e ≥ m(3m + 5)/2`, `m = r + s`, `j = ι(r)`:
`m(3m + 5)/2 − j(5j + c) ≥ m − 1`. -/
lemma n25_jd_v {c : ℤ} (hc : c = 1 ∨ c = 3) (E e r s : ℕ)
    (hE : 2 * E = (r + s) * (3 * (r + s) + 5)) (he : E ≤ e) :
    Valued.v ((pp : K⸨X⸩) ^ e * n25_jd_u c r) ≤ exp (-((r + s : ℕ) : ℤ) + 1) := by
  have hEz : (2 : ℤ) * E = ((r : ℤ) + s) * (3 * ((r : ℤ) + s) + 5) := by exact_mod_cast hE
  have hez : (E : ℤ) ≤ e := by exact_mod_cast he
  have hs : (0 : ℤ) ≤ s := by positivity
  have hj : 2 * (n25_jι r * (5 * n25_jι r + c)) ≤
      ((r : ℤ) + s) * (3 * ((r : ℤ) + s) + 5) - 2 * ((r : ℤ) + s) + 2 := by
    rcases n25_jd_ι_cases r with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
    · have hk0 : (0 : ℤ) ≤ k := by positivity
      rw [hk]
      push_cast
      rcases hc with rfl | rfl <;>
        nlinarith [mul_nonneg hk0 hk0, mul_nonneg hk0 hs, mul_nonneg hs hs]
    · have hk0 : (0 : ℤ) ≤ k := by positivity
      rw [hk]
      push_cast
      rcases hc with rfl | rfl <;>
        nlinarith [mul_nonneg hk0 hk0, mul_nonneg hk0 hs, mul_nonneg hs hs]
  rw [n25_jd_u, map_mul, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul,
    V104.v_pp_pow, V61.v_pp_zpow, neg_neg, ← exp_add, exp_le_exp]
  push_cast
  linarith

/-! ## The cone sums -/

/-- `Σ_{m≥0} (1 − q^{m+1}) q^{m(3m+5)/2} W³_m` is
`−Σ (−3/a)χ₂₀(b)q^{(5a²−6b²−71)/120}` over `a, b > 0` odd, `6b < 5a`, `3 ∤ a`,
`b ≡ ±3 (mod 10)`. -/
theorem n25_j_cone_F1 {L : K⸨X⸩}
    (h : HasSum (fun m : ℕ ↦ (1 - (pp : K⸨X⸩) ^ (m + 1)) * pp ^ (m * (3 * m + 5) / 2) *
      n25_jW 3 m) L) :
    HasSum (fun p : ℤ × ℤ ↦ -n25_jN (K := K) 3 (-71) p) L := by
  have hc : (3 : ℤ) = 1 ∨ (3 : ℤ) = 3 := Or.inr rfl
  refine n25_jd_core _ (n25_jd_i 3) (n25_jd_i_inj hc)
    (fun p hp ↦ by rw [n25_jd_N_zero hc _ p hp, neg_zero])
    (fun m ↦ (pp : K⸨X⸩) ^ (m * (3 * m + 5) / 2))
    (fun m ↦ -((pp : K⸨X⸩) ^ (m * (3 * m + 5) / 2 + m + 1)))
    (n25_jd_u 3) 1 (fun r s ↦ ?_) (fun r s ↦ ?_) (fun r s ↦ ?_) (fun r s ↦ ?_) ?_
  · exact n25_jd_v hc _ _ r s (n25_jd_E _) le_rfl
  · rw [neg_mul, Valuation.map_neg]
    exact n25_jd_v hc _ _ r s (n25_jd_E _) (by omega)
  · rw [n25_jd_N_inl hc 0 _ (by norm_num) r s (n25_jd_E _), neg_neg, add_zero]
  · rw [n25_jd_N_inr hc 1 _ (by norm_num) r s (n25_jd_E _), neg_mul]
  · convert h using 1
    funext m
    rw [n25_jd_W]
    ring

/-- `−Σ_{m≥0} q(1 − q^{m+1}) q^{m(3m+5)/2} W¹_m` is
`Σ (−3/a)χ₂₀(b)q^{(5a²−6b²+1)/120}` over `a, b > 0` odd, `6b < 5a`, `3 ∤ a`,
`b ≡ ±1 (mod 10)`. -/
theorem n25_j_cone_F0 {L : K⸨X⸩}
    (h : HasSum (fun m : ℕ ↦ -((pp : K⸨X⸩) * (1 - pp ^ (m + 1)) * pp ^ (m * (3 * m + 5) / 2) *
      n25_jW 1 m)) L) :
    HasSum (n25_jN (K := K) 1 1) L := by
  have hc : (1 : ℤ) = 1 ∨ (1 : ℤ) = 3 := Or.inl rfl
  refine n25_jd_core _ (n25_jd_i 1) (n25_jd_i_inj hc) (n25_jd_N_zero hc 1)
    (fun m ↦ -((pp : K⸨X⸩) ^ (m * (3 * m + 5) / 2 + 1)))
    (fun m ↦ (pp : K⸨X⸩) ^ (m * (3 * m + 5) / 2 + m + 2))
    (n25_jd_u 1) 1 (fun r s ↦ ?_) (fun r s ↦ ?_) (fun r s ↦ ?_) (fun r s ↦ ?_) ?_
  · rw [neg_mul, Valuation.map_neg]
    exact n25_jd_v hc _ _ r s (n25_jd_E _) (by omega)
  · exact n25_jd_v hc _ _ r s (n25_jd_E _) (by omega)
  · rw [n25_jd_N_inl hc 1 _ (by norm_num) r s (n25_jd_E _), neg_mul]
  · rw [n25_jd_N_inr hc 2 _ (by norm_num) r s (n25_jd_E _)]
  · convert h using 1
    funext m
    rw [n25_jd_W]
    ring

/-! ## Coefficients -/

lemma n25_jd_coeff_term (z e d : ℤ) :
    (((z : ℤ) : K⸨X⸩) * (pp : K⸨X⸩) ^ e).coeff d = if e = d then (z : K) else 0 := by
  have h : ((z : ℤ) : K⸨X⸩) = HahnSeries.C (z : K) := (map_intCast _ z).symm
  rw [h, pp, ← RatFunc.single_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
    mul_one, HahnSeries.coeff_single]
  simp only [eq_comm]

/-- On the cone `5a² − 6b² ≡ 5 − 6c² (mod 120)`, i.e. `≡ 71` for `c = 3` and `≡ −1` for
`c = 1`. -/
lemma n25_jd_mod {c κ : ℤ} (hc : (c = 3 ∧ κ = -71) ∨ (c = 1 ∧ κ = 1)) (p : ℤ × ℤ)
    (h : n25_jCone c p) : (5 * p.1 ^ 2 - 6 * p.2 ^ 2 + κ) % 120 = 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨-, -, ha2, hb2, -, ha3, hbc⟩ := h
  dsimp only at ha2 hb2 ha3 hbc ⊢
  obtain ⟨A, ρ, rfl, h1, h2⟩ : ∃ A ρ : ℤ, a = 12 * A + ρ ∧ 0 ≤ ρ ∧ ρ < 12 :=
    ⟨a / 12, a % 12, by omega, by omega, by omega⟩
  obtain ⟨B, τ, rfl, h3, h4⟩ : ∃ B τ : ℤ, b = 20 * B + τ ∧ 0 ≤ τ ∧ τ < 20 :=
    ⟨b / 20, b % 20, by omega, by omega, by omega⟩
  have e : 5 * (12 * A + ρ) ^ 2 - 6 * (20 * B + τ) ^ 2 + κ =
      120 * (6 * A ^ 2 + A * ρ - 20 * B ^ 2 - 2 * B * τ) + (5 * ρ ^ 2 - 6 * τ ^ 2 + κ) := by ring
  rw [e]
  generalize 6 * A ^ 2 + A * ρ - 20 * B ^ 2 - 2 * B * τ = k
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases ρ <;> interval_cases τ <;> omega

/-- The points of the cone with `(5a² − 6b² + κ)/120 = n` are those of
`n25_jconeSet c (120n − κ)`. -/
lemma n25_jd_cone_iff {c κ : ℤ} (hc : (c = 3 ∧ κ = -71) ∨ (c = 1 ∧ κ = 1)) (n : ℕ) (p : ℤ × ℤ) :
    p ∈ n25_jconeSet c (120 * n - κ) ↔
      n25_jCone c p ∧ (5 * p.1 ^ 2 - 6 * p.2 ^ 2 + κ) / 120 = n := by
  constructor
  · intro hp
    rw [n25_jconeSet, mem_filter] at hp
    obtain ⟨-, h5, hC⟩ := hp
    refine ⟨hC, ?_⟩
    rw [h5, show (120 : ℤ) * n - κ + κ = 120 * n by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  · rintro ⟨hC, he⟩
    have hmod := n25_jd_mod hc p hC
    have e : 5 * p.1 ^ 2 - 6 * p.2 ^ 2 = 120 * n - κ := by omega
    obtain ⟨ha, hb, -, -, hab, -, -⟩ := id hC
    have h1 : 36 * p.2 ^ 2 < 25 * p.1 ^ 2 := by nlinarith
    have h2 : p.1 ≤ p.1 ^ 2 := by nlinarith
    rw [n25_jconeSet, mem_filter, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨⟨ha, by linarith⟩, hb, by linarith⟩, e, hC⟩

/-- The coefficient of `qⁿ` of the cone sum is `n25_jcone c (120n − κ)`. -/
lemma n25_jd_coeff {c κ : ℤ} (hc : (c = 3 ∧ κ = -71) ∨ (c = 1 ∧ κ = 1)) (n : ℕ) {L : K⸨X⸩}
    (h : HasSum (n25_jN (K := K) c κ) L) :
    L.coeff n = ((n25_jcone c (120 * n - κ) : ℤ) : K) := by
  rw [n25_a_coeff_hasSum h n (n25_jconeSet c (120 * n - κ)) fun p hp ↦ ?_, n25_jcone,
    Int.cast_sum]
  · refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hC, he⟩ := (n25_jd_cone_iff hc n p).1 hp
    rw [n25_jN, ite_eq_left hC, n25_jd_coeff_term, ite_eq_left he]
  · rw [n25_jN]
    split_ifs with hC
    · rw [n25_jd_coeff_term, ite_eq_right fun he ↦ hp ((n25_jd_cone_iff hc n p).2 ⟨hC, he⟩)]
    · exact HahnSeries.coeff_zero

/-- The coefficient of `qⁿ` of `−Σ (−3/a)χ₂₀(b)q^{(5a²−6b²−71)/120}` (cone with
`b ≡ ±3 (mod 10)`) is `−n25_jcone 3 (120n + 71)`. -/
theorem n25_j_coeff_F1 {L : K⸨X⸩} (h : HasSum (fun p : ℤ × ℤ ↦ -n25_jN (K := K) 3 (-71) p) L)
    (n : ℕ) : L.coeff n = ((-n25_jcone 3 (120 * n + 71) : ℤ) : K) := by
  have h1 : HasSum (n25_jN (K := K) 3 (-71)) (-L) := by
    convert h.neg using 1
    funext p
    rw [neg_neg]
  have h2 := n25_jd_coeff (Or.inl ⟨rfl, rfl⟩) n h1
  rw [HahnSeries.coeff_neg, sub_neg_eq_add] at h2
  rw [Int.cast_neg, ← h2, neg_neg]

/-- The coefficient of `qⁿ` of `Σ (−3/a)χ₂₀(b)q^{(5a²−6b²+1)/120}` (cone with
`b ≡ ±1 (mod 10)`) is `n25_jcone 1 (120n − 1)` (`0` for `n = 0`). -/
theorem n25_j_coeff_F0 {L : K⸨X⸩} (h : HasSum (n25_jN (K := K) 1 1) L) (n : ℕ) :
    L.coeff n = ((n25_jcone 1 (120 * n - 1) : ℤ) : K) :=
  n25_jd_coeff (Or.inr ⟨rfl, rfl⟩) n h

/-- `(θ₄F₁)[n] = −n25_jcone 3 (120n + 71)` for the integer coefficient sequences, given the cone
sum of `θ₄F₁` in `ℚ⸨X⸩`. -/
theorem n25_j_conv_F1
    (h : HasSum (fun p : ℤ × ℤ ↦ -n25_jN (K := ℚ) 3 (-71) p) (theta4 * n25_jF1)) (n : ℕ) :
    n25_conv n25_θ4c n25_jcF1 n = -n25_jcone 3 (120 * n + 71) := by
  have h1 := n25_j_coeff_F1 h n
  rw [n25_j_F1_bridge, n25_a_coeff_conv] at h1
  exact Int.cast_injective h1

/-- `(θ₄(F₀ − 1))[n] = n25_jcone 1 (120n − 1)` for the integer coefficient sequences, given the
cone sum of `θ₄(F₀ − 1)` in `ℚ⸨X⸩`. -/
theorem n25_j_conv_F0 (h : HasSum (n25_jN (K := ℚ) 1 1) (theta4 * n25_jF0)) (n : ℕ) :
    n25_conv n25_θ4c n25_jcF0 n = n25_jcone 1 (120 * n - 1) := by
  have h1 := n25_j_coeff_F0 h n
  rw [n25_j_F0_bridge, n25_a_coeff_conv] at h1
  exact Int.cast_injective h1

end MockTheta.N25
