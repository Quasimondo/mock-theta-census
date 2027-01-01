module

public import MockTheta.Bailey13Series
public import MockTheta.Characters
public import MockTheta.Corollary23
public import MockTheta.K145T142
import Mathlib.Tactic

/-!
# v145 Theorem 142 (b), (c) and Corollary 22 (a)

The characters of `M(4, 7)` and of `M(3, 5)`.

`N(ρ, σ) = Σ_n [Q^{n(28n+7ρ−4σ)} − Q^{(4n+ρ)(7n+σ)}]` (`N^{(3)}`). The theta formulas of Theorems
127 (iii) and 129 (iv) are split by the index mod 4 (resp. mod 2) into the two sums of `N`.
Corollary 22 (a) is Theorem 118 of v107 (Rogers' identities as theta series) with the two sums
reindexed.
-/

open Finset Filter Function WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.Bailey13

open MockTheta.V73 MockTheta.V152 MockTheta.Theorem31

variable {K : Type*} [Field K]

/-- The summand of `N^{(3)}(ρ, σ)` in the base `q`. -/
noncomputable def kf_Nt (q : K⸨X⸩) (ρ σ : ℤ) (n : ℤ) : K⸨X⸩ :=
  q ^ (n * (28 * n + 7 * ρ - 4 * σ)) - q ^ ((4 * n + ρ) * (7 * n + σ))

/-- `N^{(3)}(ρ, σ) = Σ_n [q^{n(28n+7ρ−4σ)} − q^{(4n+ρ)(7n+σ)}]`. -/
noncomputable def kf_N (q : K⸨X⸩) (ρ σ : ℤ) : K⸨X⸩ := ∑' n : ℤ, kf_Nt q ρ σ n

lemma kf_split2 {f : ℤ → K⸨X⸩} (hf : Summable f) :
    HasSum f (∑' m, f (2 * m) + ∑' m, f (2 * m + 1)) :=
  bp_int_split (hf.comp_injective (fun x y (h : 2 * x = 2 * y) ↦ by omega)).hasSum
    (hf.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)).hasSum

lemma kf_split4 {f : ℤ → K⸨X⸩} (hf : Summable f) :
    HasSum f (∑' m, f (4 * m) + ∑' m, f (4 * m + 2) + (∑' m, f (4 * m + 1) +
      ∑' m, f (4 * m + 3))) := by
  have he := kf_split2 (f := fun m ↦ f (2 * m))
    (hf.comp_injective (fun x y (h : 2 * x = 2 * y) ↦ by omega))
  have ho := kf_split2 (f := fun m ↦ f (2 * m + 1))
    (hf.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega))
  simp only [show ∀ m : ℤ, 2 * (2 * m) = 4 * m from fun m ↦ by ring,
    show ∀ m : ℤ, 2 * (2 * m + 1) = 4 * m + 2 from fun m ↦ by ring,
    show ∀ m : ℤ, 4 * m + 2 + 1 = 4 * m + 3 from fun m ↦ by ring] at he ho
  exact bp_int_split he ho

lemma kf_inj (M i : ℤ) (hM : M ≠ 0) : Injective (fun m : ℤ ↦ M * m + i) := fun _ _ h ↦
  mul_left_cancel₀ hM (add_right_cancel h)

lemma kf_pair {f : ℤ → K⸨X⸩} (hf : Summable f) (M : ℤ) (hM : M ≠ 0) (i j : ℤ) (σ τ : ℤ ≃ ℤ)
    (F : ℤ → K⸨X⸩) (hF : ∀ n, F n = f (M * σ n + i) + f (M * τ n + j)) :
    HasSum F (∑' m, f (M * m + i) + ∑' m, f (M * m + j)) := by
  have h1 := (σ.hasSum_iff.2 (hf.comp_injective (kf_inj M i hM)).hasSum)
  have h2 := (τ.hasSum_iff.2 (hf.comp_injective (kf_inj M j hM)).hasSum)
  exact (h1.add h2).congr_fun fun n ↦ by rw [hF n]; rfl

/-- `n ↦ −n − 1`. -/
def kf_refl : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)

lemma kf_refl_apply (n : ℤ) : kf_refl n = -n - 1 := rfl

lemma kf_sq_zpow (x : K⸨X⸩) (z : ℤ) : (x ^ 2) ^ z = x ^ (2 * z) := by
  rw [zpow_mul, zpow_two, sq]

lemma kf_term (b i m e : ℤ) (he : 7 * (4 * m + i) ^ 2 + b * (4 * m + i) = 2 * e) :
    bp_s (4 * m + i) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * m + i) = bp_s i * pp ^ e := by
  rw [show 4 * m + i = 2 * (2 * m) + i by ring, bp_s_eval, bp_P,
    show (7 * (2 * (2 * m) + i) ^ 2 + b * (2 * (2 * m) + i) + 0) = 2 * e by rw [← he]; ring,
    Int.mul_ediv_cancel_left _ two_ne_zero, Even.neg_one_zpow ⟨m, by ring⟩, one_mul]

/-- One family of `N`: `pp^k·(q^{E₁} − q^{E₂}) = f(4m₁ + i) + f(4m₂ + j)`, `q = pp²`, with
`f = s·P(7, b, 0)`, the first piece with sign `+`, the second with `−`. -/
lemma kf_fam (b i j m1 m2 k E1 E2 : ℤ)
    (h1 : 7 * (4 * m1 + i) ^ 2 + b * (4 * m1 + i) = 2 * (k + 2 * E1))
    (h2 : 7 * (4 * m2 + j) ^ 2 + b * (4 * m2 + j) = 2 * (k + 2 * E2))
    (hi : (bp_s i : K⸨X⸩) = 1) (hj : (bp_s j : K⸨X⸩) = -1) :
    (pp : K⸨X⸩) ^ k * (((pp : K⸨X⸩) ^ 2) ^ E1 - ((pp : K⸨X⸩) ^ 2) ^ E2) =
      bp_s (4 * m1 + i) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * m1 + i) +
      bp_s (4 * m2 + j) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * m2 + j) := by
  rw [kf_term b i m1 _ h1, kf_term b j m2 _ h2, kf_sq_zpow, kf_sq_zpow, mul_sub,
    ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, hi, hj]
  ring

lemma kf_negone (m i : ℤ) : ((-1 : K⸨X⸩) ^ (2 * m + i)) = (-1) ^ i := by
  rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
  simp

/-- The theta family of Theorem 129: `q^{E₁} − q^{E₂} = g(2m₁) + g(2m₂ + 1)` with
`g(j) = (−1)ʲq^{7j²+aj}`, `q = pp`. -/
lemma kf_famθ (a m1 m2 E1 E2 : ℤ) (h1 : 7 * (2 * m1 + 0) ^ 2 + a * (2 * m1 + 0) = E1)
    (h2 : 7 * (2 * m2 + 1) ^ 2 + a * (2 * m2 + 1) = E2) :
    (pp : K⸨X⸩) ^ (0 : ℤ) * ((pp : K⸨X⸩) ^ E1 - (pp : K⸨X⸩) ^ E2) =
      (-1 : K⸨X⸩) ^ (2 * m1 + 0) * (pp : K⸨X⸩) ^ (7 * (2 * m1 + 0) ^ 2 + a * (2 * m1 + 0)) +
      (-1 : K⸨X⸩) ^ (2 * m2 + 1) * (pp : K⸨X⸩) ^ (7 * (2 * m2 + 1) ^ 2 + a * (2 * m2 + 1)) := by
  rw [kf_negone, kf_negone, h1, h2]
  simp
  ring

/-- `c·N(ρ, σ)` from a pairing of two residue classes of a summable family. -/
lemma kf_N_eq {f : ℤ → K⸨X⸩} (hf : Summable f) (M : ℤ) (hM : M ≠ 0) (q : K⸨X⸩) (ρ σ' k : ℤ)
    (i j : ℤ) (e1 e2 : ℤ ≃ ℤ)
    (h : ∀ n, (pp : K⸨X⸩) ^ k * kf_Nt q ρ σ' n = f (M * e1 n + i) + f (M * e2 n + j)) :
    (pp : K⸨X⸩) ^ k * kf_N q ρ σ' = ∑' m, f (M * m + i) + ∑' m, f (M * m + j) := by
  have H := kf_pair hf M hM i j e1 e2 _ h
  have hc : (pp : K⸨X⸩) ^ k ≠ 0 := zpow_ne_zero _ pp_ne_zero
  have H' := H.mul_left ((pp : K⸨X⸩) ^ k)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at H'
  rw [kf_N, H'.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- The splitting for `Z_ℓ`: the classes `0, 3` and `1, 2` mod 4 of `Σ_t s_t r^{(7t²+bt)/2}`. -/
lemma kf_Zcase (b k1 ρ1 σ1 k2 ρ2 σ2 : ℤ) (e1 e2 e3 e4 : ℤ ≃ ℤ)
    (h1 : ∀ n, (pp : K⸨X⸩) ^ k1 * kf_Nt ((pp : K⸨X⸩) ^ 2) ρ1 σ1 n =
      bp_s (4 * e1 n + 0) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * e1 n + 0) +
      bp_s (4 * e2 n + 3) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * e2 n + 3))
    (h2 : ∀ n, (pp : K⸨X⸩) ^ k2 * kf_Nt ((pp : K⸨X⸩) ^ 2) ρ2 σ2 n =
      bp_s (4 * e3 n + 1) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * e3 n + 1) +
      bp_s (4 * e4 n + 2) * bp_P (pp : K⸨X⸩) 7 b 0 (4 * e4 n + 2)) :
    ∑' t : ℤ, bp_s t * bp_P (pp : K⸨X⸩) 7 b 0 t =
      (pp : K⸨X⸩) ^ k1 * kf_N ((pp : K⸨X⸩) ^ 2) ρ1 σ1 +
      (pp : K⸨X⸩) ^ k2 * kf_N ((pp : K⸨X⸩) ^ 2) ρ2 σ2 := by
  have hf := (bp_hasSum_θ (K := K) 7 b 0 (by norm_num)).summable
  rw [(kf_split4 hf).tsum_eq, kf_N_eq hf 4 (by norm_num) _ _ _ _ 0 3 e1 e2 h1,
    kf_N_eq hf 4 (by norm_num) _ _ _ _ 1 2 e3 e4 h2]
  simp only [add_zero]
  ring

/-- The splitting for `ζ_ℓ`: the classes `0, 1` mod 2 of `Θ_a = Σ_j (−1)ʲq^{7j²+aj}`. -/
lemma kf_ζcase (a ρ σ' : ℤ) (e1 e2 : ℤ ≃ ℤ)
    (h : ∀ n, (pp : K⸨X⸩) ^ (0 : ℤ) * kf_Nt (pp : K⸨X⸩) ρ σ' n =
      (-1 : K⸨X⸩) ^ (2 * e1 n + 0) * (pp : K⸨X⸩) ^ (7 * (2 * e1 n + 0) ^ 2 + a * (2 * e1 n + 0)) +
      (-1 : K⸨X⸩) ^ (2 * e2 n + 1) * (pp : K⸨X⸩) ^ (7 * (2 * e2 n + 1) ^ 2 + a * (2 * e2 n + 1))) :
    bp_Θ a = kf_N (pp : K⸨X⸩) ρ σ' := by
  have hf := (bp_hasSum_Θ (K := K) a).summable
  have e := kf_N_eq hf 2 (by norm_num) _ _ _ _ 0 1 e1 e2 h
  rw [zpow_zero, one_mul] at e
  rw [e, ← (bp_hasSum_Θ (K := K) a).tsum_eq, (kf_split2 hf).tsum_eq]
  simp only [add_zero]

lemma kf_s0 : (bp_s 0 : K⸨X⸩) = 1 := bp_s_num.1
lemma kf_s1 : (bp_s 1 : K⸨X⸩) = 1 := bp_s_num.2.1
lemma kf_s2 : (bp_s 2 : K⸨X⸩) = -1 := bp_s_num.2.2.2.1
lemma kf_s3 : (bp_s 3 : K⸨X⸩) = -1 := bp_s_num.2.2.2.2.1

lemma kf_A : bp_A (K := K) = kf_N ((pp : K⸨X⸩) ^ 2) 1 2 +
    (pp : K⸨X⸩) ^ 3 * kf_N ((pp : K⸨X⸩) ^ 2) 3 2 := by
  have := kf_Zcase (K := K) (-1) 0 1 2 3 3 2 (Equiv.refl ℤ) kf_refl (Equiv.refl ℤ) kf_refl
    (fun n ↦ by rw [kf_Nt]; exact kf_fam (-1) 0 3 n (-n - 1) 0 _ _ (by ring) (by ring) kf_s0 kf_s3)
    (fun n ↦ by rw [kf_Nt]; exact kf_fam (-1) 1 2 n (-n - 1) 3 _ _ (by ring) (by ring) kf_s1 kf_s2)
  rw [bp_A, this, zpow_zero, one_mul, zpow_ofNat]

lemma kf_B : ∑' t : ℤ, bp_s t * bp_P (pp : K⸨X⸩) 7 (-5) 0 t = kf_N ((pp : K⸨X⸩) ^ 2) 3 4 +
    (pp : K⸨X⸩) * kf_N ((pp : K⸨X⸩) ^ 2) 1 4 := by
  have := kf_Zcase (K := K) (-5) 0 3 4 1 1 4 (Equiv.neg ℤ) (Equiv.refl ℤ) (Equiv.neg ℤ)
    (Equiv.refl ℤ)
    (fun n ↦ by rw [kf_Nt]; exact kf_fam (-5) 0 3 (-n) n 0 _ _ (by ring) (by ring) kf_s0 kf_s3)
    (fun n ↦ by rw [kf_Nt]; exact kf_fam (-5) 1 2 (-n) n 1 _ _ (by ring) (by ring) kf_s1 kf_s2)
  rw [this, zpow_zero, one_mul, zpow_one]

lemma kf_C : ∑' t : ℤ, bp_s t * bp_P (pp : K⸨X⸩) 7 3 0 t = kf_N ((pp : K⸨X⸩) ^ 2) 3 6 +
    (pp : K⸨X⸩) ^ 5 * kf_N ((pp : K⸨X⸩) ^ 2) 1 6 := by
  have := kf_Zcase (K := K) 3 0 3 6 5 1 6 (Equiv.neg ℤ) (Equiv.refl ℤ) (Equiv.neg ℤ)
    (Equiv.refl ℤ)
    (fun n ↦ by rw [kf_Nt]; exact kf_fam 3 0 3 (-n) n 0 _ _ (by ring) (by ring) kf_s0 kf_s3)
    (fun n ↦ by rw [kf_Nt]; exact kf_fam 3 1 2 (-n) n 5 _ _ (by ring) (by ring) kf_s1 kf_s2)
  rw [this, zpow_zero, one_mul, zpow_ofNat]

lemma kf_Θ3 : bp_Θ (K := K) 3 = kf_N (pp : K⸨X⸩) 2 2 :=
  kf_ζcase 3 2 2 (Equiv.refl ℤ) kf_refl
    (fun n ↦ by rw [kf_Nt]; exact kf_famθ 3 n (-n - 1) _ _ (by ring) (by ring))

lemma kf_Θ1 : bp_Θ (K := K) 1 = kf_N (pp : K⸨X⸩) 2 4 :=
  kf_ζcase 1 2 4 (Equiv.neg ℤ) (Equiv.refl ℤ)
    (fun n ↦ by rw [kf_Nt]; exact kf_famθ 1 (-n) n _ _ (by ring) (by ring))

lemma kf_Θ5 : bp_Θ (K := K) 5 = kf_N (pp : K⸨X⸩) 2 6 :=
  kf_ζcase 5 2 6 (Equiv.neg ℤ) (Equiv.refl ℤ)
    (fun n ↦ by rw [kf_Nt]; exact kf_famθ 5 (-n) n _ _ (by ring) (by ring))

/-- **Theorem 142 (b)** (v145): the coefficient series of v125 are characters of `M(4, 7)`:
`(Q)∞Z₁ = N(1, 2) + r·Q·N(3, 2)`, `(Q)∞Z₂ = r·N(3, 4) + Q·N(1, 4)`,
`(Q)∞Z₃ = r·N(3, 6) + Q³·N(1, 6)`; `(Q)∞ζ₁ = N(2, 2)`, `(Q)∞ζ₂ = N(2, 4)`, `(Q)∞ζ₃ = Q·N(2, 6)`,
with `N = N^{(3)}`, `N(ρ, σ) = Σ_n [Q^{n(28n+7ρ−4σ)} − Q^{(4n+ρ)(7n+σ)}]` (`kf_N`).

Scope: formal Laurent series `K⸨X⸩` over a field `K`. For `Z_ℓ`, `r = X` and `Q = X²` (`bp_Z₁`,
`bp_Z₂`, `bp_Z₃` of Theorem 127); for `ζ_ℓ`, `Q = X` (`bp_ζ₁`, `bp_ζ₂`, `bp_ζ₃` of Theorem 129;
`ζ_ℓ` has integer powers of `Q` only). The proof is not the text's (Lemma P117 summed over the
finitized characters): it splits the theta series of Theorems 127 (iii) and 129 (iv) by the index
mod 4 (resp. mod 2) into the two sums of `N`, as in Remark 1 of the text.

[formalises: v145 Theorem 142 (b)] -/
theorem theorem142_b :
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₁ =
      kf_N ((pp : K⸨X⸩) ^ 2) 1 2 + pp * pp ^ 2 * kf_N ((pp : K⸨X⸩) ^ 2) 3 2 ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₂ =
      pp * kf_N ((pp : K⸨X⸩) ^ 2) 3 4 + pp ^ 2 * kf_N ((pp : K⸨X⸩) ^ 2) 1 4 ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * bp_Z₃ =
      pp * kf_N ((pp : K⸨X⸩) ^ 2) 3 6 + (pp ^ 2) ^ 3 * kf_N ((pp : K⸨X⸩) ^ 2) 1 6 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₁ = kf_N (pp : K⸨X⸩) 2 2 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₂ = kf_N (pp : K⸨X⸩) 2 4 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * bp_ζ₃ = pp * kf_N (pp : K⸨X⸩) 2 6 := by
  obtain ⟨z1, z2, z3⟩ := theorem127_iii (K := K)
  obtain ⟨c2, -, c3, -, c1, -⟩ := theorem129_iv (K := K)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z1, kf_A]; ring
  · rw [z2, bp_Bθ, kf_B]; ring
  · rw [z3, bp_C, kf_C]; ring
  · rw [c1, kf_Θ3]
  · rw [c2, kf_Θ1]
  · rw [c3, kf_Θ5]

end MockTheta.Bailey13

namespace MockTheta.V104

open MockTheta.V73 MockTheta.V152 MockTheta.Theorem31 MockTheta.Bailey13

variable {K : Type*} [Field K]

/-- `N^{(2)}(ρ, σ) = Σ_n [q^{n(15n+5ρ−3σ)} − q^{(3n+ρ)(5n+σ)}]` in the base `q = pp`. -/
noncomputable def kf_N2 (ρ σ : ℤ) : K⸨X⸩ :=
  ∑' n : ℤ, ((pp : K⸨X⸩) ^ (n * (15 * n + 5 * ρ - 3 * σ)) -
    (pp : K⸨X⸩) ^ ((3 * n + ρ) * (5 * n + σ)))

lemma kf_summ {a b c : ℤ} (ha : 0 < a) :
    Summable (fun n : ℤ ↦ (pp : K⸨X⸩) ^ (a * n ^ 2 + b * n + c)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set R : ℤ := 2 * D + b ^ 2 - 2 * c + 1
  have hfin : {n : ℤ | a * n ^ 2 + b * n + c < D}.Finite := by
    refine (Set.finite_Icc (-R) R).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq] at hn
    have h0 : n ^ 2 ≤ a * n ^ 2 := le_mul_of_one_le_left (sq_nonneg n) ha
    have h2 : n ^ 2 < R := by nlinarith [sq_nonneg (n + b)]
    simp only [Set.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (n + 1), sq_nonneg (n - 1)]
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_lt] at hn
  rw [bp_v_zpow, exp_le_exp]
  omega

lemma kf_reidx (F1 F2 G1 G2 : ℤ → ℤ) (e1 e2 : ℤ ≃ ℤ)
    (hs1 : Summable (fun n ↦ (pp : K⸨X⸩) ^ G1 n)) (hs2 : Summable (fun n ↦ (pp : K⸨X⸩) ^ G2 n))
    (h1 : ∀ n, F1 n = G1 (e1 n)) (h2 : ∀ n, F2 n = G2 (e2 n)) :
    ∑' n, ((pp : K⸨X⸩) ^ F1 n - (pp : K⸨X⸩) ^ F2 n) =
      ∑' n, ((pp : K⸨X⸩) ^ G1 n - (pp : K⸨X⸩) ^ G2 n) := by
  have f1 : (fun n ↦ (pp : K⸨X⸩) ^ F1 n) = (fun n ↦ (pp : K⸨X⸩) ^ G1 n) ∘ e1 :=
    funext fun n ↦ by simp [h1 n]
  have f2 : (fun n ↦ (pp : K⸨X⸩) ^ F2 n) = (fun n ↦ (pp : K⸨X⸩) ^ G2 n) ∘ e2 :=
    funext fun n ↦ by simp [h2 n]
  have t1 : Summable (fun n ↦ (pp : K⸨X⸩) ^ F1 n) := f1 ▸ e1.summable_iff.2 hs1
  have t2 : Summable (fun n ↦ (pp : K⸨X⸩) ^ F2 n) := f2 ▸ e2.summable_iff.2 hs2
  rw [t1.tsum_sub t2, hs1.tsum_sub hs2, f1, f2]
  exact congrArg₂ _ (e1.tsum_eq (fun n ↦ (pp : K⸨X⸩) ^ G1 n))
    (e2.tsum_eq (fun n ↦ (pp : K⸨X⸩) ^ G2 n))

lemma kf_T2 : Tser (K := K) 2 = kf_N2 1 2 := by
  rw [Tser, kf_N2]
  exact kf_reidx (fun n ↦ 15 * n ^ 2 + (5 - 3 * 2) * n)
    (fun n ↦ 15 * n ^ 2 + (5 + 3 * 2) * n + 2)
    (fun n ↦ n * (15 * n + 5 * 1 - 3 * 2)) (fun n ↦ (3 * n + 1) * (5 * n + 2))
    (Equiv.refl ℤ) (Equiv.refl ℤ)
    ((kf_summ (a := 15) (b := -1) (c := 0) (by norm_num)).congr fun n ↦ by ring_nf)
    ((kf_summ (a := 15) (b := 11) (c := 2) (by norm_num)).congr fun n ↦ by ring_nf)
    (fun n ↦ by simp; ring) (fun n ↦ by simp; ring)

lemma kf_T3 : Tser (K := K) 3 = kf_N2 2 2 := by
  rw [Tser, kf_N2]
  exact kf_reidx (fun n ↦ 15 * n ^ 2 + (5 - 3 * 3) * n)
    (fun n ↦ 15 * n ^ 2 + (5 + 3 * 3) * n + 3)
    (fun n ↦ n * (15 * n + 5 * 2 - 3 * 2)) (fun n ↦ (3 * n + 2) * (5 * n + 2))
    (Equiv.neg ℤ) kf_refl
    ((kf_summ (a := 15) (b := 4) (c := 0) (by norm_num)).congr fun n ↦ by ring_nf)
    ((kf_summ (a := 15) (b := 16) (c := 4) (by norm_num)).congr fun n ↦ by ring_nf)
    (fun n ↦ by simp; ring) (fun n ↦ by simp [kf_refl_apply]; ring)

lemma kf_T1 : Tser (K := K) 1 = kf_N2 2 4 := by
  rw [Tser, kf_N2]
  exact kf_reidx (fun n ↦ 15 * n ^ 2 + (5 - 3 * 1) * n)
    (fun n ↦ 15 * n ^ 2 + (5 + 3 * 1) * n + 1)
    (fun n ↦ n * (15 * n + 5 * 2 - 3 * 4)) (fun n ↦ (3 * n + 2) * (5 * n + 4))
    (Equiv.neg ℤ) kf_refl
    ((kf_summ (a := 15) (b := -2) (c := 0) (by norm_num)).congr fun n ↦ by ring_nf)
    ((kf_summ (a := 15) (b := 22) (c := 8) (by norm_num)).congr fun n ↦ by ring_nf)
    (fun n ↦ by simp; ring) (fun n ↦ by simp [kf_refl_apply]; ring)

lemma kf_T4 : Tser (K := K) 4 = kf_N2 1 4 := by
  rw [Tser, kf_N2]
  exact kf_reidx (fun n ↦ 15 * n ^ 2 + (5 - 3 * 4) * n)
    (fun n ↦ 15 * n ^ 2 + (5 + 3 * 4) * n + 4)
    (fun n ↦ n * (15 * n + 5 * 1 - 3 * 4)) (fun n ↦ (3 * n + 1) * (5 * n + 4))
    (Equiv.refl ℤ) (Equiv.refl ℤ)
    ((kf_summ (a := 15) (b := -7) (c := 0) (by norm_num)).congr fun n ↦ by ring_nf)
    ((kf_summ (a := 15) (b := 17) (c := 4) (by norm_num)).congr fun n ↦ by ring_nf)
    (fun n ↦ by simp; ring) (fun n ↦ by simp; ring)

/-- **Corollary 22 (a)** (v145): `(Q)∞·(z₀₀, z₀₁, z₁₀, z₁₁) = N(1, 2), N(2, 2), N(2, 4), N(1, 4)`
with `N = N^{(2)}`, `N(ρ, σ) = Σ_n [Q^{n(15n+5ρ−3σ)} − Q^{(3n+ρ)(5n+σ)}]` (`kf_N2`), the
numerators of the characters of `M(3, 5)`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `Q = X`; Rogers' series `zR a b` of
Theorem 118 of v107. The proof is not the text's (Lemma P116 (e) and Lemma P117): it is Theorem 118
(Rogers' identities as theta series, through Cauchy's summation) with the two sums of each `T_a`
reindexed by `n ↦ −n` or `n ↦ −n − 1`.

[formalises: v145 Corollary 22 (a)] -/
theorem corollary22_a :
    (pp; pp)_∞ * zR (K := K) 0 0 = kf_N2 1 2 ∧ (pp; pp)_∞ * zR (K := K) 0 1 = kf_N2 2 2 ∧
      (pp; pp)_∞ * zR (K := K) 1 0 = kf_N2 2 4 ∧ (pp; pp)_∞ * zR (K := K) 1 1 = kf_N2 1 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem118 (K := K)
  exact ⟨h1.trans kf_T2, h2.trans kf_T3, h3.trans kf_T1, h4.trans kf_T4⟩

end MockTheta.V104

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.Theorem31

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- **Theorem 142 (c)** (v145): for `k = 3` the rules collapse, `R_{3,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ` and
`R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ` (Corollaries 20 and 21 for `k = 3`).

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`, `1 ≤ ℓ ≤ 3`; `R_{3,ℓ}` is `ruleB 1 ℓ 1`,
`R^{(3)}_{3,ℓ}` is `R3 1 ℓ`. The proof is not the text's (Theorem 125 with (b)): it is the case
`k = 3` of Corollary 23 (a) of v146 (`corollary23_a_whole`, through Theorem 143 for every `k`).

[formalises: v145 Theorem 142 (c, the collapse)] -/
theorem theorem142_c (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 3) :
    ruleB 1 ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * frakN 3 1 ρ ∧
    R3 1 ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * frakM3 3 0 ρ := by
  obtain ⟨⟨h, -⟩, h3, -⟩ := corollary23_a_whole h2 1 ℓ hℓ1 hℓ
  exact ⟨h, h3⟩

/-- **Theorem 142** (v145), whole: (a) the finitized characters of `M(3, 4)` are finite products
(`theorem142_a`); (b) `(Q)∞Z_ℓ` and `(Q)∞ζ_ℓ` are characters of `M(4, 7)` (`theorem142_b`);
(c) the collapse `R_{3,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ`, `R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ`
(`theorem142_c`).

Scope: as the parts: (a) over any field with `Q = t²`, `t ≠ 0`; (b) in `K⸨X⸩` over any field,
`r = X`, `Q = X²` for `Z_ℓ` and `Q = X` for `ζ_ℓ`; (c) in `K((s))`, `Q = s²`, `2 ≠ 0` in `K`,
through Theorem 143 of v146 rather than Theorem 125.

[formalises: v145 Theorem 142 (a, b, and the collapse in c)] -/
theorem theorem142 (h2 : (2 : K) ≠ 0) :
    (∀ {F : Type*} [Field F] (t : F), t ≠ 0 → ∀ i : ℕ,
      XX (t ^ 2) 3 (2 * i) 1 1 + t * XX (t ^ 2) 3 (2 * i) 1 3 = (-t; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i + 1) 1 2 = (-t ^ 2; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i) 2 2 = (-t ^ 2; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i + 1) 2 3 + t * XX (t ^ 2) 3 (2 * i + 1) 2 1 = (-t; t ^ 2)_(i + 1) ∧
      (t ^ 2) ^ (-(i : ℤ)) * XX (t ^ 2) 3 (2 * i) 3 3 +
        t * (t ^ 2) ^ (1 - (i : ℤ)) * XX (t ^ 2) 3 (2 * i) 3 1 = (-t; t ^ 2)_i ∧
      XX (t ^ 2) 3 (2 * i + 1) 3 2 = (t ^ 2) ^ i * (-t ^ 2; t ^ 2)_i) ∧
    (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * Bailey13.bp_Z₁ =
      Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 1 2 + pp * pp ^ 2 * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 3 2 ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * Bailey13.bp_Z₂ =
      pp * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 3 4 + pp ^ 2 * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 1 4 ∧
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * Bailey13.bp_Z₃ =
      pp * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 3 6 +
        (pp ^ 2) ^ 3 * Bailey13.kf_N ((pp : K⸨X⸩) ^ 2) 1 6 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * Bailey13.bp_ζ₁ = Bailey13.kf_N (pp : K⸨X⸩) 2 2 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * Bailey13.bp_ζ₂ = Bailey13.kf_N (pp : K⸨X⸩) 2 4 ∧
    ((pp : K⸨X⸩); (pp : K⸨X⸩))_∞ * Bailey13.bp_ζ₃ = pp * Bailey13.kf_N (pp : K⸨X⸩) 2 6) ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 3 →
      ruleB 1 ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * frakN 3 1 ρ ∧
      R3 1 ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) 3, 𝓛 (Cm 3 ℓ ρ) * frakM3 3 0 ρ :=
  ⟨fun t ht i ↦ theorem142_a t ht i, Bailey13.theorem142_b,
    fun ℓ h1 h3 ↦ theorem142_c h2 ℓ h1 h3⟩

end MockTheta.V152
