module

public import MockTheta.K143Spec
public import MockTheta.LemmaP137
public import MockTheta.K143T140
public import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
import Mathlib.Tactic

/-!
# `det C = Q^{k(k−1)/4}` (v143 Corollary 20) from the Macdonald identity of type `Cₙ`

`kf_spec_RS` at `xᵢ = s^{2i}`, `p = s^{4k+2}` (so `Q = s²`, `xᵢ = Q^i`, `p = Q^{2k+1}`): the
entries become `Q^{−ℓρ}N^{(k)}(ρ, 2ℓ)` by the triple product, the product side becomes
`±Q^{−Σℓ²}(Q)∞^k`, and so `det(Q^{−ℓρ}N^{(k)}(ρ, 2ℓ)) = Q^{−Σℓ²}(Q)∞^k`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KSpec

open MockTheta.RS QSeries.Macdonald

variable {K : Type*} [Field K]

lemma kf_two_choose (t : ℕ) : 2 * ((t.choose 2 : ℕ) : ℤ) = t * ((t : ℤ) - 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

/-- The triple product in `K((s))`: `(π^N; π^N)∞ θ(−s^e π^c; π^N) = Σₙ s^{en + 2Mcn + MNn(n−1)}`,
`π = s^{2M}`. -/
lemma kf_jtp {m M N c : ℕ} (hm : m = 2 * M) (hM : 0 < M) (hN : 0 < N) (hc : c ≤ N) (e : ℤ) :
    HasSum (fun n : ℤ ↦ (sp (e * n + 2 * M * c * n + M * N * (n * (n - 1))) : K⸨X⸩))
      ((sp m ^ N; (sp m : K⸨X⸩) ^ N)_∞ * thL m N c (-1 * sp e)) := by
  have hq := kf_isTopNil_pi (K := K) (m := m) (by omega) hN
  have hx : (-1 * sp e : K⸨X⸩) ≠ 0 := by simp
  have hab : ((-1 * sp e) * sp m ^ c) * ((-1 * sp e)⁻¹ * sp m ^ (N - c)) = (sp m : K⸨X⸩) ^ N := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hx, one_mul, ← pow_add, Nat.add_sub_cancel' hc]
  have h := jacobi_triple_product_hasSum' hq hab
  convert h using 1
  swap
  · rw [thL, ← mul_assoc]
  funext n
  have ha : -((-1 * sp e) * sp m ^ c) = (sp (e + m * c) : K⸨X⸩) := by
    rw [sp_pow, ← sp_mul]; ring
  have hb : -((-1 * sp e)⁻¹ * sp m ^ (N - c)) = (sp (-e + m * (N - c : ℕ)) : K⸨X⸩) := by
    rw [mul_inv, inv_neg, inv_one, sp_inv, sp_pow, ← sp_mul]; ring
  rw [ha, hb]
  subst hm
  rcases n with t | t
  · simp only [Int.ofNat_eq_natCast, abPow_nat, Int.natAbs_natCast, sp_pow, sp_mul]
    congr 1
    have := kf_two_choose t
    push_cast; linear_combination (-(M * N) : ℤ) * this
  · simp only [abPow, Int.natAbs_negSucc, sp_pow, sp_mul]
    rw [Int.negSucc_eq, Nat.succ_eq_add_one]
    congr 1
    have := kf_two_choose (t + 1)
    push_cast [Nat.cast_sub hc] at this ⊢; linear_combination (-(M * N) : ℤ) * this

/-- `K⟦s⟧ → K((s))` is continuous (coefficientwise-discrete topology to the valuation topology). -/
lemma kf_continuous_coe : Continuous (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ → K⸨X⸩) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have h : Tendsto (fun f : K⟦X⟧ ↦ f) (𝓝 a) (𝓝 a) := tendsto_id
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [(Filter.eventually_all_finset (range D.toNat)).2 fun m _ ↦ h m] with s hs
  rw [← map_sub]
  have hv := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (s - a)
    (d := D.toNat)).2 fun m hm ↦ by rw [map_sub, hs m (mem_range.2 hm), sub_self]
  refine hv.trans (WithZero.exp_le_exp.2 ?_)
  omega

lemma kf_coe_X_pow (t : ℕ) : HahnSeries.ofPowerSeries ℤ K ((X : K⟦X⟧) ^ t) = sp t :=
  HahnSeries.ofPowerSeries_X_pow t

lemma kf_coe_Qinf : HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) = (sp 2; (sp 2 : K⸨X⸩))_∞ := by
  rw [Qinf, map_qPochhammerInf (HahnSeries.ofPowerSeries ℤ K) kf_continuous_coe _
    (isTopNil_X2 (K := K)), kf_coe_X_pow]
  rfl

/-- `N^{(k)}(ρ, 2ℓ) = Σₙ (s^{2e₁} − s^{2e₂})` in `K((s))`. -/
lemma kf_hasSum_Nk (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (fun n : ℤ ↦ (sp (2 * e1 k ρ (2 * ℓ) n) - sp (2 * e2 k ρ (2 * ℓ) n) : K⸨X⸩))
      (HahnSeries.ofPowerSeries ℤ K (Nk k ρ (2 * ℓ))) := by
  rw [Nk_eq k ℓ hℓ1 hℓ ρ hρ1 hρ]
  convert hasSum_coe ((hasSum_N1 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ).sub
    (hasSum_N2 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ)) using 1
  funext n
  have h1 := (abs_nonneg n).trans (e1_ge k ρ ℓ n hρ1 hρ (by omega) (by omega))
  have h2 := (abs_nonneg n).trans (e2_ge k ρ ℓ n hρ1 hρ (by omega) (by omega))
  rw [map_sub, kf_coe_X_pow, kf_coe_X_pow]
  push_cast [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  rfl

/-- The entries: `(p^N; p^N)∞ T_{ℓ, k+1−ρ} = Q^{−ℓρ} N^{(k)}(ρ, 2ℓ)` with `Q = s²`. -/
lemma kf_entry (n : ℕ) (i j : Fin n) :
    (sp (4 * n + 2) ^ NN n; (sp (4 * n + 2) : K⸨X⸩) ^ NN n)_∞ * TL n i j =
      sp (-2 * ((i : ℤ) + 1) * ((n : ℤ) - j)) *
        HahnSeries.ofPowerSeries ℤ K (Nk n ((n : ℤ) - j) (2 * (((i : ℕ) + 1 : ℕ) : ℤ))) := by
  have hi := i.isLt; have hj := j.isLt
  have hm : 4 * n + 2 = 2 * (2 * n + 1) := by ring
  have hN : 0 < NN n := by simp [NN]
  have hc : (j : ℕ) + 1 ≤ NN n := by simp only [NN]; omega
  have h1 := kf_jtp (K := K) hm (by omega) hN hc (2 * ((i : ℤ) + 1) * (NN n : ℤ))
  have h2 := kf_jtp (K := K) hm (by omega) hN hc (2 * ((i : ℤ) + 1) * (-(NN n : ℤ)))
  have hT := (kf_hasSum_Nk (K := K) n ((i : ℕ) + 1) (by omega) (by omega) ((n : ℤ) - j)
    (by omega) (by omega)).mul_left (sp (-2 * ((i : ℤ) + 1) * ((n : ℤ) - j)))
  have hT' := (Equiv.neg ℤ).hasSum_iff.2 hT
  have hL := (h1.mul_left (sp (2 * ((i : ℤ) + 1) * ((j : ℤ) + 1 - n - 1)))).sub
    (h2.mul_left (sp (2 * ((i : ℤ) + 1) * ((n : ℤ) + 1 - ((j : ℤ) + 1)))))
  have e : (sp (4 * n + 2) ^ NN n; (sp (4 * n + 2) : K⸨X⸩) ^ NN n)_∞ * TL n i j =
      sp (2 * ((i : ℤ) + 1) * ((j : ℤ) + 1 - n - 1)) *
        ((sp ((4 * n + 2 : ℕ) : ℤ) ^ NN n; (sp ((4 * n + 2 : ℕ) : ℤ) : K⸨X⸩) ^ NN n)_∞ *
          thL (4 * n + 2) (NN n) ((j : ℕ) + 1) (-1 * sp (2 * ((i : ℤ) + 1) * (NN n : ℤ)))) -
      sp (2 * ((i : ℤ) + 1) * ((n : ℤ) + 1 - ((j : ℤ) + 1))) *
        ((sp ((4 * n + 2 : ℕ) : ℤ) ^ NN n; (sp ((4 * n + 2 : ℕ) : ℤ) : K⸨X⸩) ^ NN n)_∞ *
          thL (4 * n + 2) (NN n) ((j : ℕ) + 1) (-1 * sp (2 * ((i : ℤ) + 1) * (-(NN n : ℤ))))) := by
    rw [TL]; push_cast; ring
  rw [e]
  refine hL.unique (hT'.congr_fun fun t ↦ ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, mul_sub, sp_mul]
  congr 2 <;> simp only [e1, e2, NN] <;> push_cast <;> ring

/-! ### The product side: counting theta classes -/

section Count

variable {M : Type*} [CommMonoid M]

/-- `F(t) = f(1) f(2) ⋯ f(t)`. -/
def kf_F (f : ℤ → M) (t : ℕ) : M := ∏ a ∈ range t, f ((a : ℤ) + 1)

/-- `f(j) f(2j) ∏_{i<j} f(j+i) f(j−i) = f(1) ⋯ f(2j)`, `j = k + 1`. -/
lemma kf_row (f : ℤ → M) (k : ℕ) :
    f ((k : ℤ) + 1) * f (2 * ((k : ℤ) + 1)) *
        ∏ i ∈ range k, (f (((k : ℤ) + 1) + ((i : ℤ) + 1)) * f (((k : ℤ) + 1) - ((i : ℤ) + 1))) =
      kf_F f (2 * k + 2) := by
  rw [kf_F, show 2 * k + 2 = k + (1 + (k + 1)) by ring, prod_range_add, prod_range_add,
    prod_range_one, prod_range_succ, prod_mul_distrib]
  have e : ∏ i ∈ range k, f (((k : ℤ) + 1) - ((i : ℤ) + 1)) = ∏ a ∈ range k, f ((a : ℤ) + 1) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    congr 1; push_cast [Nat.cast_sub (by omega : i ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  rw [e]
  have e2 : ∀ x : ℕ, f (((k : ℤ) + 1) + ((x : ℤ) + 1)) = f (((k + (1 + x) : ℕ) : ℤ) + 1) :=
    fun x ↦ by push_cast; ring_nf
  have e3 : f (2 * ((k : ℤ) + 1)) = f (((k + (1 + k) : ℕ) : ℤ) + 1) := by push_cast; ring_nf
  have e4 : f ((k : ℤ) + 1) = f (((k + 0 : ℕ) : ℤ) + 1) := by simp
  simp only [e2, e3, e4]
  ac_rfl

variable {f : ℤ → M} {n : ℕ} (hs : ∀ a < 2 * n, f (2 * n - a) = f ((a : ℤ) + 1))
include hs

lemma kf_F_compl {t : ℕ} (ht : t ≤ 2 * n) : kf_F f t * kf_F f (2 * n - t) = kf_F f (2 * n) := by
  rw [kf_F, kf_F, kf_F]
  conv_rhs => rw [show 2 * n = t + (2 * n - t) by omega, prod_range_add]
  congr 1
  rw [← prod_range_reflect]
  refine prod_congr rfl fun a ha ↦ ?_
  have := mem_range.1 ha
  rw [← hs (t + a) (by omega)]
  congr 1; push_cast [Nat.cast_sub (by omega : a ≤ 2 * n - t - 1), Nat.cast_sub ht,
    Nat.cast_sub (by omega : 1 ≤ 2 * n - t)]
  ring

lemma kf_prod_F : ∏ k ∈ range n, kf_F f (2 * k + 2) = kf_F f n ^ (n + 1) := by
  set G : ℕ → M := fun j ↦ kf_F f (2 * j)
  have h0 : ∏ k ∈ range n, kf_F f (2 * k + 2) = ∏ j ∈ range (n + 1), G j := by
    rw [prod_range_succ']
    simp [G, kf_F, mul_add]
  have hP : ∀ j ≤ n, G j * G (n - j) = kf_F f (2 * n) := fun j hj ↦ by
    simp only [G]; rw [show 2 * (n - j) = 2 * n - 2 * j by omega]; exact kf_F_compl hs (by omega)
  have hQ : kf_F f (2 * n) = kf_F f n ^ 2 := by
    rw [sq, ← kf_F_compl hs (t := n) (by omega)]; congr 2; omega
  have key : ∀ t, 2 * t ≤ n + 1 →
      ∏ j ∈ range (n + 1), G j = kf_F f (2 * n) ^ t * ∏ j ∈ Ico t (n + 1 - t), G j := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [ih (by omega), prod_eq_prod_Ico_succ_bot (by omega),
        show n + 1 - t = (n + 1 - (t + 1)) + 1 by omega, prod_Ico_succ_top (by omega),
        show n + 1 - (t + 1) = n - t by omega, ← hP t (by omega), pow_succ]
      ac_rfl
  rw [h0]
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [key t (by omega), show 2 * t + 1 - t = t + 1 by omega, Nat.Ico_succ_singleton,
      prod_singleton, hQ]
    simp only [G]
    rw [← pow_mul, ← pow_succ]
  · rw [key (t + 1) (by omega), show 2 * t + 1 + 1 - (t + 1) = t + 1 by omega,
      Ico_self, prod_empty, hQ, mul_one, ← pow_mul]
    congr 1

end Count

/-- `θ(Q^a; Q^{2n+1})` with `Q = s²`. -/
noncomputable def kf_T (n : ℕ) (a : ℤ) : K⸨X⸩ := thL (4 * n + 2) 1 0 (sp (2 * a))

lemma kf_thL_sp (m : ℕ) (x : ℤ) :
    thL m 1 0 (sp x) = (sp x; (sp m : K⸨X⸩))_∞ * (sp (m - x); (sp m : K⸨X⸩))_∞ := by
  rw [thL]
  simp only [pow_zero, mul_one, pow_one, Nat.sub_zero, sp_inv, sp_mul]
  rw [neg_add_eq_sub]

lemma kf_T_eq (n : ℕ) (a : ℤ) : kf_T (K := K) n a =
    (sp (2 * a); (sp (4 * n + 2) : K⸨X⸩))_∞ *
      (sp (4 * n + 2 - 2 * a); (sp (4 * n + 2) : K⸨X⸩))_∞ := by
  rw [kf_T, kf_thL_sp]; push_cast; rfl

lemma kf_T_refl (n : ℕ) (a : ℤ) : kf_T (K := K) n (2 * n + 1 - a) = kf_T n a := by
  rw [kf_T_eq, kf_T_eq, mul_comm]
  congr 2 <;> ring_nf

lemma kf_sp_ne_one {x : ℤ} (hx : x ≠ 0) : (sp x : K⸨X⸩) ≠ 1 := by
  intro h
  have := congrArg (fun f : K⸨X⸩ ↦ f.coeff x) h
  simp [hx] at this

lemma kf_T_neg (n : ℕ) {a : ℤ} (ha : a ≠ 0) : kf_T (K := K) n (-a) = -sp (-2 * a) * kf_T n a := by
  have hq : IsTopologicallyNilpotent (sp (4 * n + 2) : K⸨X⸩) := by
    simpa using kf_isTopNil_pi (K := K) (m := 4 * n + 2) (by omega) one_pos
  have h1 : (1 - sp (2 * a) : K⸨X⸩) ≠ 0 := sub_ne_zero.2 (kf_sp_ne_one (by omega)).symm
  refine mul_left_cancel₀ h1 ?_
  rw [kf_T_eq, kf_T_eq, qPochhammerInf_eq_one_sub_mul_qPochhammerInf hq (a := sp (2 * -a)),
    qPochhammerInf_eq_one_sub_mul_qPochhammerInf hq (a := sp (2 * a))]
  simp only [sp_mul]
  have e1 : (2 * -a + (4 * n + 2)) = 4 * n + 2 - 2 * a := by ring
  have e2 : (4 * n + 2 - 2 * -a : ℤ) = 2 * a + (4 * n + 2) := by ring
  have e3 : (1 - sp (2 * -a) : K⸨X⸩) = -sp (-2 * a) * (1 - sp (2 * a)) := by
    have h0 : (sp (-2 * a) * sp (2 * a) : K⸨X⸩) = 1 := by
      rw [sp_mul, show -2 * a + 2 * a = 0 by ring]; simp
    rw [mul_sub, mul_one, neg_mul (sp (-2 * a) : K⸨X⸩), h0, show (2 * -a) = -2 * a by ring]; ring
  rw [e1, e2, e3]
  ring

lemma kf_qinf_residues (M t : ℕ) (hM : 0 < M) (ht : 0 < t) :
    ((X : K⟦X⟧) ^ t; X ^ t)_∞ = ∏ a ∈ range M, ((X : K⟦X⟧) ^ (t * (a + 1)); X ^ (t * M))_∞ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h := hasProd_qp (K := K) (a := 1) (c := t) ht
  simp only [map_one, one_mul] at h
  have h2 : HasProd (fun m ↦ ∏ a ∈ range M, (1 - (X : K⟦X⟧) ^ (t * (a + 1) + t * M * m)))
      (∏ a ∈ range M, ((X : K⟦X⟧) ^ (t * (a + 1)); X ^ (t * M))_∞) := by
    refine hasProd_prod fun a _ ↦ ?_
    have := hasProd_qp (K := K) (a := 1) (c := t * (a + 1)) (r := t * M) (by positivity)
    simpa only [map_one, one_mul] using this
  refine (hasProd_group M h).unique (h2.congr_fun fun m ↦ prod_congr rfl fun a _ ↦ ?_)
  congr 2; ring

lemma kf_coe_Qinf' (n : ℕ) : HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) =
    ∏ a ∈ range (2 * n + 1), (sp (2 * ((a : ℤ) + 1)); (sp (4 * n + 2) : K⸨X⸩))_∞ := by
  rw [Qinf, kf_qinf_residues (2 * n + 1) 2 (by omega) (by omega), map_prod]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [map_qPochhammerInf (HahnSeries.ofPowerSeries ℤ K) kf_continuous_coe _
    ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow _).2 (by omega)),
    kf_coe_X_pow, kf_coe_X_pow]
  push_cast; ring_nf

lemma kf_T_prod (n : ℕ) : (sp (4 * n + 2); (sp (4 * n + 2) : K⸨X⸩))_∞ * kf_F (kf_T n) n =
    HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) := by
  rw [kf_coe_Qinf' n, kf_F, show 2 * n + 1 = n + n + 1 by ring, prod_range_succ, prod_range_add]
  simp only [kf_T_eq, prod_mul_distrib]
  have e : ∏ x ∈ range n, (sp (4 * n + 2 - 2 * ((x : ℤ) + 1)); (sp (4 * n + 2) : K⸨X⸩))_∞ =
      ∏ x ∈ range n, (sp (2 * (((n + x : ℕ) : ℤ) + 1)); (sp (4 * n + 2) : K⸨X⸩))_∞ := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun x hx ↦ ?_
    have := mem_range.1 hx
    congr 2; push_cast [Nat.cast_sub (by omega : x ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  rw [e, show (2 * (((n + n : ℕ) : ℤ) + 1)) = 4 * n + 2 by push_cast; ring]
  ring

omit [Field K] in
lemma kf_prod_Ioi {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → ℕ → M) :
    ∏ i : Fin n, ∏ k ∈ Ioi i, g i k = ∏ k ∈ range n, ∏ i ∈ range k, g i k := by
  have e : ∀ i : Fin n, ∏ k ∈ Ioi i, g i k = ∏ k ∈ Ioo (i : ℕ) n, g i k := fun i ↦ by
    rw [← Fin.map_valEmbedding_Ioi, prod_map]; rfl
  simp only [e]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ ∏ k ∈ Ioo i n, g i k)]
  refine prod_comm' fun i k ↦ ?_
  simp only [mem_range, mem_Ioo]; omega

/-- The product side times `F(n) = θ(Q) ⋯ θ(Q^n)`. -/
lemma kf_RL (n : ℕ) : RL (K := K) n * kf_F (kf_T n) n =
    (∏ k ∈ range n, ((-1) ^ k * sp (-2 * ((k : ℤ) + 1) ^ 2))) *
      kf_F (kf_T (K := K) n) n ^ (n + 1) := by
  have hT1 : ∀ x : ℤ, thL (4 * n + 2) 1 0 (1 * sp (2 * x)) = kf_T (K := K) n x := fun x ↦ by
    rw [one_mul]; rfl
  have hA : (∏ i : Fin n, sp (2 * ((i : ℤ) + 1) * (-1)) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) * 2))) =
      ∏ k ∈ range n, (sp (-2 * ((k : ℤ) + 1)) * kf_T (K := K) n (2 * ((k : ℤ) + 1))) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ sp (-2 * ((k : ℤ) + 1)) *
      kf_T (K := K) n (2 * ((k : ℤ) + 1)))]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [show 2 * ((i : ℤ) + 1) * 2 = 2 * (2 * ((i : ℤ) + 1)) by ring, hT1]
    congr 2; ring
  have hterm : ∀ (i : Fin n), ∀ k ∈ Ioi i, sp (2 * ((i : ℤ) + 1) * (-1)) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) + 2 * ((k : ℤ) + 1))) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) - 2 * ((k : ℤ) + 1))) =
      -sp (-2 * (((k : ℕ) : ℤ) + 1)) *
        (kf_T (K := K) n ((((k : ℕ) : ℤ) + 1) + (((i : ℕ) : ℤ) + 1)) *
        kf_T n ((((k : ℕ) : ℤ) + 1) - (((i : ℕ) : ℤ) + 1))) := by
    intro i k hk
    have hik : (i : ℕ) < k := (Finset.mem_Ioi.1 hk : i < k)
    rw [show 2 * ((i : ℤ) + 1) + 2 * ((k : ℤ) + 1) = 2 * (((k : ℤ) + 1) + ((i : ℤ) + 1)) by ring,
      show 2 * ((i : ℤ) + 1) - 2 * ((k : ℤ) + 1) = 2 * (-(((k : ℤ) + 1) - ((i : ℤ) + 1))) by ring,
      hT1, hT1, kf_T_neg n (by omega)]
    have h0 : (sp (2 * ((i : ℤ) + 1) * (-1)) * sp (-2 * (((k : ℤ) + 1) - ((i : ℤ) + 1))) : K⸨X⸩) =
        sp (-2 * ((k : ℤ) + 1)) := by rw [sp_mul]; congr 1; ring
    linear_combination (kf_T (K := K) n (((k : ℤ) + 1) + ((i : ℤ) + 1)) *
      kf_T n (((k : ℤ) + 1) - ((i : ℤ) + 1))) * (-1 : K⸨X⸩) * h0
  have hB : (∏ i : Fin n, ∏ k ∈ Ioi i, sp (2 * ((i : ℤ) + 1) * (-1)) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) + 2 * ((k : ℤ) + 1))) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) - 2 * ((k : ℤ) + 1)))) =
      ∏ k ∈ range n, ((-sp (-2 * ((k : ℤ) + 1))) ^ k * ∏ i ∈ range k,
        (kf_T (K := K) n (((k : ℤ) + 1) + ((i : ℤ) + 1)) *
          kf_T n (((k : ℤ) + 1) - ((i : ℤ) + 1)))) := by
    rw [prod_congr rfl fun i _ ↦ prod_congr rfl (hterm i)]
    rw [kf_prod_Ioi n (fun i k ↦ -sp (-2 * ((k : ℤ) + 1)) * (kf_T (K := K) n (((k : ℤ) + 1) +
      ((i : ℤ) + 1)) * kf_T n (((k : ℤ) + 1) - ((i : ℤ) + 1))))]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [prod_mul_distrib, prod_const, card_range]
  rw [RL, hA, hB, ← kf_prod_F (f := kf_T (K := K) n) (n := n) fun a _ ↦ ?_]
  · rw [kf_F, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [← kf_row]
    have h0 : (sp (-2 * ((k : ℤ) + 1)) * (-sp (-2 * ((k : ℤ) + 1))) ^ k : K⸨X⸩) =
        (-1) ^ k * sp (-2 * ((k : ℤ) + 1) ^ 2) := by
      rw [neg_pow, sp_pow, mul_left_comm, sp_mul]; congr 2; ring
    linear_combination (kf_T (K := K) n ((k : ℤ) + 1) * kf_T n (2 * ((k : ℤ) + 1)) *
      ∏ i ∈ range k, (kf_T (K := K) n (((k : ℤ) + 1) + ((i : ℤ) + 1)) *
        kf_T n (((k : ℤ) + 1) - ((i : ℤ) + 1)))) * h0
  · rw [← kf_T_refl]; congr 1; ring

/-! ### The determinant -/

omit [Field K] in
lemma kf_sign_eq_signAux {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.signAux_swap hxy]

omit [Field K] in
/-- The sign of the reversal `j ↦ k − 1 − j`. -/
lemma kf_sign_rev {R : Type*} [CommRing R] (k : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : R) =
      ∏ a ∈ range k, (-1 : R) ^ a := by
  rw [kf_sign_eq_signAux, Equiv.Perm.signAux,
    prod_congr rfl fun x hx ↦ by
      simp only [Fin.revPerm_apply]
      exact ite_eq_left_of_eq_true _ _
        (eq_true (Fin.rev_le_rev.2 (Equiv.Perm.mem_finPairsLT.1 hx).le)),
    prod_const, prod_pow_eq_pow_sum]
  have hc : (Equiv.Perm.finPairsLT k).card = ∑ a ∈ range k, a := by
    rw [Equiv.Perm.finPairsLT, card_sigma]
    simp only [card_attachFin, card_range]
    exact Fin.sum_univ_eq_sum_range (fun a ↦ a) k
  rw [hc]; push_cast; rfl

/-- `B_{ℓρ} = Q^{−ℓρ} N^{(k)}(ρ, 2ℓ)`, `Q = s²`. -/
noncomputable def kf_B (k : ℕ) (i j : Fin k) : K⸨X⸩ :=
  sp (-2 * ((i : ℤ) + 1) * ((j : ℤ) + 1)) *
    HahnSeries.ofPowerSeries ℤ K (Nk k ((j : ℤ) + 1) (2 * (((i : ℕ) + 1 : ℕ) : ℤ)))

lemma kf_Qinf_ne_zero : HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  intro h
  have := Qinf_mul_inv (K := K)
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- `det(Q^{−ℓρ} N^{(k)}(ρ, 2ℓ)) = Q^{−Σℓ²} (Q)∞^k` (v142 §4), from the Macdonald identity. -/
theorem kf_det_B [CharZero K] (k : ℕ) :
    (Matrix.of fun i j : Fin k ↦ (kf_B k i j : K⸨X⸩)).det =
      (∏ a ∈ range k, sp (-2 * ((a : ℤ) + 1) ^ 2)) *
        HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) ^ k := by
  have hs := kf_spec_RS (K := K) k
  have hL : (sp (4 * k + 2) ^ NN k; (sp (4 * k + 2) : K⸨X⸩) ^ NN k)_∞ ^ k *
      (Matrix.of fun i j : Fin k ↦ (TL k i j : K⸨X⸩)).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : K⸨X⸩) *
        (Matrix.of fun i j : Fin k ↦ (kf_B k i j : K⸨X⸩)).det := by
    rw [← Matrix.det_permute']
    have hc : ∀ c : K⸨X⸩, c ^ k = c ^ Fintype.card (Fin k) := fun c ↦ by rw [Fintype.card_fin]
    rw [hc, ← Matrix.det_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.submatrix_apply, id, smul_eq_mul]
    rw [kf_entry]
    simp only [kf_B, Fin.revPerm_apply, Fin.val_rev]
    have := j.isLt
    rw [show ((k - ((j : ℕ) + 1) : ℕ) : ℤ) + 1 = (k : ℤ) - j by push_cast [Nat.cast_sub this]; ring]
  have hQ := kf_T_prod (K := K) k
  have hF0 : kf_F (kf_T (K := K) k) k ≠ 0 := fun h ↦
    kf_Qinf_ne_zero (K := K) (by rw [← hQ, h, mul_zero])
  have hR := kf_RL (K := K) k
  have hsg : (∏ a ∈ range k, (-1 : K⸨X⸩) ^ a) ≠ 0 :=
    prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [hL, kf_sign_rev] at hs
  refine mul_left_cancel₀ hsg (mul_right_cancel₀ hF0 ?_)
  rw [hs, mul_assoc, hR, ← hQ, prod_mul_distrib]
  ring

lemma kf_prod_sp (k : ℕ) (f : ℕ → ℤ) :
    ∏ a ∈ range k, (sp (f a) : K⸨X⸩) = sp (∑ a ∈ range k, f a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [prod_range_succ, ih, sp_mul, sum_range_succ]

lemma kf_coe_Cco (k : ℕ) (i j : Fin k) :
    HahnSeries.ofPowerSeries ℤ K (Cco k ((i : ℕ) + 1) ((j : ℤ) + 1)) =
      ((-1) ^ ((i : ℕ) + 1) * sp (((i : ℤ) + 1) ^ 2 + ((i : ℤ) + 1) - 1)) *
        (((-1) ^ ((j : ℕ) + 1) * sp (((j : ℤ) + 1) ^ 2)) * kf_B k i j) := by
  have hc := cc_nonneg ((i : ℕ) + 1) (by omega) ((j : ℤ) + 1)
  rw [Cco, map_mul, map_mul, kf_coe_X_pow, Int.toNat_of_nonneg hc, map_intCast,
    show ((j : ℤ) + 1) = (((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, Int.negOnePow_sub,
    Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, kf_B]
  rw [show ((((i : ℕ) + 1 : ℕ) : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ)) ^ 2 + (((i : ℕ) + 1 : ℕ) : ℤ) - 1 =
      (((i : ℤ) + 1) ^ 2 + ((i : ℤ) + 1) - 1 + ((j : ℤ) + 1) ^ 2) +
        (-2 * ((i : ℤ) + 1) * ((j : ℤ) + 1)) by push_cast; ring, ← sp_mul, ← sp_mul]
  push_cast
  ring

/-- `det(Q)∞C = Q^{k(k−1)/4}(Q)∞^k` in `K((s))`. -/
lemma kf_det_Cco [CharZero K] (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ K
        (Matrix.of fun i j : Fin k ↦ (Cco k ((i : ℕ) + 1) ((j : ℤ) + 1) : K⟦X⟧)).det =
      sp ((k * (k - 1) / 2 : ℕ) : ℤ) * HahnSeries.ofPowerSeries ℤ K (Qinf : K⟦X⟧) ^ k := by
  rw [RingHom.map_det]
  have e : (HahnSeries.ofPowerSeries ℤ K).mapMatrix
      (Matrix.of fun i j : Fin k ↦ (Cco k ((i : ℕ) + 1) ((j : ℤ) + 1) : K⟦X⟧)) =
      Matrix.of fun i j : Fin k ↦ ((-1) ^ ((i : ℕ) + 1) *
        sp (((i : ℤ) + 1) ^ 2 + ((i : ℤ) + 1) - 1)) *
        (Matrix.of fun i j : Fin k ↦ ((-1) ^ ((j : ℕ) + 1) * sp (((j : ℤ) + 1) ^ 2)) *
          (Matrix.of fun i j : Fin k ↦ (kf_B k i j : K⸨X⸩)) i j) i j := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, kf_coe_Cco]
  rw [e, Matrix.det_mul_column, Matrix.det_mul_row, kf_det_B]
  rw [Fin.prod_univ_eq_prod_range (fun a ↦ ((-1 : K⸨X⸩) ^ (a + 1) *
      sp (((a : ℤ) + 1) ^ 2 + ((a : ℤ) + 1) - 1))),
    Fin.prod_univ_eq_prod_range (fun a ↦ ((-1 : K⸨X⸩) ^ (a + 1) * sp (((a : ℤ) + 1) ^ 2)))]
  rw [← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  have h : ∀ a ∈ range k, (-1 : K⸨X⸩) ^ (a + 1) * sp (((a : ℤ) + 1) ^ 2 + ((a : ℤ) + 1) - 1) *
      ((-1) ^ (a + 1) * sp (((a : ℤ) + 1) ^ 2)) * sp (-2 * ((a : ℤ) + 1) ^ 2) = sp (a : ℤ) := by
    intro a _
    have h1 : ((-1 : K⸨X⸩) ^ (a + 1)) * (-1) ^ (a + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc _ = ((-1 : K⸨X⸩) ^ (a + 1) * (-1) ^ (a + 1)) * (sp (((a : ℤ) + 1) ^ 2 +
          ((a : ℤ) + 1) - 1) * sp (((a : ℤ) + 1) ^ 2) * sp (-2 * ((a : ℤ) + 1) ^ 2)) := by ring
      _ = sp (a : ℤ) := by rw [h1, one_mul, sp_mul, sp_mul]; congr 1; ring
  rw [prod_congr rfl h, kf_prod_sp, ← Nat.cast_sum, Finset.sum_range_id]

end MockTheta.KSpec

namespace MockTheta.V152

open MockTheta.RS MockTheta.KSpec

variable {K : Type*} [Field K]

/-- **Corollary 20 (det)** (v143): `det C = Q^{k(k−1)/4}`.

Scope: in `K⟦s⟧`, `Q = s²`, `K` a field of characteristic zero, every `k ≥ 0` (v143 has `k ≥ 2`);
`C_{ℓ,ρ}` is `Cm k ℓ ρ` for `1 ≤ ℓ, ρ ≤ k`, indexed by `Fin k` as `ℓ = i + 1`, `ρ = j + 1`, and
`Q^{k(k−1)/4}` is `s^{k(k−1)/2}`. Proved as in v143 §4 from the Macdonald identity of type `C_k`
(`macdonald_Cn_RS`) at `xᵢ = Q^i`, `p = Q^{2k+1}` (`kf_spec_RS`), which gives
`det(Q^{−ℓρ}N^{(k)}(ρ, 2ℓ)) = Q^{−Σℓ²}(Q)∞^k` (`kf_det_B`, v142 §4).

[formalises: v143 Corollary 20 (det)] -/
theorem corollary20_det [CharZero K] (k : ℕ) :
    (Matrix.of fun i j : Fin k ↦ (Cm k ((i : ℕ) + 1) ((j : ℤ) + 1) : K⟦X⟧)).det =
      X ^ (k * (k - 1) / 2) := by
  apply (HahnSeries.ofPowerSeries_injective : Function.Injective (HahnSeries.ofPowerSeries ℤ K))
  have e : (Matrix.of fun i j : Fin k ↦ (Cm k ((i : ℕ) + 1) ((j : ℤ) + 1) : K⟦X⟧)) =
      (Qinf : K⟦X⟧)⁻¹ • Matrix.of fun i j : Fin k ↦ (Cco k ((i : ℕ) + 1) ((j : ℤ) + 1) : K⟦X⟧) := by
    ext i j; simp [Cm, mul_comm]
  rw [e, Matrix.det_smul, Fintype.card_fin, map_mul, kf_det_Cco, kf_coe_X_pow, map_pow,
    mul_left_comm, ← mul_pow, ← map_mul, mul_comm _ (Qinf : K⟦X⟧), Qinf_mul_inv, map_one, one_pow,
    mul_one]

/-- **Corollary 20 (whole)** (v143): `R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ`,
`R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ`, and `det C = Q^{k(k−1)/4}`.

Scope: in `K((s))` (the collapse) and `K⟦s⟧` (the determinant), `Q = s²`, `K` a field of
characteristic zero, `k = K' + 2`, `1 ≤ ℓ ≤ k`; the collapse as in `corollary20_collapse`, the
determinant as in `corollary20_det`.

[formalises: v143 Corollary 20] -/
theorem corollary20_whole [CharZero K] (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
      R3 K' ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        HahnSeries.ofPowerSeries ℤ K (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ) ∧
    (Matrix.of fun i j : Fin (K' + 2) ↦
        (Cm (K' + 2) ((i : ℕ) + 1) ((j : ℤ) + 1) : K⟦X⟧)).det =
      X ^ ((K' + 2) * (K' + 2 - 1) / 2) :=
  ⟨corollary20_collapse two_ne_zero K' ℓ hℓ1 hℓ, corollary20_det (K' + 2)⟩

end MockTheta.V152
