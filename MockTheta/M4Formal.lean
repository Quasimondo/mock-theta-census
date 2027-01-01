module

public import MockTheta.Theorem111
public import MockTheta.M4Data
public import QSeries.Analytic.LaurentEval
public import QSeries.Identities.QGauss
import Mathlib.Tactic
public import RogersRamanujan.NumberTheory.QTheory.Pentagonal
public import RogersRamanujan.RingTheory.PowerSeries.DiscreteTopology
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic

/-!
# v106 Theorems 116, 117: from coefficient counts to identities in `K⸨X⸩`

For a unary piece `u = (A, B, c, M)` let `m4_uSer u = Σ_{n∈ℤ} Q^{An²+Bn+c}` in `K⸨X⸩`
(`Q = X`, any field `K`). The coefficient of `Q^e` in a product `m4_uSer u₁ · m4_uSer u₂` is the
number `cnt (u₁, u₂) e` of representations (`m4_coeff_bSer`), so an identity
`Σ ± Q^k P R = 0` between signed sums of pieces holds as soon as the two sides have the same
counts (`m4_eSer_eq_zero_of_counts`); by `QSeries.Modular.counts_eq_of_kron` this follows from one
kernel-checked equation of Kronecker numbers (`m4_eSer_eq_zero`).

Then `T_a`, `N(r, s)`, `(Q)∞` and `f(a)` as signed sums of pieces (`m4_Tser_eq`, `m4_NRS_eq`,
`m4_poch_eq`, `m4_fser_eq`).
-/

@[expose] public section

open Finset Filter WithZero Function
open QSeries.Modular QSeries.Analytic QSeries.Identities
open scoped QTheory LaurentSeries PowerSeries PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.M4

open Theorem31 PropN V107 V104

attribute [local instance] nonarchimedeanRing_of_valued

variable {K : Type*} [Field K]

/-! ## Unary series -/

/-- `Σ_{n∈ℤ} Q^{An²+Bn+c}`. -/
def m4_uSer (u : UP) : K⸨X⸩ := ∑' n : ℤ, (pp : K⸨X⸩) ^ ue u n

lemma m4_abs_le_ue {u : UP} (hA : 0 < u.1) (n : ℤ) :
    |n| ≤ ue u n + ((|u.2.1| + 1) ^ 2 + |u.2.2.1|) := by
  unfold ue
  have h1 : u.2.1 * n ≥ -(|u.2.1| * |n|) := by
    have := neg_abs_le (u.2.1 * n); rw [abs_mul] at this; linarith
  have h2 : u.2.2.1 ≥ -|u.2.2.1| := neg_abs_le _
  have h3 : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
  have h4 : u.1 * n ^ 2 ≥ n ^ 2 := by nlinarith [sq_nonneg n]
  nlinarith [sq_nonneg (|n| - |u.2.1| - 1), abs_nonneg n, abs_nonneg u.2.1]

lemma m4_summable_pp (e : ℤ → ℤ) (C : ℤ) (h : ∀ n, |n| ≤ e n + C) :
    Summable (fun n : ℤ ↦ (pp : K⸨X⸩) ^ e n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {n : ℤ | e n < D}.Finite := by
    refine (Set.finite_Icc (-(D + C)) (D + C)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨h1, h2⟩ := abs_le.mp (show |n| ≤ D + C by linarith [h n])
    exact ⟨h1, h2⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_lt] at hn
  rw [V61.v_pp_zpow, exp_le_exp]
  omega

lemma m4_hasSum_uSer {u : UP} (hA : 0 < u.1) :
    HasSum (fun n : ℤ ↦ (pp : K⸨X⸩) ^ ue u n) (m4_uSer u) :=
  (m4_summable_pp _ _ (m4_abs_le_ue hA)).hasSum

lemma m4_pp_zpow_mul_uSer (k : ℤ) {u : UP} (hA : 0 < u.1) :
    (pp : K⸨X⸩) ^ k * m4_uSer u = m4_uSer (shU k u) := by
  have h := (m4_hasSum_uSer (K := K) hA).mul_left ((pp : K⸨X⸩) ^ k)
  refine h.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [← zpow_add₀ pp_ne_zero, ue, ue, shU]
  ring_nf

lemma m4_coeff_pp_zpow (z e : ℤ) : ((pp : K⸨X⸩) ^ z).coeff e = if z = e then 1 else 0 := by
  rw [pp, ← RatFunc.single_zpow, HahnSeries.coeff_single]
  by_cases h : z = e
  · simp [h]
  · simp [h, Ne.symm h]

/-! ## Products -/

/-- The product of the two pieces of a binary term. -/
def m4_bSer (t : BT) : K⸨X⸩ := m4_uSer t.1 * m4_uSer t.2

/-- The sum of the products of a list of binary terms. -/
def m4_lSer (L : List BT) : K⸨X⸩ := (L.map m4_bSer).sum

lemma m4_hasSum_bSer {t : BT} (h1 : 0 < t.1.1) (h2 : 0 < t.2.1) :
    HasSum (fun p : ℤ × ℤ ↦ (pp : K⸨X⸩) ^ be t p) (m4_bSer t) := by
  have := (m4_hasSum_uSer (K := K) h1).mul_of_nonarchimedean (m4_hasSum_uSer (K := K) h2)
  have e : (fun p : ℤ × ℤ ↦ (pp : K⸨X⸩) ^ be t p) =
      fun p ↦ (pp : K⸨X⸩) ^ ue t.1 p.1 * (pp : K⸨X⸩) ^ ue t.2 p.2 :=
    funext fun p ↦ by rw [be, zpow_add₀ pp_ne_zero]
  rw [e]
  exact this

/-- **The coefficient of `Q^e` in a product of two pieces is the count `cnt t e`.** -/
lemma m4_coeff_bSer {t : BT} (h1 : 0 < t.1.1) (h2 : 0 < t.2.1) (e : ℤ) :
    (m4_bSer (K := K) t).coeff e = (cnt t e : K) := by
  let _ : UniformSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have hc : Continuous fun f : K⸨X⸩ ↦ f.coeff e :=
    (LaurentSeries.uniformContinuous_coeff e).continuous
  have h0 := (m4_hasSum_bSer (K := K) h1 h2).map (HahnSeries.coeff.addMonoidHom e) hc
  have h : HasSum (fun p : ℤ × ℤ ↦ if be t p = e then (1 : K) else 0) ((m4_bSer t).coeff e) :=
    (funext fun p ↦ m4_coeff_pp_zpow (K := K) (be t p) e) ▸ h0
  have := finite_be_fiber h1 h2 e
  have hF : {p : ℤ × ℤ | be t p = e}.Finite := Set.toFinite _
  have h' : HasSum (fun p : ℤ × ℤ ↦ if be t p = e then (1 : K) else 0)
      (∑ p ∈ hF.toFinset, if be t p = e then (1 : K) else 0) :=
    hasSum_sum_of_ne_finset_zero fun p hp ↦ by
      rw [Set.Finite.mem_toFinset] at hp; exact ite_eq_right_iff.2 fun h ↦ absurd h hp
  have hs : (∑ p ∈ hF.toFinset, if be t p = e then (1 : K) else 0) = ∑ p ∈ hF.toFinset, 1 :=
    Finset.sum_congr rfl fun p hp ↦ by
      have : be t p = e := (Set.Finite.mem_toFinset hF).1 hp
      simp [this]
  rw [h.unique h', hs, Finset.sum_const, nsmul_eq_mul, mul_one, cnt, ← Nat.card_eq_finsetCard]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ by simp)

lemma m4_coeff_lSer {L : List BT} (hL : ∀ t ∈ L, 0 < t.1.1 ∧ 0 < t.2.1) (e : ℤ) :
    (m4_lSer (K := K) L).coeff e = ((L.map (cnt · e)).sum : K) := by
  induction L with
  | nil => simp [m4_lSer]
  | cons t L ih =>
    simp only [m4_lSer, List.map_cons, List.sum_cons, HahnSeries.coeff_add, Nat.cast_add] at ih ⊢
    rw [m4_coeff_bSer (hL t (by simp)).1 (hL t (by simp)).2,
      ih fun t' ht' ↦ hL t' (by simp [ht'])]

/-- **Equal counts give equal series.** -/
lemma m4_lSer_eq_of_counts {Lp Ln : List BT} (hp : ∀ t ∈ Lp, 0 < t.1.1 ∧ 0 < t.2.1)
    (hn : ∀ t ∈ Ln, 0 < t.1.1 ∧ 0 < t.2.1)
    (h : ∀ e, (Lp.map (cnt · e)).sum = (Ln.map (cnt · e)).sum) :
    m4_lSer (K := K) Lp = m4_lSer Ln := by
  ext e
  rw [m4_coeff_lSer hp, m4_coeff_lSer hn, h]

/-! ## Signed sums and identities -/

/-- A signed sum of pieces. -/
def m4_sSer (P : US) : K⸨X⸩ := (P.1.map m4_uSer).sum - (P.2.map m4_uSer).sum

/-- `Σ ± Q^k P R`. -/
def m4_eSer (E : List ET) : K⸨X⸩ :=
  (E.map fun x ↦ (if x.1 then 1 else -1) * (pp : K⸨X⸩) ^ x.2.1 * m4_sSer x.2.2.1 *
    m4_sSer x.2.2.2).sum

lemma m4_lSer_append (L₁ L₂ : List BT) :
    m4_lSer (K := K) (L₁ ++ L₂) = m4_lSer L₁ + m4_lSer L₂ := by
  simp [m4_lSer]

lemma m4_lSer_product (l₁ l₂ : List UP) :
    m4_lSer (K := K) (l₁ ×ˢ l₂) = (l₁.map m4_uSer).sum * (l₂.map m4_uSer).sum := by
  induction l₁ with
  | nil => simp [m4_lSer]
  | cons a l ih =>
    rw [List.product_cons, m4_lSer_append, ih, List.map_cons, List.sum_cons, add_mul]
    congr 1
    simp only [m4_lSer, List.map_map, m4_bSer, comp_def]
    rw [List.sum_map_mul_left]

lemma m4_sSer_mul (P R : US) :
    m4_sSer (K := K) P * m4_sSer R = m4_lSer (mulP P R) - m4_lSer (mulN P R) := by
  simp only [m4_sSer, mulP, mulN, m4_lSer_append, m4_lSer_product]
  ring

/-- All pieces have `A > 0`. -/
def m4_posA (P : US) : Prop := ∀ u ∈ P.1 ++ P.2, 0 < u.1

lemma m4_pp_zpow_mul_sSer (k : ℤ) {P : US} (hP : m4_posA P) :
    (pp : K⸨X⸩) ^ k * m4_sSer P = m4_sSer (shS k P) := by
  have h : ∀ l : List UP, (∀ u ∈ l, 0 < u.1) →
      (pp : K⸨X⸩) ^ k * (l.map m4_uSer).sum = ((l.map (shU k)).map m4_uSer).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [m4_pp_zpow_mul_uSer k (hl u (by simp)), ih fun u' hu' ↦ hl u' (by simp [hu'])]
  rw [m4_sSer, m4_sSer, shS, mul_sub, h _ fun u hu ↦ hP u (List.mem_append_left _ hu),
    h _ fun u hu ↦ hP u (List.mem_append_right _ hu)]

/-- All terms have pieces with `A > 0`. -/
def m4_posE (E : List ET) : Prop := ∀ x ∈ E, m4_posA x.2.2.1 ∧ m4_posA x.2.2.2

lemma posL_cons (x : ET) (E : List ET) : posL (x :: E) =
    (if x.1 then mulP (shS x.2.1 x.2.2.1) x.2.2.2 else mulN (shS x.2.1 x.2.2.1) x.2.2.2) ++
      posL E := rfl

lemma negL_cons (x : ET) (E : List ET) : negL (x :: E) =
    (if x.1 then mulN (shS x.2.1 x.2.2.1) x.2.2.2 else mulP (shS x.2.1 x.2.2.1) x.2.2.2) ++
      negL E := rfl

lemma m4_eSer_eq {E : List ET} (hE : m4_posE E) :
    m4_eSer (K := K) E = m4_lSer (posL E) - m4_lSer (negL E) := by
  induction E with
  | nil => simp [m4_eSer, posL, negL, m4_lSer]
  | cons x E ih =>
    have hx := hE x (by simp)
    have ih' := ih fun y hy ↦ hE y (by simp [hy])
    simp only [m4_eSer, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', posL_cons, negL_cons, m4_lSer_append, m4_lSer_append]
    rw [mul_assoc ((if x.1 = true then 1 else -1) : K⸨X⸩), m4_pp_zpow_mul_sSer _ hx.1,
      mul_assoc, m4_sSer_mul]
    split_ifs <;> ring

lemma m4_pos_of_posE {E : List ET} (hE : m4_posE E) :
    (∀ t ∈ posL E, 0 < t.1.1 ∧ 0 < t.2.1) ∧ (∀ t ∈ negL E, 0 < t.1.1 ∧ 0 < t.2.1) := by
  have hsh : ∀ (k : ℤ) (P : US), m4_posA P → m4_posA (shS k P) := by
    intro k P hP u hu
    simp only [shS, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hP v (List.mem_append_left _ hv)
    · exact hP v (List.mem_append_right _ hv)
  have hm : ∀ P R : US, m4_posA P → m4_posA R →
      (∀ t ∈ mulP P R, 0 < t.1.1 ∧ 0 < t.2.1) ∧ (∀ t ∈ mulN P R, 0 < t.1.1 ∧ 0 < t.2.1) := by
    intro P R hP hR
    constructor <;> rintro ⟨a, b⟩ ht <;>
      simp only [mulP, mulN, List.mem_append, List.mem_product] at ht <;>
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨hP _ (by simp [h1]), hR _ (by simp [h2])⟩
  constructor <;> intro t ht <;> simp only [posL, negL, List.mem_flatMap] at ht <;>
    obtain ⟨x, hx, ht⟩ := ht <;>
    have h := hm _ _ (hsh x.2.1 _ (hE x hx).1) (hE x hx).2 <;>
    split_ifs at ht
  exacts [h.1 t ht, h.2 t ht, h.2 t ht, h.1 t ht]

/-- **An identity `Σ ± Q^k P R = 0` from equal counts.** -/
theorem m4_eSer_eq_zero_of_counts {E : List ET} (hE : m4_posE E)
    (h : ∀ e, ((posL E).map (cnt · e)).sum = ((negL E).map (cnt · e)).sum) :
    m4_eSer (K := K) E = 0 := by
  rw [m4_eSer_eq hE, sub_eq_zero]
  exact m4_lSer_eq_of_counts (m4_pos_of_posE hE).1 (m4_pos_of_posE hE).2 h

/-- **An identity `Σ ± Q^k P R = 0` from the kernel checks** (Schoeneberg's theorem on `Γ(840)`
and the Sturm bound, through `counts_eq_of_kron`). -/
theorem m4_eSer_eq_zero {E : List ET} (hE : m4_posE E) {S : ℤ}
    (hc : chk840 (posL E) (negL E) S = true)
    (hk : kron 18500 (allL (posL E)) = kron 18500 (allL (negL E))) :
    m4_eSer (K := K) E = 0 :=
  m4_eSer_eq_zero_of_counts hE (counts_eq_of_kron hc hk)

/-! ## The series of v106 as signed sums of pieces -/

lemma m4_sSer_pair (u v : UP) : m4_sSer (K := K) ([u], [v]) = m4_uSer u - m4_uSer v := by
  simp [m4_sSer]

lemma m4_Tser_eq (a : ℤ) : Tser (K := K) a = m4_sSer (m4_T a) := by
  rw [m4_T, m4_sSer_pair]
  have h := (m4_hasSum_uSer (K := K) (u := (15, 5 - 3 * a, 0, 35)) (by norm_num)).sub
    (m4_hasSum_uSer (K := K) (u := (15, 5 + 3 * a, a, 35)) (by norm_num))
  refine Eq.trans (tsum_congr fun n ↦ ?_) h.tsum_eq
  simp [Tt, ue]

lemma m4_NRS_eq (r s : ℤ) : NRS (K := K) r s = m4_sSer (m4_N r s) := by
  rw [m4_N, m4_sSer_pair]
  have h := (m4_hasSum_uSer (K := K) (u := (35, 7 * r - 5 * s, 0, 23)) (by norm_num)).sub
    (m4_hasSum_uSer (K := K) (u := (35, 7 * r + 5 * s, r * s, 23)) (by norm_num))
  refine Eq.trans (tsum_congr fun n ↦ ?_) h.tsum_eq
  simp [NRSt, ue]

/-- A sum over `ℤ` from its even and odd parts. -/
lemma m4_hasSum_even_odd {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    {f : ℤ → α} {a b : α} (he : HasSum (fun n ↦ f (2 * n)) a)
    (ho : HasSum (fun n ↦ f (2 * n + 1)) b) : HasSum f (a + b) := by
  classical
  set fe : ℤ → α := fun n ↦ if Even n then f n else 0
  set fo : ℤ → α := fun n ↦ if Even n then 0 else f n
  have h1 : HasSum fe a := by
    refine ((mul_right_injective₀ (two_ne_zero : (2 : ℤ) ≠ 0)).hasSum_iff fun x hx ↦ ?_).1 ?_
    · simp only [fe]
      rw [ite_eq_right_iff]
      rintro ⟨k, rfl⟩
      exact absurd ⟨k, by ring⟩ hx
    · convert he using 1
      funext n
      simp [fe]
  have h2 : HasSum fo b := by
    have hi : Function.Injective fun n : ℤ ↦ 2 * n + 1 := fun x y h ↦ by simpa using h
    refine (hi.hasSum_iff fun x hx ↦ ?_).1 ?_
    · simp only [fo]
      rw [ite_eq_left_iff]
      intro hx'
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.1 hx'
      exact absurd ⟨k, rfl⟩ hx
    · convert ho using 1
      funext n
      simp [fo]
  convert h1.add h2 using 1
  funext n
  simp only [fe, fo]
  split_ifs <;> simp

/-- `K⟦X⟧ → K⸨X⸩` is continuous (coefficientwise-discrete topology to the valuation topology). -/
lemma m4_continuous_coe : Continuous (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ → K⸨X⸩) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have h : Tendsto (fun f : K⟦X⟧ ↦ f) (nhds a) (nhds a) := tendsto_id
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [(Filter.eventually_all_finset (range D.toNat)).2 fun m _ ↦ h m] with s hs
  rw [← map_sub]
  have hv := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (s - a)
    (d := D.toNat)).2 fun m hm ↦ by rw [map_sub, hs m (mem_range.2 hm), sub_self]
  refine hv.trans (WithZero.exp_le_exp.2 ?_)
  omega

lemma m4_coe_term (k : ℤ) :
    HahnSeries.ofPowerSeries ℤ K (k.negOnePow • (PowerSeries.X : K⟦X⟧) ^ pentagonal k) =
      (k.negOnePow : K⸨X⸩) * (pp : K⸨X⸩) ^ (pentagonal k : ℤ) := by
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_pow, HahnSeries.ofPowerSeries_X,
    zpow_natCast]
  rfl

/-- **Euler**: `(Q)∞ = Σ_n (Q^{6n²−n} − Q^{6n²+5n+1})`. -/
lemma m4_poch_eq : ((pp : K⸨X⸩); pp)_∞ = m4_sSer m4_P := by
  rw [m4_P, m4_sSer_pair, sub_eq_add_neg]
  have hX : IsTopologicallyNilpotent (PowerSeries.X : K⟦X⟧) :=
    PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X
  have h := (hasSum_qPochhammerInf_self (R := K⟦X⟧) hX).map
    (HahnSeries.ofPowerSeries ℤ K) m4_continuous_coe
  rw [map_qPochhammerInf (HahnSeries.ofPowerSeries ℤ K) m4_continuous_coe _ hX,
    HahnSeries.ofPowerSeries_X] at h
  have h' : HasSum (fun k : ℤ ↦ (k.negOnePow : K⸨X⸩) * (pp : K⸨X⸩) ^ (pentagonal k : ℤ))
      ((pp : K⸨X⸩); pp)_∞ := by
    have e := funext (m4_coe_term (K := K))
    rw [comp_def, e] at h
    exact h
  refine h'.unique (m4_hasSum_even_odd ?_ ?_)
  · convert m4_hasSum_uSer (K := K) (u := (6, -1, 0, 56)) (by norm_num) using 1
    funext n
    have hp := two_mul_natCast_pentagonal (2 * n)
    rw [Int.negOnePow_two_mul, Units.val_one, Int.cast_one, one_mul]
    congr 1
    simp only [ue]
    linarith
  · convert (m4_hasSum_uSer (K := K) (u := (6, 5, 1, 56)) (by norm_num)).neg using 1
    funext n
    have hp := two_mul_natCast_pentagonal (2 * n + 1)
    rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    congr 2
    simp only [ue]
    linarith

/-- `f(a) = Σ_{s∈ℤ} (−1)^s Q^{(35s²+as)/2}` (v106). -/
def fser (a : ℤ) : K⸨X⸩ :=
  ∑' s : ℤ, (s.negOnePow : K⸨X⸩) * (pp : K⸨X⸩) ^ ((35 * s ^ 2 + a * s) / 2)

/-- `f(a) = Σ_n (Q^{70n²+an} − Q^{70n²+(70+a)n+(35+a)/2})` for odd `a`, `|a| < 70`. -/
lemma m4_fser_eq {a : ℤ} (ha : Odd a) : fser (K := K) a = m4_sSer (m4_f a) := by
  rw [m4_f, m4_sSer_pair, sub_eq_add_neg]
  obtain ⟨b, rfl⟩ := ha
  have h := m4_hasSum_even_odd (f := fun s : ℤ ↦ (s.negOnePow : K⸨X⸩) *
      (pp : K⸨X⸩) ^ ((35 * s ^ 2 + (2 * b + 1) * s) / 2))
    (a := m4_uSer (70, 2 * b + 1, 0, 17)) (b := -m4_uSer (70, 70 + (2 * b + 1),
      (35 + (2 * b + 1)) / 2, 17)) ?_ ?_
  · exact h.tsum_eq
  · convert m4_hasSum_uSer (K := K) (u := (70, 2 * b + 1, 0, 17)) (by norm_num) using 1
    funext n
    rw [Int.negOnePow_two_mul, Units.val_one, Int.cast_one, one_mul]
    congr 1
    rw [show 35 * (2 * n) ^ 2 + (2 * b + 1) * (2 * n) = 2 * (70 * n ^ 2 + (2 * b + 1) * n) by
      ring, Int.mul_ediv_cancel_left _ two_ne_zero, ue]
    ring
  · convert (m4_hasSum_uSer (K := K) (u := (70, 70 + (2 * b + 1), (35 + (2 * b + 1)) / 2, 17))
      (by norm_num)).neg using 1
    funext n
    rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    congr 2
    rw [show 35 * (2 * n + 1) ^ 2 + (2 * b + 1) * (2 * n + 1) =
      2 * (70 * n ^ 2 + (71 + 2 * b) * n + (b + 18)) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero, ue, show (35 + (2 * b + 1)) / 2 = b + 18 by omega]
    ring

end MockTheta.M4
