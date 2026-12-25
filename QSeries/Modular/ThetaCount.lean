module

public import QSeries.Modular.ThetaPairForm
public import QSeries.Modular.Index840
import Mathlib.Tactic

/-!
# Products of two unary theta series as modular forms, and their coefficients

A *unary piece* `u = (A, B, c, M) : UP` stands for `Σ_{n∈ℤ} Q^{An²+Bn+c}` (`M` is a truncation
size, used only by the kernel computations of `QSeries.Modular.ThetaKron`), a *binary term*
`t = (u₁, u₂) : BT` for the product of two pieces, `Σ_{(n,m)} Q^{be t (n,m)}`. The coefficient of
`Q^e` in it is `cnt t e = #{(n, m) : be t (n, m) = e}`.

For a level `N` with `4A ∣ N` for both pieces (`bOK N t`), the product is
`Q^{−sh N t / N} · thetaPair (2A₁) (2A₂) B₁ B₂`, a modular form of weight `1` on `Γ(N)`
(`thetaMF N t`); its `q_N`-expansion has the coefficient `#{p : bw N t p = k}` at `q_N^k`, where
`bw N t p = N · be t p + sh N t` (`hasSum_thetaMF`, `bw_eq`).

`counts_eq_840`: if two lists `Lp`, `Ln` of terms with the same shift `S` on `Γ(840)` have equal
coefficient sums `Σ_{t∈Lp} cnt t e = Σ_{t∈Ln} cnt t e` for `e < 18500`, then for all `e`: the
difference of the two modular forms has no term below `Q^{18433}`, so it vanishes by the Sturm
bound on `Γ(840)` (`eq_zero_of_qExpansion_coeff_840`).
-/

@[expose] public section

open Complex ModularForm ModularFormClass CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- A unary piece `(A, B, c, M)`: `Σ_{n∈ℤ} Q^{An²+Bn+c}`, truncated to `|n| ≤ M` in kernel
computations. -/
abbrev UP := ℤ × ℤ × ℤ × ℕ

/-- A binary term: the product of two unary pieces. -/
abbrev BT := UP × UP

/-- The exponent `An² + Bn + c` of a piece. -/
def ue (u : UP) (n : ℤ) : ℤ := u.1 * n ^ 2 + u.2.1 * n + u.2.2.1

/-- The exponent of a binary term. -/
def be (t : BT) (p : ℤ × ℤ) : ℤ := ue t.1 p.1 + ue t.2 p.2

/-- The coefficient of `Q^e` in a binary term. -/
def cnt (t : BT) (e : ℤ) : ℕ := Nat.card {p : ℤ × ℤ // be t p = e}

/-- The scale `N/(4A)` of a piece at level `N`. -/
def qa (N : ℕ) (u : UP) : ℤ := N / (4 * u.1)

/-- The `q_N`-exponent `(N/(4A))(2An + B)²` of a piece. -/
def wq (N : ℕ) (u : UP) (n : ℤ) : ℕ := (qa N u * (2 * u.1 * n + u.2.1) ^ 2).toNat

/-- The `q_N`-exponent of a binary term. -/
def bw (N : ℕ) (t : BT) (p : ℤ × ℤ) : ℕ := wq N t.1 p.1 + wq N t.2 p.2

/-- The shift: `bw N t p = N · be t p + sh N t`. -/
def sh (N : ℕ) (t : BT) : ℤ :=
  qa N t.1 * t.1.2.1 ^ 2 + qa N t.2 * t.2.2.1 ^ 2 - N * (t.1.2.2.1 + t.2.2.2.1)

/-- Admissibility at level `N`: `A > 0` and `4A ∣ N` for both pieces. -/
def bOK (N : ℕ) (t : BT) : Prop :=
  0 < t.1.1 ∧ 0 < t.2.1 ∧ 4 * t.1.1 ∣ (N : ℤ) ∧ 4 * t.2.1 ∣ (N : ℤ)

instance (N : ℕ) (t : BT) : Decidable (bOK N t) := by unfold bOK; infer_instance

lemma qa_mul {N : ℕ} {u : UP} (h : 4 * u.1 ∣ (N : ℤ)) : qa N u * (4 * u.1) = N := by
  rw [qa]; exact Int.ediv_mul_cancel h

lemma qa_pos {N : ℕ} [NeZero N] {u : UP} (hA : 0 < u.1) (h : 4 * u.1 ∣ (N : ℤ)) :
    0 < qa N u := by
  have h1 := qa_mul h
  have hN : (0 : ℤ) < N := by have := NeZero.ne N; omega
  by_contra h2
  push Not at h2
  nlinarith

lemma wq_eq {N : ℕ} {u : UP} (h : 4 * u.1 ∣ (N : ℤ)) (n : ℤ) (hA : 0 < u.1) :
    (wq N u n : ℤ) = N * (u.1 * n ^ 2 + u.2.1 * n) + qa N u * u.2.1 ^ 2 := by
  have h1 := qa_mul h
  have h0 : 0 ≤ qa N u := by
    by_contra h2; push Not at h2; nlinarith [Int.natCast_nonneg N]
  rw [wq, Int.toNat_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  rw [← h1]; ring

lemma bw_eq {N : ℕ} {t : BT} (ht : bOK N t) (p : ℤ × ℤ) :
    (bw N t p : ℤ) = N * be t p + sh N t := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  rw [bw, Nat.cast_add, wq_eq h3 _ h1, wq_eq h4 _ h2, be, ue, ue, sh]
  ring

/-! ## Finite fibres -/

lemma abs_le_of_wq_le {N : ℕ} [NeZero N] {u : UP} (hA : 0 < u.1) (h : 4 * u.1 ∣ (N : ℤ))
    {n : ℤ} {k : ℕ} (hk : wq N u n ≤ k) : |n| ≤ k + |u.2.1| := by
  have hq := qa_pos hA h
  have hw : (wq N u n : ℤ) = qa N u * (2 * u.1 * n + u.2.1) ^ 2 := by
    rw [wq, Int.toNat_of_nonneg (mul_nonneg hq.le (sq_nonneg _))]
  have hk' : qa N u * (2 * u.1 * n + u.2.1) ^ 2 ≤ k := by rw [← hw]; exact_mod_cast hk
  have h1 : |2 * u.1 * n + u.2.1| ≤ (2 * u.1 * n + u.2.1) ^ 2 := by
    rcases eq_or_ne (2 * u.1 * n + u.2.1) 0 with h0 | h0
    · rw [h0]; simp
    · rw [← sq_abs]; nlinarith [Int.one_le_abs h0]
  have h2 : (2 * u.1 * n + u.2.1) ^ 2 ≤ qa N u * (2 * u.1 * n + u.2.1) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hq
  have h3 : |n| ≤ |2 * u.1 * n| := by
    have hA1 : 1 ≤ |u.1| := by rw [abs_of_pos hA]; omega
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg n]
  have h4 : |2 * u.1 * n| ≤ |2 * u.1 * n + u.2.1| + |u.2.1| := by
    have := abs_sub (2 * u.1 * n + u.2.1) u.2.1
    simpa using this
  linarith

lemma finite_bw_fiber {N : ℕ} [NeZero N] {t : BT} (ht : bOK N t) (k : ℕ) :
    Finite {p : ℤ × ℤ // bw N t p = k} := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  set R₁ : ℤ := k + |t.1.2.1|
  set R₂ : ℤ := k + |t.2.2.1|
  have hs : {p : ℤ × ℤ | bw N t p = k} ⊆ Set.Icc (-R₁) R₁ ×ˢ Set.Icc (-R₂) R₂ := by
    intro p hp
    simp only [Set.mem_ofPred_eq, bw] at hp
    have a1 := abs_le_of_wq_le h1 h3 (k := k) (n := p.1) (by omega)
    have a2 := abs_le_of_wq_le h2 h4 (k := k) (n := p.2) (by omega)
    exact ⟨abs_le.1 a1, abs_le.1 a2⟩
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hs

/-- The fibres of `be` are finite. -/
lemma finite_be_fiber {t : BT} (h1 : 0 < t.1.1) (h2 : 0 < t.2.1) (e : ℤ) :
    Finite {p : ℤ × ℤ // be t p = e} := by
  set N : ℕ := (4 * t.1.1 * t.2.1).toNat
  have hN : (N : ℤ) = 4 * t.1.1 * t.2.1 := Int.toNat_of_nonneg (by positivity)
  have hN0 : NeZero N := ⟨fun h ↦ by rw [h] at hN; push_cast at hN; nlinarith [mul_pos h1 h2]⟩
  have ht : bOK N t := ⟨h1, h2, ⟨t.2.1, by rw [hN]⟩, ⟨t.1.1, by rw [hN]; ring⟩⟩
  by_cases he : 0 ≤ N * e + sh N t
  · have hfin := finite_bw_fiber ht (N * e + sh N t).toNat
    refine Finite.of_injective (fun p : {p : ℤ × ℤ // be t p = e} ↦
      (⟨p.1, ?_⟩ : {p : ℤ × ℤ // bw N t p = (N * e + sh N t).toNat})) ?_
    · have := bw_eq ht p.1
      rw [p.2] at this
      omega
    · intro a b hab
      exact Subtype.ext (congrArg Subtype.val hab :)
  · have : IsEmpty {p : ℤ × ℤ // be t p = e} := ⟨fun p ↦ by
      have := bw_eq ht p.1
      rw [p.2] at this
      omega⟩
    infer_instance

/-! ## The `q_N`-expansion of a product -/

/-- Regrouping a sum of powers `z^{w i}` by the value of `w`, with finite fibres. -/
lemma hasSum_fiber {ι : Type*} (w : ι → ℕ) (hfin : ∀ k, Finite {i // w i = k}) {z s : ℂ}
    (h : HasSum (fun i ↦ z ^ w i) s) :
    HasSum (fun k ↦ (Nat.card {i // w i = k} : ℂ) • z ^ k) s := by
  have h' : HasSum (fun x : Σ k, {i // w i = k} ↦ z ^ w x.2.1) s :=
    (Equiv.sigmaFiberEquiv w).hasSum_iff.2 h
  refine h'.sigma fun k ↦ ?_
  have := hfin k
  have : Fintype {i // w i = k} := Fintype.ofFinite _
  convert hasSum_fintype (fun c : {i // w i = k} ↦ z ^ w c.1) using 1
  rw [Finset.sum_congr rfl fun c _ ↦ by rw [c.2], Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, smul_eq_mul, Nat.card_eq_fintype_card]

/-- A term of `θ_{2A,B}` as a power of `q_N = e^{2πiτ/N}`. -/
lemma thetaRes_term_qParam {N : ℕ} [NeZero N] {u : UP} (hA : 0 < u.1) (h : 4 * u.1 ∣ (N : ℤ))
    (n : ℤ) (τ : ℂ) :
    cexp (π * I * ((((2 * u.1).toNat : ℕ) * n + u.2.1 : ℤ) : ℂ) ^ 2 * τ / ((2 * u.1).toNat : ℕ))
      = Function.Periodic.qParam N τ ^ wq N u n := by
  have h1 := qa_mul h
  have hq0 : 0 ≤ qa N u := by
    by_contra h2; push Not at h2; nlinarith [Int.natCast_nonneg N]
  have hK : (((2 * u.1).toNat : ℕ) : ℤ) = 2 * u.1 := Int.toNat_of_nonneg (by omega)
  have hw : ((wq N u n : ℕ) : ℂ) = ((qa N u : ℤ) : ℂ) * ((2 * u.1 * n + u.2.1 : ℤ) : ℂ) ^ 2 := by
    rw [wq, ← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg hq0 (sq_nonneg _))]; push_cast
    ring
  have hN : ((N : ℕ) : ℂ) = ((qa N u : ℤ) : ℂ) * (4 * (u.1 : ℂ)) := by
    rw [← Int.cast_natCast, ← h1]; push_cast; ring
  have hA0 : (u.1 : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hq : ((qa N u : ℤ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hN; have := NeZero.ne N
    exact (Nat.cast_ne_zero.2 (by rintro rfl; simp at h1; omega)) hN
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, hw]
  congr 1
  have hK' : (((2 * u.1).toNat : ℕ) : ℂ) = 2 * (u.1 : ℂ) := by
    rw [← Int.cast_natCast, hK]; push_cast; ring
  rw [hK, hK']
  push_cast
  rw [hN]
  field_simp
  ring

lemma hasSum_mul_of_norm {f g : ℤ → ℂ} {a b : ℂ} (s1 : HasSum f a) (s2 : HasSum g b)
    (n1 : Summable fun n ↦ ‖f n‖) (n2 : Summable fun n ↦ ‖g n‖) :
    HasSum (fun p : ℤ × ℤ ↦ f p.1 * g p.2) (a * b) :=
  s1.mul s2 (summable_mul_of_summable_norm n1 n2)

/-- The `q_N`-expansion of `θ_{2A₁,B₁} θ_{2A₂,B₂}` as a double sum. -/
lemma hasSum_thetaPair_q {N : ℕ} [NeZero N] {t : BT} (ht : bOK N t) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun p : ℤ × ℤ ↦ Function.Periodic.qParam N τ ^ bw N t p)
      (thetaPair (2 * t.1.1).toNat (2 * t.2.1).toNat t.1.2.1 t.2.2.1 τ) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have hK₁ : 0 < (2 * t.1.1).toNat := by omega
  have hK₂ : 0 < (2 * t.2.1).toNat := by omega
  have s1 : HasSum (fun n ↦ Function.Periodic.qParam N τ ^ wq N t.1 n)
      (thetaRes (2 * t.1.1).toNat t.1.2.1 τ) :=
    (funext fun n ↦ thetaRes_term_qParam h1 h3 n τ) ▸ hasSum_thetaRes hK₁ t.1.2.1 hτ
  have s2 : HasSum (fun n ↦ Function.Periodic.qParam N τ ^ wq N t.2 n)
      (thetaRes (2 * t.2.1).toNat t.2.2.1 τ) :=
    (funext fun n ↦ thetaRes_term_qParam h2 h4 n τ) ▸ hasSum_thetaRes hK₂ t.2.2.1 hτ
  have n1 : Summable fun n ↦ ‖Function.Periodic.qParam N τ ^ wq N t.1 n‖ :=
    summable_norm_iff.2 s1.summable
  have n2 : Summable fun n ↦ ‖Function.Periodic.qParam N τ ^ wq N t.2 n‖ :=
    summable_norm_iff.2 s2.summable
  have e : (fun p : ℤ × ℤ ↦ Function.Periodic.qParam N τ ^ bw N t p) = fun p ↦
      Function.Periodic.qParam N τ ^ wq N t.1 p.1 * Function.Periodic.qParam N τ ^ wq N t.2 p.2 :=
    funext fun p ↦ by rw [bw, pow_add]
  have h := hasSum_mul_of_norm s1 s2 n1 n2
  rw [e, thetaPair]
  exact h

lemma two_mul_dvd_of {N : ℕ} {A : ℤ} (hA : 0 < A) (h : 4 * A ∣ (N : ℤ)) :
    2 * (2 * A).toNat ∣ N := by
  obtain ⟨a, ha⟩ := h
  have h0 : 0 ≤ a := by nlinarith [Int.natCast_nonneg N]
  refine ⟨a.toNat, ?_⟩
  have : ((2 * (2 * A).toNat * a.toNat : ℕ) : ℤ) = N := by
    push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg h0]; linarith
  exact_mod_cast this.symm

/-- **The product as a modular form** on `Γ(N)` (zero if `t` is not admissible). -/
def thetaMF (N : ℕ) [NeZero N] (t : BT) : ModularForm (Gamma N) 1 :=
  if h : bOK N t then
    thetaPairMF N (2 * t.1.1).toNat (2 * t.2.1).toNat (by have := h.1; omega)
      (by have := h.2.1; omega) ⟨t.1.1.toNat, by have := h.1; omega⟩
      ⟨t.2.1.toNat, by have := h.2.1; omega⟩
      (two_mul_dvd_of h.1 h.2.2.1) (two_mul_dvd_of h.2.1 h.2.2.2)
      t.1.2.1 t.2.2.1
  else 0

lemma thetaMF_apply {N : ℕ} [NeZero N] {t : BT} (ht : bOK N t) (τ : ℍ) :
    thetaMF N t τ = thetaPair (2 * t.1.1).toNat (2 * t.2.1).toNat t.1.2.1 t.2.2.1 τ := by
  simp only [thetaMF, ht, ↓reduceDIte]; rfl

/-- The `q_N`-expansion of `thetaMF N t`: the coefficient of `q_N^k` is `#{p : bw N t p = k}`. -/
lemma hasSum_thetaMF {N : ℕ} [NeZero N] {t : BT} (ht : bOK N t) (τ : ℍ) :
    HasSum (fun k ↦ (Nat.card {p : ℤ × ℤ // bw N t p = k} : ℂ) •
      Function.Periodic.qParam N τ ^ k) (thetaMF N t τ) := by
  rw [thetaMF_apply ht]
  exact hasSum_fiber _ (finite_bw_fiber ht) (hasSum_thetaPair_q ht τ.im_pos)

/-- The sum of the products of a list. -/
def thetaL (N : ℕ) [NeZero N] (L : List BT) : ModularForm (Gamma N) 1 := (L.map (thetaMF N)).sum

lemma hasSum_thetaL {N : ℕ} [NeZero N] {L : List BT} (hL : ∀ t ∈ L, bOK N t) (τ : ℍ) :
    HasSum (fun k ↦ ((L.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw N t p = k} : ℂ)).sum) •
      Function.Periodic.qParam N τ ^ k) (thetaL N L τ) := by
  induction L with
  | nil => simp [thetaL]
  | cons t L ih =>
    have h1 := hasSum_thetaMF (hL t (by simp)) τ
    have h2 := ih fun t' ht' ↦ hL t' (by simp [ht'])
    simp only [thetaL, List.map_cons, List.sum_cons, add_apply] at h2 ⊢
    convert h1.add h2 using 1
    funext k
    rw [add_smul]

/-- The `q_N`-coefficients of `thetaL N Lp − thetaL N Ln`. -/
lemma coeff_thetaL_sub {N : ℕ} [NeZero N] {Lp Ln : List BT} (hp : ∀ t ∈ Lp, bOK N t)
    (hn : ∀ t ∈ Ln, bOK N t) (k : ℕ) :
    (qExpansion (N : ℝ) ⇑(thetaL N Lp - thetaL N Ln)).coeff k =
      (Lp.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw N t p = k} : ℂ)).sum -
        (Ln.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw N t p = k} : ℂ)).sum := by
  have hNs : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _
  have hNpos : (0 : ℝ) < N := by have := NeZero.ne N; positivity
  refine (ModularFormClass.qExpansion_coeff_unique hNpos hNs
    (f := thetaL N Lp - thetaL N Ln) (c := fun k ↦
      (Lp.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw N t p = k} : ℂ)).sum -
        (Ln.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw N t p = k} : ℂ)).sum) (fun τ ↦ ?_) k).symm
  have := (hasSum_thetaL hp τ).sub (hasSum_thetaL hn τ)
  simp only [sub_apply]
  convert this using 1
  funext k
  rw [sub_smul]

/-- `#{p : bw N t p = k} = cnt t e` for `k = N e + sh N t`. -/
lemma card_bw_eq_cnt {N : ℕ} [NeZero N] {t : BT} (ht : bOK N t) {k : ℕ} {e : ℤ}
    (hk : (k : ℤ) = N * e + sh N t) : Nat.card {p : ℤ × ℤ // bw N t p = k} = cnt t e := by
  have hN : (0 : ℤ) < N := by have := NeZero.ne N; omega
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  have := bw_eq ht p
  constructor
  · intro h
    have h' : (N : ℤ) * be t p = N * e := by omega
    exact mul_left_cancel₀ hN.ne' h'
  · intro h; rw [h] at this; omega

/-- `#{p : bw N t p = k} = 0` unless `k ≡ sh N t mod N`. -/
lemma card_bw_eq_zero {N : ℕ} {t : BT} (ht : bOK N t) {k : ℕ}
    (hk : ¬ (N : ℤ) ∣ k - sh N t) : Nat.card {p : ℤ × ℤ // bw N t p = k} = 0 := by
  have : IsEmpty {p : ℤ × ℤ // bw N t p = k} := ⟨fun p ↦ hk ⟨be t p.1, by
    have := bw_eq ht p.1; rw [p.2] at this; linarith⟩⟩
  exact Nat.card_of_isEmpty

/-- `cnt t e = 0` if `N e + sh N t < 0`. -/
lemma cnt_eq_zero {N : ℕ} {t : BT} (ht : bOK N t) {e : ℤ} (he : (N : ℤ) * e + sh N t < 0) :
    cnt t e = 0 := by
  have : IsEmpty {p : ℤ × ℤ // be t p = e} := ⟨fun p ↦ by
    have := bw_eq ht p.1; rw [p.2] at this; omega⟩
  exact Nat.card_of_isEmpty

/-- **Equal coefficients below `Q^{18500}` imply equal coefficients**, for two lists of products
of unary theta series that are modular forms on `Γ(840)` with a common shift `S ≥ −50400`. -/
theorem counts_eq_840 {Lp Ln : List BT} (hp : ∀ t ∈ Lp, bOK 840 t) (hn : ∀ t ∈ Ln, bOK 840 t)
    {S : ℤ} (hSp : ∀ t ∈ Lp, sh 840 t = S) (hSn : ∀ t ∈ Ln, sh 840 t = S) (hS : -50400 ≤ S)
    (h : ∀ e : ℤ, e < 18500 → (Lp.map (cnt · e)).sum = (Ln.map (cnt · e)).sum) (e : ℤ) :
    (Lp.map (cnt · e)).sum = (Ln.map (cnt · e)).sum := by
  -- the coefficients of `q_840^k` in terms of `cnt`
  have hc : ∀ (L : List BT), (∀ t ∈ L, bOK 840 t) → (∀ t ∈ L, sh 840 t = S) → ∀ (k : ℕ) (e : ℤ),
      (k : ℤ) = 840 * e + S → (L.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw 840 t p = k} : ℂ)).sum
        = ((L.map (cnt · e)).sum : ℂ) := by
    intro L hL hS k e hk
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht ↦ ?_
    simp only [Function.comp_apply]
    rw [card_bw_eq_cnt (hL t ht) (by rw [hS t ht]; exact hk)]
  have hz : ∀ (L : List BT), (∀ t ∈ L, bOK 840 t) → (∀ t ∈ L, sh 840 t = S) → ∀ (k : ℕ),
      ¬ (840 : ℤ) ∣ k - S →
        (L.map fun t ↦ (Nat.card {p : ℤ × ℤ // bw 840 t p = k} : ℂ)).sum = 0 := by
    intro L hL hS k hk
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [card_bw_eq_zero (hL t ht) (by rw [hS t ht]; exact_mod_cast hk), Nat.cast_zero]
  have h0 : thetaL 840 Lp - thetaL 840 Ln = 0 := by
    refine eq_zero_of_qExpansion_coeff_840 _ fun k hk ↦ ?_
    have hk' := coeff_thetaL_sub hp hn k
    rw [show ((840 : ℕ) : ℝ) = 840 by norm_num] at hk'
    rw [hk']
    by_cases hd : (840 : ℤ) ∣ k - S
    · obtain ⟨e', he'⟩ := hd
      rw [hc Lp hp hSp k e' (by linarith), hc Ln hn hSn k e' (by linarith),
        h e' (by omega), sub_self]
    · rw [hz Lp hp hSp k hd, hz Ln hn hSn k hd, sub_self]
  by_cases he : 0 ≤ 840 * e + S
  · have h1 := coeff_thetaL_sub hp hn (840 * e + S).toNat
    rw [show ((840 : ℕ) : ℝ) = 840 by norm_num] at h1
    rw [h0, hc Lp hp hSp _ e (by omega), hc Ln hn hSn _ e (by omega)] at h1
    rw [FunLike.coe_zero, qExpansion_zero, map_zero] at h1
    have h2 : ((Lp.map (cnt · e)).sum : ℂ) = (Ln.map (cnt · e)).sum := by
      rw [← sub_eq_zero, ← h1]
    exact_mod_cast h2
  · push Not at he
    rw [List.sum_eq_zero fun x hx ↦ ?_, List.sum_eq_zero fun x hx ↦ ?_]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact cnt_eq_zero (hn t ht) (by rw [hSn t ht]; exact_mod_cast he)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact cnt_eq_zero (hp t ht) (by rw [hSp t ht]; exact_mod_cast he)

end QSeries.Modular
