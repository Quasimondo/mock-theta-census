module

public import MockTheta.LemmaP215a
public import MockTheta.LemmaP123
public import MockTheta.LemmaP137
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Pentagonal
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Kronecker's formula at `x = y` as an identity in `K[z, z⁻¹][[s]]` (v201 §1, §2)

Lemma P216 of v201: `Θ(z)·E(z)² = (z⁻¹ − z)·(L(sz) − L(s/z))/(s·(Q)∞)`, and from it Lemma P217 (a),
`Σ_κ y_κ/(Q)_κ = 0`.

The proof here is formal and does not go through Ramanujan's `₁ψ₁`. With `Θ = (1 − z²)Θ₀` the lemma
is `s(Q)∞·z·Θ₀E² = L(sz) − L(s/z)`. By Lemma P123 (v148), `U := Θ₀E = Σ_M τ(M)z^M`. In the
coordinates `t = sz` (coefficients `X^{−N}·[z^N]` in `K((s))`) the coefficients of `E`, of `U`,
of `W := U·E` and of `F := L(sz) − L(s/z)` satisfy

* `ε_n + Q^{n+1}ε_{n+1} = 1/(Q)∞²` (the recurrence `S(i) = 1 − Q^{i+1}S(i + 1)`),
* `u_M = −Q^{M−2}u_{M−3}` and `Σ_M u_M = 2(Q)∞` (Euler's pentagonal number theorem),
* hence `w_N − Q^{N−1}w_{N−2} = 2/(Q)∞`, while `φ_{N+2} − Q^Nφ_N = 2` (`γ_{n+2} = Qⁿγ_n + 2`).

So `d_N = (Q)∞·w_{N−1} − φ_N` satisfies `d_{N+2} = Q^N d_N`; both sides are odd under `z ↦ 1/z`,
so `d_{−N} = −Q^N d_N`, and `d = 0`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Laurent coefficients in `K[z, z⁻¹][[s]]` -/

lemma CT_ι_z_z (c : K⟦X⟧) (M N : ℤ) :
    CT (ι c * z M * z (-N)) = if M = N then c else 0 := by
  rw [mul_assoc, ← z_add, CT_ι_mul_z]
  by_cases h : M = N
  · subst h; simp
  · simp [h, show M + -N ≠ 0 by omega]

/-- The coefficient of `z^N` of a sum `Σ_M c_M z^M` is `c_N`. -/
lemma CT_of_hasSum {c : ℤ → K⟦X⟧} {f : ZR K} (h : HasSum (fun M ↦ ι (c M) * z M) f) (N : ℤ) :
    CT (f * z (-N)) = c N := by
  have h2 := hasSum_CT (h.mul_right (z (-N)))
  simp_rw [CT_ι_z_z] at h2
  refine h2.unique ?_
  convert hasSum_ite_eq N (c N) using 1
  funext i
  split_ifs with hi <;> simp [hi]

/-- `(N, M) ↦ (M, N − M)`. -/
def eConv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.1 + q.2, q.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- The product of two Laurent expansions: `[z^N](f·g) = Σ_M [z^M]f·[z^{N−M}]g`. -/
lemma hasSum_mul_z {a b : ℤ → K⟦X⟧} {f g : ZR K} (hf : HasSum (fun i ↦ ι (a i) * z i) f)
    (hg : HasSum (fun j ↦ ι (b j) * z j) g) :
    HasSum (fun N ↦ ι (∑' M, a M * b (N - M)) * z N) (f * g) ∧
      ∀ N, HasSum (fun M ↦ a M * b (N - M)) (∑' M, a M * b (N - M)) := by
  have h := hf.mul_of_nonarchimedean' hg
  rw [← eConv.symm.hasSum_iff] at h
  have e : ∀ N M : ℤ, ((fun p : ℤ × ℤ ↦ ι (a p.1) * z p.1 * (ι (b p.2) * z p.2)) ∘ eConv.symm)
      (N, M) = ι (a M * b (N - M)) * z N := fun N M ↦ by
    simp only [Function.comp_apply, eConv, Equiv.coe_fn_symm_mk, map_mul]
    rw [show (z N : ZR K) = z M * z (N - M) by rw [← z_add]; congr 1; ring]
    ring
  have hs : ∀ N, HasSum (fun M ↦ a M * b (N - M)) (∑' M, a M * b (N - M)) := fun N ↦ by
    have h1 := h.summable.prod_factor N
    simp_rw [e] at h1
    have h2 := hasSum_CT (h1.hasSum.mul_right (z (-N)))
    simp only [CT_ι_z_z, ↓reduceIte] at h2
    exact h2.summable.hasSum
  refine ⟨h.prod_fiberwise fun N ↦ ?_, hs⟩
  simp_rw [e]
  exact ((hs N).map ι continuous_ι).mul_right (z N)

/-- The coefficients of a Laurent expansion tend to `0`: for each power of `s`, all but finitely
many of them vanish. -/
lemma coeff_eventually_zero {c : ℤ → K⟦X⟧} {f : ZR K} (h : HasSum (fun M ↦ ι (c M) * z M) f)
    (n : ℕ) : ∀ᶠ M in cofinite, coeff n (c M) = 0 := by
  have ht := h.summable.tendsto_cofinite_zero
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at ht
  filter_upwards [ht n] with M hM
  have e : coeff n (ι (c M) * z M) =
      LaurentPolynomial.C (coeff n (c M)) * LaurentPolynomial.T M := by
    simp [ι, z, PowerSeries.coeff_map]
  rw [e, map_zero] at hM
  have h3 := congrArg (· * LaurentPolynomial.T (-M)) hM
  simp only [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one, zero_mul] at h3
  simpa using congrArg (fun p : LaurentPolynomial K ↦ p.coeff 0) h3

/-! ## `Θ₀·E = Σ_M τ(M)z^M` -/

/-- The coefficients of `Θ₀ = (Q)∞(z⁻²; Q)∞(Qz²; Q)∞`: `(−1)ʲQ^{j(j+1)/2}` at `z^{2j}`. -/
noncomputable def θ0c (i : ℤ) : K⟦X⟧ :=
  if Even i then ((i / 2).negOnePow : K⟦X⟧) * X ^ (2 * tri (i / 2)) else 0

lemma hasSum_Θ₀ : HasSum (fun i : ℤ ↦ ι (θ0c i) * z i) (Θ₀ : ZR K) := by
  have hinj : Function.Injective (fun j : ℤ ↦ 2 * j) := fun a b h ↦ by simpa using h
  refine (hinj.hasSum_iff fun i hi ↦ ?_).mp ?_
  · have : ¬ Even i := fun ⟨r, hr⟩ ↦ hi ⟨r, by simp only; omega⟩
    simp [θ0c, this]
  · convert hasSum_σ (K := K) using 1
    funext j
    simp only [Function.comp_apply, θ0c, even_two_mul, ↓reduceIte, σ, map_mul, map_intCast,
      Q_pow, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma τ_ne_imp (M : ℤ) (n : ℕ) (h : coeff n (τ M : K⟦X⟧) ≠ 0) :
    -(3 * (n : ℤ) + 5) ≤ M ∧ M ≤ 3 * n + 3 := by
  unfold τ at h
  split_ifs at h with h3
  · simp at h
  · have hk : coeff n ((X : K⟦X⟧) ^ (M * (M + 2) / 3).toNat) ≠ 0 := by
      rcases Int.units_eq_one_or ((M / 3).negOnePow) with e | e <;> rw [e] at h <;> simpa using h
    rw [coeff_X_pow] at hk
    split_ifs at hk with hn
    · generalize hP : M * (M + 2) = P at hn
      have h4 : P ≤ 3 * n + 2 := by omega
      rw [← hP] at h4
      constructor <;> nlinarith
    · simp at hk

/-- **Lemma P123** in the form used here: `Θ₀(z)E(z) = Σ_M τ(M)z^M`. -/
theorem hasSum_U : HasSum (fun M : ℤ ↦ ι (τ M) * z M) (Θ₀ * E : ZR K) := by
  obtain ⟨hc, -⟩ := hasSum_mul_z (hasSum_Θ₀ (K := K)) hasSum_E_coeff
  set c : ℤ → K⟦X⟧ := fun N ↦ ∑' M, θ0c M * (X ^ (N - M).natAbs * Eco (N - M).natAbs)
  suffices e : c = τ by rw [← e]; exact hc
  have hdiff : ∀ M, c M - c (M - 2) = τ M - τ (M - 2) := fun M ↦ by
    have h1 := (lemmaP123_ii (K := K) (-M)).1
    have e1 : (τ (-M) : K⟦X⟧) = -τ (M - 2) := by rw [show -M = -(M - 2) - 2 by ring, τ_neg]
    have e3 : (θN (-M) : K⟦X⟧) = CT ((Θ₀ * E) * z (-M)) - CT ((Θ₀ * E) * z (-(M - 2))) := by
      rw [θN, Θ_eq, ← map_sub]; congr 1
      rw [show -(M - 2) = 2 + -M by ring, z_add]; ring
    rw [e3, e1, τ_neg, CT_of_hasSum hc, CT_of_hasSum hc] at h1
    linear_combination h1
  have hper : ∀ M (j : ℕ), c M - τ M = c (M + 2 * j) - τ (M + 2 * j) := fun M j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih]
      have := hdiff (M + 2 * ((j : ℤ) + 1))
      rw [show M + 2 * ((j : ℤ) + 1) - 2 = M + 2 * (j : ℤ) by ring] at this
      push_cast
      linear_combination -this
  funext M
  rw [← sub_eq_zero]
  ext n
  have hτ : ∀ᶠ N in cofinite, coeff n (τ N : K⟦X⟧) = 0 := by
    refine (Set.Finite.subset (Set.finite_Icc (-(3 * (n : ℤ) + 5)) (3 * n + 3)) ?_)
    intro N hN
    exact τ_ne_imp N n hN
  have hinj : Function.Injective (fun j : ℕ ↦ M + 2 * (j : ℤ)) := fun a b h ↦ by
    simp only at h; omega
  have ht : Tendsto (fun j : ℕ ↦ M + 2 * (j : ℤ)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  obtain ⟨j, hj1, hj2⟩ := (ht.eventually ((coeff_eventually_zero hc n).and hτ)).exists
  rw [hper M j, map_sub, hj1, hj2, sub_zero, map_zero]

/-! ## The coordinates `t = sz`: coefficients `X^{−N}·[z^N]` in `K((s))` -/

/-- `K[[s]] → K((s))`. -/
noncomputable abbrev lc : K⟦X⟧ →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K

/-- `s` in `K((s))`. -/
noncomputable abbrev ξ : K⸨X⸩ := lc (X : K⟦X⟧)

lemma ξ_ne : (ξ : K⸨X⸩) ≠ 0 := by
  simp [ξ, lc, HahnSeries.ofPowerSeries_X]

lemma lc_X_pow (k : ℕ) : lc ((X : K⟦X⟧) ^ k) = (ξ : K⸨X⸩) ^ (k : ℤ) := by
  rw [map_pow, zpow_natCast]

lemma ξ_mul (a b : ℤ) : (ξ : K⸨X⸩) ^ a * ξ ^ b = ξ ^ (a + b) := (zpow_add₀ ξ_ne a b).symm

/-- The coefficients of `E` (Lemma P214 (i)). -/
noncomputable def eK (n : ℤ) : K⟦X⟧ := X ^ n.natAbs * Eco n.natAbs

lemma eK_neg (n : ℤ) : (eK (-n) : K⟦X⟧) = eK n := by simp [eK]

/-- The coefficients of `E` in the coordinate `t = sz`. -/
noncomputable def ε (n : ℤ) : K⸨X⸩ := ξ ^ (-n) * lc (eK n)

lemma ε_nat (k : ℕ) : (ε (k : ℤ) : K⸨X⸩) = lc (Eco k) := by
  rw [ε, eK, map_mul, lc_X_pow, ← mul_assoc, ξ_mul, Int.natAbs_natCast]
  simp

lemma ε_neg (k : ℕ) : (ε (-(k : ℤ)) : K⸨X⸩) = ξ ^ (2 * (k : ℤ)) * lc (Eco k) := by
  rw [ε, eK, map_mul, lc_X_pow, ← mul_assoc, ξ_mul, Int.natAbs_neg, Int.natAbs_natCast]
  congr 2; ring

/-- `ε_n + Q^{n+1}ε_{n+1} = 1/(Q)∞²` for every integer `n`: the recurrence
`S(i) = 1 − Q^{i+1}S(i + 1)`. -/
lemma ε_rec (n : ℤ) : lc (PQ : K⟦X⟧) * lc PQ * (ε n + ξ ^ (2 * (n + 1)) * ε (n + 1)) = 1 := by
  have hS : ∀ i : ℕ, lc (PQ : K⟦X⟧) * lc PQ * lc (Eco i) +
      ξ ^ (2 * ((i : ℤ) + 1)) * (lc (PQ : K⟦X⟧) * lc PQ * lc (Eco (i + 1))) = 1 := fun i ↦ by
    have h := congrArg lc (Sth_rec (K := K) i)
    simp only [Sth, map_mul, map_sub, map_one] at h
    rw [lc_X_pow] at h
    push_cast at h
    linear_combination h
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, ε_nat, ε_nat]
    have := hS k
    push_cast at this ⊢
    linear_combination this
  · rcases k with _ | m
    · rw [show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by simp,
        show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by simp, ε_nat, ε_nat]
      have := hS 0
      push_cast at this ⊢
      linear_combination this
    · rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, ε_neg, ε_neg]
      have := hS m
      have e2 : (ξ : K⸨X⸩) ^ (2 * -(m : ℤ)) * ξ ^ (2 * (m : ℤ)) = 1 := by
        rw [ξ_mul]; simp
      push_cast at this ⊢
      linear_combination this + lc (PQ : K⟦X⟧) * lc PQ * lc (Eco m) * e2

/-- The coefficients of `U = Θ₀E` in the coordinate `t = sz`. -/
noncomputable def uT (M : ℤ) : K⸨X⸩ := ξ ^ (-M) * lc (τ M)

lemma uT_three (j : ℤ) : (uT (3 * j) : K⸨X⸩) = (j.negOnePow : K⸨X⸩) * ξ ^ (3 * j ^ 2 - j) := by
  have h1 : (3 * j) % 3 ≠ 2 := by omega
  have h2 : 3 * j * (3 * j + 2) / 3 = j * (3 * j + 2) := by
    rw [show 3 * j * (3 * j + 2) = 3 * (j * (3 * j + 2)) by ring, Int.mul_ediv_cancel_left _
      (by norm_num)]
  have h3 : 0 ≤ j * (3 * j + 2) := by
    rcases le_or_gt 0 j with h | h <;> nlinarith
  simp only [uT, τ, h1, ↓reduceIte, h2, Int.mul_ediv_cancel_left _ (show (3 : ℤ) ≠ 0 by norm_num),
    map_mul, map_intCast, lc_X_pow, Int.toNat_of_nonneg h3]
  rw [mul_left_comm, ξ_mul]
  congr 2; ring

lemma uT_three_one (j : ℤ) :
    (uT (3 * j + 1) : K⸨X⸩) = (j.negOnePow : K⸨X⸩) * ξ ^ (3 * j ^ 2 + j) := by
  have h1 : (3 * j + 1) % 3 ≠ 2 := by omega
  have h2 : (3 * j + 1) * (3 * j + 1 + 2) / 3 = (3 * j + 1) * (j + 1) := by
    rw [show (3 * j + 1) * (3 * j + 1 + 2) = 3 * ((3 * j + 1) * (j + 1)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have h4 : (3 * j + 1) / 3 = j := by omega
  have h3 : 0 ≤ (3 * j + 1) * (j + 1) := by
    rcases le_or_gt 0 j with h | h <;> nlinarith
  simp only [uT, τ, h1, ↓reduceIte, h2, h4, map_mul, map_intCast, lc_X_pow,
    Int.toNat_of_nonneg h3]
  rw [mul_left_comm, ξ_mul]
  congr 2; ring

lemma uT_three_two (j : ℤ) : (uT (3 * j + 2) : K⸨X⸩) = 0 := by
  have h1 : (3 * j + 2) % 3 = 2 := by omega
  simp [uT, τ, h1]

/-- `u_M = −Q^{M−2}u_{M−3}`. -/
lemma uT_rec (M : ℤ) : (uT M : K⸨X⸩) = -(ξ ^ (2 * (M - 2)) * uT (M - 3)) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ M = 3 * j + r :=
    ⟨M / 3, M % 3, by omega, by omega⟩
  have hs : ((j - 1).negOnePow : K⸨X⸩) = -(j.negOnePow : K⸨X⸩) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one]; push_cast; ring
  rcases hr with rfl | rfl | rfl
  · rw [add_zero, show 3 * j - 3 = 3 * (j - 1) by ring, uT_three, uT_three, hs]
    rw [neg_mul, mul_neg, neg_neg, mul_left_comm, ξ_mul]
    congr 2; ring
  · rw [show 3 * j + 1 - 3 = 3 * (j - 1) + 1 by ring, uT_three_one, uT_three_one, hs]
    rw [neg_mul, mul_neg, neg_neg, mul_left_comm, ξ_mul]
    congr 2; ring
  · rw [show 3 * j + 2 - 3 = 3 * (j - 1) + 2 by ring, uT_three_two, uT_three_two]
    simp

/-- `Σ_M u_M = 2(Q)∞`: Euler's pentagonal number theorem, twice. -/
lemma hasSum_uT : HasSum (uT (K := K)) (2 * lc PQ) := by
  have hP : HasSum (fun k : ℤ ↦ (k.negOnePow : K⸨X⸩) * ξ ^ (2 * (pentagonal k : ℤ)))
      (lc (PQ : K⟦X⟧)) := by
    have h := RS.hasSum_coe (hasSum_qPochhammerInf_self (q := (X : K⟦X⟧) ^ 2)
      ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 2).mpr (by norm_num)))
    convert h using 1
    swap; · rfl
    funext k
    rw [Units.smul_def, zsmul_eq_mul, ← pow_mul]
    simp only [map_mul, map_intCast]
    rw [show (HahnSeries.ofPowerSeries ℤ K) ((X : K⟦X⟧) ^ (2 * pentagonal k)) =
      lc ((X : K⟦X⟧) ^ (2 * pentagonal k)) from rfl, lc_X_pow]
    push_cast; rfl
  set g : ℤ ⊕ ℤ → ℤ := Sum.elim (fun j ↦ 3 * j) (fun j ↦ 3 * j + 1) with hg
  have hinj : Function.Injective g := by
    rintro (a | a) (b | b) h <;> simp only [hg, Sum.elim_inl, Sum.elim_inr] at h
    · congr 1; omega
    · omega
    · omega
    · congr 1; omega
  have hzero : ∀ M ∉ Set.range g, (uT M : K⸨X⸩) = 0 := by
    intro M hM
    simp only [Set.mem_range, not_exists] at hM
    obtain ⟨j, r, hr, rfl⟩ : ∃ j r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ M = 3 * j + r :=
      ⟨M / 3, M % 3, by omega, by omega⟩
    rcases hr with rfl | rfl | rfl
    · exact absurd (by simp [hg]) (hM (Sum.inl j))
    · exact absurd (by simp [hg]) (hM (Sum.inr j))
    · exact uT_three_two j
  refine (hinj.hasSum_iff hzero).mp ?_
  rw [two_mul]
  refine HasSum.sum ?_ ?_
  · convert hP using 1
    funext j
    simp only [Function.comp_apply, hg, Sum.elim_inl, uT_three]
    congr 2
    rw [two_mul_natCast_pentagonal]; ring
  · have hP' := (Equiv.neg ℤ).hasSum_iff.mpr hP
    convert hP' using 1
    funext j
    simp only [Function.comp_apply, hg, Sum.elim_inr, uT_three_one, Equiv.neg_apply,
      Int.negOnePow_neg]
    congr 2
    rw [two_mul_natCast_pentagonal_neg]; ring

/-! ## `W = Θ₀E²` and `F = L(sz) − L(s/z)` -/

/-- The coefficients of `W = Θ₀(z)E(z)²`. -/
noncomputable def wc (N : ℤ) : K⟦X⟧ := ∑' M, τ M * eK (N - M)

lemma hasSum_W_wc : HasSum (fun N ↦ ι (wc N) * z N) (Θ₀ * E * E : ZR K) ∧
    ∀ N, HasSum (fun M ↦ τ M * eK (N - M)) (wc (K := K) N) :=
  hasSum_mul_z hasSum_U hasSum_E_coeff

/-- `z ↦ 1/z`: `[z^{−K}]W = −[z^{K−2}]W`. -/
lemma wc_neg (K' : ℤ) : (wc (-K') : K⟦X⟧) = -wc (K' - 2) := by
  have h := (((Equiv.neg ℤ).trans (Equiv.subRight (2 : ℤ))).hasSum_iff).mpr
    ((hasSum_W_wc (K := K)).2 (-K'))
  refine h.unique ?_
  convert ((hasSum_W_wc (K := K)).2 (K' - 2)).neg using 1
  funext M
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [τ_neg, show -K' - (-M - 2) = -(K' - 2 - M) by ring, eK_neg]
  ring

noncomputable def wT (N : ℤ) : K⸨X⸩ := ξ ^ (-N) * lc (wc N)

lemma hasSum_wT (N : ℤ) : HasSum (fun M ↦ uT M * ε (N - M)) (wT (K := K) N) := by
  have h := (RS.hasSum_coe ((hasSum_W_wc (K := K)).2 N)).mul_left ((ξ : K⸨X⸩) ^ (-N))
  convert h using 1
  swap; · rfl
  funext M
  simp only [uT, ε, map_mul]
  rw [show (HahnSeries.ofPowerSeries ℤ K) (τ M) = lc (τ M) from rfl,
    show (HahnSeries.ofPowerSeries ℤ K) (eK (N - M)) = lc (eK (N - M)) from rfl]
  have : (ξ : K⸨X⸩) ^ (-M) * ξ ^ (-(N - M)) = ξ ^ (-N) := by rw [ξ_mul]; congr 1; ring
  linear_combination (lc (τ M) * lc (eK (N - M))) * this

lemma lc_PQ_ne : lc (PQ : K⟦X⟧) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  intro h
  simpa [h] using (PQ_mul_bInv (K := K))

/-- `w_N − Q^{N−1}w_{N−2} = 2/(Q)∞`. -/
lemma wT_rec (N : ℤ) : lc (PQ : K⟦X⟧) * (wT N - ξ ^ (2 * (N - 1)) * wT (N - 2)) = 2 := by
  have hA := hasSum_wT (K := K) N
  have hB : HasSum (fun M ↦ uT M * (ξ ^ (2 * (N - M + 1)) * ε (N - M + 1)))
      (-(ξ ^ (2 * (N - 1)) * wT (K := K) (N - 2))) := by
    have h := ((Equiv.subRight (3 : ℤ)).hasSum_iff.mpr (hasSum_wT (K := K) (N - 2))).mul_left
      (-(ξ : K⸨X⸩) ^ (2 * (N - 1)))
    convert h using 1
    · funext M
      simp only [Function.comp_apply, Equiv.subRight_apply]
      rw [uT_rec M, show N - 2 - (M - 3) = N - M + 1 by ring]
      have : (ξ : K⸨X⸩) ^ (2 * (M - 2)) * ξ ^ (2 * (N - M + 1)) = ξ ^ (2 * (N - 1)) := by
        rw [ξ_mul]; congr 1; ring
      linear_combination (-(uT (M - 3) * ε (N - M + 1))) * this
    · ring
  have hC := (hA.add hB).mul_left (lc (PQ : K⟦X⟧) * lc PQ)
  have e : (fun M ↦ lc (PQ : K⟦X⟧) * lc PQ * (uT M * ε (N - M) +
      uT M * (ξ ^ (2 * (N - M + 1)) * ε (N - M + 1)))) = uT := by
    funext M
    have := ε_rec (K := K) (N - M)
    linear_combination uT M * this
  rw [e] at hC
  have h := hC.unique hasSum_uT
  apply mul_left_cancel₀ (lc_PQ_ne (K := K))
  linear_combination h

/-- `L(s/z) = Σ_n γ_n s^n z^{−n}`. -/
noncomputable def Lszi : ZR K := ∑' n : ℕ, ι (γ n) * z (-(n : ℤ)) * X ^ n

/-- The coefficients of `F = L(sz) − L(s/z)`: `s^Nγ_N` at `z^N`, `−s^Nγ_N` at `z^{−N}`. -/
noncomputable def fK (N : ℤ) : K⟦X⟧ :=
  if 0 ≤ N then X ^ N.natAbs * γ N.natAbs else -(X ^ N.natAbs * γ N.natAbs)

lemma fK_neg (N : ℤ) : (fK (-N) : K⟦X⟧) = -fK N := by
  rcases lt_trichotomy N 0 with h | rfl | h
  · simp only [fK, show (0 : ℤ) ≤ -N by omega, show ¬ (0 : ℤ) ≤ N by omega, ↓reduceIte,
      Int.natAbs_neg, neg_neg]
  · simp [fK, V152.γ_zero]
  · simp only [fK, show ¬ (0 : ℤ) ≤ -N by omega, show (0 : ℤ) ≤ N by omega, ↓reduceIte,
      Int.natAbs_neg]

lemma hasSum_F : HasSum (fun N ↦ ι (fK N) * z N) (Lsz - Lszi : ZR K) := by
  have h1 : HasSum (fun N : ℤ ↦ ι (if 0 ≤ N then X ^ N.natAbs * γ N.natAbs else 0) * z N)
      (Lsz : ZR K) := by
    refine (Nat.cast_injective.hasSum_iff fun N hN ↦ ?_).mp ?_
    · have : ¬ 0 ≤ N := fun h ↦ hN ⟨N.toNat, show ((N.toNat : ℕ) : ℤ) = N by omega⟩
      simp [this]
    · convert hasSum_Lsz (K := K) using 1
      funext n
      simp only [Function.comp_apply, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, map_mul,
        map_pow, ι_X]
      ring
  have h2 : HasSum (fun N : ℤ ↦ ι (if N ≤ 0 then X ^ N.natAbs * γ N.natAbs else 0) * z N)
      (Lszi : ZR K) := by
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) := fun a b h ↦ by simpa using h
    have hs : Summable (fun n : ℕ ↦ ι (γ n) * z (-(n : ℤ)) * (X : ZR K) ^ n) :=
      PowerSeries.DiscreteTopology.summable_mul_pow (f := fun n ↦ ι (γ n) * z (-(n : ℤ)))
    refine (hinj.hasSum_iff fun N hN ↦ ?_).mp ?_
    · have : ¬ N ≤ 0 := fun h ↦ hN ⟨N.natAbs, show -((N.natAbs : ℕ) : ℤ) = N by omega⟩
      simp [this]
    · convert hs.hasSum using 1
      swap; · rfl
      funext n
      simp only [Function.comp_apply, Left.neg_nonpos_iff, Nat.cast_nonneg, ↓reduceIte,
        Int.natAbs_neg, Int.natAbs_natCast, map_mul, map_pow, ι_X]
      ring
  convert h1.sub h2 using 1
  funext N
  rw [← sub_mul, ← map_sub]
  congr 2
  rcases lt_trichotomy N 0 with h | rfl | h
  · simp [fK, show ¬ 0 ≤ N by omega, show N ≤ 0 by omega]
  · simp [fK, V152.γ_zero]
  · simp [fK, show 0 ≤ N by omega, show ¬ N ≤ 0 by omega]

/-! ## The uniqueness argument -/

noncomputable def φT (N : ℤ) : K⸨X⸩ := ξ ^ (-N) * lc (fK N)

lemma φT_nat (k : ℕ) : (φT (k : ℤ) : K⸨X⸩) = lc (γ k) := by
  simp only [φT, fK, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, map_mul, lc_X_pow]
  rw [← mul_assoc, ξ_mul]; simp

lemma φT_neg (N : ℤ) : (φT (-N) : K⸨X⸩) = -(ξ ^ (2 * N) * φT N) := by
  simp only [φT, fK_neg, map_neg, neg_neg]
  rw [← mul_assoc, ξ_mul]; ring_nf

lemma φT_neg_nat (k : ℕ) : (φT (-(k : ℤ)) : K⸨X⸩) = -(ξ ^ (2 * (k : ℤ)) * lc (γ k)) := by
  rw [φT_neg, φT_nat]

/-- `φ_{N+2} − Q^Nφ_N = 2`: the recurrence `γ_{n+2} = Qⁿγ_n + 2`. -/
lemma φT_rec (N : ℤ) : (φT (N + 2) : K⸨X⸩) - ξ ^ (2 * N) * φT N = 2 := by
  have hγ : ∀ k : ℕ, lc (γ (k + 2) : K⟦X⟧) = ξ ^ (2 * (k : ℤ)) * lc (γ k) + 2 := fun k ↦ by
    rw [V152.γ_rec, map_add, map_mul, lc_X_pow, map_ofNat]; push_cast; ring_nf
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring, φT_nat, φT_nat, hγ]; ring
  · rcases k with _ | _ | m
    · rw [show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by simp, show ((0 : ℕ) : ℤ) + 2 = ((2 : ℕ) : ℤ) by
        simp, φT_nat, φT_nat, hγ 0]; ring
    · rw [show -((0 + 1 : ℕ) : ℤ) + 2 = ((1 : ℕ) : ℤ) by simp, φT_nat, φT_neg_nat, V152.γ_one,
        map_one]
      have : (ξ : K⸨X⸩) ^ (2 * -((0 + 1 : ℕ) : ℤ)) * ξ ^ (2 * ((0 + 1 : ℕ) : ℤ)) = 1 := by
        rw [ξ_mul]; simp
      linear_combination this
    · rw [show -((m + 1 + 1 : ℕ) : ℤ) + 2 = -(m : ℤ) by push_cast; ring, φT_neg_nat, φT_neg_nat,
        hγ]
      have : (ξ : K⸨X⸩) ^ (2 * -((m + 1 + 1 : ℕ) : ℤ)) * ξ ^ (2 * ((m + 1 + 1 : ℕ) : ℤ)) = 1 := by
        rw [ξ_mul, show 2 * -((m + 1 + 1 : ℕ) : ℤ) + 2 * ((m + 1 + 1 : ℕ) : ℤ) = 0 by ring,
          zpow_zero]
      linear_combination (ξ ^ (2 * (m : ℤ)) * lc (γ m) + 2) * this

lemma wT_neg (K' : ℤ) : (wT (-K') : K⸨X⸩) = -(ξ ^ (2 * (K' - 1)) * wT (K' - 2)) := by
  simp only [wT, wc_neg, map_neg, neg_neg]
  rw [← mul_assoc, ξ_mul]; ring_nf

/-- `d_N = (Q)∞·w_{N−1} − φ_N` vanishes. -/
lemma dT_eq_zero (h2 : (2 : K) ≠ 0) (N : ℤ) :
    lc (PQ : K⟦X⟧) * wT (N - 1) - φT N = 0 := by
  set d : ℤ → K⸨X⸩ := fun N ↦ lc (PQ : K⟦X⟧) * wT (N - 1) - φT N with hd
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [show (2 : K⸨X⸩) = HahnSeries.C 2 by rw [map_ofNat], Ne,
      map_eq_zero_iff _ HahnSeries.C_injective]
    exact h2
  have drec : ∀ N, d (N + 2) = ξ ^ (2 * N) * d N := fun N ↦ by
    have h1 := wT_rec (K := K) (N + 1)
    have h3 := φT_rec (K := K) N
    rw [show N + 1 - 1 = N by ring, show N + 1 - 2 = N - 1 by ring] at h1
    simp only [hd, show N + 2 - 1 = N + 1 by ring]
    linear_combination h1 - h3
  have dneg : ∀ N, d (-N) = -(ξ ^ (2 * N) * d N) := fun N ↦ by
    have h1 := wT_neg (K := K) (N + 1)
    rw [show N + 1 - 1 = N by ring, show N + 1 - 2 = N - 1 by ring] at h1
    simp only [hd, show -N - 1 = -(N + 1) by ring, h1, φT_neg]
    ring
  have d0 : d 0 = 0 := by
    have := dneg 0
    simp only [neg_zero, mul_zero, zpow_zero, one_mul] at this
    have h : (2 : K⸨X⸩) * d 0 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h).resolve_left h2'
  have d1 : d 1 = 0 := by
    have ha := drec (-1)
    have hb := dneg 1
    rw [show (-1 : ℤ) + 2 = 1 by norm_num] at ha
    rw [hb] at ha
    have e : (ξ : K⸨X⸩) ^ (2 * (-1 : ℤ)) * ξ ^ (2 * (1 : ℤ)) = 1 := by rw [ξ_mul]; simp
    have h : (2 : K⸨X⸩) * d 1 = 0 := by linear_combination ha - d 1 * e
    exact (mul_eq_zero.mp h).resolve_left h2'
  have hnat : ∀ n : ℕ, d n = 0 ∧ d (n + 1) = 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨d0, by simpa using d1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := drec n
      rw [ih.1, mul_zero] at this
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, this]
  change d N = 0
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · exact (hnat k).1
  · rw [dneg, (hnat k).1, mul_zero, neg_zero]

/-! ## Lemma P216 and Lemma P217 (a) -/

/-- `s(Q)∞·z·Θ₀(z)E(z)² = L(sz) − L(s/z)`. -/
theorem kronecker_Θ₀ (h2 : (2 : K) ≠ 0) :
    ι (X * PQ) * z 1 * (Θ₀ * E * E) = (Lsz - Lszi : ZR K) := by
  have hc : ∀ N, (X * PQ * wc (N - 1) : K⟦X⟧) = fK N := fun N ↦ by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have h := dT_eq_zero (K := K) h2 N
    simp only [wT, φT] at h
    change lc (X * PQ * wc (N - 1)) = lc (fK N)
    have e1 : (ξ : K⸨X⸩) ^ N * ξ ^ (-(N - 1)) = lc (X : K⟦X⟧) := by rw [ξ_mul]; simp
    have e2 : (ξ : K⸨X⸩) ^ N * ξ ^ (-N) = 1 := by rw [ξ_mul]; simp
    simp only [map_mul]
    linear_combination (ξ : K⸨X⸩) ^ N * h - lc (PQ : K⟦X⟧) * lc (wc (N - 1)) * e1 +
      lc (fK N) * e2
  have h := (hasSum_W_wc (K := K)).1.mul_left (ι (X * PQ) * z 1)
  rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at h
  refine h.unique ?_
  convert hasSum_F (K := K) using 1
  funext N
  simp only [Function.comp_apply, Equiv.subRight_apply, ← hc, map_mul]
  rw [show (z N : ZR K) = z 1 * z (N - 1) by rw [← z_add]; congr 1; ring]
  ring

/-- **Lemma P216** (v201): `Θ(z)·E(z)² = (z⁻¹ − z)·(L(sz) − L(s/z))/(s·(Q)∞)`.

Scope: in `K[z, z⁻¹][[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, multiplied out by `s(Q)∞`;
`L(sz) = Σ_n γ_n sⁿzⁿ` (`Lsz`), `L(s/z) = Σ_n γ_n sⁿz⁻ⁿ` (`Lszi`). The proof is formal and does
not use Kronecker's formula or Ramanujan's `₁ψ₁` (see the module docstring): `Θ₀E = Σ τ(M)z^M`
(Lemma P123 of v148), recurrences of the coefficients in the coordinate `t = sz`, Euler's
pentagonal number theorem, and the symmetry `z ↦ 1/z`.

[formalises: v201 Lemma P216] -/
theorem lemmaP216 (h2 : (2 : K) ≠ 0) :
    ι (X * PQ) * (Θ * E * E) = (z (-1) - z 1) * (Lsz - Lszi : ZR K) := by
  rw [← kronecker_Θ₀ h2, Θ_eq]
  have e1 : (z (-1) * z 1 : ZR K) = 1 := by rw [← z_add]; simp [z_zero]
  have e2 : (z 1 * z 1 : ZR K) = z 2 := by rw [← z_add]; norm_num
  linear_combination (-(ι (X * PQ) * Θ₀ * E * E)) * e1 + (ι (X * PQ) * Θ₀ * E * E) * e2

lemma CT_z_term (k i j : ℤ) (a b : K⟦X⟧) (n m : ℕ) :
    CT (z k * (ι a * z i * X ^ n * (ι b * z j * X ^ m))) =
      if k + i + j = 0 then a * b * X ^ (n + m) else 0 := by
  rw [show (z k * (ι a * z i * X ^ n * (ι b * z j * X ^ m)) : ZR K) =
      ι (a * b * X ^ (n + m)) * z (k + i + j) by
    rw [z_add, z_add, map_mul, map_mul, map_pow, ι_X, pow_add]; ring, CT_ι_mul_z]

lemma CT_LL (k : ℤ) (hk : k = 1 ∨ k = -1) : CT (z k * (Lsz * Lsz) : ZR K) = 0 := by
  have h1 := hasSum_CT (((hasSum_Lsz (K := K)).mul_of_nonarchimedean'
    (hasSum_Lsz (K := K))).mul_left (z k))
  simp only [CT_z_term] at h1
  refine h1.unique ?_
  convert hasSum_zero using 1
  funext p
  split_ifs with hp
  · rcases p with ⟨_ | n, _ | m⟩
    · simp [V152.γ_zero]
    · simp [V152.γ_zero]
    · simp [V152.γ_zero]
    · push_cast at hp; omega
  · rfl

lemma hasSum_Lszi : HasSum (fun n : ℕ ↦ ι (γ n) * z (-(n : ℤ)) * X ^ n) (Lszi : ZR K) := by
  have hs : Summable (fun n : ℕ ↦ ι (γ n) * z (-(n : ℤ)) * (X : ZR K) ^ n) :=
    PowerSeries.DiscreteTopology.summable_mul_pow (f := fun n ↦ ι (γ n) * z (-(n : ℤ)))
  exact hs.hasSum

lemma hasSum_LszI : HasSum (fun p : ℕ × ℕ ↦ ι (γ p.1) * z (-(p.1 : ℤ)) * X ^ p.1 *
    (ι (γ p.2) * z p.2 * X ^ p.2)) (Lszi * Lsz : ZR K) := by
  have h := (hasSum_Lszi (K := K)).mul_of_nonarchimedean' (hasSum_Lsz (K := K))
  exact h

lemma CT_IL_sym : CT (z (-1) * (Lszi * Lsz) : ZR K) = CT (z 1 * (Lszi * Lsz)) := by
  have h1 := hasSum_CT ((hasSum_LszI (K := K)).mul_left (z (-1)))
  have h3 := hasSum_CT ((hasSum_LszI (K := K)).mul_left (z 1))
  rw [← (Equiv.prodComm ℕ ℕ).hasSum_iff] at h3
  refine h1.unique ?_
  convert h3 using 1
  funext p
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    CT_z_term]
  congr 1
  · apply propext; omega
  · ring

/-- `CT[Θ·E²·L(sz)] = 0`. -/
lemma CT_ΘEEL (h2 : (2 : K) ≠ 0) : CT (Θ * (E * (E * Lsz)) : ZR K) = 0 := by
  have hXP : (X * PQ : K⟦X⟧) ≠ 0 := mul_ne_zero X_ne_zero fun hP ↦ by
    simpa [hP] using (PQ_mul_bInv (K := K))
  refine (mul_eq_zero.mp (?_ : (X * PQ : K⟦X⟧) * CT (Θ * (E * (E * Lsz))) = 0)).resolve_left
    hXP
  rw [← CT_ι_mul, show (ι (X * PQ) * (Θ * (E * (E * Lsz))) : ZR K) =
    ι (X * PQ) * (Θ * E * E) * Lsz by ring, lemmaP216 h2]
  have e1 : ((z (-1) - z 1) * (Lsz - Lszi) * Lsz : ZR K) =
      z (-1) * (Lsz * Lsz) - z 1 * (Lsz * Lsz) - z (-1) * (Lszi * Lsz) + z 1 * (Lszi * Lsz) := by
    ring
  rw [e1, map_add, map_sub, map_sub, CT_LL 1 (by norm_num), CT_LL (-1) (by norm_num), CT_IL_sym]
  ring

/-- **Lemma P217 (a)** (v201): `Σ_{κ≥0} y_κ/(Q)_κ = 0`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, `y_κ = yt κ` from the constant terms in
`K[z, z⁻¹][[s]]`, the sum in the coefficientwise topology. As in v201: `Σ_κ s^κH_κ/(Q)_κ = E`,
Lemma P216, `CT[(z⁻¹ − z)L(sz)²] = 0` and the symmetry of `L(sz)L(s/z)`.

[formalises: v201 Lemma P217 (a)] -/
theorem lemmaP217_a (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ : ℕ ↦ (yt κ * Pinv κ : K⟦X⟧)) 0 := by
  have h := hasSum_CT ((((hasSum_E (K := K)).mul_right Lsz).mul_left E).mul_left Θ)
  have e : ∀ κ : ℕ, CT (Θ * (E * (ι (Pinv κ) * X ^ κ * H κ * Lsz)) : ZR K) =
      yt κ * Pinv κ := fun κ ↦ by
    rw [yt, show (Θ * (E * (ι (Pinv κ) * X ^ κ * H κ * Lsz)) : ZR K) =
      ι (Pinv κ * X ^ κ) * (Θ * (E * (H κ * Lsz))) by rw [map_mul, map_pow, ι_X]; ring,
      CT_ι_mul]
    ring
  simp only [e, CT_ΘEEL h2] at h
  exact h

/-- **Theorem 213** (v201): `y_κ = −Q^κ·A′_{−κ}` for every `κ ≥ 0`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`; `y_κ = yt κ` from the constant terms
`Q^{κ/2}·CT[Θ·E·H_κ·L(sz)]` in `K[z, z⁻¹][[s]]`, `A′_j` as `Ap` (Lemma P207 of v195). As in v201
§4: the common recurrence, the size at large `κ` (Theorem 212) and the two vanishing sums of
Lemma P217; Lemma P217 (a) through Lemma P216 (`lemmaP216`), proved here without the analytic
Kronecker formula.

[formalises: v201 Theorem 213] -/
theorem theorem213 (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (yt κ : K⟦X⟧) = -(X ^ (2 * κ) * Ap (-(κ : ℤ))) :=
  theorem213_of_P217a h2 (lemmaP217_a h2) κ

end MockTheta.ZS
