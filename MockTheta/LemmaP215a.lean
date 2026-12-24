module

public import MockTheta.Theorem212
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The constant terms `y_κ` through the Laurent coefficients of `E·L(sz)` (v201 §3)

In `K[z, z⁻¹][[s]]`: `E(z) = Σ_{i∈ℤ} s^{|i|}·Eco |i|·zⁱ`, then
`E(z)·L(sz) = Σ_{N≥0} s^N·Φ(N)·z^N + Σ_{M≥1} s^M·Ψ(M)·z^{−M}`, and the constant terms against
`Θ·H_κ` (Lemma P126 (ii) of v149) give Lemma P215 (a) of v200 with `L` in place of `L̃`:
`Q^{−κ}y_κ = Σ_j (−1)ʲQ^{j(j+1)/2}e_{κ,j}·(Φ(κ + 2j) + Ψ(κ + 2j))` for `κ ≥ 1`. With
`size_of_hasSum` this is Theorem 212.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

lemma continuous_ι : Continuous (ι (K := K)) := PowerSeries.DiscreteTopology.continuous_map

/-- `(a, b) ↦ (a − b, min a b)`. -/
def eDiff : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  invFun q := (q.2 + q.1.toNat, q.2 + (-q.1).toNat)
  left_inv p := by obtain ⟨a, b⟩ := p; simp only [Prod.mk.injEq]; omega
  right_inv q := by obtain ⟨a, b⟩ := q; simp only [Prod.mk.injEq]; omega

/-- The Laurent coefficients of `E`: `E(z) = Σ_{i∈ℤ} s^{|i|}·Eco |i|·zⁱ`. -/
theorem hasSum_E_coeff :
    HasSum (fun i : ℤ ↦ ι (X ^ i.natAbs * Eco i.natAbs) * z i) (E : ZR K) := by
  have h1 := hasSum_bInv_qPochhammerInf (X * z 1 : ZR K) Q (isTopNil_X.mul_right _) isTopNil_Q
  have h2 := hasSum_bInv_qPochhammerInf (X * z (-1) : ZR K) Q (isTopNil_X.mul_right _)
    isTopNil_Q
  have h := h1.mul_of_nonarchimedean' h2
  rw [← eDiff.symm.hasSum_iff] at h
  unfold E
  refine h.prod_fiberwise fun i ↦ ?_
  have hE := (((hasSum_Eco (K := K) i.natAbs).mul_left (X ^ i.natAbs)).map ι
    continuous_ι).mul_right (z i)
  convert hE using 1
  funext m
  simp only [Function.comp_apply, eDiff, Equiv.coe_fn_symm_mk, map_mul, map_pow, ι_X,
    bInv_Q_poch, mul_pow, z_pow]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · simp only [Int.toNat_natCast, Int.natAbs_natCast, add_zero,
      show (-(k : ℤ)).toNat = 0 by omega]
    have ez : (z (((m + k : ℕ) : ℤ) * 1) * z ((m : ℤ) * -1) : ZR K) = z k := by
      rw [← z_add]; congr 1; push_cast; ring
    have ex : (X : ZR K) ^ (m + k) * X ^ m = X ^ k * X ^ (2 * m) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [show ((m + k : ℕ) : ℤ) * 1 = ((m + k : ℕ) : ℤ) * 1 from rfl]
    linear_combination (ι (Pinv (m + k)) * ι (Pinv m) * X ^ (m + k) * X ^ m) * ez +
      (ι (Pinv (m + k)) * ι (Pinv m) * z k) * ex
  · simp only [neg_neg, Int.toNat_natCast, Int.natAbs_neg, Int.natAbs_natCast, add_zero,
      show (-(k : ℤ)).toNat = 0 by omega]
    have ez : (z ((m : ℤ) * 1) * z (((m + k : ℕ) : ℤ) * -1) : ZR K) = z (-(k : ℤ)) := by
      rw [← z_add]; congr 1; push_cast; ring
    have ex : (X : ZR K) ^ m * X ^ (m + k) = X ^ k * X ^ (2 * m) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    linear_combination (ι (Pinv m) * ι (Pinv (m + k)) * X ^ m * X ^ (m + k)) * ez +
      (ι (Pinv m) * ι (Pinv (m + k)) * z (-(k : ℤ))) * ex

/-- The Laurent coefficients of `E·L(sz)`, divided by `s^{|N|}`... times it: `s^N·Φ(N)` at
`z^N` (`N ≥ 0`) and `s^M·Ψ(M)` at `z^{−M}`. -/
noncomputable def Fco : ℤ → K⟦X⟧
  | (n : ℕ) => X ^ n * Φ n
  | Int.negSucc m => X ^ (m + 1) * Ψ (m + 1)

lemma hasSum_Fco (N : ℤ) : HasSum (fun n : ℕ ↦
    (X : K⟦X⟧) ^ (N - n).natAbs * Eco (N - n).natAbs * (γ n * X ^ n)) (Fco N) := by
  rcases N with k | m
  · rw [← hasSum_nat_add_iff' (k + 1)]
    have ht := (hasSum_Φ_tail (K := K) k).mul_left ((X : K⟦X⟧) ^ k)
    convert ht using 1
    · funext d
      rw [show ((Int.ofNat k : ℤ) - ((d + (k + 1) : ℕ) : ℤ)).natAbs = d + 1 by
        simp only [Int.ofNat_eq_natCast]; omega,
        show k + d + 1 = d + (k + 1) by ring]
      have : (X : K⟦X⟧) ^ (d + 1) * X ^ (d + (k + 1)) = X ^ k * X ^ (2 * (d + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      linear_combination (Eco (d + 1) * γ (d + (k + 1))) * this
    · change X ^ k * Φ k - _ = _
      rw [Φ, mul_add, mul_sum]
      have hs : ∑ i ∈ range (k + 1), (X : K⟦X⟧) ^ k * (γ i * Eco (k - i)) =
          ∑ i ∈ range (k + 1), X ^ (Int.ofNat k - (i : ℤ)).natAbs *
            Eco (Int.ofNat k - (i : ℤ)).natAbs * (γ i * X ^ i) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [mem_range] at hn
        rw [show ((Int.ofNat k : ℤ) - (n : ℤ)).natAbs = k - n by
          simp only [Int.ofNat_eq_natCast]; omega]
        have : (X : K⟦X⟧) ^ (k - n) * X ^ n = X ^ k := by rw [← pow_add]; congr 1; omega
        linear_combination (-(Eco (k - n) * γ n)) * this
      rw [hs, add_sub_cancel_left]
  · have h := (hasSum_Ψ (K := K) (m + 1)).mul_left ((X : K⟦X⟧) ^ (m + 1))
    convert h using 1
    · funext n
      rw [show (Int.negSucc m - (n : ℤ)).natAbs = m + 1 + n by omega]
      have : (X : K⟦X⟧) ^ (m + 1 + n) * X ^ n = X ^ (m + 1) * X ^ (2 * n) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      linear_combination (Eco (m + 1 + n) * γ n) * this
    · rfl

/-- `(i, n) ↦ (i + n, n)`. -/
def eShift : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 + p.2, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- `E(z)·L(sz) = Σ_{N∈ℤ} Fco N·z^N`. -/
theorem hasSum_EL :
    HasSum (fun N : ℤ ↦ ι (Fco N) * z N) ((E : ZR K) * Lsz) := by
  have h := (hasSum_E_coeff (K := K)).mul_of_nonarchimedean' hasSum_Lsz
  rw [← eShift.symm.hasSum_iff] at h
  refine h.prod_fiberwise fun N ↦ ?_
  have hF := ((hasSum_Fco (K := K) N).map ι continuous_ι).mul_right (z N)
  convert hF using 1
  funext n
  simp only [Function.comp_apply, eShift, Equiv.coe_fn_symm_mk, map_mul, map_pow, ι_X]
  have ez : (z (N - n) * z n : ZR K) = z N := by rw [← z_add]; congr 1; ring
  linear_combination (X ^ (N - n).natAbs * ι (Eco (N - n).natAbs) * ι (γ n) * X ^ n) * ez

lemma Fco_neg (M : ℕ) (hM : 1 ≤ M) : (Fco (-(M : ℤ)) : K⟦X⟧) = X ^ M * Ψ M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m by rw [Int.negSucc_eq]; push_cast; ring]
  rfl

/-- Lemma P126 (ii) of v149 at `N = −(m + 2j)`, by the symmetry `z ↦ 1/z`. -/
lemma CT_Θ_H_negN (m j : ℕ) : CT (Θ (K := K) * (H m * z (-((m : ℤ) + 2 * j)))) =
    (-1) ^ j * X ^ (2 * j.choose 2) * eC m j := by
  rw [show -((m : ℤ) + 2 * j) = (m : ℤ) + 2 * (-(m : ℤ) - j) by ring, CT_Θ_H_gen,
    ← CT_Θ_H, CT_Θ_H_gen, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, qChoose_symm (by omega),
    show (((m - i : ℕ) : ℤ) + (-(m : ℤ) - j)) = -((i : ℤ) + j) by
      push_cast [show i ≤ m by omega]; ring,
    θc_neg]

/-- **Lemma P214 (i)** of v200 in the form used here: `E(z) = Σ_{i∈ℤ} s^{|i|}·Eco |i|·zⁱ` and
`(Q)∞²·Eco i = S(i) = Σ_j (−1)ʲQ^{j(j+1)/2 + ij}`, that is `E_i = E_{−i} = s^{|i|}S(|i|)/(Q)∞²`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, `Q^{j(j+1)/2 + ij}` written
`s^{2·C(j, 2) + 2(i+1)j}`; the whole of (i).

[formalises: v200 Lemma P214 (i)] -/
theorem lemmaP214_i :
    HasSum (fun i : ℤ ↦ ι (X ^ i.natAbs * Eco i.natAbs) * z i) (E : ZR K) ∧
    ∀ i : ℕ, HasSum (fun j : ℕ ↦
      (-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j)) (PQ * PQ * Eco i) :=
  ⟨hasSum_E_coeff, hasSum_Sth⟩

/-- **Lemma P218** (v201): with `φ_L(N) = (Q)∞²·Φ(N)` and `ψ_L(N) = (Q)∞²·Ψ(N)` the normalised
Laurent coefficients of `E(z)·L(sz)` at `z^N`, `z^{−N}` (`hasSum_EL`, `Fco`):
`φ_L(N) = 2N − 1 + 𝔇 + O(Q^{N−1})` for `N ≥ 1` (here `N = k + 1`) and `ψ_L(N) = 𝔇 + O(Q^{N+2})`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `𝔇 = frakD`, errors as explicit multiples; the
whole lemma (`ψ_L` for every `N ≥ 0`).

[formalises: v201 Lemma P218] -/
theorem lemmaP218 (k M : ℕ) :
    (X : K⟦X⟧) ^ (2 * k) ∣ PQ * PQ * Φ (k + 1) - (2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 + frakD) ∧
    (X : K⟦X⟧) ^ (2 * (M + 2)) ∣ PQ * PQ * Ψ M - frakD :=
  ⟨Φ_size k, Ψ_size M⟩

/-- **Lemma P215 (a)** of v200, with `L` in place of `L̃` (as in the proof of Theorem 212 of v201):
for `κ ≥ 1`, `Q^{−κ}y_κ = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}·e_{κ,j}·(Φ(κ + 2j) + Ψ(κ + 2j))`, where
`(Q)∞²Φ(N)`, `(Q)∞²Ψ(N)` are the `φ_L(N)`, `ψ_L(N)` of Lemma P218.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, `y_κ = yt κ`, the sum in the
coefficientwise topology of `K[[s]]` and multiplied by `Q^κ`; the variant of v200 with `L̃` is
not stated.

[formalises: v200 Lemma P215 (a, with L)] -/
theorem lemmaP215_a (κ : ℕ) (hκ : 1 ≤ κ) : HasSum (fun j : ℕ ↦ X ^ (2 * κ) *
    ((-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) * eC κ j *
      (Φ (κ + 2 * j) + Ψ (κ + 2 * j)))) (yt κ) := by
  set τ : ℤ → K⟦X⟧ := fun N ↦ CT (Θ (K := K) * (H κ * z N)) with hτ
  have hct : HasSum (fun N : ℤ ↦ Fco N * τ N) (CT (Θ * (H κ * (E * Lsz)))) := by
    have := hasSum_CT (((hasSum_EL (K := K)).mul_left (H κ)).mul_left Θ)
    convert this using 1
    funext N
    rw [hτ, CT_Θ_H_ι]
  set g : ℕ ⊕ ℕ → ℤ := Sum.elim (fun j ↦ ((κ + 2 * j : ℕ) : ℤ))
    (fun j ↦ -((κ + 2 * j : ℕ) : ℤ)) with hg
  have hinj : Function.Injective g := by
    rintro (a | a) (b | b) h <;> simp only [hg, Sum.elim_inl, Sum.elim_inr] at h
    · congr 1; omega
    · omega
    · omega
    · congr 1; omega
  have hzero : ∀ N ∉ Set.range g, Fco N * τ N = 0 := by
    intro N hN
    simp only [Set.mem_range, not_exists] at hN
    rw [hτ]
    suffices CT (Θ (K := K) * (H κ * z N)) = 0 by simp [this]
    rcases Int.even_or_odd (N - κ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · rcases le_or_gt 0 r with h0 | h0
      · exact absurd (hN (Sum.inl r.toNat)) (by simp only [hg, Sum.elim_inl]; push_cast; omega)
      rcases le_or_gt r (-(κ : ℤ)) with h1 | h1
      · exact absurd (hN (Sum.inr (-r - κ).toNat)) (by
          simp only [hg, Sum.elim_inr]; push_cast; omega)
      have := CT_Θ_H_neg (K := K) κ r h1 h0
      rwa [show (κ : ℤ) + 2 * r = N by omega] at this
    · have := CT_Θ_H_odd (K := K) κ r
      rwa [show (κ : ℤ) + 2 * r + 1 = N by omega] at this
  have h := (hinj.hasSum_iff hzero).mpr hct
  set u : ℕ → K⟦X⟧ := fun j ↦ X ^ (κ + 2 * j) * Φ (κ + 2 * j) *
    ((-1) ^ j * X ^ (2 * j.choose 2) * eC κ j) with hu
  set v : ℕ → K⟦X⟧ := fun j ↦ X ^ (κ + 2 * j) * Ψ (κ + 2 * j) *
    ((-1) ^ j * X ^ (2 * j.choose 2) * eC κ j) with hv
  have eu : (fun N ↦ Fco N * τ N) ∘ g ∘ Sum.inl = u := by
    funext j
    simp only [Function.comp_apply, hg, Sum.elim_inl, hτ, hu]
    rw [show (Fco ((κ + 2 * j : ℕ) : ℤ) : K⟦X⟧) = X ^ (κ + 2 * j) * Φ (κ + 2 * j) from rfl]
    push_cast
    rw [CT_Θ_H]
  have ev : (fun N ↦ Fco N * τ N) ∘ g ∘ Sum.inr = v := by
    funext j
    simp only [Function.comp_apply, hg, Sum.elim_inr, hτ, hv]
    rw [Fco_neg _ (by omega)]
    push_cast
    rw [CT_Θ_H_negN]
  have su : Summable u := summable_of_dvd fun j ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have sv : Summable v := summable_of_dvd fun j ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have huv : HasSum ((fun N ↦ Fco N * τ N) ∘ g) (∑' j, u j + ∑' j, v j) :=
    HasSum.sum (by rw [Function.comp_assoc, eu]; exact su.hasSum)
      (by rw [Function.comp_assoc, ev]; exact sv.hasSum)
  have e := h.unique huv
  have hyt : (yt κ : K⟦X⟧) = X ^ κ * CT (Θ * (H κ * (E * Lsz))) := by
    rw [yt]; congr 3; ring
  rw [hyt, e]
  convert (su.hasSum.add sv.hasSum).mul_left ((X : K⟦X⟧) ^ κ) using 1
  · funext j
    simp only [hu, hv]
    have : (X : K⟦X⟧) ^ (2 * κ) * X ^ (2 * j + 2 * j.choose 2) =
        X ^ κ * (X ^ (κ + 2 * j) * X ^ (2 * j.choose 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    linear_combination ((-1 : K⟦X⟧) ^ j * eC κ j * (Φ (κ + 2 * j) + Ψ (κ + 2 * j))) * this

/-- **Theorem 212** (v201): `Q^{−κ}·y_κ = 2κ − 1 − 2𝔇 + O(Q^{κ−1})` for every `κ ≥ 1`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `y_κ = yt κ` from the constant terms in
`K[z, z⁻¹][[s]]`, `𝔇 = frakD`; stated multiplied by `Q^κ`, with the error an explicit multiple
of `Q^{κ−1}`. The proof is that of v201: Lemma P215 (a) (`lemmaP215_a`), the sizes of `φ_L`,
`ψ_L` of Lemma P218 (`Φ_size`, `Ψ_size`, through Lemma P214 (i) of v200 and
`S(i) = 1 − Q^{i+1}S(i+1)`), `e_{κ,j} = (Q)∞/(Q)_j + O(Q^κ)` and Lemma P215 (b).

[formalises: v201 Theorem 212] -/
theorem theorem212 (κ : ℕ) (hκ : 1 ≤ κ) : ∃ c : K⟦X⟧,
    (yt κ : K⟦X⟧) = X ^ (2 * κ) * (2 * (κ : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * (κ - 1)) * c) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  have hs : Summable (fun j : ℕ ↦ (-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) *
      eC (k + 1) j * (Φ (k + 1 + 2 * j) + Ψ (k + 1 + 2 * j))) :=
    summable_of_dvd fun j ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _
  obtain ⟨c, hc⟩ := size_of_hasSum k hs.hasSum
  refine ⟨c, ?_⟩
  rw [(lemmaP215_a (K := K) (k + 1) (by omega)).unique (hs.hasSum.mul_left _), hc,
    show k + 1 - 1 = k by omega]

/-- **Theorem 213** (v201) with one input left as a hypothesis, Lemma P217 (a)
(`Σ_κ y_κ/(Q)_κ = 0`, from Kronecker's formula): `y_κ = −Q^κ·A′_{−κ}` for every `κ ≥ 0`. -/
theorem theorem213_of_P217a (h2 : (2 : K) ≠ 0)
    (P217a : HasSum (fun κ : ℕ ↦ (yt κ * Pinv κ : K⟦X⟧)) 0) (κ : ℕ) :
    (yt κ : K⟦X⟧) = -(X ^ (2 * κ) * Ap (-(κ : ℤ))) :=
  theorem213_of h2 theorem212 lemmaP207_iii' P217a lemmaP217_b κ

end MockTheta.ZS
