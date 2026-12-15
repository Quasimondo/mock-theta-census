module

public import MockTheta.LemmaP214
import Mathlib.Tactic

/-!
# Theorem 210 of v200: the size of `ỹ_κ`

`ỹ_κ = s^κ·CT[Θ·E·H_κ·L̃(sz)]` (`ytG γt κ`). Lemma P215 (a) is proved here for any coefficient
sequence in place of `γ` (`lemmaP215_aG`, the proof of `lemmaP215_a` unchanged); with the sizes of
Lemma P214 (ii), (iii), `e_{κ,j} = (Q)∞/(Q)_j + O(Q^κ)` and Lemma P215 (b) it gives
`Q^{−κ}ỹ_κ = κ + 2R − 2𝔇(Q) + O(Q^κ) = κ − 2𝔇(Q²) + O(Q^κ)`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- `s^κ·CT[Θ·E·H_κ·Σ c_n sⁿzⁿ]`; `ytG γ = yt`, and `ytG γt κ` is the `ỹ_κ` of v198. -/
noncomputable def ytG (c : ℕ → K⟦X⟧) (κ : ℕ) : K⟦X⟧ := X ^ κ * CT (Θ * (E * (H κ * LszG c)))

lemma FcoG_neg (c : ℕ → K⟦X⟧) (M : ℕ) (hM : 1 ≤ M) :
    (FcoG c (-(M : ℤ)) : K⟦X⟧) = X ^ M * ΨG c M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m by rw [Int.negSucc_eq]; push_cast; ring]
  rfl

/-- **Lemma P215 (a)** (v200): for `κ ≥ 1`, `(Q)∞²·η_κ = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}·e_{κ,j}·(φ(κ + 2j)
+ ψ(κ + 2j))`, here for any coefficient sequence `c` in place of `γ̃`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`; `ỹ_κ = ytG c κ` (`c = γt` is v200's),
`φ`, `ψ` as `(Q)∞²·ΦG c`, `(Q)∞²·ΨG c` (`lemmaP214_ii_iii`), stated divided by `(Q)∞²` and
multiplied by `Q^κ`, the sum in the coefficientwise topology of `K[[s]]`.

[formalises: v200 Lemma P215 (a)] -/
theorem lemmaP215_aG (c : ℕ → K⟦X⟧) (κ : ℕ) (hκ : 1 ≤ κ) : HasSum (fun j : ℕ ↦ X ^ (2 * κ) *
    ((-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) * eC κ j *
      (ΦG c (κ + 2 * j) + ΨG c (κ + 2 * j)))) (ytG c κ) := by
  set τ : ℤ → K⟦X⟧ := fun N ↦ CT (Θ (K := K) * (H κ * z N)) with hτ
  have hct : HasSum (fun N : ℤ ↦ FcoG c N * τ N) (CT (Θ * (H κ * (E * LszG c)))) := by
    have := hasSum_CT (((hasSum_ELG (K := K) c).mul_left (H κ)).mul_left Θ)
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
  have hzero : ∀ N ∉ Set.range g, FcoG c N * τ N = 0 := by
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
  set u : ℕ → K⟦X⟧ := fun j ↦ X ^ (κ + 2 * j) * ΦG c (κ + 2 * j) *
    ((-1) ^ j * X ^ (2 * j.choose 2) * eC κ j) with hu
  set v : ℕ → K⟦X⟧ := fun j ↦ X ^ (κ + 2 * j) * ΨG c (κ + 2 * j) *
    ((-1) ^ j * X ^ (2 * j.choose 2) * eC κ j) with hv
  have eu : (fun N ↦ FcoG c N * τ N) ∘ g ∘ Sum.inl = u := by
    funext j
    simp only [Function.comp_apply, hg, Sum.elim_inl, hτ, hu]
    rw [show (FcoG c ((κ + 2 * j : ℕ) : ℤ) : K⟦X⟧) = X ^ (κ + 2 * j) * ΦG c (κ + 2 * j) from rfl]
    push_cast
    rw [CT_Θ_H]
  have ev : (fun N ↦ FcoG c N * τ N) ∘ g ∘ Sum.inr = v := by
    funext j
    simp only [Function.comp_apply, hg, Sum.elim_inr, hτ, hv]
    rw [FcoG_neg c _ (by omega)]
    push_cast
    rw [CT_Θ_H_negN]
  have su : Summable u := summable_of_dvd fun j ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have sv : Summable v := summable_of_dvd fun j ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have huv : HasSum ((fun N ↦ FcoG c N * τ N) ∘ g) (∑' j, u j + ∑' j, v j) :=
    HasSum.sum (by rw [Function.comp_assoc, eu]; exact su.hasSum)
      (by rw [Function.comp_assoc, ev]; exact sv.hasSum)
  have e := h.unique huv
  have hyt : (ytG c κ : K⟦X⟧) = X ^ κ * CT (Θ * (H κ * (E * LszG c))) := by
    rw [ytG]; congr 3; ring
  rw [hyt, e]
  convert (su.hasSum.add sv.hasSum).mul_left ((X : K⟦X⟧) ^ κ) using 1
  · funext j
    simp only [hu, hv]
    have : (X : K⟦X⟧) ^ (2 * κ) * X ^ (2 * j + 2 * j.choose 2) =
        X ^ κ * (X ^ (κ + 2 * j) * X ^ (2 * j.choose 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    linear_combination ((-1 : K⟦X⟧) ^ j * eC κ j * (ΦG c (κ + 2 * j) + ΨG c (κ + 2 * j))) * this


/-- The last step of Theorem 210, as `size_of_hasSum` for Theorem 212. -/
theorem size_of_hasSum_t (k : ℕ) {W : K⟦X⟧} (hW : HasSum (fun j : ℕ ↦
    (-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) * eC (k + 1) j *
      (ΦG γt (k + 1 + 2 * j) + ΨG γt (k + 1 + 2 * j))) W) :
    ∃ c : K⟦X⟧, W = ((k + 1 : ℕ) : K⟦X⟧) + 2 * Rv - 2 * frakD + X ^ (2 * (k + 1)) * c := by
  have h1 := hW.mul_left (PQ * PQ)
  have h2 := ((hasSum_euler (K := K)).mul_left (PQ * (((k + 1 : ℕ) : K⟦X⟧) + 2 * Rv))).add
    ((hasSum_euler_deriv (K := K)).mul_left (2 * PQ))
  obtain ⟨c, hc⟩ := X_pow_dvd_of_hasSum (m := 2 * (k + 1)) (h1.sub h2) fun j ↦ by
    obtain ⟨u, hu⟩ := Φt_size (K := K) (k + 2 * j)
    obtain ⟨u', hu'⟩ := Ψt_size (K := K) (k + 1 + 2 * j)
    obtain ⟨v, hv⟩ := eC_cong (K := K) (k + 1) j (by omega)
    rw [show k + 2 * j + 1 = k + 1 + 2 * j by ring] at hu
    rw [show 2 * (k + 1 + 2 * j) = 2 * (k + 1) + 4 * j by ring, pow_add] at hu
    rw [show 2 * (k + 1 + 2 * j + 2) = 2 * (k + 1) + (4 * j + 4) by ring, pow_add] at hu'
    set U := X ^ (4 * j) * u + X ^ (4 * j + 4) * u' with hU
    have hsum : PQ * PQ * (ΦG γt (k + 1 + 2 * j) + ΨG γt (k + 1 + 2 * j)) =
        ((k + 1 + 2 * j : ℕ) : K⟦X⟧) + 2 * Rv + X ^ (2 * (k + 1)) * U := by
      rw [hU]; linear_combination hu + hu'
    refine ⟨(-1) ^ j * X ^ (2 * j + 2 * j.choose 2) * (v *
      (((k + 1 + 2 * j : ℕ) : K⟦X⟧) + 2 * Rv + X ^ (2 * (k + 1)) * U) +
        PQ * Pinv j * U), ?_⟩
    have ev : eC (k + 1) j = PQ * Pinv j + X ^ (2 * (k + 1)) * v := by
      linear_combination hv
    rw [ev]
    push_cast at hsum ⊢
    linear_combination ((-1) ^ j * X ^ (2 * j + 2 * j.choose 2) *
      (PQ * Pinv j + X ^ (2 * (k + 1)) * v)) * hsum
  refine ⟨c * bInv PQ * bInv PQ, ?_⟩
  have hb := PQ_mul_bInv (K := K)
  linear_combination (bInv PQ * bInv PQ) * hc -
    (W - (((k + 1 : ℕ) : K⟦X⟧) + 2 * Rv - 2 * frakD)) * (bInv PQ * PQ + 1) * hb

/-- **Theorem 210** (v200): `η_κ = Q^{−κ}ỹ_κ = κ − 2𝔇(Q²) + O(Q^κ)` for every `κ ≥ 1`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `ỹ_κ = ytG γt κ` from the constant terms in
`K[z, z⁻¹][[s]]`, `𝔇(Q²) = frakD2`; stated multiplied by `Q^κ`, with the error an explicit
multiple of `Q^κ`. The proof is that of v200: Lemma P215 (a) (`lemmaP215_aG`), Lemma P214
(ii)–(iv), `e_{κ,j} = (Q)∞/(Q)_j + O(Q^κ)` and Lemma P215 (b).

[formalises: v200 Theorem 210] -/
theorem theorem210 (κ : ℕ) (hκ : 1 ≤ κ) : ∃ c : K⟦X⟧,
    (ytG γt κ : K⟦X⟧) = X ^ (2 * κ) * ((κ : K⟦X⟧) - 2 * frakD2 + X ^ (2 * κ) * c) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  have hs : Summable (fun j : ℕ ↦ (-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) *
      eC (k + 1) j * (ΦG γt (k + 1 + 2 * j) + ΨG γt (k + 1 + 2 * j))) :=
    summable_of_dvd fun j ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _
  obtain ⟨c, hc⟩ := size_of_hasSum_t k hs.hasSum
  refine ⟨c, ?_⟩
  rw [(lemmaP215_aG (K := K) γt (k + 1) (by omega)).unique (hs.hasSum.mul_left _), hc,
    (lemmaP214_iv (K := K)).1]
  ring

end MockTheta.ZS
