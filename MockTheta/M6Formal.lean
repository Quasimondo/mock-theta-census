module

public import MockTheta.K150W
import Mathlib.Tactic

/-!
# v108 §0 item 1: `𝒩⁻_a = ε_a(𝒜*_a u₀ + ℬ*_a u₋₁ + 𝒞*_a)` for the six components of `k = 2`

The rules of the six series `F₁(2, ℓ)`, `A₃(2, ℓ)`, `F₃(2, ℓ)` as linear functions of a sequence
`u` (`u κ` for `u_{−κ}`) are the double sums `R1 u (ℓ−1)`, `RA3 u (ℓ−1)`, `R3 u (ℓ−1)` of
v104, v105 (`m6_rule`), in `K⸨X⸩` with `Q = X`. The lattice values satisfy
`u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ` with the sequences `a`, `b` of v104 (`aSeq`, `bSeq`) and the
polynomial remainders `c_κ` (`m6_c`: `c₀ = c₁ = 0`, `c_{κ+2} = Q^{κ+2}(c_κ − 1) + Q·c_{κ+1}`);
`𝒜* = rule(a)`, `ℬ* = rule(b)`, `𝒞* = rule(c)`. Then, in `K((s))`, `Q = s²` (`X ↦ X²`, `σ₂`),

  `ε_a𝒩⁻_a = σ₂(𝒜*_a)·u₀ + σ₂(ℬ*_a)·u₋₁ + σ₂(𝒞*_a)`   (`m6_formal`),

`ε_a = −1` for `α = 5` and `+1` otherwise. Proof: the collapse (Theorems 111, 114) writes each
rule through the single sums `𝔲_±`, `𝔴_±`, `𝔳_±`, which are linear in `u`; Corollary 26 (b)
(`corollary26_b_whole`) writes these sums over the lattice values through `𝒩⁻`, and
`z₀₀z₁₀ − Q·z₀₁z₁₁ = 1` (Lemma P83) finishes.
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

noncomputable section

namespace MockTheta.M6

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.Theorem31 MockTheta.V104 MockTheta.V107
open MockTheta.V152 QSeries.Identities

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K
local notation "σ₂" => expandL (K := K) 2
local notation "𝔷" a:max b:max => expandL (K := K) 2 (zR a b)

/-! ## The remainders `c_κ` -/

/-- `c_κ` as a power series in `Q = X`: `c₀ = c₁ = 0`, `c_{κ+2} = Q^{κ+2}(c_κ − 1) + Q·c_{κ+1}`. -/
def m6_cP : ℕ → K⟦X⟧
  | 0 => 0
  | 1 => 0
  | κ + 2 => X ^ (κ + 2) * (m6_cP κ - 1) + X * m6_cP (κ + 1)

/-- The remainder `c_κ = u_{−κ} − a_κu₀ − b_κu₋₁` (v108 §0, v104), in `K⸨X⸩`, `Q = X`. -/
def m6_c (κ : ℕ) : K⸨X⸩ := 𝓛 (m6_cP κ)

lemma m6_pp_eq : (pp : K⸨X⸩) = 𝓛 X := by rw [kf_pp_sL, sL]

lemma m6_c_succ_succ (κ : ℕ) :
    m6_c (K := K) (κ + 2) = pp ^ (κ + 2) * (m6_c κ - 1) + pp * m6_c (κ + 1) := by
  simp only [m6_c, m6_cP, map_add, map_mul, map_pow, map_sub, map_one, m6_pp_eq]

lemma v_m6_c (κ : ℕ) : Valued.v (m6_c (K := K) κ) ≤ 1 := by
  rw [m6_c]; exact v_coe_le_one _

lemma aSeq_succ_succ (κ : ℕ) :
    aSeq (pp : K⸨X⸩) (κ + 2) = pp ^ (κ + 2) * aSeq pp κ + pp * aSeq pp (κ + 1) := by
  simp only [aSeq, ySeq]; ring

lemma bSeq_succ_succ (κ : ℕ) :
    bSeq (pp : K⸨X⸩) (κ + 2) = pp ^ (κ + 2) * bSeq pp κ + pp * bSeq pp (κ + 1) := by
  have hp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  simp only [bSeq, ySeq]
  rw [show ((κ + 2 : ℕ) : ℤ) - 1 = (κ + 1 : ℕ) by push_cast; ring,
    show ((κ + 1 : ℕ) : ℤ) - 1 = (κ : ℕ) by push_cast; ring, zpow_natCast, zpow_natCast]
  rcases κ with _ | κ
  · simp [ySeq]
  · rw [show ((κ + 1 : ℕ) : ℤ) - 1 = (κ : ℕ) by push_cast; ring, zpow_natCast]; ring

lemma kf_U_succ_succ (κ : ℕ) :
    kf_U (K := K) (κ + 2) = sL ^ (2 * (κ + 2)) * (kf_U κ - 1) + sL ^ 2 * kf_U (κ + 1) := by
  simp only [kf_U, uK, map_add, map_mul, map_pow, map_sub, map_one]; rfl

lemma m6_σ_pp_pow (n : ℕ) : σ₂ ((pp : K⸨X⸩) ^ n) = sL ^ (2 * n) := by
  rw [map_pow, kf_σ_pp, Qt_eq2, ← pow_mul]

/-- **`u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ`**, in `K((s))`, `Q = s²`. -/
lemma m6_U_decomp (κ : ℕ) :
    kf_U (K := K) κ = σ₂ (m6_c κ) + σ₂ (aSeq pp κ) * kf_U 0 + σ₂ (bSeq pp κ) * kf_U 1 := by
  induction κ using Nat.strong_induction_on with
  | _ κ ih =>
    match κ with
    | 0 => simp [m6_c, m6_cP, aSeq, bSeq, ySeq]
    | 1 => simp [m6_c, m6_cP, aSeq, bSeq, ySeq]
    | κ + 2 =>
      rw [kf_U_succ_succ, m6_c_succ_succ, aSeq_succ_succ, bSeq_succ_succ, ih κ (by omega),
        ih (κ + 1) (by omega)]
      simp only [map_add, map_mul, map_sub, map_one, m6_σ_pp_pow, kf_σ_pp, Qt_eq2]
      ring

/-! ## Linearity of the single sums -/

/-- A single sum `Σ_i Q^{E(i)}u_{−r(i)}/(Q)_{t(i)}` over the lattice values, in the base
`Q = s²`, is the combination of the sums over `c`, `a`, `b` in the base `Q = X`, carried by
`σ₂`. -/
lemma m6_sum_lin (E : ℕ → ℤ) (r t : ℕ → ℕ) (C : ℤ) (hE : ∀ i : ℕ, (i : ℤ) - C ≤ E i) :
    ∑' i : ℕ, (Qt : K⸨X⸩) ^ E i * kf_U (r i) / (Qt; Qt)_(t i) =
      σ₂ (∑' i : ℕ, (pp : K⸨X⸩) ^ E i * m6_c (r i) / (pp; pp)_(t i)) +
        σ₂ (∑' i : ℕ, (pp : K⸨X⸩) ^ E i * aSeq pp (r i) / (pp; pp)_(t i)) * kf_U 0 +
        σ₂ (∑' i : ℕ, (pp : K⸨X⸩) ^ E i * bSeq pp (r i) / (pp; pp)_(t i)) * kf_U 1 := by
  have hm : ∀ u : ℕ → K⸨X⸩, (∀ κ, Valued.v (u κ) ≤ 1) →
      HasSum (fun i : ℕ ↦ (Qt : K⸨X⸩) ^ E i * σ₂ (u (r i)) / (Qt; Qt)_(t i))
        (σ₂ (∑' i : ℕ, (pp : K⸨X⸩) ^ E i * u (r i) / (pp; pp)_(t i))) := by
    intro u hu
    have h := hasSum_expandL (N := 2) (summable_g u hu E r t C hE).hasSum
    refine h.congr_fun fun i ↦ ?_
    simp only [map_div₀, map_mul, kf_σ_zpow', kf_σ_poch]
  have h := ((hm _ v_m6_c).add ((hm _ v_aSeq).mul_right (kf_U 0))).add
    ((hm _ v_bSeq).mul_right (kf_U 1))
  refine (h.congr_fun fun i ↦ ?_).tsum_eq
  rw [m6_U_decomp (r i)]
  ring

/-! ## The six rules -/

/-- The rule of the six series of `k = 2` as a function of the sequence `u`, rows
`(5,3), (5,1), (3,3), (3,1), (1,3), (1,1)`: `R1`, `RA3`, `R3` of v104, v105 with `χ = ℓ − 1`. -/
def m6_rule (i : ℕ) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  match i with
  | 0 => V104.R1 u 0
  | 1 => V104.R1 u 1
  | 2 => V105.RA3 u 0
  | 3 => V105.RA3 u 1
  | 4 => V104.R3 u 0
  | _ => V104.R3 u 1

/-- `ε_a = −1` for `α = 5`, `+1` for `α = 3, 1`. -/
def m6_eps (i : ℕ) : ℤ := if i < 2 then -1 else 1

/-- `α` of row `i`. -/
def m6_al : ℕ → ℤ
  | 0 => 5 | 1 => 5 | 2 => 3 | 3 => 3 | 4 => 1 | _ => 1

/-- `β` of row `i`. -/
def m6_be : ℕ → ℤ
  | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 1 | 4 => 3 | _ => 1

lemma m6_lin_uP : kf_uPq Qt (kf_U (K := K)) = σ₂ (uP m6_c) + σ₂ (uP (aSeq pp)) * kf_U 0 +
    σ₂ (uP (bSeq pp)) * kf_U 1 :=
  m6_sum_lin (fun i ↦ (i : ℤ) ^ 2 - i) (fun i ↦ 2 * i) (fun i ↦ 2 * i) 1
    fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)]

lemma m6_lin_uM : kf_uMq Qt (kf_U (K := K)) = σ₂ (uM m6_c) + σ₂ (uM (aSeq pp)) * kf_U 0 +
    σ₂ (uM (bSeq pp)) * kf_U 1 :=
  m6_sum_lin (fun i ↦ (i : ℤ) ^ 2) (fun i ↦ 2 * i + 1) (fun i ↦ 2 * i + 1) 1
    fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)]

lemma m6_lin_wP : kf_wPq Qt (kf_U (K := K)) = σ₂ (V105.wP m6_c) +
    σ₂ (V105.wP (aSeq pp)) * kf_U 0 + σ₂ (V105.wP (bSeq pp)) * kf_U 1 :=
  m6_sum_lin (fun i ↦ (i : ℤ) ^ 2 - 2 * i) (fun i ↦ 2 * i) (fun i ↦ 2 * i) 4
    fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 2)]

lemma m6_lin_wM : kf_wMq Qt (kf_U (K := K)) = σ₂ (V105.wM m6_c) +
    σ₂ (V105.wM (aSeq pp)) * kf_U 0 + σ₂ (V105.wM (bSeq pp)) * kf_U 1 :=
  m6_sum_lin (fun i ↦ (i : ℤ) ^ 2 - i) (fun i ↦ 2 * i + 1) (fun i ↦ 2 * i + 1) 1
    fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)]

lemma m6_lin_vP : kf_vPq Qt (kf_U (K := K)) = σ₂ (vP m6_c) + σ₂ (vP (aSeq pp)) * kf_U 0 +
    σ₂ (vP (bSeq pp)) * kf_U 1 :=
  m6_sum_lin (fun i ↦ (i : ℤ) * (i - 1)) (fun i ↦ 2 * i + 2) (fun i ↦ 2 * i + 1) 1
    fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)]

lemma m6_lin_vM : kf_vMq Qt (kf_U (K := K)) = σ₂ (vM m6_c) + σ₂ (vM (aSeq pp)) * kf_U 0 +
    σ₂ (vM (bSeq pp)) * kf_U 1 :=
  m6_sum_lin (fun i ↦ ((i : ℤ) - 1) ^ 2) (fun i ↦ 2 * i + 1) (fun i ↦ 2 * i) 1
    fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 2)]

lemma m6_σ_zpow (z : ℤ) : σ₂ ((pp : K⸨X⸩) ^ z) = (Qt : K⸨X⸩) ^ z := kf_σ_zpow' z

/-- **v108 §0 item 1, formally**: `ε_a𝒩⁻_a = 𝒜*_a u₀ + ℬ*_a u₋₁ + 𝒞*_a` for the six components
of `k = 2`, in `K((s))`, `Q = s²`, with `𝒜*`, `ℬ*`, `𝒞*` the rules of `a`, `b`, `c` (in the
base `Q = X`, carried by `X ↦ X²`) and `u₀ = kf_U 0`, `u₋₁ = kf_U 1`. -/
theorem m6_formal (h2 : (2 : K) ≠ 0) (i : Fin 6) :
    (m6_eps i : K⸨X⸩) * 𝓛 (NminusG 2 (m6_al i) (m6_be i)) =
      σ₂ (m6_rule i (aSeq pp)) * kf_U 0 + σ₂ (m6_rule i (bSeq pp)) * kf_U 1 +
        σ₂ (m6_rule i m6_c) := by
  obtain ⟨⟨uP1, uM1⟩, ⟨wP1, wM1⟩, ⟨vP1, vM1⟩⟩ := corollary26_b_whole (K := K) h2
  have hd := kf_det2 (K := K)
  have hQ : (Qt : K⸨X⸩) ≠ 0 := by rw [Qt_eq2]; exact pow_ne_zero 2 sL_ne_zero
  have ha := theorem111 (K := K) (u := aSeq pp) v_aSeq
  have hb := theorem111 (K := K) (u := bSeq pp) v_bSeq
  have hc := theorem111 (K := K) (u := m6_c) v_m6_c
  have ha' := V105.theorem114 (K := K) (u := aSeq pp) v_aSeq
  have hb' := V105.theorem114 (K := K) (u := bSeq pp) v_bSeq
  have hc' := V105.theorem114 (K := K) (u := m6_c) v_m6_c
  have eP := m6_lin_uP.symm.trans uP1
  have eM := m6_lin_uM.symm.trans uM1
  have eWP := m6_lin_wP.symm.trans wP1
  have eWM := m6_lin_wM.symm.trans wM1
  have eVP := m6_lin_vP.symm.trans vP1
  have eVM := m6_lin_vM.symm.trans vM1
  fin_cases i <;> simp only [m6_rule, m6_eps, m6_al, m6_be] <;> norm_num
  · rw [ha.1, hb.1, hc.1]
    simp only [map_sub, map_mul]
    linear_combination (-𝔷 0 0) * eP + 𝔷 0 1 * eM + 𝓛 (NminusG 2 5 3) * hd
  · rw [ha.2.1, hb.2.1, hc.2.1]
    simp only [map_sub, map_mul, kf_σ_pp]
    linear_combination (-𝔷 1 0) * eM + Qt * 𝔷 1 1 * eP + 𝓛 (NminusG 2 5 1) * hd
  · rw [ha'.1, hb'.1, hc'.1]
    simp only [map_sub, map_mul, m6_σ_zpow]
    linear_combination (norm := (field_simp; ring)) (-𝔷 0 1) * eWP +
      ((Qt : K⸨X⸩) ^ (-1 : ℤ) * 𝔷 0 0) * eWM - 𝓛 (NminusG 2 3 3) * hd
  · rw [ha'.2, hb'.2, hc'.2]
    simp only [map_add, map_neg, map_mul]
    linear_combination 𝔷 1 0 * eWP - 𝔷 1 1 * eWM - 𝓛 (NminusG 2 3 1) * hd
  · rw [ha.2.2.1, hb.2.2.1, hc.2.2.1]
    simp only [map_sub, map_neg, map_mul, m6_σ_zpow]
    linear_combination (norm := (field_simp; ring)) ((Qt : K⸨X⸩) ^ (-2 : ℤ) * 𝔷 0 0) * eVP -
      ((Qt : K⸨X⸩) ^ (-2 : ℤ) * 𝔷 0 1) * eVM - 𝓛 (NminusG 2 1 3) * hd
  · rw [ha.2.2.2, hb.2.2.2, hc.2.2.2]
    simp only [map_sub, map_mul, kf_σ_pp, m6_σ_zpow]
    linear_combination (norm := (field_simp; ring)) (-(Qt : K⸨X⸩) ^ (-2 : ℤ) * Qt * 𝔷 1 1) * eVP +
      ((Qt : K⸨X⸩) ^ (-2 : ℤ) * 𝔷 1 0) * eVM - 𝓛 (NminusG 2 1 1) * hd

end MockTheta.M6
