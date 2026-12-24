module

public import MockTheta.T251
import Mathlib.Tactic

/-!
# v251: Lemma P341 (1), Theorem 276 (1), Theorem 277 (1)

The finite (Habiro-ring) parts of v251, in a commutative ring with `q·q⁻¹ = 1` (`qi`):

* Lemma P341 (1): for any `(c_i)` and `P_n = Σ_{i≤n} c_i [n; i]_q`,
  `Σ_{n<M} (q)_n q^{n+1} P_n = Σ_{i<M} c_i (q)_i q^{−i(i+1)} − (q)_M Σ_{i<M} c_i R₁(i, M)`
  (from Lemma P338 (2) of v250), the case `c_i = q^{i(i+1)/2}xⁱ` (`P_n = (−xq)_n`), and its
  values at `x = −1` (Kontsevich–Zagier) and `x = 1` (Cohen's congruence with its quotient).
* Theorem 276 (1): `2u_{−κ}^{(M)} = v_κ^{(M)}(1) − π_κ(1) ≡ 𝒢_κ^{(M)} (mod (q)_M)`.
* Theorem 277 (1): `2V_{−κ}^{(M)} ≡ 2𝓕_{−κ}^{(M)} (mod (q²; q²)_M)`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.N6

open MockTheta.BlrRoots MockTheta.T2

variable {R : Type*} [CommRing R]

/-! ### Truncations of Cohen's `σ`, `σ*` -/

/-- `σ^{(M)}(y) = 1 + Σ_{n<M} (−1)ⁿ y^{n+1}(y; y)_n`. -/
def n6_sigM (y : R) (M : ℕ) : R := 1 + ∑ n ∈ range M, (-1) ^ n * y ^ (n + 1) * (y; y)_n

/-- `σ*^{(M)}(y) = −2 Σ_{n<M} y^{n+1}(y²; y²)_n`. -/
def n6_sigsM (y : R) (M : ℕ) : R := -2 * ∑ n ∈ range M, y ^ (n + 1) * (y ^ 2; y ^ 2)_n

/-- `(q²; q²)_n = (q; q)_n (−q; q)_n`. -/
lemma n6_poch_sq (q : R) (n : ℕ) : (q ^ 2; q ^ 2)_n = (q; q)_n * (-q; q)_n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih]; ring

/-- The finite `q`-binomial theorem: `(−xq; q)_n = Σ_{i≤n} [n; i] q^{i(i+1)/2} xⁱ`. -/
lemma n6_qbinom (q x : R) (n : ℕ) :
    (-(x * q); q)_n = ∑ i ∈ range (n + 1), q ^ ((i + 1).choose 2) * x ^ i * qChoose q n i := by
  rw [qPochhammer_eq_sum_qChoose]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [neg_neg, Nat.choose_succ_succ', Nat.choose_one_right, mul_pow, pow_add]
  ring

section unit

variable {q qi : R} (hq : q * qi = 1)
include hq

/-! ### Lemma P341 (1) -/

/-- The master identity of Lemma P341 (1). -/
lemma n6_P341_master (c : ℕ → R) (M : ℕ) :
    ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * ∑ i ∈ range (n + 1), c i * qChoose q n i =
      ∑ i ∈ range M, c i * (q; q)_i * qi ^ (i * (i + 1)) -
        (q; q)_M * ∑ i ∈ range M, c i * blc_R1 q qi i M := by
  have e1 : ∀ n ∈ range M, (q; q)_n * q ^ (n + 1) * ∑ i ∈ range (n + 1), c i * qChoose q n i =
      ∑ i ∈ range M, c i * ((q; q)_n * q ^ (n + 1) * qChoose q n i) := fun n hn ↦ by
    have hn' := mem_range.1 hn
    rw [mul_sum, ← sum_range_add_sum_Ico _ (show n + 1 ≤ M by omega)]
    rw [sum_eq_zero (s := Ico (n + 1) M) fun i hi ↦ by
      rw [qChoose_eq_zero_of_lt (by have := (mem_Ico.1 hi).1; omega)]; ring, add_zero]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ i ∈ range M, ∑ n ∈ range M, c i * ((q; q)_n * q ^ (n + 1) * qChoose q n i) =
      c i * ((q; q)_i * qi ^ (i * (i + 1))) - (q; q)_M * (c i * blc_R1 q qi i M) := fun i _ ↦ by
    rw [← mul_sum, ← blc_S1, blc_S1_eq hq]; ring
  rw [sum_congr rfl e2, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

/-- `c_i = q^{i(i+1)/2}xⁱ`: `Σ_{n<M} (q)_n q^{n+1}(−xq)_n =
Σ_{i<M} (q)_i q^{−i(i+1)/2}xⁱ − (q)_M Σ_{i<M} q^{i(i+1)/2}xⁱR₁(i, M)`. -/
lemma n6_P341_x (x : R) (M : ℕ) :
    ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * (-(x * q); q)_n =
      ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1).choose 2) * x ^ i -
        (q; q)_M * ∑ i ∈ range M, q ^ ((i + 1).choose 2) * x ^ i * blc_R1 q qi i M := by
  simp_rw [n6_qbinom]
  rw [n6_P341_master hq (fun i ↦ q ^ ((i + 1).choose 2) * x ^ i)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have h2 : i * (i + 1) = (i + 1).choose 2 + (i + 1).choose 2 := by
    rw [← two_mul, ← blc_two_choose]
  rw [h2, ← rk_pow_cancel hq ((i + 1).choose 2) ((i + 1).choose 2)]
  ring

/-- `(−1)^i (q)_i q^{−i(i+1)/2} = (q⁻¹; q⁻¹)_i`. -/
lemma n6_poch_inv_alt (i : ℕ) : (-1) ^ i * ((q; q)_i * qi ^ ((i + 1).choose 2)) = (qi; qi)_i := by
  rw [blc_poch_inv hq]; ring

/-- **Lemma P341 (1)** (v251).

[formalises: v251 Lemma P341 (1)]

Scope: in any commutative ring `R` with `q·qi = 1` (`qi = q⁻¹`, `qi^k` for `q^{−k}`), which is
in particular a commutative `ℤ[q, q⁻¹]`-algebra, so the master identity holds for every sequence
`c : ℕ → R` and every `M` (`M = 0` included); `R₁(i, M)` is `blc_R1` of v250 Lemma P338 (2).
The congruences "≡ mod `(q)_M`" are stated as exact identities with the explicit quotient (the
quotient `−Σ q^{i(i+1)/2}xⁱR₁(i, M)` for the `x`-identity; for `x` take e.g. `R = ℤ[q, q⁻¹][x]`);
`q^{i(i+1)/2}` is `q^{C(i+1, 2)}`; `(−xq)_n = (−(xq); q)_n`. Kontsevich–Zagier as
`Σ_{n<M} q^{n+1}(q)_n² = Σ_{i<M} (q⁻¹; q⁻¹)_i + (q)_M·(…)`, and Cohen with
`σ^{(M)}(y) = 1 + Σ_{n<M}(−1)ⁿy^{n+1}(y; y)_n` (`n6_sigM`),
`σ*^{(M)}(y) = −2Σ_{n<M}y^{n+1}(y²; y²)_n` (`n6_sigsM`) at `y = q⁻¹`, `y = q`. -/
theorem n6_lemmaP341_1 :
    (∀ (c : ℕ → R) (M : ℕ),
      ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * ∑ i ∈ range (n + 1), c i * qChoose q n i =
        ∑ i ∈ range M, c i * (q; q)_i * qi ^ (i * (i + 1)) -
          (q; q)_M * ∑ i ∈ range M, c i * blc_R1 q qi i M) ∧
    (∀ (x : R) (M : ℕ),
      ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * (-(x * q); q)_n =
        ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1).choose 2) * x ^ i -
          (q; q)_M * ∑ i ∈ range M, q ^ ((i + 1).choose 2) * x ^ i * blc_R1 q qi i M) ∧
    (∀ M : ℕ, ∃ d : R,
      ∑ n ∈ range M, q ^ (n + 1) * (q; q)_n ^ 2 = ∑ i ∈ range M, (qi; qi)_i + (q; q)_M * d) ∧
    (∀ M : ℕ, n6_sigM qi M + n6_sigsM q M =
      (q; q)_M * (qi ^ ((M + 1).choose 2) +
        2 * ∑ i ∈ range M, q ^ ((i + 1).choose 2) * blc_R1 q qi i M)) := by
  refine ⟨n6_P341_master hq, n6_P341_x hq, fun M ↦ ?_, fun M ↦ ?_⟩
  · refine ⟨-∑ i ∈ range M, q ^ ((i + 1).choose 2) * (-1) ^ i * blc_R1 q qi i M, ?_⟩
    have h' := n6_P341_x hq (-1) M
    simp only [neg_one_mul, neg_neg] at h'
    rw [show ∑ n ∈ range M, q ^ (n + 1) * (q; q)_n ^ 2 =
      ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * (q; q)_n from sum_congr rfl fun n _ ↦ by ring, h']
    rw [show ∑ i ∈ range M, (qi; qi)_i =
      ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1).choose 2) * (-1) ^ i from
        sum_congr rfl fun i _ ↦ by rw [← n6_poch_inv_alt hq]; ring]
    ring
  · -- `σ*^{(M)}(q)` from the `x = 1` identity
    have h1 := n6_P341_x hq 1 M
    simp only [one_mul, one_pow, mul_one] at h1
    have hs : n6_sigsM q M = -2 * (∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1).choose 2) -
        (q; q)_M * ∑ i ∈ range M, q ^ ((i + 1).choose 2) * blc_R1 q qi i M) := by
      rw [n6_sigsM, ← h1]
      congr 1
      exact sum_congr rfl fun n _ ↦ by rw [n6_poch_sq]; ring
    -- `σ^{(M)}(q⁻¹)`
    have hσ : ∀ M : ℕ, n6_sigM qi M =
        2 * ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1).choose 2) +
          (q; q)_M * qi ^ ((M + 1).choose 2) := by
      intro M
      induction M with
      | zero => simp [n6_sigM]
      | succ M ih =>
        have e1 : (-1) ^ M * qi ^ (M + 1) * (qi; qi)_M = (q; q)_M * qi ^ ((M + 2).choose 2) := by
          rw [blc_poch_inv hq, show (M + 2).choose 2 = (M + 1).choose 2 + (M + 1) by
            rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring, pow_add]
          linear_combination (qi ^ (M + 1) * qi ^ ((M + 1).choose 2) * (q; q)_M) *
            blc_neg_one_sq (R := R) M
        have e2 : qi ^ ((M + 1).choose 2) = q ^ (M + 1) * qi ^ ((M + 2).choose 2) := by
          rw [show (M + 2).choose 2 = (M + 1) + (M + 1).choose 2 by
            rw [Nat.choose_succ_succ', Nat.choose_one_right], rk_pow_cancel hq]
        have ih' : 1 + ∑ n ∈ range M, (-1) ^ n * qi ^ (n + 1) * (qi; qi)_n =
            2 * ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1).choose 2) +
              (q; q)_M * qi ^ ((M + 1).choose 2) := ih
        rw [n6_sigM, sum_range_succ, ← add_assoc, ih', e1, sum_range_succ, qPochhammer_succ']
        linear_combination -(q; q)_M * e2
    rw [hσ, hs]
    ring

/-! ### Theorem 276 (1) -/

/-- `𝒢_κ^{(M)}(q) = Σ_{n<M} (q)_n q^{−n(n+1)−κn}`. -/
def n6_GM (q qi : R) (κ M : ℕ) : R := ∑ n ∈ range M, (q; q)_n * qi ^ (n * (n + 1) + κ * n)

omit hq in
lemma n6_GM_eq (κ M : ℕ) : rk_G340 q qi κ M 1 = n6_GM q qi κ M := by
  simp [rk_G340, n6_GM]

/-- **Theorem 276 (1)** (v251): `2u_{−κ}^{(M)}(q) = v_κ^{(M)}(1; q) − π_κ(q) ≡ 𝒢_κ^{(M)}(q)
(mod (q)_M)`; at a primitive `m`-th root of unity, `2u_{−κ}^{term}(ζ) = 𝒢_κ^{(m)}(ζ)`.

[formalises: v251 Theorem 276 (1)]

Scope: in any commutative ring with `q·qi = 1` (so in `ℤ[q, q⁻¹]`), for every `κ` and `M`;
`v_κ^{(M)}(1; q)` is `rk_v340 q κ M 1`, `π_κ` the polynomial of v154 (`t2_πv`, equal to `π_κ(1; q)`
of Lemma P340 by `lemmaP340_2`), `𝒢_κ^{(M)}` is `n6_GM`; the congruence as `∃ c, … + (q)_M·c`.
"Thus `2u^{Hab} = 𝒢(−q^{−κ}; q^{−1})` in the Habiro ring" is this family of congruences (the
Habiro ring is not defined; `𝒢(−q^{−κ}; q^{−1})` is the sum `Σ_n (q)_n q^{−n(n+1)−κn}`, whose
truncations are `n6_GM`). The terminating statement in any field, at a primitive `m`-th root of
unity `ζ` (`0 < m`): `v_κ^{(m)}(1; ζ) − π_κ(ζ) = 𝒢_κ^{(m)}(ζ) = Σ_{n<m}(ζ)_nζ^{−n(n+1)−κn}`, with
`ζ^{−1} = ζ⁻¹`. -/
theorem n6_theorem276_1 :
    (∀ κ M : ℕ, ∃ c : R, rk_v340 q κ M 1 - t2_πv q κ = n6_GM q qi κ M + (q; q)_M * c) ∧
    ∀ {F : Type*} [Field F] {ζ : F} {m : ℕ}, 0 < m → IsPrimitiveRoot ζ m → ∀ κ : ℕ,
      rk_v340 ζ κ m 1 - t2_πv ζ κ = n6_GM ζ ζ⁻¹ κ m := by
  refine ⟨fun κ M ↦ ?_, fun {F} _ {ζ} {m} hm hζ κ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := lemmaP340_1 hq κ M 1
    refine ⟨c, ?_⟩
    rw [hc, lemmaP340_2, n6_GM_eq]; ring
  · have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
    have hu : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
    obtain ⟨c, hc⟩ := lemmaP340_1 hu κ m 1
    have h0 : (ζ; ζ)_m = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [qPochhammer_succ', ← pow_succ', hζ.pow_eq_one, sub_self, mul_zero]
    rw [hc, lemmaP340_2, n6_GM_eq, h0]; ring

/-! ### Theorem 277 (1) -/

/-- `𝓕_{−κ}^{(M)}(q) = Σ_{n<M} q^{−n(n+1)−κn}(q²; q²)_n`. -/
def n6_FM (q qi : R) (κ M : ℕ) : R := ∑ n ∈ range M, qi ^ (n * (n + 1) + κ * n) * (q ^ 2; q ^ 2)_n

omit hq in
/-- `2V_{−κ}^{(M)}(q)`: `2V₀ = −σ*^{(M)}(q²)`, `2V₋₁ = −qσ^{(2M)}(−q)`,
`2V_{−κ−2} = (q² + q^{κ+2})·2V_{−κ} − 2q^{κ+2}`. -/
def n6_V2 (q : R) (M : ℕ) : ℕ → R
  | 0 => -n6_sigsM (q ^ 2) M
  | 1 => -q * n6_sigM (-q) (2 * M)
  | κ + 2 => (q ^ 2 + q ^ (κ + 2)) * n6_V2 q M κ - 2 * q ^ (κ + 2)

/-- The recurrence of `𝓕`, exactly: `𝓕_{−κ−2} = (q² + q^{κ+2})𝓕_{−κ} − q^{κ+2} +
(q²; q²)_M q^{κ+2}q^{−M(M+κ+1)}`. -/
lemma n6_FM_rec (κ M : ℕ) :
    n6_FM q qi (κ + 2) M = (q ^ 2 + q ^ (κ + 2)) * n6_FM q qi κ M - q ^ (κ + 2) +
      (q ^ 2; q ^ 2)_M * q ^ (κ + 2) * qi ^ (M * (M + κ + 1)) := by
  induction M with
  | zero => simp [n6_FM]
  | succ M ih =>
    simp only [n6_FM] at ih ⊢
    rw [sum_range_succ, sum_range_succ, qPochhammer_succ' (n := M), ih]
    set A := qi ^ (M * (M + κ + 1))
    have e1 : qi ^ (M * (M + 1) + (κ + 2) * M) = A * qi ^ (2 * M) := by
      rw [← pow_add]; congr 1; ring
    have e2 : qi ^ (M * (M + 1) + κ * M) = A := by congr 1; ring
    have e3 : q ^ (κ + 2) * qi ^ ((M + 1) * (M + 1 + κ + 1)) = A * qi ^ (2 * M) := by
      rw [show (M + 1) * (M + 1 + κ + 1) = (κ + 2) + (M * (M + κ + 1) + 2 * M) by ring,
        rk_pow_cancel hq, pow_add]
    have e4 : (q ^ 2) ^ M * qi ^ (2 * M) = 1 := by
      rw [← pow_mul, ← mul_pow, hq, one_pow]
    rw [e1, e2]
    linear_combination -((q ^ 2; q ^ 2)_M * (1 - q ^ 2 * (q ^ 2) ^ M)) * e3 +
      (q ^ 2; q ^ 2)_M * A * q ^ 2 * e4

/-- `(−q⁻¹; −q⁻¹)_{2M} = u·(q²; q²)_M` for a factor `u`. -/
lemma n6_poch_negqi (M : ℕ) : ∃ u : R, (-qi; -qi)_(2 * M) = (q ^ 2; q ^ 2)_M * u := by
  induction M with
  | zero => exact ⟨1, by simp⟩
  | succ M ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * (1 - (-qi) * (-qi) ^ (2 * M)) * (-qi ^ (2 * M + 2)), ?_⟩
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', hu,
      qPochhammer_succ' (n := M)]
    have e : (q ^ 2) ^ M * q ^ 2 * qi ^ (2 * M + 2) = 1 := by
      rw [← pow_mul, ← pow_add, rk_pow_cancel hq (2 * M + 2) 0, pow_zero]
    have e2 : (-qi) * (-qi) ^ (2 * M + 1) = qi ^ (2 * M + 2) := by
      rw [← pow_succ', show 2 * M + 1 + 1 = 2 * (M + 1) by ring, pow_mul, neg_sq, ← pow_mul]
    rw [e2]
    linear_combination -((q ^ 2; q ^ 2)_M * u * (1 - -qi * (-qi) ^ (2 * M))) * e

/-- `σ*^{(N)}(−q⁻¹) = 2q⁻¹ Σ_{n<N} q^{−n(n+1)−n}(q²; q²)_n`. -/
lemma n6_sigs_negqi (N : ℕ) :
    n6_sigsM (-qi) N = 2 * qi * ∑ n ∈ range N, qi ^ (n * (n + 1) + n) * (q ^ 2; q ^ 2)_n := by
  have hq2 : q ^ 2 * qi ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  rw [n6_sigsM, mul_sum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have h := blc_poch_inv hq2 n
  have h2 : (qi ^ 2) ^ ((n + 1).choose 2) = qi ^ (n * (n + 1)) := by
    rw [← pow_mul, ← blc_two_choose]
  rw [neg_sq, h, h2, neg_pow]
  linear_combination (2 * qi ^ (n + 1) * qi ^ (n * (n + 1)) * (q ^ 2; q ^ 2)_n) *
    blc_neg_one_sq (R := R) n

/-- `−½σ*^{(M)}(q²) ≡ 𝓕₀^{(M)} (mod (q²; q²)_M)`, with the explicit quotient. -/
lemma n6_V0half (M : ℕ) :
    ∑ n ∈ range M, (q ^ 2) ^ (n + 1) * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_n =
      n6_FM q qi 0 M - (q ^ 2; q ^ 2)_M * ∑ i ∈ range M,
        (q ^ 2) ^ ((i + 1).choose 2) * blc_R1 (q ^ 2) (qi ^ 2) i M := by
  have hq2 : q ^ 2 * qi ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  have h := n6_P341_x hq2 1 M
  simp only [one_mul, one_pow, mul_one] at h
  rw [show ∑ n ∈ range M, (q ^ 2) ^ (n + 1) * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_n =
    ∑ n ∈ range M, (q ^ 2; q ^ 2)_n * (q ^ 2) ^ (n + 1) * (-q ^ 2; q ^ 2)_n from
      sum_congr rfl fun n _ ↦ by rw [n6_poch_sq]; ring, h, n6_FM]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← blc_two_choose, zero_mul, add_zero]
  ring

/-- `(q²; q²)_M ∣ 2V_{−κ}^{(M)} − 2𝓕_{−κ}^{(M)}`. -/
lemma n6_V2_dvd (M κ : ℕ) : (q ^ 2; q ^ 2)_M ∣ n6_V2 q M κ - 2 * n6_FM q qi κ M := by
  induction κ using Nat.strong_induction_on with
  | _ κ ih =>
  match κ, ih with
  | 0, _ =>
    refine ⟨-2 * ∑ i ∈ range M, (q ^ 2) ^ ((i + 1).choose 2) * blc_R1 (q ^ 2) (qi ^ 2) i M, ?_⟩
    rw [n6_V2, n6_sigsM]
    linear_combination 2 * n6_V0half hq M
  | 1, _ =>
    have hu : -qi * -q = 1 := by rw [neg_mul_neg, mul_comm, hq]
    have hC := (n6_lemmaP341_1 hu).2.2.2 (2 * M)
    rw [n6_sigs_negqi hq] at hC
    obtain ⟨u, hu2⟩ := n6_poch_negqi hq M
    rw [hu2] at hC
    have htail : (q ^ 2; q ^ 2)_M ∣
        ∑ n ∈ Ico M (2 * M), qi ^ (n * (n + 1) + n) * (q ^ 2; q ^ 2)_n :=
      dvd_sum fun n hn ↦ dvd_mul_of_dvd_right (qPochhammer_dvd (mem_Ico.1 hn).1) _
    obtain ⟨d, hd⟩ := htail
    have hsplit := sum_range_add_sum_Ico (fun n ↦ qi ^ (n * (n + 1) + n) * (q ^ 2; q ^ 2)_n)
      (show M ≤ 2 * M by omega)
    rw [hd] at hsplit
    refine ⟨-q * (u * ((-q) ^ ((2 * M + 1).choose 2) + 2 * ∑ i ∈ range (2 * M),
      (-qi) ^ ((i + 1).choose 2) * blc_R1 (-qi) (-q) i (2 * M))) + 2 * (q * qi) * d, ?_⟩
    have hF : n6_FM q qi 1 M = ∑ n ∈ range M, qi ^ (n * (n + 1) + n) * (q ^ 2; q ^ 2)_n :=
      sum_congr rfl fun n _ ↦ by rw [one_mul]
    rw [n6_V2, hF]
    linear_combination (-q) * hC - 2 * q * qi * hsplit + 2 * (∑ n ∈ range M,
      qi ^ (n * (n + 1) + n) * (q ^ 2; q ^ 2)_n) * hq
  | κ + 2, ih =>
    obtain ⟨c, hc⟩ := ih κ (by omega)
    refine ⟨(q ^ 2 + q ^ (κ + 2)) * c - 2 * q ^ (κ + 2) * qi ^ (M * (M + κ + 1)), ?_⟩
    rw [n6_V2, n6_FM_rec hq]
    linear_combination (q ^ 2 + q ^ (κ + 2)) * hc

/-- **Theorem 277 (1)** (v251): `2V_{−κ}^{(M)}(q) ≡ 2𝓕_{−κ}^{(M)}(q) (mod (q²; q²)_M)`, hence
modulo `(q)_M`; in particular (`k = 1`) `−½σ*^{(M)}(q²) ≡ F₂^{(M)}(1, 1; q⁻¹)` and
`σ^{(2M)}(−q) ≡ F₄^{(M)}(1, 1; q⁻¹)` modulo `(q²; q²)_M`.

[formalises: v251 Theorem 277 (1)]

Scope: in any commutative ring with `q·qi = 1` (so in `ℤ[q, q⁻¹]`), every `κ`, `M`; the
congruences as `∃ c, … + modulus·c`. `2V_{−κ}^{(M)}` is `n6_V2` (defined by the base values
`−σ*^{(M)}(q²)`, `−qσ^{(2M)}(−q)` and the recurrence, as in the text), `𝓕_{−κ}^{(M)}` is `n6_FM`.
At `k = 1` the tuple is empty and `H_n(1, 1; b; q⁻¹) = 1`, so
`F₂^{(M)}(1, 1; q⁻¹) = 𝓕₀^{(M)}(q)` and `F₄^{(M)}(1, 1; q⁻¹) = −2Σ_{r<M}(q²; q²)_r q^{−(r+1)²}`;
`−½σ*^{(M)}(q²)` is written `Σ_{n<M}(q²)^{n+1}(q⁴; q⁴)_n`. The statements "in the inverse limit
and at every root of unity `ζ`" are these congruences for every `M` and their specialisation to
a field with `q = ζ`, where `(ζ²; ζ²)_M = 0` for `M` at least the order of `ζ²`. -/
theorem n6_theorem277_1 :
    (∀ κ M : ℕ, ∃ c : R, n6_V2 q M κ = 2 * n6_FM q qi κ M + (q ^ 2; q ^ 2)_M * c) ∧
    (∀ κ M : ℕ, ∃ c : R, n6_V2 q M κ = 2 * n6_FM q qi κ M + (q; q)_M * c) ∧
    (∀ M : ℕ, ∃ c : R, ∑ n ∈ range M, (q ^ 2) ^ (n + 1) * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_n =
      n6_FM q qi 0 M + (q ^ 2; q ^ 2)_M * c) ∧
    (∀ M : ℕ, ∃ c : R, n6_sigM (-q) (2 * M) =
      -2 * ∑ r ∈ range M, (q ^ 2; q ^ 2)_r * qi ^ ((r + 1) ^ 2) + (q ^ 2; q ^ 2)_M * c) := by
  have h1 : ∀ κ M : ℕ, ∃ c : R, n6_V2 q M κ = 2 * n6_FM q qi κ M + (q ^ 2; q ^ 2)_M * c :=
    fun κ M ↦ by
      obtain ⟨c, hc⟩ := n6_V2_dvd hq M κ
      exact ⟨c, by rw [← hc]; ring⟩
  refine ⟨h1, fun κ M ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h1 κ M
    exact ⟨(-q; q)_M * c, by rw [hc, n6_poch_sq]; ring⟩
  · exact ⟨-∑ i ∈ range M, (q ^ 2) ^ ((i + 1).choose 2) * blc_R1 (q ^ 2) (qi ^ 2) i M,
      by rw [n6_V0half hq]; ring⟩
  · -- from the case `κ = 1`: `−q σ^{(2M)}(−q) = 2𝓕₋₁ + (q²; q²)_M c`
    obtain ⟨c, hc⟩ := h1 1 M
    refine ⟨-qi * c, ?_⟩
    have e : n6_sigM (-q) (2 * M) = -qi * (-q * n6_sigM (-q) (2 * M)) := by
      linear_combination (-n6_sigM (-q) (2 * M)) * hq
    have hF : -2 * ∑ r ∈ range M, (q ^ 2; q ^ 2)_r * qi ^ ((r + 1) ^ 2) =
        -qi * (2 * n6_FM q qi 1 M) := by
      rw [n6_FM, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [show (r + 1) ^ 2 = 1 + (r * (r + 1) + 1 * r) by ring, pow_add]
      ring
    rw [e, show -q * n6_sigM (-q) (2 * M) = n6_V2 q M 1 from rfl, hc, hF]
    ring

end unit

end MockTheta.N6
