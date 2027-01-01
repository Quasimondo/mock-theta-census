module

public import MockTheta.N75PA
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the entire function `G_{r,r′}(k, l)` and its values at integers

`G_{r,r′}(k, l) = ζ^{brr′}·g_r(k)·g′_{r′}(l)·e^{−tb(Nk+r)(Nl+r′)}`, with the one-variable functions
`g_r(k) = σ^r ζ^{E(r)} e^{−tΦ(Nk+r)} D_r(k)` of Theorem 181 (`n75_m_G`, coupling `0`) for
`(α, δ, σ)` and `(γ, ε, σ′)`. This is the `G_{r,r′}` of the proof of Theorem 183 (b) of v179.
At integers it gives the term `τ(m, n) = q^{bmn} v(m) v′(n)` (`n75_p_tau`), where `v(m)` is the
term of `I(α, δ, σ)` for `m ≥ 0` and `c_j` for `m = −j < 0`; `τ` is the term of `f` on the quadrant
`m, n ≥ 0`, `c_{j,j′}` at `(−j, −j′)`, and `c_j` times the term of `I(γ, ε − 2bj, σ′)` at `(−j, n)`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- `G_{r,r′}(k, l) = ζ^{brr′}·g_r(k)·g′_{r′}(l)·e^{−tb(Nk+r)(Nl+r′)}`. -/
def n75_p_G (M : ℕ) (ζ : ℂ) (α δ b γ ε : ℤ) (σ σ' : ℂ) (t : ℝ) (r r' : ℕ) (k l : ℂ) : ℂ :=
  ζ ^ (b * r * r') * n75_m_G M ζ α δ 0 σ t 0 r k * n75_m_G M ζ γ ε 0 σ' t 0 r' l *
    cexp (-(t * b * ((2 * M * k + r) * (2 * M * l + r'))))

/-- `v(m)`: the term `σ^m q^{(αm²+δm)/2}/(−q)_m` of `I(α, δ, σ)` for `m ≥ 0`, and `c_j` for
`m = −j < 0`. -/
def n75_p_v (α δ : ℤ) (σ q : ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then σ ^ m.toNat * q ^ ((α * m ^ 2 + δ * m) / 2) / qPochhammer (-q) q m.toNat
  else n75_c α δ 0 σ q 0 (-m).toNat

/-- `τ(m, n) = q^{bmn} v(m) v′(n)`. -/
def n75_p_tau (α δ b γ ε : ℤ) (σ σ' q : ℂ) (m n : ℤ) : ℂ :=
  q ^ (b * m * n) * n75_p_v α δ σ q m * n75_p_v γ ε σ' q n

lemma n75_p_G_diff_left (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (α δ b γ ε : ℤ)
    (σ σ' : ℂ) {t : ℝ} (ht : 0 < t) (r r' : ℕ) (l : ℂ) :
    Differentiable ℂ (fun k ↦ n75_p_G M ζ α δ b γ ε σ σ' t r r' k l) := by
  have h1 := n75_m_G_diff (α := α) (δ := δ) (b := 0) hζ hM σ ht 0 r
  unfold n75_p_G
  fun_prop

lemma n75_p_G_diff_right (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (α δ b γ ε : ℤ)
    (σ σ' : ℂ) {t : ℝ} (ht : 0 < t) (r r' : ℕ) (k : ℂ) :
    Differentiable ℂ (fun l ↦ n75_p_G M ζ α δ b γ ε σ σ' t r r' k l) := by
  have h1 := n75_m_G_diff (α := γ) (δ := ε) (b := 0) hζ hM σ' ht 0 r'
  unfold n75_p_G
  fun_prop

/-- The symmetry `G_{r,r′}(k, l) = G′_{r′,r}(l, k)` with the roles of the variables exchanged. -/
lemma n75_p_G_swap (α δ b γ ε : ℤ) (σ σ' : ℂ) (t : ℝ) (r r' : ℕ) (k l : ℂ) :
    n75_p_G M ζ α δ b γ ε σ σ' t r r' k l = n75_p_G M ζ γ ε b α δ σ' σ t r' r l k := by
  unfold n75_p_G
  rw [show b * (r : ℤ) * r' = b * r' * r by ring,
    show ((2 * M * k + r) * (2 * M * l + r') : ℂ) = (2 * M * l + r') * (2 * M * k + r) by ring]
  ring

/-! ### Values at integers -/

lemma n75_p_neg_one_zpow (k J : ℕ) : (-1 : ℂ) ^ ((k : ℤ) - J) = (-1) ^ k * (-1) ^ J := by
  have h0 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]
  have h1 : ((-1 : ℂ) ^ J)⁻¹ = (-1) ^ J := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, h1]

/-- **One variable at integers**: `(−1)^{k−J} g_r(k − J) = v(N(k − J) + r)`. -/
lemma n75_p_G1_int (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ : ℤ} (hα : Odd α)
    (hδ : Odd δ) {σ : ℂ} (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : r < 2 * M)
    (k J : ℕ) :
    (-1 : ℂ) ^ ((k : ℤ) - J) * n75_m_G M ζ α δ 0 σ t 0 r ((k : ℂ) - J) =
      n75_p_v α δ σ (ζ * cexp (-(t : ℂ))) (2 * M * ((k : ℤ) - J) + r) := by
  rcases le_or_gt J k with h | h
  · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : ((J + k₀ : ℕ) : ℂ) - J = (k₀ : ℂ) := by push_cast; ring
    have e2 : ((J + k₀ : ℕ) : ℤ) - J = (k₀ : ℤ) := by push_cast; ring
    rw [e1, e2, zpow_natCast, n75_m_G_nonneg (b := 0) hζ hM hα hδ hσ ht 0 r k₀]
    have hm : (2 * M * (k₀ : ℤ) + r) = ((2 * M * k₀ + r : ℕ) : ℤ) := by push_cast; ring
    unfold n75_p_v
    rw [hm, if_pos (by positivity), Int.toNat_natCast]
    simp
  · set k' : ℤ := (k : ℤ) - J with hk'
    have hk0 : k' < 0 := by omega
    set j : ℕ := (-(2 * M * k' + r)).toNat with hj
    have hm : 2 * (M : ℤ) * k' + r < 0 := by
      have : (r : ℤ) < 2 * M := by exact_mod_cast hr
      nlinarith
    have hj0 : 0 < j := by omega
    have hjk : 2 * (M : ℤ) * k' + r = -(j : ℤ) := by omega
    have e1 : (k : ℂ) - J = ((k' : ℤ) : ℂ) := by rw [hk']; push_cast; ring
    rw [e1, n75_m_G_neg (b := 0) hζ hM hα hδ hσ ht 0 r hj0 hjk]
    unfold n75_p_v
    rw [if_neg (by omega)]

lemma n75_p_zeta_brr (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (b k l : ℤ) (r r' : ℕ) :
    ζ ^ (b * (2 * M * k + r) * (2 * M * l + r')) = ζ ^ (b * r * r') := by
  have hζ0 : ζ ^ ((2 * M : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hζ.pow_eq_one
  have e : b * (2 * M * k + r) * (2 * M * l + r') =
      b * r * r' + ((2 * M : ℕ) : ℤ) * (b * (2 * M * k * l + k * r' + l * r)) := by
    push_cast; ring
  have hζ1 : ζ ≠ 0 := hζ.ne_zero (by omega)
  rw [e, zpow_add₀ hζ1, zpow_mul ζ ((2 * M : ℕ) : ℤ), hζ0, one_zpow, mul_one]

/-- **Two variables at integers**: `(−1)^{k+l} G_{r,r′}(k − J, l − J) = τ(m, n)` with
`m = N(k − J) + r`, `n = N(l − J) + r′`. -/
lemma n75_p_G_int (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ γ ε : ℤ} (b : ℤ)
    (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε) {σ σ' : ℂ} (hσ : σ ^ 2 = 1)
    (hσ' : σ' ^ 2 = 1) {t : ℝ} (ht : 0 < t) {r r' : ℕ} (hr : r < 2 * M) (hr' : r' < 2 * M)
    (k l J : ℕ) :
    (-1 : ℂ) ^ k * (-1) ^ l * n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J) =
      n75_p_tau α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) (2 * M * ((k : ℤ) - J) + r)
        (2 * M * ((l : ℤ) - J) + r') := by
  have h1 := n75_p_G1_int hζ hM hα hδ hσ ht hr k J
  have h2 := n75_p_G1_int hζ hM hγ hε hσ' ht hr' l J
  rw [n75_p_neg_one_zpow] at h1 h2
  unfold n75_p_tau
  rw [← h1, ← h2, n75_m_q_zpow, n75_p_zeta_brr hζ hM]
  unfold n75_p_G
  have hJ : ((-1 : ℂ) ^ J) * (-1) ^ J = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have e : ((b * (2 * M * ((k : ℤ) - J) + r) * (2 * M * ((l : ℤ) - J) + r') : ℤ) : ℂ) =
      b * ((2 * M * ((k : ℂ) - J) + r) * (2 * M * ((l : ℂ) - J) + r')) := by push_cast; ring
  rw [e]
  have e2 : -((t : ℂ) * (b * ((2 * M * ((k : ℂ) - J) + r) * (2 * M * ((l : ℂ) - J) + r')))) =
      -(t * b * ((2 * M * ((k : ℂ) - J) + r) * (2 * M * ((l : ℂ) - J) + r'))) := by ring
  rw [e2]
  linear_combination (ζ ^ (b * r * r') * n75_m_G M ζ α δ 0 σ t 0 r ((k : ℂ) - J) *
    n75_m_G M ζ γ ε 0 σ' t 0 r' ((l : ℂ) - J) *
    cexp (-(t * b * ((2 * M * ((k : ℂ) - J) + r) * (2 * M * ((l : ℂ) - J) + r'))))) *
    (-1 : ℂ) ^ k * (-1) ^ l * (1 - hJ)

/-! ### `τ` on the four quadrants -/

lemma n75_p_ediv_two {α δ : ℤ} (hα : Odd α) (hδ : Odd δ) (m : ℤ) :
    2 * ((α * m ^ 2 + δ * m) / 2) = α * m ^ 2 + δ * m :=
  Int.mul_ediv_cancel' (n75_m_two_dvd hα hδ m)

lemma n75_p_E0_two {α δ : ℤ} (hα : Odd α) (hδ : Odd δ) (j : ℕ) :
    2 * n75_E0 α δ j = (α - 1) * j ^ 2 - (δ - 1) * j := by
  unfold n75_E0
  refine Int.mul_ediv_cancel' ?_
  obtain ⟨a, rfl⟩ := hα; obtain ⟨d, rfl⟩ := hδ
  exact ⟨a * j ^ 2 - d * j, by ring⟩

/-- On `m, n ≥ 0`: `τ(m, n)` is the term of `f`. -/
lemma n75_p_tau_nn {α δ b γ ε : ℤ} (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε)
    {σ σ' q : ℂ} (hq : q ≠ 0) (m n : ℕ) :
    n75_p_tau α δ b γ ε σ σ' q m n = n75_tH α δ b γ ε σ σ' q m n := by
  unfold n75_p_tau n75_p_v n75_tH n75_E
  rw [if_pos (by positivity), if_pos (by positivity), Int.toNat_natCast, Int.toNat_natCast]
  have e : ((α * (m : ℤ) ^ 2 + δ * m) / 2 + b * m * n + (γ * n ^ 2 + ε * n) / 2) =
      b * m * n + (α * (m : ℤ) ^ 2 + δ * m) / 2 + (γ * n ^ 2 + ε * n) / 2 := by ring
  rw [e, zpow_add₀ hq, zpow_add₀ hq]
  push_cast
  ring

/-- `c_j(α, δ)·c_{j′}(γ, ε − 2bj) = c_{j,j′}`. -/
lemma n75_p_cc_eq {α δ b γ ε : ℤ} (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε)
    {σ σ' q : ℂ} (hq : q ≠ 0) (j j' : ℕ) :
    n75_c α δ 0 σ q 0 j * n75_c γ (ε - 2 * b * j) 0 σ' q 0 j' = n75_cc α δ b γ ε σ σ' q j j' := by
  have hε' : Odd (ε - 2 * b * j) := by
    obtain ⟨e, rfl⟩ := hε; exact ⟨e - b * j, by ring⟩
  have h1 := n75_p_E0_two hγ hε' j'
  have h2 := n75_p_E0_two hγ hε j'
  have hE : n75_E0 γ (ε - 2 * b * j) j' = n75_E0 γ ε j' + b * j * j' := by
    have : 2 * n75_E0 γ (ε - 2 * b * j) j' = 2 * (n75_E0 γ ε j' + b * j * j') := by
      rw [h1, mul_add, h2]; ring
    exact mul_left_cancel₀ two_ne_zero this
  unfold n75_c n75_cc
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero]
  simp only [hE, zpow_add₀ hq]
  ring

/-- `c_{j′}(γ, ε)·c_j(α, δ − 2bj′) = c_{j,j′}`. -/
lemma n75_p_cc_eq_swap {α δ b γ ε : ℤ} (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε)
    {σ σ' q : ℂ} (hq : q ≠ 0) (j j' : ℕ) :
    n75_c γ ε 0 σ' q 0 j' * n75_c α (δ - 2 * b * j') 0 σ q 0 j = n75_cc α δ b γ ε σ σ' q j j' := by
  have hδ' : Odd (δ - 2 * b * j') := by
    obtain ⟨e, rfl⟩ := hδ; exact ⟨e - b * j', by ring⟩
  have h1 := n75_p_E0_two hα hδ' j
  have h2 := n75_p_E0_two hα hδ j
  have hE : n75_E0 α (δ - 2 * b * j') j = n75_E0 α δ j + b * j * j' := by
    have : 2 * n75_E0 α (δ - 2 * b * j') j = 2 * (n75_E0 α δ j + b * j * j') := by
      rw [h1, mul_add, h2]; ring
    exact mul_left_cancel₀ two_ne_zero this
  unfold n75_c n75_cc
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero]
  simp only [hE, zpow_add₀ hq]
  ring

/-- On `m, n < 0`: `τ(−j, −j′) = c_{j,j′}`. -/
lemma n75_p_tau_negneg {α δ b γ ε : ℤ} (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε)
    {σ σ' q : ℂ} (hq : q ≠ 0) {j j' : ℕ} (hj : 0 < j) (hj' : 0 < j') :
    n75_p_tau α δ b γ ε σ σ' q (-(j : ℤ)) (-(j' : ℤ)) = n75_cc α δ b γ ε σ σ' q j j' := by
  rw [← n75_p_cc_eq hα hδ hγ hε hq]
  unfold n75_p_tau n75_p_v
  rw [if_neg (by omega), if_neg (by omega), neg_neg, neg_neg, Int.toNat_natCast,
    Int.toNat_natCast]
  unfold n75_c
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero]
  have hε' : Odd (ε - 2 * b * j) := by
    obtain ⟨e, rfl⟩ := hε; exact ⟨e - b * j, by ring⟩
  have h1 := n75_p_E0_two hγ hε' j'
  have h2 := n75_p_E0_two hγ hε j'
  have hE : n75_E0 γ (ε - 2 * b * j) j' = n75_E0 γ ε j' + b * j * j' := by
    have : 2 * n75_E0 γ (ε - 2 * b * j) j' = 2 * (n75_E0 γ ε j' + b * j * j') := by
      rw [h1, mul_add, h2]; ring
    exact mul_left_cancel₀ two_ne_zero this
  rw [hE, zpow_add₀ hq, show b * -(j : ℤ) * -(j' : ℤ) = b * j * j' by ring]
  ring

/-- The term of `I(α, δ, σ)` (coupling `0`) at `h`. -/
lemma n75_p_I_term (α δ : ℤ) (σ q : ℂ) :
    n75_I α δ 0 σ q 0 = ∑' h : ℕ, σ ^ h * q ^ ((α * h ^ 2 + δ * h) / 2) /
      qPochhammer (-q) q h := by
  unfold n75_I
  congr 1; funext h; simp

/-- On `m < 0 ≤ n`: `τ(−j, n) = c_j·(the term of I(γ, ε − 2bj, σ′) at n)`. -/
lemma n75_p_tau_negnn {α δ b γ ε : ℤ} (hγ : Odd γ) (hε : Odd ε)
    {σ σ' q : ℂ} (hq : q ≠ 0) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    n75_p_tau α δ b γ ε σ σ' q (-(j : ℤ)) n = n75_c α δ 0 σ q 0 j *
      (σ' ^ n * q ^ ((γ * n ^ 2 + (ε - 2 * b * j) * n) / 2) / qPochhammer (-q) q n) := by
  unfold n75_p_tau n75_p_v
  rw [if_neg (by omega), if_pos (by positivity), neg_neg, Int.toNat_natCast, Int.toNat_natCast]
  have h1 := n75_p_ediv_two hγ hε n
  have hε' : Odd (ε - 2 * b * j) := by
    obtain ⟨e, rfl⟩ := hε; exact ⟨e - b * j, by ring⟩
  have h2 := n75_p_ediv_two hγ hε' n
  have hE : (γ * (n : ℤ) ^ 2 + (ε - 2 * b * j) * n) / 2 =
      b * -(j : ℤ) * n + (γ * n ^ 2 + ε * n) / 2 := by
    have : 2 * ((γ * (n : ℤ) ^ 2 + (ε - 2 * b * j) * n) / 2) =
        2 * (b * -(j : ℤ) * n + (γ * n ^ 2 + ε * n) / 2) := by
      rw [h2, mul_add, h1]; ring
    exact mul_left_cancel₀ two_ne_zero this
  rw [hE, zpow_add₀ hq]
  ring

/-- On `n < 0 ≤ m`: `τ(m, −j′) = c′_{j′}·(the term of I(α, δ − 2bj′, σ) at m)`. -/
lemma n75_p_tau_nnneg {α δ b γ ε : ℤ} (hα : Odd α) (hδ : Odd δ)
    {σ σ' q : ℂ} (hq : q ≠ 0) {j' : ℕ} (hj' : 0 < j') (m : ℕ) :
    n75_p_tau α δ b γ ε σ σ' q m (-(j' : ℤ)) = n75_c γ ε 0 σ' q 0 j' *
      (σ ^ m * q ^ ((α * m ^ 2 + (δ - 2 * b * j') * m) / 2) / qPochhammer (-q) q m) := by
  unfold n75_p_tau n75_p_v
  rw [if_pos (by positivity), if_neg (by omega), neg_neg, Int.toNat_natCast, Int.toNat_natCast]
  have h1 := n75_p_ediv_two hα hδ m
  have hδ' : Odd (δ - 2 * b * j') := by
    obtain ⟨e, rfl⟩ := hδ; exact ⟨e - b * j', by ring⟩
  have h2 := n75_p_ediv_two hα hδ' m
  have hE : (α * (m : ℤ) ^ 2 + (δ - 2 * b * j') * m) / 2 =
      b * m * -(j' : ℤ) + (α * m ^ 2 + δ * m) / 2 := by
    have : 2 * ((α * (m : ℤ) ^ 2 + (δ - 2 * b * j') * m) / 2) =
        2 * (b * m * -(j' : ℤ) + (α * m ^ 2 + δ * m) / 2) := by
      rw [h2, mul_add, h1]; ring
    exact mul_left_cancel₀ two_ne_zero this
  rw [hE, zpow_add₀ hq]
  ring

/-! ### Norms -/

lemma n75_p_norm_cross (b : ℤ) (t : ℝ) (r r' : ℕ) (k l : ℂ) :
    ‖cexp (-(t * b * ((2 * M * k + r) * (2 * M * l + r'))))‖ =
      Real.exp (-(t * (b * ((2 * M * k.re + r) * (2 * M * l.re + r') -
        (2 * M * k.im) * (2 * M * l.im))))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, add_re, add_im,
    mul_im, natCast_re, natCast_im]
  norm_num
  ring

lemma n75_p_norm_G (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (α δ b γ ε : ℤ) (σ σ' : ℂ) (t : ℝ)
    (r r' : ℕ) (k l : ℂ) :
    ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' k l‖ = ‖n75_m_G M ζ α δ 0 σ t 0 r k‖ *
      ‖n75_m_G M ζ γ ε 0 σ' t 0 r' l‖ * Real.exp (-(t * (b * ((2 * M * k.re + r) *
        (2 * M * l.re + r') - (2 * M * k.im) * (2 * M * l.im))))) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  unfold n75_p_G
  rw [norm_mul, norm_mul, norm_mul, norm_zpow, hζ1, one_zpow, one_mul, n75_p_norm_cross]

/-- **`g_r` on the left line** `Re k = −J − ½` (`J ≥ 1`), for `Θ = N²t|y| ≤ 2π`:
`|g_r(k)| ≤ C·(t^J/t^p)·(1 + |y|)^J·e^{(αΘ²/2 + πΘ/2 − Θ²/4)/(N²t)}`. -/
theorem n75_p_G1_left (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ : ℤ} (hα : 1 ≤ α)
    {σ : ℂ} (hσ : σ ^ 2 = 1) :
    ∃ p : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ,
      r < 2 * M → ∀ y : ℝ, (2 * M : ℝ) ^ 2 * t * |y| ≤ 2 * π →
      ‖n75_m_G M ζ α δ 0 σ t 0 r ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I)‖ ≤
        C * t ^ J / t ^ p * (1 + |y|) ^ J *
          Real.exp ((α * ((2 * M : ℝ) ^ 2 * t * |y|) ^ 2 / 2 +
            π * ((2 * M : ℝ) ^ 2 * t * |y|) / 2 - ((2 * M : ℝ) ^ 2 * t * |y|) ^ 2 / 4) /
            ((2 * M : ℝ) ^ 2 * t)) := by
  obtain ⟨p, hD⟩ := n75_m_P172d hζ hM
  refine ⟨p, fun J hJ ↦ ?_⟩
  obtain ⟨C, hC, hDJ⟩ := hD J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  refine ⟨C * Real.exp (|(δ : ℝ)| * (2 * M) * (J + 2) / 2), by positivity,
    fun t ht ht1 r hr y hy ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set k : ℂ := (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I with hk
  have hkre : k.re = -(J : ℝ) - 1 / 2 := by simp [hk]
  have hkim : k.im = y := by simp [hk]
  have hGs := n75_m_gauss_le (δ := δ) (b := 0) (M := M) hα ht ht1 (le_of_eq hkre.symm) 0 r hr
    (τ := k.im)
  have hmax : max ((2 * M : ℝ) ^ 2 * t * k.re) 0 = 0 := by
    apply max_eq_right
    rw [hkre]
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    nlinarith
  rw [hmax] at hGs
  have hDk := hDJ t ht ht1 r hr y hy
  set Θ : ℝ := (2 * M : ℝ) ^ 2 * t * |y| with hΘd
  have hA : -(t * ((α * ((2 * M * k.re + r) ^ 2 - (2 * M * k.im) ^ 2) + δ * (2 * M * k.re + r)) /
        2 + ((0 : ℤ) : ℝ) * ((0 : ℕ) : ℝ) * (2 * M * k.re + r))) ≤
        α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| * (2 * M) * (J + 2) / 2 := by
    have e : (-(α * (0 : ℝ) ^ 2 / 2) - ((0 : ℤ) : ℝ) * (2 * M * (((0 : ℕ) : ℝ) * t)) * 0 +
        α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * 0 / (2 * (2 * M)) = α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) := by
      rw [hkim, ← hΘd]; ring
    have e2 : |((0 : ℤ) : ℝ)| * (2 * M) * (J + 2) * (((0 : ℕ) : ℝ) * t) = 0 := by simp
    linarith
  have hnG : ‖n75_m_G M ζ α δ 0 σ t 0 r k‖ = Real.exp (-(t * ((α * ((2 * M * k.re + r) ^ 2 -
      (2 * M * k.im) ^ 2) + δ * (2 * M * k.re + r)) / 2 +
        ((0 : ℤ) : ℝ) * ((0 : ℕ) : ℝ) * (2 * M * k.re + r)))) * ‖n75_m_D M ζ t r k‖ := by
    unfold n75_m_G
    rw [norm_mul, norm_mul, norm_mul, norm_pow, n75_m_norm_sigma hσ, one_pow, one_mul,
      norm_zpow, hζ1, one_zpow, one_mul, n75_m_norm_cexp_Phi]
  rw [hnG]
  calc Real.exp _ * ‖n75_m_D M ζ t r k‖
      ≤ Real.exp (α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| * (2 * M) * (J + 2) / 2) *
        (C * t ^ J / t ^ p * (1 + |y|) ^ J *
          Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t))) := by
        gcongr
    _ = _ := by
        rw [Real.exp_add]
        have e : (α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) =
            α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) + (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)
          := by ring
        rw [e, Real.exp_add]
        ring

end MockTheta.N75
