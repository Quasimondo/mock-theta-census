module

public import MockTheta.N32Delta
public import MockTheta.N25P332
import Mathlib.Tactic

/-!
# The coefficients of `Δ` in the form of v247 Theorem 269

With `c₃ = θ₃·Σ_n n25_cone5(5n + 1)qⁿ` (`MockTheta.N32.n32_delta_phi`) we show the formal step

  `c₃(2k) = (θ₄·a_φ)(k)`,  `a_φ = θ₄·φ₁₀,even` (`n25_faφ`)              (`n35_c3_even_phi`)

and likewise for `ψ` (`n35_c3_even_psi`): by v245 Lemma P332 (`n25_a_conv_phi`),
`Σ_n n25_cone5(5n + 1)qⁿ = θ₄φ₁₀`, and `θ₃θ₄ = θ₄(q²)²` (`n25_fth_mul`), so
`c₃ = θ₄(q²)²φ₁₀` and its even part is `θ₄²φ₁₀,even = θ₄·a_φ`. Hence (`n35_delta_phi`,
`n35_delta_psi`)

  `L̂_φ − R̂_φ = q^{1/10}·Σ_k (θ₄·(a_φ − cone10φ))(k)·q^k`,
  `L̂_ψ − R̂_ψ = q^{−1/10}·Σ_k (θ₄·(a_ψ − cone10ψ))(k)·q^k`,

whose coefficients vanish for `k ≤ B` iff `a_φ(m) = cone10φ(m)` for `m ≤ B`
(`n35_conv_θ4_eq_zero_iff`).
-/

@[expose] public section

noncomputable section

open Finset PowerSeries MockTheta.N25

namespace MockTheta.N35

/-! ### Dilation and even part of power series -/

/-- `A(q²)`. -/
def n35_dil (A : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ if 2 ∣ n then coeff (n / 2) A else 0

/-- `Σ_k F[2k] q^k`. -/
def n35_ev (F : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ coeff (2 * k) F

/-- `ev(A(q²)·F) = A·ev(F)`. -/
theorem n35_ev_dil_mul (A F : ℤ⟦X⟧) : n35_ev (n35_dil A * F) = A * n35_ev F := by
  ext k
  rw [n35_ev, coeff_mk, coeff_mul, coeff_mul]
  simp only [n35_dil, n35_ev, coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  -- split the sum over `i < 2k + 1` into even and odd `i`
  have h : ∀ i ∈ range (2 * k + 1), (if 2 ∣ i then coeff (i / 2) A else 0) * coeff (2 * k - i) F
      = if i % 2 = 0 then coeff (i / 2) A * coeff (2 * (k - i / 2)) F else 0 := by
    intro i hi
    rw [mem_range] at hi
    by_cases h2 : i % 2 = 0
    · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero h2), ite_eq_left h2]
      rw [show 2 * k - i = 2 * (k - i / 2) by omega]
    · rw [ite_eq_right (fun h ↦ h2 (Nat.mod_eq_zero_of_dvd h)), ite_eq_right h2, zero_mul]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i ↦ i / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
  · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
  · intro i hi; simp only [mem_filter, mem_range] at hi; omega
  · intro j _; omega
  · intro i _; rfl

theorem n35_coeff_fth_two (w : ℤ → ℤ) (n : ℕ) :
    coeff n (n25_fth 2 w) = if 2 ∣ n then coeff (n / 2) (n25_fth 1 w) else 0 := by
  rw [n25_fcoeff_fth (by norm_num) w (le_refl n)]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [n25_fcoeff_fth (by norm_num) w (show 2 * m / 2 ≤ 2 * m by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : 2 * m / 2 = m := by omega
    rw [this]
    congr 1
    apply propext
    push_cast
    constructor <;> intro h <;> linarith
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    intro hk
    apply h
    refine ⟨(k ^ 2).toNat, ?_⟩
    have : (0 : ℤ) ≤ k ^ 2 := sq_nonneg k
    omega

theorem n35_fth_two (w : ℤ → ℤ) : n25_fth 2 w = n35_dil (n25_fth 1 w) := by
  ext n
  rw [n35_coeff_fth_two, n35_dil, coeff_mk]

theorem n35_mk_conv (a b : ℕ → ℤ) :
    PowerSeries.mk (n25_conv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  rw [coeff_mk, n25_fcoeff_mk_mul]

/-- `θ₃θ₄·F` has even part `θ₄²·ev(F)`. -/
theorem n35_ev_th3_th4 (F : ℤ⟦X⟧) :
    n35_ev (PowerSeries.mk n25_θ3c * (PowerSeries.mk n25_θ4c * F)) =
      PowerSeries.mk n25_θ4c * (PowerSeries.mk n25_θ4c * n35_ev F) := by
  have h1 := n25_fth_mul one_pos
  rw [← n25_fθ3, ← n25_fθ4, show 2 * 1 = 2 by rfl, n35_fth_two, ← n25_fθ4] at h1
  rw [← mul_assoc, h1, mul_assoc, n35_ev_dil_mul, n35_ev_dil_mul]

/-! ### The formal step -/

/-- **`c₃(2k) = (θ₄·a_φ)(k)`**: the even coefficients of `θ₃·Σ_n n25_cone5(5n + 1)qⁿ` are those
of `θ₄·a_φ`, `a_φ = θ₄·φ₁₀,even`. -/
theorem n35_c3_even_phi (k : ℕ) :
    n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n + 1)) (2 * k) = n25_conv n25_θ4c n25_faφ k := by
  have e1 : PowerSeries.mk (fun n ↦ n25_cone5 (5 * n + 1)) =
      PowerSeries.mk n25_θ4c * PowerSeries.mk n25_cφ := by
    rw [← n35_mk_conv]; congr 1; funext n; exact (n25_a_conv_phi n).symm
  have e2 : n35_ev (PowerSeries.mk n25_cφ) = PowerSeries.mk fun k ↦ n25_cφ (2 * k) := by
    ext k; simp [n35_ev]
  have h := congrArg (coeff k) (n35_ev_th3_th4 (PowerSeries.mk n25_cφ))
  rw [n35_ev, coeff_mk, ← e1, n25_fcoeff_mk_mul, e2, ← n35_mk_conv, n25_fcoeff_mk_mul] at h
  rw [h]
  rfl

/-- **`c₃′(2k) = (θ₄·a_ψ)(k)`**. -/
theorem n35_c3_even_psi (k : ℕ) :
    n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n - 1)) (2 * k) = n25_conv n25_θ4c n25_faψ k := by
  have e1 : PowerSeries.mk (fun n ↦ n25_cone5 (5 * n - 1)) =
      PowerSeries.mk n25_θ4c * PowerSeries.mk n25_cψ := by
    rw [← n35_mk_conv]; congr 1; funext n; exact (n25_a_conv_psi n).symm
  have e2 : n35_ev (PowerSeries.mk n25_cψ) = PowerSeries.mk fun k ↦ n25_cψ (2 * k) := by
    ext k; simp [n35_ev]
  have h := congrArg (coeff k) (n35_ev_th3_th4 (PowerSeries.mk n25_cψ))
  rw [n35_ev, coeff_mk, ← e1, n25_fcoeff_mk_mul, e2, ← n35_mk_conv, n25_fcoeff_mk_mul] at h
  rw [h]
  rfl

theorem n35_conv_sub (a b b' : ℕ → ℤ) (n : ℕ) :
    n25_conv a b n - n25_conv a b' n = n25_conv a (fun k ↦ b k - b' k) n := by
  simp only [n25_conv, ← Finset.sum_sub_distrib, mul_sub]

/-- The coefficients of `Δ_φ`. -/
def n35_dφ (k : ℕ) : ℤ := n25_conv n25_θ4c (fun m ↦ n25_faφ m - n25_cone10φ m) k

/-- The coefficients of `Δ_ψ`. -/
def n35_dψ (k : ℕ) : ℤ := n25_conv n25_θ4c (fun m ↦ n25_faψ m - n25_cone10ψ m) k

open Complex Real QSeries.Indefinite in
/-- **`Δ_φ` with the coefficients of v247 Theorem 269**:
`L̂_φ − R̂_φ = q^{1/10}·Σ_k (θ₄·(a_φ − cone10φ))(k)·q^k`. -/
theorem n35_delta_phi (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat 2 1 τ - Rhat 1 τ = cexp (2 * π * I * τ / 10) * ∑' k : ℕ,
      (n35_dφ k : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) := by
  rw [MockTheta.N32.n32_delta_phi τ hτ]
  congr 2
  funext k
  rw [n35_c3_even_phi, n35_conv_sub]
  rfl

open Complex Real QSeries.Indefinite in
/-- **`Δ_ψ` with the coefficients of v247 Theorem 269**:
`L̂_ψ − R̂_ψ = q^{−1/10}·Σ_k (θ₄·(a_ψ − cone10ψ))(k)·q^k`. -/
theorem n35_delta_psi (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat 4 (-1) τ - Rhat (-3) τ = cexp (-(2 * π * I * τ / 10)) * ∑' k : ℕ,
      (n35_dψ k : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) := by
  rw [MockTheta.N32.n32_delta_psi τ hτ]
  congr 2
  funext k
  rw [n35_c3_even_psi, n35_conv_sub]
  rfl

/-- `θ₄ ⋆ e` vanishes up to `B` iff `e` does (`θ₄c(0) = 1`). -/
theorem n35_conv_θ4_eq_zero_iff (e : ℕ → ℤ) (B : ℕ) :
    (∀ k ≤ B, n25_conv n25_θ4c e k = 0) ↔ ∀ m ≤ B, e m = 0 := by
  have h0 : n25_θ4c 0 = 1 := by simp [n25_θ4c]
  constructor
  · intro h m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hk := h m hm
      rw [n25_conv, Finset.sum_range_succ', Nat.sub_zero, h0, one_mul] at hk
      have hs : ∑ i ∈ range m, n25_θ4c (i + 1) * e (m - (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [mem_range] at hi; rw [ih _ (by omega) (by omega), mul_zero]
      linarith
  · intro h k hk
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [mem_range] at hi; rw [h _ (by omega), mul_zero]

/-- `θ₄ ⋆ e = 0` iff `e = 0`. -/
theorem n35_conv_θ4_eq_zero_iff_all (e : ℕ → ℤ) :
    (∀ k, n25_conv n25_θ4c e k = 0) ↔ ∀ m, e m = 0 :=
  ⟨fun h m ↦ (n35_conv_θ4_eq_zero_iff e m).1 (fun k _ ↦ h k) m le_rfl,
    fun h k ↦ (n35_conv_θ4_eq_zero_iff e k).2 (fun m _ ↦ h m) k le_rfl⟩

end MockTheta.N35
