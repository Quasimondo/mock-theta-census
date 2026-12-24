module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# v91 Proposition W: solutions with poles on one spiral

Let `0 < |Q| < 1`, `|E| > 1`, `C ≠ 0`, `z_k = C·Qᵏ`. The sequences `(r_k)_{k ∈ ℤ}` with
`r_k = z_k·(r_{k−1} + E·r_{k−2})` form a space of dimension `2`, each of them is absolutely
summable, and for `Σ r_k = 0` the function `U(z) = Σ_k r_k/(z − z_k)` solves
`L_E·U = U(z) − (z/Q)·U(z/Q) − E·(z/Q²)·U(z/Q²) = 0`, with at most simple poles, on `C·Q^ℤ`
only. There is a nonzero one.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N55

open Filter Topology Set Function

section Rec

variable {F : Type*} [Field F]

/-- Forward pairs `(r_n, r_{n+1})` of `r_k = a_k·r_{k−1} + b_k·r_{k−2}`. -/
def n55e_recF (a b : ℤ → F) (u v : F) : ℕ → F × F
  | 0 => (u, v)
  | n + 1 => ((n55e_recF a b u v n).2,
      a (n + 2) * (n55e_recF a b u v n).2 + b (n + 2) * (n55e_recF a b u v n).1)

/-- Backward pairs `(r_{−n}, r_{−n+1})`. -/
def n55e_recB (a b : ℤ → F) (u v : F) : ℕ → F × F
  | 0 => (u, v)
  | n + 1 => (((n55e_recB a b u v n).2 - a (-n + 1) * (n55e_recB a b u v n).1) / b (-n + 1),
      (n55e_recB a b u v n).1)

/-- The two-sided solution with `r₀ = u`, `r₁ = v`. -/
def n55e_rec (a b : ℤ → F) (u v : F) (k : ℤ) : F :=
  if 0 ≤ k then (n55e_recF a b u v k.toNat).1 else (n55e_recB a b u v (-k).toNat).1

theorem n55e_rec_nat (a b : ℤ → F) (u v : F) (n : ℕ) :
    n55e_rec a b u v n = (n55e_recF a b u v n).1 ∧
      n55e_rec a b u v (n + 1) = (n55e_recF a b u v n).2 := by
  constructor
  · simp [n55e_rec]
  · have : n55e_rec a b u v ((n + 1 : ℕ) : ℤ) = (n55e_recF a b u v (n + 1)).1 := by
      simp only [n55e_rec, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    push_cast at this
    rw [this]; rfl

theorem n55e_rec_neg (a b : ℤ → F) (u v : F) (n : ℕ) :
    n55e_rec a b u v (-n) = (n55e_recB a b u v n).1 ∧
      n55e_rec a b u v (-n + 1) = (n55e_recB a b u v n).2 := by
  induction n with
  | zero =>
    have h := n55e_rec_nat a b u v 0
    simp only [Nat.cast_zero, neg_zero, zero_add] at h ⊢
    exact ⟨by rw [h.1]; rfl, by rw [h.2]; rfl⟩
  | succ n ih =>
    constructor
    · have h1 : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
      simp only [n55e_rec, h1, ite_false, neg_neg, Int.toNat_natCast]
    · rw [show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring, ih.1]
      rfl

theorem n55e_rec_spec {a b : ℤ → F} (hb : ∀ k, b k ≠ 0) (u v : F) :
    (∀ k, n55e_rec a b u v k = a k * n55e_rec a b u v (k - 1) + b k * n55e_rec a b u v (k - 2))
      ∧ n55e_rec a b u v 0 = u ∧ n55e_rec a b u v 1 = v := by
  refine ⟨fun k ↦ ?_, by simp [n55e_rec, n55e_recF], ?_⟩
  · rcases le_or_gt 2 k with hk | hk
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨(k - 2).toNat, by omega⟩
      have h0 := n55e_rec_nat a b u v n
      have h1 := n55e_rec_nat a b u v (n + 1)
      rw [show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring, h1.2,
        show ((n + 1 : ℕ) : ℤ) + 1 - 1 = (n : ℤ) + 1 by push_cast; ring, h0.2,
        show ((n + 1 : ℕ) : ℤ) + 1 - 2 = (n : ℤ) by push_cast; ring, h0.1]
      simp only [n55e_recF]
      push_cast; ring_nf
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n + 1 := ⟨(1 - k).toNat, by omega⟩
      have h0 := n55e_rec_neg a b u v n
      have h1 := n55e_rec_neg a b u v (n + 1)
      rw [h0.2, show -(n : ℤ) + 1 - 1 = -n by ring, h0.1,
        show -(n : ℤ) + 1 - 2 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, h1.1]
      simp only [n55e_recB]
      field_simp [hb (-n + 1)]
      ring
  · simpa [n55e_recF] using (n55e_rec_nat a b u v 0).2

/-- A solution with `r₀ = r₁ = 0` is `0` (all `b_k ≠ 0`). -/
theorem n55e_rec_unique {a b : ℤ → F} (hb : ∀ k, b k ≠ 0) {r : ℤ → F}
    (hr : ∀ k, r k = a k * r (k - 1) + b k * r (k - 2)) (h0 : r 0 = 0) (h1 : r 1 = 0) (k : ℤ) :
    r k = 0 := by
  have hf : ∀ n : ℕ, r n = 0 ∧ r (n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := hr ((n : ℤ) + 2)
      rw [show (n : ℤ) + 2 - 1 = n + 1 by ring, show (n : ℤ) + 2 - 2 = n by ring, ih.1,
        ih.2] at this
      push_cast; rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]; simpa using this
  have hbk : ∀ n : ℕ, r (-n) = 0 ∧ r (-n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have := hr (-(n : ℤ) + 1)
      rw [show -(n : ℤ) + 1 - 1 = -n by ring, ih.1, ih.2] at this
      refine ⟨?_, ?_⟩
      · push_cast
        rw [show -((n : ℤ) + 1) = -n + 1 - 2 by ring]
        simpa [hb (-n + 1)] using this.symm
      · push_cast; rw [show -((n : ℤ) + 1) + 1 = -n by ring]; exact ih.1
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact (hf n).1
  · exact (hbk n).1

end Rec

/-- Summability from a decay `s_{n+2} ≤ θ·max(s_{n+1}, s_n)`, `0 ≤ θ < 1`, for `n ≥ n₀`. -/
theorem n55e_summable_of_rec_le {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (n₀ : ℕ) (hrec : ∀ n, n₀ ≤ n → s (n + 2) ≤ θ * max (s (n + 1)) (s n)) :
    Summable s := by
  set m : ℕ → ℝ := fun n ↦ max (s (n + 1)) (s n) with hm
  have hm0 : ∀ n, 0 ≤ m n := fun n ↦ (hs n).trans (le_max_right _ _)
  have step1 : ∀ n, n₀ ≤ n → m (n + 1) ≤ m n := by
    intro n hn
    refine max_le ((hrec n hn).trans ?_) (le_max_left _ _)
    nlinarith [hm0 n]
  have step2 : ∀ n, n₀ ≤ n → m (n + 2) ≤ θ * m n := by
    intro n hn
    refine max_le ?_ (hrec n hn)
    calc s (n + 1 + 2) ≤ θ * m (n + 1) := hrec (n + 1) (by omega)
      _ ≤ θ * m n := by gcongr; exact step1 n hn
  have hev : ∀ j : ℕ, m (n₀ + 2 * j) ≤ θ ^ j * m n₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc m (n₀ + 2 * (j + 1)) = m (n₀ + 2 * j + 2) := by ring_nf
        _ ≤ θ * m (n₀ + 2 * j) := step2 _ (by omega)
        _ ≤ θ * (θ ^ j * m n₀) := by gcongr
        _ = θ ^ (j + 1) * m n₀ := by ring
  have hod : ∀ j : ℕ, m (n₀ + (2 * j + 1)) ≤ θ ^ j * m n₀ := fun j ↦
    (show m (n₀ + (2 * j + 1)) ≤ m (n₀ + 2 * j) by
      simpa [add_assoc] using step1 (n₀ + 2 * j) (by omega)).trans (hev j)
  have hg : Summable fun j : ℕ ↦ θ ^ j * m n₀ :=
    (summable_geometric_of_lt_one hθ0 hθ).mul_right _
  have hsle : ∀ n, s n ≤ m n := fun n ↦ le_max_right _ _
  have e1 : Summable fun j ↦ s (n₀ + 2 * j) := Summable.of_nonneg_of_le (fun _ ↦ hs _)
    (fun j ↦ (hsle _).trans (hev j)) hg
  have e2 : Summable fun j ↦ s (n₀ + (2 * j + 1)) := Summable.of_nonneg_of_le (fun _ ↦ hs _)
    (fun j ↦ (hsle _).trans (hod j)) hg
  have : Summable fun n ↦ s (n₀ + n) := (e1.hasSum.even_add_odd e2.hasSum).summable
  exact (summable_nat_add_iff n₀).mp (by simpa [add_comm] using this)

section W

variable {Q E C : ℂ}

/-- The space of sequences with `r_k = z_k·(r_{k−1} + E·r_{k−2})`, `z_k = C·Qᵏ`. -/
def n55e_W_sols (Q E C : ℂ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {r | ∀ k : ℤ, r k = C * Q ^ k * (r (k - 1) + E * r (k - 2))}
  add_mem' := by
    intro r s hr hs k
    simp only [mem_ofPred_eq, Pi.add_apply] at hr hs ⊢
    rw [hr k, hs k]; ring
  zero_mem' := by intro k; simp
  smul_mem' := by
    intro c r hr k
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hr ⊢
    rw [hr k]; ring

theorem n55e_W_mem {r : ℤ → ℂ} :
    r ∈ n55e_W_sols Q E C ↔ ∀ k : ℤ, r k = C * Q ^ k * (r (k - 1) + E * r (k - 2)) :=
  Iff.rfl

theorem n55e_W_mem_iff_rec {r : ℤ → ℂ} :
    r ∈ n55e_W_sols Q E C ↔
      ∀ k, r k = C * Q ^ k * r (k - 1) + C * Q ^ k * E * r (k - 2) := by
  rw [n55e_W_mem]
  exact forall_congr' fun k ↦ by constructor <;> intro h <;> rw [h] <;> ring

/-- The solution with `r₀ = u`, `r₁ = v`. -/
def n55e_W_sol (Q E C u v : ℂ) : ℤ → ℂ :=
  n55e_rec (fun k ↦ C * Q ^ k) (fun k ↦ C * Q ^ k * E) u v

theorem n55e_W_sol_spec (hQ0 : Q ≠ 0) (hE : E ≠ 0) (hC : C ≠ 0) (u v : ℂ) :
    n55e_W_sol Q E C u v ∈ n55e_W_sols Q E C ∧ n55e_W_sol Q E C u v 0 = u ∧
      n55e_W_sol Q E C u v 1 = v := by
  have hb : ∀ k : ℤ, C * Q ^ k * E ≠ 0 := fun k ↦
    mul_ne_zero (mul_ne_zero hC (zpow_ne_zero k hQ0)) hE
  obtain ⟨h1, h2, h3⟩ := n55e_rec_spec (a := fun k ↦ C * Q ^ k) hb u v
  exact ⟨n55e_W_mem_iff_rec.mpr h1, h2, h3⟩

/-- **Proposition W, the dimension**: the solutions form a space of dimension `2`. -/
theorem n55e_W_finrank (hQ0 : Q ≠ 0) (hE : E ≠ 0) (hC : C ≠ 0) :
    Module.finrank ℂ (n55e_W_sols Q E C) = 2 := by
  have hb : ∀ k : ℤ, C * Q ^ k * E ≠ 0 := fun k ↦
    mul_ne_zero (mul_ne_zero hC (zpow_ne_zero k hQ0)) hE
  let φ : n55e_W_sols Q E C →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun r ↦ (r.1 0, r.1 1)
      map_add' := fun r s ↦ rfl
      map_smul' := fun c r ↦ rfl }
  have hφ : Function.Bijective φ := by
    constructor
    · intro r s hrs
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hrs
      apply Subtype.ext
      funext k
      have hd : (r.1 - s.1) ∈ n55e_W_sols Q E C := sub_mem r.2 s.2
      have := n55e_rec_unique hb (n55e_W_mem_iff_rec.mp hd) (by simp [hrs.1]) (by simp [hrs.2]) k
      exact sub_eq_zero.mp this
    · rintro ⟨u, v⟩
      obtain ⟨h1, h2, h3⟩ := n55e_W_sol_spec hQ0 hE hC u v
      exact ⟨⟨_, h1⟩, by simp [φ, h2, h3]⟩
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Proposition W, summability**: every solution is absolutely summable (`|E| > 1`). -/
theorem n55e_W_summable (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hE : 1 < ‖E‖) (hC : C ≠ 0)
    {r : ℤ → ℂ} (hr : r ∈ n55e_W_sols Q E C) : Summable fun k ↦ ‖r k‖ := by
  rw [n55e_W_mem] at hr
  have ht0 : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  set t := ‖Q‖ with ht
  have hC0 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hE0 : 0 < ‖E‖ := by linarith
  refine Summable.of_nat_of_neg ?_ ?_
  · -- forward
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (by positivity : (0 : ℝ) < 1 / (2 * (‖C‖ * (1 + ‖E‖)))) hQ
    refine n55e_summable_of_rec_le (fun _ ↦ norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) N fun n hn ↦ ?_
    have h := hr ((n + 2 : ℕ) : ℤ)
    rw [show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by push_cast; ring, zpow_natCast] at h
    have htn : t ^ (n + 2) ≤ t ^ N := pow_le_pow_of_le_one ht0.le hQ.le (by omega)
    have hb : ‖C‖ * t ^ (n + 2) * (1 + ‖E‖) ≤ 1 / 2 := by
      have := hN.le
      rw [le_div_iff₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_right htn (by positivity : 0 ≤ ‖C‖ * (1 + ‖E‖))
      nlinarith
    change ‖r ((n + 2 : ℕ) : ℤ)‖ ≤ 1 / 2 * max ‖r ((n + 1 : ℕ) : ℤ)‖ ‖r (n : ℤ)‖
    rw [h]
    set mx := max ‖r ((n + 1 : ℕ) : ℤ)‖ ‖r (n : ℤ)‖
    have h1 : ‖r ((n + 1 : ℕ) : ℤ)‖ ≤ mx := le_max_left _ _
    have h2 : ‖r (n : ℤ)‖ ≤ mx := le_max_right _ _
    calc ‖C * Q ^ (n + 2) * (r ((n + 1 : ℕ) : ℤ) + E * r (n : ℤ))‖
        ≤ ‖C‖ * t ^ (n + 2) * (‖r ((n + 1 : ℕ) : ℤ)‖ + ‖E‖ * ‖r (n : ℤ)‖) := by
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ‖C‖ * t ^ (n + 2) * (mx + ‖E‖ * mx) := by gcongr
      _ = ‖C‖ * t ^ (n + 2) * (1 + ‖E‖) * mx := by ring
      _ ≤ 1 / 2 * mx := by gcongr
  · -- backward
    set ε := (‖E‖ - 1) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε * ‖C‖) hQ
    have hθ : (1 + ε) / ‖E‖ < 1 := by rw [div_lt_one hE0, hε]; linarith
    refine n55e_summable_of_rec_le (fun _ ↦ norm_nonneg _) (by positivity) hθ N fun n hn ↦ ?_
    have h := hr (-(n : ℤ))
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show -(n : ℤ) - 2 = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast] at h
    have hQn : Q ^ n ≠ 0 := pow_ne_zero n hQ0
    have hrec : r (-((n + 2 : ℕ) : ℤ)) =
        (Q ^ n / C * r (-(n : ℤ)) - r (-((n + 1 : ℕ) : ℤ))) / E := by
      have hE' : E ≠ 0 := norm_pos_iff.mp hE0
      field_simp
      rw [h]; field_simp; ring
    have htn : t ^ n ≤ t ^ N := pow_le_pow_of_le_one ht0.le hQ.le hn
    have hb : t ^ n / ‖C‖ ≤ ε := by rw [div_le_iff₀ hC0]; linarith
    set mx := max ‖r (-((n + 1 : ℕ) : ℤ))‖ ‖r (-(n : ℤ))‖
    have h1 : ‖r (-((n + 1 : ℕ) : ℤ))‖ ≤ mx := le_max_left _ _
    have h2 : ‖r (-(n : ℤ))‖ ≤ mx := le_max_right _ _
    have hmx : 0 ≤ mx := h2.trans' (norm_nonneg _)
    change ‖r (-((n + 2 : ℕ) : ℤ))‖ ≤ (1 + ε) / ‖E‖ * mx
    rw [hrec, norm_div, div_le_iff₀ hE0]
    calc ‖Q ^ n / C * r (-(n : ℤ)) - r (-((n + 1 : ℕ) : ℤ))‖
        ≤ t ^ n / ‖C‖ * ‖r (-(n : ℤ))‖ + ‖r (-((n + 1 : ℕ) : ℤ))‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_div, norm_pow]
      _ ≤ ε * mx + mx := by gcongr
      _ = (1 + ε) / ‖E‖ * mx * ‖E‖ := by field_simp; ring

/-- The spiral `C·Q^ℤ`. -/
def n55e_W_spiral (Q C : ℂ) : Set ℂ := range fun k : ℤ ↦ C * Q ^ k

/-- `U(z) = Σ_k r_k/(z − z_k)`. -/
def n55e_W_U (Q C : ℂ) (r : ℤ → ℂ) (z : ℂ) : ℂ := ∑' k : ℤ, r k / (z - C * Q ^ k)

/-- Near a point `z₀ ≠ 0` outside (a part of) the spiral, the distances to (that part of) the
spiral are bounded below uniformly. -/
theorem n55e_W_local (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (P : ℤ → Prop) (hP : ∀ k, P k → z₀ ≠ C * Q ^ k) :
    ∃ δ > 0, ∃ m > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ k, P k → m ≤ ‖w - C * Q ^ k‖ := by
  have ht0 : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  set t := ‖Q‖ with ht
  have hC0 : 0 < ‖C‖ := norm_pos_iff.mpr hC
  set a := ‖z₀‖ with ha
  have ha0 : 0 < a := norm_pos_iff.mpr hz₀
  obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < a / 4 / ‖C‖) hQ
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ‖C‖ / (4 * a)) hQ
  set K : ℕ := max K₁ K₂
  have hsmall : ∀ k : ℤ, (K : ℤ) ≤ k → ‖C * Q ^ k‖ ≤ a / 4 := by
    intro k hk
    rw [norm_mul, norm_zpow]
    have h1 : t ^ k ≤ t ^ (K₁ : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ ht0 hQ.le (le_trans (by simp [K]) hk)
    rw [zpow_natCast] at h1
    have := (lt_div_iff₀ hC0).mp (by simpa using hK₁) |>.le
    nlinarith
  have hlarge : ∀ k : ℤ, k ≤ -(K : ℤ) → 4 * a ≤ ‖C * Q ^ k‖ := by
    intro k hk
    rw [norm_mul, norm_zpow]
    have h1 : t ^ (-(K₂ : ℤ)) ≤ t ^ k :=
      zpow_le_zpow_right_of_le_one₀ ht0 hQ.le (le_trans hk (by simp [K]))
    rw [zpow_neg, zpow_natCast] at h1
    have h2 : t ^ K₂ * (4 * a) < ‖C‖ := (lt_div_iff₀ (by positivity)).mp hK₂
    have h3 : 4 * a ≤ ‖C‖ * (t ^ K₂)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    calc 4 * a ≤ ‖C‖ * (t ^ K₂)⁻¹ := h3
      _ ≤ ‖C‖ * t ^ k := by gcongr
  set S : Set ℂ := (fun k : ℤ ↦ C * Q ^ k) '' {k | P k ∧ k ∈ Finset.Ioo (-(K : ℤ)) K}
  have hSf : S.Finite := by
    refine Set.Finite.image _ (Set.Finite.subset (Finset.Ioo (-(K : ℤ)) K).finite_toSet ?_)
    intro k hk
    exact hk.2
  have hz₀S : z₀ ∈ Sᶜ := by
    rintro ⟨k, hk, hk'⟩
    exact hP k hk.1 hk'.symm
  obtain ⟨η, hη, hηS⟩ := Metric.isOpen_iff.mp hSf.isClosed.isOpen_compl z₀ hz₀S
  refine ⟨min (η / 2) (a / 2), by positivity, min (η / 2) (a / 4), by positivity, ?_⟩
  intro w hw k hk
  have hw' : ‖w - z₀‖ < min (η / 2) (a / 2) := by rw [← dist_eq_norm]; exact hw
  have hw1 : ‖w - z₀‖ < η / 2 := hw'.trans_le (min_le_left _ _)
  have hw2 : ‖w - z₀‖ < a / 2 := hw'.trans_le (min_le_right _ _)
  have hwn1 : a / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le z₀ w
    rw [norm_sub_rev] at this; linarith
  have hwn2 : ‖w‖ ≤ 3 * a / 2 := by
    have := norm_le_insert' w z₀; linarith
  rcases le_or_gt (K : ℤ) k with hkK | hkK
  · refine (min_le_right _ _).trans ?_
    have := hsmall k hkK
    have := norm_sub_norm_le w (C * Q ^ k)
    linarith
  rcases le_or_gt k (-(K : ℤ)) with hkK' | hkK'
  · refine (min_le_right _ _).trans ?_
    have := hlarge k hkK'
    have := norm_sub_norm_le (C * Q ^ k) w
    rw [norm_sub_rev] at this
    linarith
  · refine (min_le_left _ _).trans ?_
    have hkS : C * Q ^ k ∈ S := ⟨k, ⟨hk, Finset.mem_Ioo.mpr ⟨hkK', hkK⟩⟩, rfl⟩
    have hnot : C * Q ^ k ∉ Metric.ball z₀ η := fun h ↦ hηS h hkS
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot
    have := norm_sub_le_norm_sub_add_norm_sub (C * Q ^ k) w z₀
    rw [norm_sub_rev (C * Q ^ k) w] at this
    linarith

theorem n55e_W_zpow_inj (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {j k : ℤ}
    (h : C * Q ^ j = C * Q ^ k) : j = k := by
  have h1 : ‖Q‖ ^ j = ‖Q‖ ^ k := by
    rw [← norm_zpow, ← norm_zpow, mul_left_cancel₀ hC h]
  exact zpow_right_injective₀ (norm_pos_iff.mpr hQ0) hQ.ne h1

/-- Local holomorphy of `Σ_{k : P k} r_k/(w − z_k)` near `z₀ ≠ 0` off that part of the spiral,
and summability there. -/
theorem n55e_W_local_sum (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {r : ℤ → ℂ}
    (hr : Summable fun k ↦ ‖r k‖) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ k, P k → z₀ ≠ C * Q ^ k) :
    ∃ δ > 0, DifferentiableOn ℂ
      (fun w ↦ ∑' k : ℤ, if P k then r k / (w - C * Q ^ k) else 0) (Metric.ball z₀ δ) ∧
      ∀ w ∈ Metric.ball z₀ δ,
        Summable fun k : ℤ ↦ if P k then r k / (w - C * Q ^ k) else 0 := by
  obtain ⟨δ, hδ, m, hm, hb⟩ := n55e_W_local hQ0 hQ hC hz₀ P hP
  have hbd : ∀ k (w : ℂ), w ∈ Metric.ball z₀ δ →
      ‖if P k then r k / (w - C * Q ^ k) else 0‖ ≤ ‖r k‖ / m := by
    intro k w hw
    split_ifs with hk
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hb w hw k hk)
    · simp only [norm_zero]; positivity
  refine ⟨δ, hδ, ?_, fun w hw ↦ ?_⟩
  · refine Complex.differentiableOn_tsum_of_summable_norm (hr.div_const m) (fun k ↦ ?_)
      Metric.isOpen_ball hbd
    split_ifs with hk
    · intro w hw
      have hne : w - C * Q ^ k ≠ 0 := by
        intro h0; have := hb w hw k hk; rw [h0, norm_zero] at this; linarith
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ r k / (w - C * Q ^ k)) w := by
        fun_prop (disch := exact hne)
      exact hd.differentiableWithinAt
    · exact differentiableOn_const 0
  · exact Summable.of_norm_bounded (hr.div_const m) (fun k ↦ hbd k w hw)

theorem n55e_W_summable_U (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {r : ℤ → ℂ}
    (hr : Summable fun k ↦ ‖r k‖) {z : ℂ} (hz : z ≠ 0) (hzs : z ∉ n55e_W_spiral Q C) :
    Summable fun k : ℤ ↦ r k / (z - C * Q ^ k) := by
  obtain ⟨δ, hδ, -, hs⟩ := n55e_W_local_sum hQ0 hQ hC hr hz (fun _ ↦ True)
    (fun k _ h ↦ hzs ⟨k, h.symm⟩)
  simpa using hs z (Metric.mem_ball_self hδ)

/-- **Proposition W, holomorphy**: `U` is holomorphic at every `z ≠ 0` off the spiral. -/
theorem n55e_W_U_diff (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {r : ℤ → ℂ}
    (hr : Summable fun k ↦ ‖r k‖) {z : ℂ} (hz : z ≠ 0) (hzs : z ∉ n55e_W_spiral Q C) :
    DifferentiableAt ℂ (n55e_W_U Q C r) z := by
  obtain ⟨δ, hδ, hd, -⟩ := n55e_W_local_sum hQ0 hQ hC hr hz (fun _ ↦ True)
    (fun k _ h ↦ hzs ⟨k, h.symm⟩)
  have := hd.differentiableAt (Metric.ball_mem_nhds z hδ)
  rw [show n55e_W_U Q C r = fun w ↦ ∑' k : ℤ, r k / (w - C * Q ^ k) from rfl]
  simpa using this

/-- **Proposition W, the poles**: at `z_j` the function `U` is `r_j/(z − z_j)` plus a function
analytic at `z_j` (an at most simple pole). -/
theorem n55e_W_U_pole (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {r : ℤ → ℂ}
    (hr : Summable fun k ↦ ‖r k‖) (j : ℤ) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V (C * Q ^ j) ∧
      ∀ᶠ z in 𝓝[≠] (C * Q ^ j), z ≠ 0 ∧ z ∉ n55e_W_spiral Q C ∧
        n55e_W_U Q C r z = r j / (z - C * Q ^ j) + V z := by
  have hzj : C * Q ^ j ≠ 0 := mul_ne_zero hC (zpow_ne_zero j hQ0)
  obtain ⟨δ, hδ, hd, hs⟩ := n55e_W_local_sum hQ0 hQ hC hr hzj (fun k ↦ k ≠ j)
    (fun k hk h ↦ hk (n55e_W_zpow_inj hQ0 hQ hC h).symm)
  obtain ⟨δ', hδ', m, hm, hb⟩ := n55e_W_local hQ0 hQ hC hzj (fun k ↦ k ≠ j)
    (fun k hk h ↦ hk (n55e_W_zpow_inj hQ0 hQ hC h).symm)
  refine ⟨_, hd.analyticAt (Metric.ball_mem_nhds _ hδ), ?_⟩
  have h0 : ∀ᶠ z in 𝓝 (C * Q ^ j), z ≠ 0 := eventually_ne_nhds hzj
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ'), nhdsWithin_le_nhds h0]
    with z hz1 hz2 hz3 hz4
  have hzs : z ∉ n55e_W_spiral Q C := by
    rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj; exact hz1 hk.symm
    · have := hb z hz3 k hkj; rw [← hk, sub_self, norm_zero] at this; linarith
  refine ⟨hz4, hzs, ?_⟩
  have hsum := (hs z hz2).hasSum
  have h2 := hsum.add (hasSum_ite_eq j (r j / (z - C * Q ^ j)))
  rw [n55e_W_U, add_comm (r j / _)]
  refine (HasSum.tsum_eq ?_)
  convert h2 using 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

theorem n55e_W_div_notMem (hQ0 : Q ≠ 0) {z : ℂ} (hzs : z ∉ n55e_W_spiral Q C) (n : ℕ) :
    z / Q ^ n ∉ n55e_W_spiral Q C := by
  rintro ⟨k, hk⟩
  apply hzs
  refine ⟨k + n, ?_⟩
  simp only at hk ⊢
  rw [zpow_add₀ hQ0, zpow_natCast, ← mul_assoc, hk]
  field_simp

/-- **Proposition W, the equation**: for every solution `r` (absolutely summable) and every
`z ≠ 0` off the spiral, `L_E·U(z) = −(1 + E)·Σ_k r_k`. -/
theorem n55e_W_LE (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hC : C ≠ 0) {r : ℤ → ℂ}
    (hrs : r ∈ n55e_W_sols Q E C) (hr : Summable fun k ↦ ‖r k‖) {z : ℂ} (hz : z ≠ 0)
    (hzs : z ∉ n55e_W_spiral Q C) :
    n55e_W_U Q C r z - z / Q * n55e_W_U Q C r (z / Q)
      - E * (z / Q ^ 2) * n55e_W_U Q C r (z / Q ^ 2) = -(1 + E) * ∑' k, r k := by
  rw [n55e_W_mem] at hrs
  have hzs1 : z / Q ∉ n55e_W_spiral Q C := by simpa using n55e_W_div_notMem hQ0 hzs 1
  have hzs2 := n55e_W_div_notMem hQ0 hzs 2
  have hz1 : z / Q ≠ 0 := div_ne_zero hz hQ0
  have hz2 : z / Q ^ 2 ≠ 0 := div_ne_zero hz (pow_ne_zero 2 hQ0)
  have hne : ∀ w : ℂ, w ∉ n55e_W_spiral Q C → ∀ k : ℤ, w - C * Q ^ k ≠ 0 :=
    fun w hw k h ↦ hw ⟨k, (sub_eq_zero.mp h).symm⟩
  have Hf := (n55e_W_summable_U hQ0 hQ hC hr hz hzs).hasSum
  have Hg0 := ((n55e_W_summable_U hQ0 hQ hC hr hz1 hzs1).hasSum).mul_left (z / Q)
  have Hh0 := ((n55e_W_summable_U hQ0 hQ hC hr hz2 hzs2).hasSum).mul_left (z / Q ^ 2)
  have Hg := ((Equiv.subRight (1 : ℤ)).hasSum_iff).mpr Hg0
  have Hh := ((Equiv.subRight (2 : ℤ)).hasSum_iff).mpr Hh0
  have Hall := (Hf.sub Hg).sub (Hh.mul_left E)
  have Hr := hr.of_norm.hasSum
  have Hr1 := ((Equiv.subRight (1 : ℤ)).hasSum_iff).mpr Hr
  have Hr2 := ((Equiv.subRight (2 : ℤ)).hasSum_iff).mpr Hr
  have Hrhs := (Hr1.neg).sub (Hr2.mul_left E)
  have heq : (fun k ↦ r k / (z - C * Q ^ k) -
      ((fun k ↦ z / Q * (r k / (z / Q - C * Q ^ k))) ∘ (Equiv.subRight (1 : ℤ))) k -
      E * ((fun k ↦ z / Q ^ 2 * (r k / (z / Q ^ 2 - C * Q ^ k))) ∘ (Equiv.subRight (2 : ℤ))) k)
      = fun k ↦ -(r ∘ (Equiv.subRight (1 : ℤ))) k - E * (r ∘ (Equiv.subRight (2 : ℤ))) k := by
    funext k
    simp only [comp_apply, Equiv.subRight_apply]
    have h0 := hne z hzs k
    have h1 := hne _ hzs1 (k - 1)
    have h2 := hne _ hzs2 (k - 2)
    have e1 : Q ^ (k - 1) = Q ^ k / Q := zpow_sub_one₀ hQ0 k
    have e2 : Q ^ (k - 2) = Q ^ k / Q ^ 2 := by
      rw [zpow_sub₀ hQ0, zpow_ofNat]
    rw [e1] at h1 ⊢
    rw [e2] at h2 ⊢
    have h1' : z - C * Q ^ k ≠ 0 := h0
    rw [hrs k]
    field_simp
    ring
  rw [heq] at Hall
  have := Hall.unique Hrhs
  unfold n55e_W_U
  rw [mul_assoc E, this]
  ring

/-- A nonzero solution with `Σ r_k = 0`. -/
theorem n55e_W_exists_sol (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hE : 1 < ‖E‖) (hC : C ≠ 0) :
    ∃ r ∈ n55e_W_sols Q E C, (∃ j, r j ≠ 0) ∧ ∑' k, r k = 0 := by
  have hE0 : E ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨h1, h10, -⟩ := n55e_W_sol_spec hQ0 hE0 hC 1 0
  obtain ⟨h2, -, h21⟩ := n55e_W_sol_spec hQ0 hE0 hC 0 1
  set r1 := n55e_W_sol Q E C 1 0
  set r2 := n55e_W_sol Q E C 0 1
  set s1 := ∑' k, r1 k
  set s2 := ∑' k, r2 k
  by_cases hs1 : s1 = 0
  · exact ⟨r1, h1, ⟨0, by rw [h10]; exact one_ne_zero⟩, hs1⟩
  · refine ⟨s2 • r1 - s1 • r2, sub_mem (Submodule.smul_mem _ _ h1)
      (Submodule.smul_mem _ _ h2), ⟨1, ?_⟩, ?_⟩
    · have : (s2 • r1 - s1 • r2) 1 = s2 * r1 1 - s1 * 1 := by
        simp [h21]
      have hr11 : r1 1 = 0 := (n55e_W_sol_spec hQ0 hE0 hC 1 0).2.2
      rw [this, hr11]; simpa using hs1
    · have hS1 := (n55e_W_summable hQ0 hQ hE hC h1).of_norm
      have hS2 := (n55e_W_summable hQ0 hQ hE hC h2).of_norm
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [(hS1.mul_left s2).tsum_sub (hS2.mul_left s1), tsum_mul_left, tsum_mul_left]
      ring

/-- **Proposition W** (v91): let `0 < |Q| < 1`, `|E| > 1`, `C ≠ 0`, `z_k = C·Qᵏ`. The sequences
with `r_k = z_k·(r_{k−1} + E·r_{k−2})` form a space of dimension `2`, each of them is absolutely
summable; for each of them with `Σ r_k = 0` the function `U(z) = Σ_k r_k/(z − z_k)` is
holomorphic at every `z ≠ 0` off `C·Q^ℤ`, has at most simple poles at the points `z_j`
(`U(z) = r_j/(z − z_j) + V(z)` near `z_j` with `V` analytic at `z_j`), and solves
`L_E·U = U(z) − (z/Q)·U(z/Q) − E·(z/Q²)·U(z/Q²) = 0` off `{0} ∪ C·Q^ℤ`. There is a solution
`r ≠ 0` with `Σ r_k = 0` whose `U` is not identically `0`.

Scope: the hypothesis `−E ∉ Q^ℤ` of the text is not used. "Meromorphic on `z ≠ 0` with simple
poles on `C·Q^ℤ` only" is formalised as holomorphy at each `z ≠ 0` off the spiral plus the local
form `r_j/(z − z_j) + V(z)` near each `z_j`; the equation is stated at the points `z ≠ 0` off the
spiral (there `z/Q`, `z/Q²` are off the spiral too). Also proved: `L_E·U = −(1 + E)·Σ r_k` for
every solution (`n55e_W_LE`).
[formalises: v91 Proposition W] -/
theorem n55e_propositionW (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hE : 1 < ‖E‖) (hC : C ≠ 0) :
    Module.finrank ℂ (n55e_W_sols Q E C) = 2 ∧
    (∀ r ∈ n55e_W_sols Q E C, Summable fun k ↦ ‖r k‖) ∧
    (∀ r ∈ n55e_W_sols Q E C, ∑' k, r k = 0 →
      (∀ z : ℂ, z ≠ 0 → z ∉ n55e_W_spiral Q C → DifferentiableAt ℂ (n55e_W_U Q C r) z) ∧
      (∀ j : ℤ, ∃ V : ℂ → ℂ, AnalyticAt ℂ V (C * Q ^ j) ∧
        ∀ᶠ z in 𝓝[≠] (C * Q ^ j), z ≠ 0 ∧ z ∉ n55e_W_spiral Q C ∧
          n55e_W_U Q C r z = r j / (z - C * Q ^ j) + V z) ∧
      (∀ z : ℂ, z ≠ 0 → z ∉ n55e_W_spiral Q C →
        n55e_W_U Q C r z - z / Q * n55e_W_U Q C r (z / Q)
          - E * (z / Q ^ 2) * n55e_W_U Q C r (z / Q ^ 2) = 0)) ∧
    (∃ r ∈ n55e_W_sols Q E C, r ≠ 0 ∧ ∑' k, r k = 0 ∧
      ∃ z : ℂ, z ≠ 0 ∧ z ∉ n55e_W_spiral Q C ∧ n55e_W_U Q C r z ≠ 0) := by
  have hE0 : E ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsum := fun r (hr : r ∈ n55e_W_sols Q E C) ↦ n55e_W_summable hQ0 hQ hE hC hr
  refine ⟨n55e_W_finrank hQ0 hE0 hC, hsum, fun r hr hr0 ↦ ⟨fun z hz hzs ↦
    n55e_W_U_diff hQ0 hQ hC (hsum r hr) hz hzs, n55e_W_U_pole hQ0 hQ hC (hsum r hr),
    fun z hz hzs ↦ by rw [n55e_W_LE hQ0 hQ hC hr (hsum r hr) hz hzs, hr0, mul_zero]⟩, ?_⟩
  obtain ⟨r, hr, ⟨j, hj⟩, hr0⟩ := n55e_W_exists_sol hQ0 hQ hE hC
  refine ⟨r, hr, fun h ↦ hj (by rw [h]; rfl), hr0, ?_⟩
  by_contra H
  push Not at H
  obtain ⟨V, hV, hev⟩ := n55e_W_U_pole hQ0 hQ hC (hsum r hr) j
  set zj := C * Q ^ j
  have hev2 : ∀ᶠ z in 𝓝[≠] zj, -(z - zj) * V z = r j := by
    filter_upwards [hev, self_mem_nhdsWithin] with z ⟨hz0, hzs, hU⟩ hzj
    have hsub : z - zj ≠ 0 := sub_ne_zero.mpr hzj
    have := H z hz0 hzs
    rw [hU] at this
    field_simp at this
    linear_combination -this
  have ht : Tendsto (fun z ↦ -(z - zj) * V z) (𝓝[≠] zj) (𝓝 (-(zj - zj) * V zj)) :=
    ((((continuous_id.sub continuous_const).neg).continuousAt).mul
      hV.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self, neg_zero, zero_mul] at ht
  have ht2 : Tendsto (fun z ↦ -(z - zj) * V z) (𝓝[≠] zj) (𝓝 (r j)) :=
    tendsto_const_nhds.congr' (hev2.mono fun z h ↦ h.symm)
  exact hj (tendsto_nhds_unique ht2 ht)

end W

end MockTheta.N55
