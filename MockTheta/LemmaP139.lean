module

public import MockTheta.LemmaP138
import Mathlib.Tactic

/-!
# Lemma P139 (v152): multiplication by `ψ̃_r` and the three-term relation

Notation of v152 §0. `R` is any field and `s` a unit of `R`, `Q = s²`; `V = R[x, x⁻¹]`
(`LaurentPolynomial R`), `η F(x) = F(Qx)`; `𝒟G(x) = G(x) + Q⁻¹x(1 − x/Q)G(x/Q)`,
`𝐙F(x) = s((x/Q)F(x) + x⁻¹(F(x) − F(Qx)))`. For a sequence `v` with
`v_j + Q^{j−1}v_{j−1} − Q^{j−2}v_{j−2} = 1` for all `j`, `Λ_v[x^e] = v_{−e}`.

The module `Sym` of symmetric Laurent polynomials in `z` is written in its basis `H_κ`: an
element `Σ_κ a_κ H_κ` is the polynomial `Σ_κ a_κ Yᵏ` in `Polynomial R`. Then
`τ(H_κ) = s^{−κ}xᵏ` is the evaluation at `Y = s⁻¹x` (`tau`), multiplication by `ζ = z + 1/z`
(`ζH_κ = H_{κ+1} + (1 − Qᵏ)H_{κ−1}`) is `zeta p = Y·p + (p − p(QY))/Y`, and
`M_v[f] = Λ_v[τf]`. That `zeta` is multiplication by `z + 1/z` on the `H_κ` of v149 is
proved with Theorem 147 (`Hsum_zeta`).
-/

@[expose] public section

open Finset LaurentPolynomial
open scoped QTheory

namespace MockTheta.V152

open MockTheta.V128

section Generic

variable {R : Type*} [Field R]

/-! ## Substitutions and the functional `Λ_v` -/

/-- The unit `c·x` of `R[x, x⁻¹]`. -/
noncomputable def ux (c : Rˣ) : (LaurentPolynomial R)ˣ where
  val := C (c : R) * T 1
  inv := C ((c⁻¹ : Rˣ) : R) * T (-1)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, Units.mul_inv, ← T_add]; simp
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, Units.inv_mul, ← T_add]; simp

lemma ux_zpow (c : Rˣ) (n : ℤ) : ((ux c ^ n : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
    C ((c ^ n : Rˣ) : R) * T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, zpow_add_one, ux]
    simp only [Units.val_mul, map_mul, T_add]; ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, zpow_sub_one,
      show (((ux c)⁻¹ : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
        C ((c⁻¹ : Rˣ) : R) * T (-1) from rfl]
    simp only [Units.val_mul, map_mul, sub_eq_add_neg, T_add]
    ring

/-- `F(x) ↦ F(cx)`. -/
noncomputable def sb (c : Rˣ) : LaurentPolynomial R →+* LaurentPolynomial R := eval₂ C (ux c)

lemma sb_CT (c : Rˣ) (a : R) (n : ℤ) :
    sb c (C a * T n) = C (a * ((c ^ n : Rˣ) : R)) * T n := by
  rw [sb, map_mul, eval₂_C, eval₂_T, ux_zpow, map_mul, mul_assoc]

lemma sb_T (c : Rˣ) (n : ℤ) : sb c (T n : LaurentPolynomial R) = C ((c ^ n : Rˣ) : R) * T n := by
  simpa using sb_CT c 1 n

lemma sb_C (c : Rˣ) (a : R) : sb c (C a) = C a := by rw [sb, eval₂_C]

lemma sb_sb (c d : Rˣ) (F : LaurentPolynomial R) : sb c (sb d F) = sb (c * d) F := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [sb_CT, sb_CT, sb_CT, mul_zpow, Units.val_mul]; ring_nf

lemma sb_one (F : LaurentPolynomial R) : sb 1 F = F := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a => rw [sb_CT]; simp

/-- `Λ_v[x^e] = v_{−e}`, extended linearly. -/
noncomputable def Lam (v : ℤ → R) : LaurentPolynomial R →ₗ[R] R :=
  (Finsupp.linearCombination R (fun e : ℤ ↦ v (-e))).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma Lam_CT (v : ℤ → R) (a : R) (n : ℤ) : Lam v (C a * T n) = a * v (-n) := by
  rw [← single_eq_C_mul_T, Lam, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul]

lemma Lam_C_mul (v : ℤ → R) (a : R) (F : LaurentPolynomial R) :
    Lam v (C a * F) = a * Lam v F := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Evaluation at a unit `y`. -/
noncomputable def evU (y : Rˣ) : LaurentPolynomial R →+* R := eval₂ (RingHom.id R) y

lemma evU_CT (y : Rˣ) (a : R) (n : ℤ) : evU y (C a * T n) = a * ((y ^ n : Rˣ) : R) := by
  rw [evU, map_mul, eval₂_C, eval₂_T, RingHom.id_apply]

/-! ## `ψ̃_r` in `R[x, x⁻¹]` -/

/-- `x^{−n}(x/Q; 1/Q)_n` in `R[x, x⁻¹]`, with `q = 1/Q`. -/
noncomputable def fV (q : R) (n : ℕ) : LaurentPolynomial R :=
  T (-(n : ℤ)) * ∏ i ∈ range n, (1 - C (q ^ (i + 1)) * T 1)

/-- `ψ̃_r = Σ_{n<r} B_{r,n}(1/Q)·x^{−n}(x/Q; 1/Q)_n` in `R[x, x⁻¹]` (Lemma P104 at `q = 1/Q`). -/
noncomputable def psiV (q : R) (r : ℕ) : LaurentPolynomial R :=
  ∑ n ∈ range r, C (Bψ q r n) * fV q n

end Generic

/-! ## The recurrence of the weights, over any commutative ring -/

/-- The sum manipulation behind Lemma P138 (i): if the coefficients satisfy the recurrence of
Lemma P104 and the basis satisfies `a·f_r + f′_r = f_{r+1} + t_r·f_r`, the sums do too. -/
lemma brec {A : Type*} [CommRing A] (B : ℕ → ℕ → A) (t : ℕ → A) (c : A) (f fs : ℕ → A) (a : A)
    (hB0 : ∀ m, B (m + 2) 0 = t 0 * B (m + 1) 0 - c * B m 0)
    (hB : ∀ m r, B (m + 2) (r + 1) = B (m + 1) r + t (r + 1) * B (m + 1) (r + 1) - c * B m (r + 1))
    (hz : ∀ m r, m ≤ r → B m r = 0) (hop : ∀ r, a * f r + fs r = f (r + 1) + t r * f r) (m : ℕ) :
    ∑ r ∈ range (m + 2), B (m + 2) r * f r = a * ∑ r ∈ range (m + 1), B (m + 1) r * f r +
      ∑ r ∈ range (m + 1), B (m + 1) r * fs r - c * ∑ r ∈ range m, B m r * f r := by
  have hL : ∑ r ∈ range (m + 2), B (m + 2) r * f r = B (m + 2) 0 * f 0 +
      ∑ r ∈ range (m + 1), B (m + 2) (r + 1) * f (r + 1) := by
    rw [sum_range_succ']; ring
  have hS : ∑ r ∈ range (m + 1), B (m + 2) (r + 1) * f (r + 1) =
      ∑ r ∈ range (m + 1), B (m + 1) r * f (r + 1) +
      ∑ r ∈ range m, t (r + 1) * B (m + 1) (r + 1) * f (r + 1) -
      ∑ r ∈ range (m + 1), c * (B m (r + 1) * f (r + 1)) := by
    rw [sum_range_succ (fun r ↦ B (m + 2) (r + 1) * f (r + 1)),
      sum_range_succ (fun r ↦ B (m + 1) r * f (r + 1)),
      sum_range_succ (fun r ↦ c * (B m (r + 1) * f (r + 1))), hB,
      hz (m + 1) (m + 1) le_rfl, hz m (m + 1) (by omega)]
    have : ∑ r ∈ range m, B (m + 2) (r + 1) * f (r + 1) =
        ∑ r ∈ range m, B (m + 1) r * f (r + 1) +
        ∑ r ∈ range m, t (r + 1) * B (m + 1) (r + 1) * f (r + 1) -
        ∑ r ∈ range m, c * (B m (r + 1) * f (r + 1)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ ↦ by rw [hB]; ring
    rw [this]; ring
  have hR : a * ∑ r ∈ range (m + 1), B (m + 1) r * f r +
      ∑ r ∈ range (m + 1), B (m + 1) r * fs r =
      ∑ r ∈ range (m + 1), B (m + 1) r * f (r + 1) +
        ∑ r ∈ range (m + 1), t r * B (m + 1) r * f r := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by linear_combination B (m + 1) r * hop r
  have hT : ∑ r ∈ range (m + 1), t r * B (m + 1) r * f r = t 0 * B (m + 1) 0 * f 0 +
      ∑ r ∈ range m, t (r + 1) * B (m + 1) (r + 1) * f (r + 1) := by
    rw [sum_range_succ']; ring
  have hM : c * ∑ r ∈ range m, B m r * f r = c * (B m 0 * f 0) +
      ∑ r ∈ range (m + 1), c * (B m (r + 1) * f (r + 1)) := by
    have e : ∑ r ∈ range m, B m r * f r = ∑ r ∈ range (m + 2), B m r * f r := by
      obtain ⟨d, hd⟩ : ∃ d, m + 2 = m + d := ⟨2, rfl⟩
      rw [hd, sum_range_add, sum_eq_zero (s := range d) fun r _ ↦ by rw [hz m (m + r) (by omega),
        zero_mul], add_zero]
    rw [e, sum_range_succ', mul_add, mul_sum]
    ring
  rw [hL, hS, hR, hT, hB0 m]
  linear_combination hM

section Weights

variable {R : Type*} [Field R]

lemma fV_op {q : Rˣ} (r : ℕ) :
    (T (-1) + C (q : R) * T 1) * fV (q : R) r + (1 - C (q : R) * T 1) * sb q (fV (q : R) r) =
      fV (q : R) (r + 1) + C ((q : R) ^ (r + 1) + (q : R) ^ (-(r : ℤ))) * fV (q : R) r := by
  set P := ∏ i ∈ range r, (1 - C ((q : R) ^ (i + 1)) * T 1 : LaurentPolynomial R)
  have hsP : sb q (∏ i ∈ range r, (1 - C ((q : R) ^ (i + 1)) * T 1 : LaurentPolynomial R)) =
      ∏ i ∈ range r, (1 - C ((q : R) ^ (i + 1 + 1)) * T 1 : LaurentPolynomial R) := by
    rw [map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, sb_CT]; simp [pow_succ]
  have hP1 : (1 - C (q : R) * T 1) *
      ∏ i ∈ range r, (1 - C ((q : R) ^ (i + 1 + 1)) * T 1 : LaurentPolynomial R) =
      P * (1 - C ((q : R) ^ (r + 1)) * T 1) := by
    have e1 := prod_range_succ' (fun i ↦ (1 - C ((q : R) ^ (i + 1)) * T 1 : LaurentPolynomial R)) r
    have e2 := prod_range_succ (fun i ↦ (1 - C ((q : R) ^ (i + 1)) * T 1 : LaurentPolynomial R)) r
    simp only [zero_add, pow_one] at e1
    rw [mul_comm, ← e1, e2]
  have hT : (T (-1) * T 1 : LaurentPolynomial R) = 1 := by rw [← T_add]; simp
  have hTr : (T (-((r + 1 : ℕ) : ℤ)) : LaurentPolynomial R) = T (-1) * T (-(r : ℤ)) := by
    rw [← T_add]; congr 1; push_cast; ring
  have hq : (q : R) ^ (-(r : ℤ)) * (q : R) ^ (r + 1) = q := by
    rw [← zpow_natCast, ← zpow_add₀ q.ne_zero]; push_cast; ring_nf; exact zpow_one _
  have hCq : C ((q : R) ^ (-(r : ℤ))) * C ((q : R) ^ (r + 1)) =
      (C (q : R) : LaurentPolynomial R) := by
    rw [← map_mul, hq]
  have hsT : sb q (T (-(r : ℤ)) : LaurentPolynomial R) =
      C ((q : R) ^ (-(r : ℤ))) * T (-(r : ℤ)) := by
    rw [sb_T, Units.val_zpow_eq_zpow_val]
  simp only [fV, map_mul, hsT, hsP, prod_range_succ, hTr]
  rw [show (1 - C (q : R) * T 1) * (C ((q : R) ^ (-(r : ℤ))) * T (-(r : ℤ)) *
      ∏ i ∈ range r, (1 - C ((q : R) ^ (i + 1 + 1)) * T 1 : LaurentPolynomial R)) =
      C ((q : R) ^ (-(r : ℤ))) * T (-(r : ℤ)) * ((1 - C (q : R) * T 1) *
      ∏ i ∈ range r, (1 - C ((q : R) ^ (i + 1 + 1)) * T 1 : LaurentPolynomial R)) by ring, hP1,
    map_add]
  linear_combination T (-(r : ℤ)) * P * (C ((q : R) ^ (r + 1)) * hT - T 1 * hCq)

/-- **Lemma P138 (i)** in `R[x, x⁻¹]`: `ψ̃_{r+2} = (x⁻¹ + x/Q)ψ̃_{r+1} + (1 − x/Q)ψ̃_{r+1}(x/Q)
− Q⁻¹ψ̃_r` (`q = 1/Q` a unit). -/
lemma psiV_rec (q : Rˣ) (m : ℕ) :
    psiV (q : R) (m + 2) = (T (-1) + C (q : R) * T 1) * psiV (q : R) (m + 1) +
      (1 - C (q : R) * T 1) * sb q (psiV (q : R) (m + 1)) - C (q : R) * psiV (q : R) m := by
  have h := brec (fun m r ↦ (C (Bψ (q : R) m r) : LaurentPolynomial R))
    (fun r ↦ C ((q : R) ^ (r + 1) + (q : R) ^ (-(r : ℤ)))) (C (q : R)) (fV (q : R))
    (fun r ↦ (1 - C (q : R) * T 1) * sb q (fV (q : R) r)) (T (-1) + C (q : R) * T 1)
    (fun m ↦ by rw [Bψ_rec0, ← map_mul, ← map_mul, ← map_sub]; simp)
    (fun m r ↦ by rw [Bψ_rec q.ne_zero, ← map_mul, ← map_mul, ← map_add, ← map_sub])
    (fun m r h ↦ by rw [Bψ_eq_zero _ h, map_zero])
    (fun r ↦ fV_op r) m
  rw [psiV, h, psiV, psiV, map_sum, mul_sum _ _ (1 - C (q : R) * T 1)]
  congr 2
  exact sum_congr rfl fun r _ ↦ by rw [map_mul, sb_C]; ring

lemma psiV_zero (q : R) : psiV q 0 = 0 := by simp [psiV]

lemma psiV_one (q : R) : psiV q 1 = 1 := by
  simp [psiV, Bψ_one_zero, fV]

/-- The values of `psiV` are those of `ψ̃_r` (`psiT`). -/
lemma evU_psiV (Q y : Rˣ) (r : ℕ) : evU y (psiV ((Q⁻¹ : Rˣ) : R) r) = psiT (Q : R) (y : R) r := by
  simp only [psiV, psiT, psi, map_sum, map_mul, fV, map_prod, map_sub, map_one, evU,
    eval₂_C, eval₂_T, RingHom.id_apply, Units.val_inv_eq_inv_val, fN, qPochhammer, zpow_one]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val]
  congr 2
  exact prod_congr rfl fun i _ ↦ by ring

end Weights

/-! ## The operators `𝒟`, `𝐙`, the map `τ`, and parts (i), (ii) -/

section Ops

variable {R : Type*} [Field R] (s : Rˣ)

/-- `𝒟G(x) = G(x) + Q⁻¹x(1 − x/Q)G(x/Q)`, `Q = s²`. -/
noncomputable def Dop (G : LaurentPolynomial R) : LaurentPolynomial R :=
  G + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 * (1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ G

/-- `𝐙F(x) = s((x/Q)F(x) + x⁻¹(F(x) − F(Qx)))`. -/
noncomputable def Zop (F : LaurentPolynomial R) : LaurentPolynomial R :=
  C (s : R) * (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 * F + T (-1) * (F - sb (s ^ 2) F))

/-- The three-term relation `v_j + Q^{j−1}v_{j−1} − Q^{j−2}v_{j−2} = 1` for all `j`. -/
def IsSol (v : ℤ → R) : Prop :=
  ∀ j : ℤ, v j + ((s : R) ^ 2) ^ (j - 1) * v (j - 1) - ((s : R) ^ 2) ^ (j - 2) * v (j - 2) = 1

lemma T_neg_one_mul_T_one : (T (-1) * T 1 : LaurentPolynomial R) = 1 := by rw [← T_add]; simp

lemma sb_T_neg_one (c : Rˣ) :
    sb c (T (-1) : LaurentPolynomial R) = C ((c⁻¹ : Rˣ) : R) * T (-1) := by
  rw [sb_T, zpow_neg_one]

lemma op_identity (ψ F : LaurentPolynomial R) :
    ((T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * ψ +
      (1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ ψ) * F =
      ψ * (C ((s⁻¹ : Rˣ) : R) * Zop s F) + Dop s (T (-1) * ψ * sb (s ^ 2) F) := by
  have h1 : (C ((s⁻¹ : Rˣ) : R) * C (s : R) : LaurentPolynomial R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : (C ((((s ^ 2)⁻¹)⁻¹ : Rˣ) : R) * C (((s ^ 2)⁻¹ : Rˣ) : R) :
      LaurentPolynomial R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h3 := T_neg_one_mul_T_one (R := R)
  have hss : sb (s ^ 2)⁻¹ (sb (s ^ 2) F) = F := by rw [sb_sb, inv_mul_cancel, sb_one]
  simp only [Dop, Zop, map_mul, sb_T_neg_one, hss]
  linear_combination (-(ψ * (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 * F + T (-1) * (F - sb (s ^ 2) F)))) *
    h1 - ((1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ ψ * F) * (T 1 * T (-1) * h2 + h3)

lemma Dop_add (G H : LaurentPolynomial R) : Dop s (G + H) = Dop s G + Dop s H := by
  simp only [Dop, map_add]; ring

lemma Dop_CT (a : R) (n : ℤ) : Dop s (C a * T n) = C a * T n +
    C (a * ((s : R) ^ 2) ^ (-n - 1)) * T (n + 1) -
      C (a * ((s : R) ^ 2) ^ (-n - 2)) * T (n + 2) := by
  have hQ : (s : R) ^ 2 ≠ 0 := pow_ne_zero _ s.ne_zero
  have e : ∀ m : ℤ, ((((s ^ 2)⁻¹ : Rˣ) ^ m : Rˣ) : R) = ((s : R) ^ 2) ^ (-m) := fun m ↦ by
    rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_zpow',
      zpow_neg]
  have e1 : (((s ^ 2)⁻¹ : Rˣ) : R) = ((s : R) ^ 2) ^ (-1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, zpow_neg_one]
  rw [Dop, sb_CT, e, e1, T_add, T_add]
  have f1 : ((s : R) ^ 2) ^ (-1 : ℤ) * ((s : R) ^ 2) ^ (-n) = ((s : R) ^ 2) ^ (-n - 1) := by
    rw [← zpow_add₀ hQ]; ring_nf
  have f2 : ((s : R) ^ 2) ^ (-1 : ℤ) * (((s : R) ^ 2) ^ (-1 : ℤ) * ((s : R) ^ 2) ^ (-n)) =
      ((s : R) ^ 2) ^ (-n - 2) := by
    rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; ring_nf
  simp only [map_mul, ← f1, ← f2]
  have : (T 2 : LaurentPolynomial R) = T 1 * T 1 := by rw [← T_add]; norm_num
  rw [this]; ring

/-- **Lemma P139 (i)**, second statement: `Λ_v[𝒟G] = G(1)` for every solution `v`. -/
lemma Lam_Dop {v : ℤ → R} (hv : IsSol s v) (G : LaurentPolynomial R) :
    Lam v (Dop s G) = evU 1 G := by
  induction G using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [Dop_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [Dop_CT, map_sub, map_add, Lam_CT, Lam_CT, Lam_CT, evU_CT, one_zpow, Units.val_one, mul_one]
    have := hv (-n)
    rw [show -n - 1 = -(n + 1) by ring, show -n - 2 = -(n + 2) by ring] at this ⊢
    linear_combination a * this

/-- `τ(Σ a_κ Yᵏ) = Σ a_κ s^{−κ}xᵏ`: evaluation at `Y = s⁻¹x`. -/
noncomputable def tau : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom C (C ((s⁻¹ : Rˣ) : R) * T 1)

/-- Multiplication by `ζ = z + 1/z` in the basis `H_κ`: `ζ·p = Y·p + (p − p(QY))/Y`. -/
noncomputable def zeta (p : Polynomial R) : Polynomial R :=
  Polynomial.X * p + Polynomial.divX (p - p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X))

lemma tau_C (a : R) : tau s (Polynomial.C a) = C a := by simp [tau]

lemma tau_X : tau s Polynomial.X = C ((s⁻¹ : Rˣ) : R) * T 1 := by simp [tau]

lemma tau_comp (p : Polynomial R) :
    tau s (p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)) = sb (s ^ 2) (tau s p) := by
  simp only [tau, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.hom_eval₂]
  have hC : (sb (s ^ 2)).comp (C : R →+* LaurentPolynomial R) = C := by
    ext a; simp [sb_C]
  rw [hC]
  congr 1
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, sb_C,
    sb_T, zpow_one, Units.val_pow_eq_pow_val]
  ring

/-- **Lemma P139 (ii)**, first statement: `τ(ζ·f) = 𝐙·τ(f)`. -/
lemma tau_zeta (p : Polynomial R) : tau s (zeta s p) = Zop s (tau s p) := by
  set g := p - p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)
  have hg0 : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [g, Polynomial.eval_comp]
  have hd := Polynomial.divX_mul_X_add g
  rw [hg0, map_zero, add_zero] at hd
  have hd' := congrArg (tau s) hd
  rw [map_mul, tau_X] at hd'
  have hu : (C ((s⁻¹ : Rˣ) : R) * T 1 * (C (s : R) * T (-1)) : LaurentPolynomial R) = 1 := by
    rw [mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, one_mul, ← T_add]; simp
  have hdiv : tau s (Polynomial.divX g) = tau s g * (C (s : R) * T (-1)) := by
    rw [← hd', mul_assoc, hu, mul_one]
  have hQs : (C (s : R) * C (((s ^ 2)⁻¹ : Rˣ) : R) : LaurentPolynomial R) = C ((s⁻¹ : Rˣ) : R) := by
    rw [← map_mul]; congr 1
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  rw [zeta, map_add, map_mul, tau_X, hdiv, Zop, map_sub, tau_comp, ← hQs]
  ring

/-- **Lemma P139 (i)** (v152). For all Laurent polynomials `ψ`, `F` in `x`:
`[(x⁻¹ + x/Q)·ψ + (1 − x/Q)·ψ(x/Q)]·F = ψ·s⁻¹𝐙F + 𝒟(x⁻¹·ψ·ηF)`; and for every solution `v`
of the three-term relation and every `G`: `Λ_v[𝒟G] = G(1)`.

Scope: over any field `R` with `s` a unit, `Q = s²`; `V = R[x, x⁻¹]`, `η`, `F ↦ F(x/Q)` are the
substitutions `sb (s²)`, `sb (s²)⁻¹`; `Λ_v` is `Lam`, the value at `x = 1` is `evU 1`.

[formalises: v152 Lemma P139 (i)] -/
theorem lemmaP139_i :
    (∀ ψ F : LaurentPolynomial R, ((T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * ψ +
      (1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ ψ) * F =
      ψ * (C ((s⁻¹ : Rˣ) : R) * Zop s F) + Dop s (T (-1) * ψ * sb (s ^ 2) F)) ∧
    ∀ v : ℤ → R, IsSol s v → ∀ G, Lam v (Dop s G) = evU 1 G :=
  ⟨op_identity s, fun _ hv G ↦ Lam_Dop s hv G⟩

lemma evU_sb (c : Rˣ) (F : LaurentPolynomial R) : evU 1 (sb c F) = evU c F := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [sb_CT, evU_CT, evU_CT, one_zpow, Units.val_one, mul_one]

/-- **Lemma P139 (ii)**, the value at `x = Q`: `(τf)(Q) = f(s)` in the basis `H_κ`
(`τ(H_κ)(Q) = s^κ`). -/
lemma evU_tau (p : Polynomial R) : evU (s ^ 2) (tau s p) = p.eval (s : R) := by
  simp only [tau, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  have hC : (evU (s ^ 2)).comp (C : R →+* LaurentPolynomial R) = RingHom.id R := by
    ext a; simp [evU]
  rw [hC, ← Polynomial.eval]
  congr 1
  rw [evU_CT, zpow_one, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp

end Ops

/-! ## Part (iii) -/

section Three

variable {R : Type*} [Field R] (s : Rˣ)

lemma divX_C_mul' (a : R) (p : Polynomial R) :
    Polynomial.divX (Polynomial.C a * p) = Polynomial.C a * Polynomial.divX p := by
  ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_C_mul]

lemma zeta_add (p p' : Polynomial R) : zeta s (p + p') = zeta s p + zeta s p' := by
  rw [zeta, zeta, zeta, Polynomial.add_comp,
    show p + p' - (p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X) +
      p'.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)) =
      (p - p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)) +
      (p' - p'.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)) by ring, Polynomial.divX_add]
  ring

lemma zeta_C_mul (a : R) (p : Polynomial R) :
    zeta s (Polynomial.C a * p) = Polynomial.C a * zeta s p := by
  rw [zeta, zeta, Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, divX_C_mul']; ring

lemma zeta_sub (p p' : Polynomial R) : zeta s (p - p') = zeta s p - zeta s p' := by
  have h := zeta_add s (p - p') p'
  rw [sub_add_cancel] at h
  rw [h]; ring

/-- `U_n(ζ)·p`, with `U₀ = 1`, `U₁ = ζ`, `U_{n+2} = U_{n+1}ζ − U_n`. -/
noncomputable def Uop : ℕ → Polynomial R → Polynomial R
  | 0, p => p
  | 1, p => zeta s p
  | n + 2, p => Uop (n + 1) (zeta s p) - Uop n p

lemma Uop_C_mul (n : ℕ) : ∀ (a : R) (p : Polynomial R),
    Uop s n (Polynomial.C a * p) = Polynomial.C a * Uop s n p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a p
    match n, ih with
    | 0, _ => rfl
    | 1, _ => exact zeta_C_mul s a p
    | n + 2, ih =>
      rw [Uop, Uop, zeta_C_mul, ih (n + 1) (by omega), ih n (by omega), mul_sub]

/-- `𝒰_r·p = s^{1−r}U_{r−1}(ζ)·p`, `𝒰₀ = 0`. -/
noncomputable def calU : ℕ → Polynomial R → Polynomial R
  | 0, _ => 0
  | n + 1, p => Polynomial.C ((s : R) ^ (-(n : ℤ))) * Uop s n p

/-- `γ_m = Σ_{i<m} Q^{i(m−1−i)}`. -/
noncomputable def γR (Q : R) (m : ℕ) : R := ∑ i ∈ range m, Q ^ (i * (m - 1 - i))

/-- `P_r·p = Σ_{m=1}^{r−1} γ_m·𝒰_{r−m}·p` (the term `m = 0` is `0` since `γ₀ = 0`). -/
noncomputable def Pop (r : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ m ∈ range r, Polynomial.C (γR ((s : R) ^ 2) m) * calU s (r - m) p

lemma calU_one (p : Polynomial R) : calU s 1 p = p := by simp [calU, Uop]

lemma calU_rec (r : ℕ) (p : Polynomial R) :
    calU s (r + 2) p = calU s (r + 1) (Polynomial.C ((s⁻¹ : Rˣ) : R) * zeta s p) -
      Polynomial.C (((s ^ 2)⁻¹ : Rˣ) : R) * calU s r p := by
  have hs : (s : R) ≠ 0 := s.ne_zero
  rcases r with _ | n
  · simp [calU, Uop]
  · simp only [calU, Uop, Uop_C_mul]
    have e1 : Polynomial.C ((s : R) ^ (-((n + 1 : ℕ) : ℤ))) * Polynomial.C ((s⁻¹ : Rˣ) : R) =
        Polynomial.C ((s : R) ^ (-((n + 1 + 1 : ℕ) : ℤ))) := by
      rw [← map_mul, Units.val_inv_eq_inv_val, ← zpow_neg_one, ← zpow_add₀ hs]; push_cast; ring_nf
    have e2 : Polynomial.C (((s ^ 2)⁻¹ : Rˣ) : R) * Polynomial.C ((s : R) ^ (-(n : ℤ))) =
        Polynomial.C ((s : R) ^ (-((n + 1 + 1 : ℕ) : ℤ))) := by
      rw [← map_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← zpow_neg, ← zpow_add₀ hs]; push_cast; ring_nf
    linear_combination (-Uop s (n + 1) (zeta s p)) * e1 + Uop s n p * e2

lemma Pop_rec (r : ℕ) (p : Polynomial R) :
    Pop s (r + 2) p = Pop s (r + 1) (Polynomial.C ((s⁻¹ : Rˣ) : R) * zeta s p) -
      Polynomial.C (((s ^ 2)⁻¹ : Rˣ) : R) * Pop s r p +
        Polynomial.C (γR ((s : R) ^ 2) (r + 1)) * p := by
  have hr : Pop s r p = ∑ m ∈ range (r + 1),
      Polynomial.C (γR ((s : R) ^ 2) m) * calU s (r - m) p := by
    rw [Pop, sum_range_succ, Nat.sub_self]; simp [calU]
  rw [Pop, sum_range_succ, show r + 2 - (r + 1) = 1 by omega, calU_one, Pop, hr, mul_sum,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have := mem_range.1 hm
  rw [show r + 2 - m = (r - m) + 2 by omega, show r + 1 - m = (r - m) + 1 by omega, calU_rec]
  ring

/-- **Lemma P139 (iii)** (v152). For every solution `v` of the three-term relation, every `r ≥ 0`
and every `f` in `Sym`: `Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P_r·f))(x = Q)`.

Scope: over any field `R` with `s` a unit, `Q = s²` (so over `ℤ[s, s⁻¹]` by taking
`R = ℚ(s)`); `v : ℤ → R` with the relation for every `j` (`IsSol`). `ψ̃_r` is the closed form of
Lemma P104 at `q = 1/Q` in `R[x, x⁻¹]` (`psiV`). `Sym` is written in the basis `H_κ`, as
polynomials in `Y` (`Yᵏ ↔ H_κ`), with `ζ` as `zeta`, `𝒰_r` as `calU`, `P_r` as `Pop`
(`Σ_{m<r}`, the term `m = 0` vanishing); `M_v[f] = Λ_v[τf]`. The proof is the induction of v152
written for `Λ_v[ψ̃_r·τf]` directly: the step uses Lemma P138 (i) (`psiV_rec`), part (i)
(`op_identity`, `Lam_Dop`), part (ii) (`tau_zeta`) and Lemma P138 (ii); the recurrences of
`𝒰_r` and `P_r` are `calU_rec`, `Pop_rec`.

[formalises: v152 Lemma P139 (iii)] -/
theorem lemmaP139_iii {v : ℤ → R} (hv : IsSol s v) (r : ℕ) (p : Polynomial R) :
    Lam v (psiV (((s ^ 2)⁻¹ : Rˣ) : R) r * tau s p) =
      Lam v (tau s (calU s r p)) + evU (s ^ 2) (tau s (Pop s r p)) := by
  have hγ : ∀ n, evU 1 (psiV (((s ^ 2)⁻¹ : Rˣ) : R) n) = γR ((s : R) ^ 2) n := fun n ↦ by
    have h := evU_psiV (s ^ 2) 1 n
    rw [Units.val_one, lemmaP138_ii (s ^ 2).ne_zero, Units.val_pow_eq_pow_val] at h
    rw [h, γR]
  have key : ∀ r, (∀ p, Lam v (psiV (((s ^ 2)⁻¹ : Rˣ) : R) r * tau s p) =
      Lam v (tau s (calU s r p)) + evU (s ^ 2) (tau s (Pop s r p))) ∧
      (∀ p, Lam v (psiV (((s ^ 2)⁻¹ : Rˣ) : R) (r + 1) * tau s p) =
      Lam v (tau s (calU s (r + 1) p)) + evU (s ^ 2) (tau s (Pop s (r + 1) p))) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun p ↦ by simp [psiV_zero, calU, Pop], fun p ↦ ?_⟩
      simp [psiV_one, calU_one, Pop, γR]
    | succ r ih =>
      refine ⟨ih.2, fun p ↦ ?_⟩
      have hrec := psiV_rec ((s ^ 2)⁻¹) r
      have hop := op_identity s (psiV (((s ^ 2)⁻¹ : Rˣ) : R) (r + 1)) (tau s p)
      have hz : C (((s⁻¹ : Rˣ) : R)) * Zop s (tau s p) =
          tau s (Polynomial.C ((s⁻¹ : Rˣ) : R) * zeta s p) := by
        rw [map_mul, tau_C, tau_zeta]
      rw [hz] at hop
      have hev : evU 1 (T (-1) * psiV (((s ^ 2)⁻¹ : Rˣ) : R) (r + 1) * sb (s ^ 2) (tau s p)) =
          γR ((s : R) ^ 2) (r + 1) * evU (s ^ 2) (tau s p) := by
        rw [map_mul, map_mul, hγ, evU_sb]; simp [evU]
      rw [show r + 1 + 1 = r + 2 from rfl, hrec, sub_mul, hop, map_sub, map_add, Lam_Dop s hv, hev,
        mul_assoc, Lam_C_mul, ih.2, ih.1, calU_rec, Pop_rec]
      simp only [map_sub, map_add, map_mul, tau_C, Lam_C_mul]
      simp only [show ∀ a : R, evU (s ^ 2) (C a) = a from fun a ↦ by simp [evU]]
      ring
  exact (key r).1 p

end Three

end MockTheta.V152
