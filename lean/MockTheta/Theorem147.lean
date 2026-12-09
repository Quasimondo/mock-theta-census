module

public import MockTheta.LemmaP139
import Mathlib.Tactic

/-!
# Theorem 147 (v152): the series `B_α` for every `k`, given Corollary 21 (a) of v144

With the lattice values `u_j` of `k = 1` for all `j ∈ ℤ` (`uZ`, from `u₀`, `u₋₁` and the
three-term relation in both directions) and the weights `ψ̃_r` of Lemma P104 at `q = 1/Q`,
`𝔐_ρ[ψ_r]` (v144) is the sum `frakM`, and Theorem 147 states
`Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}`. By Corollary 21 (a) of v144 (not
formalised) the left side is `rule(B_α)`.

This file also contains the link of the basis `H_κ` of v152 with the q-Hermite polynomials of
v149 (`Hsum`): `zeta` is multiplication by `z + 1/z` (`Hsum_zetaA`), and
`(τf)(Q) = ½·CT[Θ·E·f]` (Lemma P139 (ii), second statement).
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

/-! ## `ζ` and `U_n(ζ)` over any commutative ring -/

section Gen

variable {A : Type*} [CommRing A]

/-- `ζ·p = Y·p + (p − p(QY))/Y` with `Q` a parameter. -/
noncomputable def zetaA (Q : A) (p : Polynomial A) : Polynomial A :=
  Polynomial.X * p + Polynomial.divX (p - p.comp (Polynomial.C Q * Polynomial.X))

/-- `U_n(ζ)·p`. -/
noncomputable def UopA (Q : A) : ℕ → Polynomial A → Polynomial A
  | 0, p => p
  | 1, p => zetaA Q p
  | n + 2, p => UopA Q (n + 1) (zetaA Q p) - UopA Q n p

lemma map_divX' {B : Type*} [CommRing B] (φ : A →+* B) (p : Polynomial A) :
    (Polynomial.divX p).map φ = Polynomial.divX (p.map φ) := by
  ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_map]

lemma map_zetaA {B : Type*} [CommRing B] (φ : A →+* B) (Q : A) (p : Polynomial A) :
    (zetaA Q p).map φ = zetaA (φ Q) (p.map φ) := by
  simp [zetaA, map_divX', Polynomial.map_comp]

lemma map_UopA {B : Type*} [CommRing B] (φ : A →+* B) (Q : A) (n : ℕ) :
    ∀ p : Polynomial A, (UopA Q n p).map φ = UopA (φ Q) n (p.map φ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    match n, ih with
    | 0, _ => rfl
    | 1, _ => exact map_zetaA φ Q p
    | n + 2, ih =>
      rw [UopA, UopA, Polynomial.map_sub, ih (n + 1) (by omega), ih n (by omega), map_zetaA]

lemma comp_monomial (Q : A) (n : ℕ) (c : A) :
    (Polynomial.monomial n c).comp (Polynomial.C Q * Polynomial.X) =
      Polynomial.monomial n (c * Q ^ n) := by
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, mul_pow, map_mul, map_pow]
  ring

lemma divX_monomial_zero (c : A) : Polynomial.divX (Polynomial.monomial 0 c) = 0 := by
  ext m; simp

lemma divX_monomial_succ (n : ℕ) (c : A) :
    Polynomial.divX (Polynomial.monomial (n + 1) c) = Polynomial.monomial n c := by
  ext m; rw [Polynomial.coeff_divX, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases h : n = m <;> simp [h]

lemma zetaA_monomial_zero (Q : A) (c : A) :
    zetaA Q (Polynomial.monomial 0 c) = Polynomial.monomial 1 c := by
  rw [zetaA, comp_monomial, ← map_sub, divX_monomial_zero, Polynomial.X_mul_monomial, add_zero]

lemma zetaA_monomial_succ (Q : A) (n : ℕ) (c : A) :
    zetaA Q (Polynomial.monomial (n + 1) c) = Polynomial.monomial (n + 2) c +
      Polynomial.monomial n (c * (1 - Q ^ (n + 1))) := by
  rw [zetaA, comp_monomial, ← map_sub, divX_monomial_succ, Polynomial.X_mul_monomial, mul_sub,
    mul_one]

end Gen

lemma zeta_eq {R : Type*} [Field R] (s : Rˣ) (p : Polynomial R) :
    zeta s p = zetaA ((s : R) ^ 2) p := rfl

lemma Uop_eq {R : Type*} [Field R] (s : Rˣ) (n : ℕ) :
    ∀ p : Polynomial R, Uop s n p = UopA ((s : R) ^ 2) n p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih => rw [Uop, UopA, ih (n + 1) (by omega), ih n (by omega), zeta_eq]

/-! ## The basis `H_κ` -/

variable {K : Type*} [Field K]

/-- `Σ_λ b_λ·H_λ(z)` in `K[z, z⁻¹][[s]]`. -/
noncomputable def Hsum (b : Polynomial K⟦X⟧) : ZR K := b.sum fun n c ↦ ι c * H n

lemma Hsum_add (b b' : Polynomial K⟦X⟧) : Hsum (b + b') = Hsum b + Hsum b' :=
  Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])

lemma Hsum_monomial (n : ℕ) (c : K⟦X⟧) : Hsum (Polynomial.monomial n c) = ι c * H n :=
  Polynomial.sum_monomial_index _ _ (by simp)

lemma Hsum_zero : Hsum (0 : Polynomial K⟦X⟧) = 0 := Polynomial.sum_zero_index _

lemma Hsum_sub (b b' : Polynomial K⟦X⟧) : Hsum (b - b') = Hsum b - Hsum b' := by
  have h := Hsum_add (b - b') b'
  rw [sub_add_cancel] at h
  rw [h]; ring

/-- `ζ` is multiplication by `z + 1/z` (the q-Hermite recurrence of v149). -/
lemma Hsum_zetaA (b : Polynomial K⟦X⟧) :
    Hsum (zetaA ((X : K⟦X⟧) ^ 2) b) = (z 1 + z (-1)) * Hsum b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show zetaA ((X : K⟦X⟧) ^ 2) (p + q) = zetaA (X ^ 2) p + zetaA (X ^ 2) q by
      simp only [zetaA, Polynomial.add_comp]
      rw [show p + q - (p.comp (Polynomial.C ((X : K⟦X⟧) ^ 2) * Polynomial.X) +
          q.comp (Polynomial.C ((X : K⟦X⟧) ^ 2) * Polynomial.X)) =
          (p - p.comp (Polynomial.C ((X : K⟦X⟧) ^ 2) * Polynomial.X)) +
          (q - q.comp (Polynomial.C ((X : K⟦X⟧) ^ 2) * Polynomial.X)) by ring,
        Polynomial.divX_add]
      ring, Hsum_add, Hsum_add, hp, hq]
    ring
  | monomial n c =>
    rcases n with _ | n
    · rw [zetaA_monomial_zero, Hsum_monomial, Hsum_monomial, H_zero, H_one]; ring
    · have e : ((X : K⟦X⟧) ^ 2) ^ (n + 1) = X ^ (2 * (n + 1)) := by rw [← pow_mul]
      rw [zetaA_monomial_succ, Hsum_add, Hsum_monomial, Hsum_monomial, Hsum_monomial, e,
        mul_left_comm, H_rec, map_mul]
      ring

/-- `U_n(z) = zⁿ + z^{n−2} + … + z^{−n}`. -/
noncomputable def Uz (n : ℕ) : ZR K := ∑ i ∈ range (n + 1), z ((n : ℤ) - 2 * i)

lemma Uz_zero : (Uz 0 : ZR K) = 1 := by simp [Uz, z_zero]

lemma Uz_one : (Uz 1 : ZR K) = z 1 + z (-1) := by
  simp [Uz, sum_range_succ]

lemma Uz_succ (n : ℕ) : (Uz (n + 1) : ZR K) = z ((n : ℤ) + 1) + z (-1) * Uz n := by
  rw [Uz, sum_range_succ', Uz, mul_sum, add_comm]
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [← z_add]; congr 1; push_cast; ring

lemma Uz_rec (n : ℕ) : (Uz (n + 2) : ZR K) = Uz (n + 1) * (z 1 + z (-1)) - Uz n := by
  have h1 : (z 1 * z ((n : ℤ) + 1) : ZR K) = z (((n + 1 : ℕ) : ℤ) + 1) := by
    rw [← z_add]; congr 1; push_cast; ring
  have h2 : (z 1 * z (-1) : ZR K) = 1 := by rw [← z_add]; simp [z_zero]
  rw [Uz_succ (n + 1), Uz_succ n]
  linear_combination (-Uz n) * h2 - h1

lemma Uz_G (n : ℕ) : (z (-1) - z 1) * (Uz n : ZR K) = z (-((n : ℤ) + 1)) - z ((n : ℤ) + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Uz_zero]
    | 1, _ =>
      rw [Uz_one, show (z (-1) - z 1) * (z 1 + z (-1) : ZR K) = z (-1) * z (-1) - z 1 * z 1 by ring,
        ← z_add, ← z_add]; norm_num
    | n + 2, ih =>
      rw [Uz_rec, mul_sub, ← mul_assoc, ih (n + 1) (by omega), ih n (by omega)]
      simp only [sub_mul, mul_add, ← z_add]
      push_cast
      ring_nf

lemma Hsum_UopA (n : ℕ) : ∀ b : Polynomial K⟦X⟧,
    Hsum (UopA ((X : K⟦X⟧) ^ 2) n b) = Uz n * Hsum b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b
    match n, ih with
    | 0, _ => rw [UopA, Uz_zero, one_mul]
    | 1, _ => rw [UopA, Hsum_zetaA, Uz_one]
    | n + 2, ih =>
      rw [UopA, Hsum_sub, ih (n + 1) (by omega), ih n (by omega), Hsum_zetaA, Uz_rec]
      ring

/-! ## `CT[Θ·E·H_λ] = 2s^λ` -/

lemma CT_Θ_E_H (n : ℕ) : CT (Θ * (E * H n) : ZR K) = 2 * X ^ n := by
  have hE := hasSum_CT ((hasSum_E (K := K)).mul_right (H n) |>.mul_left Θ)
  have h0 : ∀ m, m ≠ n → CT (Θ * (ι (Pinv m) * X ^ m * H m * H n) : ZR K) = 0 := fun m hm ↦ by
    rw [show (Θ * (ι (Pinv m) * X ^ m * H m * H n) : ZR K) =
      ι (Pinv m * X ^ m) * (Θ * (H m * H n)) by rw [map_mul, map_pow, ι_X]; ring, CT_ι_mul]
    rcases lt_or_gt_of_ne hm with h | h
    · rw [show (H m * H n : ZR K) = H n * H m by ring, CT_Θ_H_H_lt _ _ h, mul_zero]
    · rw [CT_Θ_H_H_lt _ _ h, mul_zero]
  have := hE.unique (hasSum_single n h0)
  rw [this, show (Θ * (ι (Pinv n) * X ^ n * H n * H n) : ZR K) =
      ι (Pinv n * X ^ n) * (Θ * (H n * H n)) by rw [map_mul, map_pow, ι_X]; ring, CT_ι_mul,
    CT_Θ_H_sq, Pinv]
  have hu : (((X : K⟦X⟧) ^ 2; X ^ 2)_n)⁻¹ * ((X : K⟦X⟧) ^ 2; X ^ 2)_n = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [qPochhammer, map_prod]; simp)
  linear_combination 2 * X ^ n * hu

/-! ## In `K((s))`: the lattice values and the functionals -/

section Laurent

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- `s` as a unit of `K((s))`. -/
noncomputable def sU : (K⸨X⸩)ˣ := Units.mk0 sL sL_ne_zero

lemma sU_val : ((sU : (K⸨X⸩)ˣ) : K⸨X⸩) = sL := rfl

/-- `uN n = u_{n−1}` for `n ≥ 0`: `u₋₁`, `u₀` and `u_{n+1} = 1 − Qⁿu_n + Q^{n−1}u_{n−1}`. -/
noncomputable def uN : ℕ → K⸨X⸩
  | 0 => 𝓛 (uK 1)
  | 1 => 𝓛 (uK 0)
  | n + 2 => 1 - ((sL : K⸨X⸩) ^ 2) ^ n * uN (n + 1) + ((sL : K⸨X⸩) ^ 2) ^ ((n : ℤ) - 1) * uN n

/-- The lattice values `u_j` of `k = 1` for all `j ∈ ℤ`: `u_{−κ} = uK κ` and, for `j ≥ 1`, the
three-term relation forward. -/
noncomputable def uZ (j : ℤ) : K⸨X⸩ := if j ≤ 0 then 𝓛 (uK (-j).toNat) else uN (j + 1).toNat

lemma uZ_neg (κ : ℕ) : uZ (-(κ : ℤ)) = 𝓛 (uK κ) := by
  simp only [uZ, show -(κ : ℤ) ≤ 0 by omega, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma uZ_nat (n : ℕ) : (uZ ((n : ℤ) - 1) : K⸨X⸩) = uN n := by
  rcases n with _ | _ | n
  · rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, uZ_neg (K := K)]; rfl
  · rw [show ((1 : ℕ) : ℤ) - 1 = -((0 : ℕ) : ℤ) by norm_num, uZ_neg (K := K)]; rfl
  · simp only [uZ, show ¬ (((n + 2 : ℕ) : ℤ) - 1 ≤ 0) by omega, ↓reduceIte]; congr 1; omega

/-- The `u_j` satisfy `u_j + Q^{j−1}u_{j−1} − Q^{j−2}u_{j−2} = 1` for every `j ∈ ℤ`. -/
lemma isSol_uZ : IsSol (sU : (K⸨X⸩)ˣ) uZ := by
  intro j
  rw [sU_val]
  have hQ : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero _ sL_ne_zero
  rcases le_or_gt j 0 with hj | hj
  · obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, j = -(κ : ℤ) := ⟨(-j).toNat, by omega⟩
    rw [show -(κ : ℤ) - 1 = -((κ + 1 : ℕ) : ℤ) by push_cast; ring,
      show -(κ : ℤ) - 2 = -((κ + 2 : ℕ) : ℤ) by push_cast; ring, uZ_neg, uZ_neg, uZ_neg, uK]
    simp only [map_add, map_mul, map_sub, map_pow, map_one]
    rw [show (𝓛 X : K⸨X⸩) = sL from rfl]
    have e1 : ((sL : K⸨X⸩) ^ 2) ^ (-((κ + 2 : ℕ) : ℤ)) * sL ^ (2 * (κ + 2)) = 1 := by
      rw [pow_mul (sL : K⸨X⸩) 2 (κ + 2), ← zpow_natCast ((sL : K⸨X⸩) ^ 2) (κ + 2),
        ← zpow_add₀ hQ, neg_add_cancel, zpow_zero]
    have e2 : ((sL : K⸨X⸩) ^ 2) ^ (-((κ + 2 : ℕ) : ℤ)) * sL ^ 2 =
        ((sL : K⸨X⸩) ^ 2) ^ (-((κ + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add_one₀ hQ]; congr 1
    linear_combination (-(𝓛 (uK κ) - 1)) * e1 - 𝓛 (uK (κ + 1)) * e2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have h1 := uZ_nat (K := K) (n + 2)
    have h2 := uZ_nat (K := K) (n + 1)
    have h3 := uZ_nat (K := K) n
    push_cast at h1 h2 h3
    rw [show (n : ℤ) + 1 = (n : ℤ) + 2 - 1 by ring, h1,
      show (n : ℤ) + 2 - 1 - 1 = (n : ℤ) + 1 - 1 by ring, h2,
      show (n : ℤ) + 2 - 1 - 2 = (n : ℤ) - 1 by ring, h3, uN,
      show (n : ℤ) + 1 - 1 = (n : ℤ) by ring, zpow_natCast]
    ring

lemma tau_monomial {R : Type*} [Field R] (s : Rˣ) (n : ℕ) (a : R) :
    tau s (Polynomial.monomial n a) =
      LaurentPolynomial.C (a * ((s⁻¹ : Rˣ) : R) ^ n) * LaurentPolynomial.T n := by
  rw [tau, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow, ← map_pow,
    LaurentPolynomial.T_pow, map_mul, mul_one, mul_assoc]

/-- `M_u[f] = Λ_u[τf] = −½·CT[Θ·E·L(sz)·f]` for `f = Σ b_λH_λ` (Theorem 144 of v149). -/
lemma Lam_tau_map (h2 : (2 : K) ≠ 0) (b : Polynomial K⟦X⟧) :
    Lam uZ (tau sU (b.map 𝓛)) = 𝓛 (-C (2⁻¹ : K) * CT (Θ * (E * (Hsum b * Lsz)))) := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, hp, hq, Hsum_add, ← map_add]
    congr 1
    rw [add_mul, mul_add, mul_add, map_add]; ring
  | monomial n c =>
    rw [Polynomial.map_monomial, tau_monomial, Lam_CT, uZ_neg, Hsum_monomial,
      (theorem144 h2 n).1, (theorem144 h2 n).2,
      show (Θ * (E * (ι c * H n * Lsz)) : ZR K) = ι c * (Θ * (E * (H n * Lsz))) by ring,
      CT_ι_mul, Units.val_inv_eq_inv_val, sU_val]
    simp only [map_mul, map_neg, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl]
    have : (sL : K⸨X⸩)⁻¹ ^ n * sL ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ sL_ne_zero, one_pow]
    linear_combination (-(𝓛 c * 𝓛 (C (2⁻¹ : K)) * 𝓛 (CT (Θ * (E * (H n * Lsz)))))) * this

lemma eval_X_eq_CT (h2 : (2 : K) ≠ 0) (b : Polynomial K⟦X⟧) :
    b.eval X = C (2⁻¹ : K) * CT (Θ * (E * Hsum b)) := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, hp, hq, Hsum_add, mul_add, mul_add, map_add, mul_add]
  | monomial n c =>
    rw [Polynomial.eval_monomial, Hsum_monomial,
      show (Θ * (E * (ι c * H n)) : ZR K) = ι c * (Θ * (E * H n)) by ring, CT_ι_mul, CT_Θ_E_H]
    have : (C (2⁻¹ : K) : K⟦X⟧) * 2 = 1 := by
      rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul, inv_mul_cancel₀ h2,
        map_one]
    linear_combination (-(c * X ^ n)) * this

/-- **Lemma P139 (ii)** (v152). `τ(ζ·f) = 𝐙·τ(f)` for `f` in `Sym`, where `ζ·f` is
multiplication by `z + 1/z`; and `(τf)(x = Q) = ½·CT[Θ·E·f]`.

Scope: the first statement over any field `R` with `s` a unit (`tau_zeta`), `Sym` in the basis
`H_κ` (polynomials in `Y`, `Yᵏ ↔ H_κ`); that `zeta` is multiplication by `z + 1/z` on the
q-Hermite polynomials `H_κ` of v149 is `Hsum_zetaA` (over `K[[s]]`, from the recurrence `H_rec`).
The second statement in `K((s))` (`K` a field with `2 ≠ 0`, `Q = s²`) for `f = Σ b_λH_λ` with
`b_λ ∈ K[[s]]` (`Hsum`), from `E = Σ_λ s^λH_λ/(Q)_λ` and `CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ}`.

[formalises: v152 Lemma P139 (ii)] -/
theorem lemmaP139_ii (h2 : (2 : K) ≠ 0) :
    (∀ p : Polynomial K⸨X⸩, tau sU (zeta sU p) = Zop sU (tau sU p)) ∧
    (∀ b : Polynomial K⟦X⟧, Hsum (zetaA ((X : K⟦X⟧) ^ 2) b) = (z 1 + z (-1)) * Hsum b) ∧
    ∀ b : Polynomial K⟦X⟧,
      evU (sU ^ 2) (tau sU (b.map 𝓛)) = 𝓛 (C (2⁻¹ : K) * CT (Θ * (E * Hsum b))) := by
  refine ⟨tau_zeta sU, Hsum_zetaA, fun b ↦ ?_⟩
  rw [evU_tau, sU_val, Polynomial.eval_map, show (sL : K⸨X⸩) = 𝓛 X from rfl,
    Polynomial.eval₂_hom, eval_X_eq_CT h2]

/-- **Lemma P139** (v152), the three parts together, in `K((s))` with `Q = s²`.

Scope: parts (i) and (iii) hold over any field with `s` a unit (`lemmaP139_i`, `lemmaP139_iii`);
here they are stated for `K((s))`, where part (ii) has its second statement
(`lemmaP139_ii`), with the scope given there.

[formalises: v152 Lemma P139] -/
theorem lemmaP139 (h2 : (2 : K) ≠ 0) :
    ((∀ ψ F : LaurentPolynomial K⸨X⸩, ((LaurentPolynomial.T (-1) +
      LaurentPolynomial.C (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) * LaurentPolynomial.T 1) * ψ +
      (1 - LaurentPolynomial.C (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) * LaurentPolynomial.T 1) *
        sb (sU ^ 2)⁻¹ ψ) * F =
      ψ * (LaurentPolynomial.C ((sU⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) * Zop sU F) +
        Dop sU (LaurentPolynomial.T (-1) * ψ * sb (sU ^ 2) F)) ∧
      ∀ v : ℤ → K⸨X⸩, IsSol sU v → ∀ G, Lam v (Dop sU G) = evU 1 G) ∧
    ((∀ p : Polynomial K⸨X⸩, tau sU (zeta sU p) = Zop sU (tau sU p)) ∧
      (∀ b : Polynomial K⟦X⟧, Hsum (zetaA ((X : K⟦X⟧) ^ 2) b) = (z 1 + z (-1)) * Hsum b) ∧
      ∀ b : Polynomial K⟦X⟧, evU (sU ^ 2) (tau sU (b.map (HahnSeries.ofPowerSeries ℤ K))) =
        HahnSeries.ofPowerSeries ℤ K (C (2⁻¹ : K) * CT (Θ * (E * Hsum b)))) ∧
    ∀ v : ℤ → K⸨X⸩, IsSol sU v → ∀ (r : ℕ) (p : Polynomial K⸨X⸩),
      Lam v (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r * tau sU p) =
        Lam v (tau sU (calU sU r p)) + evU (sU ^ 2) (tau sU (Pop sU r p)) :=
  ⟨lemmaP139_i sU, lemmaP139_ii h2, fun _ hv r p ↦ lemmaP139_iii sU hv r p⟩

end Laurent

/-! ## The sums over `κ` -/

section Kappa

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- `Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ) = s^{−κ}·Y_κ(r, ρ)` (Lemma P135 (i) of v151). -/
lemma sL_Xt (k κ : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (sL : K⸨X⸩) ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ =
      sL ^ (-(κ : ℤ)) * 𝓛 (Y k κ r ρ) := by
  have hi := lemmaP135_i (K := K) k κ r ρ hρ1 hρ
  by_cases hp : ((κ : ℤ) + ρ - r) % 2 = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℤ, (κ : ℤ) = ρ - r + 2 * c := ⟨((κ : ℤ) - (ρ - r)) / 2, by omega⟩
    have he : ((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2 = 2 * (c * (ρ - r + c)) + -κ :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have he4 : ((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4 = c * (ρ - r + c) :=
      ediv_of_eq _ (by rw [hc]; ring) le_rfl (by norm_num)
    have hY := hi.1.1 hp
    rw [he4, Qt_eq, ← zpow_mul] at hY
    rw [he, zpow_add₀ sL_ne_zero, mul_right_comm, hY, mul_comm]
  · rw [(hi.1.2 hp).1, (hi.1.2 hp).2]; simp

lemma isCone_Uz_X (c : ℕ) : IsCone (Uz c * X ^ c : ZR K) := by
  rw [Uz, sum_mul]
  exact isCone_sum _ fun i hi ↦ isCone_z_X _ _ (by
    have := mem_range.1 hi; rw [abs_le]; constructor <;> omega)

/-- `Σ_κ Y_κ(1, ρ)·CT[Θ·H_κ·U_c(z)·F]/(Q)_κ = CT[G_{c+1,ρ}·F]` for `F` with the cone
property: Lemma P135 (iii) of v151 with the character `U_c`. -/
lemma hasSum_kappa_U (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (c : ℕ)
    {F : ZR K} (hF : IsCone F) :
    HasSum (fun κ : ℕ ↦ 𝓛 (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz c * F)))))
      (𝓛 (CT (G k ((c : ℤ) + 1) ρ * F))) := by
  have h := hasSum_coe (hasSum_kappa h2 k 1 ρ hρ1 hρ ((isCone_Uz_X c).mul hF))
  have hX : (X : ZR K) ^ c = ι (X ^ c) := by rw [map_pow, ι_X]
  have hG : (G k 1 ρ * (Uz c * X ^ c * F) : ZR K) = ι (X ^ c) * (G k ((c : ℤ) + 1) ρ * F) := by
    rw [← hX, G, G, show ((z (-1) - z 1) * (ϑ k ρ - ϑ k (-ρ)) * (Uz c * X ^ c * F) : ZR K) =
      (z (-1) - z 1) * Uz c * (ϑ k ρ - ϑ k (-ρ)) * X ^ c * F by ring, Uz_G]
    ring
  have hT : ∀ κ : ℕ, (Θ * (H κ * (Uz c * X ^ c * F)) : ZR K) =
      ι (X ^ c) * (Θ * (H κ * (Uz c * F))) := fun κ ↦ by rw [← hX]; ring
  simp only [hG, hT, CT_ι_mul] at h
  have hs : (sL : K⸨X⸩) ^ (-(c : ℤ)) * 𝓛 (X ^ c) = 1 := by
    rw [map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ sL_ne_zero)]
  convert h.mul_left (sL ^ (-(c : ℤ))) using 1
  · funext κ
    rw [show Y k κ 1 ρ * Pinv κ * (X ^ c * CT (Θ * (H κ * (Uz c * F)))) =
      X ^ c * (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz c * F)))) by ring,
      map_mul (HahnSeries.ofPowerSeries ℤ K) (X ^ c), ← mul_assoc (sL ^ (-(c : ℤ))), hs, one_mul]
  · rw [map_mul (HahnSeries.ofPowerSeries ℤ K) (X ^ c), ← mul_assoc (sL ^ (-(c : ℤ))), hs, one_mul]

/-- `γ_m` in `K((s))`. -/
lemma γR_eq (m : ℕ) : γR ((sL : K⸨X⸩) ^ 2) m = 𝓛 (γ m) := by
  simp only [γR, γ, map_sum, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, pow_mul]

/-- `b_β(n) − b_β(−n−2)` for `0 ≤ n < k`: only `n + 1 = ℓ` contributes, with `2s^{ℓ−1}`. -/
lemma bβ_small (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n : ℕ) (hn : n + 1 ≤ k) :
    (bβ k ℓ n : K⟦X⟧) - bβ k ℓ (-(n : ℤ) - 2) = if n + 1 = ℓ then 2 * X ^ (ℓ - 1) else 0 := by
  have hm1 : ((n : ℤ) + 1) % (2 * k + 1) = n + 1 := emod_of_eq 0 (by ring) (by omega) (by omega)
  have hd1 : (n : ℤ) / (2 * k + 1) = 0 := ediv_of_eq 0 (by ring) (by omega) (by omega)
  have hm2 : (-(n : ℤ) - 2 + 1) % (2 * k + 1) = 2 * k - n :=
    emod_of_eq (-1) (by ring) (by omega) (by omega)
  have hd1' : (n : ℤ) / (2 * k + 1) = 0 := hd1
  have hd2 : (-(n : ℤ) - 2) / (2 * k + 1) = -1 :=
    ediv_of_eq (c := 2 * k - 1 - n) (-1) (by ring) (by omega) (by omega)
  simp only [bβ, hm1, hd1, hm2, hd2]
  by_cases h : n + 1 = ℓ
  · subst h
    have e2 : ((-(n : ℤ) - 2 + 1) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * k + 1) +
        ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring_nf; simp
    simp only [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, true_or, ↓reduceIte,
      show (2 * (k : ℤ) - n = 2 * k + 1 - ((n + 1 : ℕ) : ℤ)) by push_cast; ring, or_true,
      e2, Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Int.toNat_natCast,
      Nat.add_sub_cancel]
    norm_num
    ring
  · have c1 : ¬ ((n : ℤ) + 1 = ℓ ∨ (n : ℤ) + 1 = 2 * k + 1 - ℓ) := by omega
    have c2 : ¬ (2 * (k : ℤ) - n = ℓ ∨ 2 * (k : ℤ) - n = 2 * k + 1 - ℓ) := by omega
    simp [c1, c2, h]

end Kappa

/-! ## `𝔐_ρ[ψ_r]` and Theorem 147 -/

section Main

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The term `κ` of `𝔐_ρ[ψ_r]` (v144): the term of `𝔐_ρ = 𝔑_{1,ρ}` with `u_{−κ}` replaced by
`Λ_u[xᵏψ̃_r] = Σ_i ψ̃_{r,i}·u_{−κ−i}`, `ψ̃_r = ψ_r` at `q = 1/Q`. -/
noncomputable def frakMt (k r : ℕ) (ρ : ℤ) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) / 2)) * Xt k κ 1 ρ *
    Lam uZ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r * LaurentPolynomial.T κ) * 𝓛 (Pinv κ)

/-- `𝔐_ρ[ψ_r]` (v144), in `K((s))`. -/
noncomputable def frakM (k r : ℕ) (ρ : ℤ) : K⸨X⸩ := ∑' κ : ℕ, frakMt k r ρ κ

lemma sq_sL : (sL : K⸨X⸩) ^ 2 = 𝓛 (X ^ 2) := by rw [map_pow]; rfl

lemma calU_lam (h2 : (2 : K) ≠ 0) (n : ℕ) (b : Polynomial K⟦X⟧) :
    Lam uZ (tau sU (calU sU (n + 1) (b.map 𝓛))) =
      sL ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K) * CT (Θ * (E * (Uz n * Hsum b * Lsz)))) := by
  rw [calU, map_mul, tau_C, Lam_C_mul, Uop_eq, sU_val, sq_sL, ← map_UopA, Lam_tau_map h2,
    Hsum_UopA]

lemma calU_eval (h2 : (2 : K) ≠ 0) (n : ℕ) (b : Polynomial K⟦X⟧) :
    (calU sU (n + 1) (b.map 𝓛)).eval sL =
      sL ^ (-(n : ℤ)) * 𝓛 (C (2⁻¹ : K) * CT (Θ * (E * (Uz n * Hsum b)))) := by
  rw [calU, Polynomial.eval_mul, Polynomial.eval_C, Uop_eq, sU_val, sq_sL, ← map_UopA,
    Polynomial.eval_map, show (sL : K⸨X⸩) = 𝓛 X from rfl, Polynomial.eval₂_hom,
    eval_X_eq_CT h2, Hsum_UopA]

lemma Hsum_X_pow (κ : ℕ) : Hsum (Polynomial.X ^ κ : Polynomial K⟦X⟧) = H κ := by
  rw [Polynomial.X_pow_eq_monomial, Hsum_monomial, map_one, one_mul]

/-- The term `κ` of `𝔐_ρ[ψ_{n+1}]` by Lemma P139 (iii) and (ii) and Theorem 144 of v149. -/
lemma frakMt_eq (h2 : (2 : K) ≠ 0) (k n : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (κ : ℕ) :
    frakMt k (n + 1) ρ κ = sL ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K)) *
      𝓛 (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz n * (E * Lsz))))) +
      ∑ m ∈ range (n + 1), 𝓛 (γ m) * sL ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz (n - m) * E)))) := by
  set p : Polynomial K⸨X⸩ := (Polynomial.X ^ κ : Polynomial K⟦X⟧).map 𝓛 with hp
  have hτ : tau sU p = LaurentPolynomial.C ((sL : K⸨X⸩) ^ (-(κ : ℤ))) * LaurentPolynomial.T κ := by
    rw [hp, Polynomial.X_pow_eq_monomial, Polynomial.map_monomial, map_one, tau_monomial, one_mul,
      Units.val_inv_eq_inv_val, sU_val, zpow_neg, zpow_natCast, inv_pow]
  have h1 : (sL : K⸨X⸩) ^ (-(κ : ℤ)) *
      Lam uZ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) (n + 1) * LaurentPolynomial.T κ) =
      Lam uZ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) (n + 1) * tau sU p) := by
    rw [hτ, mul_left_comm, Lam_C_mul]
  have h4 : Lam uZ (tau sU (calU sU (n + 1) p)) =
      sL ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K) * CT (Θ * (H κ * (Uz n * (E * Lsz))))) := by
    rw [hp, calU_lam h2, Hsum_X_pow,
      show (Θ * (E * (Uz n * H κ * Lsz)) : ZR K) = Θ * (H κ * (Uz n * (E * Lsz))) by ring]
  have h5 : evU (sU ^ 2) (tau sU (Pop sU (n + 1) p)) = ∑ m ∈ range (n + 1),
      𝓛 (γ m) * (sL ^ (-((n - m : ℕ) : ℤ)) *
        𝓛 (C (2⁻¹ : K) * CT (Θ * (H κ * (Uz (n - m) * E))))) := by
    rw [evU_tau, Pop, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' := mem_range.1 hm
    rw [Polynomial.eval_mul, Polynomial.eval_C, sU_val, γR_eq,
      show n + 1 - m = (n - m) + 1 by omega, hp, calU_eval h2, Hsum_X_pow,
      show (Θ * (E * (Uz (n - m) * H κ)) : ZR K) = Θ * (H κ * (Uz (n - m) * E)) by ring]
  rw [frakMt, sL_Xt k κ 1 ρ hρ1 hρ,
    show (sL : K⸨X⸩) ^ (-(κ : ℤ)) * 𝓛 (Y k κ 1 ρ) *
      Lam uZ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) (n + 1) * LaurentPolynomial.T κ) *
      𝓛 (Pinv κ) = 𝓛 (Y k κ 1 ρ) * 𝓛 (Pinv κ) * ((sL : K⸨X⸩) ^ (-(κ : ℤ)) *
      Lam uZ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) (n + 1) * LaurentPolynomial.T κ)) by ring,
    h1, lemmaP139_iii sU isSol_uZ (n + 1) p, h4, h5, mul_add, mul_sum]
  congr 1
  · simp only [map_mul (HahnSeries.ofPowerSeries ℤ K)]; ring
  · refine sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul (HahnSeries.ofPowerSeries ℤ K)]; ring

/-- `𝔐_ρ[ψ_{n+1}] = Q^{−n/2}·𝔑_{n+1,ρ} + Σ_{m≤n} γ_m·Q^{−(n−m)/2}·½·CT[G_{n−m+1,ρ}·E]`. -/
lemma hasSum_frakMt (h2 : (2 : K) ≠ 0) (k n : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (frakMt k (n + 1) ρ) (sL ^ (-(n : ℤ)) * frakN k ((n + 1 : ℕ) : ℤ) ρ +
      ∑ m ∈ range (n + 1), 𝓛 (γ m) * sL ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (CT (G k (((n - m : ℕ) : ℤ) + 1) ρ * E))) := by
  have h1 := (hasSum_kappa_U h2 k ρ hρ1 hρ n ((isCone_E (K := K)).mul isCone_Lsz)).mul_left
    ((sL : K⸨X⸩) ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K)))
  have hm := hasSum_sum (s := range (n + 1)) fun m _ ↦
    (hasSum_kappa_U h2 k ρ hρ1 hρ (n - m) (isCone_E (K := K))).mul_left
      (𝓛 (γ m) * (sL : K⸨X⸩) ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)))
  have hv : (sL : K⸨X⸩) ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K)) *
      𝓛 (CT (G k ((n : ℤ) + 1) ρ * (E * Lsz))) = sL ^ (-(n : ℤ)) * frakN k ((n + 1 : ℕ) : ℤ) ρ := by
    rw [(lemmaP137_i h2 k _ ρ hρ1 hρ).2.2, Nat.cast_succ,
      show (E * G k ((n : ℤ) + 1) ρ * Lsz : ZR K) = G k ((n : ℤ) + 1) ρ * (E * Lsz) by ring,
      map_mul (HahnSeries.ofPowerSeries ℤ K) (-C (2⁻¹ : K))]
    ring
  rw [← hv, show frakMt k (n + 1) ρ = _ from funext (frakMt_eq h2 k n ρ hρ1 hρ)]
  exact h1.add hm

/-- **Theorem 147** (v152). For `k ≥ 1`, `1 ≤ ℓ ≤ k` and `1 ≤ r ≤ k + 1` (`α = 2k + 3 − 2r`,
`β = 2k + 1 − 2ℓ`, `e = r − ℓ − 1`):
`Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}`.

Scope: in `K((s))`, `K` a field with `2 ≠ 0`, `Q = s²`. `𝔐_ρ[ψ_r]` is `frakM`: the sum of v144
over `κ` with `u_{−κ}` replaced by `Σ_i ψ̃_{r,i}·u_{−κ−i}`, where `ψ̃_r` is `ψ_r` of Lemma P104
(v128) at `q = 1/Q` (`psiV`) and the lattice values `u_j` of positive index come from the
three-term relation (`uZ`); the sum converges (`hasSum_frakMt`). `𝒩⁻` is `NminusG` (v151), the
polynomial is `γ (r − ℓ)`. The identification `rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r]` (Corollary 21
(a) of v144) is not formalised, so the statement about `rule(B_α)` follows only given it.
Proof as in the text: Lemma P139 (iii) splits each term; the first part is
`Q^{−(r−1)/2}·𝔑_{r,ρ}` through Lemma P135 (iii) with `(z⁻¹ − z)·U_{r−1}(z) = z^{−r} − z^r`, and
Theorem 146 (v151) sums it; in the second only `m = r − ℓ` survives, by Lemma P136.

[formalises: v152 Theorem 147] -/
theorem theorem147 (h2 : (2 : K) ≠ 0) (k ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hr1 : 1 ≤ r)
    (hr : r ≤ k + 1) :
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakM k r ρ =
      -𝓛 (NminusG k (2 * k + 3 - 2 * r) (2 * k + 1 - 2 * ℓ)) + 𝓛 (γ (r - ℓ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hM : ∀ ρ ∈ Icc 1 k, frakM k (n + 1) (ρ : ℤ) = _ := fun ρ hρ ↦
    (hasSum_frakMt h2 k n ρ (by exact_mod_cast (mem_Icc.1 hρ).1)
      (by exact_mod_cast (mem_Icc.1 hρ).2)).tsum_eq
  rw [sum_congr rfl fun ρ hρ ↦ by rw [hM ρ hρ]]
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  have hP1 : ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(n : ℤ)) *
      frakN k ((n + 1 : ℕ) : ℤ) ρ) =
      -𝓛 (NminusG k (2 * k + 3 - 2 * ((n + 1 : ℕ) : ℤ)) (2 * k + 1 - 2 * ℓ)) := by
    rw [show ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(n : ℤ)) *
      frakN k ((n + 1 : ℕ) : ℤ) ρ) = (sL : K⸨X⸩) ^ (-(n : ℤ)) *
        ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakN k ((n + 1 : ℕ) : ℤ) ρ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      theorem146 h2 k ℓ (n + 1) hℓ1 hℓ hr1 hr, Nat.add_sub_cancel, map_mul, map_pow,
      show (𝓛 X : K⸨X⸩) = sL from rfl, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero n sL_ne_zero]
  have hP2 : ∀ m ∈ range (n + 1), ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) *
      (𝓛 (γ m) * sL ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (CT (G k (((n - m : ℕ) : ℤ) + 1) ρ * E))) =
      if m = n + 1 - ℓ then 𝓛 (γ (n + 1 - ℓ)) else 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hγ0 : (γ 0 : K⟦X⟧) = 0 := by simp [γ]
      split_ifs with h
      · rw [← h, hγ0]; simp
      · simp [hγ0]
    set c := n - m with hc
    have hs : ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * 𝓛 (CT (G k ((c : ℤ) + 1) ρ * E)) =
        𝓛 (bβ k ℓ c - bβ k ℓ (-(c : ℤ) - 2)) := by
      rw [show ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * 𝓛 (CT (G k ((c : ℤ) + 1) ρ * E)) =
          𝓛 (CT (E * ∑ ρ ∈ Icc 1 k, ι (Cm k ℓ ρ) * G k ((c : ℤ) + 1) ρ)) by
        rw [mul_sum, map_sum, map_sum]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [show (E * (ι (Cm k ℓ ρ) * G k ((c : ℤ) + 1) ρ) : ZR K) =
          ι (Cm k ℓ ρ) * (G k ((c : ℤ) + 1) ρ * E) by ring, CT_ι_mul,
          map_mul (HahnSeries.ofPowerSeries ℤ K)],
        (lemmaP136 (K := K) k ℓ hℓ1 hℓ).2.2, sub_mul, map_sub, mul_comm (z _), mul_comm (z _),
        CT_Bβ_z, CT_Bβ_z, show (c : ℤ) + 1 - 1 = c by ring,
        show -((c : ℤ) + 1) - 1 = -(c : ℤ) - 2 by ring]
    rw [show ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (𝓛 (γ m) * sL ^ (-(c : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (CT (G k ((c : ℤ) + 1) ρ * E))) = 𝓛 (γ m) * sL ^ (-(c : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * 𝓛 (CT (G k ((c : ℤ) + 1) ρ * E)) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      hs, bβ_small k ℓ hℓ1 hℓ c (by omega)]
    by_cases h : c + 1 = ℓ
    · have hm2 : m = n + 1 - ℓ := by omega
      have hl : ℓ - 1 = c := by omega
      simp only [h, hm2, ↓reduceIte, hl]
      have h2' : (C (2⁻¹ : K) : K⟦X⟧) * 2 = 1 := by
        rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul,
          inv_mul_cancel₀ h2, map_one]
      have hs' : (sL : K⸨X⸩) ^ (-(c : ℤ)) * 𝓛 (X ^ c) = 1 := by
        rw [map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, zpow_neg, zpow_natCast,
          inv_mul_cancel₀ (pow_ne_zero _ sL_ne_zero)]
      rw [← hm2]
      calc 𝓛 (γ m) * sL ^ (-(c : ℤ)) * 𝓛 (C (2⁻¹ : K)) * 𝓛 (2 * X ^ c)
          = 𝓛 (γ m) * 𝓛 (C (2⁻¹ : K) * 2) * (sL ^ (-(c : ℤ)) * 𝓛 (X ^ c)) := by
            rw [map_mul (HahnSeries.ofPowerSeries ℤ K) 2, map_mul (HahnSeries.ofPowerSeries ℤ K)]
            ring
        _ = 𝓛 (γ m) := by rw [h2', hs', map_one, mul_one, mul_one]
    · have hm2 : m ≠ n + 1 - ℓ := by omega
      simp [h, hm2]
  rw [sum_congr rfl hP2, sum_ite_eq', hP1]
  simp only [mem_range, show n + 1 - ℓ < n + 1 by omega, ↓reduceIte]

end Main

end MockTheta.V152
