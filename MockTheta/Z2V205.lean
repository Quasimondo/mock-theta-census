module

public import MockTheta.Theorem215
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v205: Lemma P226 for formal `β` and `t`

In `P = K[z, z⁻¹][[s]][β]` (`Q = s²`, `β` a polynomial variable) and `P[[t]]`:
`(βtz)∞(βt/z)∞/((tz)∞(t/z)∞) = Σ_κ (H_κ(z)/(Q)_κ)·t^κ·Σ_k (−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}t^{2k}/(Q)_k`,
with the left side as the product of its two `q`-binomial expansions
`(βx)∞/(x)∞ = Σ_a (β)_a xᵃ/(Q)_a` at `x = tz` and `x = t/z`.

The proof is v205's: both sides `F` satisfy `F(β) = (1 − βtζ + β²t²)F(Qβ)` (`ζ = z + z⁻¹`; for the
right side by the five-term identity and the recurrence of `H_κ`) and agree at `β = 0`; a
polynomial `p` with `p(β) = p(Qβ)` is constant, since `1 − Qᵐ` is a unit.
-/

@[expose] public section

open Finset
open scoped QTheory PowerSeries

namespace MockTheta.ZS

variable {K : Type*} [Field K]

local notation "𝒫" => Polynomial (ZR K)

/-- `Q` as a constant of `P`. -/
noncomputable def zf_q : 𝒫 := Polynomial.C (Q : ZR K)

/-- `β`. -/
noncomputable def zf_β : 𝒫 := Polynomial.X

/-- `β ↦ Qβ`. -/
noncomputable def zf_sg : 𝒫 →+* 𝒫 := Polynomial.compRingHom (zf_q * Polynomial.X)

/-- `1/(Q)_n`. -/
noncomputable def zf_iq (n : ℕ) : 𝒫 := Polynomial.C (ι (Pinv n))

/-- `(β)_a/(Q)_a`. -/
noncomputable def zf_e (a : ℕ) : 𝒫 := zf_iq a * (zf_β; zf_q)_a

/-- `A(κ, k) = (−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}/(Q)_k`. -/
noncomputable def zf_Ak (κ k : ℕ) : 𝒫 :=
  (-zf_β) ^ k * zf_q ^ (k.choose 2) * (zf_β; zf_q)_(κ + k) * zf_iq k

lemma zf_sg_C (c : ZR K) : zf_sg (Polynomial.C c) = Polynomial.C c := by
  simp [zf_sg]

lemma zf_sg_q : zf_sg (zf_q : 𝒫) = zf_q := zf_sg_C _

lemma zf_sg_iq (n : ℕ) : zf_sg (zf_iq n : 𝒫) = zf_iq n := zf_sg_C _

lemma zf_sg_β : zf_sg (zf_β : 𝒫) = zf_q * zf_β := by
  simp [zf_sg, zf_β]

lemma zf_sg_poch (n : ℕ) : zf_sg ((zf_β; zf_q)_n : 𝒫) = (zf_q * zf_β; zf_q)_n := by
  rw [map_qPochhammer, zf_sg_β, zf_sg_q]

lemma zf_q_pow (n : ℕ) : (zf_q : 𝒫) ^ n = Polynomial.C (ι ((PowerSeries.X : K⟦X⟧) ^ (2 * n))) := by
  rw [zf_q, ← map_pow, ι, map_pow (PowerSeries.map _), PowerSeries.map_X, pow_mul]; rfl

lemma zf_iq_succ (n : ℕ) : zf_iq (n + 1) * (1 - zf_q ^ (n + 1)) = (zf_iq n : 𝒫) := by
  rw [zf_iq, zf_iq, zf_q_pow, ← map_one Polynomial.C, ← map_sub, ← map_mul, ← map_one ι,
    ← map_sub, ← map_mul, Pinv_succ]

lemma zf_iq_zero : (zf_iq 0 : 𝒫) = 1 := by simp [zf_iq, Pinv]

/-- `(β)_{a+1} = (1 − β)(Qβ)_a` and `(Qβ)_{a+1} = (Qβ)_a(1 − βQ^{a+1})`. -/
lemma zf_poch_succ (a : ℕ) : ((zf_β; zf_q)_(a + 1) : 𝒫) = (1 - zf_β) * (zf_q * zf_β; zf_q)_a := by
  rw [qPochhammer_succ, mul_comm zf_β]

lemma zf_poch_succ' (a : ℕ) : ((zf_q * zf_β; zf_q)_(a + 1) : 𝒫) =
    (zf_q * zf_β; zf_q)_a * (1 - zf_β * zf_q ^ (a + 1)) := by
  rw [qPochhammer_succ']; ring

lemma zf_e_succ (a : ℕ) :
    (zf_e (a + 1) : 𝒫) = zf_sg (zf_e (a + 1)) - zf_β * zf_sg (zf_e a : 𝒫) := by
  simp only [zf_e, map_mul, zf_sg_iq, zf_sg_poch]
  rw [zf_poch_succ, zf_poch_succ', ← zf_iq_succ a]
  ring

/-- The five-term identity, `k + 1`. -/
lemma zf_five (κ k : ℕ) : (zf_Ak κ (k + 1) : 𝒫) =
    zf_sg (zf_Ak κ (k + 1)) + zf_β ^ 2 * zf_sg (zf_Ak κ k)
    - zf_β * (1 - zf_q ^ κ) * zf_sg (zf_Ak (κ - 1) (k + 1)) - zf_β * zf_sg (zf_Ak (κ + 1) k) := by
  simp only [zf_Ak, map_mul, map_pow, map_neg, zf_sg_iq, zf_sg_poch, zf_sg_q, zf_sg_β]
  have hc : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  have hi := zf_iq_succ (K := K) k
  rcases κ with _ | κ
  · simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero, zero_add]
    rw [hc, show 0 + 1 + k = k + 1 by ring, zf_poch_succ, zf_poch_succ', ← hi]
    ring
  · rw [show κ + 1 - 1 = κ by omega, hc, show κ + 1 + (k + 1) = (κ + 1 + k) + 1 by ring,
      show κ + (k + 1) = κ + 1 + k by ring, show κ + 1 + 1 + k = (κ + 1 + k) + 1 by ring,
      zf_poch_succ, zf_poch_succ', ← hi]
    ring

/-- The five-term identity, `k = 0`. -/
lemma zf_five0 (κ : ℕ) : (zf_Ak κ 0 : 𝒫) = zf_sg (zf_Ak κ 0) -
    zf_β * (1 - zf_q ^ κ) * zf_sg (zf_Ak (κ - 1) 0) := by
  simp only [zf_Ak, map_mul, zf_sg_iq, zf_sg_poch, pow_zero, one_mul, add_zero,
    Nat.choose_zero_succ]
  rcases κ with _ | κ
  · simp
  · rw [show κ + 1 - 1 = κ by omega, zf_poch_succ, zf_poch_succ']
    ring

/-! ## The left side -/

/-- `ζ = z + z⁻¹`. -/
noncomputable def zf_ζ : 𝒫 := Polynomial.C (z 1 + z (-1))

/-- `zⁿ` in `P`. -/
noncomputable def zf_z (n : ℤ) : 𝒫 := Polynomial.C (z n)

lemma zf_z_add (m n : ℤ) : (zf_z (m + n) : 𝒫) = zf_z m * zf_z n := by
  rw [zf_z, zf_z, zf_z, z_add, map_mul]

lemma zf_sg_z (n : ℤ) : zf_sg (zf_z n : 𝒫) = zf_z n := zf_sg_C _

/-- `Σ_a (β)_a (tz)ᵃ/(Q)_a`. -/
noncomputable def zf_u (s : ℤ) : PowerSeries 𝒫 := PowerSeries.mk fun a ↦ zf_e a * zf_z (s * a)

lemma zf_coeff_one_sub (c : 𝒫) (g : PowerSeries 𝒫) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C c * PowerSeries.X) * g) =
      PowerSeries.coeff (n + 1) g - c * PowerSeries.coeff n g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

lemma zf_coeff_one_sub0 (c : 𝒫) (g : PowerSeries 𝒫) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C c * PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    mul_zero, sub_zero]

lemma zf_u_rec (s : ℤ) : (zf_u s : PowerSeries 𝒫) =
    (1 - PowerSeries.C (zf_β * zf_z s) * PowerSeries.X) * PowerSeries.map zf_sg (zf_u s) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | a
  · rw [zf_coeff_one_sub0, PowerSeries.coeff_map]
    simp [zf_u, zf_e, zf_iq_zero, zf_sg_z]
  · rw [zf_coeff_one_sub, PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp only [zf_u, PowerSeries.coeff_mk, map_mul, zf_sg_z]
    rw [show s * ((a + 1 : ℕ) : ℤ) = s + s * a by push_cast; ring, zf_z_add]
    linear_combination zf_z s * zf_z (s * a) * zf_e_succ (K := K) a

/-- The left side `L = u(tz)u(t/z)`. -/
noncomputable def zf_L : PowerSeries 𝒫 := zf_u 1 * zf_u (-1)

/-- `1 − βζt + β²t²`. -/
noncomputable def zf_op : PowerSeries 𝒫 :=
  1 - PowerSeries.C (zf_β * zf_ζ) * PowerSeries.X + PowerSeries.C (zf_β ^ 2) * PowerSeries.X ^ 2

lemma zf_L_rec : (zf_L : PowerSeries 𝒫) = zf_op * PowerSeries.map zf_sg zf_L := by
  have e : (1 - PowerSeries.C (zf_β * zf_z 1) * PowerSeries.X) *
      (1 - PowerSeries.C (zf_β * zf_z (-1)) * PowerSeries.X) = (zf_op : PowerSeries 𝒫) := by
    have hz : (zf_z 1 : 𝒫) * zf_z (-1) = 1 := by
      rw [← zf_z_add]; simp [zf_z, z_zero]
    have hzC : PowerSeries.C (zf_z 1 : 𝒫) * PowerSeries.C (zf_z (-1)) = 1 := by
      rw [← map_mul, hz, map_one]
    have hζ : (zf_ζ : 𝒫) = zf_z 1 + zf_z (-1) := map_add _ _ _
    rw [zf_op, hζ]
    simp only [map_mul, map_add, map_pow]
    linear_combination (PowerSeries.C zf_β) ^ 2 * PowerSeries.X ^ 2 * hzC
  rw [zf_L, map_mul, ← mul_assoc, ← e]
  conv_lhs => rw [zf_u_rec 1, zf_u_rec (-1)]
  ring

/-! ## The right side -/

/-- `h_κ = H_κ/(Q)_κ`. -/
noncomputable def zf_h (κ : ℕ) : 𝒫 := zf_iq κ * Polynomial.C (H κ)

/-- `h_{κ−1}`, `0` for `κ = 0`. -/
noncomputable def zf_hm : ℕ → 𝒫
  | 0 => 0
  | κ + 1 => zf_h κ

lemma zf_sg_h (κ : ℕ) : zf_sg (zf_h κ : 𝒫) = zf_h κ := by
  rw [zf_h, map_mul, zf_sg_iq, zf_sg_C]

lemma zf_h_rec (κ : ℕ) : zf_ζ * zf_h κ = (1 - zf_q ^ (κ + 1)) * zf_h (κ + 1) + (zf_hm κ : 𝒫) := by
  rcases κ with _ | n
  · have h1 := zf_iq_succ (K := K) 0
    simp only [zero_add, pow_one, zf_iq_zero] at h1
    simp only [zf_hm, zf_h, H_zero, H_one, zf_iq_zero, zf_ζ, map_one, zero_add, pow_one, add_zero]
    linear_combination (-Polynomial.C (z 1 + z (-1) : ZR K)) * h1
  · have hr := congrArg Polynomial.C (H_rec (K := K) n)
    have h1 := zf_iq_succ (K := K) (n + 1)
    have h2 := zf_iq_succ (K := K) n
    have e : Polynomial.C (ι (1 - (PowerSeries.X : K⟦X⟧) ^ (2 * (n + 1)))) =
        1 - (zf_q : 𝒫) ^ (n + 1) := by
      rw [zf_q_pow, map_sub, map_sub, map_one, map_one]
    simp only [map_mul, map_add, e] at hr
    simp only [zf_hm, zf_h, zf_ζ, map_add]
    linear_combination zf_iq (n + 1) * hr - Polynomial.C (H (n + 2)) * h1 +
      Polynomial.C (H n) * h2

/-- The coefficient of `t^N` in `c_κ`: `A(κ, k)` if `N = κ + 2k`. -/
noncomputable def zf_cc (κ N : ℕ) : 𝒫 :=
  if κ ≤ N ∧ (N - κ) % 2 = 0 then zf_Ak κ ((N - κ) / 2) else 0

lemma zf_cc_gt {κ N : ℕ} (h : N < κ) : (zf_cc κ N : 𝒫) = 0 := by
  have : ¬ (κ ≤ N ∧ (N - κ) % 2 = 0) := fun h' ↦ by omega
  simp only [zf_cc, this, ite_false]

lemma zf_cc_eq (κ k : ℕ) : (zf_cc κ (κ + 2 * k) : 𝒫) = zf_Ak κ k := by
  have : κ ≤ κ + 2 * k ∧ (κ + 2 * k - κ) % 2 = 0 := ⟨by omega, by omega⟩
  simp only [zf_cc, this, and_self, ite_true]
  congr 1; omega

lemma zf_cc_odd {κ N : ℕ} (h : (N - κ) % 2 = 1) : (zf_cc κ N : 𝒫) = 0 := by
  have : ¬ (κ ≤ N ∧ (N - κ) % 2 = 0) := fun h' ↦ by omega
  simp only [zf_cc, this, ite_false]

lemma zf_cc2 (κ N : ℕ) : (zf_cc κ (N + 2) : 𝒫) = zf_sg (zf_cc κ (N + 2)) +
    zf_β ^ 2 * zf_sg (zf_cc κ N) - zf_β * (1 - zf_q ^ κ) * zf_sg (zf_cc (κ - 1) (N + 1)) -
    zf_β * zf_sg (zf_cc (κ + 1) (N + 1)) := by
  by_cases hk : κ ≤ N + 2 ∧ (N + 2 - κ) % 2 = 0
  · obtain ⟨k, hk'⟩ : ∃ k, N + 2 = κ + 2 * k := ⟨(N + 2 - κ) / 2, by omega⟩
    rcases k with _ | k
    · obtain rfl : κ = N + 2 := by omega
      have c1 : (zf_cc (N + 2) (N + 2) : 𝒫) = zf_Ak (N + 2) 0 := by
        simpa using zf_cc_eq (K := K) (N + 2) 0
      have c2 : (zf_cc (N + 2 - 1) (N + 1) : 𝒫) = zf_Ak (N + 1) 0 := by
        rw [show N + 2 - 1 = N + 1 by omega]; simpa using zf_cc_eq (K := K) (N + 1) 0
      rw [zf_cc_gt (by omega : N < N + 2), zf_cc_gt (by omega : N + 1 < N + 2 + 1), c1, c2]
      have := zf_five0 (K := K) (N + 2)
      rw [show N + 2 - 1 = N + 1 by omega] at this
      simpa using this
    · have c1 : (zf_cc κ (N + 2) : 𝒫) = zf_Ak κ (k + 1) := by rw [hk', zf_cc_eq]
      have c2 : (zf_cc κ N : 𝒫) = zf_Ak κ k := by
        rw [show N = κ + 2 * k by omega, zf_cc_eq]
      have c4 : (zf_cc (κ + 1) (N + 1) : 𝒫) = zf_Ak (κ + 1) k := by
        rw [show N + 1 = (κ + 1) + 2 * k by omega, zf_cc_eq]
      rw [c1, c2, c4]
      rcases κ with _ | κ
      · have := zf_five (K := K) 0 k
        simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero] at this ⊢
        exact this
      · have c3 : (zf_cc (κ + 1 - 1) (N + 1) : 𝒫) = zf_Ak κ (k + 1) := by
          rw [show κ + 1 - 1 = κ by omega, show N + 1 = κ + 2 * (k + 1) by omega, zf_cc_eq]
        rw [c3]
        have := zf_five (K := K) (κ + 1) k
        rw [show κ + 1 - 1 = κ by omega] at this
        exact this
  · have h1 : (zf_cc κ (N + 2) : 𝒫) = 0 := by
      simp only [zf_cc, hk, ite_false]
    have h2 : (zf_cc κ N : 𝒫) = 0 := by
      have : ¬ (κ ≤ N ∧ (N - κ) % 2 = 0) := fun h' ↦ hk ⟨by omega, by omega⟩
      simp only [zf_cc, this, ite_false]
    have h4 : (zf_cc (κ + 1) (N + 1) : 𝒫) = 0 := by
      have : ¬ (κ + 1 ≤ N + 1 ∧ (N + 1 - (κ + 1)) % 2 = 0) := fun h' ↦ hk ⟨by omega, by omega⟩
      simp only [zf_cc, this, ite_false]
    rw [h1, h2, h4]
    rcases κ with _ | κ
    · simp
    · have h3 : (zf_cc κ (N + 1) : 𝒫) = 0 := by
        have : ¬ (κ ≤ N + 1 ∧ (N + 1 - κ) % 2 = 0) := fun h' ↦ hk ⟨by omega, by omega⟩
        simp only [zf_cc, this, ite_false]
      rw [show κ + 1 - 1 = κ by omega, h3]
      simp

/-- The coefficient of `t^N` on the right side. -/
noncomputable def zf_RN (N : ℕ) : 𝒫 := ∑ κ ∈ range (N + 1), zf_h κ * zf_cc κ N

/-- The right side `R = Σ_κ h_κ c_κ`. -/
noncomputable def zf_R : PowerSeries 𝒫 := PowerSeries.mk zf_RN

lemma zf_sum_ext (F : ℕ → 𝒫) {m M : ℕ} (hM : m ≤ M) (hF : ∀ κ, m ≤ κ → F κ = 0) :
    ∑ κ ∈ range M, F κ = ∑ κ ∈ range m, F κ := by
  refine (sum_subset (range_subset_range.2 hM) fun κ _ h ↦ hF κ ?_).symm
  simpa using h

lemma zf_coeff_op (g : PowerSeries 𝒫) (N : ℕ) :
    PowerSeries.coeff (N + 2) (zf_op * g) = PowerSeries.coeff (N + 2) g -
      zf_β * zf_ζ * PowerSeries.coeff (N + 1) g + zf_β ^ 2 * PowerSeries.coeff N g := by
  rw [zf_op, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    show (PowerSeries.X : PowerSeries 𝒫) ^ 2 * g = PowerSeries.X * (PowerSeries.X * g) by ring,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

lemma zf_R_rec2 (N : ℕ) : (zf_RN (N + 2) : 𝒫) = zf_sg (zf_RN (N + 2)) -
    zf_β * zf_ζ * zf_sg (zf_RN (N + 1)) + zf_β ^ 2 * zf_sg (zf_RN N) := by
  simp only [zf_RN, map_sum, map_mul, zf_sg_h]
  rw [sum_congr rfl fun κ _ ↦ by rw [zf_cc2 κ N]]
  -- the pieces
  have S1 : ∑ κ ∈ range (N + 2 + 1), (zf_h κ : 𝒫) * zf_sg (zf_cc κ N) =
      ∑ κ ∈ range (N + 1), zf_h κ * zf_sg (zf_cc κ N) :=
    zf_sum_ext _ (by omega) fun κ hκ ↦ by rw [zf_cc_gt (by omega), map_zero, mul_zero]
  have S2 : ∑ κ ∈ range (N + 2 + 1),
      (zf_h κ : 𝒫) * ((1 - zf_q ^ κ) * zf_sg (zf_cc (κ - 1) (N + 1))) =
      ∑ κ ∈ range (N + 1 + 1), (1 - zf_q ^ (κ + 1)) * zf_h (κ + 1) * zf_sg (zf_cc κ (N + 1)) := by
    rw [sum_range_succ' _ (N + 2)]
    simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    exact sum_congr rfl fun κ _ ↦ by ring
  have S3 : ∑ κ ∈ range (N + 1 + 1), (zf_hm κ : 𝒫) * zf_sg (zf_cc κ (N + 1)) =
      ∑ κ ∈ range (N + 2 + 1), zf_h κ * zf_sg (zf_cc (κ + 1) (N + 1)) := by
    rw [sum_range_succ' _ (N + 1)]
    simp only [zf_hm, zero_mul, add_zero]
    exact (zf_sum_ext _ (by omega) fun κ hκ ↦ by
      rw [zf_cc_gt (by omega), map_zero, mul_zero]).symm
  have S4 : (zf_ζ : 𝒫) * ∑ κ ∈ range (N + 1 + 1), zf_h κ * zf_sg (zf_cc κ (N + 1)) =
      ∑ κ ∈ range (N + 1 + 1), (1 - zf_q ^ (κ + 1)) * zf_h (κ + 1) * zf_sg (zf_cc κ (N + 1)) +
      ∑ κ ∈ range (N + 1 + 1), zf_hm κ * zf_sg (zf_cc κ (N + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun κ _ ↦ by rw [← mul_assoc, zf_h_rec]; ring
  have E : ∑ κ ∈ range (N + 2 + 1), (zf_h κ : 𝒫) * (zf_sg (zf_cc κ (N + 2)) +
      zf_β ^ 2 * zf_sg (zf_cc κ N) - zf_β * (1 - zf_q ^ κ) * zf_sg (zf_cc (κ - 1) (N + 1)) -
      zf_β * zf_sg (zf_cc (κ + 1) (N + 1))) =
      ∑ κ ∈ range (N + 2 + 1), zf_h κ * zf_sg (zf_cc κ (N + 2)) +
      zf_β ^ 2 * ∑ κ ∈ range (N + 2 + 1), zf_h κ * zf_sg (zf_cc κ N) -
      zf_β * ∑ κ ∈ range (N + 2 + 1), zf_h κ * ((1 - zf_q ^ κ) * zf_sg (zf_cc (κ - 1) (N + 1))) -
      zf_β * ∑ κ ∈ range (N + 2 + 1), zf_h κ * zf_sg (zf_cc (κ + 1) (N + 1)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun κ _ ↦ by ring
  rw [E, S1, S2, ← S3]
  linear_combination zf_β * S4

lemma zf_coeff_op0 (g : PowerSeries 𝒫) :
    PowerSeries.coeff 0 (zf_op * g) = PowerSeries.coeff 0 g := by
  rw [zf_op, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    show (PowerSeries.X : PowerSeries 𝒫) ^ 2 * g = PowerSeries.X * (PowerSeries.X * g) by ring,
    PowerSeries.coeff_zero_X_mul]
  ring

lemma zf_coeff_op1 (g : PowerSeries 𝒫) :
    PowerSeries.coeff 1 (zf_op * g) = PowerSeries.coeff 1 g -
      zf_β * zf_ζ * PowerSeries.coeff 0 g := by
  rw [zf_op, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    show (PowerSeries.X : PowerSeries 𝒫) ^ 2 * g = PowerSeries.X * (PowerSeries.X * g) by ring,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  ring

lemma zf_h0 : (zf_h 0 : 𝒫) = 1 := by simp [zf_h, zf_iq_zero, H_zero]

lemma zf_RN0 : (zf_RN 0 : 𝒫) = 1 := by
  have := zf_cc_eq (K := K) 0 0
  simp only [mul_zero, add_zero] at this
  simp [zf_RN, this, zf_h0, zf_Ak, zf_iq_zero]

lemma zf_RN1 : (zf_RN 1 : 𝒫) = zf_h 1 * (1 - zf_β) := by
  have h1 := zf_cc_eq (K := K) 1 0
  simp only [mul_zero, add_zero] at h1
  rw [zf_RN, sum_range_succ, sum_range_one, zf_cc_odd (by norm_num), h1]
  simp [zf_Ak, zf_iq_zero, qPochhammer_succ, qPochhammer_zero]

lemma zf_R_rec : (zf_R : PowerSeries 𝒫) = zf_op * PowerSeries.map zf_sg zf_R := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | N
  · rw [zf_coeff_op0, PowerSeries.coeff_map]
    simp only [zf_R, PowerSeries.coeff_mk, zf_RN0, map_one]
  · rw [zf_coeff_op1, PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp only [zf_R, PowerSeries.coeff_mk, zero_add, zf_RN0, zf_RN1, map_one, map_mul, map_sub,
      zf_sg_h, zf_sg_β]
    have e := zf_h_rec (K := K) 0
    simp only [zf_h0, zero_add, pow_one, zf_hm, add_zero, mul_one] at e
    linear_combination zf_β * e
  · rw [show N + 1 + 1 = N + 2 by ring, zf_coeff_op, PowerSeries.coeff_map,
      PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp only [zf_R, PowerSeries.coeff_mk]
    exact zf_R_rec2 N

/-! ## Uniqueness -/

lemma zf_isUnit (m : ℕ) (hm : m ≠ 0) : IsUnit (1 - (zf_q : 𝒫).coeff 0 ^ m) := by
  have e : (zf_q : 𝒫).coeff 0 ^ m = ι ((PowerSeries.X : K⟦X⟧) ^ (2 * m)) := by
    rw [← Polynomial.coeff_C_zero (a := ι ((PowerSeries.X : K⟦X⟧) ^ (2 * m))), ← zf_q_pow,
      zf_q, ← Polynomial.C_pow, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero]
  rw [e, ← map_one ι, ← map_sub]
  refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
  simp [hm]

lemma zf_fix (p : 𝒫) (h : zf_sg p = p) (h0 : p.coeff 0 = 0) : p = 0 := by
  suffices hc : ∀ m, p.coeff m = 0 by
    rw [← Polynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro m; simp [Polynomial.mem_support_iff, hc m]
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact h0
  have e := congrArg (fun r : 𝒫 ↦ r.coeff m) h
  simp only [zf_sg, Polynomial.coe_compRingHom_apply, zf_q, Polynomial.comp_C_mul_X_coeff] at e
  have hu := zf_isUnit (K := K) m hm.ne'
  simp only [zf_q, Polynomial.coeff_C_zero] at hu
  have : p.coeff m * (1 - Q ^ m) = 0 := by linear_combination -e
  simpa using (hu.mul_left_eq_zero).1 this

/-! ## The constant terms -/

lemma zf_cβ : Polynomial.constantCoeff (zf_β : 𝒫) = 0 := by
  simp [zf_β, Polynomial.constantCoeff_apply]

lemma zf_cpoch (a : ℕ) : Polynomial.constantCoeff ((zf_β; zf_q)_a : 𝒫) = 1 := by
  rw [map_qPochhammer, zf_cβ]; simp [qPochhammer]

lemma zf_cc0 (κ N : ℕ) : (zf_cc κ N : 𝒫).coeff 0 = if κ = N then 1 else 0 := by
  by_cases hk : κ ≤ N ∧ (N - κ) % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, N = κ + 2 * k := ⟨(N - κ) / 2, by omega⟩
    rw [zf_cc_eq, ← Polynomial.constantCoeff_apply]
    rcases k with _ | k
    · simp only [zf_Ak, map_mul, zf_cpoch, pow_zero, add_zero, zf_iq_zero, mul_one, map_one]
      simp
    · have : κ ≠ κ + 2 * (k + 1) := by omega
      simp only [zf_Ak, map_mul, map_pow, map_neg, zf_cβ, neg_zero, zero_pow (Nat.succ_ne_zero k),
        zero_mul, this, ite_false]
  · have : κ ≠ N := fun h ↦ hk ⟨h.le, by omega⟩
    simp only [zf_cc, hk, ite_false, this, Polynomial.coeff_zero]

lemma zf_RN_coeff0 (N : ℕ) : (zf_RN N : 𝒫).coeff 0 = ι (Pinv N) * H N := by
  rw [zf_RN, ← Polynomial.constantCoeff_apply, map_sum]
  simp only [map_mul, Polynomial.constantCoeff_apply, zf_cc0, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range (N + 1)) N]
  simp only [self_mem_range_succ, ite_true]
  simp [zf_h, zf_iq]

lemma zf_LN_coeff0 (N : ℕ) : (PowerSeries.coeff N zf_L : 𝒫).coeff 0 = ι (Pinv N) * H N := by
  rw [zf_L, PowerSeries.coeff_mul, ← Polynomial.constantCoeff_apply, map_sum,
    ← Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ Polynomial.constantCoeff
      (PowerSeries.coeff b (zf_u 1) * PowerSeries.coeff a (zf_u (-1))))]
  simp only [zf_u, PowerSeries.coeff_mk, map_mul, H, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ N := by simpa [Nat.lt_succ_iff] using hi
  simp only [zf_e, zf_iq, zf_z, map_mul, zf_cpoch, mul_one]
  simp only [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
  have e := congrArg ι (Pinv_mul_Pinv (K := K) N i hi)
  rw [map_mul, map_mul] at e
  rw [show (N : ℤ) - 2 * (i : ℤ) = 1 * ((N - i : ℕ) : ℤ) + -1 * (i : ℤ) by
      push_cast [hi]; ring, z_add]
  linear_combination z (1 * ((N - i : ℕ) : ℤ)) * z (-1 * (i : ℤ)) * e

/-! ## The identity -/

lemma zf_L_eq_R : (zf_L : PowerSeries 𝒫) = zf_R := by
  set D : PowerSeries 𝒫 := zf_L - zf_R with hD
  have hrec : D = zf_op * PowerSeries.map zf_sg D := by
    rw [hD, map_sub, mul_sub, ← zf_L_rec, ← zf_R_rec]
  have h0 : ∀ N, (PowerSeries.coeff N D).coeff 0 = 0 := fun N ↦ by
    rw [hD, map_sub, Polynomial.coeff_sub, zf_LN_coeff0, zf_R, PowerSeries.coeff_mk,
      zf_RN_coeff0, sub_self]
  have key : ∀ N, PowerSeries.coeff N D = 0 ∧ PowerSeries.coeff (N + 1) D = 0 := by
    intro N
    induction N with
    | zero =>
      have a : PowerSeries.coeff 0 D = 0 := by
        refine zf_fix _ ?_ (h0 0)
        conv_rhs => rw [hrec, zf_coeff_op0, PowerSeries.coeff_map]
      refine ⟨a, zf_fix _ ?_ (h0 1)⟩
      conv_rhs => rw [hrec, zf_coeff_op1, PowerSeries.coeff_map, PowerSeries.coeff_map, a,
        map_zero, mul_zero, sub_zero]
    | succ n ih =>
      refine ⟨ih.2, zf_fix _ ?_ (h0 (n + 2))⟩
      conv_rhs => rw [hrec, zf_coeff_op, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_map, ih.1, ih.2, map_zero, mul_zero, mul_zero, sub_zero, add_zero]
  exact sub_eq_zero.1 (PowerSeries.ext fun N ↦ by rw [(key N).1, map_zero])

lemma zf_cc_sum (κ N : ℕ) :
    ∑ k ∈ range (N + 1), (if κ + 2 * k = N then (zf_Ak κ k : 𝒫) else 0) =
    (zf_cc κ N : 𝒫) := by
  by_cases hk : κ ≤ N ∧ (N - κ) % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, N = κ + 2 * k := ⟨(N - κ) / 2, by omega⟩
    rw [zf_cc_eq, sum_eq_single k]
    · simp
    · intro b _ hb; simp only [show κ + 2 * b ≠ κ + 2 * k by omega, ite_false]
    · intro hk'; simp at hk'; omega
  · rw [show (zf_cc κ N : 𝒫) = 0 by simp only [zf_cc, hk, ite_false]]
    exact sum_eq_zero fun k _ ↦ by simp only [show κ + 2 * k ≠ N by omega, ite_false]

/-- **Lemma P226** (v205), for formal `β` and `t`. In `P = K[z, z⁻¹][[s]][β]` (`Q = s²`,
`zf_β = β`, `zf_q = Q`, `zf_z n = zⁿ`), as power series in `t` over `P`:
`(Σ_a (β)_a zᵃtᵃ/(Q)_a)·(Σ_b (β)_b z⁻ᵇtᵇ/(Q)_b)`
`= Σ_N t^N Σ_{κ + 2k = N} (H_κ/(Q)_κ)·(−β)ᵏ Q^{k(k−1)/2} (β)_{κ+k}/(Q)_k`.

Scope: the left side of v205, `(βtz)∞(βt/z)∞/((tz)∞(t/z)∞)`, is written as the product of the two
`q`-binomial series `(βx)∞/(x)∞ = Σ_a (β)_a xᵃ/(Q)_a` at `x = tz` and `x = t/z`; the right side
is v205's, its `t^N` coefficient collected. `K` is any field (v205: `ℚ`); `H_κ` is `H κ`.
[formalises: v205 Lemma P226 (left side as its two q-binomial series)] -/
theorem lemmaP226_formal :
    (PowerSeries.mk fun a ↦ (zf_iq a * (zf_β; zf_q)_a * zf_z a : 𝒫)) *
      (PowerSeries.mk fun b ↦ zf_iq b * (zf_β; zf_q)_b * zf_z (-b)) =
    PowerSeries.mk fun N ↦ ∑ κ ∈ range (N + 1), ∑ k ∈ range (N + 1),
      if κ + 2 * k = N then zf_iq κ * Polynomial.C (H κ) *
        ((-zf_β) ^ k * zf_q ^ (k.choose 2) * (zf_β; zf_q)_(κ + k) * zf_iq k) else 0 := by
  have := zf_L_eq_R (K := K)
  simp only [zf_L, zf_u, zf_e, one_mul, neg_one_mul] at this
  rw [this, zf_R]
  congr 1; funext N
  rw [zf_RN]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [← zf_cc_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [zf_h, zf_Ak]

end MockTheta.ZS
