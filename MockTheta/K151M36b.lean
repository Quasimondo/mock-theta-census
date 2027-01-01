module

public import MockTheta.K151M36
public import MockTheta.K158Cor31
import Mathlib.Tactic

/-!
# Observation M36 (b) of v151: `k = 3`, the coefficients are Ising characters

`(Q)∞·ξ^{(1,ρ)}_d` for every `d`, from the values at `d = 0, …, 3` (Corollary 31 of v158, through
Theorem 152) and the quasi-periodicity `ξ_{d+4} = Q^{d+2}ξ_d` (Observation M36 (a)).
-/

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `χ_{1,1} = ((−s; Q)∞ + (s; Q)∞)/2`, the Ising character of `h = 0` in `s = Q^{1/2}`. -/
noncomputable def kf_χ11 : K⟦X⟧ := C (2⁻¹ : K) * (km_Am + km_Ap)

/-- `χ_{1,3} = ((−s; Q)∞ − (s; Q)∞)/(2s)`, the Ising character of `h = 1/2`, normalised to
begin with `1` (the shift of the coefficients of `((−s; Q)∞ − (s; Q)∞)/2` by one). -/
noncomputable def kf_χ13 : K⟦X⟧ := mk fun n ↦ coeff (n + 1) (C (2⁻¹ : K) * (km_Am - km_Ap))

/-- `χ_{1,2} = (−Q; Q)∞`, the Ising character of `h = 1/16`, normalised to begin with `1`. -/
noncomputable def kf_χ12 : K⟦X⟧ := km_Cq

lemma kf_X_χ13 (h2 : (2 : K) ≠ 0) : X * kf_χ13 (K := K) = C (2⁻¹ : K) * (km_Am - km_Ap) := by
  have e := (km_xi_k3_3 (K := K) h2).1
  have hC := two_mul_C_inv (K := K) h2
  have hf : C (2⁻¹ : K) * (km_Am - km_Ap) = X * ((km_Pinf : K⟦X⟧) * km_ξ 3 3 0) := by
    rw [← e]; linear_combination (X * km_Pinf * km_ξ (K := K) 3 3 0) * hC
  ext n
  rcases n with _ | n
  · rw [hf]; simp
  · rw [coeff_succ_X_mul, kf_χ13, coeff_mk]

/-- Quasi-periodicity in steps of `4`, in `K((s))`. -/
lemma kf_per (h2 : (2 : K) ≠ 0) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 3) (d₀ : ℤ) (e : ℤ → ℤ)
    (c : K⸨X⸩) (h0 : km_Lp (km_Pinf * km_ξ 3 ρ d₀) = (sL : K⸨X⸩) ^ e 0 * c)
    (he : ∀ n, e (n + 1) = e n + 2 * (4 * n + d₀ + 2)) (n : ℤ) :
    km_Lp (km_Pinf * km_ξ 3 ρ (4 * n + d₀)) = (sL : K⸨X⸩) ^ e n * c := by
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have hM : ∀ m : ℤ, km_Lp (km_Pinf * km_ξ (K := K) 3 ρ (4 * (m + 1) + d₀)) =
      (sL : K⸨X⸩) ^ (2 * (4 * m + d₀ + 2)) * km_Lp (km_Pinf * km_ξ 3 ρ (4 * m + d₀)) := by
    intro m
    have h := observationM36_a (K := K) h2 3 ρ hρ1 (by exact_mod_cast hρ) (4 * m + d₀)
    rw [show 4 * m + d₀ + 2 * (((3 : ℕ) : ℤ) - 1) = 4 * (m + 1) + d₀ by push_cast; ring,
      show 4 * m + d₀ + ((3 : ℕ) : ℤ) - 1 = 4 * m + d₀ + 2 by push_cast; ring] at h
    rw [map_mul, map_mul, h, ← zpow_natCast, ← zpow_mul]
    · ring_nf
  induction n using Int.induction_on with
  | zero => simpa using h0
  | succ i ih => rw [hM, ih, he, zpow_add₀ hs]; ring
  | pred i ih =>
    have h := hM (-(i : ℤ) - 1)
    have hei := he (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring] at hei
    rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih, hei, zpow_add₀ hs] at h
    have hz : (sL : K⸨X⸩) ^ (2 * (4 * (-(i : ℤ) - 1) + d₀ + 2)) ≠ 0 := zpow_ne_zero _ hs
    refine mul_left_cancel₀ hz ?_
    rw [← h]; ring

lemma kf_Lp_X2 (f : K⟦X⟧) : km_Lp (X ^ 2 * f) = (sL : K⸨X⸩) ^ (2 : ℤ) * km_Lp f := by
  rw [map_mul, map_pow, zpow_ofNat]; rfl

lemma kf_base (h2 : (2 : K) ≠ 0) :
    (km_Pinf : K⟦X⟧) * km_ξ 3 1 0 = kf_χ11 ∧ (km_Pinf : K⟦X⟧) * km_ξ 3 1 2 = X ^ 2 * kf_χ13 ∧
    (km_Pinf : K⟦X⟧) * km_ξ 3 2 1 = kf_χ12 ∧ (km_Pinf : K⟦X⟧) * km_ξ 3 2 3 = X ^ 2 * kf_χ12 ∧
    (km_Pinf : K⟦X⟧) * km_ξ 3 3 0 = kf_χ13 ∧ (km_Pinf : K⟦X⟧) * km_ξ 3 3 2 = kf_χ11 := by
  obtain ⟨e10, e12⟩ := km_xi_k3_1 (K := K) h2
  obtain ⟨e21, e23⟩ := km_xi_k3_2 (K := K) h2
  obtain ⟨e30, e32⟩ := km_xi_k3_3 (K := K) h2
  have hC := two_mul_C_inv (K := K) h2
  have hχ := kf_X_χ13 (K := K) h2
  refine ⟨?_, ?_, e21, ?_, ?_, ?_⟩
  · rw [kf_χ11]; linear_combination C (2⁻¹ : K) * e10 - km_Pinf * km_ξ (K := K) 3 1 0 * hC
  · linear_combination C (2⁻¹ : K) * e12 - X * hχ - km_Pinf * km_ξ (K := K) 3 1 2 * hC
  · rw [e23, kf_χ12, ← e21]; ring
  · refine mul_left_cancel₀ km_X_ne ?_
    linear_combination C (2⁻¹ : K) * e30 - hχ - X * km_Pinf * km_ξ (K := K) 3 3 0 * hC
  · rw [kf_χ11]; linear_combination C (2⁻¹ : K) * e32 - km_Pinf * km_ξ (K := K) 3 3 2 * hC

/-- **Observation M36 (b)** (v151): for `k = 3`, `(Q)∞·ξ^{(1,ρ)}_d` is a power of `Q` times an
Ising character of `M(3, 4)` normalised to begin with `1`:
`ρ = 1`: `Q^{d²/8}χ_{1,1}` (`d ≡ 0 mod 4`), `Q^{(d²+4)/8}χ_{1,3}` (`d ≡ 2`);
`ρ = 2`: `Q^{(d²−1)/8}χ_{1,2}` (`d` odd); `ρ = 3`: `Q^{d²/8}χ_{1,3}` (`d ≡ 0`),
`Q^{(d²−4)/8}χ_{1,1}` (`d ≡ 2`); the other `ξ_d` vanish.

Scope: in `K((s))` (`km_Lp`), `K` a field with `2 ≠ 0`, `Q = s²`, every integer `d`, written
`d = 4n + d₀` with the exponents of `s` as polynomials in `n` (`d²/4 = 4n²` at `d = 4n`,
`(d² + 4)/4 = 4n² + 4n + 2` at `d = 4n + 2`, `(d² − 1)/4 = 4n² + 2n`, resp. `4n² + 6n + 2`, at
`d = 4n + 1`, `4n + 3`, `(d² − 4)/4 = 4n² + 4n` at `d = 4n + 2`); `ξ_d` is `km_ξ 3 ρ d`; the
characters are given by the classical product formulas `χ_{1,1} = ((−s; Q)∞ + (s; Q)∞)/2`,
`χ_{1,3} = ((−s; Q)∞ − (s; Q)∞)/(2s)`, `χ_{1,2} = (−Q; Q)∞` (`kf_χ11`, `kf_χ13`, `kf_χ12`; that
these are the characters of `M(3, 4)` is classical and not formalised). From Corollary 31 of v158
(`d = 0, …, 3`) and Observation M36 (a).

[formalises: v151 Observation M36 (b)] -/
theorem observationM36_b (h2 : (2 : K) ≠ 0) :
    (∀ n : ℤ, km_Lp (km_Pinf * km_ξ (K := K) 3 1 (4 * n)) = sL ^ (4 * n ^ 2) * km_Lp kf_χ11 ∧
      km_Lp (km_Pinf * km_ξ (K := K) 3 1 (4 * n + 2)) =
        sL ^ (4 * n ^ 2 + 4 * n + 2) * km_Lp kf_χ13 ∧
      km_Lp (km_Pinf * km_ξ (K := K) 3 2 (4 * n + 1)) = sL ^ (4 * n ^ 2 + 2 * n) * km_Lp kf_χ12 ∧
      km_Lp (km_Pinf * km_ξ (K := K) 3 2 (4 * n + 3)) =
        sL ^ (4 * n ^ 2 + 6 * n + 2) * km_Lp kf_χ12 ∧
      km_Lp (km_Pinf * km_ξ (K := K) 3 3 (4 * n)) = sL ^ (4 * n ^ 2) * km_Lp kf_χ13 ∧
      km_Lp (km_Pinf * km_ξ (K := K) 3 3 (4 * n + 2)) = sL ^ (4 * n ^ 2 + 4 * n) * km_Lp kf_χ11) ∧
    ∀ d : ℤ, (d % 2 = 1 → km_ξ (K := K) 3 1 d = 0 ∧ km_ξ (K := K) 3 3 d = 0) ∧
      (d % 2 = 0 → km_ξ (K := K) 3 2 d = 0) := by
  obtain ⟨b10, b12, b21, b23, b30, b32⟩ := kf_base (K := K) h2
  refine ⟨fun n ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun d ↦ ⟨fun hd ↦ ⟨?_, ?_⟩, fun hd ↦ ?_⟩⟩
  · simpa using kf_per h2 1 le_rfl (by norm_num) 0 (fun n ↦ 4 * n ^ 2) _
      (by simp [b10]) (fun n ↦ by ring) n
  · exact kf_per h2 1 le_rfl (by norm_num) 2 (fun n ↦ 4 * n ^ 2 + 4 * n + 2) _
      (by rw [b12, kf_Lp_X2]; norm_num) (fun n ↦ by ring) n
  · exact kf_per h2 2 (by norm_num) (by norm_num) 1 (fun n ↦ 4 * n ^ 2 + 2 * n) _
      (by simp [b21]) (fun n ↦ by ring) n
  · exact kf_per h2 2 (by norm_num) (by norm_num) 3 (fun n ↦ 4 * n ^ 2 + 6 * n + 2) _
      (by rw [b23, kf_Lp_X2]; norm_num) (fun n ↦ by ring) n
  · simpa using kf_per h2 3 (by norm_num) le_rfl 0 (fun n ↦ 4 * n ^ 2) _
      (by simp [b30]) (fun n ↦ by ring) n
  · exact kf_per h2 3 (by norm_num) le_rfl 2 (fun n ↦ 4 * n ^ 2 + 4 * n) _
      (by simp [b32]) (fun n ↦ by ring) n
  · exact km_xi_par h2 le_rfl (by norm_num) d (by omega)
  · exact km_xi_par h2 (by norm_num) (by norm_num) d (by omega)
  · exact km_xi_par h2 (by norm_num) (by norm_num) d (by omega)

/-- **Observation M36** (v151), (a) and (b): `observationM36_a` for every `k`, `ρ`, `d`, and
`observationM36_b`.

Scope: as the two parts: in `K[z, z⁻¹][[s]]` and `K((s))`, `K` a field with `2 ≠ 0`, `Q = s²`.

[formalises: v151 Observation M36] -/
theorem observationM36 (h2 : (2 : K) ≠ 0) :
    (∀ (k : ℕ) (ρ : ℤ), 1 ≤ ρ → ρ ≤ k → ∀ d : ℤ,
      km_Lp (km_ξ (K := K) k ρ (d + 2 * ((k : ℤ) - 1))) =
        ((sL : K⸨X⸩) ^ 2) ^ (d + k - 1) * km_Lp (km_ξ k ρ d)) ∧
    type_of% (observationM36_b (K := K) h2) :=
  ⟨fun k ρ h1 h d ↦ observationM36_a h2 k ρ h1 h d, observationM36_b h2⟩

end MockTheta.KM
