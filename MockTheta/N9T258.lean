module

public import MockTheta.N9T249
public import MockTheta.N9T248
import Mathlib.Tactic

/-!
# v241 Theorem 258 (b) with Theorem 249 of v237 proved

`n6_t258_b` (`N6T258.lean`) takes the radial asymptotic of Theorem 249 of v237 as a hypothesis.
Here it is supplied by `n9_t249_second`, which needs only that `ψ₀` is bounded on the radius at
`ζ` (Theorem 244 of v233, `n9_t249_psi0_bdd`).
-/

@[expose] public section

open Polynomial NumberField Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N9

open MockTheta.T3 MockTheta.Z2 MockTheta.T4 MockTheta.V231 MockTheta.N6

/-- A radial limit of `ψ₀` at `ζ` gives the boundedness `n9_t249_psi0_bdd ζ`. -/
lemma n9_t249_psi0_bdd_of_tendsto {ζ L : ℂ}
    (hL : Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 L)) :
    n9_t249_psi0_bdd ζ := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
        (Real.continuous_exp.comp continuous_neg).tendsto 0
      rw [neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have h2 := (hL.comp h1).norm
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖n6_c101_psi0 ((Real.exp (-t) : ℝ) * ζ)‖ < ‖L‖ + 1 :=
    h2.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨t₁, ht₁, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  refine ⟨‖L‖ + 1, t₁ / 2, half_pos ht₁, fun t ht htt ↦ ?_⟩
  have h5 : ‖n6_c101_psi0 ((Real.exp (-t) : ℝ) * ζ)‖ < ‖L‖ + 1 :=
    h4 ⟨ht, by have : (0 : ℝ) < t₁ := ht₁; linarith⟩
  have e : ζ * cexp (-(t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) * ζ := by push_cast; ring
  rw [e]; exact h5.le

/-- The boundedness of `ψ₀` at `5 ∣ m`, `h ≡ ±1 (mod 5)` from the decay of `2ψ₀ + f₀` of Lemma
P315 (c) of v236 (through Theorem 248 (a), `n9_t248_a`). -/
lemma n9_t249_psi0_bdd_of_decay {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m)
    {ζ : ℂ} (hζ : ζ = cexp (2 * π * I * (h / m))) (h1 : h % 5 = 1 ∨ h % 5 = 4)
    (hP0 : n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi0 q + n6_c101_f0 q)) :
    n9_t249_psi0_bdd ζ :=
  n9_t249_psi0_bdd_of_tendsto
    ((n9_t248_a hm hm5 hh hζ (fun h2 ↦ by omega) (fun _ ↦ hP0)).2 h1).1

/-- **Theorem 258 (b)** (v241), given Theorem 244 of v233. For odd `m` with `5 ∣ m`,
`gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`, `ζ = e(h/m)`, if `ψ₀` is bounded on the radius at `ζ`:
`S′_{m−1}(1; ζ) ≠ 0`,
`|F(ζ; ζe^{−t})| = (πt/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)| e^{π²/(60m²t)} + O(t e^{π²/(60m²t)})`
as `t → 0⁺` (`n6_t258_asym m ζ`), and `|F(ζ; ζe^{−t})| → ∞` (so `F(ζ; ζe^{−t})` is unbounded).

Scope: Theorem 249 of v237 is now proved (`n9_t249`, `n9_t249_second`); its only unformalised
input, Theorem 244 of v233 (boundedness of `ψ₀` at these roots, from Theorems 16, 17 of v24;
also a consequence of Bajpai–Kimport–Liang–Ma–Ricci, arXiv:2202.12141), is the hypothesis
`n9_t249_psi0_bdd ζ`: `|ψ₀(ζe^{−t})| ≤ C` for small `t > 0`, `ψ₀ = n6_c101_psi0`. `O(·)` is read
as: there are `C`, `t₀ > 0` with the bound for `0 < t ≤ t₀`. `F(z; q)` is `V231.Fz`, `φ^{1/m}` the
real power `t4_φ ^ (1/m)`, `S′_{m−1}(1; ζ)` is `deriv (fun x ↦ zf_S ζ x (m − 1)) 1`. The
non-vanishing is (a) (`n6_t258_a`); "unbounded" is proved in the stronger form
`|F(ζ; ζe^{−t})| → ∞`.

[formalises: v241 Theorem 258 (b, given Theorem 244)] -/
theorem n9_t258_b {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5m : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (hh : h % 5 = 1 ∨ h % 5 = 4)
    (hψ : n9_t249_psi0_bdd ζ) :
    deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ n6_t258_asym m ζ ∧
      Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop :=
  n6_t258_b hodd h5m hcop hζd hh
    (n9_t249_second hodd hcop hζd (Nat.mod_eq_zero_of_dvd h5m) hh hψ)

/-- **Theorem 258** (v241), (a) and (b) given Theorem 244 of v233: the statements of `n6_t258_a`
and `n9_t258_b`.

Scope: as in `n6_t258_a` and `n9_t258_b`; (a) is unconditional, (b) assumes that `ψ₀` is bounded
on the radius at `ζ` (`n9_t249_psi0_bdd ζ`, Theorem 244 of v233, not formalised), which is the
only unformalised input of Theorem 249 of v237 (`n9_t249`).

[formalises: v241 Theorem 258 (a and b, given Theorem 244)] -/
theorem n9_t258 :
    (∀ {K : Type*} [Field K] [NumberField K] {m a r : ℕ} [IsCyclotomicExtension {m} ℚ K],
      m = 5 ^ a * r → 1 ≤ a → Odd r → ¬ 5 ∣ r → ∀ {ζ : 𝓞 K}, IsPrimitiveRoot ζ m →
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime], (5 : 𝓞 K) ∈ P →
        emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
        emultiplicity P (Ideal.span {t3_dP ζ 1 1 0 (m + 1)}) =
          ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
        t3_dP ζ 1 0 1 m ≠ 0 ∧ t3_dP ζ 1 1 0 (m + 1) ≠ 0) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
      ζ = cexp (2 * π * I * (h / m)) →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 ∧
      zf_T ζ 1 m = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
      deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
      ζ = cexp (2 * π * I * (h / m)) → (h % 5 = 1 ∨ h % 5 = 4) → n9_t249_psi0_bdd ζ →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ n6_t258_asym m ζ ∧
        Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop) :=
  ⟨fun hm ha hr h5 _ hζ P _ hP5 ↦ n6_t258_val hm ha hr h5 hζ P hP5, n6_t258_a_complex,
    fun hodd h5m hcop hζd hh hψ ↦ n9_t258_b hodd h5m hcop hζd hh hψ⟩

end MockTheta.N9
