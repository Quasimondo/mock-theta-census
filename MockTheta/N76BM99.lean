module

public import MockTheta.N6T258
import Mathlib.Tactic

/-!
# v237 Observation M99 (a): `S′_{m−1}(1; ζ) ≠ 0`

The numerical observation (odd `5 ∣ m ≤ 85`, `h ≡ ±1 (mod 5)`) follows from Theorem 258 (a) of
v241 (`N6.n6_t258_a`), which holds for every odd `5 ∣ m`: `S′_{m−1}(1; ζ) ≠ 0`, and the valuation at
every prime `𝔭 ∋ 5` of `ℤ[ζ_m]` is `2·5^{a−1} − 1`, that is `1` for `5 ‖ m` and `9` for `25 ‖ m`.
The value `2 sin(π/5)` at `h/m = 1/5, 4/5` is Lemma P316 (d) of v237 (`T4.lemmaP316`).
-/

@[expose] public section

open NumberField Complex

noncomputable section

namespace MockTheta.N76

open MockTheta.N6 MockTheta.T3 MockTheta.Z2 MockTheta.T4

/-- **Observation M99 (a)** of v237: for every odd `m` with `5 ∣ m`, `gcd(h, m) = 1`,
`h ≡ ±1 (mod 5)`, `ζ = e(h/m)`: `S′_{m−1}(1; ζ) ≠ 0`; at `h/m = 1/5, 4/5` its modulus is
`2 sin(π/5)`; and in `ℤ[ζ_m]` (`𝓞 K`, `K = ℚ(ζ_m)`) the `𝔭`-adic valuation of `S′_{m−1}(1; ζ)` at
every prime `𝔭 ∋ 5` is `1` when `m = 5r`, `5 ∤ r`, and `9` when `m = 25r`, `5 ∤ r` (`r` odd).

Scope: the observation is numerical, for `m ≤ 85`; here the non-vanishing and the valuations
hold for every odd `m` (Theorem 258 (a) of v241). Not formalised: that `2 sin(π/5)` is the
smallest modulus among the 136 fractions. `S′_{m−1}(1; ζ)` is `deriv (fun x ↦ zf_S ζ x (m − 1)) 1`
over `ℂ` and the formal derivative `t3_dP ζ 1 0 1 m` in `𝓞 K` (as in `N6.n6_t258_a`); the
valuation "in `𝔽₅[z]/(Φ_m)`" is `emultiplicity 𝔭 (S′)` at the primes `𝔭` above `5`.

[formalises: v237 Observation M99 (a, except the minimality of the modulus at 1/5)] -/
theorem n76_m99_a :
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m → ζ = cexp (2 * Real.pi * I * (h / m)) →
      (h % 5 = 1 ∨ h % 5 = 4) → deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0) ∧
    (∀ {h : ℕ} {ζ : ℂ}, h.Coprime 5 → ζ = cexp (2 * Real.pi * I * (h / (5 : ℕ))) →
      (h % 5 = 1 ∨ h % 5 = 4) →
      ‖deriv (fun x ↦ zf_S ζ x (5 - 1)) 1‖ = 2 * Real.sin (Real.pi / 5)) ∧
    (∀ {K : Type*} [Field K] [NumberField K] {m r : ℕ} [IsCyclotomicExtension {m} ℚ K],
      Odd r → ¬ 5 ∣ r → ∀ {ζ : 𝓞 K}, IsPrimitiveRoot ζ m →
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime], (5 : 𝓞 K) ∈ P →
        (m = 5 * r → emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = 1) ∧
        (m = 25 * r → emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = 9)) := by
  obtain ⟨hval, hC⟩ := n6_t258_a
  refine ⟨fun hodd h5 hcop hζd _ ↦ (hC hodd h5 hcop hζd).1, fun hcop hζd hh ↦ ?_,
    fun hr h5 _ hζ P _ hP5 ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · obtain ⟨-, -, -, h4⟩ := lemmaP316 (m := 5) ⟨2, rfl⟩ hcop hζd rfl hh
    obtain ⟨-, hd, hn, -⟩ := h4 rfl
    rw [show (5 : ℕ) - 1 = 4 from rfl, hd, hn]
  · have := (hval (a := 1) (by rw [hm]; ring) le_rfl hr h5 hζ P hP5).1
    rw [this]; rfl
  · have := (hval (a := 2) (by rw [hm]; ring) (by norm_num) hr h5 hζ P hP5).1
    rw [this]; rfl

end MockTheta.N76
