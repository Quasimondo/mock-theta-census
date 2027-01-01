module

public import MockTheta.N11Radial
import Mathlib.Tactic

/-!
# v237 Theorem 249 and v241 Theorem 258 without hypotheses

`N9.n9_t249`, `N9.n9_t258_b`, `N9.n9_t258` assume that `ψ₀` is bounded on the radius at
`ζ = e(h/m)`, `5 ∣ m`, `h ≡ ±1 (mod 5)` (Theorem 244 of v233, `N9.n9_t249_psi0_bdd`). This is
`n11_psi0_bdd` (`MockTheta/N11Radial.lean`), a consequence of Lemma P315 (c) of v236
(`n11_p315_c`). Hence `n11_t249`, `n11_t258_b`, `n11_t258`.
-/

@[expose] public section

open Polynomial NumberField Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N11

open MockTheta.T3 MockTheta.Z2 MockTheta.T4 MockTheta.V231 MockTheta.N6 MockTheta.N9

/-- **Theorem 249** (v237). Let `m` be odd with `5 ∣ m`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`,
`ζ = e(h/m)`, `y > 0` with `y^m = 1/φ` (i.e. `y = φ^{−1/m}`). Then:

1. a holomorphic branch `y(z)` near `ζ` with `y(ζ) = y` and `w(z)² + w(z) = z^{−m}`,
   `w = y(z)^m`, exists, and for every such branch, as `t → 0⁺`,
   `F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2} e^{π²/(60m²t)} (𝔤(y)/m²)(z·dA/dz)|_{z=ζ}
   + O(t e^{π²/(60m²t)})`, `β = √5/φ`;
2. `|F(ζ; ζe^{−t})| = (πt/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)| e^{π²/(60m²t)}
   + O(t e^{π²/(60m²t)})`;
3. `|F(ζ; ζe^{−t})|/(t^{1/2} e^{π²/(60m²t)}) → C(h/m) = (π/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)|`,
   and `C(h/m) ≠ 0` if and only if `S′_{m−1}(1; ζ) ≠ 0`; moreover `S_{m−1}(1; ζ) = 0`,
   `T_m(ζ⁻¹; ζ) = 0` and `T′_m(ζ⁻¹; ζ) = S′_{m−1}(1; ζ)`, so the condition says that `x = 1` is
   a simple root of `S_{m−1}(x; ζ)`, or that `x = ζ⁻¹` is a simple root of `T_m(x; ζ)`;
4. for `m = 5`: `S′₄(1; ζ) = ζ⁻¹ − 1`, `|S′₄(1; ζ)| = 2 sin(π/5)`, the constant is
   `(π/25)^{1/2} φ^{1/5}·2 sin(π/5) ∈ (0.4588292975, 0.4588292976)`, and
   `|F(ζ; ζe^{−t})| → ∞`.


Scope: no hypotheses beyond those of the text. Theorem 244 of v233 enters only through the
boundedness of `ψ₀` on the radius at these roots, which is `n11_psi0_bdd` (proved through Lemma
P315 (c) of v236, not through Theorems 16, 17 of v24). The other inputs (Lemmas P300–P302 of
v231, Corollary 99 of v234, Lemma P316) are the formalised `z8_P300b`, `z8_bound_f`,
`corollary99_abcd`, `lemmaP316` and their lemmas. `O(g(t))` is read as: there are `C`, `t₀ > 0`
with `|…| ≤ C g(t)` for `0 < t ≤ t₀`. `F(z; q)` is `V231.Fz`, `A(h/m; z)` is
`z ↦ zf_Wc m ζ z (Y z) 0` for the branch `Y`, `𝔤` is `zf_g`, `φ^{1/m}` the real power, `S_k`,
`T_k` are `zf_S`, `zf_T` and `′` is `deriv` in `x`. "Grows like `C t^{1/2} e^{π²/(60m²t)}` iff
`S′_{m−1}(1; ζ) ≠ 0`" is stated as the limit of the quotient together with
`C(h/m) ≠ 0 ↔ S′_{m−1}(1; ζ) ≠ 0` (by Theorem 258 (a) of v241, `n6_t258_a`,
`S′_{m−1}(1; ζ) ≠ 0` always holds; see `n11_t258_b`). The decimal value at `m = 5` is proved as
the two-sided bound. For the proof see `N9.n9_t249`.

[formalises: v237 Theorem 249] -/
theorem n11_t249 {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5m : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (hh : h % 5 = 1 ∨ h % 5 = 4)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ((∃ Y : ℂ → ℂ, DifferentiableAt ℂ Y ζ ∧ Y ζ = y ∧
        ∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) ∧
      ∀ Y : ℂ → ℂ, DifferentiableAt ℂ Y ζ → Y ζ = y →
        (∀ᶠ z in 𝓝 ζ, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) →
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
          ‖Fz ζ (ζ * cexp (-(t : ℂ))) -
            ((√(2 * π * m ^ 2 * t / (√5 / t4_φ)) *
              Real.exp (π ^ 2 / (60 * m ^ 2 * t)) : ℝ) : ℂ) *
              (zf_g m ζ y / m ^ 2) * (ζ * deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) ζ)‖ ≤
            C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ - √(π * t / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) *
          ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ * Real.exp (π ^ 2 / (60 * m ^ 2 * t))| ≤
        C * (t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
    (Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ /
          (√t * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) (𝓝[>] 0)
        (𝓝 (√(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖)) ∧
      (√(π / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) * ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ ≠ 0 ↔
        deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0) ∧
      zf_S ζ 1 (m - 1) = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
      deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1) ∧
    (m = 5 → deriv (fun x ↦ zf_S ζ x (m - 1)) 1 = ζ⁻¹ - 1 ∧
      ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ = 2 * Real.sin (π / 5) ∧
      ((0.4588292975 : ℝ) < √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) ∧
        √(π / 25) * t4_φ ^ ((5 : ℝ)⁻¹) * (2 * Real.sin (π / 5)) < 0.4588292976) ∧
      Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop) :=
  n9_t249 hodd h5m hcop hζd hh (n11_psi0_bdd hodd h5m hcop hζd hh) hy0 hy

/-- **Theorem 258 (b)** (v241). For odd `m` with `5 ∣ m`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`,
`ζ = e(h/m)`: `S′_{m−1}(1; ζ) ≠ 0`,
`|F(ζ; ζe^{−t})| = (πt/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)| e^{π²/(60m²t)} + O(t e^{π²/(60m²t)})`
as `t → 0⁺` (`n6_t258_asym m ζ`), and `|F(ζ; ζe^{−t})| → ∞` (so `F(ζ; ζe^{−t})` is unbounded).

Scope: no hypotheses beyond those of the text: Theorem 249 of v237 is `n11_t249` and the
boundedness of `ψ₀` at these roots (Theorem 244 of v233) is `n11_psi0_bdd`. `O(·)` is read as:
there are `C`, `t₀ > 0` with the bound for `0 < t ≤ t₀`. `F(z; q)` is `V231.Fz`, `φ^{1/m}` the
real power `t4_φ ^ (1/m)`, `S′_{m−1}(1; ζ)` is `deriv (fun x ↦ zf_S ζ x (m − 1)) 1`. The
non-vanishing is (a) (`n6_t258_a`); "unbounded" is proved in the stronger form
`|F(ζ; ζe^{−t})| → ∞`.

[formalises: v241 Theorem 258 (b)] -/
theorem n11_t258_b {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5m : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (hh : h % 5 = 1 ∨ h % 5 = 4) :
    deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ n6_t258_asym m ζ ∧
      Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop :=
  n9_t258_b hodd h5m hcop hζd hh (n11_psi0_bdd hodd h5m hcop hζd hh)

/-- **Theorem 258** (v241), (a) and (b): the statements of `n6_t258_a` and `n11_t258_b`.

Scope: as in `n6_t258_a` and `n11_t258_b`; no hypotheses beyond those of the text (the
boundedness of `ψ₀`, Theorem 244 of v233, is `n11_psi0_bdd`).

[formalises: v241 Theorem 258] -/
theorem n11_t258 :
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
      ζ = cexp (2 * π * I * (h / m)) → (h % 5 = 1 ∨ h % 5 = 4) →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ n6_t258_asym m ζ ∧
        Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop) :=
  ⟨fun hm ha hr h5 _ hζ P _ hP5 ↦ n6_t258_val hm ha hr h5 hζ P hP5, n6_t258_a_complex,
    fun hodd h5m hcop hζd hh ↦ n11_t258_b hodd h5m hcop hζd hh⟩

end MockTheta.N11
