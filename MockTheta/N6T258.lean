module

public import MockTheta.N6T258a
public import MockTheta.T4237
public import MockTheta.Theorem242
import Mathlib.Tactic

/-!
# v241 Theorem 258: `S′_{m−1}(1; ζ) ≠ 0` for all odd `5 ∣ m`, and the growth of `F(ζ; ζe^{−t})`

(a) The valuations `v_𝔭(S′_{m−1}(1; ζ)) = v_𝔭(T′_m(1; ζ)) = 2·5^{a−1} − 1` at the primes above
`5` are `n6_t258_val` (`N6T258a.lean`). Here they are transferred to the complex numbers: if
`S′_{m−1}(1; e(h/m))` vanished, so would the value of the same integer polynomial at the
primitive root `ζ_m` of `ℚ(ζ_m)` (both are roots of `Φ_m`). The simple roots `x = 1`, `x = ζ⁻¹` of
`T_m(x; ζ)` follow from `T_m(x; ζ) = x S_{m−1}(xζ; ζ)` (Lemma P309 (a) of v234).

(b) With the radial asymptotic of Theorem 249 of v237 as a hypothesis, `S′_{m−1}(1; ζ) ≠ 0` makes
the main term `c t^{1/2} e^{π²/(60m²t)}`, `c > 0`, dominate the error `O(t e^{π²/(60m²t)})`, so
`|F(ζ; ζe^{−t})| → ∞` as `t → 0⁺`.
-/

@[expose] public section

open Polynomial NumberField Complex Filter Topology

noncomputable section

namespace MockTheta.N6

open MockTheta.T3 MockTheta.Z2 MockTheta.T4 MockTheta.V231

/-! ## Derivatives over `ℂ` -/

lemma n6_t258_dS {ζ : ℂ} {m : ℕ} (hm : 1 ≤ m) :
    deriv (fun x ↦ zf_S ζ x (m - 1)) 1 = t3_dP ζ 1 0 1 m := by
  have : (fun x ↦ zf_S ζ x (m - 1)) = fun y ↦ zf_P ζ y 0 1 m := by
    funext y; rw [zf_S, Nat.sub_add_cancel hm]
  rw [this]
  exact (t3_hasDerivAt ζ 1 0 1 m).deriv

lemma n6_t258_dT {ζ : ℂ} {m : ℕ} (y : ℂ) :
    deriv (fun x ↦ zf_T ζ x m) y = t3_dP ζ y 1 0 (m + 1) :=
  (t3_hasDerivAt ζ y 1 0 (m + 1)).deriv

/-! ## Transfer of non-vanishing from `ℚ(ζ_m)` to `ℂ` -/

/-- `S′_{m−1}(1; ζ) ≠ 0` and `T′_m(1; ζ) ≠ 0` at every primitive `m`-th root of unity `ζ ∈ ℂ`,
`m = 5^a r`, `a ≥ 1`, `r` odd, `5 ∤ r`. -/
lemma n6_t258_ne_zero {m a r : ℕ} (hm : m = 5 ^ a * r) (ha : 1 ≤ a) (hr : Odd r)
    (h5 : ¬ 5 ∣ r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    t3_dP ζ 1 0 1 m ≠ 0 ∧ t3_dP ζ 1 1 0 (m + 1) ≠ 0 := by
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by positivity) hr.pos
  have : NeZero m := ⟨hm0.ne'⟩
  let K := CyclotomicField m ℚ
  have : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension m ℚ
  have hK := IsCyclotomicExtension.zeta_spec m ℚ K
  have hζK := hK.toInteger_isPrimitiveRoot
  have : (Ideal.span {((5 : ℕ) : ℤ)}).IsMaximal := by
    have hpr : (Ideal.span {((5 : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).2 (Int.prime_iff_natAbs_prime.2 (by norm_num))
    exact hpr.isMaximal (by simp)
  obtain ⟨P, hPm, hPl⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {((5 : ℕ) : ℤ)})
  have hP5 : (5 : 𝓞 K) ∈ P := by
    have h1 : ((5 : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [← (Ideal.liesOver_iff P _).1 hPl]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  obtain ⟨-, -, hS, hT⟩ := n6_t258_val hm ha hr h5 hζK P hP5
  have hroot : (cyclotomic m (𝓞 K)).IsRoot hK.toInteger := hζK.isRoot_cyclotomic hm0
  refine ⟨fun h ↦ hS ?_, fun h ↦ hT ?_⟩
  · have := QSeries.Cyclotomic.aeval_eq_zero_of_cyclotomic hζ hm0
      (p := t3_dP X 1 0 1 m) (by simpa [t3_aeval_dP] using h) hroot
    simpa [t3_aeval_dP] using this
  · have := QSeries.Cyclotomic.aeval_eq_zero_of_cyclotomic hζ hm0
      (p := t3_dP X 1 1 0 (m + 1)) (by simpa [t3_aeval_dP] using h) hroot
    simpa [t3_aeval_dP] using this

/-- `m = 5^a r` with `a ≥ 1`, `r` odd, `5 ∤ r`, for odd `m` with `5 ∣ m`. -/
lemma n6_t258_decomp {m : ℕ} (hodd : Odd m) (h5m : 5 ∣ m) :
    ∃ a r : ℕ, m = 5 ^ a * r ∧ 1 ≤ a ∧ Odd r ∧ ¬ 5 ∣ r := by
  have hm0 : m ≠ 0 := hodd.pos.ne'
  refine ⟨m.factorization 5, m / 5 ^ m.factorization 5,
    (Nat.ordProj_mul_ordCompl_eq_self m 5).symm,
    Nat.Prime.factorization_pos_of_dvd (by norm_num) hm0 h5m, ?_,
    Nat.not_dvd_ordCompl (by norm_num) hm0⟩
  exact hodd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m 5))

/-- The complex part of (a): non-vanishing and the two simple roots of `T_m(x; ζ)`. -/
lemma n6_t258_complex {m : ℕ} (hodd : Odd m) (h5m : 5 ∣ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 ∧
    zf_T ζ 1 m = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
    deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1 := by
  obtain ⟨a, r, hm, ha, hr, h5⟩ := n6_t258_decomp hodd h5m
  have hm1 : 1 ≤ m := hodd.pos
  obtain ⟨hS, hT⟩ := n6_t258_ne_zero hm ha hr h5 hζ
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hodd.pos.ne'
  obtain ⟨-, g2, g3⟩ := t3_ids_five hodd (by omega) ζ
  rw [(hζ.isRoot_cyclotomic hodd.pos).eq_zero, zero_dvd_iff] at g2 g3
  rw [t3_P_eq_zf] at g2 g3
  have hTx : ∀ x, zf_T ζ x m = x * zf_S ζ (x * ζ) (m - 1) := by
    intro x
    have := (zf_T_succ ζ x (m - 1)).1
    rwa [Nat.sub_add_cancel hm1] at this
  have hS1 : zf_S ζ 1 (m - 1) = 0 := by rw [zf_S, Nat.sub_add_cancel hm1]; exact g3
  refine ⟨by rw [n6_t258_dS hm1]; exact hS, by rw [n6_t258_dT]; exact hT, g2, ?_, ?_⟩
  · rw [hTx, inv_mul_cancel₀ hζ0, hS1, mul_zero]
  · have hfun : (fun x ↦ zf_T ζ x m) = fun x ↦ x * zf_S ζ (x * ζ) (m - 1) := funext hTx
    have hSd : ∀ y, HasDerivAt (fun y ↦ zf_S ζ y (m - 1)) (t3_dP ζ y 0 1 m) y := by
      intro y
      have : (fun x ↦ zf_S ζ x (m - 1)) = fun y ↦ zf_P ζ y 0 1 m := by
        funext y; rw [zf_S, Nat.sub_add_cancel hm1]
      rw [this]
      exact t3_hasDerivAt ζ y 0 1 m
    have hc := (hSd (ζ⁻¹ * ζ)).comp ζ⁻¹ (hasDerivAt_mul_const ζ)
    have hd : HasDerivAt (fun x ↦ x * zf_S ζ (x * ζ) (m - 1))
        (1 * zf_S ζ (ζ⁻¹ * ζ) (m - 1) + ζ⁻¹ * (t3_dP ζ (ζ⁻¹ * ζ) 0 1 m * ζ)) ζ⁻¹ :=
      (hasDerivAt_id' ζ⁻¹).mul hc
    rw [hfun, hd.deriv, inv_mul_cancel₀ hζ0, hS1, n6_t258_dS hm1]
    field_simp
    exact zero_add _

/-! ## Growth -/

/-- If `|F(t) − √t κ e^{A/t}| ≤ C t e^{A/t}` on `(0, t₀]` with `κ, A > 0`, then `F(t) → ∞` as
`t → 0⁺`. -/
lemma n6_t258_tendsto {F : ℝ → ℝ} {κ A C t₀ : ℝ} (hκ : 0 < κ) (hA : 0 < A) (ht₀ : 0 < t₀)
    (hF : ∀ t, 0 < t → t ≤ t₀ →
      |F t - √t * κ * Real.exp (A * t⁻¹)| ≤ C * (t * Real.exp (A * t⁻¹))) :
    Tendsto F (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (A * t⁻¹) / t⁻¹ ^ (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_exp_mul_div_rpow_atTop (1 / 2) A hA).comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun t : ℝ ↦ κ - C * √t) (𝓝[>] 0) (𝓝 κ) := by
    have : Tendsto (fun t : ℝ ↦ κ - C * √t) (𝓝 0) (𝓝 (κ - C * √0)) :=
      ((continuous_const.sub (continuous_const.mul Real.continuous_sqrt)).tendsto 0)
    rw [Real.sqrt_zero, mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_atTop_mono' _ ?_ (h1.atTop_mul_pos hκ h2)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have hb := (abs_le.1 (hF t ht.1 ht.2.le)).1
  have hs := Real.mul_self_sqrt ht.1.le
  rw [Real.inv_rpow ht.1.le, ← Real.sqrt_eq_rpow, div_inv_eq_mul]
  linear_combination hb - (C * Real.exp (A * t⁻¹)) * hs

/-- The radial asymptotic of v237 Theorem 249 (second display) at `ζ`, order `m`:
`|F(ζ; ζe^{−t})| = (πt/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)| e^{π²/(60m²t)} + O(t e^{π²/(60m²t)})`
as `t → 0⁺`, i.e. the difference is at most `C t e^{π²/(60m²t)}` for `0 < t ≤ t₀`. -/
def n6_t258_asym (m : ℕ) (ζ : ℂ) : Prop :=
  ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    |‖Fz ζ (ζ * cexp (-(t : ℂ)))‖ - √(Real.pi * t / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) *
        ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ * Real.exp (Real.pi ^ 2 / (60 * m ^ 2 * t))| ≤
      C * (t * Real.exp (Real.pi ^ 2 / (60 * m ^ 2 * t)))

/-- The asymptotic with a non-zero main coefficient forces `|F(ζ; ζe^{−t})| → ∞`. -/
lemma n6_t258_unbounded {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hS : deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0)
    (h : n6_t258_asym m ζ) :
    Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop := by
  obtain ⟨C, t₀, ht₀, hb⟩ := h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine n6_t258_tendsto (κ := √(Real.pi / (5 * m)) * t4_φ ^ ((m : ℝ)⁻¹) *
    ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖) (A := Real.pi ^ 2 / (60 * m ^ 2)) (C := C)
    (by have := t4_φ_pos; positivity) (by positivity) ht₀ fun t ht ht1 ↦ ?_
  have e1 : Real.pi ^ 2 / (60 * m ^ 2 * t) = Real.pi ^ 2 / (60 * m ^ 2) * t⁻¹ := by
    rw [← div_eq_mul_inv, div_div]
  have e2 : √(Real.pi * t / (5 * m)) = √(Real.pi / (5 * m)) * √t := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have := hb t ht ht1
  rw [e1, e2] at this
  convert this using 3; ring

/-! ## Theorem 258 -/

/-- The complex part of (a) at `ζ = e(h/m)`. -/
lemma n6_t258_a_complex :
    ∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
      ζ = cexp (2 * Real.pi * I * (h / m)) →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 ∧
      zf_T ζ 1 m = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
      deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1 := by
  intro m h ζ hodd h5m hcop hζd
  exact n6_t258_complex hodd h5m
    (hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop)

/-- **Theorem 258 (a)** (v241). Let `m = 5^a r`, `a ≥ 1`, `r` odd, `5 ∤ r`.
(1) For every number field `K = ℚ(ζ_m)` (`IsCyclotomicExtension {m} ℚ K`), every primitive
`m`-th root of unity `ζ ∈ 𝓞 K = ℤ[ζ_m]` and every prime ideal `𝔭 ∋ 5` of `𝓞 K`:
`v_𝔭(S′_{m−1}(1; ζ)) = v_𝔭(T′_m(1; ζ)) = 2·5^{a−1} − 1`; in particular both are non-zero.
(2) For `ζ = e(h/m) ∈ ℂ`, `gcd(h, m) = 1`, `m` odd with `5 ∣ m`: `S′_{m−1}(1; ζ) ≠ 0`,
`T′_m(1; ζ) ≠ 0`, `T_m(1; ζ) = T_m(ζ⁻¹; ζ) = 0` and `T′_m(ζ⁻¹; ζ) = S′_{m−1}(1; ζ)`, so `x = 1` and
`x = ζ⁻¹` are simple roots of `T_m(x; ζ)`.

Scope: `S_k(x; q)`, `T_k(x; q)` are `t3_P q x 0 1 (k + 1)`, `t3_P q x 1 0 (k + 1)` (any commutative
ring) and `zf_S`, `zf_T` over `ℂ`; `′` is `∂ₓ` (`t3_dP`, the formal derivative, resp. `deriv`).
`v_𝔭(y)` is `emultiplicity 𝔭 (y)` of `𝔭` in the principal ideal `(y)`. The paper's ring
`ℤ[ζ_m]` with `ζ = e(h/m)` is `𝓞 K` for `K = ℚ(e(h/m))`; the statement is made for every
cyclotomic field `K` of level `m` and every primitive root in it, which covers all `h` at once,
and the complex non-vanishing (2) is deduced from (1) (an integer polynomial vanishing at one
primitive `m`-th root vanishes at all). In (2) the decomposition `m = 5^a r` is derived from `m`
odd, `5 ∣ m`. The ramification index `4·5^{a−1}` of `5` in `ℚ(ζ_m)` is Mathlib's
`IsCyclotomicExtension.Rat.ramificationIdx_eq`; the paper's isomorphism
`ℤ[ζ_m]/(5) ≅ R_r[π]/(π^{4·5^{a−1}})` is not used: Lemma P325 (c) (`lemmaP325_c`, over
`R = 𝓞 K/(5)`) is evaluated at `π = ω − 1` and lifted to `𝓞 K`, `π^{4·5^{a−1}} ∣ 5` comes from
`5 = Φ_{5^a}(1)`, and `S_{r−1}(1; z) T_r(1; z) = 1` from Lemma P309 (d), P310 of v234. `T_m(x; ζ)
= x S_{m−1}(xζ; ζ)` is Lemma P309 (a) (`zf_T_succ`), `S_{m−1}(1; ζ) = T_m(1; ζ) = 0` is
Corollary 99 (c) of v234 (`t3_ids_five`). Lemma P316 of v237 is not needed for (a).

[formalises: v241 Theorem 258 (a)] -/
theorem n6_t258_a :
    (∀ {K : Type*} [Field K] [NumberField K] {m a r : ℕ} [IsCyclotomicExtension {m} ℚ K],
      m = 5 ^ a * r → 1 ≤ a → Odd r → ¬ 5 ∣ r → ∀ {ζ : 𝓞 K}, IsPrimitiveRoot ζ m →
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime], (5 : 𝓞 K) ∈ P →
        emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
        emultiplicity P (Ideal.span {t3_dP ζ 1 1 0 (m + 1)}) =
          ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
        t3_dP ζ 1 0 1 m ≠ 0 ∧ t3_dP ζ 1 1 0 (m + 1) ≠ 0) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
      ζ = cexp (2 * Real.pi * I * (h / m)) →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 ∧
      zf_T ζ 1 m = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
      deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1) :=
  ⟨fun hm ha hr h5 _ hζ P _ hP5 ↦ n6_t258_val hm ha hr h5 hζ P hP5, n6_t258_a_complex⟩

/-- **Theorem 258 (b)** (v241), given Theorem 249 of v237. For odd `m` with `5 ∣ m`,
`gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`, `ζ = e(h/m)`: if the radial asymptotic of Theorem 249 holds,
`|F(ζ; ζe^{−t})| = (πt/(5m))^{1/2} φ^{1/m} |S′_{m−1}(1; ζ)| e^{π²/(60m²t)} + O(t e^{π²/(60m²t)})`
(`n6_t258_asym m ζ`), then `S′_{m−1}(1; ζ) ≠ 0`, the asymptotic holds, and
`|F(ζ; ζe^{−t})| → ∞` as `t → 0⁺` (so `F(ζ; ζe^{−t})` is unbounded).

Scope: Theorem 249 of v237 is not formalised; its second display (the modulus form, the one used
here) at this `(m, h)` is the hypothesis `n6_t258_asym m ζ`, with `O(·)` read as: there are
`C`, `t₀ > 0` with the bound for `0 < t ≤ t₀`. `F(z; q)` is `V231.Fz`, `φ^{1/m}` the real power
`t4_φ ^ (1/m)`, `S′_{m−1}(1; ζ)` is `deriv (fun x ↦ zf_S ζ x (m − 1)) 1` as in `lemmaP316`. The
non-vanishing is (a) (`n6_t258_a`); "unbounded" is proved in the stronger form
`|F(ζ; ζe^{−t})| → ∞`. The hypothesis `h ≡ ±1 (mod 5)` is only needed for Theorem 249 itself.

[formalises: v241 Theorem 258 (b, given Theorem 249)] -/
theorem n6_t258_b {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5m : 5 ∣ m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * Real.pi * I * (h / m))) (_hh : h % 5 = 1 ∨ h % 5 = 4)
    (h249 : n6_t258_asym m ζ) :
    deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ n6_t258_asym m ζ ∧
      Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop := by
  have hS := (n6_t258_a_complex hodd h5m hcop hζd).1
  exact ⟨hS, h249, n6_t258_unbounded hodd.pos hS h249⟩

/-- **Theorem 258** (v241), (a) and (b) given Theorem 249 of v237: the statements of `n6_t258_a`
and `n6_t258_b`.

Scope: as in `n6_t258_a` and `n6_t258_b`; (a) is unconditional, (b) assumes the radial
asymptotic of Theorem 249 of v237 (not formalised) at the given `(m, h)` (`n6_t258_asym`).

[formalises: v241 Theorem 258 (a and b, given Theorem 249)] -/
theorem n6_t258 :
    (∀ {K : Type*} [Field K] [NumberField K] {m a r : ℕ} [IsCyclotomicExtension {m} ℚ K],
      m = 5 ^ a * r → 1 ≤ a → Odd r → ¬ 5 ∣ r → ∀ {ζ : 𝓞 K}, IsPrimitiveRoot ζ m →
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime], (5 : 𝓞 K) ∈ P →
        emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
        emultiplicity P (Ideal.span {t3_dP ζ 1 1 0 (m + 1)}) =
          ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
        t3_dP ζ 1 0 1 m ≠ 0 ∧ t3_dP ζ 1 1 0 (m + 1) ≠ 0) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
      ζ = cexp (2 * Real.pi * I * (h / m)) →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ deriv (fun x ↦ zf_T ζ x m) 1 ≠ 0 ∧
      zf_T ζ 1 m = 0 ∧ zf_T ζ ζ⁻¹ m = 0 ∧
      deriv (fun x ↦ zf_T ζ x m) ζ⁻¹ = deriv (fun x ↦ zf_S ζ x (m - 1)) 1) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m →
      ζ = cexp (2 * Real.pi * I * (h / m)) → (h % 5 = 1 ∨ h % 5 = 4) → n6_t258_asym m ζ →
      deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0 ∧ n6_t258_asym m ζ ∧
        Tendsto (fun t : ℝ ↦ ‖Fz ζ (ζ * cexp (-(t : ℂ)))‖) (𝓝[>] 0) atTop) :=
  ⟨fun hm ha hr h5 _ hζ P _ hP5 ↦ n6_t258_val hm ha hr h5 hζ P hP5, n6_t258_a_complex,
    fun hodd h5m hcop hζd hh h249 ↦
    n6_t258_b hodd h5m hcop hζd hh h249⟩

end MockTheta.N6
