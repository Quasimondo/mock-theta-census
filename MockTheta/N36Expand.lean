module

public import MockTheta.N36Defs
public import MockTheta.N32Delta
public import MockTheta.N32HolCone
public import MockTheta.N25P332
public import MockTheta.N25C110
public import MockTheta.N35Step
public import QSeries.Modular.QSeriesBounds
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-!
# Expansion of the dissection components `V_s` (valence step of v245 Theorem 265)

`docs/addendum-v245.md` §3. With `W_u(σ) = θ₃(σ)θ₃(2σ)²θ₃(4σ)⁴·Θ̂_u(σ)` and
`V_s = (1/8)·Σ_{j<8} e(−jα_s)·W_u((τ + j)/8)` (`MockTheta.N36.n36_V`, `α_s = (5s + ε)/40`):

* `n36_prod_eq`: `θ₃(q)θ₃(q²)²θ₃(q⁴)⁴θ₄(q) = θ₄(q⁸)⁸` in `ℤ⟦X⟧` (`PowerSeries.expand`), from
  `θ₃θ₄ = θ₄(q²)²` (`n25_fth_mul`); `n36_coeff_sec`: `(A(q⁸)F)[8k + s] = (A·F_s)[k]`;
* `n36_qser_mul`, `n36_qser_pow`, `n36_qser_expand`: `q`-series of products and expansions of
  power series with polynomially bounded coefficients;
* `n36_W_gen`: `W_u(σ) = e(±σ/5)·Σ (θ₄(q⁸)⁸φ₁₀)[n]qⁿ + θ₄(8σ)⁸·H_{w₀}(σ)` from
  `Θ_u = e(±σ/5)·Σ cone5(5n ± 1)qⁿ` (`n32_Th5hol_phi`), `Σ cone5(5n ± 1)qⁿ = θ₄φ₁₀`
  (`n25_a_conv_phi`) and `Θ̂_u − Θ_u = θ₄·H_{w₀}` (`shadowFive_phi`);
* `n36_root_sum`: `(1/8)·Σ_{j<8} e(jN/8) = [8 ∣ N]`; `n36_H5Term_add`: the `H`-terms under real
  translations;
* **`n36_V_expand_phi`, `n36_V_expand_psi`**: for `s < 8`,
  `V_s(τ) = e(α_sτ)·Σ_k (θ₄⁸Φ_s)[k]q^k + θ₄(τ)⁸·Σ_n [40 ∣ 5s + ε + (5n + w₀)²]·H_{w₀}-term(τ/8, n)`
  (`(u, ε, w₀) = (2, 1, 3)`, resp. `(4, −1, 1)` with `Ψ_s`);
* `n36_polyBd_Φ`, `n36_polyBd_Ψ`: the coefficients of `θ₄⁸Φ_s`, `θ₄⁸Ψ_s` (`s < 8`) are
  polynomially bounded (they are coefficients of the indefinite theta product `θ₄(q⁸)⁸φ₁₀`).
-/

@[expose] public section

noncomputable section

open Complex QSeries.Indefinite QSeries.Modular PowerSeries MockTheta.N25 MockTheta.N32
open scoped Real

namespace MockTheta.N36

/-! ### Power series -/

/-- `θ₄(q²) = Σ_k (−1)^k q^{2k²}` is the expansion of `θ₄(q)` by `2`. -/
theorem n36_fth_two_sg : n25_fth 2 n25_fsg = expand 2 two_ne_zero (PowerSeries.mk n25_θ4c) := by
  ext n
  rw [MockTheta.N35.n35_coeff_fth_two, coeff_expand, n25_fθ4]

/-- `θ₃θ₄ = θ₄(q²)²` in `ℤ⟦X⟧`, with `θ₄(q²)` as an expansion. -/
theorem n36_th3_th4 : PowerSeries.mk n25_θ3c * PowerSeries.mk n25_θ4c =
    expand 2 two_ne_zero (PowerSeries.mk n25_θ4c) ^ 2 := by
  have h := n25_fth_mul one_pos
  rw [← n25_fθ3, ← n25_fθ4, show 2 * 1 = 2 by rfl, n36_fth_two_sg] at h
  rw [h, sq]

/-- `θ₃(q)θ₃(q²)²θ₃(q⁴)⁴θ₄(q) = θ₄(q⁸)⁸`. -/
theorem n36_prod_eq : PowerSeries.mk n25_θ3c * expand 2 two_ne_zero (PowerSeries.mk n25_θ3c) ^ 2 *
    expand 4 (by norm_num) (PowerSeries.mk n25_θ3c) ^ 4 * PowerSeries.mk n25_θ4c =
    expand 8 (by norm_num) (n25_hθ4 ^ 8) := by
  set T3 := PowerSeries.mk n25_θ3c
  set T4 := PowerSeries.mk n25_θ4c
  have e4 : ∀ F : ℤ⟦X⟧, expand 4 (by norm_num) F = expand 2 two_ne_zero (expand 2 two_ne_zero F) :=
    fun F ↦ expand_mul 2 two_ne_zero 2 two_ne_zero F
  have e8 : ∀ F : ℤ⟦X⟧,
      expand 8 (by norm_num) F = expand 4 (by norm_num) (expand 2 two_ne_zero F) :=
    fun F ↦ expand_mul 4 (by norm_num) 2 two_ne_zero F
  have h1 := n36_th3_th4
  have h2 : expand 2 two_ne_zero T3 ^ 2 * expand 2 two_ne_zero T4 ^ 2 =
      expand 4 (by norm_num) T4 ^ 4 := by
    rw [← mul_pow, ← map_mul, h1, e4, map_pow, ← pow_mul]
  have h3 : expand 4 (by norm_num) T3 ^ 4 * expand 4 (by norm_num) T4 ^ 4 =
      expand 8 (by norm_num) T4 ^ 8 := by
    rw [← mul_pow, ← map_mul, h1, e8, map_pow, ← pow_mul]
  rw [map_pow, n25_hθ4, ← h3, ← h2]
  linear_combination (expand 2 two_ne_zero T3 ^ 2 * expand 4 (by norm_num) T3 ^ 4) * h1

/-- The `8`-dissection of `A(q⁸)·F`: `(A(q⁸)F)[8k + s] = (A·F_s)[k]`, `F_s = Σ_k F[8k + s]q^k`. -/
theorem n36_coeff_sec (A F : ℤ⟦X⟧) {s : ℕ} (hs : s < 8) (k : ℕ) :
    coeff (8 * k + s) (expand 8 (by norm_num) A * F) =
      coeff k (A * PowerSeries.mk fun k ↦ coeff (8 * k + s) F) := by
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, coeff_mk]
  have hinj : Set.InjOn (fun i ↦ 8 * i) (Finset.range (k + 1) : Set ℕ) :=
    fun a _ b _ h ↦ by simp only at h; omega
  have himg : ∀ i ∈ Finset.range (k + 1), coeff i A * coeff (8 * (k - i) + s) F =
      (fun i ↦ (if 8 ∣ i then coeff (i / 8) A else 0) * coeff (8 * k + s - i) F) (8 * i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [dvd_mul_right, ↓reduceIte]
    rw [show 8 * i / 8 = i by omega, show 8 * k + s - 8 * i = 8 * (k - i) + s by omega]
  rw [Finset.sum_congr rfl himg]
  have him := Finset.sum_image (s := Finset.range (k + 1)) (g := fun i ↦ 8 * i)
    (f := fun i ↦ (if 8 ∣ i then coeff (i / 8) A else 0) * coeff (8 * k + s - i) F) hinj
  rw [← him]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hx hx'
    rw [ite_eq_right, zero_mul]
    intro h
    exact absurd (by omega) (hx' (x / 8) (by omega))

/-! ### `q`-series of power series with polynomially bounded coefficients -/

/-- `n32_PolyBd` is `PolyBdC` of the complex casts. -/
theorem n36_polyBd_iff (a : ℕ → ℤ) : n32_PolyBd a ↔ PolyBdC fun n ↦ ((a n : ℤ) : ℂ) := by
  constructor
  · rintro ⟨K, d, h⟩
    exact ⟨K, d, fun n ↦ by rw [Complex.norm_intCast]; exact h n⟩
  · rintro ⟨K, d, h⟩
    exact ⟨K, d, fun n ↦ by rw [← Complex.norm_intCast]; exact h n⟩

/-- `mk (coeff F) = F`. -/
theorem n36_mk_coeff (F : ℤ⟦X⟧) : PowerSeries.mk (fun n ↦ coeff n F) = F := by
  ext; simp

/-- Polynomial bounds are stable under products. -/
theorem n36_polyBd_mul {F G : ℤ⟦X⟧} (hF : n32_PolyBd fun n ↦ coeff n F)
    (hG : n32_PolyBd fun n ↦ coeff n G) : n32_PolyBd fun n ↦ coeff n (F * G) := by
  rw [n36_polyBd_iff] at hF hG ⊢
  convert polyBdC_conv hF hG using 2 with n
  rw [← n36_mk_coeff F, ← n36_mk_coeff G, n25_fcoeff_mk_mul, n25_conv]
  simp

/-- The `q`-series of a product is the product of the `q`-series. -/
theorem n36_qser_mul {F G : ℤ⟦X⟧} (hF : n32_PolyBd fun n ↦ coeff n F)
    (hG : n32_PolyBd fun n ↦ coeff n G) {σ : ℂ} (hσ : 0 < σ.im) :
    qser (fun n ↦ ((coeff n F : ℤ) : ℂ)) σ * qser (fun n ↦ ((coeff n G : ℤ) : ℂ)) σ =
      qser (fun n ↦ ((coeff n (F * G) : ℤ) : ℂ)) σ := by
  have h := (n32_cauchy hF hG σ hσ).2
  unfold qser
  rw [h]
  congr 1; funext n
  rw [← n25_fcoeff_mk_mul, n36_mk_coeff, n36_mk_coeff]

/-- Powers: polynomial bound and `q`-series. -/
theorem n36_qser_pow {F : ℤ⟦X⟧} (hF : n32_PolyBd fun n ↦ coeff n F) {σ : ℂ} (hσ : 0 < σ.im)
    (k : ℕ) : (n32_PolyBd fun n ↦ coeff n (F ^ (k + 1))) ∧
      qser (fun n ↦ ((coeff n F : ℤ) : ℂ)) σ ^ (k + 1) =
        qser (fun n ↦ ((coeff n (F ^ (k + 1)) : ℤ) : ℂ)) σ := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [pow_succ F (k + 1), pow_succ _ (k + 1), ih.2]
    exact ⟨n36_polyBd_mul ih.1 hF, n36_qser_mul ih.1 hF hσ⟩

/-- Polynomial bounds are stable under expansion. -/
theorem n36_polyBd_expand {F : ℤ⟦X⟧} (hF : n32_PolyBd fun n ↦ coeff n F) (m : ℕ) (hm : m ≠ 0) :
    n32_PolyBd fun n ↦ coeff n (expand m hm F) := by
  obtain ⟨K, d, h⟩ := hF
  have hK : 0 ≤ K := by
    have := h 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
    exact (abs_nonneg _).trans this
  refine ⟨K, d, fun n ↦ ?_⟩
  simp only at h ⊢
  rw [coeff_expand]
  split_ifs
  · refine (h _).trans ?_
    gcongr
    exact_mod_cast Nat.div_le_self n m
  · simp only [Int.cast_zero, abs_zero]; positivity

/-- The `q`-series of an expansion: `Σ F[n] q^{mn}`. -/
theorem n36_qser_expand (F : ℤ⟦X⟧) (m : ℕ) (hm : m ≠ 0) (σ : ℂ) :
    qser (fun n ↦ ((coeff n (expand m hm F) : ℤ) : ℂ)) σ =
      qser (fun n ↦ ((coeff n F : ℤ) : ℂ)) (m * σ) := by
  unfold qser
  have hinj : Function.Injective fun k : ℕ ↦ m * k := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h
  rw [← hinj.tsum_eq]
  · congr 1; funext k
    simp only [coeff_expand_mul]
    congr 2; push_cast; ring
  · intro n hn
    by_contra hc
    apply hn
    have : ¬ m ∣ n := fun ⟨k, hk⟩ ↦ hc ⟨k, hk.symm⟩
    simp [coeff_expand_of_not_dvd m hm F this]

/-- `θ₃(τ)` as a `q`-series. -/
theorem n36_qser_th3 {σ : ℂ} (hσ : 0 < σ.im) :
    th3 σ = qser (fun n ↦ ((coeff n (PowerSeries.mk n25_θ3c) : ℤ) : ℂ)) σ := by
  rw [n32_th3_nat σ hσ, qser]
  simp only [coeff_mk]

/-- `θ₄(τ)` as a `q`-series. -/
theorem n36_qser_th4 {σ : ℂ} (hσ : 0 < σ.im) :
    th4 σ = qser (fun n ↦ ((coeff n (PowerSeries.mk n25_θ4c) : ℤ) : ℂ)) σ := by
  rw [n32_th4_nat σ hσ, qser]
  simp only [coeff_mk]

/-- `θ₃(mτ)` as a `q`-series. -/
theorem n36_qser_th3_mul (m : ℕ) (hm : m ≠ 0) {σ : ℂ} (hσ : 0 < σ.im) :
    th3 (m * σ) = qser (fun n ↦ ((coeff n (expand m hm (PowerSeries.mk n25_θ3c)) : ℤ) : ℂ)) σ := by
  rw [n36_qser_expand, n36_qser_th3]
  simpa using mul_pos (show (0 : ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero hm) hσ

/-! ### The functions `W_u` -/

/-- `θ₃(τ)θ₃(2τ)²θ₃(4τ)⁴θ₄(τ) = θ₄(8τ)⁸`. -/
theorem n36_theta_prod {σ : ℂ} (hσ : 0 < σ.im) :
    th3 σ * th3 (2 * σ) ^ 2 * th3 (4 * σ) ^ 4 * th4 σ = th4 (8 * σ) ^ 8 := by
  have h2 : 0 < (2 * σ).im := by simpa using hσ
  have h4 : 0 < (4 * σ).im := by simpa using hσ
  have e1 := th3_mul_th4 σ hσ
  have e2 := th3_mul_th4 (2 * σ) h2
  have e4 := th3_mul_th4 (4 * σ) h4
  rw [show 2 * (2 * σ) = 4 * σ by ring] at e2
  rw [show 2 * (4 * σ) = 8 * σ by ring] at e4
  calc th3 σ * th3 (2 * σ) ^ 2 * th3 (4 * σ) ^ 4 * th4 σ
      = (th3 σ * th4 σ) * th3 (2 * σ) ^ 2 * th3 (4 * σ) ^ 4 := by ring
    _ = (th3 (2 * σ) * th4 (2 * σ)) ^ 2 * th3 (4 * σ) ^ 4 := by rw [e1]; ring
    _ = (th3 (4 * σ) * th4 (4 * σ)) ^ 4 := by rw [e2]; ring
    _ = th4 (8 * σ) ^ 8 := by rw [e4]; ring

/-- The polynomial bound of `θ₄(q⁸)⁸·F` for `F` with `θ₄F` polynomially bounded. -/
theorem n36_polyBd_gen {c : ℕ → ℤ} {Ph : ℤ⟦X⟧} (hc : n32_PolyBd c)
    (hconv : PowerSeries.mk c = PowerSeries.mk n25_θ4c * Ph) :
    n32_PolyBd fun n ↦ coeff n (expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph) := by
  have h3 : n32_PolyBd fun n ↦ coeff n (PowerSeries.mk n25_θ3c) := by
    simpa using n32_polyBd_θ3c
  have hc' : n32_PolyBd fun n ↦ coeff n (PowerSeries.mk c) := by simpa using hc
  have e : expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph =
      PowerSeries.mk n25_θ3c * expand 2 two_ne_zero (PowerSeries.mk n25_θ3c) ^ (1 + 1) *
        expand 4 (by norm_num) (PowerSeries.mk n25_θ3c) ^ (3 + 1) * PowerSeries.mk c := by
    rw [hconv, ← n36_prod_eq]; ring
  rw [e]
  exact n36_polyBd_mul (n36_polyBd_mul (n36_polyBd_mul h3
    (n36_qser_pow (n36_polyBd_expand h3 2 two_ne_zero) (σ := I) (by simp) 1).1)
    (n36_qser_pow (n36_polyBd_expand h3 4 (by norm_num)) (σ := I) (by simp) 3).1) hc'

/-- **`W_u` as a `q`-series plus a shadow**: if `Θ_u(σ) = e(eσ)·Σ c(n)qⁿ` with
`Σ c(n)qⁿ = θ₄·Φ` and `Θ̂_u − Θ_u = θ₄·H_{w₀}`, then
`W_u(σ) = e(eσ)·Σ (θ₄(q⁸)⁸Φ)[n]qⁿ + θ₄(8σ)⁸·H_{w₀}(σ)`. -/
theorem n36_W_gen {u w0 : ℤ} {e : ℂ} {c : ℕ → ℤ} {Ph : ℤ⟦X⟧} (hc : n32_PolyBd c)
    (hconv : PowerSeries.mk c = PowerSeries.mk n25_θ4c * Ph)
    (hhol : ∀ σ : ℂ, 0 < σ.im → Th5hol u σ =
      cexp (2 * π * I * e * σ) * ∑' n : ℕ, (c n : ℂ) * cexp (2 * π * I * σ * n))
    (hsh : ∀ σ : ℂ, 0 < σ.im → Th5hat u σ - Th5hol u σ = th4 σ * H5 w0 σ)
    {σ : ℂ} (hσ : 0 < σ.im) :
    n36_W u σ = cexp (2 * π * I * e * σ) *
        qser (fun n ↦ ((coeff n (expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph) : ℤ) : ℂ)) σ +
      th4 (8 * σ) ^ 8 * H5 w0 σ := by
  have h3 : n32_PolyBd fun n ↦ coeff n (PowerSeries.mk n25_θ3c) := by
    simpa using n32_polyBd_θ3c
  have hc' : n32_PolyBd fun n ↦ coeff n (PowerSeries.mk c) := by simpa using hc
  have p2 := n36_qser_pow (n36_polyBd_expand h3 2 two_ne_zero) hσ 1
  have p4 := n36_qser_pow (n36_polyBd_expand h3 4 (by norm_num)) hσ 3
  have e : expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph =
      PowerSeries.mk n25_θ3c * expand 2 two_ne_zero (PowerSeries.mk n25_θ3c) ^ (1 + 1) *
        expand 4 (by norm_num) (PowerSeries.mk n25_θ3c) ^ (3 + 1) * PowerSeries.mk c := by
    rw [hconv, ← n36_prod_eq]; ring
  have hq : qser (fun n ↦ ((coeff n (expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph) : ℤ) : ℂ)) σ =
      th3 σ * th3 (2 * σ) ^ 2 * th3 (4 * σ) ^ 4 *
        ∑' n : ℕ, (c n : ℂ) * cexp (2 * π * I * σ * n) := by
    rw [e, ← n36_qser_mul (n36_polyBd_mul (n36_polyBd_mul h3 p2.1) p4.1) hc' hσ,
      ← n36_qser_mul (n36_polyBd_mul h3 p2.1) p4.1 hσ, ← n36_qser_mul h3 p2.1 hσ, ← p2.2, ← p4.2,
      n36_qser_th3 hσ]
    have t2 := n36_qser_th3_mul 2 two_ne_zero hσ
    have t4 := n36_qser_th3_mul 4 (by norm_num) hσ
    push_cast at t2 t4
    rw [← t2, ← t4]
    simp only [coeff_mk, qser]
  have hW : Th5hat u σ = Th5hol u σ + th4 σ * H5 w0 σ := by rw [← hsh σ hσ]; ring
  rw [n36_W, hW, hhol σ hσ, hq, ← n36_theta_prod hσ]
  ring

/-! ### Averaging over `τ ↦ τ + j` -/

/-- `(1/8)·Σ_{j<8} e(jN/8) = [8 ∣ N]`. -/
theorem n36_root_sum (N : ℤ) :
    (1 / 8 : ℂ) * ∑ j ∈ Finset.range 8, cexp (2 * π * I * j * N / 8) =
      if (8 : ℤ) ∣ N then 1 else 0 := by
  set ζ := cexp (2 * π * I * N / 8) with hζ
  have hj : ∀ j : ℕ, cexp (2 * π * I * j * N / 8) = ζ ^ j := fun j ↦ by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [hj]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have : ζ = 1 := by
      rw [hζ, show 2 * π * I * ((8 * q : ℤ) : ℂ) / 8 = q * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [this]
  · have h8 : ζ ^ 8 = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show ((8 : ℕ) : ℂ) * (2 * π * I * N / 8) = N * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I N
    have h1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      apply h
      refine ⟨n, ?_⟩
      have : (N : ℂ) = 8 * n := by
        have := congrArg (· * (8 / (2 * π * I))) hn
        field_simp at this
        linear_combination this
      exact_mod_cast this
    have hg := geom_sum_mul ζ 8
    rw [h8, sub_self] at hg
    rcases mul_eq_zero.mp hg with hg | hg
    · rw [hg, mul_zero]
    · exact absurd (sub_eq_zero.mp hg) h1

/-- `θ₄(8·(τ + j)/8) = θ₄(τ)`. -/
theorem n36_th4_shift (τ : ℂ) (j : ℕ) : th4 (8 * ((τ + j) / 8)) = th4 τ := by
  rw [show 8 * ((τ + j) / 8) = τ + j by ring]
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, ← add_assoc, th4_add_one, ih]

/-- `H_{w₀}`-terms under a real translation: the error-function factor depends only on `Im τ`. -/
theorem n36_H5Term_add (w0 : ℤ) (σ : ℂ) (x : ℝ) (n : ℤ) :
    H5Term w0 (σ + x) n =
      cexp (-(2 * π * I * x * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) * H5Term w0 σ n := by
  simp only [H5Term, Complex.add_im, Complex.ofReal_im, add_zero]
  rw [show -(2 * π * I * (σ + x) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5)) =
      -(2 * π * I * σ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5)) +
        -(2 * π * I * x * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5)) by ring, Complex.exp_add]
  ring

/-- **The dissection component `V_s`, general form**: under the hypotheses of `n36_W_gen` with
`e = ε/5`, `V_s(τ) = e(α_sτ)·Σ_k (θ₄⁸Φ_s)[k]q^k + θ₄(τ)⁸·Σ_n [40 ∣ 5s + ε + t²]·H-term`,
`Φ_s = Σ_k Φ[8k + s]q^k`, `t = 5n + w₀`. -/
theorem n36_V_gen {u ε w0 : ℤ} {c : ℕ → ℤ} {Ph : ℤ⟦X⟧} (hc : n32_PolyBd c)
    (hconv : PowerSeries.mk c = PowerSeries.mk n25_θ4c * Ph)
    (hhol : ∀ σ : ℂ, 0 < σ.im → Th5hol u σ =
      cexp (2 * π * I * ((ε : ℂ) / 5) * σ) * ∑' n : ℕ, (c n : ℂ) * cexp (2 * π * I * σ * n))
    (hsh : ∀ σ : ℂ, 0 < σ.im → Th5hat u σ - Th5hol u σ = th4 σ * H5 w0 σ)
    {s : ℕ} (hs : s < 8) (h5 : ∀ n : ℤ, (5 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n36_V u ε s τ = cexp (2 * π * I * n36_α ε s * τ) *
        qser (fun k ↦ ((coeff k (n25_hθ4 ^ 8 * PowerSeries.mk fun k ↦ coeff (8 * k + s) Ph) :
          ℤ) : ℂ)) τ +
      th4 τ ^ 8 * ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0) *
        H5Term w0 (τ / 8) n := by
  have hσ : ∀ j : ℕ, 0 < ((τ + j) / 8).im := fun j ↦ by
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.natCast_im, add_zero]; positivity
  have hτ8 : 0 < (τ / 8).im := by simpa using hτ
  set A : ℕ → ℂ := fun n ↦ ((coeff n (expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph) : ℤ) : ℂ)
    with hAdef
  have hA : PolyBdC A := (n36_polyBd_iff _).1 (n36_polyBd_gen hc hconv)
  unfold n36_V n36_avg
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [n36_W_gen hc hconv hhol hsh (hσ j), n36_th4_shift]]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · -- the holomorphic part
    have key : ∀ (j n : ℕ), cexp (-(2 * π * I * j * n36_α ε s)) *
        (cexp (2 * π * I * ((ε : ℂ) / 5) * ((τ + j) / 8)) *
          (A n * cexp (2 * π * I * ((τ + j) / 8) * n))) =
        A n * cexp (2 * π * I * τ * (n + (ε : ℂ) / 5) / 8) *
          cexp (2 * π * I * j * (((n : ℤ) - s : ℤ) : ℂ) / 8) := by
      intro j n
      have hx : -(2 * π * I * j * n36_α ε s) + 2 * π * I * ((ε : ℂ) / 5) * ((τ + j) / 8) +
          2 * π * I * ((τ + j) / 8) * n = 2 * π * I * τ * (n + (ε : ℂ) / 5) / 8 +
          2 * π * I * j * (((n : ℤ) - s : ℤ) : ℂ) / 8 := by
        simp only [n36_α]; push_cast; ring
      rw [mul_assoc (A n), ← Complex.exp_add, ← hx, Complex.exp_add, Complex.exp_add]
      ring
    have hsum : ∀ j ∈ Finset.range 8, Summable fun n : ℕ ↦ cexp (-(2 * π * I * j * n36_α ε s)) *
        (cexp (2 * π * I * ((ε : ℂ) / 5) * ((τ + j) / 8)) *
          (A n * cexp (2 * π * I * ((τ + j) / 8) * n))) :=
      fun j _ ↦ (((qser_summable hA (hσ j)).of_norm).mul_left _).mul_left _
    have hinj : Function.Injective fun k : ℕ ↦ 8 * k + s := fun a b h ↦ by simp only at h; omega
    calc 1 / 8 * ∑ j ∈ Finset.range 8, cexp (-(2 * π * I * j * n36_α ε s)) *
          (cexp (2 * π * I * ((ε : ℂ) / 5) * ((τ + j) / 8)) * qser A ((τ + j) / 8))
        = 1 / 8 * ∑ j ∈ Finset.range 8, ∑' n : ℕ, cexp (-(2 * π * I * j * n36_α ε s)) *
          (cexp (2 * π * I * ((ε : ℂ) / 5) * ((τ + j) / 8)) *
            (A n * cexp (2 * π * I * ((τ + j) / 8) * n))) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [qser, ← tsum_mul_left, ← tsum_mul_left]
      _ = ∑' n : ℕ, A n * cexp (2 * π * I * τ * (n + (ε : ℂ) / 5) / 8) *
          (if (8 : ℤ) ∣ (n : ℤ) - s then 1 else 0) := by
          rw [← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
          congr 1; funext n
          simp only [key]
          rw [← Finset.mul_sum, ← n36_root_sum]
          ring
      _ = ∑' k : ℕ, cexp (2 * π * I * n36_α ε s * τ) *
          (((coeff k (n25_hθ4 ^ 8 * PowerSeries.mk fun k ↦ coeff (8 * k + s) Ph) : ℤ) : ℂ) *
            cexp (2 * π * I * τ * k)) := by
          rw [← hinj.tsum_eq]
          · congr 1; funext k
            have hd : (8 : ℤ) ∣ ((8 * k + s : ℕ) : ℤ) - s := ⟨k, by push_cast; ring⟩
            rw [ite_eq_left hd, hAdef]
            simp only
            rw [n36_coeff_sec _ _ hs, mul_one, mul_left_comm, ← Complex.exp_add]
            congr 2
            simp only [n36_α]; push_cast; ring
          · intro n hn
            by_contra hc
            apply hn
            have : ¬ (8 : ℤ) ∣ (n : ℤ) - s := fun ⟨k, hk⟩ ↦ hc ⟨k.toNat, by simp only; omega⟩
            simp [this]
      _ = _ := by rw [tsum_mul_left, qser]
  · -- the shadow part
    have hsh8 : ∀ j : ℕ, (τ + j) / 8 = τ / 8 + ((j / 8 : ℝ) : ℂ) := fun j ↦ by push_cast; ring
    have hsum : ∀ j ∈ Finset.range 8, Summable fun n : ℤ ↦ cexp (-(2 * π * I * j * n36_α ε s)) *
        (cexp (-(2 * π * I * ((j / 8 : ℝ) : ℂ) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) *
          H5Term w0 (τ / 8) n) :=
      fun j _ ↦ ((summable_H5Term w0 ((τ + j) / 8) (hσ j)).mul_left
        (cexp (-(2 * π * I * j * n36_α ε s)))).congr fun n ↦ by rw [hsh8 j, n36_H5Term_add]
    calc 1 / 8 * ∑ j ∈ Finset.range 8, cexp (-(2 * π * I * j * n36_α ε s)) *
          (th4 τ ^ 8 * H5 w0 ((τ + j) / 8))
        = th4 τ ^ 8 * (1 / 8 * ∑ j ∈ Finset.range 8, ∑' n : ℤ,
          cexp (-(2 * π * I * j * n36_α ε s)) *
            (cexp (-(2 * π * I * ((j / 8 : ℝ) : ℂ) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) *
              H5Term w0 (τ / 8) n)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [H5, hsh8 j, tsum_mul_left]
          simp only [n36_H5Term_add]
          ring
      _ = _ := by
          rw [← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
          congr 1
          refine tsum_congr fun n ↦ ?_
          obtain ⟨M, hM⟩ := h5 n
          have hMc : (5 : ℂ) * s + ε + ((5 * n + w0 : ℤ) : ℂ) ^ 2 = 5 * M := by exact_mod_cast hM
          have hj : ∀ j : ℕ, cexp (-(2 * π * I * j * n36_α ε s)) *
              (cexp (-(2 * π * I * ((j / 8 : ℝ) : ℂ) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) *
                H5Term w0 (τ / 8) n) =
              cexp (2 * π * I * j * ((-M : ℤ) : ℂ) / 8) * H5Term w0 (τ / 8) n := by
            intro j
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2
            simp only [n36_α]; push_cast at hMc ⊢
            linear_combination (-(2 * π * I * j / 40)) * hMc
          simp only [hj]
          rw [← Finset.sum_mul, ← mul_assoc, n36_root_sum]
          congr 1
          simp only [show (8 : ℤ) ∣ -M ↔ (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 by omega]

/-- Polynomial bound of the `8`-dissection components of `θ₄(q⁸)⁸·Φ`. -/
theorem n36_polyBd_sec {Ph : ℤ⟦X⟧}
    (h : n32_PolyBd fun n ↦ coeff n (expand 8 (by norm_num) (n25_hθ4 ^ 8) * Ph))
    {s : ℕ} (hs : s < 8) :
    PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 8 * PowerSeries.mk fun k ↦ coeff (8 * k + s) Ph) :
      ℤ) : ℂ) := by
  obtain ⟨K, d, h⟩ := h
  have hK : 0 ≤ K := by
    have := h 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
    exact (abs_nonneg _).trans this
  refine ⟨K * 8 ^ d, d, fun k ↦ ?_⟩
  simp only at h ⊢
  rw [← n36_coeff_sec _ _ hs, Complex.norm_intCast]
  refine (h (8 * k + s)).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  push_cast
  have : (s : ℝ) ≤ 7 := by exact_mod_cast (show s ≤ 7 by omega)
  linarith

/-! ### `φ₁₀` and `ψ₁₀` -/

/-- `Σ_n n25_cone5(5n + 1)qⁿ = θ₄·φ₁₀` in `ℤ⟦X⟧`. -/
theorem n36_conv_phi : PowerSeries.mk (fun n ↦ n25_cone5 (5 * n + 1)) =
    PowerSeries.mk n25_θ4c * n25_phi10 := by
  rw [← n36_mk_coeff n25_phi10, ← MockTheta.N35.n35_mk_conv]
  congr 1; funext n
  exact (n25_a_conv_phi n).symm

/-- `Σ_n n25_cone5(5n − 1)qⁿ = θ₄·ψ₁₀` in `ℤ⟦X⟧`. -/
theorem n36_conv_psi : PowerSeries.mk (fun n ↦ n25_cone5 (5 * n - 1)) =
    PowerSeries.mk n25_θ4c * n25_psi10 := by
  rw [← n36_mk_coeff n25_psi10, ← MockTheta.N35.n35_mk_conv]
  congr 1; funext n
  exact (n25_a_conv_psi n).symm

/-- **The `φ`-components `V_s = n36_V 2 1 s`** (`s < 8`):
`V_s(τ) = e(α_sτ)·Σ_k (θ₄⁸Φ_s)[k]q^k + θ₄(τ)⁸·Σ_n [40 ∣ 5s + 1 + (5n + 3)²]·H₃-term(τ/8, n)`. -/
theorem n36_V_expand_phi (s : ℕ) (hs : s < 8) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_V 2 1 s τ = cexp (2 * π * I * n36_α 1 s * τ) *
        qser (fun k ↦ ((coeff k (n25_hθ4 ^ 8 * n25_hΦ s) : ℤ) : ℂ)) τ +
      th4 τ ^ 8 * ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s + 1 + (5 * n + 3) ^ 2 then 1 else 0) *
        H5Term 3 (τ / 8) n := by
  refine n36_V_gen n32_polyBd_cone5_phi n36_conv_phi (fun σ hσ ↦ ?_) shadowFive_phi hs
    (fun n ↦ ⟨s + 2 + 5 * n ^ 2 + 6 * n, by ring⟩) hτ
  rw [n32_Th5hol_phi σ hσ]
  congr 2
  push_cast; ring

/-- **The `ψ`-components `V_s = n36_V 4 (−1) s`** (`s < 8`):
`V_s(τ) = e(α_sτ)·Σ_k (θ₄⁸Ψ_s)[k]q^k + θ₄(τ)⁸·Σ_n [40 ∣ 5s − 1 + (5n + 1)²]·H₁-term(τ/8, n)`. -/
theorem n36_V_expand_psi (s : ℕ) (hs : s < 8) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_V 4 (-1) s τ = cexp (2 * π * I * n36_α (-1) s * τ) *
        qser (fun k ↦ ((coeff k (n25_hθ4 ^ 8 * n25_hΨ s) : ℤ) : ℂ)) τ +
      th4 τ ^ 8 * ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s - 1 + (5 * n + 1) ^ 2 then 1 else 0) *
        H5Term 1 (τ / 8) n := by
  have e : ∀ n : ℤ, 5 * (s : ℤ) - 1 + (5 * n + 1) ^ 2 = 5 * s + -1 + (5 * n + 1) ^ 2 :=
    fun n ↦ by ring
  simp only [e]
  refine n36_V_gen n32_polyBd_cone5_psi n36_conv_psi (fun σ hσ ↦ ?_) shadowFive_psi hs
    (fun n ↦ ⟨s + 5 * n ^ 2 + 2 * n, by ring⟩) hτ
  rw [n32_Th5hol_psi σ hσ]
  congr 2
  push_cast; ring

/-- Polynomial bound of the coefficients of `θ₄⁸Φ_s` (`s < 8`). -/
theorem n36_polyBd_Φ {s : ℕ} (hs : s < 8) :
    PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 8 * n25_hΦ s) : ℤ) : ℂ) :=
  n36_polyBd_sec (n36_polyBd_gen n32_polyBd_cone5_phi n36_conv_phi) hs

/-- Polynomial bound of the coefficients of `θ₄⁸Ψ_s` (`s < 8`). -/
theorem n36_polyBd_Ψ {s : ℕ} (hs : s < 8) :
    PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 8 * n25_hΨ s) : ℤ) : ℂ) :=
  n36_polyBd_sec (n36_polyBd_gen n32_polyBd_cone5_psi n36_conv_psi) hs

end MockTheta.N36
