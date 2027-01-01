module

public import MockTheta.N77QRTop
public import QSeries.Analytic.QDilogRate
import Mathlib.Tactic

/-!
# The bound on one interval of `u = εν`

An interval `[u₀, u₁]` with tangent points `y₁, …, y_{k−1}` (`n77_qr_Ivl`; `y_k = 1`,
`a*_j = y_{j+1} − y_j`, `c*_j = 2(y₁ + ⋯ + y_j)`) gives, for every `ρ` with
`u = εν ∈ [u₀, u₁]` (`ε = −log ρ^{m²}`, `ν = ⌊n/m⌋`), the bound (`n77_qr_mid`)

  `ρ^M·(Q; Q)_ν·cs(…) ≤ K^k·C·(n + 2)^k·e^{−δν}`

for the real majorant of the `n`-th term of `F₁`, `F₃`, provided the explicit exponent
`E = −u₀/2 + Φ(u₁)/u₁ + u₀y₁² + E_ν + max(s, 0)` (`n77_qr_Ivl.Etot`) is at most `−δ`
(`n77_qr_Ivl.Valid`). The binomials are bounded by `QSeries.Analytic.qChoose_le_exp_tangent`,
the Gaussian weights `ρ^{p²}` by their tangents (`n77_qr_gauss`), `(Q; Q)_ν` by
`QSeries.Analytic.qPoch_le_rate`, and the chain sum by `n77_qr_top`.
-/

@[expose] public section

open Finset Real QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- An interval `[u₀, u₁]` of `u = εν` with the tangent points `y j` (`1 ≤ j ≤ k − 1`). -/
structure n77_qr_Ivl where
  u0 : ℝ
  u1 : ℝ
  y : ℕ → ℝ

namespace n77_qr_Ivl

variable (k : ℕ) (d : n77_qr_Ivl)

/-- `y_j` with `y_k = 1`. -/
def yk (j : ℕ) : ℝ := if k ≤ j then 1 else d.y j

/-- `a*_j = y_{j+1} − y_j`. -/
def as (j : ℕ) : ℝ := d.yk k (j + 1) - d.yk k j

/-- `c*_j = 2(y₁ + ⋯ + y_j)`. -/
def cst (j : ℕ) : ℝ := 2 * ∑ l ∈ Icc 1 j, d.y l

/-- The slope `G_a` at `(a*_j, c*_j)`. -/
def ga (j : ℕ) : ℝ := qdGa d.u0 d.u1 (d.as k j) (d.cst j)

/-- The slope `G_c` at `(a*_j, c*_j)`. -/
def gc (j : ℕ) : ℝ := qdGc d.u0 d.u1 (d.as k j) (d.cst j)

/-- The intercept `G(a*_j, c*_j) − G_a·a*_j − G_c·c*_j`. -/
def tt (j : ℕ) : ℝ :=
  qdG d.u0 d.u1 (d.as k j) (d.cst j) - d.ga k j * d.as k j - d.gc k j * d.cst j

/-- The coefficients of the steps. -/
def kap : n77_qr_Coef where
  t i := d.tt k i + d.u0 * d.y (i + 1) ^ 2
  a i := d.ga k i
  γ i := d.gc k i
  w i := 2 * d.u0 * d.y (i + 1)
  tg := d.tt k (k - 1)
  ag := d.ga k (k - 1)
  γg := d.gc k (k - 1)

/-- The coefficient of `x₁` in the first step. -/
def stop : ℝ := -(2 * d.u0 * d.y 1) - (d.kap k).Af (k - 2) 1 + 2 * (d.kap k).Mf (k - 2) 1

/-- The exponent per unit of `ν`. -/
def Etot : ℝ := -(d.u0 / 2) + qdPhi d.u1 / d.u1 +
  (d.u0 * d.y 1 ^ 2 + (d.kap k).Ev (k - 2) 1 + max (d.stop k) 0)

/-- The constant of the bound. -/
def Cst : ℝ := 1 / d.u0 * exp (1 + d.u1 / 4) *
  exp ((d.kap k).E1 (k - 2) 1 + (d.kap k).Mf (k - 2) 1 + max (d.stop k) 0)

/-- The interval certifies the rate `−δ`. -/
def Valid (δ : ℝ) : Prop :=
  0 < d.u0 ∧ d.u0 ≤ d.u1 ∧ (∀ j, 1 ≤ j → j ≤ k - 1 → 0 < d.as k j ∧ 0 < d.cst j) ∧
    d.Etot k ≤ -δ

end n77_qr_Ivl

/-- The Gaussian binomials of the majorants, bounded by a tangent plane of `G`. -/
lemma n77_qr_binom_tangent {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) {ν : ℕ} (hν : 1 ≤ ν)
    {u₀ u₁ a₀ c₀ α β : ℝ} (h0 : 0 < u₀) (hu0 : u₀ ≤ -log Q * ν) (hu1 : -log Q * ν ≤ u₁)
    (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) {A C : ℕ} (hA : (A : ℝ) ≤ α) (hC : (C : ℝ) ≤ β) :
    qChoose Q (A + C) A ≤ exp (ν * (qdG u₀ u₁ a₀ c₀ - qdGa u₀ u₁ a₀ c₀ * a₀ -
      qdGc u₀ u₁ a₀ c₀ * c₀) + qdGa u₀ u₁ a₀ c₀ * α + qdGc u₀ u₁ a₀ c₀ * β) := by
  refine (qChoose_le_exp_tangent hQ0 hQ1 hν h0 hu0 hu1 ha₀ hc₀ A C).trans (exp_le_exp.2 ?_)
  have h01 : u₀ ≤ u₁ := hu0.trans hu1
  have hga := qdGa_nonneg h0 h01 ha₀ hc₀.le
  have hgc := qdGc_nonneg h0 h01 ha₀.le hc₀
  have h1 := mul_le_mul_of_nonneg_left hA hga
  have h2 := mul_le_mul_of_nonneg_left hC hgc
  nlinarith

/-- `ρ^{p²} ≤ exp(u₀y²ν − 2u₀y·p/m)` for `εν ≥ u₀`. -/
lemma n77_qr_rho_sq_le {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m) {ν : ℕ} (hν : 1 ≤ ν)
    {u₀ y : ℝ} (h0 : 0 < u₀) (hu0 : u₀ ≤ -log (ρ ^ (m * m)) * ν) (p : ℕ) :
    ρ ^ (p ^ 2) ≤ exp (ν * (u₀ * y ^ 2) - 2 * u₀ * y * ((p : ℝ) / m)) := by
  rw [n77_qr_rho_pow hρ hm]
  apply exp_le_exp.2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have h := n77_qr_gauss (x := (p : ℝ) / m) (y := y) hν' hu0 h0
  have e : -log (ρ ^ (m * m)) * (((p ^ 2 : ℕ) : ℝ) / ((m : ℝ) * m)) =
      -log (ρ ^ (m * m)) * ((p : ℝ) / m) ^ 2 := by push_cast; field_simp
  rw [e]; nlinarith

/-- `ρ^M ≤ exp(−u₀ν/2)` for `m²ν² ≤ 2M`, `εν ≥ u₀`. -/
lemma n77_qr_rho_main {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (hm : 0 < m) {ν M : ℕ}
    (hM : ((m : ℝ) * ν) ^ 2 ≤ 2 * M) {u : ℝ} (hu : u ≤ -log (ρ ^ (m * m)) * ν) :
    ρ ^ M ≤ exp (-(u * ν / 2)) := by
  rw [n77_qr_rho_pow hρ hm]
  apply exp_le_exp.2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hε : 0 ≤ -log (ρ ^ (m * m)) :=
    neg_nonneg.2 (log_nonpos (by positivity) (pow_le_one₀ hρ.le hρ1.le))
  have h1 : (ν : ℝ) ^ 2 / 2 ≤ (M : ℝ) / ((m : ℝ) * m) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hε
  have h3 : u * ν / 2 ≤ -log (ρ ^ (m * m)) * ((ν : ℝ) ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ ν / 2)
    nlinarith
  linarith

/-- **The bound on one interval.** -/
theorem n77_qr_mid {r : ℕ} {d : n77_qr_Ivl} {δ : ℝ} (hd : d.Valid (r + 2) δ) {m : ℕ}
    (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n N M ν b ℓ : ℕ}
    (hM : ((m : ℝ) * ν) ^ 2 ≤ 2 * M) (hX : (N : ℝ) / m ≤ ν + 1) (hNn : N ≤ n + 1) (hνn : ν ≤ n)
    (hu0 : d.u0 ≤ -log (ρ ^ (m * m)) * ν) (hu1 : -log (ρ ^ (m * m)) * ν ≤ d.u1) :
    ρ ^ M * (∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1))) *
      N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0 ≤
      K ^ (r + 2) * d.Cst (r + 2) * ((n : ℝ) + 2) ^ (r + 2) * exp (-δ) ^ ν := by
  obtain ⟨h0, h01, hj, hE⟩ := hd
  set Q := ρ ^ (m * m) with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q < 1 := pow_lt_one₀ hρ0.le hρ1 (by positivity)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hν1 : 1 ≤ ν := by
    rcases Nat.eq_zero_or_pos ν with h | h
    · subst h; simp at hu0; linarith
    · exact h
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  set κ := d.kap (r + 2) with hκ
  -- the hypotheses of `n77_qr_top`
  have hjr : ∀ j, 1 ≤ j → j ≤ r + 1 → 0 < d.as (r + 2) j ∧ 0 < d.cst j := fun j h1 h2 ↦
    hj j h1 (by omega)
  have hγ : ∀ i, 1 ≤ i → i ≤ r → 0 ≤ κ.γ i := fun i h1 h2 ↦
    qdGc_nonneg h0 h01 (hjr i h1 (by omega)).1.le (hjr i h1 (by omega)).2
  have hγg : 0 ≤ κ.γg :=
    qdGc_nonneg h0 h01 (hjr (r + 1) (by omega) le_rfl).1.le (hjr (r + 1) (by omega) le_rfl).2
  have hag : 0 ≤ κ.ag :=
    qdGa_nonneg h0 h01 (hjr (r + 1) (by omega) le_rfl).1 (hjr (r + 1) (by omega) le_rfl).2.le
  have hf : ∀ i p p' c, 1 ≤ i → i ≤ r → p ≤ p' → p' ≤ N → 0 ≤ n77_qr_fac K ρ m p p' c ∧
      n77_qr_fac K ρ m p p' c ≤ K * exp (ν * κ.t i + κ.a i * ((p' : ℝ) / m - p / m) +
        κ.γ i * ((c : ℝ) / m) - κ.w i * ((p' : ℝ) / m)) := by
    intro i p p' c hi hir hpp' _
    have hb0 := (qChoose_real_le_choose hQ0.le hQ1.le ((p' - p) / m + c / m) ((p' - p) / m)).1
    refine ⟨by unfold n77_qr_fac; positivity, ?_⟩
    have hB := n77_qr_binom_tangent hQ0 hQ1 hν1 h0 hu0 hu1 (hjr i hi (by omega)).1
      (hjr i hi (by omega)).2 (n77_qr_div_sub_le (m := m) hpp')
      (Nat.cast_div_le : (((c / m : ℕ)) : ℝ) ≤ (c : ℝ) / m)
    have hG := n77_qr_rho_sq_le hρ0 hm hν1 h0 hu0 (y := d.y (i + 1)) p'
    unfold n77_qr_fac
    calc K * ρ ^ (p' ^ 2) * qChoose Q ((p' - p) / m + c / m) ((p' - p) / m)
        ≤ K * exp (ν * (d.u0 * d.y (i + 1) ^ 2) - 2 * d.u0 * d.y (i + 1) * ((p' : ℝ) / m)) *
          exp (ν * (qdG d.u0 d.u1 (d.as (r + 2) i) (d.cst i) -
            qdGa d.u0 d.u1 (d.as (r + 2) i) (d.cst i) * d.as (r + 2) i -
            qdGc d.u0 d.u1 (d.as (r + 2) i) (d.cst i) * d.cst i) +
            qdGa d.u0 d.u1 (d.as (r + 2) i) (d.cst i) * ((p' : ℝ) / m - p / m) +
            qdGc d.u0 d.u1 (d.as (r + 2) i) (d.cst i) * ((c : ℝ) / m)) := by gcongr
      _ = _ := by
        rw [mul_assoc, ← exp_add]
        congr 2
        simp only [κ, n77_qr_Ivl.kap, n77_qr_Ivl.tt, n77_qr_Ivl.ga, n77_qr_Ivl.gc]
        ring
  have hg : ∀ p c, p ≤ N → 0 ≤ n77_qr_g K ρ m N p c ∧
      n77_qr_g K ρ m N p c ≤ K * exp (ν * κ.tg + κ.ag * ((N : ℝ) / m - p / m) +
        κ.γg * ((c : ℝ) / m)) := by
    intro p c hp
    have hb0 := (qChoose_real_le_choose hQ0.le hQ1.le ((N - p) / m + c / m) ((N - p) / m)).1
    refine ⟨by unfold n77_qr_g; positivity, ?_⟩
    have hB := n77_qr_binom_tangent hQ0 hQ1 hν1 h0 hu0 hu1 (hjr (r + 1) (by omega) le_rfl).1
      (hjr (r + 1) (by omega) le_rfl).2 (n77_qr_div_sub_le (m := m) hp)
      (Nat.cast_div_le : (((c / m : ℕ)) : ℝ) ≤ (c : ℝ) / m)
    unfold n77_qr_g
    refine (mul_le_mul_of_nonneg_left hB hK).trans (le_of_eq ?_)
    congr 2
  have htop : ∀ p, p ≤ N → 0 ≤ n77_qr_fac K ρ m 0 p 0 ∧ n77_qr_fac K ρ m 0 p 0 ≤
      K * exp (ν * (d.u0 * d.y 1 ^ 2) - 2 * d.u0 * d.y 1 * ((p : ℝ) / m)) := by
    intro p _
    have e : n77_qr_fac K ρ m 0 p 0 = K * ρ ^ (p ^ 2) := by
      simp [n77_qr_fac, qChoose_self]
    rw [e]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (n77_qr_rho_sq_le hρ0 hm hν1 h0 hu0 p) hK⟩
  obtain ⟨hcs0, hcs⟩ := n77_qr_top b ℓ N m hm (n77_qr_fac K ρ m) (n77_qr_g K ρ m N) κ r ν K K
    (d.u0 * d.y 1 ^ 2) (2 * d.u0 * d.y 1) hK hK hX hγ hγg hag hf hg htop
  -- the other factors
  have hP := qPoch_le_rate hQ0 hQ1 hν1 h0 hu0 hu1
  have hP0 : 0 ≤ ∏ l ∈ range ν, (1 - Q ^ (l + 1)) :=
    prod_nonneg fun l _ ↦ by rw [sub_nonneg]; exact pow_le_one₀ hQ0.le hQ1.le
  have hR := n77_qr_rho_main hρ0 hρ1 hm hM hu0
  -- the exponent
  have hs : (-(2 * d.u0 * d.y 1) - κ.Af r 1 + 2 * κ.Mf r 1) = d.stop (r + 2) := by
    simp only [n77_qr_Ivl.stop, κ, show r + 2 - 2 = r by omega]
  rw [hs] at hcs
  have hEt : d.Etot (r + 2) = -(d.u0 / 2) + qdPhi d.u1 / d.u1 +
      (d.u0 * d.y 1 ^ 2 + κ.Ev r 1 + max (d.stop (r + 2)) 0) := by
    simp only [n77_qr_Ivl.Etot, κ, show r + 2 - 2 = r by omega]
  have hCst : d.Cst (r + 2) = 1 / d.u0 * exp (1 + d.u1 / 4) *
      exp (κ.E1 r 1 + κ.Mf r 1 + max (d.stop (r + 2)) 0) := by
    simp only [n77_qr_Ivl.Cst, κ, show r + 2 - 2 = r by omega]
  have hN1 : ((N : ℝ) + 1) ≤ n + 2 := by
    have : (N : ℝ) ≤ n + 1 := by exact_mod_cast hNn
    linarith
  have hνn' : (ν : ℝ) ≤ n + 2 := by
    have : (ν : ℝ) ≤ n := by exact_mod_cast hνn
    linarith
  have hexpE : exp (ν * d.Etot (r + 2)) ≤ exp (-δ) ^ ν := by
    rw [← exp_nat_mul]; apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ ν)
    linarith
  calc ρ ^ M * (∏ l ∈ range ν, (1 - Q ^ (l + 1))) *
        N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0
      ≤ exp (-(d.u0 * ν / 2)) * (ν / d.u0 * exp (1 + d.u1 / 4) * exp (ν * (qdPhi d.u1 / d.u1))) *
        ((K * (N + 1)) ^ r * K * K * (N + 1) *
          exp (ν * (d.u0 * d.y 1 ^ 2 + κ.Ev r 1 + max (d.stop (r + 2)) 0) + κ.E1 r 1 +
            κ.Mf r 1 + max (d.stop (r + 2)) 0)) := by
        exact mul_le_mul (mul_le_mul hR hP hP0 (by positivity)) hcs hcs0 (by positivity)
    _ = K ^ (r + 2) * ((N + 1) ^ (r + 1) * ν) * (1 / d.u0) * exp (1 + d.u1 / 4) *
        (exp (-(d.u0 * ν / 2)) * exp (ν * (qdPhi d.u1 / d.u1)) *
          exp (ν * (d.u0 * d.y 1 ^ 2 + κ.Ev r 1 + max (d.stop (r + 2)) 0) + κ.E1 r 1 +
            κ.Mf r 1 + max (d.stop (r + 2)) 0)) := by rw [mul_pow]; ring
    _ = K ^ (r + 2) * ((N + 1) ^ (r + 1) * ν) * d.Cst (r + 2) * exp (ν * d.Etot (r + 2)) := by
        have hx : exp (-(d.u0 * ν / 2)) * exp (ν * (qdPhi d.u1 / d.u1)) *
            exp (ν * (d.u0 * d.y 1 ^ 2 + κ.Ev r 1 + max (d.stop (r + 2)) 0) + κ.E1 r 1 +
              κ.Mf r 1 + max (d.stop (r + 2)) 0) =
            exp (κ.E1 r 1 + κ.Mf r 1 + max (d.stop (r + 2)) 0) * exp (ν * d.Etot (r + 2)) := by
          rw [← exp_add, ← exp_add, ← exp_add, hEt]; congr 1; ring
        rw [hx, hCst]; ring
    _ ≤ K ^ (r + 2) * (((n : ℝ) + 2) ^ (r + 1) * (n + 2)) * d.Cst (r + 2) * exp (-δ) ^ ν := by
        have hC0 : 0 ≤ d.Cst (r + 2) := by rw [hCst]; positivity
        gcongr
    _ = _ := by ring

end MockTheta.N77
