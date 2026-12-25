module

public import MockTheta.N25Cert
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# v245 Theorem 265, given the valence formula step

`docs/addendum-v245.md` §3: with the `8`-dissection components
`Φ_r(q) = Σ_k c(φ₁₀; 8k + r) q^k`, `Ψ_r(q) = Σ_k c(ψ₁₀; 8k + r) q^k`,
`R₁ = (q², q³, q⁵; q⁵)_∞ = Σ_{r∈ℤ} (−1)^r q^{r(5r−1)/2}`,
`R₂ = (q, q⁴, q⁵; q⁵)_∞ = Σ_{r∈ℤ} (−1)^r q^{r(5r−3)/2}` and `ψ(q) = Σ_{j≥0} q^{j(j+1)/2}`, the ten
components `Φ₀, Φ₂, Φ₄, Φ₁, Φ₅` and `Ψ₂, Ψ₄, Ψ₆, Ψ₃, Ψ₇` are
`θ₃²/θ₄²`, `2ψ(q²)θ₃/θ₄²`, `4ψ(q²)²/θ₄²`, `2ψ(q)θ₃(q²)/θ₄²`, `4ψ(q)ψ(q⁴)/θ₄²` times `R₁`, resp.
`R₂`.

The text shows that each difference `Δ_r` (times `q^{(5r±1)/40}θ₄⁶`) is a holomorphic modular
form of weight `9/2` on `Γ = Γ₀(40) ∩ {d ≡ ±1 (mod 5)}`, so that by the valence formula it
vanishes as soon as the coefficients of `q^k`, `k ≤ 54`, agree, and checks these coefficients
numerically. Here:

* `n25_hθ4`, `n25_hθ3`, `n25_hθ3d d` (`θ₃(q^d)`), `n25_hψ`, `n25_hψd d` (`ψ(q^d)`), `n25_hR1`,
  `n25_hR2`, `n25_hΦ r`, `n25_hΨ r`: the series in `ℤ⟦X⟧`;
* `n25_hVal B F G`: "`F = G` as soon as the coefficients of `q^k`, `k ≤ B`, agree";
  `n25_HypVal265`: the modular step as a named hypothesis (`n25_hVal 54` for the ten identities
  cleared of the denominator `θ₄²`);
* `n25_hcheck265`: the `10 × 55` coefficient checks, by a kernel computation on the list model
  of `MockTheta.N25Cert` (`decide +kernel`; the `c(φ₁₀; n)`, `c(ψ₁₀; n)`, `n ≤ 439`, are
  computed from the definitions); `n25_hfin265`: the ten identities modulo `q^55`, without
  hypothesis;
* `n25_theorem265`: the ten identities `θ₄²·Φ_r = …·R₁`, `θ₄²·Ψ_r = …·R₂` from `n25_HypVal265`;
  `n25_htheorem265_quot`: the quotient form of the text, with the inverse `U` of `θ₄` in `ℤ⟦X⟧`.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-! ## The series -/

/-- The coefficients of `A(q^d)` for `A = Σ a(n) qⁿ`. -/
def n25_hdil (d : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ := if d ∣ n then a (n / d) else 0

/-- The coefficient of `qⁿ` in `ψ(q) = Σ_{j≥0} q^{j(j+1)/2}` (`j(j+1)/2 = n` forces `j ≤ n`). -/
def n25_hpsic (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), if j * (j + 1) = 2 * n then 1 else 0

/-- The coefficient of `qⁿ` in `Σ_{r∈ℤ} (−1)^r q^{r(5r−1)/2}` (`= (q², q³, q⁵; q⁵)_∞` by the
Jacobi triple product); `r(5r−1)/2 = n` forces `|r| ≤ n`, see `n25_hR1c_box`. -/
def n25_hR1c (n : ℕ) : ℤ :=
  ∑ r ∈ Icc (-(n : ℤ)) n, if r * (5 * r - 1) = 2 * n then (-1) ^ r.natAbs else 0

/-- The coefficient of `qⁿ` in `Σ_{r∈ℤ} (−1)^r q^{r(5r−3)/2}` (`= (q, q⁴, q⁵; q⁵)_∞` by the
Jacobi triple product); `r(5r−3)/2 = n` forces `|r| ≤ n`, see `n25_hR2c_box`. -/
def n25_hR2c (n : ℕ) : ℤ :=
  ∑ r ∈ Icc (-(n : ℤ)) n, if r * (5 * r - 3) = 2 * n then (-1) ^ r.natAbs else 0

/-- The box `|r| ≤ n` in `n25_hR1c` loses nothing. -/
theorem n25_hR1c_box {n B : ℕ} (hB : n ≤ B) :
    ∑ r ∈ Icc (-(B : ℤ)) B, (if r * (5 * r - 1) = 2 * n then (-1 : ℤ) ^ r.natAbs else 0) =
      n25_hR1c n := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun r _ hr ↦ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hr
  rw [ite_eq_right]
  intro h
  rcases hr with hr | hr
  · nlinarith [mul_nonneg (show 0 ≤ -r - 1 by omega) (show 0 ≤ -r by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ r - 1 by omega) (show 0 ≤ r by omega)]

/-- The box `|r| ≤ n` in `n25_hR2c` loses nothing. -/
theorem n25_hR2c_box {n B : ℕ} (hB : n ≤ B) :
    ∑ r ∈ Icc (-(B : ℤ)) B, (if r * (5 * r - 3) = 2 * n then (-1 : ℤ) ^ r.natAbs else 0) =
      n25_hR2c n := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun r _ hr ↦ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hr
  rw [ite_eq_right]
  intro h
  rcases hr with hr | hr
  · nlinarith [mul_nonneg (show 0 ≤ -r - 1 by omega) (show 0 ≤ -r by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ r - 1 by omega) (show 0 ≤ r by omega)]

/-- `θ₄(0, q) = Σ_{k∈ℤ} (−1)^k q^{k²}`. -/
def n25_hθ4 : ℤ⟦X⟧ := PowerSeries.mk n25_θ4c

/-- `θ₃(0, q) = Σ_{k∈ℤ} q^{k²}`. -/
def n25_hθ3 : ℤ⟦X⟧ := PowerSeries.mk n25_θ3c

/-- `θ₃(0, q^d)`. -/
def n25_hθ3d (d : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (n25_hdil d n25_θ3c)

/-- `ψ(q) = Σ_{j≥0} q^{j(j+1)/2}`. -/
def n25_hψ : ℤ⟦X⟧ := PowerSeries.mk n25_hpsic

/-- `ψ(q^d)`. -/
def n25_hψd (d : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (n25_hdil d n25_hpsic)

/-- `R₁ = Σ_{r∈ℤ} (−1)^r q^{r(5r−1)/2}` (`= (q², q³, q⁵; q⁵)_∞`). -/
def n25_hR1 : ℤ⟦X⟧ := PowerSeries.mk n25_hR1c

/-- `R₂ = Σ_{r∈ℤ} (−1)^r q^{r(5r−3)/2}` (`= (q, q⁴, q⁵; q⁵)_∞`). -/
def n25_hR2 : ℤ⟦X⟧ := PowerSeries.mk n25_hR2c

/-- The `8`-dissection component `Φ_r(q) = Σ_k c(φ₁₀; 8k + r) q^k`. -/
noncomputable def n25_hΦ (r : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ n25_cφ (8 * k + r)

/-- The `8`-dissection component `Ψ_r(q) = Σ_k c(ψ₁₀; 8k + r) q^k`. -/
noncomputable def n25_hΨ (r : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ n25_cψ (8 * k + r)

/-- "`F = G` as soon as the coefficients of `q^k`, `k ≤ B`, agree." -/
def n25_hVal (B : ℕ) (F G : ℤ⟦X⟧) : Prop := (∀ k ≤ B, coeff k F = coeff k G) → F = G

/-- **The modular step of v245 Theorem 265** as a hypothesis: each of the ten identities
`θ₄²·Φ_r = (theta product)·R₁`, `θ₄²·Ψ_r = (theta product)·R₂` holds as soon as the
coefficients of `q^k`, `k ≤ 54`, of its two sides agree. (`docs/addendum-v245.md` §3, Steps 1–3
of the proof of Theorem 265: `q^{(5r±1)/40}θ₄(τ)⁶` times the difference of the two sides is a
holomorphic modular form `Δ_r` of weight `9/2` on `Γ = Γ₀(40) ∩ {d ≡ ±1 (mod 5)}`, holomorphic
at the cusps, by v245 Lemma P332, Zwegers's indefinite theta functions (S. Zwegers, *Mock theta
functions*, thesis, Utrecht 2002, Theorem 2.6) and Shimura's transformation laws for theta
series (*Ann. of Math.* 97 (1973), Prop. 2.1); `Γ` has index `144` in `PSL₂(ℤ)` and cusp width
`1` at `∞`, so by the valence formula `ord_∞ Δ_r ≤ (9/2)·144/12 = 54` unless `Δ_r = 0`. Not
formalised.) -/
def n25_HypVal265 : Prop :=
  (n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΦ 0) (n25_hθ3 ^ 2 * n25_hR1) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΦ 2) (2 * n25_hψd 2 * n25_hθ3 * n25_hR1) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΦ 4) (4 * n25_hψd 2 ^ 2 * n25_hR1) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΦ 1) (2 * n25_hψ * n25_hθ3d 2 * n25_hR1) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΦ 5) (4 * n25_hψ * n25_hψd 4 * n25_hR1)) ∧
  (n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΨ 2) (n25_hθ3 ^ 2 * n25_hR2) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΨ 4) (2 * n25_hψd 2 * n25_hθ3 * n25_hR2) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΨ 6) (4 * n25_hψd 2 ^ 2 * n25_hR2) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΨ 3) (2 * n25_hψ * n25_hθ3d 2 * n25_hR2) ∧
    n25_hVal 54 (n25_hθ4 ^ 2 * n25_hΨ 7) (4 * n25_hψ * n25_hψd 4 * n25_hR2))

/-! ## The list model of the series -/

/-- `n25_hpsic n` as a list sum. -/
def n25_hpsim (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun j ↦ if j * (j + 1) = 2 * n then (1 : ℤ) else 0).sum

/-- `n25_hR1c n` as a list sum. -/
def n25_hR1m (n : ℕ) : ℤ :=
  ((List.range (2 * n + 1)).map fun i : ℕ ↦
    if (-(n : ℤ) + i) * (5 * (-(n : ℤ) + i) - 1) = 2 * n then
      (-1 : ℤ) ^ (-(n : ℤ) + i).natAbs else 0).sum

/-- `n25_hR2c n` as a list sum. -/
def n25_hR2m (n : ℕ) : ℤ :=
  ((List.range (2 * n + 1)).map fun i : ℕ ↦
    if (-(n : ℤ) + i) * (5 * (-(n : ℤ) + i) - 3) = 2 * n then
      (-1 : ℤ) ^ (-(n : ℤ) + i).natAbs else 0).sum

theorem n25_hpsim_eq (n : ℕ) : n25_hpsic n = n25_hpsim n := (n25_hsum_range _ _).symm

theorem n25_hR1m_eq (n : ℕ) : n25_hR1c n = n25_hR1m n := by
  have h : Icc (-(n : ℤ)) (n : ℤ) = Icc (-(n : ℤ)) (-(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1) := by
    congr 1
    push_cast
    ring
  rw [n25_hR1c, h, n25_hsum_Icc]
  rfl

theorem n25_hR2m_eq (n : ℕ) : n25_hR2c n = n25_hR2m n := by
  have h : Icc (-(n : ℤ)) (n : ℤ) = Icc (-(n : ℤ)) (-(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1) := by
    congr 1
    push_cast
    ring
  rw [n25_hR2c, h, n25_hsum_Icc]
  rfl

/-- The list of the `θ₃(q²)[n]`, `n < 55`. -/
def n25_hθ32L : List ℤ := (List.range 55).map (n25_hdil 2 n25_hθ3m)

/-- The list of the `ψ(q)[n]`, `n < 55`. -/
def n25_hψL : List ℤ := (List.range 55).map n25_hpsim

/-- The list of the `ψ(q²)[n]`, `n < 55`. -/
def n25_hψ2L : List ℤ := (List.range 55).map (n25_hdil 2 n25_hpsim)

/-- The list of the `ψ(q⁴)[n]`, `n < 55`. -/
def n25_hψ4L : List ℤ := (List.range 55).map (n25_hdil 4 n25_hpsim)

/-- The list of the `R₁[n]`, `n < 55`. -/
def n25_hR1L : List ℤ := (List.range 55).map n25_hR1m

/-- The list of the `R₂[n]`, `n < 55`. -/
def n25_hR2L : List ℤ := (List.range 55).map n25_hR2m

/-- The list of the `c(φ₁₀; 8k + r)`, `k < 55`. -/
def n25_hΦL (r : ℕ) : List ℤ :=
  (List.range 55).map fun k ↦ (n25_hphiL 440 29).getD (8 * k + r) 0

/-- The list of the `c(ψ₁₀; 8k + r)`, `k < 55`. -/
def n25_hΨL (r : ℕ) : List ℤ :=
  (List.range 55).map fun k ↦ (n25_hpsiL 440 28).getD (8 * k + r) 0

theorem n25_hθ32L_spec : n25_hEqTo 55 (n25_hθ3d 2) (n25_hPS n25_hθ32L) :=
  n25_hEqTo_mk fun n _ ↦ by simp only [n25_hdil, n25_hθ3m_eq]

theorem n25_hψL_spec : n25_hEqTo 55 n25_hψ (n25_hPS n25_hψL) :=
  n25_hEqTo_mk fun n _ ↦ n25_hpsim_eq n

theorem n25_hψ2L_spec : n25_hEqTo 55 (n25_hψd 2) (n25_hPS n25_hψ2L) :=
  n25_hEqTo_mk fun n _ ↦ by simp only [n25_hdil, n25_hpsim_eq]

theorem n25_hψ4L_spec : n25_hEqTo 55 (n25_hψd 4) (n25_hPS n25_hψ4L) :=
  n25_hEqTo_mk fun n _ ↦ by simp only [n25_hdil, n25_hpsim_eq]

theorem n25_hR1L_spec : n25_hEqTo 55 n25_hR1 (n25_hPS n25_hR1L) :=
  n25_hEqTo_mk fun n _ ↦ n25_hR1m_eq n

theorem n25_hR2L_spec : n25_hEqTo 55 n25_hR2 (n25_hPS n25_hR2L) :=
  n25_hEqTo_mk fun n _ ↦ n25_hR2m_eq n

theorem n25_hΦL_spec {r : ℕ} (hr : r ≤ 7) : n25_hEqTo 55 (n25_hΦ r) (n25_hPS (n25_hΦL r)) :=
  n25_hEqTo_mk fun k hk ↦ n25_hcφ_eq (N := 440) (J := 29) (by norm_num) (by omega)

theorem n25_hΨL_spec {r : ℕ} (hr : r ≤ 7) : n25_hEqTo 55 (n25_hΨ r) (n25_hPS (n25_hΨL r)) :=
  n25_hEqTo_mk fun k hk ↦ n25_hcψ_eq (N := 440) (J := 28) (by norm_num) (by omega)

theorem n25_hPS_two : n25_hPS [2] = 2 := by
  rw [n25_hPS_const]
  rfl

theorem n25_hPS_four : n25_hPS [4] = 4 := by
  rw [n25_hPS_const]
  rfl

/-- The list of `θ₄²·F` for the list `l` of `F`. -/
def n25_hlhsL (l : List ℤ) : List ℤ := n25_hmul (n25_hmul (n25_hθ4L 55) (n25_hθ4L 55)) l

/-- The list of `θ₃²·R`. -/
def n25_hrAL (R : List ℤ) : List ℤ := n25_hmul (n25_hmul (n25_hθ3L 55) (n25_hθ3L 55)) R

/-- The list of `2ψ(q²)θ₃·R`. -/
def n25_hrBL (R : List ℤ) : List ℤ :=
  n25_hmul (n25_hmul (n25_hmul [2] n25_hψ2L) (n25_hθ3L 55)) R

/-- The list of `4ψ(q²)²·R`. -/
def n25_hrCL (R : List ℤ) : List ℤ :=
  n25_hmul (n25_hmul [4] (n25_hmul n25_hψ2L n25_hψ2L)) R

/-- The list of `2ψ(q)θ₃(q²)·R`. -/
def n25_hrDL (R : List ℤ) : List ℤ := n25_hmul (n25_hmul (n25_hmul [2] n25_hψL) n25_hθ32L) R

/-- The list of `4ψ(q)ψ(q⁴)·R`. -/
def n25_hrEL (R : List ℤ) : List ℤ := n25_hmul (n25_hmul (n25_hmul [4] n25_hψL) n25_hψ4L) R

theorem n25_hlhsL_spec {F : ℤ⟦X⟧} {l : List ℤ} (h : n25_hEqTo 55 F (n25_hPS l)) :
    n25_hEqTo 55 (n25_hθ4 ^ 2 * F) (n25_hPS (n25_hlhsL l)) := by
  rw [n25_hlhsL, n25_hPS_hmul, n25_hPS_hmul, pow_two]
  exact n25_hEqTo_mul (n25_hEqTo_mul (n25_hθ4L_spec 55) (n25_hθ4L_spec 55)) h

theorem n25_hrAL_spec {R : ℤ⟦X⟧} {l : List ℤ} (h : n25_hEqTo 55 R (n25_hPS l)) :
    n25_hEqTo 55 (n25_hθ3 ^ 2 * R) (n25_hPS (n25_hrAL l)) := by
  rw [n25_hrAL, n25_hPS_hmul, n25_hPS_hmul, pow_two]
  exact n25_hEqTo_mul (n25_hEqTo_mul (n25_hθ3L_spec 55) (n25_hθ3L_spec 55)) h

theorem n25_hrBL_spec {R : ℤ⟦X⟧} {l : List ℤ} (h : n25_hEqTo 55 R (n25_hPS l)) :
    n25_hEqTo 55 (2 * n25_hψd 2 * n25_hθ3 * R) (n25_hPS (n25_hrBL l)) := by
  rw [n25_hrBL, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_two]
  exact n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_refl 55 2) n25_hψ2L_spec)
    (n25_hθ3L_spec 55)) h

theorem n25_hrCL_spec {R : ℤ⟦X⟧} {l : List ℤ} (h : n25_hEqTo 55 R (n25_hPS l)) :
    n25_hEqTo 55 (4 * n25_hψd 2 ^ 2 * R) (n25_hPS (n25_hrCL l)) := by
  rw [n25_hrCL, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_four, pow_two]
  exact n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_refl 55 4)
    (n25_hEqTo_mul n25_hψ2L_spec n25_hψ2L_spec)) h

theorem n25_hrDL_spec {R : ℤ⟦X⟧} {l : List ℤ} (h : n25_hEqTo 55 R (n25_hPS l)) :
    n25_hEqTo 55 (2 * n25_hψ * n25_hθ3d 2 * R) (n25_hPS (n25_hrDL l)) := by
  rw [n25_hrDL, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_two]
  exact n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_refl 55 2) n25_hψL_spec)
    n25_hθ32L_spec) h

theorem n25_hrEL_spec {R : ℤ⟦X⟧} {l : List ℤ} (h : n25_hEqTo 55 R (n25_hPS l)) :
    n25_hEqTo 55 (4 * n25_hψ * n25_hψd 4 * R) (n25_hPS (n25_hrEL l)) := by
  rw [n25_hrEL, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_hmul, n25_hPS_four]
  exact n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_mul (n25_hEqTo_refl 55 4) n25_hψL_spec)
    n25_hψ4L_spec) h

/-! ## The finite checks -/

/-- The kernel computation: the coefficients of `q^k`, `k ≤ 54`, of the two sides of the ten
identities. -/
theorem n25_hcheck265 :
    ((n25_hlhsL (n25_hΦL 0)).take 55 = (n25_hrAL n25_hR1L).take 55 ∧
      (n25_hlhsL (n25_hΦL 2)).take 55 = (n25_hrBL n25_hR1L).take 55 ∧
      (n25_hlhsL (n25_hΦL 4)).take 55 = (n25_hrCL n25_hR1L).take 55 ∧
      (n25_hlhsL (n25_hΦL 1)).take 55 = (n25_hrDL n25_hR1L).take 55 ∧
      (n25_hlhsL (n25_hΦL 5)).take 55 = (n25_hrEL n25_hR1L).take 55) ∧
    ((n25_hlhsL (n25_hΨL 2)).take 55 = (n25_hrAL n25_hR2L).take 55 ∧
      (n25_hlhsL (n25_hΨL 4)).take 55 = (n25_hrBL n25_hR2L).take 55 ∧
      (n25_hlhsL (n25_hΨL 6)).take 55 = (n25_hrCL n25_hR2L).take 55 ∧
      (n25_hlhsL (n25_hΨL 3)).take 55 = (n25_hrDL n25_hR2L).take 55 ∧
      (n25_hlhsL (n25_hΨL 7)).take 55 = (n25_hrEL n25_hR2L).take 55) := by
  decide +kernel

/-- The ten identities modulo `q^55` (no hypothesis). -/
theorem n25_hfin265 :
    (n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΦ 0) (n25_hθ3 ^ 2 * n25_hR1) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΦ 2) (2 * n25_hψd 2 * n25_hθ3 * n25_hR1) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΦ 4) (4 * n25_hψd 2 ^ 2 * n25_hR1) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΦ 1) (2 * n25_hψ * n25_hθ3d 2 * n25_hR1) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΦ 5) (4 * n25_hψ * n25_hψd 4 * n25_hR1)) ∧
    (n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΨ 2) (n25_hθ3 ^ 2 * n25_hR2) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΨ 4) (2 * n25_hψd 2 * n25_hθ3 * n25_hR2) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΨ 6) (4 * n25_hψd 2 ^ 2 * n25_hR2) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΨ 3) (2 * n25_hψ * n25_hθ3d 2 * n25_hR2) ∧
      n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΨ 7) (4 * n25_hψ * n25_hψd 4 * n25_hR2)) := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, d1, d2, d3, d4, d5⟩ := n25_hcheck265
  have hφ := fun {r : ℕ} (hr : r ≤ 7) ↦ n25_hlhsL_spec (n25_hΦL_spec hr)
  have hψ := fun {r : ℕ} (hr : r ≤ 7) ↦ n25_hlhsL_spec (n25_hΨL_spec hr)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact n25_hEqTo_check (hφ (by norm_num)) (n25_hrAL_spec n25_hR1L_spec) c1
  · exact n25_hEqTo_check (hφ (by norm_num)) (n25_hrBL_spec n25_hR1L_spec) c2
  · exact n25_hEqTo_check (hφ (by norm_num)) (n25_hrCL_spec n25_hR1L_spec) c3
  · exact n25_hEqTo_check (hφ (by norm_num)) (n25_hrDL_spec n25_hR1L_spec) c4
  · exact n25_hEqTo_check (hφ (by norm_num)) (n25_hrEL_spec n25_hR1L_spec) c5
  · exact n25_hEqTo_check (hψ (by norm_num)) (n25_hrAL_spec n25_hR2L_spec) d1
  · exact n25_hEqTo_check (hψ (by norm_num)) (n25_hrBL_spec n25_hR2L_spec) d2
  · exact n25_hEqTo_check (hψ (by norm_num)) (n25_hrCL_spec n25_hR2L_spec) d3
  · exact n25_hEqTo_check (hψ (by norm_num)) (n25_hrDL_spec n25_hR2L_spec) d4
  · exact n25_hEqTo_check (hψ (by norm_num)) (n25_hrEL_spec n25_hR2L_spec) d5

theorem n25_hVal_of {F G : ℤ⟦X⟧} (h : n25_hVal 54 F G) (h' : n25_hEqTo 55 F G) : F = G :=
  h fun k hk ↦ h' k (by omega)

/-- **v245 Theorem 265**, given the modular step, cleared of the denominator `θ₄²`: in `ℤ[[q]]`,
`θ₄²Φ₀ = θ₃²R₁`, `θ₄²Φ₂ = 2ψ(q²)θ₃R₁`, `θ₄²Φ₄ = 4ψ(q²)²R₁`, `θ₄²Φ₁ = 2ψ(q)θ₃(q²)R₁`,
`θ₄²Φ₅ = 4ψ(q)ψ(q⁴)R₁` and `θ₄²Ψ₂ = θ₃²R₂`, `θ₄²Ψ₄ = 2ψ(q²)θ₃R₂`, `θ₄²Ψ₆ = 4ψ(q²)²R₂`,
`θ₄²Ψ₃ = 2ψ(q)θ₃(q²)R₂`, `θ₄²Ψ₇ = 4ψ(q)ψ(q⁴)R₂`.

Scope: the ten identities of the text as equalities in `ℤ⟦X⟧`, multiplied by `θ₄(0, q)²`;
`θ₄ = n25_hθ4` is a unit of `ℤ⟦X⟧` (`n25_hθ4_isUnit`), so this is equivalent to the quotient form
of the text, which is `n25_htheorem265_quot`. `n25_hΦ r`, `n25_hΨ r` are the series of the
`c(φ₁₀; 8k + r)`, `c(ψ₁₀; 8k + r)` (`n25_cφ`, `n25_cψ`); `θ₃`, `θ₄`, `ψ(q) = Σ_{j≥0} q^{j(j+1)/2}`
and their dilations `θ₃(q²)`, `ψ(q²)`, `ψ(q⁴)` are given by their coefficient sequences. `R₁`,
`R₂` are defined as the theta series `Σ_{r∈ℤ} (−1)^r q^{r(5r−1)/2}`, `Σ_{r∈ℤ} (−1)^r q^{r(5r−3)/2}`
(the text's `q^{−1/40}R₁(τ)`, `q^{−9/40}R₂(τ)`); that these are the products
`(q², q³, q⁵; q⁵)_∞`, `(q, q⁴, q⁵; q⁵)_∞` (Jacobi triple product) is not part of the statement.
The modular part of the proof (Steps 1–3 of the text: Zwegers's completion, the support of the
shadow, the multipliers and the valence formula on `Γ`, bound `54`) is the hypothesis
`n25_HypVal265`, "agreement of the coefficients of `q^k`, `k ≤ 54`, implies equality", for each
of the ten identities; it is not formalised. The check of these coefficients, which the text
does numerically (to `q^300`), is proved here: the `c(φ₁₀; n)`, `c(ψ₁₀; n)`, `n ≤ 439`, are
computed from the definition of `n25_phi10`, `n25_psi10` and both sides are compared in the
kernel (`n25_hcheck265`, `n25_hfin265`).

[formalises: v245 Theorem 265 (given the valence formula step)] -/
theorem n25_theorem265 (h : n25_HypVal265) :
    (n25_hθ4 ^ 2 * n25_hΦ 0 = n25_hθ3 ^ 2 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 2 = 2 * n25_hψd 2 * n25_hθ3 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 4 = 4 * n25_hψd 2 ^ 2 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 1 = 2 * n25_hψ * n25_hθ3d 2 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 5 = 4 * n25_hψ * n25_hψd 4 * n25_hR1) ∧
    (n25_hθ4 ^ 2 * n25_hΨ 2 = n25_hθ3 ^ 2 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 4 = 2 * n25_hψd 2 * n25_hθ3 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 6 = 4 * n25_hψd 2 ^ 2 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 3 = 2 * n25_hψ * n25_hθ3d 2 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 7 = 4 * n25_hψ * n25_hψd 4 * n25_hR2) := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2, b3, b4, b5⟩ := h
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, d1, d2, d3, d4, d5⟩ := n25_hfin265
  exact ⟨⟨n25_hVal_of a1 c1, n25_hVal_of a2 c2, n25_hVal_of a3 c3, n25_hVal_of a4 c4,
    n25_hVal_of a5 c5⟩, n25_hVal_of b1 d1, n25_hVal_of b2 d2, n25_hVal_of b3 d3,
    n25_hVal_of b4 d4, n25_hVal_of b5 d5⟩

/-! ## The quotient form -/

/-- `θ₄(0, q)` is a unit of `ℤ⟦X⟧` (constant term `1`). -/
theorem n25_hθ4_isUnit : IsUnit n25_hθ4 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, n25_hθ4,
    coeff_mk]
  exact isUnit_one

theorem n25_hquot {U F G : ℤ⟦X⟧} (hU : n25_hθ4 * U = 1) (h : n25_hθ4 ^ 2 * F = G) :
    F = U ^ 2 * G := by
  rw [← h]
  calc F = (n25_hθ4 * U) ^ 2 * F := by rw [hU, one_pow, one_mul]
    _ = U ^ 2 * (n25_hθ4 ^ 2 * F) := by ring

/-- v245 Theorem 265, given the modular step, in the quotient form of the text: with the
inverse `U = 1/θ₄(0, q)` in `ℤ⟦X⟧`, `Φ₀ = U²·θ₃²R₁`, `Φ₂ = U²·2ψ(q²)θ₃R₁`, `Φ₄ = U²·4ψ(q²)²R₁`,
`Φ₁ = U²·2ψ(q)θ₃(q²)R₁`, `Φ₅ = U²·4ψ(q)ψ(q⁴)R₁`, and the same for `Ψ₂, Ψ₄, Ψ₆, Ψ₃, Ψ₇` with
`R₂`. -/
theorem n25_htheorem265_quot (h : n25_HypVal265) :
    ∃ U : ℤ⟦X⟧, n25_hθ4 * U = 1 ∧
      (n25_hΦ 0 = U ^ 2 * (n25_hθ3 ^ 2 * n25_hR1) ∧
        n25_hΦ 2 = U ^ 2 * (2 * n25_hψd 2 * n25_hθ3 * n25_hR1) ∧
        n25_hΦ 4 = U ^ 2 * (4 * n25_hψd 2 ^ 2 * n25_hR1) ∧
        n25_hΦ 1 = U ^ 2 * (2 * n25_hψ * n25_hθ3d 2 * n25_hR1) ∧
        n25_hΦ 5 = U ^ 2 * (4 * n25_hψ * n25_hψd 4 * n25_hR1)) ∧
      (n25_hΨ 2 = U ^ 2 * (n25_hθ3 ^ 2 * n25_hR2) ∧
        n25_hΨ 4 = U ^ 2 * (2 * n25_hψd 2 * n25_hθ3 * n25_hR2) ∧
        n25_hΨ 6 = U ^ 2 * (4 * n25_hψd 2 ^ 2 * n25_hR2) ∧
        n25_hΨ 3 = U ^ 2 * (2 * n25_hψ * n25_hθ3d 2 * n25_hR2) ∧
        n25_hΨ 7 = U ^ 2 * (4 * n25_hψ * n25_hψd 4 * n25_hR2)) := by
  obtain ⟨U, hU⟩ := n25_hθ4_isUnit.exists_right_inv
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2, b3, b4, b5⟩ := n25_theorem265 h
  exact ⟨U, hU, ⟨n25_hquot hU a1, n25_hquot hU a2, n25_hquot hU a3, n25_hquot hU a4,
    n25_hquot hU a5⟩, n25_hquot hU b1, n25_hquot hU b2, n25_hquot hU b3, n25_hquot hU b4,
    n25_hquot hU b5⟩

end MockTheta.N25
