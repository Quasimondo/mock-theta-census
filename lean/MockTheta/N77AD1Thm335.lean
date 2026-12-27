module

public import MockTheta.N77AD1Thm335c
import Mathlib.Tactic

/-!
# v288 Theorem 335 (1), (2): `H(x; 1/q)`, `𝒞₁(1/q)`, `𝒞₂(1/q)`, given BFR (4.6)

BFR Theorem 4.2 `(4.6)`, `g₂,₁(w; 1/q) = −w⁻²ψ₃(w; q) − w⁻¹ + S₄(w; q)`, is not formalised (the
paper is not in the repository); it is a hypothesis here, used only at the points named in each
statement. Everything else is proved: Lemma P408 (2) (`n77_ad1_lemmaP408_two`), the symmetry
`H(x⁻¹; p) = H(x; p)` (`n77_ad1_H_inv`), and the termwise evaluations at `x = ±ω, ±ω²`.

In (2) the text takes real parts for `q ∈ (0, 1)` and continues analytically; here, instead, the
formula of (1) is averaged over `x` and `x⁻¹` (`ω` and `ω²`), which works for all `0 < |q| < 1`.
The companions `𝒞₁⁽²⁾, 𝒞₂⁽²⁾` need no hypothesis (Lemma P408).
`Ψ₃, Ψ₄` are taken in their pentagonal forms `1 − Σ_{n≥1} (±1)ⁿq^{(3n²−n)/2}(1 − qⁿ)`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

/-! ### Definitions -/

/-- BFR's partial theta function `ψ₃(w; q) = Σ_{n≥0} (−1)^{n+1}w^{2n+1}q^{n²}`. -/
def n77_ad1_psi3 (w q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ (n + 1) * w ^ (2 * n + 1) * q ^ (n ^ 2)

/-- The pentagonal number `(3n² − n)/2`. -/
def n77_ad1_pent (n : ℕ) : ℕ := (3 * n ^ 2 - n) / 2

/-- BFR's `ψ₄(w; q) = Σ_{n≥1} w^{3n−2}q^{(3n²−n)/2}(1 − wqⁿ)`, the index shifted by one. -/
def n77_ad1_psi4 (w q : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ (3 * n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - w * q ^ (n + 1))

/-- `S₄(w; q) = (−q; q)_∞/((wq; q)_∞(w⁻¹; q)_∞)·ψ₄(w; q)`. -/
def n77_ad1_S4 (w q : ℂ) : ℂ := (-q; q)_∞ / ((w * q; q)_∞ * (w⁻¹; q)_∞) * n77_ad1_psi4 w q

/-- BFR Theorem 4.2 `(4.6)` at the point `w`: `g₂,₁(w; 1/q) = −w⁻²ψ₃(w; q) − w⁻¹ + S₄(w; q)`. -/
def n77_ad1_BFR46 (w q : ℂ) : Prop :=
  n77_ad1_g21 w q⁻¹ = -w⁻¹ ^ 2 * n77_ad1_psi3 w q - w⁻¹ + n77_ad1_S4 w q

/-- `(n/3)` for `n ∈ ℕ`. -/
def n77_ad1_chi3 (n : ℕ) : ℂ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- `F(q) = Σ_{n≥1} (−1)ⁿ(n/3)q^{n²}` (the `n = 0` term vanishes). -/
def n77_ad1_F (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * n77_ad1_chi3 n * q ^ (n ^ 2)

/-- `Ψ₃(q) = 1 − Σ_{n≥1} q^{(3n²−n)/2}(1 − qⁿ)`. -/
def n77_ad1_Psi3 (q : ℂ) : ℂ := 1 - ∑' n : ℕ, q ^ n77_ad1_pent (n + 1) * (1 - q ^ (n + 1))

/-- `Ψ₄(q) = 1 − Σ_{n≥1} (−1)ⁿq^{(3n²−n)/2}(1 − qⁿ)`. -/
def n77_ad1_Psi4 (q : ℂ) : ℂ :=
  1 - ∑' n : ℕ, (-1) ^ (n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - q ^ (n + 1))

/-! ### Theorem 335 (1) -/

/-- **v288 Theorem 335 (1)**: for `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`, given BFR (4.6) at `x`,
`H(x; 1/q) = (1 − x⁻¹) + (1 − x⁻²)ψ₃(x; q) + P·(x − x(1 + x)ψ₄(x; q))`,
with `P = (−q; q)_∞/((xq; q)_∞(q/x; q)_∞)`.
Scope: BFR Theorem 4.2 `(4.6)` is the hypothesis `h46`, at the point `x` only.
[formalises: v288 Theorem 335 (1, given BFR Theorem 4.2)] -/
theorem n77_ad1_thm335_one {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (h46 : n77_ad1_BFR46 x q) :
    n77_ad1_H x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q +
      n77_ad1_Pr x q * (x - x * (1 + x) * n77_ad1_psi4 x q) := by
  obtain ⟨-, -, -, -, -, -, e, -, -⟩ := n77_ad1_lemmaP408_two hq0 hq hx0 hx
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx 0 (by rw [zpow_zero]; linear_combination -h)
  have hP : (x⁻¹; q)_∞ = (1 - x⁻¹) * (q / x; q)_∞ := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq, div_eq_inv_mul]
  have hD := n77_ad1_Pr_ne hq0 hq hx0 hx
  obtain ⟨hD1, hD2⟩ := mul_ne_zero_iff.mp hD
  rw [e, h46, n77_ad1_S4, hP, n77_ad1_Pr]
  have hxi : 1 - x⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hx1; rw [eq_comm, inv_eq_one] at h; rw [h, sub_self]
  have hx1' : -1 + x ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
  have hx2 : x - 1 ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
  field_simp
  ring

/-! ### Termwise evaluations at `±ω, ±ω²` -/

lemma n77_ad1_pent_ge (n : ℕ) : n ≤ n77_ad1_pent (n + 1) := by
  rw [n77_ad1_pent, Nat.le_div_iff_mul_le two_pos]
  have : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

lemma n77_ad1_summable_psi3 {w q : ℂ} (hw : ‖w‖ = 1) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (-1) ^ (n + 1) * w ^ (2 * n + 1) * q ^ (n ^ 2)) := by
  refine n77_ad1_summable_of (C := 1) hq fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, hw, one_pow, one_pow,
    one_mul, one_mul, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow two_ne_zero n)

lemma n77_ad1_summable_psi4 {w q : ℂ} (hw : ‖w‖ = 1) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ w ^ (3 * n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - w * q ^ (n + 1))) := by
  refine n77_ad1_summable_of (C := 2) hq fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hw, one_pow, one_mul]
  have h1 : ‖1 - w * q ^ (n + 1)‖ ≤ 2 := by
    calc ‖1 - w * q ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖w * q ^ (n + 1)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one, norm_mul, norm_pow, hw, one_mul]
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hq.le
      _ = 2 := by norm_num
  have h2 : ‖q‖ ^ n77_ad1_pent (n + 1) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le (n77_ad1_pent_ge n)
  calc ‖q‖ ^ n77_ad1_pent (n + 1) * ‖1 - w * q ^ (n + 1)‖ ≤ ‖q‖ ^ n * 2 :=
        mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    _ = 2 * ‖q‖ ^ n := by ring

lemma n77_ad1_core3 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    (1 - (ω ^ 2) ^ 2) * ω ^ (2 * n + 1) + (1 - ω ^ 2) * (ω ^ 2) ^ (2 * n + 1) =
      3 * n77_ad1_chi3 n := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have e4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * h3
  rw [e4]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  have hm : (3 * k + r) % 3 = r := by omega
  rw [show ω ^ (2 * (3 * k + r) + 1) = (ω ^ 3) ^ (2 * k) * ω ^ (2 * r + 1) by ring,
    show (ω ^ 2) ^ (2 * (3 * k + r) + 1) = (ω ^ 3) ^ (4 * k) * ω ^ (4 * r + 2) by ring,
    n77_ad1_chi3, hm]
  simp only [h3, one_pow, one_mul]
  interval_cases r
  · norm_num; linear_combination (-ω * (ω - 1)) * hω
  · norm_num
    linear_combination (-ω ^ 6 + ω ^ 5 + ω ^ 4 - 2 * ω ^ 3 + 3 * ω - 3) * hω
  · norm_num
    linear_combination (-ω ^ 10 + ω ^ 9 + ω ^ 8 - 2 * ω ^ 7 + ω ^ 6 + ω ^ 5 - 3 * ω ^ 4 +
      3 * ω ^ 3 - 3 * ω + 3) * hω

lemma n77_ad1_pw {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ω ^ (3 * n + 1) = ω ∧ (ω ^ 2) ^ (3 * n + 1) = ω ^ 2 ∧
      (-ω) ^ (3 * n + 1) = (-1) ^ (n + 1) * ω ∧
      (-ω ^ 2) ^ (3 * n + 1) = (-1) ^ (n + 1) * ω ^ 2 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have p1 : ω ^ (3 * n + 1) = ω := by
    rw [show ω ^ (3 * n + 1) = (ω ^ 3) ^ n * ω by ring, h3, one_pow, one_mul]
  have p2 : (ω ^ 2) ^ (3 * n + 1) = ω ^ 2 := by
    rw [show (ω ^ 2) ^ (3 * n + 1) = (ω ^ 3) ^ (2 * n) * ω ^ 2 by ring, h3, one_pow, one_mul]
  have pn : ((-1 : ℂ)) ^ (3 * n + 1) = (-1) ^ (n + 1) := by
    rw [show 3 * n + 1 = 2 * n + (n + 1) by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  exact ⟨p1, p2, by rw [neg_pow, pn, p1], by rw [neg_pow, pn, p2]⟩

/-! ### Theorem 335 (2) -/

lemma n77_ad1_Pr_omega {q ω : ℂ} (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad1_Pr ω q = (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ ∧
      n77_ad1_Pr (-ω) q = (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ := by
  obtain ⟨hω0, -, hωi, -⟩ := n77_ad1_omega_facts hω
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hc := n77_ad1_poch_cube_inf hω q hq
  have hcn := n77_ad1_poch_cube_inf hω (-q) hq
  rw [show (-q) ^ 3 = -q ^ 3 by ring, show ω * -q = -ω * q by ring,
    show ω ^ 2 * -q = -ω ^ 2 * q by ring] at hcn
  have M := QSeries.AppellLerch.qPochhammerInf_mul_neg hq q
  have hQ1 : (q; q)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq
  have hQ3 : (q ^ 3; q ^ 3)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq3
  have hN : (-q; q)_∞ ≠ 0 := qPochhammerInf_neg_self_ne_zero hq
  have hN3 : (-q ^ 3; q ^ 3)_∞ ≠ 0 := qPochhammerInf_neg_self_ne_zero hq3
  have ep : q / ω = ω ^ 2 * q := by rw [div_eq_mul_inv, hωi]; ring
  have en : q / -ω = -ω ^ 2 * q := by rw [div_neg, ep]; ring
  refine ⟨?_, ?_⟩
  · rw [n77_ad1_Pr, ep, eq_div_iff hQ3, ← hc, ← M]
    have : (ω * q; q)_∞ * (ω ^ 2 * q; q)_∞ ≠ 0 := by
      intro h; apply hQ3; rw [← hc, h, zero_mul]
    rw [div_mul_eq_mul_div, div_eq_iff this]; ring
  · rw [n77_ad1_Pr, en, eq_div_iff hN3, ← hcn]
    have : (-ω * q; q)_∞ * (-ω ^ 2 * q; q)_∞ ≠ 0 := by
      intro h; apply hN3; rw [← hcn, h, zero_mul]
    rw [div_mul_eq_mul_div, div_eq_iff this]; ring

lemma n77_ad1_omega_sq_facts {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 ∧ (ω ^ 2)⁻¹ = ω ∧ ‖ω ^ 2‖ = 1 ∧ (∀ k : ℤ, ω ≠ q ^ k) ∧
      (∀ k : ℤ, ω ^ 2 ≠ q ^ k) ∧ (∀ k : ℤ, -ω ≠ q ^ k) ∧ (∀ k : ℤ, -ω ^ 2 ≠ q ^ k) := by
  obtain ⟨hω0, hω3, hωi, hn⟩ := n77_ad1_omega_facts hω
  have hω2 : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by linear_combination hω + ω * hω3
  refine ⟨hω2, by rw [← hωi, inv_inv], by rw [norm_pow, hn, one_pow], fun k h ↦ ?_, fun k h ↦ ?_,
    fun k h ↦ ?_, fun k h ↦ ?_⟩
  · exact n77_ad1_omega_notin hω hq0 hq 1 (Or.inl rfl) k (by rw [one_mul]; exact h)
  · exact n77_ad1_omega_notin hω2 hq0 hq 1 (Or.inl rfl) k (by rw [one_mul]; exact h)
  · exact n77_ad1_omega_notin hω hq0 hq (-1) (Or.inr rfl) k (by rw [neg_one_mul]; exact h)
  · exact n77_ad1_omega_notin hω2 hq0 hq (-1) (Or.inr rfl) k (by rw [neg_one_mul]; exact h)

/-- **v288 Theorem 335 (2)**, `𝒞₂`: for `0 < |q| < 1` and `ω² + ω + 1 = 0`, given BFR (4.6) at `ω`
and `ω²`, `𝒞₂(1/q) = H(ω; 1/q) = Σ_n qⁿ(q²; q²)_n/(q³; q³)_n` (convergent) and
`𝒞₂(1/q) = 3/2 − (3/2)F(q) − (1/2)(q²; q²)_∞/(q³; q³)_∞·(2 − Ψ₃(q))`. -/
theorem n77_ad1_thm335_C2 {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0)
    (h1 : n77_ad1_BFR46 ω q) (h2 : n77_ad1_BFR46 (ω ^ 2) q) :
    HasSum (fun n : ℕ ↦ q ^ n * (q ^ 2; q ^ 2)_n / (q ^ 3; q ^ 3)_n) (n77_ad1_H ω q⁻¹) ∧
    n77_ad1_H ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q -
      1 / 2 * ((q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞) * (2 - n77_ad1_Psi3 q) := by
  obtain ⟨hω0, -, hωi, hn⟩ := n77_ad1_omega_facts hω
  obtain ⟨-, hω2i, hn2, hpos, hpos2, -, -⟩ := n77_ad1_omega_sq_facts hq0 hq hω
  have ep : q / ω = ω ^ 2 * q := by rw [div_eq_mul_inv, hωi]; ring
  refine ⟨?_, ?_⟩
  · obtain ⟨-, hs, -⟩ := n77_ad1_lemmaP408_two hq0 hq hω0 hpos
    refine hs.congr_fun fun n ↦ ?_
    obtain ⟨h1p, h2p, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hω0 hpos
    have hc := n77_ad1_poch_cube hω q q n
    have hm := qPochhammer_mul_neg q q n
    have := h1p n; have h2n := h2p n
    have := QSeries.Analytic.qPochhammer_self_ne_zero hq n
    rw [ep] at h2n
    rw [n77_ad1_Hot, ep, ← hc, ← hm]
    field_simp
  have A1 := n77_ad1_thm335_one hq0 hq hω0 hpos h1
  have A2 := n77_ad1_thm335_one hq0 hq (pow_ne_zero 2 hω0) hpos2 h2
  rw [hωi] at A1
  rw [hω2i] at A2
  have hH : n77_ad1_H (ω ^ 2) q⁻¹ = n77_ad1_H ω q⁻¹ := by
    rw [← hωi]; exact n77_ad1_H_inv ω q⁻¹ (inv_ne_zero hq0) hω0
  have hPr : n77_ad1_Pr (ω ^ 2) q = n77_ad1_Pr ω q := by
    rw [n77_ad1_Pr, n77_ad1_Pr, show q / ω ^ 2 = ω * q by rw [div_eq_mul_inv, hω2i]; ring, ep]
    ring
  rw [hH, hPr] at A2
  -- the `ψ₃` terms
  have s1 := (n77_ad1_summable_psi3 hn hq).hasSum.mul_left (1 - (ω ^ 2) ^ 2)
  have s2 := (n77_ad1_summable_psi3 hn2 hq).hasSum.mul_left (1 - ω ^ 2)
  have hF := ((s1.add s2).div_const 3).neg
  have hF' : HasSum (fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * q ^ (n ^ 2))
      (-(((1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 ω q + (1 - ω ^ 2) * n77_ad1_psi3 (ω ^ 2) q) / 3)) := by
    refine hF.congr_fun fun n ↦ ?_
    have c := n77_ad1_core3 hω n
    have e : ((-1 : ℂ)) ^ (n + 1) = -(-1) ^ n := by rw [pow_succ]; ring
    linear_combination (q ^ (n ^ 2) * ((1 - (ω ^ 2) ^ 2) * ω ^ (2 * n + 1) +
      (1 - ω ^ 2) * (ω ^ 2) ^ (2 * n + 1)) / 3) * e + (-(-1) ^ n * q ^ (n ^ 2) / 3) * c
  have hψ3 : (1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 ω q + (1 - ω ^ 2) * n77_ad1_psi3 (ω ^ 2) q =
      -3 * n77_ad1_F q := by
    rw [n77_ad1_F, hF'.tsum_eq]; ring
  -- the `ψ₄` terms
  have s3 := (n77_ad1_summable_psi4 hn hq).hasSum.mul_left (ω * (1 + ω))
  have s4 := (n77_ad1_summable_psi4 hn2 hq).hasSum.mul_left (ω ^ 2 * (1 + ω ^ 2))
  have hP : HasSum (fun n : ℕ ↦ q ^ n77_ad1_pent (n + 1) * (1 - q ^ (n + 1)))
      (ω * (1 + ω) * n77_ad1_psi4 ω q + ω ^ 2 * (1 + ω ^ 2) * n77_ad1_psi4 (ω ^ 2) q) := by
    refine (s3.add s4).congr_fun fun n ↦ ?_
    obtain ⟨p1, p2, -, -⟩ := n77_ad1_pw hω n
    rw [p1, p2]
    linear_combination (q ^ n77_ad1_pent (n + 1) * (q ^ (n + 1) * ω ^ 6 - q ^ (n + 1) * ω ^ 5 +
      q ^ (n + 1) * ω ^ 4 + q ^ (n + 1) * ω - q ^ (n + 1) - ω ^ 4 + ω ^ 3 - ω ^ 2 - ω + 1)) * hω
  obtain ⟨hPv, -⟩ := n77_ad1_Pr_omega hq hω
  rw [n77_ad1_Psi3, hP.tsum_eq, ← hPv]
  linear_combination (A1 + A2 + hψ3 + (n77_ad1_Pr ω q - 1) * hω) / 2

/-- **v288 Theorem 335 (2)**, `𝒞₁`: for `0 < |q| < 1` and `ω² + ω + 1 = 0`, given BFR (4.6) at `−ω`
and `−ω²`, `𝒞₁(1/q) = H(−ω; 1/q) = Σ_n qⁿ(−q; q)_n²/(−q³; q³)_n` (convergent) and
`𝒞₁(1/q) = 1/2 + (3/2)F(q) + (1/2)(−q; q)_∞²/(−q³; q³)_∞·(3Ψ₄(q) − 2)`. -/
theorem n77_ad1_thm335_C1 {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0)
    (h1 : n77_ad1_BFR46 (-ω) q) (h2 : n77_ad1_BFR46 (-ω ^ 2) q) :
    HasSum (fun n : ℕ ↦ q ^ n * (-q; q)_n ^ 2 / (-q ^ 3; q ^ 3)_n) (n77_ad1_H (-ω) q⁻¹) ∧
    n77_ad1_H (-ω) q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q +
      1 / 2 * ((-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞) * (3 * n77_ad1_Psi4 q - 2) := by
  obtain ⟨hω0, -, hωi, hn⟩ := n77_ad1_omega_facts hω
  obtain ⟨-, hω2i, hn2, -, -, hneg, hneg2⟩ := n77_ad1_omega_sq_facts hq0 hq hω
  have hnω : ‖-ω‖ = 1 := by rw [norm_neg, hn]
  have hnω2 : ‖-ω ^ 2‖ = 1 := by rw [norm_neg, hn2]
  have hm0 : -ω ≠ 0 := neg_ne_zero.mpr hω0
  have hm20 : -ω ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hω0)
  have i1 : (-ω)⁻¹ = -ω ^ 2 := by rw [inv_neg, hωi]
  have i2 : (-ω ^ 2)⁻¹ = -ω := by rw [inv_neg, hω2i]
  have en : q / -ω = -ω ^ 2 * q := by rw [div_eq_mul_inv, i1]; ring
  refine ⟨?_, ?_⟩
  · obtain ⟨-, hs, -⟩ := n77_ad1_lemmaP408_two hq0 hq hm0 hneg
    refine hs.congr_fun fun n ↦ ?_
    obtain ⟨h1p, h2p, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hm0 hneg
    have hc := n77_ad1_poch_cube_neg hω q q n
    have := h1p n; have h2n := h2p n
    have := QSeries.Analytic.RogersFineZero.poch_tau_ne hq (by rwa [norm_neg]) n
    rw [en] at h2n
    rw [n77_ad1_Hot, en, ← hc]
    field_simp
  have A1 := n77_ad1_thm335_one hq0 hq hm0 hneg h1
  have A2 := n77_ad1_thm335_one hq0 hq hm20 hneg2 h2
  rw [i1, neg_sq] at A1
  rw [i2, neg_sq] at A2
  have hH : n77_ad1_H (-ω ^ 2) q⁻¹ = n77_ad1_H (-ω) q⁻¹ := by
    rw [← i1]; exact n77_ad1_H_inv (-ω) q⁻¹ (inv_ne_zero hq0) hm0
  have hPr : n77_ad1_Pr (-ω ^ 2) q = n77_ad1_Pr (-ω) q := by
    rw [n77_ad1_Pr, n77_ad1_Pr, show q / -ω ^ 2 = -ω * q by rw [div_eq_mul_inv, i2]; ring, en]
    ring
  rw [hH, hPr] at A2
  -- the `ψ₃` terms
  have s1 := (n77_ad1_summable_psi3 hnω hq).hasSum.mul_left (1 - (ω ^ 2) ^ 2)
  have s2 := (n77_ad1_summable_psi3 hnω2 hq).hasSum.mul_left (1 - ω ^ 2)
  have hF := (s1.add s2).div_const 3
  have hF' : HasSum (fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * q ^ (n ^ 2))
      (((1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 (-ω) q + (1 - ω ^ 2) * n77_ad1_psi3 (-ω ^ 2) q) / 3) := by
    refine hF.congr_fun fun n ↦ ?_
    have c := n77_ad1_core3 hω n
    have e : ((-1 : ℂ)) ^ (n + 1) = -(-1) ^ n := by rw [pow_succ]; ring
    have o : Odd (2 * n + 1) := ⟨n, by ring⟩
    rw [o.neg_pow, o.neg_pow]
    linear_combination (q ^ (n ^ 2) * ((1 - (ω ^ 2) ^ 2) * ω ^ (2 * n + 1) +
      (1 - ω ^ 2) * (ω ^ 2) ^ (2 * n + 1)) / 3) * e + (-(-1) ^ n * q ^ (n ^ 2) / 3) * c
  have hψ3 : (1 - (ω ^ 2) ^ 2) * n77_ad1_psi3 (-ω) q + (1 - ω ^ 2) * n77_ad1_psi3 (-ω ^ 2) q =
      3 * n77_ad1_F q := by
    rw [n77_ad1_F, hF'.tsum_eq]; ring
  -- the `ψ₄` terms
  have s3 := (n77_ad1_summable_psi4 hnω hq).hasSum.mul_left (-ω * (1 + -ω))
  have s4 := (n77_ad1_summable_psi4 hnω2 hq).hasSum.mul_left (-ω ^ 2 * (1 + -ω ^ 2))
  have hP : HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - q ^ (n + 1)))
      ((-ω * (1 + -ω) * n77_ad1_psi4 (-ω) q +
        -ω ^ 2 * (1 + -ω ^ 2) * n77_ad1_psi4 (-ω ^ 2) q) / 3) := by
    refine ((s3.add s4).div_const 3).congr_fun fun n ↦ ?_
    obtain ⟨-, -, p3, p4⟩ := n77_ad1_pw hω n
    rw [p3, p4]
    linear_combination (-(q ^ n77_ad1_pent (n + 1) * (-1) ^ (n + 1) *
      (q ^ (n + 1) * ω ^ 6 - q ^ (n + 1) * ω ^ 5 - q ^ (n + 1) * ω ^ 4 + 2 * q ^ (n + 1) * ω ^ 3 -
        3 * q ^ (n + 1) * ω + 3 * q ^ (n + 1) + ω ^ 4 - ω ^ 3 - ω ^ 2 + 3 * ω - 3)) / 3) * hω
  obtain ⟨-, hPv⟩ := n77_ad1_Pr_omega hq hω
  rw [n77_ad1_Psi4, hP.tsum_eq, ← hPv]
  linear_combination (A1 + A2 + hψ3 + (1 - n77_ad1_Pr (-ω) q) * hω) / 2

/-! ### The companions `𝒞₁⁽²⁾, 𝒞₂⁽²⁾` -/

/-- `𝒞₁⁽²⁾(p) = 2 + 3Σ_{n≥1} p^{n(n+1)/2}(−p; p)_{n−1}(−p; p)_n/(−p³; p³)_n` (index shifted). -/
def n77_ad1_C1two (p : ℂ) : ℂ :=
  2 + 3 * ∑' n : ℕ, p ^ (n + 1 + 1).choose 2 * (-p; p)_n * (-p; p)_(n + 1) / (-p ^ 3; p ^ 3)_(n + 1)

/-- `𝒞₂⁽²⁾(p) = 2 + Σ_{n≥1} p^{n(n+1)/2}(p²; p²)_{n−1}(1 − pⁿ)/(p³; p³)_n` (index shifted). -/
def n77_ad1_C2two (p : ℂ) : ℂ :=
  2 + ∑' n : ℕ, p ^ (n + 1 + 1).choose 2 * (p ^ 2; p ^ 2)_n * (1 - p ^ (n + 1)) /
    (p ^ 3; p ^ 3)_(n + 1)

lemma n77_ad1_neg_one_notin {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : ∀ k : ℤ, (-1 : ℂ) ≠ q ^ k := by
  intro k h
  have hn' : ‖q ^ k‖ = 1 := by rw [← h, norm_neg, norm_one]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [norm_zpow] at hn'
    have : 1 < ‖q‖ ^ k := one_lt_zpow_of_neg₀ (norm_pos_iff.mpr hq0) hq hk
    linarith
  · rw [zpow_zero] at h; norm_num at h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [zpow_natCast, norm_pow] at hn'
    have : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith

lemma n77_ad1_H2_C1two {p ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hO : Summable (n77_ad1_Ot (-ω) p))
    (hN : ∀ n, (-p; p)_n ≠ 0) (hA : ∀ n, (-ω * p; p)_n ≠ 0) (hB : ∀ n, (p / -ω; p)_n ≠ 0) :
    n77_ad1_H2 (-ω) p = n77_ad1_C1two p := by
  obtain ⟨hω0, -, hωi, -⟩ := n77_ad1_omega_facts hω
  have en : p / -ω = -ω ^ 2 * p := by rw [div_neg, div_eq_mul_inv, hωi]; ring
  have hm0 : -ω ≠ 0 := neg_ne_zero.mpr hω0
  have hc1 : (1 + -ω) ^ 2 / (2 * -ω) = 3 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hm0)]; linear_combination hω
  have hc2 : (1 - -ω) ^ 2 / (2 * -ω) = -1 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hm0)]; linear_combination hω
  have ht : ∀ n : ℕ, n77_ad1_Ot (-ω) p (n + 1) = 2 * (p ^ (n + 1 + 1).choose 2 * (-p; p)_n *
      (-p; p)_(n + 1) / (-p ^ 3; p ^ 3)_(n + 1)) := by
    intro n
    have hc := n77_ad1_poch_cube_neg hω p p (n + 1)
    have h1 := hA (n + 1); have h2 := hB (n + 1); have h3 := hN (n + 1)
    rw [en] at h2
    rw [n77_ad1_Ot, en, ← hc, qPochhammer_succ, show (-1 : ℂ) * p = -p by ring]
    field_simp
    ring
  rw [n77_ad1_H2, n77_ad1_O2, hO.tsum_eq_zero_add, hc1, hc2, n77_ad1_C1two]
  simp only [ht]
  rw [tsum_mul_left]
  simp [n77_ad1_Ot]
  ring

lemma n77_ad1_H2_C2two {p ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hO : Summable (n77_ad1_Ot ω p))
    (hP : ∀ n, (p; p)_n ≠ 0) (hA : ∀ n, (ω * p; p)_n ≠ 0) (hB : ∀ n, (p / ω; p)_n ≠ 0) :
    n77_ad1_H2 ω p = n77_ad1_C2two p := by
  obtain ⟨hω0, -, hωi, -⟩ := n77_ad1_omega_facts hω
  have ep : p / ω = ω ^ 2 * p := by rw [div_eq_mul_inv, hωi]; ring
  have hc1 : (1 + ω) ^ 2 / (2 * ω) = 1 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hω0)]; linear_combination hω
  have hc2 : (1 - ω) ^ 2 / (2 * ω) = -3 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hω0)]; linear_combination hω
  have ht : ∀ n : ℕ, n77_ad1_Ot ω p (n + 1) = 2 * (p ^ (n + 1 + 1).choose 2 * (p ^ 2; p ^ 2)_n *
      (1 - p ^ (n + 1)) / (p ^ 3; p ^ 3)_(n + 1)) := by
    intro n
    have hc := n77_ad1_poch_cube hω p p (n + 1)
    have hm := qPochhammer_mul_neg p p n
    have hs : (p; p)_(n + 1) = (p; p)_n * (1 - p * p ^ n) := qPochhammer_succ'
    have h1 := hA (n + 1); have h2 := hB (n + 1); have h3 := hP (n + 1)
    rw [ep] at h2
    rw [hs] at h3 hc
    obtain ⟨h3a, h3b⟩ := mul_ne_zero_iff.mp h3
    rw [n77_ad1_Ot, ep, ← hc, ← hm, qPochhammer_succ, show (-1 : ℂ) * p = -p by ring]
    field_simp
    ring
  rw [n77_ad1_H2, n77_ad1_O2, hO.tsum_eq_zero_add, hc1, hc2, n77_ad1_C2two]
  simp only [ht]
  rw [tsum_mul_left]
  simp [n77_ad1_Ot]
  ring

/-- The companions: `𝒞₁⁽²⁾ = 𝒞₁`, `𝒞₂⁽²⁾ = 𝒞₂` on `0 < |q| < 1`, and
`𝒞₁⁽²⁾(1/q) = 𝒞₁(1/q) + (−q; q)_∞²/(−q³; q³)_∞`, `𝒞₂⁽²⁾(1/q) = 𝒞₂(1/q) + (q²; q²)_∞/(q³; q³)_∞`
with `𝒞₁(1/q) = H(−ω; 1/q)`, `𝒞₂(1/q) = H(ω; 1/q)`. No hypothesis is needed. -/
theorem n77_ad1_thm335_companions {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad1_C1two q = n77_ad1_C1 q ∧ n77_ad1_C2two q = n77_ad1_C2 q ∧
      n77_ad1_C1two q⁻¹ = n77_ad1_H (-ω) q⁻¹ + (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ ∧
      n77_ad1_C2two q⁻¹ = n77_ad1_H ω q⁻¹ + (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ := by
  obtain ⟨hω0, -, -, -⟩ := n77_ad1_omega_facts hω
  obtain ⟨-, -, -, hpos, -, hneg, -⟩ := n77_ad1_omega_sq_facts hq0 hq hω
  have hm0 : -ω ≠ 0 := neg_ne_zero.mpr hω0
  obtain ⟨eC1, eC2, -⟩ := (n77_ad1_lemmaP409_two hq0 hq).2 ω hω
  obtain ⟨hPv, hPv'⟩ := n77_ad1_Pr_omega hq hω
  have hqn : ∀ n, (q; q)_n ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hqm : ∀ n, (-q; q)_n ≠ 0 := QSeries.Analytic.RogersFineZero.poch_tau_ne hq
    (by rwa [norm_neg])
  -- base `q⁻¹`
  have hqi : ∀ n, (q⁻¹; q⁻¹)_n ≠ 0 := fun n ↦ n77_ac2_poch_ne (fun k h ↦ by
    have h' := congrArg norm h
    rw [norm_mul, norm_pow, norm_inv, ← pow_succ', norm_one] at h'
    have h1 := (pow_eq_one_iff_of_nonneg (inv_nonneg.mpr (norm_nonneg q)) (by omega)).mp h'
    rw [inv_eq_one] at h1
    linarith) n
  have hqmi : ∀ n, (-q⁻¹; q⁻¹)_n ≠ 0 := by
    obtain ⟨-, -, -, h, -, -, -⟩ := n77_ad1_poch_nes hq0 (by norm_num : (-1 : ℂ) ≠ 0)
      (n77_ad1_neg_one_notin hq0 hq)
    intro n; have := h n; rwa [neg_one_mul] at this
  obtain ⟨p1, p2, -, p4, p5, -, -⟩ := n77_ad1_poch_nes hq0 hω0 hpos
  obtain ⟨n1, n2, -, n4, n5, -, -⟩ := n77_ad1_poch_nes hq0 hm0 hneg
  obtain ⟨-, sOp, -⟩ := n77_ad1_conv_in hq0 hq hω0 hpos
  obtain ⟨-, sOn, -⟩ := n77_ad1_conv_in hq0 hq hm0 hneg
  obtain ⟨-, -, oOp, -, -, -, -, dP, -⟩ := n77_ad1_lemmaP408_two hq0 hq hω0 hpos
  obtain ⟨-, -, oOn, -, -, -, -, dN, -⟩ := n77_ad1_lemmaP408_two hq0 hq hm0 hneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← n77_ad1_H2_C1two hω sOn hqm (by simpa using n1) n2,
      (n77_ad1_lemmaP408_one hq0 hq hm0 hneg).1, eC1]
  · rw [← n77_ad1_H2_C2two hω sOp hqn p1 p2, (n77_ad1_lemmaP408_one hq0 hq hω0 hpos).1, eC2]
  · rw [← n77_ad1_H2_C1two hω oOn.summable hqmi (by simpa using n4) n5, ← hPv']
    linear_combination dN
  · rw [← n77_ad1_H2_C2two hω oOp.summable hqi p4 p5, ← hPv]
    linear_combination dP

/-- **v288 Theorem 335 (2)**: for `0 < |q| < 1` and `ω² + ω + 1 = 0`, given BFR (4.6) at
`ω, ω², −ω, −ω²`: `𝒞₁(1/q) = H(−ω; 1/q) = Σ qⁿ(−q; q)_n²/(−q³; q³)_n
 = 1/2 + (3/2)F(q) + (1/2)(−q; q)_∞²/(−q³; q³)_∞·(3Ψ₄(q) − 2)`,
`𝒞₂(1/q) = H(ω; 1/q) = Σ qⁿ(q²; q²)_n/(q³; q³)_n
 = 3/2 − (3/2)F(q) − (1/2)(q²; q²)_∞/(q³; q³)_∞·(2 − Ψ₃(q))`;
the companions satisfy `𝒞ⱼ⁽²⁾ = 𝒞ⱼ` inside and the stated shifts outside (no hypothesis).
Scope: BFR Theorem 4.2 `(4.6)` is assumed at the four points; the text's real parts on `(0, 1)`
and analytic continuation are replaced by averaging over `x ↔ x⁻¹`, valid for all `0 < |q| < 1`;
`Ψ₃, Ψ₄` in their pentagonal forms (the character forms over `m` prime to `6` are not formalised).
[formalises: v288 Theorem 335 (2, given BFR Theorem 4.2)] -/
theorem n77_ad1_thm335_two {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0)
    (h1 : n77_ad1_BFR46 ω q) (h2 : n77_ad1_BFR46 (ω ^ 2) q) (h3 : n77_ad1_BFR46 (-ω) q)
    (h4 : n77_ad1_BFR46 (-ω ^ 2) q) :
    (HasSum (fun n : ℕ ↦ q ^ n * (-q; q)_n ^ 2 / (-q ^ 3; q ^ 3)_n) (n77_ad1_H (-ω) q⁻¹) ∧
      n77_ad1_H (-ω) q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q +
        1 / 2 * ((-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞) * (3 * n77_ad1_Psi4 q - 2)) ∧
    (HasSum (fun n : ℕ ↦ q ^ n * (q ^ 2; q ^ 2)_n / (q ^ 3; q ^ 3)_n) (n77_ad1_H ω q⁻¹) ∧
      n77_ad1_H ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q -
        1 / 2 * ((q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞) * (2 - n77_ad1_Psi3 q)) ∧
    n77_ad1_H (-ω) q = n77_ad1_C1 q ∧ n77_ad1_H ω q = n77_ad1_C2 q ∧
    n77_ad1_C1two q = n77_ad1_C1 q ∧ n77_ad1_C2two q = n77_ad1_C2 q ∧
    n77_ad1_C1two q⁻¹ = n77_ad1_H (-ω) q⁻¹ + (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ ∧
    n77_ad1_C2two q⁻¹ = n77_ad1_H ω q⁻¹ + (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ := by
  obtain ⟨eC1, eC2, -⟩ := (n77_ad1_lemmaP409_two hq0 hq).2 ω hω
  exact ⟨n77_ad1_thm335_C1 hq0 hq hω h3 h4, n77_ad1_thm335_C2 hq0 hq hω h1 h2, eC1, eC2,
    n77_ad1_thm335_companions hq0 hq hω⟩

/-- **v288 Theorem 335** (whole): parts (1) and (2) given BFR Theorem 4.2 `(4.6)` (at `x`, resp. at
`±ω, ±ω²`), and part (3) unconditionally (`n77_ad1_thm335_three`).
[formalises: v288 Theorem 335 (given BFR Theorem 4.2)] -/
theorem n77_ad1_thm335 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ x : ℂ, x ≠ 0 → (∀ k : ℤ, x ≠ q ^ k) → n77_ad1_BFR46 x q →
      n77_ad1_H x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q +
        n77_ad1_Pr x q * (x - x * (1 + x) * n77_ad1_psi4 x q)) ∧
    (∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 → n77_ad1_BFR46 ω q → n77_ad1_BFR46 (ω ^ 2) q →
      n77_ad1_BFR46 (-ω) q → n77_ad1_BFR46 (-ω ^ 2) q →
      n77_ad1_H (-ω) q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q +
          1 / 2 * ((-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞) * (3 * n77_ad1_Psi4 q - 2) ∧
        n77_ad1_H ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q -
          1 / 2 * ((q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞) * (2 - n77_ad1_Psi3 q)) ∧
    (3 * n77_ad1_theta4 (q ^ 9) - n77_ad1_theta4 q) / 2 =
      (q ^ 2; q ^ 2)_∞ * (-q; q ^ 3)_∞ * (-q ^ 2; q ^ 3)_∞ := by
  refine ⟨fun x hx0 hx h ↦ n77_ad1_thm335_one hq0 hq hx0 hx h,
    fun ω hω h1 h2 h3 h4 ↦ ⟨(n77_ad1_thm335_C1 hq0 hq hω h3 h4).2,
      (n77_ad1_thm335_C2 hq0 hq hω h1 h2).2⟩, ?_⟩
  obtain ⟨e1, e2, e3⟩ := n77_ad1_thm335_three hq0 hq
  rw [e1, e2, e3]

end MockTheta.N77
