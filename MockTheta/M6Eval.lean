module

public import MockTheta.M6Formal
public import MockTheta.M5Dagger
public import MockTheta.M4Theorem116
public import MockTheta.M2Cor8Modular
public import QSeries.Analytic.LaurentEvalExpand
import Mathlib.Tactic

/-!
# Evaluation of the cone sums, of `f(a)` and of `𝒜*`, `ℬ*` at `|Q| < 1`

* `m6_ev f s = Σ_k [X^k]f·s^k`, the value of a formal series at `s`;
* `m6_lev_cone`: the cone sums `𝒩⁻_{(α,β)}` (any `k`, as series in `s = Q^{1/2}`) converge
  absolutely for `|s| < 1` (on the cone the exponent grows at least like `|ν| + |n′|`);
* `m6_lev_fser`, `m6_fv_theta`: `f(a) = Σ_s (−1)^s Q^{(35s²+as)/2}` converges absolutely at
  `Q = e(z)`, with value `e(−a²z/280)ϑ_a(z)`;
* `m6_lev_A`, `m6_lev_B`: `𝒜*_a` and `Q·ℬ*_a` converge at `Q = e(z)` (Theorems 116, 117 and
  `1/(Q)∞`), with the values of the theta table.
-/

open Finset Filter Complex
open QSeries.Analytic QSeries.Modular QSeries.Identities
open scoped Real QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

noncomputable section

namespace MockTheta.M6

open MockTheta.ZS MockTheta.RS MockTheta.Theorem31 MockTheta.V104 MockTheta.V107
open MockTheta.V152 MockTheta.M4 MockTheta.M2 MockTheta.M5

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ ℂ

/-! ## Values -/

/-- The value `Σ_k [X^k]f·s^k` of a formal series at `s`. -/
def m6_ev (f : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' k : ℕ, f.coeff k * s ^ k

lemma m6_ev_eq {f : ℂ⸨X⸩} {s v : ℂ} {B : ℝ} (h : LEv f s v B) : m6_ev f s = v :=
  h.2.2.2.tsum_eq

lemma m6_lev_ev {f : ℂ⸨X⸩} {s v : ℂ} {B : ℝ} (h : LEv f s v B) : LEv f s (m6_ev f s) B := by
  rw [m6_ev_eq h]; exact h

lemma m6_lev_monomial (c : ℂ) (m : ℕ) (s : ℂ) :
    LEv (𝓛 (PowerSeries.C c * PowerSeries.X ^ m)) s (c * s ^ m) (‖c‖ * ‖s‖ ^ m) := by
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
  exact (LEv.C c s).mul (LEv.X_pow s m)

/-- A sum of monomials `c·X^m` (`|c| ≤ 1`, `m ≥ n(q)`) evaluates at `s` if `Σ_q |s|^{n(q)}`
converges. -/
lemma m6_lev_tsum {ι : Type*} {t : ι → PowerSeries ℂ} (n : ι → ℕ) (hn : Tendsto n cofinite atTop)
    (ht : ∀ q, t q = 0 ∨
      ∃ c : ℂ, ∃ m : ℕ, ‖c‖ ≤ 1 ∧ n q ≤ m ∧ t q = PowerSeries.C c * PowerSeries.X ^ m)
    {s : ℂ} (hs : ‖s‖ ≤ 1) (hB : Summable fun q ↦ ‖s‖ ^ n q) :
    LEv (𝓛 (∑' q, t q)) s (m6_ev (𝓛 (∑' q, t q)) s) (∑' q, ‖s‖ ^ n q) := by
  have hsum : Summable t := summable_of_dvd' hn fun q ↦ by
    rcases ht q with h | ⟨c, m, -, hm, h⟩
    · rw [h]; exact dvd_zero _
    · rw [h]; exact (pow_dvd_pow _ hm).mul_left _
  have hH := hsum.hasSum.map (HahnSeries.ofPowerSeries ℤ ℂ) continuous_coe
  have hl : ∀ q, LEv ((𝓛 ∘ t) q) s (m6_ev (𝓛 (t q)) s) (‖s‖ ^ n q) := by
    intro q
    rcases ht q with h | ⟨c, m, hc, hm, h⟩
    · have h0 : LEv (𝓛 (t q)) s 0 0 := by rw [h, map_zero]; simpa using LEv.C (0 : ℂ) s
      rw [m6_ev_eq h0]; exact h0.mono (by positivity)
    · have h1 := m6_lev_monomial c m s
      rw [← h] at h1
      rw [m6_ev_eq h1]
      refine h1.mono ?_
      calc ‖c‖ * ‖s‖ ^ m ≤ 1 * ‖s‖ ^ n q :=
            mul_le_mul hc (pow_le_pow_of_le_one (norm_nonneg _) hs hm) (by positivity) zero_le_one
        _ = _ := one_mul _
  obtain ⟨h1, -, -⟩ := LEv.hasSum hH hl hB
  exact m6_lev_ev h1

/-! ## The cone sums -/

/-- On the cone `|X| ≤ |Y|` the exponent of `s` grows at least like `|ν| + |n′|`. -/
lemma m6_cone_bound (k : ℕ) (α β ν n' : ℤ)
    (h : |2 * (2 * k + 3) * n' + α| ≤ |2 * (2 * k + 1) * ν + β|) :
    |ν| + |n'| - (2 * (2 * k + 3) * (2 * k + 1) + β ^ 2 + |α| + |β|) ≤ coneEg k α β ν n' := by
  have e := coneEg_eq k α β ν n'
  set P : ℤ := 2 * k + 1 with hP
  have hP1 : 1 ≤ P := by omega
  set X := 2 * (2 * (k : ℤ) + 3) * n' + α with hX
  set Y := 2 * (2 * (k : ℤ) + 1) * ν + β with hY
  set p : ℤ := 2 * k + 3 with hp
  have hpP : p = P + 2 := by omega
  set E := coneEg k α β ν n'
  set y := |Y|
  have hXY : X ^ 2 ≤ Y ^ 2 := sq_le_sq.2 h
  have hy2 : Y ^ 2 = y ^ 2 := (sq_abs Y).symm
  have hν : 2 * P * |ν| ≤ y + |β| := by
    have : |2 * P * ν| ≤ |Y| + |β| := by
      have := abs_sub (Y) β
      rw [show Y - β = 2 * P * ν by rw [hY]; ring] at this
      exact this
    rwa [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * P)] at this
  have hn : 2 * p * |n'| ≤ y + |α| := by
    have : |2 * p * n'| ≤ |X| + |α| := by
      have := abs_sub X α
      rw [show X - α = 2 * p * n' by rw [hX]; ring] at this
      exact this
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * p)] at this
    linarith
  have hy0 : 0 ≤ y := abs_nonneg _
  have h1 : 4 * p * P * |ν| ≤ 2 * p * (y + |β|) := by
    have := mul_le_mul_of_nonneg_left hν (by omega : (0 : ℤ) ≤ 2 * p); linarith
  have h2 : 4 * p * P * |n'| ≤ 2 * P * (y + |α|) := by
    have := mul_le_mul_of_nonneg_left hn (by omega : (0 : ℤ) ≤ 2 * P); linarith
  have h3 : 2 * y ^ 2 - p * β ^ 2 ≤ 4 * p * P * E := by
    have hPX : P * X ^ 2 ≤ P * Y ^ 2 := mul_le_mul_of_nonneg_left hXY (by omega)
    have : 0 ≤ P * α ^ 2 := by positivity
    nlinarith
  have h4 : 0 ≤ 2 * (y - 2 * p * P) ^ 2 := by positivity
  have h5 : 0 ≤ (8 * p * P - 2 * p - 2 * P) * y := mul_nonneg (by nlinarith) hy0
  have h6 : 0 ≤ (4 * p * P - p) * β ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have h7 : 0 ≤ (4 * p * P - 2 * p) * |β| := mul_nonneg (by nlinarith) (abs_nonneg _)
  have h8 : 0 ≤ (4 * p * P - 2 * P) * |α| := mul_nonneg (by nlinarith) (abs_nonneg _)
  have key : 0 ≤ (4 * p * P) * (E - (|ν| + |n'| - (2 * p * P + β ^ 2 + |α| + |β|))) := by
    nlinarith
  have hpos : 0 < 4 * p * P := by positivity
  have := (mul_nonneg_iff_of_pos_left hpos).1 key
  linarith

lemma m6_tendsto_box (D : ℤ) :
    Tendsto (fun q : ℤ × ℤ ↦ (|q.1| + |q.2| - D).toNat) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine ((Set.finite_Icc (-(b + D)) (b + D)).prod (Set.finite_Icc (-(b + D)) (b + D))).subset
    fun q hq ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hq
  simp only [Set.mem_prod, Set.mem_Icc]
  have a1 := le_abs_self q.1
  have a2 := neg_abs_le q.1
  have b1 := le_abs_self q.2
  have b2 := neg_abs_le q.2
  have a0 := abs_nonneg q.1
  have b0 := abs_nonneg q.2
  generalize |q.1| = A at *
  generalize |q.2| = B at *
  omega

lemma m6_summable_box {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (D : ℤ) :
    Summable fun q : ℤ × ℤ ↦ r ^ (|q.1| + |q.2| - D).toNat := by
  have hg : Summable (fun n : ℤ ↦ r ^ n.natAbs) :=
    Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one hr0.le hr)
      (by simpa using summable_geometric_of_lt_one hr0.le hr)
  have hprod := (hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    (r ^ (-D))
  refine hprod.of_nonneg_of_le (fun _ ↦ by positivity) fun q ↦ ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hr0.ne',
    ← zpow_add₀ hr0.ne']
  refine zpow_le_zpow_right_of_le_one₀ hr0 hr.le ?_
  simp only [Int.natCast_natAbs]
  omega

lemma m6_unit_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- **The cone sums converge**: `𝒩⁻_{(α,β)}` (`p = 2k + 3`, `p′ = 2k + 1`), as a series in `s`,
converges absolutely at every `|s| < 1`. -/
theorem m6_lev_cone (k : ℕ) (α β : ℤ) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    ∃ B, LEv (𝓛 (NminusG k α β : PowerSeries ℂ)) s (m6_ev (𝓛 (NminusG k α β)) s) B := by
  set D : ℤ := 2 * (2 * k + 3) * (2 * k + 1) + β ^ 2 + |α| + |β|
  refine ⟨_, m6_lev_tsum (fun q : ℤ × ℤ ↦ (|q.1| + |q.2| - D).toNat) (m6_tendsto_box D)
    (fun q ↦ ?_) hs.le (m6_summable_box (norm_pos_iff.2 hs0) hs D)⟩
  unfold coneTg
  split_ifs with h1 h2
  · refine Or.inr ⟨((q.1 + q.2).negOnePow : ℤ), _, (m6_unit_norm _).le,
      Int.toNat_le_toNat (m6_cone_bound k α β q.1 q.2 h1), ?_⟩
    rw [one_mul, ← map_intCast (PowerSeries.C (R := ℂ))]
  · refine Or.inr ⟨2⁻¹ * ((q.1 + q.2).negOnePow : ℤ), _, ?_,
      Int.toNat_le_toNat (m6_cone_bound k α β q.1 q.2 h1), ?_⟩
    · rw [norm_mul, m6_unit_norm]; norm_num
    · rw [map_mul, ← map_intCast (PowerSeries.C (R := ℂ))]
  · exact Or.inl rfl

/-! ## `f(a)` and the theta series -/

/-- `(35s² + as)/2`, the exponent of the term `s` of `f(a)`. -/
def m6_fe (a s : ℤ) : ℤ := (35 * s ^ 2 + a * s) / 2

lemma m6_fe_two {a : ℤ} (ha : Odd a) (s : ℤ) : 2 * m6_fe a s = 35 * s ^ 2 + a * s := by
  obtain ⟨d, rfl⟩ := ha
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self s
  have : 35 * s ^ 2 + (2 * d + 1) * s = 2 * (r + 17 * s ^ 2 + d * s) := by linear_combination hr
  rw [m6_fe, this, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma m6_fe_bound {a : ℤ} (ha : Odd a) (ha0 : 0 < a) (ha1 : a ≤ 35) (s : ℤ) :
    0 ≤ m6_fe a s ∧ |s| ≤ m6_fe a s + 2 := by
  have h2 := m6_fe_two ha s
  have h3 : -(35 * |s|) ≤ a * s := by
    have := neg_abs_le (a * s)
    rw [abs_mul, abs_of_pos ha0] at this
    nlinarith [abs_nonneg s]
  have h4 : 0 ≤ |s| * (|s| - 1) := by
    rcases (abs_nonneg s).eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_nonneg (abs_nonneg s) (by omega)
  have h5 := sq_abs s
  constructor <;> nlinarith [sq_nonneg (|s| - 1)]

lemma m6_v_unit (u : ℤˣ) : Valued.v ((u : ℤ) : ℂ⸨X⸩) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

lemma m6_summable_fser (e : ℤ → ℤ) (C : ℤ) (h : ∀ n, |n| ≤ e n + C) :
    Summable (fun n : ℤ ↦ ((n.negOnePow : ℤ) : ℂ⸨X⸩) * (pp : ℂ⸨X⸩) ^ e n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {n : ℤ | e n < D}.Finite := by
    refine (Set.finite_Icc (-(D + C)) (D + C)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨h1, h2⟩ := abs_le.mp (show |n| ≤ D + C by linarith [h n])
    exact ⟨h1, h2⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_lt] at hn
  rw [map_mul, m6_v_unit, one_mul, V61.v_pp_zpow, WithZero.exp_le_exp]
  omega

/-- The value `Σ_s (−1)^s Q^{(35s²+as)/2}` of `f(a)`. -/
def m6_fv (a : ℤ) (Q : ℂ) : ℂ := ∑' s : ℤ, ((s.negOnePow : ℤ) : ℂ) * Q ^ m6_fe a s

/-- `f(a)` converges absolutely at `0 < |Q| < 1` (`0 < a ≤ 35` odd), with value `m6_fv a Q`. -/
theorem m6_lev_fser {a : ℤ} (ha : Odd a) (ha0 : 0 < a) (ha1 : a ≤ 35) {Q : ℂ} (hQ0 : Q ≠ 0)
    (hQ : ‖Q‖ < 1) : ∃ B, LEv (fser a : ℂ⸨X⸩) Q (m6_fv a Q) B := by
  have hb := m6_fe_bound ha ha0 ha1
  have hs := (m6_summable_fser (m6_fe a) 2 fun n ↦ (hb n).2).hasSum
  have hl : ∀ n : ℤ, LEv (((n.negOnePow : ℤ) : ℂ⸨X⸩) * (pp : ℂ⸨X⸩) ^ m6_fe a n) Q
      (((n.negOnePow : ℤ) : ℂ) * Q ^ m6_fe a n) (‖Q‖ ^ m6_fe a n) := by
    intro n
    have := (LEv.C (((n.negOnePow : ℤ) : ℂ)) Q).mul (m2_lev_pp Q (hb n).1)
    rwa [m6_unit_norm, one_mul, map_intCast] at this
  obtain ⟨h1, -, -⟩ := LEv.hasSum hs hl
    (m2_summable_norm_zpow hQ0 hQ (m6_fe a) 2 fun n ↦ (hb n).2)
  exact ⟨_, h1⟩

/-- `e(rz)`, written `Φ z r`. -/
def m6_Φ (z r : ℂ) : ℂ := cexp (2 * π * I * z * r)

lemma m6_Φ_add (z a b : ℂ) : m6_Φ z a * m6_Φ z b = m6_Φ z (a + b) := by
  rw [m6_Φ, m6_Φ, m6_Φ, ← Complex.exp_add]; ring_nf

lemma m6_Φ_zero (z : ℂ) : m6_Φ z 0 = 1 := by simp [m6_Φ]

lemma m6_Φ_inv (z a : ℂ) : (m6_Φ z a)⁻¹ = m6_Φ z (-a) := by
  rw [m6_Φ, m6_Φ, ← Complex.exp_neg]; ring_nf

lemma m6_Φ_ne (z a : ℂ) : m6_Φ z a ≠ 0 := Complex.exp_ne_zero _

lemma m6_qOf_pow (z : ℂ) (n : ℕ) : qOf z ^ n = m6_Φ z n := by
  rw [qOf, m6_Φ, ← Complex.exp_nat_mul]; ring_nf

/-- `f(a)(e(z)) = e(−a²z/280)ϑ_a(z)`. -/
lemma m6_fv_theta {a : ℤ} (ha : Odd a) (z : ℂ) :
    m6_fv a (qOf z) = m6_Φ z (-((a : ℂ) ^ 2 / 280)) * thetaSgn 70 a z := by
  rw [thetaSgn, m6_fv, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  have h2 : (2 : ℂ) * (m6_fe a s : ℂ) = 35 * (s : ℂ) ^ 2 + a * s := by
    exact_mod_cast m6_fe_two ha s
  rw [Int.cast_negOnePow, qOf, ← Complex.exp_int_mul, m6_Φ,
    show (m6_fe a s : ℂ) * (2 * π * I * z) = 2 * π * I * z * -((a : ℂ) ^ 2 / 280) +
      π * I * ((((70 : ℕ) : ℤ) * s + a : ℤ) : ℂ) ^ 2 * z / (2 * ((70 : ℕ) : ℂ)) by
        push_cast; linear_combination (π * I * z) * h2, Complex.exp_add]
  ring

/-- `(q; q)_∞ = e(−z/24)η(z)` at `q = e(z)`. -/
lemma m6_qpoch {z : ℂ} (hz : 0 < z.im) :
    qPochhammerInf (qOf z) (qOf z) = m6_Φ z (-(1 / 24)) * ModularForm.eta z := by
  rw [m2_qPoch_eq hz, m6_Φ]; congr 2; ring

/-! ## `𝒜*` and `Q·ℬ*` -/

/-- A term `(sign, k, a)`, standing for `sign·Q^k·f(a)`. -/
abbrev m6_T := ℤ × ℕ × ℤ

/-- `Σ sign·Q^k·f(a)` as a formal series. -/
def m6_lser (L : List m6_T) : ℂ⸨X⸩ :=
  (L.map fun t ↦ (t.1 : ℂ⸨X⸩) * (pp : ℂ⸨X⸩) ^ t.2.1 * fser t.2.2).sum

/-- Its value. -/
def m6_lval (L : List m6_T) (Q : ℂ) : ℂ :=
  (L.map fun t ↦ (t.1 : ℂ) * Q ^ t.2.1 * m6_fv t.2.2 Q).sum

lemma m6_lev_lser (L : List m6_T) (hL : ∀ t ∈ L, Odd t.2.2 ∧ 0 < t.2.2 ∧ t.2.2 ≤ 35) {Q : ℂ}
    (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) : ∃ B, LEv (m6_lser L) Q (m6_lval L Q) B := by
  induction L with
  | nil => exact ⟨0, by simpa [m6_lser, m6_lval] using LEv.C (0 : ℂ) Q⟩
  | cons t L ih =>
    obtain ⟨B, hB⟩ := ih fun t' ht' ↦ hL t' (List.mem_cons_of_mem _ ht')
    obtain ⟨h1, h2, h3⟩ := hL t List.mem_cons_self
    obtain ⟨Bf, hf⟩ := m6_lev_fser h1 h2 h3 hQ0 hQ
    have hx : LEv ((pp : ℂ⸨X⸩) ^ t.2.1) Q (Q ^ t.2.1) (‖Q‖ ^ t.2.1) := LEv.X_pow Q t.2.1
    have ht := ((LEv.C (t.1 : ℂ) Q).mul hx).mul hf
    rw [map_intCast] at ht
    exact ⟨_, by simpa [m6_lser, m6_lval] using ht.add hB⟩

/-- `(Q)∞𝒜*` of row `i` (Theorems 116, 117). -/
def m6_Arow : ℕ → List m6_T
  | 0 => [(1, 0, 1), (1, 3, 29)]
  | 1 => [(-1, 1, 15)]
  | 2 => [(1, 0, 9), (1, 1, 19)]
  | 3 => [(-1, 0, 5)]
  | 4 => [(-1, 0, 11), (1, 3, 31)]
  | _ => [(1, 2, 25)]

/-- `(Q)∞·Q·ℬ*` of row `i` (Theorems 116, 117). -/
def m6_Brow : ℕ → List m6_T
  | 0 => [(-1, 1, 15)]
  | 1 => [(1, 1, 13), (-1, 3, 27)]
  | 2 => [(-1, 0, 5)]
  | 3 => [(1, 2, 23), (1, 4, 33)]
  | 4 => [(1, 2, 25)]
  | _ => [(-1, 0, 3), (1, 1, 17)]

lemma m6_rows_ok (i : Fin 6) :
    (∀ t ∈ m6_Arow i, Odd t.2.2 ∧ 0 < t.2.2 ∧ t.2.2 ≤ 35) ∧
      ∀ t ∈ m6_Brow i, Odd t.2.2 ∧ 0 < t.2.2 ∧ t.2.2 ≤ 35 := by
  fin_cases i <;> simp only [m6_Arow, m6_Brow, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] <;> decide

/-- The table of Theorems 116, 117: `(Q)∞𝒜*_i` and `(Q)∞·Q·ℬ*_i` as sums of `±Q^k f(a)`. -/
lemma m6_table (i : Fin 6) :
    m6_rule i (aSeq (pp : ℂ⸨X⸩)) = (((pp : ℂ⸨X⸩); pp)_∞)⁻¹ * m6_lser (m6_Arow i) ∧
      pp * m6_rule i (bSeq (pp : ℂ⸨X⸩)) = (((pp : ℂ⸨X⸩); pp)_∞)⁻¹ * m6_lser (m6_Brow i) := by
  obtain ⟨-, a0, b0, a1, b1, c0, d0, c1, d1⟩ := theorem116 (K := ℂ)
  obtain ⟨e0, f0, e1, f1⟩ := theorem117 (K := ℂ)
  have hP : ((pp : ℂ⸨X⸩); pp)_∞ ≠ 0 := pochInf_ne
  have hp : (pp : ℂ⸨X⸩) ≠ 0 := pp_ne_zero
  fin_cases i <;> simp only [m6_rule, m6_Arow, m6_Brow, m6_lser, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] <;> push_cast <;> constructor
  all_goals rw [eq_inv_mul_iff_mul_eq₀ hP]
  all_goals first
    | (rw [a0]; ring) | (rw [a1]; ring) | (rw [c0]; ring) | (rw [c1]; ring)
    | (rw [e0]; ring) | (rw [e1]; ring)
    | (rw [mul_left_comm, b0]; field_simp; done) | (rw [mul_left_comm, b0]; field_simp; ring)
    | (rw [mul_left_comm, b1]; field_simp; done) | (rw [mul_left_comm, b1]; field_simp; ring)
    | (rw [mul_left_comm, d0]; field_simp; done) | (rw [mul_left_comm, d0]; field_simp; ring)
    | (rw [mul_left_comm, d1]; field_simp; done) | (rw [mul_left_comm, d1]; field_simp; ring)
    | (rw [mul_left_comm, f0]; field_simp; done) | (rw [mul_left_comm, f0]; field_simp; ring)
    | (rw [mul_left_comm, f1]; field_simp; done) | (rw [mul_left_comm, f1]; field_simp; ring)

/-- `𝒜*_i` and `Q·ℬ*_i` converge at `0 < |Q| < 1`, with the values of the theta table over
`(Q)∞`. -/
theorem m6_lev_AB (i : Fin 6) {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    (∃ B, LEv (m6_rule i (aSeq (pp : ℂ⸨X⸩))) Q
      ((qPochhammerInf Q Q)⁻¹ * m6_lval (m6_Arow i) Q) B) ∧
    ∃ B, LEv (pp * m6_rule i (bSeq (pp : ℂ⸨X⸩))) Q
      ((qPochhammerInf Q Q)⁻¹ * m6_lval (m6_Brow i) Q) B := by
  obtain ⟨BI, hI⟩ := LEv.inv_qPochhammerInf hQ
  obtain ⟨hA, hB⟩ := m6_table i
  obtain ⟨okA, okB⟩ := m6_rows_ok i
  obtain ⟨B1, h1⟩ := m6_lev_lser _ okA hQ0 hQ
  obtain ⟨B2, h2⟩ := m6_lev_lser _ okB hQ0 hQ
  exact ⟨⟨_, hA ▸ hI.mul h1⟩, ⟨_, hB ▸ hI.mul h2⟩⟩

/-! ## The entries of `m` -/

/-- `Q_k(a) = α²/(8p) − β²/(8p′)`, `p = 2k + 3`, `p′ = 2k + 1`. -/
def m6_Qk (k : ℕ) (α β : ℤ) : ℂ := (α : ℂ) ^ 2 / (8 * (2 * k + 3)) - (β : ℂ) ^ 2 / (8 * (2 * k + 1))

lemma m6_link_term (t : m6_T) (ht : Odd t.2.2) {z : ℂ} (hz : 0 < z.im) (a : ℂ) :
    m6_Φ z a * ((qPochhammerInf (qOf z) (qOf z))⁻¹ * ((t.1 : ℂ) * qOf z ^ t.2.1 *
      m6_fv t.2.2 (qOf z))) = (t.1 : ℂ) *
        m6_Φ z (a + t.2.1 + 1 / 24 - (t.2.2 : ℂ) ^ 2 / 280) *
          (thetaSgn 70 t.2.2 z / ModularForm.eta z) := by
  have hη : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hz
  rw [m6_qpoch hz, m6_qOf_pow, m6_fv_theta ht,
    show a + t.2.1 + 1 / 24 - (t.2.2 : ℂ) ^ 2 / 280 =
      a + t.2.1 + -(-(1 / 24)) + -((t.2.2 : ℂ) ^ 2 / 280) by ring,
    ← m6_Φ_add, ← m6_Φ_add, ← m6_Φ_add, ← m6_Φ_inv]
  have := m6_Φ_ne z (-(1 / 24))
  field_simp

lemma m6_link_list (L : List m6_T) (hL : ∀ t ∈ L, Odd t.2.2) {z : ℂ} (hz : 0 < z.im) (a : ℂ) :
    m6_Φ z a * ((qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval L (qOf z)) =
      (L.map fun t ↦ (t.1 : ℂ) * m6_Φ z (a + t.2.1 + 1 / 24 - (t.2.2 : ℂ) ^ 2 / 280) *
        (thetaSgn 70 t.2.2 z / ModularForm.eta z)).sum := by
  induction L with
  | nil => simp [m6_lval]
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun t' ht' ↦ hL t' (List.mem_cons_of_mem _ ht'),
      ← m6_link_term t (hL t List.mem_cons_self) hz a, m6_lval, List.map_cons, List.sum_cons]
    rw [m6_lval]
    ring

/-- **The entries of `m`** (v108 §0 item 1): `m_{a,(3,1)} = −ε_a e((Q₁(3,1) − Q₂(a))z)𝒜*_a` and
`m_{a,(1,1)} = −ε_a e((Q₁(1,1) + 1 − Q₂(a))z)ℬ*_a`, with the values of the theta table. -/
lemma m6_link (i : Fin 6) {z : ℂ} (hz : 0 < z.im) :
    m5_m i 0 z = -(m6_eps i : ℂ) * (m6_Φ z (m6_Qk 1 3 1 - m6_Qk 2 (m6_al i) (m6_be i)) *
      ((qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval (m6_Arow i) (qOf z))) ∧
    m5_m i 1 z = -(m6_eps i : ℂ) * (m6_Φ z (m6_Qk 1 1 1 - m6_Qk 2 (m6_al i) (m6_be i)) *
      ((qPochhammerInf (qOf z) (qOf z))⁻¹ * m6_lval (m6_Brow i) (qOf z))) := by
  obtain ⟨okA, okB⟩ := m6_rows_ok i
  rw [m6_link_list _ (fun t ht ↦ (okA t ht).1) hz, m6_link_list _ (fun t ht ↦ (okB t ht).1) hz]
  fin_cases i <;> simp [m5_m, Finset.sum_range_succ, m5_cAt, m5_C, m6_Arow, m6_Brow, m6_Qk,
    m6_eps, m6_al, m6_be] <;> norm_num [m6_Φ_zero] <;> ring

end MockTheta.M6
