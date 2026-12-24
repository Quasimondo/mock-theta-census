module

public import MockTheta.V118P99C
public import MockTheta.V117P98
public import QSeries.Analytic.TsumHolo
public import QSeries.Identities.SeriesInT
public import Mathlib.Analysis.Meromorphic.Basic
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Lemma P98 (iii), (iv) of v117 over `ℂ`: the poles of `F(T, Y)` and the entire function `ℋ`

For `0 < |p| < 1`, `q = p²`, `ω₀ = cω p` (`V118P99C.lean`) and
`F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ)` for `|Tp| < 1` (`cF`):

* (G) `F = (p; q)∞·Σ_{s,j≥0} p^{s(s+1)/2+j}Yˢ/((q; q)_s(q; q)_j(1 + Tp^{s+2j+1}))` and
  (H) `F = Σ_{r≥1} C_r(Y)/(1 + Tpʳ)`, by expanding `(p; q)_n = (p; q)∞/(pqⁿ; q)∞` (`hasSum_G`,
  `hasSum_H`);
* (I) `Σ_{r≥1} C_r(Y)u^{r−1} = (p; q)∞ω₀(Yu)/(pu²; q)∞` for `|u| < |p|^{−1/2}` (`hasSum_I`);
* `|C_r(Y)| ≤ K·|p|^{(r−1)/2}` locally uniformly in `Y`, so (H) converges for every `T` that is
  not of the form `−p^{−r}` and defines a meromorphic function with at most simple poles there
  (`differentiableOn_FH`, `differentiableOn_FH_sub`, `meromorphicAt_FH`);
* `ℋ(T, Y) = Σ_r C_r(Y)·Π_{k≠r}(1 + Tpᵏ)` is entire in `(T, Y)` and equals `(−Tp; p)∞·F`
  (`differentiable_HH`, `HH_eq`).

The same with weights for the even and odd parts `ω_e`, `ω_o` gives (iv): `F_e` has poles only
at `−p^{−r}` with `r` odd, `F_o` only with `r` even, and `ℋ_e = (−pT; q)∞F_e`,
`ℋ_o = (−qT; q)∞F_o` are entire. Everything is proved for a weight `w` on the index `s` of
`ω₀` with `w(s) = w(s − 2j)`, `|w| ≤ 1`.
-/

@[expose] public section

open scoped QTheory

namespace MockTheta.V117C

open QSeries.Analytic QSeries.Identities MockTheta.V118C Finset Filter Topology Metric

/-! ### Double series -/

/-- If `f` on `ℕ × ℕ` is absolutely summable and its rows sum to `g`, the sum of `g` is the sum
of `f`. -/
lemma hasSum_rows {f : ℕ × ℕ → ℂ} (hf : Summable fun x ↦ ‖f x‖) {g : ℕ → ℂ}
    (hg : ∀ a, HasSum (fun b ↦ f (a, b)) (g a)) : HasSum g (∑' x, f x) :=
  (hf.of_norm.hasSum).prod_fiberwise hg

/-- The same for the columns. -/
lemma hasSum_cols {f : ℕ × ℕ → ℂ} (hf : Summable fun x ↦ ‖f x‖) {h : ℕ → ℂ}
    (hh : ∀ b, HasSum (fun a ↦ f (a, b)) (h b)) : HasSum h (∑' x, f x) := by
  have hs : Summable fun x ↦ ‖(f ∘ Prod.swap) x‖ :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf
  have := hasSum_rows hs hh
  rwa [show (∑' x, (f ∘ Prod.swap) x) = ∑' x, f x from (Equiv.prodComm ℕ ℕ).tsum_eq f] at this

variable {p : ℂ}

/-! ### Bounds -/

/-- `c = (|q|; |q|)∞ > 0`, a lower bound of `|(q; q)_n|`. -/
noncomputable def cc (p : ℂ) : ℝ := qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖

lemma cc_pos (hp : ‖p‖ < 1) : 0 < cc p := qPochhammerInf_norm_pos (norm_sq_lt_one hp)

lemma norm_inv_qq_le (hp : ‖p‖ < 1) (n : ℕ) :
    ‖(qPochhammer (p ^ 2) (p ^ 2) n)⁻¹‖ ≤ (cc p)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (cc_pos hp) (qPochhammerInf_norm_le_norm_qPochhammer (norm_sq_lt_one hp) n)

/-- `|(p; q)_n| ≤ e^{|p|/(1−|q|)}`. -/
noncomputable def cBp (p : ℂ) : ℝ := Real.exp (‖p‖ / (1 - ‖p ^ 2‖))

lemma norm_pq_le (hp : ‖p‖ < 1) (n : ℕ) : ‖qPochhammer p (p ^ 2) n‖ ≤ cBp p :=
  norm_qPochhammer_le p (norm_sq_lt_one hp) n

/-- The bound `u_s(R)` of the terms of `ω₀` for `|Y| ≤ R`. -/
noncomputable def cu (p : ℂ) (R : ℝ) (s : ℕ) : ℝ := cρ p ^ s.choose 2 * R ^ s / cc p

lemma cu_nonneg (hp : ‖p‖ < 1) {R : ℝ} (hR : 0 ≤ R) (s : ℕ) : 0 ≤ cu p R s := by
  unfold cu
  have := cρ_pos (p := p)
  have := cc_pos hp
  positivity

lemma summable_cu (hp : ‖p‖ < 1) (R : ℝ) : Summable (cu p R) :=
  summable_bound hp R

lemma norm_cωt_le' (hp : ‖p‖ < 1) {R : ℝ} {Y : ℂ} (hY : ‖Y‖ ≤ R) (s : ℕ) :
    ‖cωt p Y s‖ ≤ cu p R s :=
  norm_cωt_le hp hY s

/-! ### The weights and the definitions -/

/-- A weight on the index `s` of `ω₀`: `|w| ≤ 1` and `w(s − 2j) = w(s)`. -/
structure IsWeight (w : ℕ → ℂ) : Prop where
  norm_le : ∀ s, ‖w s‖ ≤ 1
  sub_two : ∀ k j, 2 * j ≤ k → w (k - 2 * j) = w k

/-- The indicator of even `s`. -/
noncomputable def χe (s : ℕ) : ℂ := if Even s then 1 else 0

/-- The indicator of odd `s`. -/
noncomputable def χo (s : ℕ) : ℂ := if Even s then 0 else 1

lemma isWeight_one : IsWeight (1 : ℕ → ℂ) := ⟨fun _ ↦ by simp, fun _ _ _ ↦ rfl⟩

lemma even_sub_two {k j : ℕ} (h : 2 * j ≤ k) : Even (k - 2 * j) ↔ Even k := by
  rw [Nat.even_sub h]; simp

lemma isWeight_χe : IsWeight χe :=
  ⟨fun s ↦ by unfold χe; split_ifs <;> simp, fun k j h ↦ by simp only [χe, even_sub_two h]⟩

lemma isWeight_χo : IsWeight χo :=
  ⟨fun s ↦ by unfold χo; split_ifs <;> simp, fun k j h ↦ by simp only [χo, even_sub_two h]⟩

/-- `ω_w(Y) = Σ_s w(s)·p^{s(s+1)/2}Yˢ/(q; q)_s` (`ω₀`, `ω_e`, `ω_o` for `w = 1, χe, χo`). -/
noncomputable def cωw (w : ℕ → ℂ) (p Y : ℂ) : ℂ := ∑' s : ℕ, w s * cωt p Y s

lemma cωw_one (p Y : ℂ) : cωw 1 p Y = cω p Y := by simp [cωw, cω]

/-- The terms `(−T)ⁿpⁿ(p; q)_n·ω_w(Ypⁿ)` of `F_w(T, Y)`. -/
noncomputable def cFt (w : ℕ → ℂ) (p T Y : ℂ) (n : ℕ) : ℂ :=
  (-T) ^ n * p ^ n * qPochhammer p (p ^ 2) n * cωw w p (Y * p ^ n)

/-- `F_w(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω_w(Ypⁿ)`; `F = F_1`, `F_e = F_{χe}`, `F_o = F_{χo}`. -/
noncomputable def cF (w : ℕ → ℂ) (p T Y : ℂ) : ℂ := ∑' n : ℕ, cFt w p T Y n

/-- `f(z) = Σ_n (p; q)_n zⁿ`. -/
noncomputable def cf (p z : ℂ) : ℂ := ∑' n : ℕ, qPochhammer p (p ^ 2) n * z ^ n

/-- `C_{k+1}(Y) = (p; q)∞·Σ_{s+2j=k} p^{s(s+1)/2+j}Yˢ/((q; q)_s(q; q)_j)`. -/
noncomputable def cC (p Y : ℂ) (k : ℕ) : ℂ :=
  qPochhammerInf p (p ^ 2) * ∑ j ∈ range (k / 2 + 1), p ^ ((k - 2 * j + 1).choose 2 + j) *
    Y ^ (k - 2 * j) / (qPochhammer (p ^ 2) (p ^ 2) (k - 2 * j) * qPochhammer (p ^ 2) (p ^ 2) j)

/-- The terms of (G): `w(s)·p^{s(s+1)/2}Yˢ/(q; q)_s·(p; q)∞pʲ/((q; q)_j(1 + Tp^{s+2j+1}))`. -/
noncomputable def cG (w : ℕ → ℂ) (p T Y : ℂ) (x : ℕ × ℕ) : ℂ :=
  w x.1 * cωt p Y x.1 * (qPochhammerInf p (p ^ 2) * p ^ x.2 /
    (qPochhammer (p ^ 2) (p ^ 2) x.2 * (1 + T * p ^ (x.1 + 2 * x.2 + 1))))

/-- The continuation (H): `F̂_w(T, Y) = Σ_k w(k)·C_{k+1}(Y)/(1 + Tp^{k+1})`. -/
noncomputable def cFH (w : ℕ → ℂ) (p T Y : ℂ) : ℂ :=
  ∑' k : ℕ, w k * (cC p Y k / (1 + T * p ^ (k + 1)))

/-! ### `f(z) = (p; q)∞·Σ_j pʲ/((q; q)_j(1 − zqʲ))` -/

lemma norm_mul_qpow_le (hp : ‖p‖ < 1) (a : ℂ) (n : ℕ) : ‖a * (p ^ 2) ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_sq_lt_one hp).le)

lemma pq_eq (hp : ‖p‖ < 1) (n : ℕ) :
    qPochhammer p (p ^ 2) n =
      qPochhammerInf p (p ^ 2) * (qPochhammerInf (p * (p ^ 2) ^ n) (p ^ 2))⁻¹ := by
  have hq := norm_sq_lt_one hp
  have hne : qPochhammerInf (p * (p ^ 2) ^ n) (p ^ 2) ≠ 0 := by
    refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
    have : ‖p * (p ^ 2) ^ n * (p ^ 2) ^ i‖ < 1 :=
      ((norm_mul_qpow_le hp _ i).trans (norm_mul_qpow_le hp _ n)).trans_lt hp
    rw [h, norm_one] at this
    exact lt_irrefl _ this
  rw [qPochhammerInf_eq_qPochhammer_mul p hq n, mul_assoc, mul_inv_cancel₀ hne, mul_one]

lemma hasSum_cf (hp : ‖p‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ qPochhammer p (p ^ 2) n * z ^ n) (cf p z) := by
  refine (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
    (cBp p)) fun n ↦ ?_).hasSum
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_pq_le hp n) (by positivity)

/-- Lemma P96 (i) over `ℂ`: `f(z) = (p; q)∞·Σ_j pʲ/((q; q)_j(1 − zqʲ))` for `|z| < 1`. -/
lemma hasSum_cf_poles (hp : ‖p‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j ↦ qPochhammerInf p (p ^ 2) * p ^ j /
      (qPochhammer (p ^ 2) (p ^ 2) j * (1 - z * (p ^ 2) ^ j))) (cf p z) := by
  have hq := norm_sq_lt_one hp
  set P := qPochhammerInf p (p ^ 2)
  set E : ℕ × ℕ → ℂ := fun x ↦ P * ((p * (p ^ 2) ^ x.1) ^ x.2 /
    qPochhammer (p ^ 2) (p ^ 2) x.2) * z ^ x.1 with hE
  have hs : Summable fun x ↦ ‖E x‖ := by
    have h1 : Summable fun j : ℕ ↦ ‖p‖ ^ j * (cc p)⁻¹ :=
      (summable_geometric_of_lt_one (norm_nonneg p) hp).mul_right _
    have h2 := summable_geometric_of_lt_one (norm_nonneg z) hz
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (((h2.mul_of_nonneg h1 (fun _ ↦ by positivity)
        (fun _ ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (cc_pos hp).le))).mul_left ‖P‖))
    rw [hE, norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_pow, norm_pow]
    have h3 : ‖p * (p ^ 2) ^ x.1‖ ^ x.2 ≤ ‖p‖ ^ x.2 := by
      gcongr
      exact norm_mul_qpow_le hp _ _
    have h4 := norm_inv_qq_le hp x.2
    calc ‖P‖ * (‖p * (p ^ 2) ^ x.1‖ ^ x.2 * ‖(qPochhammer (p ^ 2) (p ^ 2) x.2)⁻¹‖) *
          ‖z‖ ^ x.1 ≤ ‖P‖ * (‖p‖ ^ x.2 * (cc p)⁻¹) * ‖z‖ ^ x.1 := by gcongr
      _ = _ := by ring
  have hrow : ∀ n, HasSum (fun j ↦ E (n, j)) (qPochhammer p (p ^ 2) n * z ^ n) := fun n ↦ by
    have hy : ‖p * (p ^ 2) ^ n‖ < 1 := (norm_mul_qpow_le hp _ n).trans_lt hp
    have := ((hasSum_inv_qPochhammerInf hq hy).mul_left P).mul_right (z ^ n)
    rw [pq_eq hp n]
    exact this
  have hcol : ∀ j, HasSum (fun n ↦ E (n, j)) (P * p ^ j /
      (qPochhammer (p ^ 2) (p ^ 2) j * (1 - z * (p ^ 2) ^ j))) := fun j ↦ by
    have hzq : ‖z * (p ^ 2) ^ j‖ < 1 := (norm_mul_qpow_le hp _ j).trans_lt hz
    have hne : 1 - z * (p ^ 2) ^ j ≠ 0 := fun h ↦ by
      rw [sub_eq_zero] at h; rw [← h, norm_one] at hzq; exact lt_irrefl _ hzq
    have := (hasSum_geometric_of_norm_lt_one hzq).mul_left (P * p ^ j /
      qPochhammer (p ^ 2) (p ^ 2) j)
    convert this using 1
    · funext n
      simp only [hE]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul]
      ring_nf
    · field_simp
  have h1 := hasSum_rows hs hrow
  have h2 := hasSum_cols hs hcol
  rw [(hasSum_cf hp hz).unique h1]
  exact h2

/-! ### (G), (H) and (I) for `|Tp| < 1` -/

variable {w : ℕ → ℂ}

lemma cωt_mul_pow (p Y : ℂ) (n s : ℕ) : cωt p (Y * p ^ n) s = cωt p Y s * (p ^ n) ^ s := by
  simp only [cωt, mul_pow]; ring

lemma summable_wcωt (hp : ‖p‖ < 1) (hw : IsWeight w) (Y : ℂ) :
    Summable fun s ↦ w s * cωt p Y s :=
  Summable.of_norm_bounded (summable_cu hp ‖Y‖) fun s ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw.norm_le s)).trans (norm_cωt_le' hp le_rfl s)

lemma norm_Tp_le (hp : ‖p‖ < 1) (T : ℂ) (m : ℕ) : ‖T * p ^ (m + 1)‖ ≤ ‖T * p‖ := by
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hp.le (by omega))
    (norm_nonneg _)

lemma one_add_ne {T : ℂ} (hT : ‖T * p‖ < 1) (hp : ‖p‖ < 1) (m : ℕ) : 1 + T * p ^ (m + 1) ≠ 0 :=
  fun h ↦ by
    have := norm_Tp_le hp T m
    rw [show T * p ^ (m + 1) = -1 by linear_combination h, norm_neg, norm_one] at this
    linarith

lemma norm_inv_one_add_le {T : ℂ} (hT : ‖T * p‖ < 1) (hp : ‖p‖ < 1) (m : ℕ) :
    ‖(1 + T * p ^ (m + 1))⁻¹‖ ≤ (1 - ‖T * p‖)⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (by linarith) ?_
  have h1 := norm_Tp_le hp T m
  have h2 := norm_sub_norm_le (1 : ℂ) (-(T * p ^ (m + 1)))
  rw [norm_one, norm_neg, sub_neg_eq_add] at h2
  linarith

/-- `F_w(T, Y) = Σ_s w(s)·p^{s(s+1)/2}Yˢ/(q; q)_s·f(−Tp^{s+1})`. -/
lemma hasSum_F_f (hp : ‖p‖ < 1) (hw : IsWeight w) {T : ℂ} (hT : ‖T * p‖ < 1) (Y : ℂ) :
    HasSum (fun s ↦ w s * cωt p Y s * cf p (-T * p ^ (s + 1))) (cF w p T Y) := by
  set D : ℕ × ℕ → ℂ := fun x ↦ w x.2 * cωt p Y x.2 *
    (qPochhammer p (p ^ 2) x.1 * (-T * p ^ (x.2 + 1)) ^ x.1) with hD
  have hs : Summable fun x ↦ ‖D x‖ := by
    have h1 := (summable_geometric_of_lt_one (norm_nonneg _) hT).mul_left (cBp p)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (h1.mul_of_nonneg (summable_cu hp ‖Y‖) (fun _ ↦ by unfold cBp; positivity)
        (cu_nonneg hp (norm_nonneg _)))
    rw [hD]
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_pow, neg_mul, norm_neg]
    have a1 := hw.norm_le x.2
    have a2 := norm_cωt_le' hp (le_refl ‖Y‖) x.2
    have a3 := norm_pq_le hp x.1
    have a4 : ‖T * p ^ (x.2 + 1)‖ ^ x.1 ≤ ‖T * p‖ ^ x.1 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_Tp_le hp T x.2) _
    have a5 := cu_nonneg hp (norm_nonneg Y) x.2
    have a6 : 0 ≤ cBp p := (Real.exp_pos _).le
    calc ‖w x.2‖ * ‖cωt p Y x.2‖ * (‖qPochhammer p (p ^ 2) x.1‖ * ‖T * p ^ (x.2 + 1)‖ ^ x.1)
        ≤ 1 * cu p ‖Y‖ x.2 * (cBp p * ‖T * p‖ ^ x.1) := by gcongr
      _ = _ := by ring
  have hrow : ∀ n, HasSum (fun s ↦ D (n, s)) (cFt w p T Y n) := fun n ↦ by
    have := (summable_wcωt hp hw (Y * p ^ n)).hasSum.mul_left
      ((-T) ^ n * p ^ n * qPochhammer p (p ^ 2) n)
    rw [show cFt w p T Y n = (-T) ^ n * p ^ n * qPochhammer p (p ^ 2) n *
      ∑' b, w b * cωt p (Y * p ^ n) b from rfl]
    convert this using 1
    funext s
    simp only [hD, cωt_mul_pow]
    rw [mul_pow, ← pow_mul, show (s + 1) * n = n + n * s by ring, pow_add, pow_mul]
    ring
  have hcol : ∀ s, HasSum (fun n ↦ D (n, s)) (w s * cωt p Y s * cf p (-T * p ^ (s + 1))) :=
    fun s ↦ by
      have hz : ‖-T * p ^ (s + 1)‖ < 1 := by
        rw [neg_mul, norm_neg]; exact (norm_Tp_le hp T s).trans_lt hT
      exact (hasSum_cf hp hz).mul_left _
  have h1 := hasSum_rows hs hrow
  rw [cF, h1.tsum_eq]
  exact hasSum_cols hs hcol

/-- (G): `F_w(T, Y) = (p; q)∞·Σ_{s,j} w(s)p^{s(s+1)/2+j}Yˢ/((q; q)_s(q; q)_j(1 + Tp^{s+2j+1}))`
for `|Tp| < 1`. -/
theorem hasSum_G (hp : ‖p‖ < 1) (hw : IsWeight w) {T : ℂ} (hT : ‖T * p‖ < 1) (Y : ℂ) :
    HasSum (cG w p T Y) (cF w p T Y) := by
  set P := qPochhammerInf p (p ^ 2)
  have hs : Summable fun x ↦ ‖cG w p T Y x‖ := by
    have h1 : Summable fun j : ℕ ↦ ‖P‖ * (‖p‖ ^ j * (cc p)⁻¹ * (1 - ‖T * p‖)⁻¹) :=
      (((summable_geometric_of_lt_one (norm_nonneg p) hp).mul_right _).mul_right _).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      ((summable_cu hp ‖Y‖).mul_of_nonneg h1 (cu_nonneg hp (norm_nonneg _))
        (fun _ ↦ by have := cc_pos hp; have : 0 < 1 - ‖T * p‖ := by linarith
                    positivity))
    have a1 := hw.norm_le x.1
    have a2 := norm_cωt_le' hp (le_refl ‖Y‖) x.1
    have a3 := norm_inv_qq_le hp x.2
    have a4 := norm_inv_one_add_le hT hp (x.1 + 2 * x.2)
    have := cu_nonneg hp (norm_nonneg Y) x.1
    have := (inv_pos.mpr (cc_pos hp)).le
    simp only [cG, div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
    calc ‖w x.1‖ * ‖cωt p Y x.1‖ * (‖P‖ * ‖p‖ ^ x.2 * (‖(qPochhammer (p ^ 2) (p ^ 2) x.2)⁻¹‖ *
          ‖(1 + T * p ^ (x.1 + 2 * x.2 + 1))⁻¹‖))
        ≤ 1 * cu p ‖Y‖ x.1 * (‖P‖ * ‖p‖ ^ x.2 * ((cc p)⁻¹ * (1 - ‖T * p‖)⁻¹)) := by gcongr
      _ = _ := by rw [norm_mul]; ring
  have hrow : ∀ s, HasSum (fun j ↦ cG w p T Y (s, j))
      (w s * cωt p Y s * cf p (-T * p ^ (s + 1))) := fun s ↦ by
    have hz : ‖-T * p ^ (s + 1)‖ < 1 := by
      rw [neg_mul, norm_neg]; exact (norm_Tp_le hp T s).trans_lt hT
    have := (hasSum_cf_poles hp hz).mul_left (w s * cωt p Y s)
    convert this using 2 with j
    simp only [cG]
    rw [show (1 : ℂ) - -T * p ^ (s + 1) * (p ^ 2) ^ j = 1 + T * p ^ (s + 2 * j + 1) by
      rw [← pow_mul, show s + 2 * j + 1 = (s + 1) + 2 * j by ring, pow_add]; ring]
  have h1 := hasSum_rows hs hrow
  rw [(hasSum_F_f hp hw hT Y).unique h1]
  exact hs.of_norm.hasSum

/-- (H): `F_w(T, Y) = Σ_k w(k)·C_{k+1}(Y)/(1 + Tp^{k+1})` for `|Tp| < 1`. -/
theorem hasSum_H (hp : ‖p‖ < 1) (hw : IsWeight w) {T : ℂ} (hT : ‖T * p‖ < 1) (Y : ℂ) :
    HasSum (fun k ↦ w k * (cC p Y k / (1 + T * p ^ (k + 1)))) (cF w p T Y) := by
  refine (hasSum_regroup 2 two_pos (hasSum_G hp hw hT Y)).congr_fun fun k ↦ ?_
  rw [cC, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h2j : 2 * j ≤ k := by
    have := Finset.mem_range.mp hj
    omega
  simp only [cG, cωt]
  rw [hw.sub_two k j h2j, show k - 2 * j + 2 * j + 1 = k + 1 by omega, pow_add]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- (I): `Σ_k C_{k+1}(Y)uᵏ = (p; q)∞·ω₀(Yu)/(pu²; q)∞` for `|pu²| < 1`. -/
theorem hasSum_I (hp : ‖p‖ < 1) (Y : ℂ) {u : ℂ} (hu : ‖p * u ^ 2‖ < 1) :
    HasSum (fun k ↦ cC p Y k * u ^ k)
      (qPochhammerInf p (p ^ 2) * cω p (Y * u) / qPochhammerInf (p * u ^ 2) (p ^ 2)) := by
  have hq := norm_sq_lt_one hp
  have h1 : Summable fun s ↦ ‖cωt p (Y * u) s‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ norm_cωt_le' hp le_rfl s)
      (summable_cu hp _)
  have h2 : Summable fun j : ℕ ↦ ‖(p * u ^ 2) ^ j / qPochhammer (p ^ 2) (p ^ 2) j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_pow_div_qPochhammer_le hq le_rfl j)
      ((summable_geometric_of_lt_one (norm_nonneg _) hu).div_const _)
  have hm := ((hasSum_cω hp (Y * u)).mul (hasSum_inv_qPochhammerInf hq hu)
    (summable_mul_of_summable_norm h1 h2)).mul_left (qPochhammerInf p (p ^ 2))
  rw [mul_div_assoc, div_eq_mul_inv]
  refine (hasSum_regroup 2 two_pos hm).congr_fun fun k ↦ ?_
  rw [cC, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h2j : 2 * j ≤ k := by
    have := Finset.mem_range.mp hj
    omega
  have hk : u ^ k = u ^ (k - 2 * j) * (u ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h2j]
  simp only [cωt]
  rw [hk, pow_add, mul_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### `|C_{k+1}(Y)| ≤ K·|p|^{k/2}` -/

/-- `σ = |p|^{1/2}`. -/
noncomputable def cσ (p : ℂ) : ℝ := Real.sqrt ‖p‖

lemma cσ_pos (hp0 : p ≠ 0) : 0 < cσ p := Real.sqrt_pos.mpr (norm_pos_iff.mpr hp0)

lemma cσ_lt_one (hp : ‖p‖ < 1) : cσ p < 1 := by
  rw [cσ, Real.sqrt_lt' one_pos]; simpa using hp

lemma cσ_sq (p : ℂ) : cσ p ^ 2 = ‖p‖ := Real.sq_sqrt (norm_nonneg p)

/-- `Θ(R) = Σ_s σ^{s²}Rˢ`. -/
noncomputable def cΘ (p : ℂ) (R : ℝ) : ℝ := ∑' s : ℕ, cσ p ^ (s ^ 2) * R ^ s

lemma summable_Θ (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun s : ℕ ↦ cσ p ^ (s ^ 2) * R ^ s := by
  have h0 := cσ_pos hp0
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    (summable_pow_choose_two_mul_pow h0 (cσ_lt_one hp) R)
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le (cσ_lt_one hp).le ?_)
    (pow_nonneg hR _)
  rw [Nat.choose_two_right]
  calc s * (s - 1) / 2 ≤ s * (s - 1) := Nat.div_le_self _ _
    _ ≤ s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma two_mul_choose (s : ℕ) : 2 * (s + 1).choose 2 = s ^ 2 + s := by
  induction s with
  | zero => rfl
  | succ n ih => rw [choose_two_succ', mul_add, ih]; ring

/-- The constant `K(R) = |(p; q)∞|·c⁻²·Θ(R)`. -/
noncomputable def cK (p : ℂ) (R : ℝ) : ℝ := ‖qPochhammerInf p (p ^ 2)‖ * (cc p)⁻¹ ^ 2 * cΘ p R

lemma norm_cC_le (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {R : ℝ} {Y : ℂ} (hY : ‖Y‖ ≤ R) (k : ℕ) :
    ‖cC p Y k‖ ≤ cK p R * cσ p ^ k := by
  have hR : 0 ≤ R := (norm_nonneg Y).trans hY
  have hσ := cσ_pos hp0
  have hc := inv_pos.mpr (cc_pos hp)
  set g : ℕ → ℝ := fun s ↦ cσ p ^ (s ^ 2) * R ^ s with hg
  have hterm : ∀ j ∈ range (k / 2 + 1), ‖p ^ ((k - 2 * j + 1).choose 2 + j) * Y ^ (k - 2 * j) /
      (qPochhammer (p ^ 2) (p ^ 2) (k - 2 * j) * qPochhammer (p ^ 2) (p ^ 2) j)‖ ≤
      (cc p)⁻¹ ^ 2 * cσ p ^ k * g (k - 2 * j) := fun j hj ↦ by
    have h2j : 2 * j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have e : ‖p‖ ^ ((k - 2 * j + 1).choose 2 + j) = cσ p ^ k * cσ p ^ ((k - 2 * j) ^ 2) := by
      rw [← cσ_sq, ← pow_mul, ← pow_add, mul_add, two_mul_choose]
      congr 1
      have : k - 2 * j + 2 * j = k := Nat.sub_add_cancel h2j
      nlinarith
    rw [e]
    have a1 := norm_inv_qq_le hp (k - 2 * j)
    have a2 := norm_inv_qq_le hp j
    calc cσ p ^ k * cσ p ^ ((k - 2 * j) ^ 2) * ‖Y‖ ^ (k - 2 * j) *
        (‖(qPochhammer (p ^ 2) (p ^ 2) (k - 2 * j))⁻¹‖ * ‖(qPochhammer (p ^ 2) (p ^ 2) j)⁻¹‖)
        ≤ cσ p ^ k * cσ p ^ ((k - 2 * j) ^ 2) * R ^ (k - 2 * j) * ((cc p)⁻¹ * (cc p)⁻¹) := by
          gcongr
      _ = _ := by rw [hg]; ring
  have hsum : ∑ j ∈ range (k / 2 + 1), g (k - 2 * j) ≤ cΘ p R := by
    have hinj : Set.InjOn (fun j ↦ k - 2 * j) (range (k / 2 + 1) : Set ℕ) := fun a ha b hb h ↦ by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
      simp only at h; omega
    rw [← Finset.sum_image (g := fun j ↦ k - 2 * j) (f := g) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := range (k + 1)) ?_
      (fun _ _ _ ↦ by rw [hg]; positivity)).trans
      ((summable_Θ hp hp0 hR).sum_le_tsum _ (fun _ _ ↦ by rw [hg]; positivity))
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact Finset.mem_range.mpr (by omega)
  rw [cC, norm_mul]
  calc _ ≤ ‖qPochhammerInf p (p ^ 2)‖ * ∑ j ∈ range (k / 2 + 1),
        (cc p)⁻¹ ^ 2 * cσ p ^ k * g (k - 2 * j) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ‖qPochhammerInf p (p ^ 2)‖ * ((cc p)⁻¹ ^ 2 * cσ p ^ k * cΘ p R) := by
        rw [← Finset.mul_sum]; gcongr
    _ = _ := by rw [cK]; ring

lemma summable_cK (hp : ‖p‖ < 1) (R : ℝ) : Summable fun k : ℕ ↦ cK p R * cσ p ^ k :=
  (summable_geometric_of_lt_one (Real.sqrt_nonneg _) (cσ_lt_one hp)).mul_left _

/-! ### (H) away from the poles -/

/-- `T` is not a pole of `F̂_w`: `1 + Tp^{k+1} ≠ 0` whenever `w(k) ≠ 0`. -/
def NotPole (w : ℕ → ℂ) (p T : ℂ) : Prop := ∀ k, w k ≠ 0 → 1 + T * p ^ (k + 1) ≠ 0

lemma exists_lower_finite (g : ℕ → ℝ) (P : ℕ → Prop) (hg : ∀ k, P k → 0 < g k) (N : ℕ) :
    ∃ δ > 0, ∀ k < N, P k → δ ≤ g k := by
  induction N with
  | zero => exact ⟨1, one_pos, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases hN : P N
    · refine ⟨min δ (g N), lt_min hδ (hg N hN), fun k hk hPk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact (min_le_left _ _).trans (h k hk hPk)
      · exact min_le_right _ _
    · refine ⟨δ, hδ, fun k hk hPk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h k hk hPk
      · exact absurd hPk hN

/-- Near a point that is not a pole, `|1 + Tp^{k+1}|` is bounded below uniformly in `k`. -/
lemma local_lower (hp : ‖p‖ < 1) {T₀ : ℂ} (h : NotPole w p T₀) :
    ∃ r > 0, ∃ δ > 0, ∀ T ∈ ball T₀ r, ∀ k, w k ≠ 0 → δ ≤ ‖1 + T * p ^ (k + 1)‖ := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, ‖T₀‖ * ‖p‖ ^ (k + 1) ≤ 1 / 2 := by
    have ht : Tendsto (fun k : ℕ ↦ ‖T₀‖ * ‖p‖ ^ (k + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg p) hp).comp
        (tendsto_add_atTop_nat 1)).const_mul ‖T₀‖
    exact (eventually_atTop.mp (ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_lower_finite (fun k ↦ ‖1 + T₀ * p ^ (k + 1)‖) (fun k ↦ w k ≠ 0)
    (fun k hk ↦ norm_pos_iff.mpr (h k hk)) N
  set δ₀ := min δ₁ (1 / 2) with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min hδ₁ (by norm_num)
  have h₀ : ∀ k, w k ≠ 0 → δ₀ ≤ ‖1 + T₀ * p ^ (k + 1)‖ := fun k hk ↦ by
    rcases lt_or_ge k N with hkN | hkN
    · exact (min_le_left _ _).trans (h₁ k hkN hk)
    · have h2 := norm_sub_norm_le (1 : ℂ) (-(T₀ * p ^ (k + 1)))
      rw [norm_one, norm_neg, sub_neg_eq_add, norm_mul, norm_pow] at h2
      have := hN k hkN
      exact (min_le_right _ _).trans (by linarith)
  refine ⟨δ₀ / 2, by positivity, δ₀ / 2, by positivity, fun T hT k hk ↦ ?_⟩
  have hT' : ‖T - T₀‖ < δ₀ / 2 := by rwa [mem_ball, dist_eq_norm] at hT
  have hpk : ‖p‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hp.le
  have e : 1 + T * p ^ (k + 1) = (1 + T₀ * p ^ (k + 1)) + (T - T₀) * p ^ (k + 1) := by ring
  have h3 := norm_sub_norm_le (1 + T₀ * p ^ (k + 1)) (-((T - T₀) * p ^ (k + 1)))
  rw [norm_neg, sub_neg_eq_add, ← e, norm_mul, norm_pow] at h3
  have h4 : ‖T - T₀‖ * ‖p‖ ^ (k + 1) ≤ ‖T - T₀‖ := mul_le_of_le_one_right (norm_nonneg _) hpk
  linarith [h₀ k hk]

lemma ball_subset_notPole (hp : ‖p‖ < 1) {T₀ : ℂ} (h : NotPole w p T₀) :
    ∃ r > 0, ball T₀ r ⊆ {T | NotPole w p T} := by
  obtain ⟨r, hr, δ, hδ, hb⟩ := local_lower hp h
  exact ⟨r, hr, fun T hT k hk h0 ↦ by
    have := hb T hT k hk; rw [h0, norm_zero] at this; linarith⟩

lemma notPole_mem_nhds (hp : ‖p‖ < 1) {T₀ : ℂ} (h : NotPole w p T₀) :
    {T | NotPole w p T} ∈ 𝓝 T₀ := by
  obtain ⟨r, hr, hs⟩ := ball_subset_notPole hp h
  exact Filter.mem_of_superset (ball_mem_nhds T₀ hr) hs

lemma differentiableOn_term (Y c : ℂ) (k : ℕ) (U : Set ℂ)
    (hU : ∀ T ∈ U, c ≠ 0 → 1 + T * p ^ (k + 1) ≠ 0) :
    DifferentiableOn ℂ (fun T ↦ c * (cC p Y k / (1 + T * p ^ (k + 1)))) U := by
  by_cases hc : c = 0
  · simp only [hc, zero_mul]; exact differentiableOn_const 0
  · exact (differentiableOn_const c).mul ((differentiableOn_const _).div
      ((differentiableOn_const 1).add (differentiableOn_id.mul (differentiableOn_const _)))
      fun T hT ↦ hU T hT hc)

/-- Local summable bounds of the terms of (H). -/
lemma local_bound_H (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (Y : ℂ) {T₀ : ℂ}
    (h : NotPole w p T₀) : ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      (∀ k, DifferentiableOn ℂ (fun T ↦ w k * (cC p Y k / (1 + T * p ^ (k + 1)))) (ball T₀ r)) ∧
      ∀ k, ∀ T ∈ ball T₀ r, ‖w k * (cC p Y k / (1 + T * p ^ (k + 1)))‖ ≤ u k := by
  obtain ⟨r, hr, δ, hδ, hb⟩ := local_lower hp h
  refine ⟨r, hr, fun k ↦ cK p ‖Y‖ * cσ p ^ k / δ, (summable_cK hp _).div_const _,
    fun k ↦ differentiableOn_term Y (w k) k _ fun T hT hk h0 ↦ ?_, fun k T hT ↦ ?_⟩
  · have := hb T hT k hk; rw [h0, norm_zero] at this; linarith
  · by_cases hk : w k = 0
    · rw [hk, zero_mul, norm_zero]
      have := norm_cC_le hp hp0 (le_refl ‖Y‖) k
      exact div_nonneg ((norm_nonneg _).trans this) hδ.le
    rw [norm_mul, norm_div]
    have h1 := hb T hT k hk
    have h2 := norm_cC_le hp hp0 (le_refl ‖Y‖) k
    calc ‖w k‖ * (‖cC p Y k‖ / ‖1 + T * p ^ (k + 1)‖) ≤ 1 * (cK p ‖Y‖ * cσ p ^ k / δ) := by
          have := (norm_nonneg _).trans h2
          gcongr
          exact hw k
      _ = _ := one_mul _

/-- (H) converges at every `T` that is not a pole. -/
theorem summable_H (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (Y : ℂ) {T : ℂ}
    (h : NotPole w p T) : Summable fun k ↦ w k * (cC p Y k / (1 + T * p ^ (k + 1))) := by
  obtain ⟨r, hr, u, hu, -, hb⟩ := local_bound_H hp hp0 hw Y h
  exact Summable.of_norm_bounded hu fun k ↦ hb k T (mem_ball_self hr)

/-- `F̂_w` is holomorphic away from its poles. -/
theorem differentiableOn_FH (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (Y : ℂ) :
    DifferentiableOn ℂ (fun T ↦ cFH w p T Y) {T | NotPole w p T} :=
  differentiableOn_tsum_of_locally_bounded fun _ hT ↦ local_bound_H hp hp0 hw Y hT

/-- Two poles `−p^{−k−1}` with different `k` are different. -/
lemma pole_unique (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {T : ℂ} {k k₀ : ℕ}
    (h₀ : 1 + T * p ^ (k₀ + 1) = 0) (h : 1 + T * p ^ (k + 1) = 0) : k = k₀ := by
  have hT : T ≠ 0 := by rintro rfl; simp at h
  have e : p ^ (k + 1) = p ^ (k₀ + 1) := mul_left_cancel₀ hT (by linear_combination h - h₀)
  have e' : ‖p‖ ^ (k + 1) = ‖p‖ ^ (k₀ + 1) := by rw [← norm_pow, ← norm_pow, e]
  have := pow_right_injective₀ (norm_pos_iff.mpr hp0) hp.ne e'
  omega

/-- The weight without the index `k₀`. -/
def wOff (w : ℕ → ℂ) (k₀ : ℕ) (k : ℕ) : ℂ := if k = k₀ then 0 else w k

lemma norm_wOff_le (hw : ∀ k, ‖w k‖ ≤ 1) (k₀ k : ℕ) : ‖wOff w k₀ k‖ ≤ 1 := by
  unfold wOff; split_ifs <;> simp [hw]

lemma FH_eq_wOff (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (Y : ℂ) (k₀ : ℕ) {T : ℂ}
    (h : NotPole (wOff w k₀) p T) :
    cFH w p T Y = cFH (wOff w k₀) p T Y + w k₀ * (cC p Y k₀ / (1 + T * p ^ (k₀ + 1))) := by
  have hs := summable_H hp hp0 (norm_wOff_le hw k₀) Y h
  have e : ∀ k, w k * (cC p Y k / (1 + T * p ^ (k + 1))) =
      wOff w k₀ k * (cC p Y k / (1 + T * p ^ (k + 1))) +
        if k = k₀ then w k₀ * (cC p Y k₀ / (1 + T * p ^ (k₀ + 1))) else 0 := fun k ↦ by
    unfold wOff; split_ifs with hk
    · subst hk; ring
    · ring
  rw [cFH, tsum_congr e, Summable.tsum_add hs (hasSum_ite_eq k₀ _).summable, tsum_ite_eq]
  rfl

/-- At most simple poles: `F̂_w − w(k₀)C_{k₀+1}/(1 + Tp^{k₀+1})` is holomorphic where the other
terms have no pole, in particular near `T = −p^{−k₀−1}`. -/
theorem differentiableOn_FH_sub (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (Y : ℂ)
    (k₀ : ℕ) : DifferentiableOn ℂ
      (fun T ↦ cFH w p T Y - w k₀ * (cC p Y k₀ / (1 + T * p ^ (k₀ + 1))))
      {T | NotPole (wOff w k₀) p T} :=
  (differentiableOn_FH hp hp0 (norm_wOff_le hw k₀) Y).congr fun T hT ↦ by
    rw [FH_eq_wOff hp hp0 hw Y k₀ hT]
    ring

/-- `F̂_w` is meromorphic on `ℂ`. -/
theorem meromorphicAt_FH (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (Y T₀ : ℂ) :
    MeromorphicAt (fun T ↦ cFH w p T Y) T₀ := by
  by_cases h : NotPole w p T₀
  · exact ((differentiableOn_FH hp hp0 hw Y).analyticAt (notPole_mem_nhds hp h)).meromorphicAt
  · simp only [NotPole, not_forall, not_not] at h
    obtain ⟨k₀, -, hk₀⟩ := h
    have h' : NotPole (wOff w k₀) p T₀ := fun k hk h0 ↦ by
      have hkk : k ≠ k₀ := fun e ↦ by simp [wOff, e] at hk
      exact hkk (pole_unique hp hp0 hk₀ h0)
    have ha := ((differentiableOn_FH_sub hp hp0 hw Y k₀).analyticAt
      (notPole_mem_nhds hp h')).meromorphicAt
    have e : (fun T ↦ cFH w p T Y) = fun T ↦ (cFH w p T Y - w k₀ * (cC p Y k₀ /
        (1 + T * p ^ (k₀ + 1)))) + w k₀ * (cC p Y k₀ / (1 + T * p ^ (k₀ + 1))) := by
      funext T; ring
    rw [e]
    exact ha.add (by fun_prop)

/-! ### The entire functions `ℋ`, `ℋ_e`, `ℋ_o` -/

/-- `Π_{i≥0, i≠i₀}(1 + aTbⁱ) = (−aT; b)_{i₀}·(−aTb^{i₀+1}; b)∞`. -/
noncomputable def cPo (a b T : ℂ) (i₀ : ℕ) : ℂ :=
  qPochhammer (-(a * T)) b i₀ * qPochhammerInf (-(a * T) * b ^ (i₀ + 1)) b

lemma cPo_mul {b : ℂ} (hb : ‖b‖ < 1) (a T : ℂ) (i₀ : ℕ) :
    (1 + a * T * b ^ i₀) * cPo a b T i₀ = qPochhammerInf (-(a * T)) b := by
  rw [qPochhammerInf_eq_qPochhammer_mul _ hb (i₀ + 1), qPochhammer_succ', cPo]
  ring

lemma norm_cPo_le {b : ℂ} (hb : ‖b‖ < 1) (a : ℂ) {R : ℝ} {T : ℂ} (hT : ‖T‖ ≤ R) (i₀ : ℕ) :
    ‖cPo a b T i₀‖ ≤ Real.exp (‖a‖ * R / (1 - ‖b‖)) ^ 2 := by
  have hb1 : 0 < 1 - ‖b‖ := by linarith
  have h1 : ‖-(a * T)‖ ≤ ‖a‖ * R := by
    rw [norm_neg, norm_mul]; exact mul_le_mul_of_nonneg_left hT (norm_nonneg _)
  have h2 : ‖-(a * T) * b ^ (i₀ + 1)‖ ≤ ‖a‖ * R := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb.le)).trans h1
  rw [cPo, norm_mul, sq]
  gcongr
  · exact (norm_qPochhammer_le _ hb i₀).trans (Real.exp_le_exp.mpr (by gcongr))
  · exact (norm_qPochhammerInf_le _ hb).trans (Real.exp_le_exp.mpr (by gcongr))

lemma differentiable_cPo {b : ℂ} (hb : ‖b‖ < 1) (a : ℂ) (i₀ : ℕ) :
    Differentiable ℂ fun T ↦ cPo a b T i₀ := by
  have h1 : Differentiable ℂ fun T ↦ qPochhammer (-(a * T)) b i₀ := by
    simp only [qPochhammer]; fun_prop
  have h2 : Differentiable ℂ fun T ↦ qPochhammerInf (-(a * T) * b ^ (i₀ + 1)) b :=
    (differentiable_qPochhammerInf hb).comp (by fun_prop)
  exact h1.mul h2

lemma differentiable_cC (p : ℂ) (k : ℕ) : Differentiable ℂ fun Y ↦ cC p Y k := by
  unfold cC; fun_prop

/-- `ℋ_w(T, Y) = Σ_k w(k)·C_{k+1}(Y)·Π_{i≠ι(k)}(1 + aTbⁱ)`; with `a b^{ι(k)} = p^{k+1}` this is
`(−aT; b)∞·F̂_w(T, Y)` (`HH_eq`). -/
noncomputable def cHH (w : ℕ → ℂ) (a b : ℂ) (ι : ℕ → ℕ) (p T Y : ℂ) : ℂ :=
  ∑' k : ℕ, w k * cC p Y k * cPo a b T (ι k)

/-- `ℋ_w` is entire in `(T, Y)`. -/
theorem differentiable_HH (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hw : ∀ k, ‖w k‖ ≤ 1) (a : ℂ) {b : ℂ}
    (hb : ‖b‖ < 1) (ι : ℕ → ℕ) :
    Differentiable ℂ fun x : ℂ × ℂ ↦ cHH w a b ι p x.1 x.2 := by
  rw [← differentiableOn_univ]
  refine differentiableOn_tsum_of_locally_bounded fun x₀ _ ↦ ?_
  set R := ‖x₀‖ + 1
  set B := Real.exp (‖a‖ * R / (1 - ‖b‖)) ^ 2
  refine ⟨1, one_pos, fun k ↦ cK p R * cσ p ^ k * B, (summable_cK hp R).mul_right _,
    fun k ↦ ?_, fun k y hy ↦ ?_⟩
  · exact (((differentiable_const _).mul ((differentiable_cC p k).comp differentiable_snd)).mul
      ((differentiable_cPo hb a (ι k)).comp differentiable_fst)).differentiableOn
  · have hy' : ‖y‖ ≤ R := by
      have := mem_ball_iff_norm.mp hy
      have := norm_le_norm_add_norm_sub' y x₀
      linarith [norm_sub_rev y x₀]
    have h1 := norm_cC_le hp hp0 ((norm_snd_le y).trans hy') k
    have h2 := norm_cPo_le hb a ((norm_fst_le y).trans hy') (ι k)
    rw [norm_mul, norm_mul]
    calc ‖w k‖ * ‖cC p y.2 k‖ * ‖cPo a b y.1 (ι k)‖ ≤ 1 * (cK p R * cσ p ^ k) * B := by
          have := (norm_nonneg _).trans h1
          gcongr
          exact hw k
      _ = _ := by ring

/-- `ℋ_w = (−aT; b)∞·F̂_w` away from the poles of `F̂_w`. -/
theorem HH_eq {a b : ℂ} (hb : ‖b‖ < 1)
    {ι : ℕ → ℕ} (hι : ∀ k, w k ≠ 0 → a * b ^ ι k = p ^ (k + 1)) (Y : ℂ) {T : ℂ}
    (h : NotPole w p T) :
    cHH w a b ι p T Y = qPochhammerInf (-(a * T)) b * cFH w p T Y := by
  rw [cFH, ← tsum_mul_left, cHH]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : w k = 0
  · simp [hk]
  have hne := h k hk
  have e := cPo_mul hb a T (ι k)
  rw [show a * T * b ^ ι k = T * p ^ (k + 1) by rw [← hι k hk]; ring] at e
  rw [← e]
  field_simp

/-! ### The weights `1`, `χe`, `χo` -/

lemma cFt_one (p T Y : ℂ) (n : ℕ) :
    cFt 1 p T Y n = (-T) ^ n * p ^ n * qPochhammer p (p ^ 2) n * cω p (Y * p ^ n) := by
  rw [cFt, cωw_one]

lemma notPole_one_iff {T : ℂ} : NotPole 1 p T ↔ ∀ k, 1 + T * p ^ (k + 1) ≠ 0 := by
  simp [NotPole]

lemma notPole_wOff_one_iff {T : ℂ} {k₀ : ℕ} :
    NotPole (wOff 1 k₀) p T ↔ ∀ k, k ≠ k₀ → 1 + T * p ^ (k + 1) ≠ 0 := by
  simp only [NotPole, wOff]
  refine forall_congr' fun k ↦ ?_
  split_ifs with hk <;> simp [hk]

lemma χe_ne_zero {k : ℕ} : χe k ≠ 0 ↔ Even k := by unfold χe; split_ifs with h <;> simp [h]

lemma χo_ne_zero {k : ℕ} : χo k ≠ 0 ↔ ¬Even k := by unfold χo; split_ifs with h <;> simp [h]

lemma notPole_χe_iff {T : ℂ} : NotPole χe p T ↔ ∀ k, Even k → 1 + T * p ^ (k + 1) ≠ 0 := by
  simp only [NotPole, χe_ne_zero]

lemma notPole_χo_iff {T : ℂ} : NotPole χo p T ↔ ∀ k, ¬Even k → 1 + T * p ^ (k + 1) ≠ 0 := by
  simp only [NotPole, χo_ne_zero]

lemma notPole_of_norm {w : ℕ → ℂ} (hp : ‖p‖ < 1) {T : ℂ} (hT : ‖T * p‖ < 1) : NotPole w p T :=
  fun k _ ↦ one_add_ne hT hp k

lemma norm_one_le (k : ℕ) : ‖(1 : ℕ → ℂ) k‖ ≤ 1 := by simp

lemma ι_one (p : ℂ) (k : ℕ) : (1 : ℕ → ℂ) k ≠ 0 → p * p ^ id k = p ^ (k + 1) := fun _ ↦ by
  rw [id, pow_succ']

lemma ι_e (p : ℂ) (k : ℕ) : χe k ≠ 0 → p * (p ^ 2) ^ (k / 2) = p ^ (k + 1) := fun h ↦ by
  rw [← pow_mul, Nat.two_mul_div_two_of_even (χe_ne_zero.mp h), pow_succ']

lemma ι_o (p : ℂ) (k : ℕ) : χo k ≠ 0 → p ^ 2 * (p ^ 2) ^ (k / 2) = p ^ (k + 1) := fun h ↦ by
  have := Nat.not_even_iff.mp (χo_ne_zero.mp h)
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-! ### The tagged statements -/

/-- Lemma P98 (iii) over `ℂ`: for `0 < |p| < 1`, `q = p²` and every `Y`:
(G) and (H) for `|Tp| < 1`; (I) for `|pu²| < 1` (that is `|u| < |p|^{−1/2}`); the series (H)
converges for every `T` that is not of the form `−p^{−r}`, its sum `F̂` is holomorphic there,
meromorphic on `ℂ`, and `F̂ − C_r/(1 + Tpʳ)` is holomorphic near `−p^{−r}` (at most simple poles);
`F̂ = F` for `|Tp| < 1`; `ℋ(T, Y) = Σ_r C_r(Y)·Π_{k≠r}(1 + Tpᵏ)` is entire in `(T, Y)` and equals
`(−Tp; p)∞·F̂` away from the poles, so `ℋ = (−Tp; p)∞·F` for `|Tp| < 1`.

Scope: over `ℂ`, `p ≠ 0`; `F = cF 1 p` (`cFt_one`: the terms are `(−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ)`),
`C_{k+1} = cC p Y k`, `F̂ = cFH 1 p`, `ℋ = cHH 1 p p id p`; "entire in `T` and `Y`" is complex
differentiability on `ℂ × ℂ`. The identities (J), (K) and the Taylor coefficients `h_N` are in
`MockTheta.V117.lemmaP98_iii` (formal).
[formalises: v117 Lemma P98 (iii, analytic)] -/
theorem lemmaP98_iii_analytic (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (Y : ℂ) :
    (∀ T : ℂ, ‖T * p‖ < 1 → HasSum (cG 1 p T Y) (cF 1 p T Y) ∧
      HasSum (fun k ↦ cC p Y k / (1 + T * p ^ (k + 1))) (cF 1 p T Y)) ∧
    (∀ u : ℂ, ‖p * u ^ 2‖ < 1 → HasSum (fun k ↦ cC p Y k * u ^ k)
      (qPochhammerInf p (p ^ 2) * cω p (Y * u) / qPochhammerInf (p * u ^ 2) (p ^ 2))) ∧
    (∀ T : ℂ, (∀ k, 1 + T * p ^ (k + 1) ≠ 0) →
      Summable fun k ↦ cC p Y k / (1 + T * p ^ (k + 1))) ∧
    DifferentiableOn ℂ (fun T ↦ cFH 1 p T Y) {T | ∀ k, 1 + T * p ^ (k + 1) ≠ 0} ∧
    (∀ T₀ : ℂ, MeromorphicAt (fun T ↦ cFH 1 p T Y) T₀) ∧
    (∀ k₀ : ℕ, DifferentiableOn ℂ (fun T ↦ cFH 1 p T Y - cC p Y k₀ / (1 + T * p ^ (k₀ + 1)))
      {T | ∀ k, k ≠ k₀ → 1 + T * p ^ (k + 1) ≠ 0}) ∧
    (∀ T : ℂ, ‖T * p‖ < 1 → cFH 1 p T Y = cF 1 p T Y) ∧
    Differentiable ℂ (fun x : ℂ × ℂ ↦ cHH 1 p p id p x.1 x.2) ∧
    (∀ T : ℂ, (∀ k, 1 + T * p ^ (k + 1) ≠ 0) →
      cHH 1 p p id p T Y = qPochhammerInf (-(p * T)) p * cFH 1 p T Y) ∧
    (∀ T : ℂ, ‖T * p‖ < 1 → cHH 1 p p id p T Y = qPochhammerInf (-(p * T)) p * cF 1 p T Y) := by
  have hH : ∀ T : ℂ, ‖T * p‖ < 1 → HasSum (fun k ↦ cC p Y k / (1 + T * p ^ (k + 1)))
      (cF 1 p T Y) := fun T hT ↦ by
    simpa using hasSum_H hp isWeight_one hT Y
  have hFH : ∀ T : ℂ, ‖T * p‖ < 1 → cFH 1 p T Y = cF 1 p T Y := fun T hT ↦ by
    simpa [cFH] using (hH T hT).tsum_eq
  refine ⟨fun T hT ↦ ⟨hasSum_G hp isWeight_one hT Y, hH T hT⟩, fun u hu ↦ hasSum_I hp Y hu,
    fun T hT ↦ ?_, ?_, meromorphicAt_FH hp hp0 norm_one_le Y, fun k₀ ↦ ?_, hFH,
    differentiable_HH hp hp0 norm_one_le p hp id, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · simpa using summable_H hp hp0 norm_one_le Y (notPole_one_iff.mpr hT)
  · refine (differentiableOn_FH hp hp0 norm_one_le Y).mono fun T hT ↦ ?_
    exact notPole_one_iff.mpr hT
  · refine ((differentiableOn_FH_sub hp hp0 norm_one_le Y k₀).mono fun T hT ↦ ?_).congr
      fun T _ ↦ by simp
    exact notPole_wOff_one_iff.mpr hT
  · exact HH_eq hp (ι_one p) Y (notPole_one_iff.mpr hT)
  · rw [HH_eq hp (ι_one p) Y (notPole_of_norm hp hT), hFH T hT]

/-- Lemma P98 (iv) over `ℂ`: for `0 < |p| < 1` and every `Y`, with `ω_e`, `ω_o` the even and odd
parts of `ω₀` and `F_e`, `F_o` the sums of (i) with them: for `|Tp| < 1`,
`F_e = Σ_{k even} C_{k+1}/(1 + Tp^{k+1})` and `F_o = Σ_{k odd} C_{k+1}/(1 + Tp^{k+1})`; these
series define `F̂_e`, `F̂_o`, holomorphic away from `T = −p^{−r}` with `r` odd, resp. `r` even;
`ℋ_e = (−pT; q)∞F_e` and `ℋ_o = (−qT; q)∞F_o` extend to entire functions of `(T, Y)`.

Scope: over `ℂ`, `p ≠ 0`; `F_e = cF χe p`, `F_o = cF χo p` (`χe`, `χo` the indicators of even
and odd `s`, `cωw χe = ω_e`); `F̂_e = cFH χe p`, `F̂_o = cFH χo p`; `ℋ_e = cHH χe p q (·/2) p`,
`ℋ_o = cHH χo q q (·/2) p`, which equal `(−pT; q)∞·F̂_e`, `(−qT; q)∞·F̂_o` away from the poles;
"entire in `T` and `Y`" is complex differentiability on `ℂ × ℂ`. The identities of (iv) are in
`MockTheta.V117.lemmaP98_iv` (formal).
[formalises: v117 Lemma P98 (iv, analytic)] -/
theorem lemmaP98_iv_analytic (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (Y : ℂ) :
    (∀ T : ℂ, ‖T * p‖ < 1 →
      HasSum (fun k ↦ χe k * (cC p Y k / (1 + T * p ^ (k + 1)))) (cF χe p T Y) ∧
      HasSum (fun k ↦ χo k * (cC p Y k / (1 + T * p ^ (k + 1)))) (cF χo p T Y)) ∧
    DifferentiableOn ℂ (fun T ↦ cFH χe p T Y) {T | ∀ k, Even k → 1 + T * p ^ (k + 1) ≠ 0} ∧
    DifferentiableOn ℂ (fun T ↦ cFH χo p T Y) {T | ∀ k, ¬Even k → 1 + T * p ^ (k + 1) ≠ 0} ∧
    Differentiable ℂ (fun x : ℂ × ℂ ↦ cHH χe p (p ^ 2) (· / 2) p x.1 x.2) ∧
    Differentiable ℂ (fun x : ℂ × ℂ ↦ cHH χo (p ^ 2) (p ^ 2) (· / 2) p x.1 x.2) ∧
    (∀ T : ℂ, (∀ k, Even k → 1 + T * p ^ (k + 1) ≠ 0) →
      cHH χe p (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p * T)) (p ^ 2) * cFH χe p T Y) ∧
    (∀ T : ℂ, (∀ k, ¬Even k → 1 + T * p ^ (k + 1) ≠ 0) →
      cHH χo (p ^ 2) (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p ^ 2 * T)) (p ^ 2) *
        cFH χo p T Y) ∧
    (∀ T : ℂ, ‖T * p‖ < 1 →
      cHH χe p (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p * T)) (p ^ 2) * cF χe p T Y ∧
      cHH χo (p ^ 2) (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p ^ 2 * T)) (p ^ 2) *
        cF χo p T Y) := by
  have hq := norm_sq_lt_one hp
  have he := isWeight_χe.norm_le
  have ho := isWeight_χo.norm_le
  refine ⟨fun T hT ↦ ⟨hasSum_H hp isWeight_χe hT Y, hasSum_H hp isWeight_χo hT Y⟩,
    (differentiableOn_FH hp hp0 he Y).mono fun T hT ↦ notPole_χe_iff.mpr hT,
    (differentiableOn_FH hp hp0 ho Y).mono fun T hT ↦ notPole_χo_iff.mpr hT,
    differentiable_HH hp hp0 he p hq _, differentiable_HH hp hp0 ho _ hq _,
    fun T hT ↦ HH_eq hq (ι_e p) Y (notPole_χe_iff.mpr hT),
    fun T hT ↦ HH_eq hq (ι_o p) Y (notPole_χo_iff.mpr hT), fun T hT ↦ ⟨?_, ?_⟩⟩
  · rw [HH_eq hq (ι_e p) Y (notPole_of_norm hp hT), cFH,
      (hasSum_H hp isWeight_χe hT Y).tsum_eq]
  · rw [HH_eq hq (ι_o p) Y (notPole_of_norm hp hT), cFH,
      (hasSum_H hp isWeight_χo hT Y).tsum_eq]

set_option maxHeartbeats 400000 in
-- Elaborating the statement (the whole formal statement of `MockTheta.V117.lemmaP98` together
-- with the analytic parts) takes about twice the default budget.
open MockTheta.V117 MockTheta.Theorem31 MockTheta.V115 in
open scoped LaurentSeries in
/-- Lemma P98: the formal identities of (i)–(iv) (`MockTheta.V117.lemmaP98`) and the analytic
statements of (iii) and (iv) over `ℂ` (`lemmaP98_iii_analytic`, `lemmaP98_iv_analytic`).

Scope: the identities formal, in `K⸨X⸩` with `p = X`, at every `T` with `v(T) ≤ 1` (for
`|Tp| < 1`); the convergence, meromorphy and entireness statements over `ℂ` for `0 < |p| < 1`,
as in `lemmaP98_iii_analytic`, `lemmaP98_iv_analytic`.
[formalises: v117 Lemma P98] -/
theorem lemmaP98_whole (K : Type*) [Field K] {p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    ((∀ T : K⸨X⸩, Valued.v T ≤ 1 → ∀ Y : K⸨X⸩,
      HasSum (ve_Ft T Y) (ve_F T Y) ∧
      HasSum (fun s : ℕ ↦ ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) (ve_F T Y) ∧
      (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 → ve_G' ε = -ε * (1 - pp) * ve_F ε pp) ∧
      ve_F T Y = ve_F T (pp ^ 2 * Y) + pp * Y * ve_F (pp * T) (pp * Y) ∧
      ve_F T Y = ve_ω Y - pp * T * ve_F T (pp * Y) + pp ^ 2 * T * ve_F (pp ^ 2 * T) (pp * Y) ∧
      ∀ C : K⸨X⸩ → PowerSeries K⸨X⸩, (∀ Y, C Y = PowerSeries.C (ve_ω Y) -
        PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * C (pp * Y) +
          PowerSeries.C ((pp : K⸨X⸩) ^ 2) * PowerSeries.X *
            PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) (C (pp * Y))) →
        ∀ n Y, PowerSeries.coeff n (C Y) =
          (-1) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * ve_ω (pp ^ n * Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      (∀ m : ℤ, ve_F T ((pp : K⸨X⸩) ^ m) = ve_F T ((pp : K⸨X⸩) ^ (m + 2)) +
        pp ^ (m + 1) * ve_F (pp * T) ((pp : K⸨X⸩) ^ (m + 1))) ∧
      ve_Fm 0 T = ve_Om 0 - pp * T * ve_Fm 1 T + pp ^ 2 * T * ve_Fm 1 (pp ^ 2 * T) ∧
      ve_Fm 1 T = ve_Om 1 - pp * T * ve_Fm 0 T + pp ^ 2 * T * ve_Fm 1 (pp * T) +
        pp ^ 2 * T * ve_Fm 0 (pp ^ 2 * T) - pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) ∧
      (1 - pp ^ 2 * T ^ 2) * ve_Fm 1 T - pp ^ 2 * T * ve_Fm 1 (pp * T) +
        pp ^ 3 * (1 + pp ^ 2) * T ^ 2 * ve_Fm 1 (pp ^ 2 * T) + pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) -
          pp ^ 6 * T ^ 2 * ve_Fm 1 (pp ^ 4 * T) = ve_Om 1 + (pp ^ 2 - pp) * T * ve_Om 0 ∧
      (∀ k, ve_Om (K := K) k = ve_Om 1 * ve_seq 0 1 k + ve_Om 0 * ve_seq 1 0 k) ∧
      HasSum (fun n : ℕ ↦ PowerSeries.coeff n (ve_S ve_Om) * T ^ n) (ve_Fm 1 T) ∧
      ve_S ve_Om = PowerSeries.C (ve_Om (K := K) 1) * ve_S (ve_seq 0 1) +
        PowerSeries.C (ve_Om 0) * ve_S (ve_seq 1 0) ∧
      ve_L (ve_S ve_Om) = PowerSeries.C (ve_Om (K := K) 1) +
        PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X * PowerSeries.C (ve_Om 0) ∧
      ve_L (ve_S (ve_seq (K := K) 0 1)) = 1 ∧
      ve_L (ve_S (ve_seq (K := K) 1 0)) = PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X) ∧
    (∀ Y : K⸨X⸩,
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x ↦ ve_P * ve_g T Y x) (ve_F T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        HasSum (fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) (ve_F T Y)) ∧
      (∀ u : K⸨X⸩, Valued.v u ≤ 1 → HasSum (fun k : ℕ ↦ ve_Cr Y k * u ^ k)
        (ve_P * ve_ω (Y * u) / ((pp : K⸨X⸩) * u ^ 2; pp ^ 2)_∞)) ∧
      (∀ T : K⸨X⸩, Summable fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_HH T Y = ve_HH T (pp ^ 2 * Y) + pp * Y * (1 + T * pp) * ve_HH (pp * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_HH T Y = (-T * pp; (pp : K⸨X⸩))_∞ * ve_ω Y - pp * T * ve_HH T (pp * Y) +
          pp ^ 2 * T * (1 + T * pp) * (1 + T * pp ^ 2) * ve_HH (pp ^ 2 * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_hN Y N * T ^ N) (ve_HH T Y))) ∧
    (∀ Y : K⸨X⸩,
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ve_F T Y = ve_Fe T Y + ve_Fo T Y) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        HasSum (fun k : ℕ ↦ ve_χe k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fe T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        HasSum (fun k : ℕ ↦ ve_χo k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fo T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ve_HH T Y = (-T * pp ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * ve_He T Y +
        (-T * pp; (pp : K⸨X⸩) ^ 2)_∞ * ve_Ho T Y) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_He T Y = ve_He T (pp ^ 2 * Y) + pp * Y * (1 + pp * T) * ve_Ho (pp * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_Ho T Y = ve_Ho T (pp ^ 2 * Y) + pp * Y * ve_He (pp * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_eN Y N * T ^ N) (ve_He T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_oN Y N * T ^ N) (ve_Ho T Y)) ∧
      (∀ N : ℕ, ve_eN Y N - ve_eN (pp ^ 2 * Y) N =
        pp ^ (N + 1) * Y * (ve_oN (pp * Y) N + ve_oprev (pp * Y) N)) ∧
      (∀ N : ℕ, ve_oN Y N - ve_oN (pp ^ 2 * Y) N = pp ^ (N + 1) * Y * ve_eN (pp * Y) N))) ∧
    (∀ Y : ℂ,
      (∀ T : ℂ, ‖T * p‖ < 1 → HasSum (cG 1 p T Y) (cF 1 p T Y) ∧
        HasSum (fun k ↦ cC p Y k / (1 + T * p ^ (k + 1))) (cF 1 p T Y)) ∧
      (∀ u : ℂ, ‖p * u ^ 2‖ < 1 → HasSum (fun k ↦ cC p Y k * u ^ k)
        (qPochhammerInf p (p ^ 2) * cω p (Y * u) / qPochhammerInf (p * u ^ 2) (p ^ 2))) ∧
      (∀ T : ℂ, (∀ k, 1 + T * p ^ (k + 1) ≠ 0) →
        Summable fun k ↦ cC p Y k / (1 + T * p ^ (k + 1))) ∧
      DifferentiableOn ℂ (fun T ↦ cFH 1 p T Y) {T | ∀ k, 1 + T * p ^ (k + 1) ≠ 0} ∧
      (∀ T₀ : ℂ, MeromorphicAt (fun T ↦ cFH 1 p T Y) T₀) ∧
      (∀ k₀ : ℕ, DifferentiableOn ℂ (fun T ↦ cFH 1 p T Y - cC p Y k₀ / (1 + T * p ^ (k₀ + 1)))
        {T | ∀ k, k ≠ k₀ → 1 + T * p ^ (k + 1) ≠ 0}) ∧
      (∀ T : ℂ, ‖T * p‖ < 1 → cFH 1 p T Y = cF 1 p T Y) ∧
      Differentiable ℂ (fun x : ℂ × ℂ ↦ cHH 1 p p id p x.1 x.2) ∧
      (∀ T : ℂ, (∀ k, 1 + T * p ^ (k + 1) ≠ 0) →
        cHH 1 p p id p T Y = qPochhammerInf (-(p * T)) p * cFH 1 p T Y) ∧
      (∀ T : ℂ, ‖T * p‖ < 1 → cHH 1 p p id p T Y = qPochhammerInf (-(p * T)) p * cF 1 p T Y)) ∧
    ∀ Y : ℂ,
      (∀ T : ℂ, ‖T * p‖ < 1 →
        HasSum (fun k ↦ χe k * (cC p Y k / (1 + T * p ^ (k + 1)))) (cF χe p T Y) ∧
        HasSum (fun k ↦ χo k * (cC p Y k / (1 + T * p ^ (k + 1)))) (cF χo p T Y)) ∧
      DifferentiableOn ℂ (fun T ↦ cFH χe p T Y) {T | ∀ k, Even k → 1 + T * p ^ (k + 1) ≠ 0} ∧
      DifferentiableOn ℂ (fun T ↦ cFH χo p T Y) {T | ∀ k, ¬Even k → 1 + T * p ^ (k + 1) ≠ 0} ∧
      Differentiable ℂ (fun x : ℂ × ℂ ↦ cHH χe p (p ^ 2) (· / 2) p x.1 x.2) ∧
      Differentiable ℂ (fun x : ℂ × ℂ ↦ cHH χo (p ^ 2) (p ^ 2) (· / 2) p x.1 x.2) ∧
      (∀ T : ℂ, (∀ k, Even k → 1 + T * p ^ (k + 1) ≠ 0) →
        cHH χe p (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p * T)) (p ^ 2) * cFH χe p T Y) ∧
      (∀ T : ℂ, (∀ k, ¬Even k → 1 + T * p ^ (k + 1) ≠ 0) →
        cHH χo (p ^ 2) (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p ^ 2 * T)) (p ^ 2) *
          cFH χo p T Y) ∧
      (∀ T : ℂ, ‖T * p‖ < 1 →
        cHH χe p (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p * T)) (p ^ 2) * cF χe p T Y ∧
        cHH χo (p ^ 2) (p ^ 2) (· / 2) p T Y = qPochhammerInf (-(p ^ 2 * T)) (p ^ 2) *
          cF χo p T Y) := by
  exact ⟨MockTheta.V117.lemmaP98 (K := K), fun Y ↦ lemmaP98_iii_analytic hp hp0 Y,
    fun Y ↦ lemmaP98_iv_analytic hp hp0 Y⟩

end MockTheta.V117C
