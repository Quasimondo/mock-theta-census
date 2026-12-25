module

public import QSeries.Identities.MacdonaldBase
public import MockTheta.ForMathlib.ValuedNonarchimedean
public import MockTheta.ForMathlib.PowerSeriesHasSum
public import MockTheta.ForMathlib.ValuedStrong
public import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.Tactic

/-!
# Specialising `p` to a power of `s` in `K((s))⟦p⟧`

For `G ∈ K((s))⟦p⟧` and `π = s^m`, `kf_Ev π G t` says that `Σ_d G_d π^d` converges to `t`. This
is compatible with sums and products (nonarchimedean Cauchy product), and maps
`(a p^c; p^r)∞` to `(a π^c; π^r)∞` when `v(a) ≤ exp(b c)` with `b < m`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KSpec

variable {K : Type*} [Field K]

/-- The coefficientwise-discrete topology on `K((s))⟦p⟧` is linear (as for a coefficient ring
without topology; `K((s))` has its own topology, which this instance must ignore). -/
instance kf_isLinearTopology : IsLinearTopology (PowerSeries K⸨X⸩) (PowerSeries K⸨X⸩) :=
  letI : UniformSpace K⸨X⸩ := ⊥
  MvPowerSeries.LinearTopology.instIsLinearTopologyOfMulOpposite

/-- `Σ_d G_d π^d = t`. -/
def kf_Ev (π : K⸨X⸩) (G : PowerSeries K⸨X⸩) (t : K⸨X⸩) : Prop :=
  HasSum (fun d ↦ coeff d G * π ^ d) t

lemma kf_Ev.mul {π : K⸨X⸩} {G H : PowerSeries K⸨X⸩} {s t : K⸨X⸩} (hG : kf_Ev π G s)
    (hH : kf_Ev π H t) : kf_Ev π (G * H) (s * t) := hasSum_coeff_mul_pow_mul hG hH

lemma kf_Ev.add {π : K⸨X⸩} {G H : PowerSeries K⸨X⸩} {s t : K⸨X⸩} (hG : kf_Ev π G s)
    (hH : kf_Ev π H t) : kf_Ev π (G + H) (s + t) := hasSum_coeff_mul_pow_add hG hH

lemma kf_Ev.sub {π : K⸨X⸩} {G H : PowerSeries K⸨X⸩} {s t : K⸨X⸩} (hG : kf_Ev π G s)
    (hH : kf_Ev π H t) : kf_Ev π (G - H) (s - t) := hasSum_coeff_mul_pow_sub hG hH

lemma kf_Ev.neg {π : K⸨X⸩} {G : PowerSeries K⸨X⸩} {s : K⸨X⸩} (hG : kf_Ev π G s) :
    kf_Ev π (-G) (-s) := hasSum_coeff_mul_pow_neg hG

lemma kf_Ev_C (π a : K⸨X⸩) : kf_Ev π (C a) a := hasSum_coeff_mul_pow_C a π

lemma kf_Ev_one (π : K⸨X⸩) : kf_Ev π 1 1 := hasSum_coeff_mul_pow_one π

lemma kf_Ev_X (π : K⸨X⸩) : kf_Ev π X π := hasSum_coeff_mul_pow_X π

lemma kf_Ev.pow {π : K⸨X⸩} {G : PowerSeries K⸨X⸩} {s : K⸨X⸩} (hG : kf_Ev π G s) (n : ℕ) :
    kf_Ev π (G ^ n) (s ^ n) := by
  induction n with
  | zero => simpa using kf_Ev_one π
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hG

lemma kf_Ev.prod {ι : Type*} {π : K⸨X⸩} (s : Finset ι) {G : ι → PowerSeries K⸨X⸩}
    {t : ι → K⸨X⸩} (h : ∀ i ∈ s, kf_Ev π (G i) (t i)) :
    kf_Ev π (∏ i ∈ s, G i) (∏ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kf_Ev_one π
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma kf_Ev.sum {ι : Type*} {π : K⸨X⸩} (s : Finset ι) {G : ι → PowerSeries K⸨X⸩}
    {t : ι → K⸨X⸩} (h : ∀ i ∈ s, kf_Ev π (G i) (t i)) :
    kf_Ev π (∑ i ∈ s, G i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (kf_Ev_C π 0)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma kf_Ev.zsmul {π : K⸨X⸩} {G : PowerSeries K⸨X⸩} {s : K⸨X⸩} (hG : kf_Ev π G s) (z : ℤ) :
    kf_Ev π (z • G) (z • s) := by
  rw [zsmul_eq_mul, zsmul_eq_mul, show (z : PowerSeries K⸨X⸩) = C (z : K⸨X⸩) by simp]
  exact (kf_Ev_C π _).mul hG

lemma kf_Ev.unique {π : K⸨X⸩} {G : PowerSeries K⸨X⸩} {s t : K⸨X⸩} (hs : kf_Ev π G s)
    (ht : kf_Ev π G t) : s = t := HasSum.unique hs ht

/-- The determinant of a matrix of convergent series converges to the determinant. -/
lemma kf_Ev.det {n : ℕ} {π : K⸨X⸩} {M : Matrix (Fin n) (Fin n) (PowerSeries K⸨X⸩)}
    {T : Matrix (Fin n) (Fin n) K⸨X⸩} (h : ∀ i j, kf_Ev π (M i j) (T i j)) :
    kf_Ev π M.det T.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine kf_Ev.sum _ fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def]
  exact (kf_Ev.prod _ fun i _ ↦ h _ _).zsmul _

/-! ### Infinite products -/

/-- Coefficient bound `v(G_d) ≤ exp(b d)`. -/
def kf_Bd (b : ℤ) (G : PowerSeries K⸨X⸩) : Prop := ∀ d : ℕ, Valued.v (coeff d G) ≤ exp (b * d)

lemma kf_Bd.mul {b : ℤ} {G H : PowerSeries K⸨X⸩} (hG : kf_Bd b G) (hH : kf_Bd b H) :
    kf_Bd b (G * H) := by
  intro d
  rw [coeff_mul]
  refine Valuation.map_sum_le _ fun x hx ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  calc Valued.v (coeff x.1 G) * Valued.v (coeff x.2 H) ≤ exp (b * x.1) * exp (b * x.2) :=
        mul_le_mul' (hG _) (hH _)
    _ = exp (b * d) := by rw [← exp_add, ← hx]; push_cast; ring_nf

lemma kf_Bd_one (b : ℤ) : kf_Bd b (1 : PowerSeries K⸨X⸩) := by
  intro d
  rcases d with _ | d
  · simp
  · simp [coeff_one]

lemma kf_Bd.prod {b : ℤ} (s : Finset ℕ) {G : ℕ → PowerSeries K⸨X⸩} (h : ∀ i ∈ s, kf_Bd b (G i)) :
    kf_Bd b (∏ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => simpa using kf_Bd_one b
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma kf_v_pi (m : ℕ) : Valued.v (HahnSeries.single (m : ℤ) (1 : K) : K⸨X⸩) = exp (-(m : ℤ)) :=
  LaurentSeries.valuation_single_zpow K m

lemma kf_v_pi_pow (m d : ℕ) :
    Valued.v ((HahnSeries.single (m : ℤ) (1 : K) : K⸨X⸩) ^ d) = exp (-((m : ℤ) * d)) := by
  rw [map_pow, kf_v_pi, ← exp_nsmul]; congr 1; simp; ring

/-- A bounded series converges at `π = s^m` when `b < m`. -/
lemma kf_summable {b : ℤ} {m : ℕ} (hb : b + 1 ≤ m) {G : PowerSeries K⸨X⸩} (hG : kf_Bd b G) :
    Summable fun d ↦ coeff d G * (HahnSeries.single (m : ℤ) (1 : K) : K⸨X⸩) ^ d := by
  refine LaurentSeries.summable_of_valuation_le 0 fun d ↦ ?_
  rw [map_mul, kf_v_pi_pow, ← mul_one (exp (-(d : ℤ) + 0)), add_zero]
  calc Valued.v (coeff d G) * exp (-((m : ℤ) * d)) ≤ exp (b * d) * exp (-((m : ℤ) * d)) :=
        mul_le_mul_left (hG d) _
    _ = exp (b * d - m * d) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(d : ℤ)) * 1 := by
        rw [mul_one, exp_le_exp]; nlinarith [(Nat.cast_nonneg d : (0 : ℤ) ≤ d)]

lemma kf_Bd_factor {b : ℤ} {a : K⸨X⸩} {e : ℕ} (ha : Valued.v a ≤ exp (b * e)) :
    kf_Bd b (1 - C a * X ^ e : PowerSeries K⸨X⸩) := by
  intro d
  rw [map_sub, coeff_C_mul, coeff_X_pow]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rcases d with _ | d
    · simp
    · simp [coeff_one]
  · split_ifs with h
    · subst h; simpa using ha
    · simp

lemma kf_isTopNil_pi {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    IsTopologicallyNilpotent ((HahnSeries.single (m : ℤ) (1 : K) : K⸨X⸩) ^ r) := by
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  rw [← pow_mul, kf_v_pi_pow, exp_le_exp]
  have h1 : (n : ℤ) ≤ r * n := by nlinarith [(Nat.cast_pos.2 hr : (0 : ℤ) < r)]
  have h2 : ((r : ℤ) * n) ≤ m * (r * n) := by
    nlinarith [(Nat.cast_pos.2 hm : (0 : ℤ) < m), (Nat.cast_nonneg n : (0 : ℤ) ≤ n),
      (Nat.cast_nonneg r : (0 : ℤ) ≤ r)]
  push_cast
  omega

/-- **Specialising `(a p^c; p^r)∞`** at `p = π = s^m`, for `v(a) ≤ exp(b c)` and `0 ≤ b < m`. -/
theorem kf_Ev_qp {b : ℤ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b + 1 ≤ m) {a : K⸨X⸩} {c r : ℕ}
    (hr : 0 < r) (ha : Valued.v a ≤ exp (b * c)) :
    kf_Ev (HahnSeries.single (m : ℤ) 1) (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_∞
      (a * HahnSeries.single (m : ℤ) 1 ^ c; HahnSeries.single (m : ℤ) (1 : K) ^ r)_∞ := by
  set π : K⸨X⸩ := HahnSeries.single (m : ℤ) 1
  have hm : 0 < m := by omega
  have hqL : IsTopologicallyNilpotent ((X : PowerSeries K⸨X⸩) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  have h1 := tendsto_qPochhammer_qPochhammerInf (a := C a * X ^ c) hqL
  have h2 := tendsto_qPochhammer_qPochhammerInf (a := a * π ^ c) (kf_isTopNil_pi (K := K) hm hr)
  have hfac : ∀ i : ℕ, (1 - C a * X ^ c * ((X : PowerSeries K⸨X⸩) ^ r) ^ i) =
      1 - C a * X ^ (c + r * i) := fun i ↦ by rw [pow_add, pow_mul, mul_assoc]
  have h3 : ∀ n, kf_Ev π (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_n (a * π ^ c; π ^ r)_n := by
    intro n
    refine kf_Ev.prod _ fun i _ ↦ (kf_Ev_one π).sub ?_
    exact ((kf_Ev_C π a).mul ((kf_Ev_X π).pow c)).mul (((kf_Ev_X π).pow r).pow i)
  have hBn : ∀ n, kf_Bd b (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_n := by
    intro n
    refine kf_Bd.prod _ fun i _ ↦ ?_
    rw [hfac]
    refine kf_Bd_factor (ha.trans (exp_le_exp.2 ?_))
    push_cast; nlinarith [mul_nonneg hb0 (by positivity : (0 : ℤ) ≤ (r : ℤ) * i)]
  have hev : ∀ d, ∀ᶠ n in atTop, coeff d (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_n =
      coeff d (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_∞ :=
    (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).1 h1
  have hB : kf_Bd b (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_∞ := by
    intro d
    obtain ⟨n, hn⟩ := (hev d).exists
    rw [← hn]; exact hBn n d
  set G := (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_∞
  have ht := (kf_summable (K := K) hb hB).hasSum
  set t := ∑' d, coeff d G * π ^ d
  suffices hts : Tendsto (fun n ↦ (a * π ^ c; π ^ r)_n) atTop (𝓝 t) by
    rw [tendsto_nhds_unique h2 hts]; exact ht
  have hdiff : Tendsto (fun n ↦ t - (a * π ^ c; π ^ r)_n) atTop (𝓝 0) := by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [(eventually_all_finset (range D.toNat)).2 fun d _ ↦ hev d] with n hn
    refine LaurentSeries.valuation_le_of_hasSum (ht.sub (h3 n)) (-D) fun d ↦ ?_
    rw [← sub_mul]
    by_cases hd : d < D.toNat
    · rw [hn d (mem_range.2 hd), sub_self, zero_mul, map_zero]; exact zero_le
    · rw [map_mul, kf_v_pi_pow]
      calc Valued.v (coeff d G - coeff d (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_n) *
            exp (-((m : ℤ) * d)) ≤ exp (b * d) * exp (-((m : ℤ) * d)) :=
            mul_le_mul_left ((Valuation.map_sub _ _ _).trans (max_le (hB d) (hBn n d))) _
        _ ≤ exp (-D) := by
            rw [← exp_add, exp_le_exp]
            have : (D.toNat : ℤ) ≤ d := by exact_mod_cast not_lt.1 hd
            nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ m - b - 1)
                (Nat.cast_nonneg d : (0 : ℤ) ≤ d),
              Int.self_le_toNat D]
  have := (tendsto_const_nhds (x := t)).sub hdiff
  simpa using this

/-- As `kf_Ev_qp`, with the bound needed only from the second factor on. -/
theorem kf_Ev_qp' {b : ℤ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b + 1 ≤ m) {a : K⸨X⸩} {c r : ℕ}
    (hr : 0 < r) (ha : Valued.v a ≤ exp (b * (c + r))) :
    kf_Ev (HahnSeries.single (m : ℤ) 1) (C a * X ^ c; (X : PowerSeries K⸨X⸩) ^ r)_∞
      (a * HahnSeries.single (m : ℤ) 1 ^ c; HahnSeries.single (m : ℤ) (1 : K) ^ r)_∞ := by
  have hqL : IsTopologicallyNilpotent ((X : PowerSeries K⸨X⸩) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf hqL,
    qPochhammerInf_eq_one_sub_mul_qPochhammerInf (kf_isTopNil_pi (K := K) (by omega) hr),
    mul_assoc, ← pow_add, mul_assoc, ← pow_add]
  refine ((kf_Ev_one _).sub ((kf_Ev_C _ a).mul ((kf_Ev_X _).pow c))).mul ?_
  exact kf_Ev_qp hb0 hb hr (by push_cast; exact ha)

end MockTheta.KSpec

namespace QSeries.Macdonald

open MockTheta.KSpec

variable {n : ℕ} {K : Type*} [Field K]

lemma ev_thr (z : Fin n → Kˣ) {r : ℕ} (hr : 0 < r) (j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) :
    ev z (thr r j ε v) = (C ((ε : K) * zv z v) * X ^ j; (X : K⟦X⟧) ^ r)_∞ *
      (C (((ε⁻¹ : Kˣ) : K) * (zv z v)⁻¹) * X ^ (r - j); X ^ r)_∞ := by
  have hq : IsTopologicallyNilpotent ((X : MS n K) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  rw [thr, map_mul, map_qPochhammerInf _ (continuous_ev z) _ hq,
    map_qPochhammerInf _ (continuous_ev z) _ hq, map_pow, ev_X]
  simp only [ta, tb, map_mul, ev_sc, ev_xm, zv_neg]
  rw [mul_right_comm (C _) (X ^ j), mul_right_comm (C _) (X ^ (r - j))]

end QSeries.Macdonald

namespace MockTheta.KSpec

open QSeries.Macdonald

variable {K : Type*} [Field K]

/-- `s^e` in `K((s))`. -/
noncomputable abbrev sp (e : ℤ) : K⸨X⸩ := HahnSeries.single e 1

lemma sp_mul (a b : ℤ) : (sp a : K⸨X⸩) * sp b = sp (a + b) := by simp

lemma sp_ne_zero (e : ℤ) : (sp e : K⸨X⸩) ≠ 0 := by simp

lemma sp_inv (e : ℤ) : (sp e : K⸨X⸩)⁻¹ = sp (-e) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [sp_mul]; simp

lemma sp_pow (e : ℤ) (t : ℕ) : (sp e : K⸨X⸩) ^ t = sp (e * t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ih, sp_mul]; push_cast; ring_nf

lemma sp_zpow (e t : ℤ) : (sp e : K⸨X⸩) ^ t = sp (e * t) := by
  rcases Int.eq_nat_or_neg t with ⟨t, rfl | rfl⟩
  · rw [zpow_natCast, sp_pow]
  · rw [zpow_neg, zpow_natCast, sp_pow, sp_inv]; ring_nf

lemma v_sp (e : ℤ) : Valued.v (sp e : K⸨X⸩) = exp (-e) := LaurentSeries.valuation_single_zpow K e

/-- The point `xᵢ = s^{2(i+1)}`. -/
noncomputable def kf_z (n : ℕ) : Fin n → K⸨X⸩ˣ := fun i ↦ Units.mk0 (sp (2 * ((i : ℤ) + 1)))
  (sp_ne_zero _)

lemma zv_kf_z {n : ℕ} (v : Fin n → ℤ) :
    zv (kf_z (K := K) n) v = sp (∑ i : Fin n, 2 * ((i : ℤ) + 1) * v i) := by
  rw [zv, Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val, kf_z, Units.val_mk0, sp_zpow]
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, sp_mul]

lemma zv_kf_z_smul {n : ℕ} (c : ℤ) (i : Fin n) :
    zv (kf_z (K := K) n) (c • Pi.single i 1) = sp (2 * ((i : ℤ) + 1) * c) := by
  rw [zv_kf_z, Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

lemma zv_kf_z_add {n : ℕ} (v w : Fin n → ℤ) :
    zv (kf_z (K := K) n) (v + w) = zv (kf_z n) v * zv (kf_z n) w := zv_add _ _ _

/-- `θ(a π^c; π^r) = (a π^c; π^r)∞ (a⁻¹ π^{r−c}; π^r)∞` with `π = s^m`. -/
noncomputable def thL (m r c : ℕ) (a : K⸨X⸩) : K⸨X⸩ :=
  (a * sp m ^ c; sp m ^ r)_∞ * (a⁻¹ * sp m ^ (r - c); (sp m : K⸨X⸩) ^ r)_∞

lemma kf_Ev_thr {n : ℕ} {b : ℤ} {m : ℕ} (hb0 : 0 ≤ b) (hb : b + 1 ≤ m) {r : ℕ} (hr : 0 < r)
    {j : ℕ} (hj : j ≤ r) (ε : K⸨X⸩ˣ) (hε : Valued.v (ε : K⸨X⸩) = 1) (v : Fin n → ℤ) {e : ℤ}
    (he : zv (kf_z (K := K) n) v = sp e) (h1 : -e ≤ b * (j + r)) (h2 : e ≤ b * (r - j + r)) :
    kf_Ev (sp m) (ev (kf_z n) (thr r j ε v)) (thL m r j ((ε : K⸨X⸩) * sp e)) := by
  rw [ev_thr _ hr, he, thL]
  have hinv : (((ε⁻¹ : K⸨X⸩ˣ) : K⸨X⸩) * (sp e)⁻¹) = ((ε : K⸨X⸩) * sp e)⁻¹ := by
    rw [mul_inv, Units.val_inv_eq_inv_val]
  rw [hinv]
  refine (kf_Ev_qp' hb0 hb hr ?_).mul (kf_Ev_qp' hb0 hb hr ?_)
  · rw [map_mul, hε, one_mul, v_sp, exp_le_exp]; exact h1
  · rw [map_inv₀, map_mul, hε, one_mul, v_sp, ← exp_neg, neg_neg, exp_le_exp]
    push_cast [Nat.cast_sub hj]; linarith

/-- The entry of the specialised determinant, `π = s^{4n+2}`, `N = 2n + 2`, `xᵢ = s^{2(i+1)}`. -/
noncomputable def TL (n : ℕ) (i j : Fin n) : K⸨X⸩ :=
  sp (2 * ((i : ℤ) + 1) * ((j : ℤ) + 1 - n - 1)) *
      thL (4 * n + 2) (NN n) ((j : ℕ) + 1) (-1 * sp (2 * ((i : ℤ) + 1) * (NN n : ℤ))) -
    sp (2 * ((i : ℤ) + 1) * ((n : ℤ) + 1 - ((j : ℤ) + 1))) *
      thL (4 * n + 2) (NN n) ((j : ℕ) + 1) (-1 * sp (2 * ((i : ℤ) + 1) * (-(NN n : ℤ))))

/-- The specialised product side. -/
noncomputable def RL (n : ℕ) : K⸨X⸩ :=
  (∏ i : Fin n, sp (2 * ((i : ℤ) + 1) * (-1)) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) * 2))) *
    ∏ i : Fin n, ∏ k ∈ Ioi i, sp (2 * ((i : ℤ) + 1) * (-1)) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) + 2 * ((k : ℤ) + 1))) *
      thL (4 * n + 2) 1 0 (1 * sp (2 * ((i : ℤ) + 1) - 2 * ((k : ℤ) + 1)))

lemma v_neg_one_units : Valued.v (((-1 : K⸨X⸩ˣ) : K⸨X⸩)) = 1 := by simp

lemma zv_single_add (n : ℕ) (i k : Fin n) : zv (kf_z (K := K) n) (Pi.single i 1 + Pi.single k 1) =
    sp (2 * ((i : ℤ) + 1) + 2 * ((k : ℤ) + 1)) := by
  rw [zv_kf_z_add, show (Pi.single i 1 : Fin n → ℤ) = (1 : ℤ) • Pi.single i 1 by simp,
    show (Pi.single k 1 : Fin n → ℤ) = (1 : ℤ) • Pi.single k 1 by simp, zv_kf_z_smul,
    zv_kf_z_smul, sp_mul]
  ring_nf

lemma zv_single_sub (n : ℕ) (i k : Fin n) : zv (kf_z (K := K) n) (Pi.single i 1 - Pi.single k 1) =
    sp (2 * ((i : ℤ) + 1) - 2 * ((k : ℤ) + 1)) := by
  rw [sub_eq_add_neg, zv_kf_z_add, show (Pi.single i 1 : Fin n → ℤ) = (1 : ℤ) • Pi.single i 1 by
    simp, show -(Pi.single k 1 : Fin n → ℤ) = (-1 : ℤ) • Pi.single k 1 by simp, zv_kf_z_smul,
    zv_kf_z_smul, sp_mul]
  ring_nf

lemma kf_Ev_fcR (n : ℕ) (i j : Fin n) :
    kf_Ev (sp (4 * n + 2)) (ev (kf_z (K := K) n) (fcR ((j : ℕ) + 1) i)) (TL n i j) := by
  have hb : ((4 * n + 1 : ℕ) : ℤ) + 1 ≤ ((4 * n + 2 : ℕ) : ℤ) := by push_cast; omega
  have hi := i.isLt; have hj := j.isLt
  have hN : (NN n : ℤ) = 2 * n + 2 := by simp [NN]
  have hr : 0 < NN n := by simp [NN]
  have hjr : (j : ℕ) + 1 ≤ NN n := by simp only [NN]; omega
  rw [fcR, map_sub, map_mul, map_mul, ev_xm, ev_xm, zv_kf_z_smul, zv_kf_z_smul, TL,
    show -((NN n : ℤ) • Pi.single i 1) = (-(NN n : ℤ)) • (Pi.single i 1 : Fin n → ℤ) by
      rw [neg_smul]]
  push_cast
  refine ((kf_Ev_C _ _).mul ?_).sub ((kf_Ev_C _ _).mul ?_)
  · have := kf_Ev_thr (K := K) (b := ((4 * n + 1 : ℕ) : ℤ)) (by positivity) hb hr hjr
      (-1 : K⸨X⸩ˣ) v_neg_one_units ((NN n : ℤ) • Pi.single i 1) (zv_kf_z_smul _ _) ?_ ?_
    · simpa using this
    · rw [hN]; push_cast; nlinarith
    · rw [hN]; push_cast [Nat.cast_sub hjr]; nlinarith
  · have := kf_Ev_thr (K := K) (b := ((4 * n + 1 : ℕ) : ℤ)) (by positivity) hb hr hjr
      (-1 : K⸨X⸩ˣ) v_neg_one_units ((-(NN n : ℤ)) • Pi.single i 1) (zv_kf_z_smul _ _) ?_ ?_
    · simpa using this
    · rw [hN]; push_cast; nlinarith
    · rw [hN]; push_cast [Nat.cast_sub hjr]; nlinarith

lemma kf_Ev_WR (n : ℕ) :
    kf_Ev (sp (4 * n + 2)) (ev (kf_z (K := K) n) (WR n K⸨X⸩)) (RL n) := by
  have hb : ((4 * n + 1 : ℕ) : ℤ) + 1 ≤ ((4 * n + 2 : ℕ) : ℤ) := by push_cast; omega
  have hb0 : (0 : ℤ) ≤ ((4 * n + 1 : ℕ) : ℤ) := by positivity
  have hv1 : Valued.v ((1 : K⸨X⸩ˣ) : K⸨X⸩) = 1 := by simp
  rw [WR, RL, map_mul, map_prod, map_prod]
  refine (kf_Ev.prod _ fun i _ ↦ ?_).mul (kf_Ev.prod _ fun i _ ↦ ?_)
  · have hi := i.isLt
    rw [map_mul, ev_xm, show -(Pi.single i 1 : Fin n → ℤ) = (-1 : ℤ) • Pi.single i 1 by simp,
      zv_kf_z_smul]
    refine (kf_Ev_C _ _).mul ?_
    have := kf_Ev_thr (K := K) (b := ((4 * n + 1 : ℕ) : ℤ)) hb0 hb one_pos (Nat.zero_le 1) 1 hv1
      ((2 : ℤ) • Pi.single i 1) (zv_kf_z_smul _ _) (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    simpa using this
  · rw [map_prod]
    refine kf_Ev.prod _ fun k hk ↦ ?_
    have hi := i.isLt; have hk' := k.isLt
    have hik : (i : ℕ) < k := (Finset.mem_Ioi.1 hk : i < k)
    rw [map_mul, map_mul, ev_xm, show -(Pi.single i 1 : Fin n → ℤ) = (-1 : ℤ) • Pi.single i 1 by
      simp, zv_kf_z_smul]
    refine ((kf_Ev_C _ _).mul ?_).mul ?_
    · have := kf_Ev_thr (K := K) (b := ((4 * n + 1 : ℕ) : ℤ)) hb0 hb one_pos (Nat.zero_le 1) 1 hv1
        _ (zv_single_add n i k) (by push_cast; nlinarith) (by push_cast; nlinarith)
      simpa using this
    · have := kf_Ev_thr (K := K) (b := ((4 * n + 1 : ℕ) : ℤ)) hb0 hb one_pos (Nat.zero_le 1) 1 hv1
        _ (zv_single_sub n i k) (by push_cast; nlinarith) (by push_cast; nlinarith)
      simpa using this

/-- **The Macdonald identity of type `Cₙ` at `xᵢ = s^{2(i+1)}`, `p = s^{4n+2}`**, in `K((s))`. -/
theorem kf_spec_RS [CharZero K] (n : ℕ) :
    (sp (4 * n + 2) ^ NN n; (sp (4 * n + 2) : K⸨X⸩) ^ NN n)_∞ ^ n *
        (Matrix.of fun i j : Fin n ↦ (TL n i j : K⸨X⸩)).det =
      (sp (4 * n + 2); (sp (4 * n + 2) : K⸨X⸩))_∞ ^ n * RL n := by
  have : CharZero K⸨X⸩ := charZero_of_injective_algebraMap (algebraMap K K⸨X⸩).injective
  have h := congrArg (ev (kf_z (K := K) n)) (macdonald_Cn_RS (n := n) (K := K⸨X⸩))
  rw [map_mul, map_mul, ev_sc, ev_sc, RingHom.map_det] at h
  set m : ℕ := 4 * n + 2 with hm
  have hb0 : (0 : ℤ) ≤ 4 * n + 1 := by positivity
  have hb : ((4 * n + 1 : ℕ) : ℤ) + 1 ≤ (m : ℕ) := by push_cast [hm]; omega
  have hqp : ∀ r : ℕ, 0 < r → kf_Ev (sp m) (((X : PowerSeries K⸨X⸩) ^ r; X ^ r)_∞)
      ((sp m : K⸨X⸩) ^ r; sp m ^ r)_∞ := by
    intro r hr
    have := kf_Ev_qp' (K := K) (b := ((4 * n + 1 : ℕ) : ℤ)) (by positivity) hb (a := 1) (c := r)
      hr (by simp)
    simpa using this
  have hL : kf_Ev (sp m) (((X : PowerSeries K⸨X⸩) ^ NN n; X ^ NN n)_∞ ^ n *
      ((ev (kf_z n)).mapMatrix (Matrix.of fun i j : Fin n ↦ fcR ((j : ℕ) + 1) i)).det)
      ((sp m ^ NN n; (sp m : K⸨X⸩) ^ NN n)_∞ ^ n *
        (Matrix.of fun i j : Fin n ↦ (TL n i j : K⸨X⸩)).det) := by
    refine ((hqp _ (by simp [NN])).pow n).mul (kf_Ev.det fun i j ↦ ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact kf_Ev_fcR n i j
  have hR : kf_Ev (sp m) ((((X : PowerSeries K⸨X⸩); X)_∞ ^ n) * ev (kf_z n) (WR n K⸨X⸩))
      ((sp m; (sp m : K⸨X⸩))_∞ ^ n * RL n) := by
    have h1 := hqp 1 one_pos
    simp only [pow_one] at h1
    exact (h1.pow n).mul (kf_Ev_WR n)
  rw [h] at hL
  exact hL.unique hR

end MockTheta.KSpec
