module

public import QSeries.Identities.MacdonaldDim
public import QSeries.Identities.MacdonaldWeyl
public import QSeries.Identities.MacdonaldRoots
import Mathlib.Tactic

/-!
# Evaluation at a point of the torus

For `z : Fin n → Kˣ`, `ev z : MS n K →+* K⟦p⟧` substitutes `xᵢ = zᵢ`. It is continuous and maps
`(a; q)∞` to `(ev a; ev q)∞`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology QTheory

namespace QSeries.Macdonald

variable {n : ℕ} {K : Type*} [Field K]

/-- The character `l ↦ ∏ zᵢ^{lᵢ}`. -/
noncomputable def chz (z : Fin n → Kˣ) : Multiplicative (Fin n → ℤ) →* K where
  toFun l := ((∏ i, z i ^ (Multiplicative.toAdd l i) : Kˣ) : K)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

/-- `zᵛ = ∏ zᵢ^{vᵢ}`. -/
noncomputable def zv (z : Fin n → Kˣ) (v : Fin n → ℤ) : K := ((∏ i, z i ^ v i : Kˣ) : K)

lemma zv_add (z : Fin n → Kˣ) (a b : Fin n → ℤ) : zv z (a + b) = zv z a * zv z b := by
  simp [zv, zpow_add, Finset.prod_mul_distrib]

lemma zv_neg (z : Fin n → Kˣ) (a : Fin n → ℤ) : zv z (-a) = (zv z a)⁻¹ := by
  simp [zv, zpow_neg, Finset.prod_inv_distrib]

lemma zv_smul_single (z : Fin n → Kˣ) (c : ℤ) (i : Fin n) :
    zv z (c • Pi.single i 1) = ((z i ^ c : Kˣ) : K) := by
  rw [zv, Finset.prod_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

lemma zv_single (z : Fin n → Kˣ) (i : Fin n) : zv z (Pi.single i 1) = z i := by
  simpa using zv_smul_single z 1 i

/-- Substituting `xᵢ = zᵢ`. -/
noncomputable def ev (z : Fin n → Kˣ) : MS n K →+* K⟦X⟧ :=
  PowerSeries.map (AddMonoidAlgebra.lift K K (Fin n → ℤ) (chz z)).toRingHom

lemma ev_xm (z : Fin n → Kˣ) (m : Fin n → ℤ) : ev z (xm m) = C (zv z m) := by
  simp [ev, xm, AddMonoidAlgebra.lift_single, chz, zv]

lemma ev_sc (z : Fin n → Kˣ) (c : K⟦X⟧) : ev z (sc c) = c := by
  ext d
  simp [ev, sc]

lemma ev_X (z : Fin n → Kˣ) : ev z (X : MS n K) = X := PowerSeries.map_X _

lemma continuous_ev (z : Fin n → Kˣ) : Continuous (ev z) :=
  PowerSeries.DiscreteTopology.continuous_map

lemma ev_thq (z : Fin n → Kˣ) {r : ℕ} (hr : 0 < r) (j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) :
    ev z (thq r j ε v) = ((X : K⟦X⟧) ^ r; X ^ r)_∞ * (C ((ε : K) * zv z v) * X ^ j; X ^ r)_∞ *
      (C (((ε⁻¹ : Kˣ) : K) * (zv z v)⁻¹) * X ^ (r - j); X ^ r)_∞ := by
  have hq : IsTopologicallyNilpotent ((X : MS n K) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  rw [thq, map_mul, map_mul, map_qPochhammerInf _ (continuous_ev z) _ hq,
    map_qPochhammerInf _ (continuous_ev z) _ hq, map_qPochhammerInf _ (continuous_ev z) _ hq,
    map_pow, ev_X]
  simp only [ta, tb, map_mul, ev_sc, ev_xm, zv_neg]
  rw [mul_right_comm (C _) (X ^ j), mul_right_comm (C _) (X ^ (r - j))]

/-! ### Products in `K⟦p⟧` -/

omit [Field K] in
lemma hasProd_group {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧} {a : R⟦X⟧} (N : ℕ) [NeZero N]
    (h : HasProd f a) : HasProd (fun m ↦ ∏ r ∈ range N, f (N * m + r)) a := by
  have h' := (Nat.divModEquiv N).symm.hasProd_iff.2 h
  have := h'.prod_fiberwise fun m ↦
    hasProd_fintype (fun r : Fin N ↦ f ((Nat.divModEquiv N).symm (m, r)))
  convert this using 2 with m
  rw [← Fin.prod_univ_eq_prod_range (fun r ↦ f (N * m + r))]
  simp [Nat.divModEquiv_symm_apply, mul_comm]

lemma hasProd_qp {a : K} {c r : ℕ} (hr : 0 < r) :
    HasProd (fun m ↦ 1 - C a * X ^ (c + r * m)) (C a * X ^ c; (X : K⟦X⟧) ^ r)_∞ := by
  have hq : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  convert hasProd_qPochhammerInf (a := C a * X ^ c) hq using 2 with m
  rw [pow_add, pow_mul, mul_assoc]

lemma constantCoeff_of_hasProd {ι : Type*} {f : ι → K⟦X⟧} {a : K⟦X⟧} (h : HasProd f a)
    (hf : ∀ i, constantCoeff (f i) = 1) : constantCoeff a = 1 := by
  obtain ⟨s, hs⟩ := ((PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).1
    h 0).exists
  rw [← coeff_zero_eq_constantCoeff_apply, ← hs, coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ hf i

omit [Field K] in
lemma prod_range_two_mul_add_two {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∏ r ∈ range (2 * m + 2), g r = g m * g (2 * m + 1) * ∏ j ∈ range m, (g j * g (2 * m - j)) := by
  rw [show 2 * m + 2 = m + (1 + (m + 1)) by ring, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_one, Finset.prod_range_succ, Finset.prod_mul_distrib]
  have e : ∏ x ∈ range m, g (m + (1 + x)) = ∏ j ∈ range m, g (2 * m - j) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.1 hj
    congr 1; omega
  rw [e, show m + (1 + m) = 2 * m + 1 by ring, add_zero]
  ac_rfl

/-- `(a p^c; p^r)∞`. -/
noncomputable abbrev qk (r c : ℕ) (a : K) : K⟦X⟧ := (C a * X ^ c; (X : K⟦X⟧) ^ r)_∞

/-- `1 + p^e`. -/
noncomputable abbrev uk (e : ℕ) : K⟦X⟧ := 1 - C (-1 : K) * X ^ e

/-- `(p^N; p^N)∞ ∏_{j=1}^{n} (−p^j; p^N)∞ (−p^{N−j}; p^N)∞ = (p^N; p^N)^{n−1}∞ (p^{n+1}; p^{n+1})∞
(−p; p)∞`, `N = 2n + 2`. -/
theorem prod_qk_residues (n : ℕ) (hn : 0 < n) :
    ∏ j : Fin n, (qk (2 * n + 2) (2 * n + 2) (1 : K) * qk (2 * n + 2) (j + 1) (-1) *
      qk (2 * n + 2) (2 * n + 2 - (j + 1)) (-1)) =
    qk (2 * n + 2) (2 * n + 2) (1 : K) ^ (n - 1) * qk (n + 1) (n + 1) 1 * qk 1 1 (-1) := by
  set N := 2 * n + 2 with hN
  set J := ∏ j : Fin n, (qk N (j + 1) (-1 : K) * qk N (N - (j + 1)) (-1))
  have hJ : HasProd (fun m ↦ ∏ j : Fin n, (uk ((j : ℕ) + 1 + N * m) *
      uk (N - ((j : ℕ) + 1) + N * m))) J :=
    hasProd_prod fun j _ ↦ (hasProd_qp (by omega)).mul (hasProd_qp (by omega))
  have hmQ : HasProd (fun m ↦ uk ((n + 1) + (n + 1) * m)) (qk (n + 1) (n + 1) (-1 : K)) :=
    hasProd_qp (by omega)
  have hmp : HasProd (fun m ↦ uk (1 + 1 * m)) (qk 1 1 (-1 : K)) := hasProd_qp (by omega)
  have hB : qk 1 1 (-1 : K) = qk (n + 1) (n + 1) (-1) * J := by
    have h1 := hasProd_group N hmp
    have h2 := (hasProd_group 2 hmQ).mul hJ
    refine h1.unique (h2.congr_fun fun m ↦ ?_)
    rw [hN, prod_range_two_mul_add_two, Finset.prod_range_succ, Finset.prod_range_one,
      ← Fin.prod_univ_eq_prod_range (fun j ↦ uk (1 + 1 * ((2 * n + 2) * m + j)) *
        uk (1 + 1 * ((2 * n + 2) * m + (2 * n - j))))]
    have e1 : 1 + 1 * ((2 * n + 2) * m + n) = n + 1 + (n + 1) * (2 * m + 0) := by ring
    have e2 : 1 + 1 * ((2 * n + 2) * m + (2 * n + 1)) = n + 1 + (n + 1) * (2 * m + 1) := by ring
    rw [e1, e2]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    have e3 : 1 + 1 * ((2 * n + 2) * m + j) = (j : ℕ) + 1 + (2 * n + 2) * m := by ring
    have e4 : 1 + 1 * ((2 * n + 2) * m + (2 * n - j)) = 2 * n + 2 - ((j : ℕ) + 1) +
        (2 * n + 2) * m := by
      zify [show (j : ℕ) ≤ 2 * n by omega, show (j : ℕ) + 1 ≤ 2 * n + 2 by omega]; ring
    rw [e3, e4]
  have hA : qk (n + 1) (n + 1) (1 : K) * qk (n + 1) (n + 1) (-1) = qk N N 1 := by
    have h1 : HasProd (fun m ↦ 1 - C (1 : K) * X ^ (N + N * m)) (qk N N 1) := hasProd_qp (by omega)
    refine ((hasProd_qp (by omega)).mul hmQ).unique (h1.congr_fun fun m ↦ ?_)
    simp only [uk, map_one, one_mul, map_neg, neg_one_mul, sub_neg_eq_add]
    rw [show N + N * m = (n + 1 + (n + 1) * m) + (n + 1 + (n + 1) * m) by rw [hN]; ring, pow_add]
    ring
  have hL : ∏ j : Fin n, (qk N N (1 : K) * qk N (j + 1) (-1) * qk N (N - (j + 1)) (-1)) =
      qk N N 1 ^ n * J := by
    simp only [J, mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hL, hB, ← hA]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-! ### The theta factors after evaluation -/

/-- `(p; p)∞ (c p; p)∞ (c⁻¹ p; p)∞`. -/
noncomputable def thR (c : K) : K⟦X⟧ := qk 1 1 1 * qk 1 1 c * qk 1 1 c⁻¹

lemma hasProd_thR (c : K) : HasProd (fun m ↦ (1 - (X : K⟦X⟧) ^ (m + 1)) *
    (1 - C c * X ^ (m + 1)) * (1 - C c⁻¹ * X ^ (m + 1))) (thR c) := by
  have h := ((hasProd_qp (a := (1 : K)) (c := 1) one_pos).mul
    (hasProd_qp (a := c) (c := 1) one_pos)).mul (hasProd_qp (a := c⁻¹) (c := 1) one_pos)
  refine h.congr_fun fun m ↦ ?_
  simp only [map_one, one_mul, add_comm 1 m]

lemma ev_th (z : Fin n → Kˣ) (v : Fin n → ℤ) :
    ev z (th v) = (1 - C (zv z v)) * thR (zv z v) := by
  have hq : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 1) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 1).2 one_ne_zero
  rw [th, ev_thq z one_pos 0 1 v, thR]
  simp only [Units.val_one, inv_one, one_mul, pow_zero, mul_one, Nat.sub_zero, qk, map_one]
  rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf (a := C (zv z v)) hq]
  simp only [pow_one]
  ring

variable (n) in
/-- The finite Weyl denominator `∏ᵢ zᵢ⁻¹(1 − zᵢ²) ∏_{i<k} zᵢ⁻¹(1 − zᵢz_k)(1 − zᵢ/z_k)`. -/
noncomputable def weylC (z : Fin n → K) : K :=
  (∏ i, (z i)⁻¹ * (1 - z i ^ 2)) * ∏ i, ∏ k ∈ Ioi i, (z i)⁻¹ * (1 - z i * z k) * (1 - z i / z k)

/-- The infinite part of `Wc` at `x = z`. -/
noncomputable def wR (z : Fin n → Kˣ) : K⟦X⟧ :=
  (∏ i, thR (zv z ((2 : ℤ) • Pi.single i 1))) *
    ∏ i, ∏ k ∈ Ioi i, thR (zv z (Pi.single i 1 + Pi.single k 1)) *
      thR (zv z (Pi.single i 1 - Pi.single k 1))

theorem ev_Wc (z : Fin n → Kˣ) : ev z (Wc n K) = C (weylC n fun i ↦ (z i : K)) * wR z := by
  have hA : ∀ i, ev z (Af i) = C ((z i : K)⁻¹ * (1 - (z i : K) ^ 2)) *
      thR (zv z ((2 : ℤ) • Pi.single i 1)) := by
    intro i
    rw [Af, map_mul, ev_xm, ev_th, zv_neg, zv_single, zv_smul_single]
    simp only [map_mul, map_sub, map_one, map_pow, zpow_ofNat]
    norm_num
    ring
  have hB : ∀ i k, ev z (Bf i k) = C ((z i : K)⁻¹ * (1 - z i * z k) * (1 - z i / z k)) *
      (thR (zv z (Pi.single i 1 + Pi.single k 1)) *
        thR (zv z (Pi.single i 1 - Pi.single k 1))) := by
    intro i k
    have h1 : zv z (Pi.single i 1 + Pi.single k 1) = z i * z k := by
      rw [zv_add, zv_single, zv_single]
    have h2 : zv z (Pi.single i 1 - Pi.single k 1) = z i / z k := by
      rw [sub_eq_add_neg, zv_add, zv_neg, zv_single, zv_single, div_eq_mul_inv]
    rw [Bf, map_mul, map_mul, ev_xm, ev_th, ev_th, zv_neg, zv_single, h1, h2]
    simp only [map_mul, map_sub, map_one]
    ring
  rw [Wc, map_mul, map_prod, map_prod]
  simp only [map_prod, hA, hB, Finset.prod_mul_distrib, weylC, wR, map_mul]
  ring

variable (n) in
/-- `(p^N; p^N)∞ (−p^j; p^N)∞ (−p^{N−j}; p^N)∞`. -/
noncomputable abbrev TT (j : ℕ) : K⟦X⟧ :=
  qk (NN n) (NN n) (1 : K) * qk (NN n) j (-1) * qk (NN n) (NN n - j) (-1)

lemma zv_smul_single' (z : Fin n → Kˣ) (c : ℤ) (i : Fin n) :
    zv z (c • Pi.single i 1) = (z i : K) ^ c := by
  rw [zv_smul_single, Units.val_zpow_eq_zpow_val]

lemma ev_fc (z : Fin n → Kˣ) (hz : ∀ i, (z i : K) ^ NN n = 1) (j : ℕ) (i : Fin n) :
    ev z (fc j i) =
      C ((z i : K) ^ ((j : ℤ) - n - 1) - (z i : K) ^ ((n : ℤ) + 1 - j)) * TT n j := by
  have h1 : zv z ((NN n : ℤ) • Pi.single i 1) = 1 := by
    rw [zv_smul_single', zpow_natCast, hz]
  have h2 : zv z (-((NN n : ℤ) • Pi.single i 1)) = 1 := by rw [zv_neg, h1, inv_one]
  rw [fc, map_sub, map_mul, map_mul, ev_xm, ev_xm, ev_thq z (Nat.succ_pos _),
    ev_thq z (Nat.succ_pos _), h1,
    h2, zv_smul_single', zv_smul_single']
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, mul_one, map_sub, TT, qk, map_one,
    one_mul]
  ring

theorem ev_Lc (z : Fin n → Kˣ) (hz : ∀ i, (z i : K) ^ NN n = 1) :
    ev z (Lc n K) = (∏ j : Fin n, TT n ((j : ℕ) + 1)) * C (weylC n fun i ↦ (z i : K)) := by
  rw [Lc, RingHom.map_det]
  have e : (ev z).mapMatrix (Matrix.of fun i j : Fin n ↦ (fc ((j : ℕ) + 1) i : MS n K)) =
      Matrix.of fun i j : Fin n ↦ TT n ((j : ℕ) + 1) *
        (C.mapMatrix (Matrix.of fun i j : Fin n ↦
          (z i : K) ^ ((j : ℤ) - n) - (z i : K) ^ ((n : ℤ) - j))) i j := by
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [ev_fc z hz]
    push_cast
    rw [mul_comm, show (j : ℤ) + 1 - n - 1 = j - n by ring,
      show (n : ℤ) + 1 - (j + 1) = n - j by ring]
  rw [e, Matrix.det_mul_row, ← RingHom.map_det, det_weyl_C _ fun i ↦ (z i).ne_zero, weylC]

/-! ### At `xᵢ = ζ^{i+1}` -/

lemma sum_card_Ioi (n : ℕ) : 2 * ∑ i : Fin n, #(Ioi i) = n * (n - 1) := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
    Finset.sum_range_reflect (fun i ↦ i) n, mul_comm, Finset.sum_range_id_mul_two]

/-- The point `xᵢ = u^{i+1}`. -/
noncomputable def zz (u : Kˣ) : Fin n → Kˣ := fun i ↦ u ^ ((i : ℤ) + 1)

lemma zz_val (u : Kˣ) (i : Fin n) : (zz u i : K) = (u : K) ^ ((i : ℤ) + 1) := by
  rw [zz, Units.val_zpow_eq_zpow_val]

lemma thR_zpow (ζ : K) (s : ℤ) (m : ℕ) :
    (1 - (X : K⟦X⟧) ^ (m + 1)) * (1 - C (ζ ^ s) * X ^ (m + 1)) * (1 - C (ζ ^ s)⁻¹ * X ^ (m + 1)) =
      (1 - X ^ (m + 1)) * (gz ζ (X ^ (m + 1)) s * gz ζ (X ^ (m + 1)) (-s)) := by
  rw [gz, gz, zpow_neg]; ring

theorem wR_zz (u : Kˣ) (hu : IsPrimitiveRoot (u : K) (2 * n + 2)) (hn : 0 < n) :
    wR (zz u : Fin n → Kˣ) = qk 1 1 (1 : K) ^ (n * (n - 1)) *
      (qk (2 * n + 2) (2 * n + 2) (1 : K) ^ (n - 1) * qk (n + 1) (n + 1) 1 * qk 1 1 (-1)) := by
  set ζ : K := (u : K)
  have e1 : ∀ i : Fin n, zv (zz u) ((2 : ℤ) • Pi.single i 1) = ζ ^ (2 * ((i : ℤ) + 1)) := by
    intro i; rw [zv_smul_single', zz_val, ← zpow_mul, mul_comm]
  have e2 : ∀ i k : Fin n, zv (zz u) (Pi.single i 1 + Pi.single k 1) =
      ζ ^ ((i : ℤ) + 1 + (k + 1)) := by
    intro i k; rw [zv_add, zv_single, zv_single, zz_val, zz_val, ← zpow_add₀ (Units.ne_zero u)]
  have e3 : ∀ i k : Fin n, zv (zz u) (Pi.single i 1 - Pi.single k 1) =
      ζ ^ ((i : ℤ) + 1 - (k + 1)) := by
    intro i k
    rw [sub_eq_add_neg, zv_add, zv_neg, zv_single, zv_single, zz_val, zz_val,
      zpow_sub₀ (Units.ne_zero u), div_eq_mul_inv]
  have hW : HasProd (fun m ↦ (∏ i : Fin n, (1 - (X : K⟦X⟧) ^ (m + 1)) *
      (1 - C (zv (zz u) ((2 : ℤ) • Pi.single i 1)) * X ^ (m + 1)) *
      (1 - C (zv (zz u) ((2 : ℤ) • Pi.single i 1))⁻¹ * X ^ (m + 1))) *
      ∏ i : Fin n, ∏ k ∈ Ioi i, ((1 - (X : K⟦X⟧) ^ (m + 1)) *
      (1 - C (zv (zz u) (Pi.single i 1 + Pi.single k 1)) * X ^ (m + 1)) *
      (1 - C (zv (zz u) (Pi.single i 1 + Pi.single k 1))⁻¹ * X ^ (m + 1))) *
      ((1 - (X : K⟦X⟧) ^ (m + 1)) *
      (1 - C (zv (zz u) (Pi.single i 1 - Pi.single k 1)) * X ^ (m + 1)) *
      (1 - C (zv (zz u) (Pi.single i 1 - Pi.single k 1))⁻¹ * X ^ (m + 1))))
      (wR (zz u)) :=
    (hasProd_prod fun i _ ↦ hasProd_thR _).mul
      (hasProd_prod fun i _ ↦ hasProd_prod fun k _ ↦ (hasProd_thR _).mul (hasProd_thR _))
  have hR : HasProd (fun m ↦ (1 - C (1 : K) * X ^ (1 + 1 * m)) ^ (n * (n - 1)) *
      ((1 - C (1 : K) * X ^ ((2 * n + 2) + (2 * n + 2) * m)) ^ (n - 1) *
        (1 - C (1 : K) * X ^ ((n + 1) + (n + 1) * m)) * (1 - C (-1 : K) * X ^ (1 + 1 * m))))
      (qk 1 1 (1 : K) ^ (n * (n - 1)) *
        (qk (2 * n + 2) (2 * n + 2) (1 : K) ^ (n - 1) * qk (n + 1) (n + 1) 1 * qk 1 1 (-1))) :=
    ((hasProd_qp one_pos).pow _).mul ((((hasProd_qp (by omega)).pow _).mul
      (hasProd_qp (by omega))).mul (hasProd_qp one_pos))
  refine hW.unique (hR.congr_fun fun m ↦ ?_)
  simp only [e1, e2, e3, thR_zpow]
  set y : K⟦X⟧ := X ^ (m + 1) with hy
  have hy0 : constantCoeff y = 0 := by simp [y]
  have hphi := phi_eq hu y hy0 hn
  rw [phiC] at hphi
  have hpair : ∀ i k : Fin n, (1 - y) * (gz ζ y ((i : ℤ) + 1 + (k + 1)) *
      gz ζ y (-((i : ℤ) + 1 + (k + 1)))) * ((1 - y) * (gz ζ y ((i : ℤ) + 1 - (k + 1)) *
      gz ζ y (-((i : ℤ) + 1 - (k + 1))))) = (1 - y) ^ 2 * hh y ζ i k := by
    intro i k; rw [hh]; ring
  have hL1 : ∏ i : Fin n, (1 - y) * (gz ζ y (2 * ((i : ℤ) + 1)) * gz ζ y (-(2 * ((i : ℤ) + 1)))) =
      (1 - y) ^ n * ∏ i : Fin n, gz ζ y (2 * ((i : ℤ) + 1)) * gz ζ y (-(2 * ((i : ℤ) + 1))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL2 : ∀ i : Fin n, ∏ k ∈ Ioi i, (1 - y) * (gz ζ y ((i : ℤ) + 1 + (k + 1)) *
      gz ζ y (-((i : ℤ) + 1 + (k + 1)))) * ((1 - y) * (gz ζ y ((i : ℤ) + 1 - (k + 1)) *
      gz ζ y (-((i : ℤ) + 1 - (k + 1))))) =
      (1 - y) ^ (2 * #(Ioi i)) * ∏ k ∈ Ioi i, hh y ζ i k := by
    intro i
    rw [Finset.prod_congr rfl fun k _ ↦ hpair i k, Finset.prod_mul_distrib, Finset.prod_const,
      ← pow_mul]
  rw [hL1, Finset.prod_congr rfl fun i _ ↦ hL2 i,
    Finset.prod_mul_distrib (f := fun i ↦ (1 - y) ^ (2 * #(Ioi i))), Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum, sum_card_Ioi]
  have r1 : (X : K⟦X⟧) ^ (1 + 1 * m) = y := by rw [hy]; ring_nf
  have r2 : (X : K⟦X⟧) ^ (2 * n + 2 + (2 * n + 2) * m) = y ^ (2 * n + 2) := by
    rw [hy, ← pow_mul]; ring_nf
  have r3 : (X : K⟦X⟧) ^ (n + 1 + (n + 1) * m) = y ^ (n + 1) := by
    rw [hy, ← pow_mul]; ring_nf
  rw [r1, r2, r3]
  simp only [map_one, one_mul, map_neg, neg_one_mul, sub_neg_eq_add]
  linear_combination (1 - y) ^ (n * (n - 1)) * hphi

lemma constantCoeff_qk {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (a : K) :
    constantCoeff (qk r c a) = 1 :=
  constantCoeff_of_hasProd (hasProd_qp hr) fun m ↦ by
    simp [hc.ne']

lemma weylC_zz_ne_zero (u : Kˣ) (hu : IsPrimitiveRoot (u : K) (2 * n + 2)) :
    weylC n (fun i ↦ (zz u i : K)) ≠ 0 := by
  have hz : ∀ i : Fin n, (zz u i : K) = (u : K) ^ ((i : ℕ) + 1) := by
    intro i; rw [zz_val]; exact_mod_cast zpow_natCast (u : K) ((i : ℕ) + 1)
  rw [weylC]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_)
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun k hk ↦ ?_)
  · refine mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (sub_ne_zero.2 (Ne.symm ?_))
    rw [hz, ← pow_mul]
    exact hu.pow_ne_one_of_pos_of_lt (by positivity) (by have := i.isLt; nlinarith)
  · have hik : i < k := Finset.mem_Ioi.1 hk
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (sub_ne_zero.2 (Ne.symm ?_)))
      (sub_ne_zero.2 (Ne.symm ?_))
    · rw [hz, hz, ← pow_add]
      exact hu.pow_ne_one_of_pos_of_lt (by omega)
        (by have := k.isLt; have : (i : ℕ) < k := hik; omega)
    · intro h
      rw [div_eq_one_iff_eq (Units.ne_zero _), hz, hz] at h
      have := hu.pow_inj (by have := i.isLt; omega) (by have := k.isLt; omega) h
      have : (i : ℕ) < k := hik
      omega

/-- `(p; p)∞` in the `qk` notation. -/
lemma qk_one : qk 1 1 (1 : K) = ((X : K⟦X⟧); X)_∞ := by simp [qk]

/-- **The Macdonald identity of type `Cₙ`**, assuming a primitive `(2n+2)`-th root of unity. -/
theorem macdonald_Cn_of_root [CharZero K] (hn : 0 < n) (u : Kˣ)
    (hu : IsPrimitiveRoot (u : K) (2 * n + 2)) :
    sc (((X : K⟦X⟧); X)_∞ ^ (n * (n - 1))) * Lc n K = Wc n K := by
  set z : Fin n → Kˣ := zz u
  set α := ac (rho n) (Lc n K)
  set β := ac (rho n) (Wc n K)
  set H : K⟦X⟧ := qk (2 * n + 2) (2 * n + 2) (1 : K) ^ (n - 1) * qk (n + 1) (n + 1) 1 * qk 1 1 (-1)
  have hz : ∀ i, (z i : K) ^ NN n = 1 := by
    intro i
    rw [zz_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu.pow_eq_one,
      one_zpow]
  have hL : ev z (Lc n K) = H * C (weylC n fun i ↦ (z i : K)) := by
    rw [ev_Lc z hz]; congr 1; exact prod_qk_residues n hn
  have hW : ev z (Wc n K) = C (weylC n fun i ↦ (z i : K)) * (qk 1 1 1 ^ (n * (n - 1)) * H) := by
    rw [ev_Wc, wR_zz u hu hn]
  have hH : H ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp only [H, map_mul, map_pow, constantCoeff_qk (Nat.succ_pos _) (Nat.succ_pos _),
      one_pow, one_mul, map_zero] at this
    exact one_ne_zero this
  have hΔ : (C (weylC n fun i ↦ (z i : K)) : K⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff _ C_injective).2 (weylC_zz_ne_zero u hu)
  have hrel := congrArg (ev z) (sc_ac_rho_mul_Lc (n := n) (K := K))
  rw [map_mul, map_mul, ev_sc, ev_sc, hL, hW] at hrel
  have hβ : β = α * qk 1 1 1 ^ (n * (n - 1)) := by
    refine mul_right_cancel₀ (mul_ne_zero hH hΔ) ?_
    linear_combination hrel
  have hα : α ≠ 0 := by
    intro h0
    have h := eq_zero_of_isCn isCn_Lc h0
    have := hL
    rw [h, map_zero] at this
    exact mul_ne_zero hH hΔ this.symm
  have key := sc_ac_rho_mul_Lc (n := n) (K := K)
  refine ac_ext fun l ↦ ?_
  have hk := congrArg (ac l) key
  rw [ac_sc_mul, ac_sc_mul] at hk
  change β * _ = α * _ at hk
  rw [hβ] at hk
  rw [ac_sc_mul, ← qk_one]
  exact mul_left_cancel₀ hα (by linear_combination hk)

end QSeries.Macdonald
