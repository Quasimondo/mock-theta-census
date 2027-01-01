module

public import MockTheta.N77PT304Core
public import MockTheta.N77PT304Z
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# v273 Theorem 304: the exact values of `g_r`, framework

For `r = p^v r₁` (`p ∤ r₁`), the traces `t_i = Tr(R_r ρ^{−i})` are integer combinations of the
coordinates `a_j` of `R_r mod Φ_r` with Ramanujan sums as coefficients (`n77_pp_trZ_coord`).
A matrix `N` with `N·(c_r(j − i))_{i,j} ≡ p^{v−1} P (mod p^v)`, where the columns of `P` are the
reductions of `x^j` modulo `Φ_{r₁}`, turns `p^v ∣ t_i` (all `i`) into `R_r(x₀) = 0` for every
primitive `r₁`-th root of unity `x₀` of `𝔽̄_p`; a Bezout certificate excludes this for one `x₀`
(`n77_pp_ppart`). So `p^v ∤ g_r`; with `p^{v−1} ∣ c_r(k)` for all `k` this fixes `v_p(g_r)`.
-/

@[expose] public section

open Polynomial Finset QSeries.KronList QSeries.RamanujanSum MockTheta.Z2 MockTheta.N1
open scoped Nat

namespace MockTheta.N77

lemma n77_pp_pow_mod {M : Type*} [Monoid M] {x : M} {r : ℕ} (h : x ^ r = 1) (j : ℕ) :
    x ^ (j % r) = x ^ j := by
  conv_rhs => rw [← Nat.div_add_mod j r, pow_add, pow_mul, h, one_pow, one_mul]

/-- `q(x) = Σ_{j<n} q_j x^j` for a list of length at most `n`. -/
lemma n77_pp_lp_eval_range {D : Type*} [CommRing D] (l : List ℤ) {n : ℕ} (hn : l.length ≤ n)
    (x : D) : (lp l).eval₂ (Int.castRingHom D) x = ∑ j ∈ range n, (l.getD j 0 : D) * x ^ j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)]
    simp [lp]
  rw [eval₂_eq_sum_range' (n := n) _ (lt_of_le_of_lt (natDegree_lp_le l) (by omega))]
  simp [coeff_lp]

/-- **The traces in coordinates.** `trZ r (Q X^m) = Σ_{j<φ(r)} a_j c_r((j + m) mod r)` with
`a_j` the coefficients of `Q mod Φ_r`. -/
lemma n77_pp_trZ_coord {r : ℕ} (hr : 0 < r) (Q : ℤ[X]) (m : ℕ) :
    trZ r (Q * X ^ m) = ∑ j ∈ range (φ r), (Q %ₘ cyclotomic r ℤ).coeff j * ram r ((j + m) % r) := by
  have hζ := Complex.isPrimitiveRoot_exp r hr.ne'
  have hmon := cyclotomic.monic r ℤ
  have hne1 : cyclotomic r ℤ ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_cyclotomic, natDegree_one] at this
    exact (Nat.totient_pos.2 hr).ne' this
  have hdeg : (Q %ₘ cyclotomic r ℤ).natDegree < φ r := by
    have := natDegree_modByMonic_lt Q hmon hne1
    rwa [natDegree_cyclotomic] at this
  apply Int.cast_injective (α := ℂ)
  rw [← sum_primitiveRoots_eval hζ hr, Int.cast_sum]
  have hx : ∀ x ∈ primitiveRoots r ℂ, ((Q * X ^ m).map (Int.castRingHom ℂ)).eval x =
      ∑ j ∈ range (φ r), ((Q %ₘ cyclotomic r ℤ).coeff j : ℂ) * x ^ ((j + m) % r) := by
    intro x hx
    have hx' := (mem_primitiveRoots hr).1 hx
    have hΦx : ((cyclotomic r ℤ).map (Int.castRingHom ℂ)).eval x = 0 := by
      rw [map_cyclotomic]; exact hx'.isRoot_cyclotomic hr
    conv_lhs => rw [← modByMonic_add_div Q (cyclotomic r ℤ)]
    rw [Polynomial.map_mul, eval_mul, Polynomial.map_add, eval_add, Polynomial.map_mul, eval_mul,
      hΦx, zero_mul, add_zero, eval_map, eval₂_eq_sum_range' _ hdeg, Polynomial.map_pow, map_X,
      eval_pow, eval_X, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [eq_intCast, mul_assoc, ← pow_add, n77_pp_pow_mod hx'.pow_eq_one]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sum, sum_primitiveRoots_pow hζ hr, Int.cast_mul]

/-- From a Bezout certificate: `R_r(x₀) ≠ 0` at every root `x₀ ∈ 𝔽̄_ℓ` of `Φ_r` with
`x₀^r = 1` and `c(x₀) ≠ 0`. -/
theorem n77_pp_cert_ne {r ℓ g B E Brec : ℕ} [Fact ℓ.Prime] {Φ c : List ℤ}
    {A Bb U V : List (List ℤ)} (hΦ : lp Φ = cyclotomic r ℤ)
    (hrA : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r 1 A = true)
    (hrB : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r (r - 1) Bb = true)
    (hm : n77_pp_mainOK B E r g Φ A Bb U V c = true) {x0 : n77_pp_Fb ℓ}
    (hx0 : (cyclotomic r (n77_pp_Fb ℓ)).eval x0 = 0) (hxr : x0 ^ r = 1)
    (hcx : (lp c).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0 ≠ 0) :
    ((zf_Rgen r).map (Int.castRingHom (n77_pp_Fb ℓ))).eval x0 ≠ 0 := by
  simp only [n77_pp_mainOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hlA, hlB⟩, hchk⟩, _⟩, _⟩ := hm
  have hxΦ : (lp Φ).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0 = 0 := by
    rw [hΦ, ← eval_map, map_cyclotomic]; exact hx0
  have hA := n77_pp_recOK_sound hrA hxΦ hxr
  have hB := n77_pp_recOK_sound hrB hxΦ hxr
  simp only [pow_one] at hA
  set d := (r - 1) / 2
  set f := eval₂RingHom (Int.castRingHom (n77_pp_Fb ℓ)) x0
  have hid : (T2 U).map f * zf_Apol d x0 + (T2 V).map f * zf_Bpol d (x0 ^ (r - 1)) =
      C ((lp c).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0) := by
    refine Polynomial.funext fun t ↦ ?_
    have e := check2_sound hchk x0 t hxΦ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
    rw [eval_add, eval_mul, eval_mul, T2_map_eval, T2_map_eval, n77_pp_Apol_eval,
      n77_pp_Bpol_eval, eval_C, ← n77_pp_evT_A hlA hA, ← n77_pp_evT_B hlB hB, e]
  rw [n77_pp_Rgen_eval]
  refine (n77_pp_res_ne_zero_iff d x0 (x0 ^ (r - 1))).2 ?_
  refine ⟨C ((lp c).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0)⁻¹ * (T2 U).map f,
    C ((lp c).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0)⁻¹ * (T2 V).map f, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hid, ← C_mul, inv_mul_cancel₀ hcx, C_1]

lemma n77_pp_evT_one {D : Type*} [CommRing D] (x t : D) : evT [[1]] x t = 1 := by
  simp [evT, lp]

lemma n77_pp_evT_mono {D : Type*} [CommRing D] (s : ℕ) (x t : D) : evT [mono s 1] x t = x ^ s := by
  simp [evT, lp_mono]

/-- The reduction table `Pc` (column `s` = `x^s mod Φ_{r₁}`, `s < r₁`) in coordinates. -/
lemma n77_pp_fold {D : Type*} [CommRing D] {r1 ph1 B1 C1 n1 L1 : ℕ} {Φ1 : List ℤ}
    {Pc : List (List ℤ)}
    (hP : (List.range r1).all (fun s ↦ check2 B1 C1 n1 L1 1 [([[1]], [mono s 1])] (Pc.getD s [])
      Φ1 && decide ((Pc.getD s []).length ≤ ph1)) = true)
    {x : D} (hx : (lp Φ1).eval₂ (Int.castRingHom D) x = 0) (hxr : x ^ r1 = 1) (hr1 : 0 < r1)
    (a : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ range n, (a j : D) * x ^ j =
      ∑ s ∈ range ph1, ((∑ j ∈ range n, a j * (Pc.getD (j % r1) []).getD s 0 : ℤ) : D) * x ^ s := by
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hP
  have hcol : ∀ j, x ^ j = ∑ s ∈ range ph1, ((Pc.getD (j % r1) []).getD s 0 : D) * x ^ s := by
    intro j
    obtain ⟨hc, hl⟩ := hP (j % r1) (Nat.mod_lt _ hr1)
    have e := check2_sound hc x 1 hx
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      n77_pp_evT_one, n77_pp_evT_mono, one_mul, n77_pp_pow_mod hxr] at e
    rw [← n77_pp_lp_eval_range _ hl, ← e]
  rw [sum_congr rfl fun j _ ↦ by rw [hcol j]]
  simp only [mul_sum, Int.cast_sum, sum_mul, Int.cast_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun j _ ↦ by ring

lemma n77_pp_cyc_ne_one {r : ℕ} (hr : 0 < r) : cyclotomic r ℤ ≠ 1 := by
  intro h
  have := congrArg natDegree h
  rw [natDegree_cyclotomic, natDegree_one] at this
  exact (Nat.totient_pos.2 hr).ne' this

/-- **The `p`-part of `g_r`.** For `r = p^v r₁` (`p ∤ r₁`, `v ≥ 1`), with a Bezout certificate
for `R_r`, the reduction table `Pc` for `Φ_{r₁}`, a coefficient of `c mod (p, Φ_{r₁})` that is
not zero, and a matrix `N` with `N·(c_r(j − i)) ≡ p^{v−1} P (mod p^v)`: not all traces
`Tr(R_r ρ^{−i})` are divisible by `p^v`. -/
theorem n77_pp_ppart {r p v r1 g B E Brec ph ph1 B1 C1 n1 L1 : ℕ} (hp : p.Prime) (hr3 : 3 ≤ r)
    (hrv : r = p ^ v * r1) (hv : 1 ≤ v) (hpr1 : ¬ p ∣ r1) (hph : φ r = ph) (hph1 : φ r1 = ph1)
    {Φ c : List ℤ} {A Bb U V : List (List ℤ)} (hΦ : lp Φ = cyclotomic r ℤ)
    (hrA : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r 1 A = true)
    (hrB : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r (r - 1) Bb = true)
    (hm : n77_pp_mainOK B E r g Φ A Bb U V c = true)
    {Φ1 : List ℤ} (hΦ1 : lp Φ1 = cyclotomic r1 ℤ) {Pc : List (List ℤ)}
    (hP : (List.range r1).all (fun s ↦ check2 B1 C1 n1 L1 1 [([[1]], [mono s 1])] (Pc.getD s [])
      Φ1 && decide ((Pc.getD s []).length ≤ ph1)) = true)
    (hw : (List.range ph1).any (fun s ↦
      (∑ j ∈ range c.length, c.getD j 0 * (Pc.getD (j % r1) []).getD s 0) % (p : ℤ) != 0) = true)
    {N : List (List ℤ)} {rt : List ℤ} (hrt : rt = (List.range r).map (ram r))
    (hN : (List.range ph1).all (fun s ↦ (List.range ph).all fun j ↦
      ((∑ i ∈ range r, (N.getD s []).getD i 0 * rt.getD ((j + (r - 1) * i) % r) 0) -
        (p : ℤ) ^ (v - 1) * (Pc.getD (j % r1) []).getD s 0) % (p : ℤ) ^ v == 0) = true) :
    ¬ ∀ i < r, (p : ℤ) ^ v ∣ trZ r (zf_Rgen r * X ^ ((r - 1) * i)) := by
  intro hall
  have := Fact.mk hp
  have hr1 : 0 < r1 := by
    rcases Nat.eq_zero_or_pos r1 with h | h
    · rw [h, mul_zero] at hrv; omega
    · exact h
  have hr0 : 0 < r := by omega
  have hph1pos : 0 < ph1 := hph1 ▸ Nat.totient_pos.2 hr1
  -- the list `c mod (Φ_{r₁})`
  set wl : List ℤ := (List.range ph1).map fun s ↦
    ∑ j ∈ range c.length, c.getD j 0 * (Pc.getD (j % r1) []).getD s 0 with hwl
  have hwl_get : ∀ s < ph1, wl.getD s 0 =
      ∑ j ∈ range c.length, c.getD j 0 * (Pc.getD (j % r1) []).getD s 0 := by
    intro s hs
    rw [hwl, List.getD_eq_getElem _ _ (by simpa using hs)]
    simp
  have hwlen : wl.length = ph1 := by simp [hwl]
  have hW : ¬ n77_pp_ModL r1 p (lp wl) := by
    intro hM
    have h0 : (lp wl).map (Int.castRingHom (ZMod p)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hM ?_
      rw [natDegree_cyclotomic]
      refine lt_of_le_of_lt natDegree_map_le (lt_of_le_of_lt (natDegree_lp_le wl) ?_)
      omega
    simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hw
    obtain ⟨s, hs, hns⟩ := hw
    apply hns
    have := congrArg (fun q ↦ q.coeff s) h0
    simp only [coeff_map, coeff_zero, coeff_lp, eq_intCast] at this
    rw [← hwl_get s hs]
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
  obtain ⟨x0, hx0, hwx⟩ := (n77_pp_modL_iff_hub hr1 hpr1 (lp wl)).1 hW
  have hx1 : x0 ^ r1 = 1 := hx0.pow_eq_one
  have hΦ1x : (lp Φ1).eval₂ (Int.castRingHom (n77_pp_Fb p)) x0 = 0 := by
    rw [hΦ1, ← eval_map, map_cyclotomic]; exact hx0.isRoot_cyclotomic hr1
  have hcx : (lp c).eval₂ (Int.castRingHom (n77_pp_Fb p)) x0 ≠ 0 := by
    rw [eval_map, n77_pp_lp_eval_range wl hwlen.le] at hwx
    rw [n77_pp_lp_eval_range c le_rfl, n77_pp_fold hP hΦ1x hx1 hr1]
    refine fun h ↦ hwx ?_
    rw [← h]
    exact sum_congr rfl fun s hs ↦ by rw [hwl_get s (mem_range.1 hs)]
  have hxΦr : (cyclotomic r (n77_pp_Fb p)).eval x0 = 0 := by
    rw [hrv, cyclotomic_mul_prime_pow_eq (n77_pp_Fb p) hpr1 (by omega : 0 < v), eval_pow,
      (hx0.isRoot_cyclotomic hr1).eq_zero, zero_pow]
    have := Nat.pow_lt_pow_right hp.one_lt (by omega : v - 1 < v)
    omega
  have hxr : x0 ^ r = 1 := by rw [hrv, mul_comm, pow_mul, hx1, one_pow]
  have hRne := n77_pp_cert_ne hΦ hrA hrB hm hxΦr hxr hcx
  -- the coordinates of `R_r mod Φ_r`
  set Rm := zf_Rgen r %ₘ cyclotomic r ℤ with hRm
  have hdeg : Rm.natDegree < ph := by
    have := natDegree_modByMonic_lt (zf_Rgen r) (cyclotomic.monic r ℤ) (n77_pp_cyc_ne_one hr0)
    rwa [natDegree_cyclotomic, hph] at this
  have hrtg : ∀ k < r, rt.getD k 0 = ram r k := by
    intro k hk
    rw [hrt, List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  have ht : ∀ i, trZ r (zf_Rgen r * X ^ ((r - 1) * i)) =
      ∑ j ∈ range ph, Rm.coeff j * rt.getD ((j + (r - 1) * i) % r) 0 := by
    intro i
    rw [n77_pp_trZ_coord hr0, hph]
    exact sum_congr rfl fun j _ ↦ by rw [hrtg _ (Nat.mod_lt _ hr0)]
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hN
  have hz : ∀ s < ph1, (p : ℤ) ∣ ∑ j ∈ range ph, Rm.coeff j * (Pc.getD (j % r1) []).getD s 0 := by
    intro s hs
    set Mx : ℕ → ℤ := fun j ↦
      ∑ i ∈ range r, (N.getD s []).getD i 0 * rt.getD ((j + (r - 1) * i) % r) 0
    have h1 : (p : ℤ) ^ v ∣ ∑ i ∈ range r, (N.getD s []).getD i 0 *
        trZ r (zf_Rgen r * X ^ ((r - 1) * i)) :=
      dvd_sum fun i hi ↦ dvd_mul_of_dvd_right (hall i (mem_range.1 hi)) _
    have h2 : (p : ℤ) ^ v ∣ ∑ j ∈ range ph, Rm.coeff j *
        (Mx j - (p : ℤ) ^ (v - 1) * (Pc.getD (j % r1) []).getD s 0) :=
      dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
        (Int.dvd_of_emod_eq_zero (hN s hs j (mem_range.1 hj))) _
    have h3 : (p : ℤ) ^ (v - 1) * ∑ j ∈ range ph, Rm.coeff j * (Pc.getD (j % r1) []).getD s 0 =
        ∑ i ∈ range r, (N.getD s []).getD i 0 * trZ r (zf_Rgen r * X ^ ((r - 1) * i)) -
        ∑ j ∈ range ph, Rm.coeff j *
          (Mx j - (p : ℤ) ^ (v - 1) * (Pc.getD (j % r1) []).getD s 0) := by
      simp only [ht, Mx, mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm (s := range r)]
      have : ∀ j ∈ range ph, ∑ i ∈ range r, (N.getD s []).getD i 0 *
          (Rm.coeff j * rt.getD ((j + (r - 1) * i) % r) 0) = ∑ i ∈ range r,
          Rm.coeff j * ((N.getD s []).getD i 0 * rt.getD ((j + (r - 1) * i) % r) 0) :=
        fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
      rw [sum_congr rfl this]
      have : ∀ j ∈ range ph, (p : ℤ) ^ (v - 1) * (Rm.coeff j * (Pc.getD (j % r1) []).getD s 0) =
          Rm.coeff j * ((p : ℤ) ^ (v - 1) * (Pc.getD (j % r1) []).getD s 0) :=
        fun j _ ↦ by ring
      rw [sum_congr rfl this]
      ring
    have h4 : (p : ℤ) ^ (v - 1) * (p : ℤ) ∣ (p : ℤ) ^ (v - 1) *
        ∑ j ∈ range ph, Rm.coeff j * (Pc.getD (j % r1) []).getD s 0 := by
      rw [← pow_succ, Nat.sub_add_cancel hv, h3]
      exact dvd_sub h1 h2
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).1 h4
  apply hRne
  have hsplit := modByMonic_add_div (zf_Rgen r) (cyclotomic r ℤ)
  rw [← hsplit, Polynomial.map_add, eval_add, Polynomial.map_mul, eval_mul, map_cyclotomic, hxΦr,
    zero_mul, add_zero, eval_map, eval₂_eq_sum_range' _ hdeg]
  simp only [eq_intCast]
  rw [n77_pp_fold hP hΦ1x hx1 hr1 (fun j ↦ Rm.coeff j)]
  refine sum_eq_zero fun s hs ↦ ?_
  rw [(CharP.intCast_eq_zero_iff (n77_pp_Fb p) p _).2 (hz s (mem_range.1 hs)), zero_mul]

/-- `m ∣ Tr(R_r ρ^{−i})` for all `i` once `m` divides all Ramanujan sums `c_r(k)`, `k < r`. -/
theorem n77_pp_lower {r : ℕ} {m : ℤ} (hr : 0 < r)
    (hm : (List.range r).all (fun k ↦ ram r k % m == 0) = true) (i : ℕ) :
    m ∣ trZ r (zf_Rgen r * X ^ ((r - 1) * i)) := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hm
  rw [n77_pp_trZ_coord hr]
  exact dvd_sum fun j _ ↦ dvd_mul_of_dvd_right
    (Int.dvd_of_emod_eq_zero (hm _ (Nat.mod_lt _ hr))) _

/-- **Assembly.** For odd `3 ≤ r ≤ 99`, `r ∉ {3, 7}`, `r = ∏ p^v` over the list `fs`: if
`m = ∏ p^{v−1}` divides all traces and for each `(p, v)` not all traces are divisible by `p^v`,
then `g_r = m`. -/
theorem n77_pp_g_eq {r m : ℕ} (fs : List (ℕ × ℕ)) (hodd : Odd r) (h3 : 3 ≤ r) (h99 : r ≤ 99)
    (h37 : r ≠ 3 ∧ r ≠ 7) (hprod : r = (fs.map fun e ↦ e.1 ^ e.2).prod)
    (hm : m = (fs.map fun e ↦ e.1 ^ (e.2 - 1)).prod) (hfs : ∀ e ∈ fs, e.1.Prime ∧ 1 ≤ e.2)
    (hlow : ∀ i, (m : ℤ) ∣ trZ r (zf_Rgen r * X ^ ((r - 1) * i)))
    (hpp : ∀ e ∈ fs, ¬ ∀ i < r, ((e.1 : ℤ) ^ e.2) ∣ trZ r (zf_Rgen r * X ^ ((r - 1) * i))) :
    n77_pp_g r = m := by
  set g := n77_pp_g r with hg
  have hmg : (m : ℤ) ∣ g := Finset.dvd_gcd fun i _ ↦ hlow i
  have hg0 : 0 ≤ g := by
    rw [hg, n77_pp_g, ← Finset.normalize_gcd, ← Int.abs_eq_normalize]; exact abs_nonneg _
  have hnd : ∀ e ∈ fs, ¬ ((e.1 : ℤ) ^ e.2) ∣ g := fun e he hd ↦
    hpp e he fun i hi ↦ dvd_trans hd (Finset.gcd_dvd (mem_range.2 hi))
  have hpm : ∀ e ∈ fs, ((e.1 : ℤ) ^ e.2) ∣ e.1 * m := by
    intro e he
    have h1 : e.1 ^ (e.2 - 1) ∣ m := hm ▸ List.dvd_prod (List.mem_map.2 ⟨e, he, rfl⟩)
    have h2 : e.1 ^ e.2 ∣ e.1 * m := by
      rw [show e.2 = e.2 - 1 + 1 by have := (hfs e he).2; omega, pow_succ']
      exact mul_dvd_mul_left _ h1
    exact_mod_cast h2
  obtain ⟨k, hk⟩ := hmg
  have hm0 : (0 : ℤ) < m := by
    have : 0 < m := by
      rw [hm]
      exact List.prod_pos fun x hx ↦ by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact pow_pos (hfs e he).1.pos _
    exact_mod_cast this
  have hk0 : 0 ≤ k := by
    by_contra h
    have : (m : ℤ) * k < 0 := mul_neg_of_pos_of_neg hm0 (by omega)
    omega
  obtain ⟨e0, he0⟩ : ∃ e, e ∈ fs := by
    rcases fs with _ | ⟨e, _⟩
    · simp at hprod; omega
    · exact ⟨e, List.mem_cons_self⟩
  have hk1 : k = 1 := by
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h
    · exact absurd (by rw [hk, h, mul_zero]; exact dvd_zero _) (hnd e0 he0)
    · exact h
    · exfalso
      lift k to ℕ using hk0
      set q := k.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqg : (q : ℤ) ∣ g := by
        rw [hk]; exact dvd_mul_of_dvd_right (by exact_mod_cast Nat.minFac_dvd k) _
      have hqr : q ∣ r := by
        rcases n77_pp_theorem304 hodd h3 h99 hq hqg with h | h
        · exact h
        · omega
      rw [hprod] at hqr
      obtain ⟨a, ha, hqa⟩ := (Nat.Prime.prime hq).dvd_prod_iff.1 hqr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      have hqe : q = e.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs e he).1).1
        ((Nat.Prime.prime hq).dvd_of_dvd_pow hqa)
      apply hnd e he
      rw [hk]
      refine dvd_trans (hpm e he) ?_
      rw [mul_comm (e.1 : ℤ)]
      exact mul_dvd_mul_left _ (by rw [← hqe]; exact_mod_cast Nat.minFac_dvd k)
  rw [hk, hk1, mul_one]

end MockTheta.N77
