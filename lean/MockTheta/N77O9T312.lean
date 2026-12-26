module

public import MockTheta.N77O9P381
import Mathlib.Tactic

/-!
# v278 Theorem 312: three criteria for `𝒲̃_{[h]}(T; p₀) ≠ 0` on `|T| = 1`

`p₀` a primitive `2h`-th root of unity, `h ≥ 2`. `Ã_h(T; ρ) = Σ_{n<h} c_n(ρ)Tⁿ` is
`Z2.zf_Apol (h − 1) ρ`, `B̃_h(T; ρ⁻¹) = T^{h−1}𝒲̃_{[h]}(1/T; ρ⁻¹)` is `Z2.zf_Bpol (h − 1) ρ⁻¹`
(monic of degree `h − 1`). The integers of the text (`ρ` a primitive `2r`-th root of unity):

* `R̃_r(Y) = Res_T(Ã_r(T; Y), B̃_r(T; Y^{2r−1}))` (`n77_o9_Rgen`), `Ñ_r = Res(Φ_{2r}, R̃_r)`
  (`n77_o9_Nt`), which is `Norm_{ℚ(ρ)/ℚ} Res_T(Ã_r(T; ρ), B̃_r(T; ρ⁻¹))` (`n77_o9_Nt_eq`);
* `M̃(Y) = Res_T(Ã_r(T; Y), T^r + 2)` (`n77_o9_Mgen`), `M̃_r = Res(Φ_{2r}, M̃)` (`n77_o9_Mt`);
* the even-`k` `R_r`, `N_r` of v261 are `Z2.zf_Rgen r`, `Z2.zf_N r`.

The proofs reduce modulo a prime above `ℓ` (`ℓ = q`, `2`, `ℓ ≥ 5`) through a ring homomorphism
`f : ℤ̄ → D` onto a domain of characteristic `ℓ` in which `f(p₀)` satisfies every integer relation
of a chosen root of unity `x₀` of a field of characteristic `ℓ`
(`QSeries.Cyclotomic.exists_reduction_of_primitiveRoot`); that is the choice of `𝔔` (resp. `𝔓`) in
the text. A common root of two polynomials kills their resultant (`n77_o9_res_zero`), which
replaces the leading-coefficient argument of (1) and the resultant arguments of (2), (3).
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.Z2

/-! ### The integers `Ñ_r`, `M̃_r` -/

/-- `R̃(Y) = Res_T(Ã_r(T; Y), B̃_r(T; Y^{2r−1}))` in `ℤ[Y]`, degrees `(r − 1, r − 1)`. -/
def n77_o9_Rgen (r : ℕ) : ℤ[X] :=
  resultant (zf_Apol (r - 1) (X : ℤ[X])) (zf_Bpol (r - 1) ((X : ℤ[X]) ^ (2 * r - 1))) (r - 1)
    (r - 1)

/-- `Ñ_r = Res_Y(Φ_{2r}(Y), R̃(Y))`. -/
def n77_o9_Nt (r : ℕ) : ℤ := resultant (cyclotomic (2 * r) ℤ) (n77_o9_Rgen r)

/-- `M̃(Y) = Res_T(Ã_r(T; Y), T^r + 2)` in `ℤ[Y]`, degrees `(r − 1, r)`. -/
def n77_o9_Mgen (r : ℕ) : ℤ[X] := resultant (zf_Apol (r - 1) (X : ℤ[X])) (X ^ r + 2) (r - 1) r

/-- `M̃_r = Res_Y(Φ_{2r}(Y), M̃(Y))`. -/
def n77_o9_Mt (r : ℕ) : ℤ := resultant (cyclotomic (2 * r) ℤ) (n77_o9_Mgen r)

lemma n77_o9_Rgen_eval {K : Type*} [CommRing K] (r : ℕ) (x : K) :
    (n77_o9_Rgen r).eval₂ (Int.castRingHom K) x = resultant (zf_Apol (r - 1) x)
      (zf_Bpol (r - 1) (x ^ (2 * r - 1))) (r - 1) (r - 1) := by
  have := resultant_map_map (zf_Apol (r - 1) (X : ℤ[X]))
    (zf_Bpol (r - 1) ((X : ℤ[X]) ^ (2 * r - 1))) (r - 1) (r - 1)
    (eval₂RingHom (Int.castRingHom K) x)
  rw [zf_Apol_map, zf_Bpol_map, coe_eval₂RingHom, eval₂_X, eval₂_X_pow] at this
  rw [n77_o9_Rgen]
  exact this.symm

/-- `Ñ_r = Π_μ Res_T(Ã_r(T; μ), B̃_r(T; μ⁻¹))` over the primitive `2r`-th roots `μ ∈ ℂ`, the norm
`Norm_{ℚ(ρ)/ℚ}(R̃_r)` of the text. -/
lemma n77_o9_Nt_eq {r : ℕ} (hr : 0 < r) :
    ((n77_o9_Nt r : ℤ) : ℂ) = ∏ μ ∈ primitiveRoots (2 * r) ℂ,
      resultant (zf_Apol (r - 1) μ) (zf_Bpol (r - 1) μ⁻¹) (r - 1) (r - 1) := by
  rw [n77_o9_Nt, n77_pp_prod_eq_res (by omega)]
  refine prod_congr rfl fun μ hμ ↦ ?_
  have hμ' := (mem_primitiveRoots (by omega)).1 hμ
  rw [aeval_def, algebraMap_int_eq, n77_o9_Rgen_eval]
  congr 2
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel (by omega), hμ'.pow_eq_one]

/-- `M̃_r = Π_μ Res_T(Ã_r(T; μ), T^r + 2)` over the primitive `2r`-th roots `μ ∈ ℂ`. -/
lemma n77_o9_Mt_eq {r : ℕ} (hr : 0 < r) :
    ((n77_o9_Mt r : ℤ) : ℂ) = ∏ μ ∈ primitiveRoots (2 * r) ℂ,
      resultant (zf_Apol (r - 1) μ) (X ^ r + 2) (r - 1) r := by
  rw [n77_o9_Mt, n77_pp_prod_eq_res (by omega)]
  refine prod_congr rfl fun μ _ ↦ ?_
  have := resultant_map_map (zf_Apol (r - 1) (X : ℤ[X])) (X ^ r + 2) (r - 1) r
    (eval₂RingHom (Int.castRingHom ℂ) μ)
  rw [zf_Apol_map, coe_eval₂RingHom, eval₂_X] at this
  rw [aeval_def, algebraMap_int_eq, n77_o9_Mgen, ← this]
  congr 1
  simp [Polynomial.map_add, Polynomial.map_pow]

/-- `Ñ₁ = M̃₁ = 1`. -/
lemma n77_o9_Nt_one : n77_o9_Nt 1 = 1 ∧ n77_o9_Mt 1 = 1 := by
  have hA : zf_Apol 0 (X : ℤ[X]) = C 1 := by simp [zf_Apol, zf_cR]
  have hR : n77_o9_Rgen 1 = 1 := by
    rw [n77_o9_Rgen, show 1 - 1 = 0 by rfl, hA, resultant_C_zero_left, pow_zero]
  have hM : n77_o9_Mgen 1 = 1 := by
    rw [n77_o9_Mgen, show 1 - 1 = 0 by rfl, hA, resultant_C_zero_left, one_pow]
  refine ⟨?_, ?_⟩
  · rw [n77_o9_Nt, hR, ← C_1]
    conv_lhs => rw [natDegree_C]
    rw [resultant_C_zero_right, one_pow]
  · rw [n77_o9_Mt, hM, ← C_1]
    conv_lhs => rw [natDegree_C]
    rw [resultant_C_zero_right, one_pow]

/-! ### Resultants and common roots -/

/-- A common root `x` of `f`, `g ∈ ℤ[X]` in any commutative ring kills `Res(f, g)`. -/
lemma n77_o9_res_zero {D : Type*} [CommRing D] (f g : ℤ[X]) (hf : f.natDegree ≠ 0) {x : D}
    (hfx : f.eval₂ (Int.castRingHom D) x = 0) (hgx : g.eval₂ (Int.castRingHom D) x = 0) :
    ((resultant f g : ℤ) : D) = 0 := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf)
  have := congrArg (eval₂ (Int.castRingHom D) x) e
  rw [eval₂_add, eval₂_mul, eval₂_mul, hfx, hgx, eval₂_C] at this
  simpa using this.symm

lemma n77_o9_Apol_eval_W {K : Type*} [CommRing K] {h : ℕ} (hh : 0 < h) (x t : K) :
    (zf_Apol (h - 1) x).eval t = n77_o9_W h x t := by
  have := n77_pp_Apol_eval (2 * h - 1) x t
  rw [show (2 * h - 1 - 1) / 2 = h - 1 by omega] at this
  rw [this, n77_o9_W_eq_n1 hh]

lemma n77_o9_Bpol_eval_B {K : Type*} [CommRing K] {h : ℕ} (u t : K) :
    (zf_Bpol (h - 1) u).eval t = n1_B (2 * h - 1) u t := by
  have := n77_pp_Bpol_eval (2 * h - 1) u t
  rwa [show (2 * h - 1 - 1) / 2 = h - 1 by omega] at this

/-- A common zero `t` of `Ã_r(x; ·)` and `B̃_r(x^{2r−1}; ·)` gives `R̃(x) = 0` (`r ≥ 2`). -/
lemma n77_o9_bezout {D : Type*} [CommRing D] {r : ℕ} (hr : 2 ≤ r) (x t : D)
    (hA : n77_o9_W r x t = 0) (hB : n1_B (2 * r - 1) (x ^ (2 * r - 1)) t = 0) :
    (n77_o9_Rgen r).eval₂ (Int.castRingHom D) x = 0 := by
  obtain ⟨U, V, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (zf_Apol (r - 1) (X : ℤ[X]))
    (zf_Bpol (r - 1) ((X : ℤ[X]) ^ (2 * r - 1))) (zf_Apol_natDegree _ _)
    (zf_Bpol_natDegree _ _).le (Or.inl (by omega))
  set ev := eval₂RingHom (Int.castRingHom D) x
  have e2 := congrArg (fun F ↦ (F.map ev).eval t) e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C,
    zf_Apol_map, zf_Bpol_map, map_pow] at e2
  rw [show ev X = x from eval₂_X _ _, n77_o9_Apol_eval_W (by omega), n77_o9_Bpol_eval_B, hA, hB,
    zero_mul, zero_mul, add_zero] at e2
  rw [n77_o9_Rgen]
  exact e2.symm

/-- A common zero `t` of `Ã_r(x; ·)` and `T^r + 2` gives `M̃(x) = 0`. -/
lemma n77_o9_bezoutM {D : Type*} [CommRing D] {r : ℕ} (hr : 0 < r) (x t : D)
    (hA : n77_o9_W r x t = 0) (hT : t ^ r + 2 = 0) :
    (n77_o9_Mgen r).eval₂ (Int.castRingHom D) x = 0 := by
  have hdeg : ((X : (ℤ[X])[X]) ^ r + 2).natDegree ≤ r := by
    refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le r) ?_)
    rw [show (2 : (ℤ[X])[X]) = C 2 from rfl, natDegree_C]; exact Nat.zero_le _
  obtain ⟨U, V, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (zf_Apol (r - 1) (X : ℤ[X]))
    (X ^ r + 2) (zf_Apol_natDegree _ _) hdeg (Or.inr hr.ne')
  set ev := eval₂RingHom (Int.castRingHom D) x
  have e2 := congrArg (fun F ↦ (F.map ev).eval t) e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C,
    zf_Apol_map, Polynomial.map_pow, map_X, Polynomial.map_ofNat, eval_pow, eval_X,
    eval_ofNat] at e2
  rw [show ev X = x from eval₂_X _ _, n77_o9_Apol_eval_W hr, hA, hT, zero_mul, zero_mul,
    add_zero] at e2
  rw [n77_o9_Mgen]
  exact e2.symm

/-! ### Zeros on the circle -/

/-- A zero `T` on the circle of `𝒲̃_{[h]}(·; p)`, `p` a primitive `2h`-th root of unity, `h ≥ 2`:
`T ≠ 0`, `T` and `1/T` are algebraic integers and `𝒲̃_{[h]}(1/T; 1/p) = 0`. -/
lemma n77_o9_circle {h : ℕ} (hh : 2 ≤ h) {p : ℂ} (hp : IsPrimitiveRoot p (2 * h)) {T : ℂ}
    (hTn : ‖T‖ = 1) (hT : n77_o9_W h p T = 0) :
    T ≠ 0 ∧ IsIntegral ℤ T ∧ IsIntegral ℤ T⁻¹ ∧ n77_o9_W h p⁻¹ T⁻¹ = 0 := by
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by omega)
  rw [n77_o9_W_eq_n1 (by omega), n1_W_eq_zf] at hT
  have h3 : 3 ≤ 2 * h - 1 := by omega
  have hc := zf_W_conj hpn hTn hT
  obtain ⟨hT0, hTi'⟩ := zf_inv_int hpi h3 hT
  have hTi := (zf_inv_int hpi' h3 hc).2
  rw [inv_inv] at hTi
  refine ⟨hT0, hTi, hTi', ?_⟩
  rw [n77_o9_W_eq_n1 (by omega), n1_W_eq_zf]; exact hc

/-- `c_n` as the value of an integer polynomial. -/
lemma n77_o9_eval₂_c {K : Type*} [CommRing K] (x : K) (n : ℕ) :
    (n1_c (X : ℤ[X]) n).eval₂ (Int.castRingHom K) x = n1_c x n := by
  have := n1_c_map (eval₂RingHom (Int.castRingHom K) x) X n
  rwa [coe_eval₂RingHom, eval₂_X] at this

/-- The block multiplier transfers along a map that preserves the integer relations of a
primitive `2r`-th root of unity `x₁` of a field. -/
lemma n77_o9_transfer_c {k : Type*} [Field k] {r : ℕ} (hr : 0 < r) {x1 : k}
    (hx1 : IsPrimitiveRoot x1 (2 * r)) {D : Type*} [CommRing D] {z : D}
    (hz : ∀ q : ℤ[X], q.eval₂ (Int.castRingHom k) x1 = 0 → q.eval₂ (Int.castRingHom D) z = 0)
    (n : ℕ) : n1_c z (n + r) = -2 * n1_c z n := by
  have key := hz (n1_c (X : ℤ[X]) (n + r) + 2 * n1_c X n) (by
    rw [eval₂_add, eval₂_mul, n77_o9_eval₂_c, n77_o9_eval₂_c, n77_o9_c_add hr hx1, eval₂_ofNat]
    ring)
  rw [eval₂_add, eval₂_mul, n77_o9_eval₂_c, n77_o9_eval₂_c, eval₂_ofNat] at key
  linear_combination key

lemma n77_o9_transfer_cyc {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) {x1 : k}
    (hx1 : IsPrimitiveRoot x1 m) {D : Type*} [CommRing D] {z : D}
    (hz : ∀ q : ℤ[X], q.eval₂ (Int.castRingHom k) x1 = 0 → q.eval₂ (Int.castRingHom D) z = 0) :
    (cyclotomic m ℤ).eval₂ (Int.castRingHom D) z = 0 := by
  refine hz _ ?_
  have := (hx1.isRoot_cyclotomic hm).eq_zero
  rwa [← map_cyclotomic m (Int.castRingHom k), eval_map] at this

/-- The relations of `x₁⁻¹ = x₁^{m−1}` transfer to `z^{m−1}`. -/
lemma n77_o9_transfer_inv {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) {x1 : k}
    (hx1 : IsPrimitiveRoot x1 m) {D : Type*} [CommRing D] {z : D}
    (hz : ∀ q : ℤ[X], q.eval₂ (Int.castRingHom k) x1 = 0 → q.eval₂ (Int.castRingHom D) z = 0)
    (q : ℤ[X]) (hq : q.eval₂ (Int.castRingHom k) x1⁻¹ = 0) :
    q.eval₂ (Int.castRingHom D) (z ^ (m - 1)) = 0 := by
  have hinv : x1 ^ (m - 1) = x1⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel hm, hx1.pow_eq_one])
  have := hz (q.comp (X ^ (m - 1))) (by rw [eval₂_comp, eval₂_X_pow, hinv]; exact hq)
  rwa [eval₂_comp, eval₂_X_pow] at this

/-- The inverse in a commutative ring is unique. -/
lemma n77_o9_inv_unique {D : Type*} [CommRing D] {y u v : D} (hu : y * u = 1) (hv : y * v = 1) :
    u = v := by
  calc u = u * (y * v) := by rw [hv, mul_one]
    _ = (y * u) * v := by ring
    _ = v := by rw [hu, one_mul]

/-- `x^m = 1`, `xu = 1` give `u = x^{m−1}`. -/
lemma n77_o9_inv_pow {D : Type*} [CommRing D] {m : ℕ} (hm : 0 < m) {x u : D} (hxm : x ^ m = 1)
    (hxu : x * u = 1) : u = x ^ (m - 1) :=
  n77_o9_inv_unique hxu (by rw [← pow_succ', Nat.sub_add_cancel hm, hxm])

/-- A primitive `m`-th root of unity in `\bar 𝔽_ℓ` for `ℓ ∤ m`. -/
lemma n77_o9_exists_prim (ℓ : ℕ) [Fact ℓ.Prime] {m : ℕ} (hm : 0 < m) (hlm : ¬ ℓ ∣ m) :
    ∃ x0 : n77_pp_Fb ℓ, IsPrimitiveRoot x0 m := by
  have hne : NeZero (m : n77_pp_Fb ℓ) :=
    ⟨fun h0 ↦ hlm ((CharP.cast_eq_zero_iff (n77_pp_Fb ℓ) ℓ m).1 h0)⟩
  have hdeg : (cyclotomic m (n77_pp_Fb ℓ)).degree ≠ 0 := by
    rw [degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hm).ne'
  obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨x0, (isRoot_cyclotomic_iff).1 hx0⟩

/-! ### (1): the direct prime-field criterion -/

/-- **v278 Theorem 312 (1)**: a prime `q`, a primitive `2h`-th root of unity `ρ ∈ 𝔽_q` with
`Ã_h(T; ρ)`, `B̃_h(T; ρ⁻¹)` coprime in `𝔽_q[T]` give `𝒲̃_{[h]}(T; p₀) ≠ 0` on `|T| = 1`. -/
theorem n77_o9_t312_one {h q : ℕ} (hh : 2 ≤ h) (hq : q.Prime) {ρ : ZMod q}
    (hρ : IsPrimitiveRoot ρ (2 * h))
    (hcop : IsCoprime (zf_Apol (h - 1) ρ) (zf_Bpol (h - 1) ρ⁻¹)) {p : ℂ}
    (hp : IsPrimitiveRoot p (2 * h)) {T : ℂ} (hTn : ‖T‖ = 1) : n77_o9_W h p T ≠ 0 := by
  intro hT
  set S := integralClosure ℤ ℂ
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hT0, hTi, hTi', hT'⟩ := n77_o9_circle hh hp hTn hT
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hp' : IsPrimitiveRoot p (2 * h * q ^ 0) := by rwa [pow_zero, mul_one]
  obtain ⟨D, _, _, f, hqD, hf⟩ :=
    QSeries.Cyclotomic.exists_reduction_of_primitiveRoot hq (by omega) hp' hpi hρ
      (ZMod.natCast_self q)
  have : CharP D q := (CharP.charP_iff_prime_eq_zero hq).2 hqD
  set φ := ZMod.castHom (dvd_refl q) D
  let P : S := ⟨p, hpi⟩
  let Pi : S := ⟨p⁻¹, hpi'⟩
  let TT : S := ⟨T, hTi⟩
  let Ti : S := ⟨T⁻¹, hTi'⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hPPi : P * Pi = 1 := hval (by simp [P, Pi, mul_inv_cancel₀ hp0])
  have hTTi : TT * Ti = 1 := hval (by simp [TT, Ti, mul_inv_cancel₀ hT0])
  have hWS : n77_o9_W h P TT = 0 := hval (by
    rw [show S.val (n77_o9_W h P TT) = n77_o9_W h p T from
      n77_o9_W_map S.val.toRingHom h P TT]; exact hT)
  have hWS' : n77_o9_W h Pi Ti = 0 := hval (by
    rw [show S.val (n77_o9_W h Pi Ti) = n77_o9_W h p⁻¹ T⁻¹ from
      n77_o9_W_map S.val.toRingHom h Pi Ti]; exact hT')
  -- `f(p) = φ(ρ)`, `f(1/p) = φ(ρ⁻¹)`
  have hy : f P = φ ρ := by
    have h1 := hf (X - ((ρ.val : ℕ) : ℤ[X])) (by
      rw [eval₂_sub, eval₂_X, eval₂_natCast, ZMod.natCast_zmod_val, sub_self])
    rw [eval₂_sub, eval₂_X, eval₂_natCast] at h1
    change f ⟨p, hpi⟩ = φ ρ
    rw [sub_eq_zero.1 h1, ← map_natCast φ, ZMod.natCast_zmod_val]
  have hρ0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have hy' : f Pi = φ ρ⁻¹ := n77_o9_inv_unique (y := f P)
    (by rw [← map_mul, hPPi, map_one]) (by rw [hy, ← map_mul, mul_inv_cancel₀ hρ0, map_one])
  obtain ⟨s, t, hst⟩ := hcop
  have e := congrArg (fun F ↦ (F.map φ).eval (f TT)) hst
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
    eval_one, zf_Apol_map, zf_Bpol_map] at e
  rw [← hy, ← hy', n77_o9_Apol_eval_W (by omega), n77_o9_Bpol_eval_B,
    n1_B_eq (2 * h - 1) (v := f Ti) (by rw [← map_mul, hTTi, map_one]),
    ← n77_o9_W_eq_n1 (by omega), ← n77_o9_W_map, ← n77_o9_W_map, hWS, hWS'] at e
  simp at e

/-! ### (2): reduction at `ℓ = 2` -/

/-- **v278 Theorem 312 (2)**, in the form of v272: `h = 2^a r` (`a ≥ 1`, `r` odd) and
`R_r(x₀) ≠ 0` at one primitive `r`-th root of unity `x₀ ∈ \bar 𝔽₂` (`N77.n77_pp_Hub r 2`). -/
theorem n77_o9_t312_hub {a r : ℕ} (ha : 0 < a) (hr : Odd r) (hH : n77_pp_Hub r 2) {p : ℂ}
    (hp : IsPrimitiveRoot p (2 * (2 ^ a * r))) {T : ℂ} (hTn : ‖T‖ = 1) :
    n77_o9_W (2 ^ a * r) p T ≠ 0 := by
  intro hT
  set S := integralClosure ℤ ℂ
  set h := 2 ^ a * r with hhdef
  have hr0 : 0 < r := hr.pos
  have hh : 2 ≤ h := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    calc 2 ≤ 2 ^ a := this
      _ ≤ h := Nat.le_mul_of_pos_right _ hr0
  obtain ⟨hT0, hTi, hTi', hT'⟩ := n77_o9_circle hh hp hTn hT
  obtain ⟨x0, hx0, hne⟩ := hH
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hp' : IsPrimitiveRoot p (r * 2 ^ (a + 1)) := by
    rw [show r * 2 ^ (a + 1) = 2 * h by rw [hhdef, pow_succ]; ring]; exact hp
  have hk : ((2 : ℕ) : n77_pp_Fb 2) = 0 := CharP.cast_eq_zero _ 2
  obtain ⟨D, _, _, f, h2D, hf⟩ :=
    QSeries.Cyclotomic.exists_reduction_of_primitiveRoot Nat.prime_two hr0 hp' hpi hx0 hk
  let P : S := ⟨p, hpi⟩
  let Pi : S := ⟨p⁻¹, hpi'⟩
  let TT : S := ⟨T, hTi⟩
  let Ti : S := ⟨T⁻¹, hTi'⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hPPi : P * Pi = 1 := hval (by simp [P, Pi, mul_inv_cancel₀ hp0])
  have hTTi : TT * Ti = 1 := hval (by simp [TT, Ti, mul_inv_cancel₀ hT0])
  have hWS : n77_o9_W h P TT = 0 := hval (by
    rw [show S.val (n77_o9_W h P TT) = n77_o9_W h p T from
      n77_o9_W_map S.val.toRingHom h P TT]; exact hT)
  have hWS' : n77_o9_W h Pi Ti = 0 := hval (by
    rw [show S.val (n77_o9_W h Pi Ti) = n77_o9_W h p⁻¹ T⁻¹ from
      n77_o9_W_map S.val.toRingHom h Pi Ti]; exact hT')
  have hΦ : n1_ev r (f P) = 0 := n77_o9_transfer_cyc hr0 hx0 hf
  have hx1 : f P * f Pi = 1 := by rw [← map_mul, hPPi, map_one]
  have hxr : f P ^ r = 1 := n1_pow_eq_one hΦ
  have hur : f Pi ^ r = 1 := by
    have : (f P * f Pi) ^ r = 1 := by rw [hx1, one_pow]
    rwa [mul_pow, hxr, one_mul] at this
  have hrh : (r - 1) / 2 < h := by
    have : r ≤ h := Nat.le_mul_of_pos_left r (pow_pos two_pos a)
    omega
  have hA : n1_W r (f P) (f TT) = 0 := by
    rw [← n77_o9_W_eq_n1W hr hrh hxr, ← n77_o9_W_map, hWS, map_zero]
  have hA' : n1_W r (f Pi) (f Ti) = 0 := by
    rw [← n77_o9_W_eq_n1W hr hrh hur, ← n77_o9_W_map, hWS', map_zero]
  have hB : n1_B r (f Pi) (f TT) = 0 := by
    rw [n1_B_eq r (v := f Ti) (by rw [← map_mul, hTTi, map_one]), hA', mul_zero]
  -- `R_r(f p) = 0`
  have hR0 : (zf_Rgen r).eval₂ (Int.castRingHom D) (f P) = 0 := by
    rcases Nat.eq_zero_or_pos ((r - 1) / 2) with hd0 | hd0
    · exfalso
      have h1 : n1_W r (f P) (f TT) = 1 := by simp [n1_W, hd0, n1_c]
      exact one_ne_zero (h1.symm.trans hA)
    · have hinv : f P ^ (r - 1) = f Pi := (n77_o9_inv_pow hr0 hxr hx1).symm
      exact n77_pp_bezout hd0 _ _ hA (hinv ▸ hB)
  -- `R_r(x₀)` is a unit of `𝔽₂[x₀]`: `R_r(x₀)^{N−1} = 1` with `N = 2^{φ(r)}`
  set N := 2 ^ Nat.totient r with hNdef
  have hN2 : 2 ≤ N := by
    have : 1 ≤ Nat.totient r := Nat.totient_pos.2 hr0
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ N := Nat.pow_le_pow_right (by norm_num) this
  have hNmod : N % r = 1 % r :=
    Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (fun h2 ↦ by obtain ⟨k, hk⟩ := hr; omega))
  have hxN : x0 ^ N = x0 := by
    rw [pow_eq_pow_mod N hx0.pow_eq_one, hNmod, ← pow_eq_pow_mod 1 hx0.pow_eq_one, pow_one]
  set y := (zf_Rgen r).eval₂ (Int.castRingHom (n77_pp_Fb 2)) x0 with hy
  have hy0 : y ≠ 0 := by rw [hy, ← eval_map]; exact hne
  have hyN : y ^ N = y := by
    rw [hy, ← QSeries.Cyclotomic.eval₂_int_pow_prime_pow 2 (Nat.totient r), ← hNdef, hxN]
  have hyN1 : y ^ (N - 1) = 1 := by
    have : y * y ^ (N - 1) = y * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hyN, mul_one]
    exact mul_left_cancel₀ hy0 this
  have hq := hf (zf_Rgen r ^ (N - 1) - 1) (by
    rw [eval₂_sub, eval₂_pow, eval₂_one, ← hy, hyN1, sub_self])
  rw [eval₂_sub, eval₂_pow, eval₂_one, hR0, zero_pow (by omega), zero_sub, neg_eq_zero] at hq
  exact one_ne_zero hq

/-- `R_r ∉ 𝔓` for a prime `𝔓 ⊂ ℤ̄` above `ℓ` gives condition (b) of v272 (a prime of `ℤ[ρ]`). -/
lemma n77_o9_condB_of_P {r ℓ : ℕ} (hr : 0 < r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r)
    {𝔓 : Ideal (integralClosure ℤ ℂ)} [𝔓.IsPrime] (hℓP : zf_inP 𝔓 ℓ)
    (hR : ¬ zf_inP 𝔓 (aeval ρ (zf_Rgen r))) : n77_pp_CondB r ℓ ρ := by
  have hle : Algebra.adjoin ℤ ({ρ} : Set ℂ) ≤ integralClosure ℤ ℂ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (hρ.isIntegral hr))
  let ι : Algebra.adjoin ℤ ({ρ} : Set ℂ) →+* integralClosure ℤ ℂ :=
    (Subalgebra.inclusion hle).toRingHom
  refine ⟨𝔓.comap ι, Ideal.comap_isPrime _ _, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_natCast]
    obtain ⟨hi, hm⟩ := hℓP
    convert hm
  · rw [Ideal.mem_comap]
    intro hm
    apply hR
    have hcoe : ((ι (n77_pp_Rel r ρ)) : ℂ) = aeval ρ (zf_Rgen r) := by
      rw [← n77_pp_Rel_coe]; rfl
    refine ⟨hcoe ▸ (ι (n77_pp_Rel r ρ)).2, ?_⟩
    convert hm using 1
    exact Subtype.ext hcoe.symm

/-- **v278 Theorem 312 (2)**: `h = 2^a r` (`a ≥ 1`, `r` odd) with `2 ∤ N_r`, or more weakly
`R_r ∉ 𝔓` for some prime ideal `𝔓 ⊂ ℤ̄` above `2`. -/
theorem n77_o9_t312_two {a r : ℕ} (ha : 0 < a) (hr : Odd r)
    (hN : ¬ (2 : ℤ) ∣ zf_N r ∨ ∃ ρ : ℂ, IsPrimitiveRoot ρ r ∧
      ∃ 𝔓 : Ideal (integralClosure ℤ ℂ), 𝔓.IsPrime ∧ zf_inP 𝔓 2 ∧
        ¬ zf_inP 𝔓 (aeval ρ (zf_Rgen r)))
    {p : ℂ} (hp : IsPrimitiveRoot p (2 * (2 ^ a * r))) {T : ℂ} (hTn : ‖T‖ = 1) :
    n77_o9_W (2 ^ a * r) p T ≠ 0 := by
  have hr0 := hr.pos
  have h2r : ¬ 2 ∣ r := fun h2 ↦ by obtain ⟨k, hk⟩ := hr; omega
  have hρ := Complex.isPrimitiveRoot_exp r hr0.ne'
  refine n77_o9_t312_hub ha hr ?_ hp hTn
  rcases hN with hN | ⟨ρ, hρ', 𝔓, h𝔓, h2P, hR⟩
  · refine (n77_pp_a_iff_hub hr0 h2r hρ).1 ?_
    exact (n77_pp_norm_test hr0 hρ).2.2 (by exact_mod_cast hN)
  · refine (n77_pp_a_iff_hub hr0 h2r hρ').1 ?_
    exact n77_pp_b_not_dvd (n77_o9_condB_of_P hr0 hρ' (by exact_mod_cast h2P) hR)

/-! ### (3): reduction at an odd prime `ℓ ≥ 5` -/

/-- The core of Theorem 312 (3): `h = ℓ^a r` (`a ≥ 1`, `ℓ ≥ 5` prime, `ℓ ∤ r`), and in every
commutative ring of characteristic `ℓ`, no root `y` of `Φ_{2r}` admits a common zero of
`Ã_r(·; y)` and `B̃_r(·; y^{2r−1})` (`r ≥ 2`) or of `Ã_r(·; y)` and `T^r + 2`. -/
theorem n77_o9_t312_core {ℓ a r : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ha : 0 < a) (hr : 0 < r)
    (hlr : ¬ ℓ ∣ r)
    (HR : 2 ≤ r → ∀ (D : Type) [CommRing D] [CharP D ℓ] (y t : D),
      (cyclotomic (2 * r) ℤ).eval₂ (Int.castRingHom D) y = 0 → n77_o9_W r y t = 0 →
        n1_B (2 * r - 1) (y ^ (2 * r - 1)) t = 0 → False)
    (HM : ∀ (D : Type) [CommRing D] [CharP D ℓ] (y t : D),
      (cyclotomic (2 * r) ℤ).eval₂ (Int.castRingHom D) y = 0 → n77_o9_W r y t = 0 →
        t ^ r + 2 = 0 → False) {p : ℂ}
    (hp : IsPrimitiveRoot p (2 * (ℓ ^ a * r))) {T : ℂ} (hTn : ‖T‖ = 1) :
    n77_o9_W (ℓ ^ a * r) p T ≠ 0 := by
  intro hT
  set S := integralClosure ℤ ℂ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set h := ℓ ^ a * r with hhdef
  set L := ℓ ^ a with hLdef
  have hL : 5 ≤ L := by
    calc 5 ≤ ℓ := hℓ5
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ L := Nat.pow_le_pow_right hℓ.pos ha
  have hh : 2 ≤ h := by
    calc 2 ≤ L := by omega
      _ ≤ h := Nat.le_mul_of_pos_right _ hr
  obtain ⟨hT0, hTi, hTi', hT'⟩ := n77_o9_circle hh hp hTn hT
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hl2r : ¬ ℓ ∣ 2 * r := by
    intro hd
    rcases (Nat.Prime.dvd_mul hℓ).1 hd with h2 | h2
    · have := Nat.le_of_dvd two_pos h2; omega
    · exact hlr h2
  obtain ⟨x0, hx0⟩ := n77_o9_exists_prim ℓ (by omega : 0 < 2 * r) hl2r
  have hp' : IsPrimitiveRoot p (2 * r * ℓ ^ a) := by
    rw [show 2 * r * ℓ ^ a = 2 * h by rw [hhdef]; ring]; exact hp
  obtain ⟨D, _, _, f, hℓD, hf⟩ :=
    QSeries.Cyclotomic.exists_reduction_of_primitiveRoot hℓ (by omega) hp' hpi hx0
      (CharP.cast_eq_zero _ ℓ)
  have : CharP D ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 hℓD
  let P : S := ⟨p, hpi⟩
  let Pi : S := ⟨p⁻¹, hpi'⟩
  let TT : S := ⟨T, hTi⟩
  let Ti : S := ⟨T⁻¹, hTi'⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hPPi : P * Pi = 1 := hval (by simp [P, Pi, mul_inv_cancel₀ hp0])
  have hTTi : TT * Ti = 1 := hval (by simp [TT, Ti, mul_inv_cancel₀ hT0])
  have hWS : n77_o9_W h P TT = 0 := hval (by
    rw [show S.val (n77_o9_W h P TT) = n77_o9_W h p T from
      n77_o9_W_map S.val.toRingHom h P TT]; exact hT)
  have hWS' : n77_o9_W h Pi Ti = 0 := hval (by
    rw [show S.val (n77_o9_W h Pi Ti) = n77_o9_W h p⁻¹ T⁻¹ from
      n77_o9_W_map S.val.toRingHom h Pi Ti]; exact hT')
  set y := f P
  set y' := f Pi
  set t := f TT
  set t' := f Ti
  have hyy : y * y' = 1 := by rw [← map_mul, hPPi, map_one]
  have htt : t * t' = 1 := by rw [← map_mul, hTTi, map_one]
  have hm : 0 < 2 * r := by omega
  have hΦ : (cyclotomic (2 * r) ℤ).eval₂ (Int.castRingHom D) y = 0 :=
    n77_o9_transfer_cyc hm hx0 hf
  have hy2r : y ^ (2 * r) = 1 := n1_pow_eq_one hΦ
  have hy' : y' = y ^ (2 * r - 1) := n77_o9_inv_pow hm hy2r hyy
  have hf' : ∀ q : ℤ[X], q.eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0⁻¹ = 0 →
      q.eval₂ (Int.castRingHom D) y' = 0 := fun q hq ↦ by
    rw [hy']; exact n77_o9_transfer_inv hm hx0 hf q hq
  have hΦ' : (cyclotomic (2 * r) ℤ).eval₂ (Int.castRingHom D) y' = 0 :=
    n77_o9_transfer_cyc hm hx0.inv hf'
  -- the block identity in `D`
  have hW : n77_o9_W r y t * ∑ m ∈ range L, (-2 * t ^ r) ^ m = 0 := by
    rw [← n77_o9_W_blocks_gen (n77_o9_transfer_c hr hx0 hf) L t, ← n77_o9_W_map, hWS, map_zero]
  have hW' : n77_o9_W r y' t' * ∑ m ∈ range L, (-2 * t' ^ r) ^ m = 0 := by
    rw [← n77_o9_W_blocks_gen (n77_o9_transfer_c hr hx0.inv hf') L t', ← n77_o9_W_map, hWS',
      map_zero]
  have hodd : Odd L := (hℓ.eq_two_or_odd'.resolve_left (by omega)).pow
  have hsum : ∀ u : D, ∑ m ∈ range L, (-2 * u) ^ m = 0 → 1 + 2 * u = 0 := fun u hu ↦ by
    have := n77_o9_geom_char (R := D) (ℓ := ℓ) (a := a) hodd u
    rw [hu, zero_mul] at this
    exact pow_eq_zero_iff (by omega) |>.1 this.symm
  have hW1 : ∀ z u : D, r = 1 → n77_o9_W r z u ≠ 0 := fun z u hr1 ↦ by
    simp [n77_o9_W, hr1, n77_o9_c_zero]
  rcases mul_eq_zero.1 hW with hA | hA <;> rcases mul_eq_zero.1 hW' with hA' | hA'
  · -- (i) both amplitudes vanish
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · exact hW1 y t (by omega) hA
    refine HR hr2 D y t hΦ hA ?_
    rw [← hy', n1_B_eq (2 * r - 1) (v := t') htt, ← n77_o9_W_eq_n1 hr, hA', mul_zero]
  · -- (iii) `𝒲̃_{[r]}(t; y) = 0` and `t^r = −2`
    have h1 := hsum _ hA'
    refine HM D y t hΦ hA ?_
    have : t ^ r * (1 + 2 * t' ^ r) = t ^ r + 2 := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (t ^ r) 2, mul_assoc, ← mul_pow, htt, one_pow,
        mul_one]
    rw [← this, h1, mul_zero]
  · -- (iv) `t^r = −1/2` and `𝒲̃_{[r]}(t'; y') = 0`
    have h1 := hsum _ hA
    refine HM D y' t' hΦ' hA' ?_
    have : t' ^ r * (1 + 2 * t ^ r) = t' ^ r + 2 := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (t' ^ r) 2, mul_assoc, ← mul_pow,
        mul_comm t' t, htt, one_pow, mul_one]
    rw [← this, h1, mul_zero]
  · -- (ii) `t^r = t'^r = −1/2`: `3 = 0`
    have h1 := hsum _ hA
    have h2 := hsum _ hA'
    have e4 : t ^ r * t' ^ r = 1 := by rw [← mul_pow, htt, one_pow]
    have h3 : (3 : D) = 0 := by
      linear_combination (1 + 2 * t' ^ r) * h1 - h1 - h2 - 4 * e4
    have : ((3 : ℕ) : D) = 0 := by exact_mod_cast h3
    rw [CharP.cast_eq_zero_iff D ℓ] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega

/-- **v278 Theorem 312 (3)**: `h = ℓ^a r` (`a ≥ 1`, `ℓ ≥ 5` prime, `ℓ ∤ r`) with
`ℓ ∤ Ñ_r M̃_r`. -/
theorem n77_o9_t312_three {ℓ a r : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ha : 0 < a) (hr : 0 < r)
    (hlr : ¬ ℓ ∣ r) (hNM : ¬ (ℓ : ℤ) ∣ n77_o9_Nt r * n77_o9_Mt r) {p : ℂ}
    (hp : IsPrimitiveRoot p (2 * (ℓ ^ a * r))) {T : ℂ} (hTn : ‖T‖ = 1) :
    n77_o9_W (ℓ ^ a * r) p T ≠ 0 := by
  have hdeg : (cyclotomic (2 * r) ℤ).natDegree ≠ 0 := by
    rw [natDegree_cyclotomic]; exact (Nat.totient_pos.2 (by omega)).ne'
  refine n77_o9_t312_core hℓ hℓ5 ha hr hlr (fun hr2 D _ _ y t hz hA hB ↦ hNM ?_)
    (fun D _ _ y t hz hA hT ↦ hNM ?_) hp hTn
  · have := n77_o9_res_zero _ _ hdeg hz (n77_o9_bezout hr2 y t hA hB)
    rw [← n77_o9_Nt, CharP.intCast_eq_zero_iff D ℓ] at this
    exact this.mul_right _
  · have := n77_o9_res_zero _ _ hdeg hz (n77_o9_bezoutM hr y t hA hT)
    rw [← n77_o9_Mt, CharP.intCast_eq_zero_iff D ℓ] at this
    exact this.mul_left _

/-- **v278 Theorem 312.** Let `h ≥ 2`. Each of the following implies `𝒲̃_{[h]}(T; p₀) ≠ 0` for every
`|T| = 1` and every primitive `2h`-th root of unity `p₀`:
(1) a prime `q` and a primitive `2h`-th root `ρ_q ∈ 𝔽_q` with `gcd(Ã_h(T; ρ_q), B̃_h(T; ρ_q⁻¹)) = 1`
in `𝔽_q[T]`; (2) `h = 2^a r` (`a ≥ 1`, `r` odd) with `2 ∤ N_r`, or `R_r ∉ 𝔓` for some prime ideal
`𝔓 ∣ 2`; (3) `h = ℓ^a r` (`a ≥ 1`, `ℓ ≥ 5` prime, `ℓ ∤ r`) with `ℓ ∤ Ñ_r M̃_r`.

Scope: `𝒲̃_{[h]}` is `n77_o9_W h`; `Ã_h`, `B̃_h` are `zf_Apol (h − 1)`, `zf_Bpol (h − 1)`, and
"gcd `= 1`" is `IsCoprime` in `(ZMod q)[X]` (equivalent, `𝔽_q[T]` is a PID; `q ≡ 1 (mod 2h)`
follows from the existence of `ρ_q`); `N_r`, `R_r` are `zf_N r`, `zf_Rgen r` of v261 (`R_r ∉ 𝔓`
for `𝔓` a prime ideal of `ℤ̄` above `2`, with `ρ` any primitive `r`-th root of unity);
`Ñ_r`, `M̃_r` are `n77_o9_Nt r`, `n77_o9_Mt r` (`n77_o9_Nt_eq`, `n77_o9_Mt_eq`: the norms of the
text). The proof reduces modulo a prime above `q`, `2`, `ℓ` chosen through
`exists_reduction_of_primitiveRoot` (in place of the Galois argument of the text) and uses that a
common root kills a resultant instead of the leading-coefficient argument; (2) goes through the
criterion of v272 Theorem 303 (`n77_pp_Hub`). Lemma P381 enters through its proof (the block
multiplier and the factor `1 − p₀^r`), not through its statement.

[formalises: v278 Theorem 312] -/
theorem n77_o9_t312 {h : ℕ} (hh : 2 ≤ h) :
    ((∃ q : ℕ, q.Prime ∧ ∃ ρ : ZMod q, IsPrimitiveRoot ρ (2 * h) ∧
        IsCoprime (zf_Apol (h - 1) ρ) (zf_Bpol (h - 1) ρ⁻¹)) →
      ∀ p : ℂ, IsPrimitiveRoot p (2 * h) → ∀ T : ℂ, ‖T‖ = 1 → n77_o9_W h p T ≠ 0) ∧
    (∀ a r : ℕ, h = 2 ^ a * r → 0 < a → Odd r →
      (¬ (2 : ℤ) ∣ zf_N r ∨ ∃ ρ : ℂ, IsPrimitiveRoot ρ r ∧
        ∃ 𝔓 : Ideal (integralClosure ℤ ℂ), 𝔓.IsPrime ∧ zf_inP 𝔓 2 ∧
          ¬ zf_inP 𝔓 (aeval ρ (zf_Rgen r))) →
      ∀ p : ℂ, IsPrimitiveRoot p (2 * h) → ∀ T : ℂ, ‖T‖ = 1 → n77_o9_W h p T ≠ 0) ∧
    (∀ ℓ a r : ℕ, h = ℓ ^ a * r → 0 < a → ℓ.Prime → 5 ≤ ℓ → ¬ ℓ ∣ r →
      ¬ (ℓ : ℤ) ∣ n77_o9_Nt r * n77_o9_Mt r →
      ∀ p : ℂ, IsPrimitiveRoot p (2 * h) → ∀ T : ℂ, ‖T‖ = 1 → n77_o9_W h p T ≠ 0) := by
  refine ⟨fun ⟨q, hq, ρ, hρ, hc⟩ p hp T hT ↦ n77_o9_t312_one hh hq hρ hc hp hT,
    fun a r e ha hr hN p hp T hT ↦ ?_, fun ℓ a r e ha hℓ hℓ5 hlr hNM p hp T hT ↦ ?_⟩
  · subst e; exact n77_o9_t312_two ha hr hN hp hT
  · have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; omega
      · exact h0
    subst e; exact n77_o9_t312_three hℓ hℓ5 ha hr hlr hNM hp hT

end MockTheta.N77
