module

public import MockTheta.N77O9Alg
import Mathlib.Tactic

/-!
# v278 Lemma P381: the odd-`k` amplitude modulo a prime above `ℓ`

`ℤ̄ = integralClosure ℤ ℂ`, `𝔓` a prime ideal of `ℤ̄` containing the prime `ℓ`; `x ∈ 𝔓` for
`x ∈ ℂ` is `Z2.zf_inP 𝔓 x`. `Ã_h(T; p) = Σ_{n<h} c_n(p)Tⁿ` is `n77_o9_Apol h p`, the coefficient
polynomial of `𝒲̃_{[h]}(T; p)`; the even-`k` polynomial `𝒲_{[r]}(T; p_r)` of v260–v261
(`r` odd) is `Z2.zf_Apol ((r − 1)/2) p_r`, with `𝒲_{[1]} = 1`.

* `n77_o9_p381_one`: (1), `ℓ = 2`, `h = 2^a r`: `𝒲̃_{[h]}(T; p₀) ≡ 𝒲_{[r]}(T; p_r)`;
* `n77_o9_p381_two`: (2), `ℓ` odd, `h = ℓ^a r`:
  `𝒲̃_{[h]}(T; p₀) ≡ 𝒲̃_{[r]}(T; p_{2r})·(1 + 2T^r)^{ℓ^a − 1}`;
* `n77_o9_p381`: both, **Lemma P381**.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.Z2

variable {𝔓 : Ideal (integralClosure ℤ ℂ)} [𝔓.IsPrime]

omit [𝔓.IsPrime] in
/-- `c_n(p) ∈ 𝔓` when `1 − p^{2d+1} ∈ 𝔓` and `n > d` (the factor `j = d` of `(p; p²)_n`). -/
lemma n77_o9_c_mem {p : ℂ} (hp : IsIntegral ℤ p) {d n : ℕ} (hdn : d < n)
    (hP : zf_inP 𝔓 (1 - p ^ (2 * d + 1))) : zf_inP 𝔓 (zf_c p n) := by
  rw [zf_c]
  refine zf_inP_mul_left ((isIntegral_one.neg.pow _).mul (hp.pow _)) ?_
  refine zf_inP_prod_fin (range n) (fun i ↦ 1 - p * (p ^ 2) ^ i) (mem_range.2 hdn) ?_
    fun i _ ↦ isIntegral_one.sub (hp.mul ((hp.pow 2).pow i))
  convert hP using 2
  rw [← pow_mul, ← pow_succ']

lemma n77_o9_zf_Apol_coeff (d : ℕ) (p : ℂ) (n : ℕ) :
    (zf_Apol d p).coeff n = if n ≤ d then zf_c p n else 0 := by
  rw [zf_Apol, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff, zf_cR_eq]

lemma n77_o9_Apol_coeff_c (h : ℕ) (p : ℂ) (n : ℕ) :
    (n77_o9_Apol h p).coeff n = if n < h then zf_c p n else 0 := by
  rw [n77_o9_Apol_coeff]; rfl

/-- **v278 Lemma P381 (1)** (`ℓ = 2`). `h = 2^a r`, `a ≥ 1`, `r` odd, `p₀ = p_{2^{a+1}}p_r` with
`p_r` of order `r` and `p_{2^{a+1}}^{2^{a+1}} = 1`, `𝔓 ∋ 2`. Then coefficient by coefficient
`𝒲̃_{[h]}(T; p₀) ≡ 𝒲_{[r]}(T; p_r) (mod 𝔓)`. -/
theorem n77_o9_p381_one {a r : ℕ} (_ha : 0 < a) (hr : Odd r) {p0 p2 pr : ℂ}
    (hp2 : p2 ^ 2 ^ (a + 1) = 1) (hpr : IsPrimitiveRoot pr r) (hp : p0 = p2 * pr)
    (h2P : zf_inP 𝔓 2) (n : ℕ) :
    zf_inP 𝔓 ((n77_o9_Apol (2 ^ a * r) p0).coeff n - (zf_Apol ((r - 1) / 2) pr).coeff n) := by
  have hr0 := hr.pos
  have hpri := zf_root_int hr0 hpr.pow_eq_one
  have hp2i := zf_root_int (pow_pos two_pos _) hp2
  have hp0i : IsIntegral ℤ p0 := hp ▸ hp2i.mul hpri
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h2P' : zf_inP 𝔓 ((2 : ℕ) : ℂ) := by exact_mod_cast h2P
  have hcong : zf_inP 𝔓 (p0 - pr) := by
    have e : p0 - pr = -pr * (1 - p2) := by rw [hp]; ring
    rw [e]; exact zf_inP_mul_left hpri.neg (zf_C1 h2 h2P' (a + 1) hp2)
  set d := (r - 1) / 2 with hd
  have hrd : r = 2 * d + 1 := by obtain ⟨k, hk⟩ := hr; omega
  have hdh : d < 2 ^ a * r := by
    have : r ≤ 2 ^ a * r := Nat.le_mul_of_pos_left r (pow_pos two_pos a)
    omega
  rw [n77_o9_Apol_coeff_c, n77_o9_zf_Apol_coeff]
  by_cases hnd : n ≤ d
  · rw [ite_eq_left (by omega), ite_eq_left hnd]
    exact zf_c_congr hp0i hpri hcong n
  rw [ite_eq_right hnd, sub_zero]
  split_ifs with hnh
  · refine n77_o9_c_mem hp0i (by omega : d < n) ?_
    have e : p0 ^ (2 * d + 1) = p2 ^ r := by
      rw [← hrd, hp, mul_pow, hpr.pow_eq_one, mul_one]
    rw [e]
    exact zf_C1 h2 h2P' (a + 1) (by rw [← pow_mul, mul_comm, pow_mul, hp2, one_pow])
  · exact zf_inP_zero

/-- The integer polynomial `Σ_{m<L}(−2X^r)^m − (1 + 2X^r)^{L−1}`, `L = ℓ^a`: all its coefficients
are divisible by `ℓ` (`ℓ` odd). -/
lemma n77_o9_geom_dvd {ℓ a : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    (ℓ : ℤ) ∣ (∑ m ∈ range (ℓ ^ a), (-2 * X ^ r : ℤ[X]) ^ m -
      (1 + 2 * X ^ r) ^ (ℓ ^ a - 1)).coeff j := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  suffices hG : (∑ m ∈ range (ℓ ^ a), (-2 * X ^ r : ℤ[X]) ^ m -
      (1 + 2 * X ^ r) ^ (ℓ ^ a - 1)).map (Int.castRingHom (ZMod ℓ)) = 0 by
    have := congrArg (fun f ↦ f.coeff j) hG
    simpa only [Polynomial.coeff_map, coeff_zero, eq_intCast] using this
  have hodd : Odd (ℓ ^ a) := (hℓ.eq_two_or_odd'.resolve_left hℓ2).pow
  have hL : 1 ≤ ℓ ^ a := Nat.one_le_pow _ _ hℓ.pos
  set Y : (ZMod ℓ)[X] := X ^ r
  have hne : (1 + 2 * Y : (ZMod ℓ)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun f ↦ f.coeff 0) h0
    simp [Y, coeff_X_pow, show (0 : ℕ) ≠ r by omega] at this
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat, map_X]
  refine mul_right_cancel₀ hne ?_
  rw [zero_mul, sub_mul, n77_o9_geom_char hodd, ← pow_succ, Nat.sub_add_cancel hL, sub_self]

/-- **v278 Lemma P381 (2)** (`ℓ` odd). `h = ℓ^a r`, `p₀ = p_{ℓ^a}p_{2r}` with `p_{2r}` of order
`2r` and `p_{ℓ^a}^{ℓ^a} = 1`, `𝔓 ∋ ℓ`. Then coefficient by coefficient
`𝒲̃_{[h]}(T; p₀) ≡ 𝒲̃_{[r]}(T; p_{2r})·(1 + 2T^r)^{ℓ^a − 1} (mod 𝔓)`. -/
theorem n77_o9_p381_two {ℓ a r : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hr : 0 < r)
    {p0 pl p2r : ℂ} (hpl : pl ^ ℓ ^ a = 1) (hp2r : IsPrimitiveRoot p2r (2 * r))
    (hp : p0 = pl * p2r) (hℓP : zf_inP 𝔓 ℓ) (n : ℕ) :
    zf_inP 𝔓 ((n77_o9_Apol (ℓ ^ a * r) p0).coeff n -
      (n77_o9_Apol r p2r * (1 + 2 * X ^ r) ^ (ℓ ^ a - 1)).coeff n) := by
  set L := ℓ ^ a with hLdef
  have hp2ri := zf_root_int (by omega) hp2r.pow_eq_one
  have hpli := zf_root_int (pow_pos hℓ.pos a) hpl
  have hp0i : IsIntegral ℤ p0 := hp ▸ hpli.mul hp2ri
  have hcong : zf_inP 𝔓 (p0 - p2r) := by
    have e : p0 - p2r = -p2r * (1 - pl) := by rw [hp]; ring
    rw [e]; exact zf_inP_mul_left hp2ri.neg (zf_C1 hℓ hℓP a hpl)
  set G : ℤ[X] := ∑ m ∈ range L, (-2 * X ^ r : ℤ[X]) ^ m - (1 + 2 * X ^ r) ^ (L - 1) with hG
  have hGm : G.map (Int.castRingHom ℂ) =
      ∑ m ∈ range L, (-2 * X ^ r : ℂ[X]) ^ m - (1 + 2 * X ^ r) ^ (L - 1) := by
    simp only [hG, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat, map_X]
  have hmul := n77_o9_Apol_mul hr hp2r L
  have e : (n77_o9_Apol (L * r) p0).coeff n -
      (n77_o9_Apol r p2r * (1 + 2 * X ^ r) ^ (L - 1)).coeff n =
      ((n77_o9_Apol (L * r) p0).coeff n - (n77_o9_Apol (L * r) p2r).coeff n) +
        (n77_o9_Apol r p2r * G.map (Int.castRingHom ℂ)).coeff n := by
    rw [hGm, hmul, mul_sub, coeff_sub]; ring
  rw [e]
  refine zf_inP_add ?_ ?_
  · rw [n77_o9_Apol_coeff_c, n77_o9_Apol_coeff_c]
    split_ifs
    · exact zf_c_congr hp0i hp2ri hcong n
    · rw [sub_zero]; exact zf_inP_zero
  · rw [coeff_mul]
    refine zf_inP_sum _ fun x _ ↦ ?_
    obtain ⟨g, hg⟩ := n77_o9_geom_dvd (a := a) hℓ hℓ2 hr x.2
    rw [Polynomial.coeff_map, hg, eq_intCast, Int.cast_mul, Int.cast_natCast,
      show ∀ u v : ℂ, u * (ℓ * v) = u * v * ℓ from fun u v ↦ by ring]
    refine zf_inP_mul_left ?_ hℓP
    refine IsIntegral.mul ?_ isIntegral_algebraMap
    rw [n77_o9_Apol_coeff_c]
    split_ifs
    · exact zf_c_int hp2ri _
    · exact isIntegral_zero

/-- **v278 Lemma P381.** Let `h ≥ 2`, `p₀` a primitive `2h`-th root of unity, `ℓ` a prime divisor
of `h`, `h = ℓ^a r` with `ℓ ∤ r`, and `𝔓 ⊂ ℤ̄` a prime ideal containing `ℓ`.
(1) `ℓ = 2` (`r` odd), `p₀ = p_{2^{a+1}}p_r`: `𝒲̃_{[h]}(T; p₀) ≡ 𝒲_{[r]}(T; p_r)`;
(2) `ℓ ≥ 3`, `p₀ = p_{ℓ^a}p_{2r}`: `𝒲̃_{[h]}(T; p₀) ≡ 𝒲̃_{[r]}(T; p_{2r})(1 + 2T^r)^{ℓ^a−1}`;
both coefficient by coefficient modulo `𝔓`.

Scope: `Ã_h(T; p) = Σ_{n<h} c_n(p)Tⁿ` (`n77_o9_Apol`) and `𝒲_{[r]}(T; p_r)` (`Z2.zf_Apol`) as
polynomials in `T`; "`x ∈ 𝔓`" is `zf_inP 𝔓 x`. The hypotheses are weaker than the text's: `p₀`
need not be primitive, `p_{2^{a+1}}`, `p_{ℓ^a}` need only satisfy `p^{2^{a+1}} = 1`,
`p^{ℓ^a} = 1`, and `h ≥ 2` is not used. Proof as in the text; the cancellation of `1 + 2T^r` in
`𝔽_ℓ[T]` is `n77_o9_geom_dvd`.

[formalises: v278 Lemma P381] -/
theorem n77_o9_p381 :
    (∀ {a r : ℕ}, 0 < a → Odd r → ∀ {p0 p2 pr : ℂ}, p2 ^ 2 ^ (a + 1) = 1 →
      IsPrimitiveRoot pr r → p0 = p2 * pr → zf_inP 𝔓 2 → ∀ n,
      zf_inP 𝔓 ((n77_o9_Apol (2 ^ a * r) p0).coeff n - (zf_Apol ((r - 1) / 2) pr).coeff n)) ∧
    (∀ {ℓ a r : ℕ}, ℓ.Prime → ℓ ≠ 2 → 0 < r → ∀ {p0 pl p2r : ℂ}, pl ^ ℓ ^ a = 1 →
      IsPrimitiveRoot p2r (2 * r) → p0 = pl * p2r → zf_inP 𝔓 ℓ → ∀ n,
      zf_inP 𝔓 ((n77_o9_Apol (ℓ ^ a * r) p0).coeff n -
        (n77_o9_Apol r p2r * (1 + 2 * X ^ r) ^ (ℓ ^ a - 1)).coeff n)) :=
  ⟨fun ha hr _ _ _ hp2 hpr hp h2P n ↦ n77_o9_p381_one ha hr hp2 hpr hp h2P n,
    fun hℓ hℓ2 hr _ _ _ hpl hp2r hp hℓP n ↦ n77_o9_p381_two hℓ hℓ2 hr hpl hp2r hp hℓP n⟩

end MockTheta.N77
