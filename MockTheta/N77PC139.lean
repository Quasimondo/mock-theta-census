module

public import MockTheta.N77PT304Z
public import MockTheta.N17Cor125
public import MockTheta.N17Sound
public import MockTheta.N77PC139A
public import MockTheta.N77PC139B
import Mathlib.Tactic

/-!
# v272 Corollary 139 (b): every odd `h ≤ 9999` through its first prime; Corollary 139 whole

The order of v261 §3 (check 4): the primes `ℓ ∣ h` are tried in the order of increasing cofactor
`r = h/ℓ^a` (`ℓ^a ∥ h`). For every odd `h` with `3 ≤ h ≤ 9999` the first pair `(r, ℓ)` satisfies
condition (c) of Theorem 303 (`n77_pp_CondC`):

* `r = 1`: trivially;
* `3 ≤ r ≤ 99`: Theorem 304 (`n77_pp_condC_of`);
* `r > 99`: a certificate `N17.N17Cert` for `(r, ℓ)`, from the lists of `N17Cor125` or from
  `N77PC139A`, `N77PC139B` (96 new ones); `n77_pp_condC_of_chk` turns the check of a certificate
  into condition (c).

The first pair is found in the kernel: `n77_pp_fact` factors `h` by trial division,
`n77_pp_best` picks the largest prime power, and `n77_pp_okB` checks the factorisation (product,
primality, exact exponents) and, for `r > 99`, that `(r, ℓ)` is one of the 385 pairs of
`n77_pp_firstCerts`; the minimality of `r` among all `h = r'ℓ'^{a'}`
with `ℓ' ∤ r'` is then proved (`n77_pp_first_min`).
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.N77

open MockTheta.Z2 MockTheta.N1 MockTheta.N17 QSeries.Kron

/-! ### Condition (c) from a certificate -/

/-- The check of `n17_core` gives condition (c) of Theorem 303 at `(r, ℓ)`: a root `x₀ ∈ \bar 𝔽_ℓ`
of the factor `g` of `Φ_r` is a primitive `r`-th root of unity, and `A_r`, `B_r` formed with `x₀`
are coprime (`αA_r + βB_r = 1` at every `t`). -/
theorem n77_pp_condC_core {r l f K k d G Mn mu s nt mq mH : ℕ} {U V : List ℕ}
    {inv : List (ℕ × List ℕ)} (hcond : n17_Cond r l f K k d G) (hl : l.Prime) (hd : d = (r - 1) / 2)
    (hmain : n17_main ⟨l, G, Mn, mu, s, mask K k f, mask K (K - k - 1) nt, mq, f * K,
      (f - 1) * K, mH⟩ K k f r d U V inv = true) :
    @n77_pp_CondC r l ⟨hl⟩ := by
  obtain ⟨hodd, hr3, hf, hk, hl2, hK, hbd, hGm, hGtop⟩ := hcond
  set c : N17Ctx := ⟨l, G, Mn, mu, s, mask K k f, mask K (K - k - 1) nt, mq, f * K,
    (f - 1) * K, mH⟩ with hc
  have hK0 : 0 < K := by omega
  have hkK : k ≤ K := by omega
  have hB2 := two_le_pow hK0
  obtain ⟨hGd, hGl⟩ := mask_spec hK0 hkK hGm
  have H : N17Hyp c K k f nt :=
    { hf := hf, hk := hk, hl1 := hl.pos, hl := hl2, hK := hK
      hbd := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hbd
      hmF := rfl, hmw := rfl, hG := hGl, hGd := hGd }
  have hbd2 : (4 * d * f + f + 1) * 4 ^ k < 2 ^ K :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hbd
  have hr : r = 2 * d + 1 := by omega
  have hd1 : 1 ≤ d := by omega
  set g : ℤ[X] := (up (2 ^ K) G).map (Nat.castRingHom ℤ) with hg
  have hgev : ∀ {R : Type} [CommRing R] (x t : R),
      g.eval₂ (Int.castRingHom R) x = n17_sg K f x t G := fun {R} _ x t ↦ by
    rw [hg, eval₂_map, n17_sg, sig_eq_eval₂ x t (fun i hi ↦ by
      rw [up_coeff hB2]; exact digit_eq_zero (by positivity) hGl (by omega))]
    congr 1
    exact RingHom.ext fun n ↦ by simp
  have : Fact l.Prime := ⟨hl⟩
  set gl : (ZMod l)[X] := g.map (Int.castRingHom (ZMod l)) with hgl
  have hco : gl.coeff f = 1 := by
    rw [hgl, hg, coeff_map, coeff_map, up_coeff hB2, hGtop, Nat.mod_eq_of_lt (by omega)]
    simp
  have hdeg : gl.degree ≠ 0 := by
    intro h0
    have h1 := le_degree_of_ne_zero (show gl.coeff f ≠ 0 by rw [hco]; exact one_ne_zero)
    rw [h0] at h1
    have : f ≤ 0 := by exact_mod_cast h1
    omega
  set Fb := n77_pp_Fb l
  obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root (gl.map (algebraMap (ZMod l) Fb))
    (by rw [degree_map]; exact hdeg)
  have hl0 : ((l : ℕ) : Fb) = 0 := by
    rw [← map_natCast (algebraMap (ZMod l) Fb), ZMod.natCast_self, map_zero]
  have hg0 : g.eval₂ (Int.castRingHom Fb) x0 = 0 := by
    have h1 : (gl.map (algebraMap (ZMod l) Fb)).eval x0 = 0 := hx0
    rwa [hgl, Polynomial.map_map, eval_map, RingHom.ext_int ((algebraMap (ZMod l) Fb).comp
      (Int.castRingHom (ZMod l))) (Int.castRingHom Fb)] at h1
  have key := fun t : Fb ↦ n17_main_sound H hr hd1 hbd2 hmain x0 t hl0
    (by rw [← hgev x0 t]; exact hg0)
  obtain ⟨u0, -, hxr, hunits, -⟩ := key 0
  have ho : orderOf x0 = r := orderOf_eq_of_pow_and_pow_div_prime hxr
    fun q hq hqr hcontra ↦ by
      obtain ⟨w, hw⟩ := hunits q hq hqr
      rw [hcontra, sub_self, zero_mul] at hw
      exact zero_ne_one hw
  refine ⟨x0, ho ▸ IsPrimitiveRoot.orderOf x0, ?_⟩
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed Fb Fb]
  intro t
  obtain ⟨u1, hu1, -, -, α, β, hαβ⟩ := key t
  have hinv : x0⁻¹ = u1 := inv_eq_of_mul_eq_one_right hu1
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  rw [hinv, ← hd, show d = (r - 1) / 2 from hd, n77_pp_Apol_eval, n77_pp_Bpol_eval] at hcon
  rw [hcon.1, hcon.2, mul_zero, mul_zero, add_zero] at hαβ
  exact zero_ne_one hαβ

/-- **A certificate gives condition (c).** -/
theorem n77_pp_condC_of_chk {C : N17Cert} (h : n17_chk C = true) (hℓ : C.l.Prime) :
    @n77_pp_CondC C.r C.l ⟨hℓ⟩ := by
  simp only [n17_chk, n17_frc_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact n77_pp_condC_core h.1 hℓ rfl h.2

/-- Condition (c) for `r = 1`. -/
lemma n77_pp_condC_one (ℓ : ℕ) [Fact ℓ.Prime] : n77_pp_CondC 1 ℓ := by
  refine ⟨1, IsPrimitiveRoot.one, ?_⟩
  have : zf_Apol ((1 - 1) / 2) (1 : n77_pp_Fb ℓ) = 1 := by
    simp [zf_Apol, zf_cR]
  rw [this]
  exact isCoprime_one_left

/-! ### The first prime of `h` in the kernel -/

/-- `(e, m)` with `n = p^e m` (`p ∤ m` if the fuel suffices). -/
def n77_pp_strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fu + 1, n => if n % p = 0 then ((n77_pp_strip p fu (n / p)).1 + 1,
      (n77_pp_strip p fu (n / p)).2) else (0, n)

/-- Trial division from `p` on: the list of pairs `(prime, exponent)` (checked by `n77_pp_okB`). -/
def n77_pp_fact : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fu + 1, p, n =>
    if n ≤ 1 then [] else if n < p * p then [(n, 1)] else
      if n % p = 0 then
        (p, (n77_pp_strip p 14 n).1) :: n77_pp_fact fu (p + 1) (n77_pp_strip p 14 n).2
      else n77_pp_fact fu (p + 1) n

/-- The entry with the largest prime power (the first one among equals). -/
def n77_pp_best (F : List (ℕ × ℕ)) : ℕ × ℕ :=
  F.foldl (fun b q ↦ if b.1 ^ b.2 < q.1 ^ q.2 then q else b) (1, 0)

/-- The certificates for the 385 first pairs `(r, ℓ)` with `r > 99` (odd `h ≤ 9999`), in the
order of the keys `65536 r + ℓ`. -/
def n77_pp_firstCerts : List N17Cert :=
  [n17_c105_11, n17_c105_13, n17_c105_17, n17_c105_19, n17_c105_23, n17_c105_29, n17_c105_31,
  n17_c105_37, n17_c105_41, n17_c105_43, n17_c105_47, n17_c105_53, n17_c105_59, n17_c105_61,
  n17_c105_67, n17_c105_71, n17_c105_73, n17_c105_79, n17_c105_83, n17_c105_89, n17_c111_7,
  n77_pp_ck111_41, n17_c111_43, n17_c111_47, n17_c111_53, n17_c111_59, n77_pp_ck111_61,
  n77_pp_ck111_67, n77_pp_ck111_71, n17_c111_73, n17_c111_79, n17_c111_83, n77_pp_ck111_89,
  n17_c115_3, n17_c115_7, n17_c115_29, n17_c115_31, n77_pp_ck115_37, n17_c115_41, n17_c115_43,
  n17_c115_47, n77_pp_ck115_53, n17_c115_59, n17_c115_61, n17_c115_67, n17_c115_71, n17_c115_73,
  n17_c115_79, n17_c115_83, n17_c117_5, n17_c117_7, n17_c117_17, n17_c117_19, n17_c117_23,
  n17_c117_29, n17_c117_31, n17_c117_37, n17_c117_41, n17_c117_43, n17_c117_47, n17_c117_53,
  n17_c117_59, n17_c117_61, n17_c117_67, n17_c117_71, n17_c117_73, n17_c117_79, n17_c117_83,
  n17_c119_3, n17_c119_5, n77_pp_ck119_19, n17_c119_23, n17_c119_29, n17_c119_31, n17_c119_37,
  n17_c119_41, n17_c119_43, n17_c119_47, n17_c119_53, n17_c119_59, n17_c119_61, n17_c119_67,
  n17_c119_71, n17_c119_73, n17_c119_79, n17_c119_83, n77_pp_ck123_7, n77_pp_ck123_43, n17_c123_47,
  n17_c123_53, n17_c123_59, n77_pp_ck123_61, n17_c123_67, n77_pp_ck123_71, n17_c123_73,
  n17_c123_79, n17_c129_7, n17_c129_47, n77_pp_ck129_53, n17_c129_59, n17_c129_61, n17_c129_67,
  n17_c129_71, n77_pp_ck129_73, n77_pp_ck133_3, n17_c133_5, n17_c133_23, n17_c133_29, n17_c133_31,
  n17_c133_37, n17_c133_41, n17_c133_43, n17_c133_47, n17_c133_53, n17_c133_59, n17_c133_61,
  n17_c133_67, n17_c133_71, n17_c133_73, n17_c135_7, n17_c135_29, n17_c135_31, n17_c135_37,
  n77_pp_ck135_41, n17_c135_43, n17_c135_47, n17_c135_53, n17_c135_59, n17_c135_61, n17_c135_67,
  n17_c135_71, n17_c135_73, n17_c141_7, n77_pp_ck141_53, n17_c141_59, n77_pp_ck141_61, n17_c141_67,
  n17_c143_3, n17_c143_5, n17_c143_7, n77_pp_ck143_17, n77_pp_ck143_19, n17_c143_23, n17_c143_29,
  n17_c143_31, n77_pp_ck143_37, n17_c143_41, n17_c143_43, n17_c143_47, n17_c143_53, n17_c143_59,
  n17_c143_61, n17_c143_67, n77_pp_ck145_7, n77_pp_ck145_31, n77_pp_ck145_37, n17_c145_41,
  n17_c145_43, n17_c145_47, n17_c145_53, n17_c145_59, n77_pp_ck145_61, n77_pp_ck145_67,
  n77_pp_ck147_53, n77_pp_ck147_59, n17_c147_61, n17_c147_67, n77_pp_ck153_5, n17_c153_7,
  n17_c153_19, n77_pp_ck153_23, n77_pp_ck153_29, n17_c153_31, n17_c153_37, n17_c153_41,
  n17_c153_43, n17_c153_47, n17_c153_53, n17_c153_59, n17_c153_61, n77_pp_ck155_7, n77_pp_ck155_37,
  n77_pp_ck155_41, n77_pp_ck155_43, n17_c155_47, n17_c155_53, n17_c155_59, n17_c155_61,
  n17_c159_59, n77_pp_ck159_61, n77_pp_ck161_3, n77_pp_ck161_5, n17_c161_29, n77_pp_ck161_31,
  n77_pp_ck161_37, n17_c161_41, n17_c161_43, n17_c161_47, n77_pp_ck161_53, n17_c161_59,
  n17_c161_61, n17_c165_7, n77_pp_ck165_13, n17_c165_17, n17_c165_19, n17_c165_23, n17_c165_29,
  n17_c165_31, n17_c165_37, n17_c165_41, n17_c165_43, n17_c165_47, n17_c165_53, n17_c165_59,
  n77_pp_ck171_5, n17_c171_7, n17_c171_23, n17_c171_29, n17_c171_31, n17_c171_37, n17_c171_41,
  n17_c171_43, n17_c171_47, n17_c171_53, n77_pp_ck175_3, n17_c175_29, n77_pp_ck175_31,
  n77_pp_ck175_37, n17_c175_41, n17_c175_43, n17_c175_47, n17_c175_53, n17_c185_7, n17_c185_41,
  n17_c185_43, n17_c185_47, n17_c185_53, n77_pp_ck187_3, n77_pp_ck187_5, n17_c187_7, n17_c187_19,
  n17_c187_23, n77_pp_ck187_29, n77_pp_ck187_31, n17_c187_37, n17_c187_41, n17_c187_43,
  n17_c187_47, n17_c187_53, n17_c189_29, n17_c189_31, n17_c189_37, n17_c189_41, n17_c189_43,
  n17_c189_47, n17_c195_7, n77_pp_ck195_17, n17_c195_19, n17_c195_23, n17_c195_29, n17_c195_31,
  n17_c195_37, n17_c195_41, n17_c195_43, n17_c195_47, n77_pp_ck203_31, n77_pp_ck203_37,
  n17_c203_41, n17_c203_43, n77_pp_ck203_47, n77_pp_ck205_43, n17_c205_47, n77_pp_ck207_5,
  n77_pp_ck207_29, n17_c207_31, n77_pp_ck207_37, n77_pp_ck207_41, n17_c207_43, n17_c207_47,
  n77_pp_ck209_3, n77_pp_ck209_5, n17_c209_23, n17_c209_29, n17_c209_31, n17_c209_37,
  n77_pp_ck209_41, n17_c209_43, n17_c209_47, n17_c217_37, n17_c217_41, n17_c217_43, n77_pp_ck221_3,
  n17_c221_5, n77_pp_ck221_19, n17_c221_23, n77_pp_ck221_29, n17_c221_31, n17_c221_37, n17_c221_41,
  n17_c221_43, n17_c225_29, n77_pp_ck225_31, n17_c225_37, n17_c225_41, n17_c225_43, n17_c231_5,
  n17_c231_13, n17_c231_17, n77_pp_ck231_19, n17_c231_23, n17_c231_29, n17_c231_31, n17_c231_37,
  n17_c231_41, n17_c231_43, n77_pp_ck247_3, n17_c247_5, n17_c247_23, n17_c247_29, n17_c247_31,
  n17_c247_37, n77_pp_ck253_3, n77_pp_ck253_5, n77_pp_ck253_29, n77_pp_ck253_31, n77_pp_ck253_37,
  n17_c255_19, n17_c255_23, n77_pp_ck255_29, n17_c255_31, n17_c255_37, n77_pp_ck261_31,
  n77_pp_ck261_37, n17_c273_5, n77_pp_ck273_17, n17_c273_19, n17_c273_23, n17_c273_29, n17_c273_31,
  n17_c275_3, n17_c275_29, n17_c275_31, n77_pp_ck285_23, n17_c285_29, n17_c285_31, n17_c297_29,
  n77_pp_ck297_31, n77_pp_ck299_3, n17_c299_5, n17_c299_29, n77_pp_ck299_31, n17_c315_11,
  n17_c315_13, n17_c315_17, n17_c315_19, n17_c315_23, n17_c315_29, n17_c315_31, n77_pp_ck319_31,
  n77_pp_ck323_3, n77_pp_ck323_5, n77_pp_ck323_23, n77_pp_ck323_29, n77_pp_ck325_3, n17_c325_29,
  n17_c357_5, n77_pp_ck357_19, n17_c357_23, n77_pp_ck385_13, n17_c385_17, n77_pp_ck385_19,
  n17_c385_23, n77_pp_ck391_5, n17_c399_5, n17_c399_23, n77_pp_ck429_17, n77_pp_ck429_19,
  n17_c429_23, n77_pp_ck455_17, n17_c455_19, n77_pp_ck495_13, n17_c495_17, n17_c495_19,
  n17_c585_17, n77_pp_ck693_13]

set_option maxRecDepth 100000 in
theorem n77_pp_firstCerts_ok : n17_AllOk n77_pp_firstCerts :=
  n17_allOk_cons n17_c105_11_ok <| n17_allOk_cons n17_c105_13_ok <| n17_allOk_cons n17_c105_17_ok
  <| n17_allOk_cons n17_c105_19_ok <| n17_allOk_cons n17_c105_23_ok <| n17_allOk_cons
  n17_c105_29_ok <| n17_allOk_cons n17_c105_31_ok <| n17_allOk_cons n17_c105_37_ok <|
  n17_allOk_cons n17_c105_41_ok <| n17_allOk_cons n17_c105_43_ok <| n17_allOk_cons n17_c105_47_ok
  <| n17_allOk_cons n17_c105_53_ok <| n17_allOk_cons n17_c105_59_ok <| n17_allOk_cons
  n17_c105_61_ok <| n17_allOk_cons n17_c105_67_ok <| n17_allOk_cons n17_c105_71_ok <|
  n17_allOk_cons n17_c105_73_ok <| n17_allOk_cons n17_c105_79_ok <| n17_allOk_cons n17_c105_83_ok
  <| n17_allOk_cons n17_c105_89_ok <| n17_allOk_cons n17_c111_7_ok <| n17_allOk_cons
  n77_pp_ck111_41_ok <| n17_allOk_cons n17_c111_43_ok <| n17_allOk_cons n17_c111_47_ok <|
  n17_allOk_cons n17_c111_53_ok <| n17_allOk_cons n17_c111_59_ok <| n17_allOk_cons
  n77_pp_ck111_61_ok <| n17_allOk_cons n77_pp_ck111_67_ok <| n17_allOk_cons n77_pp_ck111_71_ok <|
  n17_allOk_cons n17_c111_73_ok <| n17_allOk_cons n17_c111_79_ok <| n17_allOk_cons n17_c111_83_ok
  <| n17_allOk_cons n77_pp_ck111_89_ok <| n17_allOk_cons n17_c115_3_ok <| n17_allOk_cons
  n17_c115_7_ok <| n17_allOk_cons n17_c115_29_ok <| n17_allOk_cons n17_c115_31_ok <| n17_allOk_cons
  n77_pp_ck115_37_ok <| n17_allOk_cons n17_c115_41_ok <| n17_allOk_cons n17_c115_43_ok <|
  n17_allOk_cons n17_c115_47_ok <| n17_allOk_cons n77_pp_ck115_53_ok <| n17_allOk_cons
  n17_c115_59_ok <| n17_allOk_cons n17_c115_61_ok <| n17_allOk_cons n17_c115_67_ok <|
  n17_allOk_cons n17_c115_71_ok <| n17_allOk_cons n17_c115_73_ok <| n17_allOk_cons n17_c115_79_ok
  <| n17_allOk_cons n17_c115_83_ok <| n17_allOk_cons n17_c117_5_ok <| n17_allOk_cons n17_c117_7_ok
  <| n17_allOk_cons n17_c117_17_ok <| n17_allOk_cons n17_c117_19_ok <| n17_allOk_cons
  n17_c117_23_ok <| n17_allOk_cons n17_c117_29_ok <| n17_allOk_cons n17_c117_31_ok <|
  n17_allOk_cons n17_c117_37_ok <| n17_allOk_cons n17_c117_41_ok <| n17_allOk_cons n17_c117_43_ok
  <| n17_allOk_cons n17_c117_47_ok <| n17_allOk_cons n17_c117_53_ok <| n17_allOk_cons
  n17_c117_59_ok <| n17_allOk_cons n17_c117_61_ok <| n17_allOk_cons n17_c117_67_ok <|
  n17_allOk_cons n17_c117_71_ok <| n17_allOk_cons n17_c117_73_ok <| n17_allOk_cons n17_c117_79_ok
  <| n17_allOk_cons n17_c117_83_ok <| n17_allOk_cons n17_c119_3_ok <| n17_allOk_cons n17_c119_5_ok
  <| n17_allOk_cons n77_pp_ck119_19_ok <| n17_allOk_cons n17_c119_23_ok <| n17_allOk_cons
  n17_c119_29_ok <| n17_allOk_cons n17_c119_31_ok <| n17_allOk_cons n17_c119_37_ok <|
  n17_allOk_cons n17_c119_41_ok <| n17_allOk_cons n17_c119_43_ok <| n17_allOk_cons n17_c119_47_ok
  <| n17_allOk_cons n17_c119_53_ok <| n17_allOk_cons n17_c119_59_ok <| n17_allOk_cons
  n17_c119_61_ok <| n17_allOk_cons n17_c119_67_ok <| n17_allOk_cons n17_c119_71_ok <|
  n17_allOk_cons n17_c119_73_ok <| n17_allOk_cons n17_c119_79_ok <| n17_allOk_cons n17_c119_83_ok
  <| n17_allOk_cons n77_pp_ck123_7_ok <| n17_allOk_cons n77_pp_ck123_43_ok <| n17_allOk_cons
  n17_c123_47_ok <| n17_allOk_cons n17_c123_53_ok <| n17_allOk_cons n17_c123_59_ok <|
  n17_allOk_cons n77_pp_ck123_61_ok <| n17_allOk_cons n17_c123_67_ok <| n17_allOk_cons
  n77_pp_ck123_71_ok <| n17_allOk_cons n17_c123_73_ok <| n17_allOk_cons n17_c123_79_ok <|
  n17_allOk_cons n17_c129_7_ok <| n17_allOk_cons n17_c129_47_ok <| n17_allOk_cons
  n77_pp_ck129_53_ok <| n17_allOk_cons n17_c129_59_ok <| n17_allOk_cons n17_c129_61_ok <|
  n17_allOk_cons n17_c129_67_ok <| n17_allOk_cons n17_c129_71_ok <| n17_allOk_cons
  n77_pp_ck129_73_ok <| n17_allOk_cons n77_pp_ck133_3_ok <| n17_allOk_cons n17_c133_5_ok <|
  n17_allOk_cons n17_c133_23_ok <| n17_allOk_cons n17_c133_29_ok <| n17_allOk_cons n17_c133_31_ok
  <| n17_allOk_cons n17_c133_37_ok <| n17_allOk_cons n17_c133_41_ok <| n17_allOk_cons
  n17_c133_43_ok <| n17_allOk_cons n17_c133_47_ok <| n17_allOk_cons n17_c133_53_ok <|
  n17_allOk_cons n17_c133_59_ok <| n17_allOk_cons n17_c133_61_ok <| n17_allOk_cons n17_c133_67_ok
  <| n17_allOk_cons n17_c133_71_ok <| n17_allOk_cons n17_c133_73_ok <| n17_allOk_cons n17_c135_7_ok
  <| n17_allOk_cons n17_c135_29_ok <| n17_allOk_cons n17_c135_31_ok <| n17_allOk_cons
  n17_c135_37_ok <| n17_allOk_cons n77_pp_ck135_41_ok <| n17_allOk_cons n17_c135_43_ok <|
  n17_allOk_cons n17_c135_47_ok <| n17_allOk_cons n17_c135_53_ok <| n17_allOk_cons n17_c135_59_ok
  <| n17_allOk_cons n17_c135_61_ok <| n17_allOk_cons n17_c135_67_ok <| n17_allOk_cons
  n17_c135_71_ok <| n17_allOk_cons n17_c135_73_ok <| n17_allOk_cons n17_c141_7_ok <| n17_allOk_cons
  n77_pp_ck141_53_ok <| n17_allOk_cons n17_c141_59_ok <| n17_allOk_cons n77_pp_ck141_61_ok <|
  n17_allOk_cons n17_c141_67_ok <| n17_allOk_cons n17_c143_3_ok <| n17_allOk_cons n17_c143_5_ok <|
  n17_allOk_cons n17_c143_7_ok <| n17_allOk_cons n77_pp_ck143_17_ok <| n17_allOk_cons
  n77_pp_ck143_19_ok <| n17_allOk_cons n17_c143_23_ok <| n17_allOk_cons n17_c143_29_ok <|
  n17_allOk_cons n17_c143_31_ok <| n17_allOk_cons n77_pp_ck143_37_ok <| n17_allOk_cons
  n17_c143_41_ok <| n17_allOk_cons n17_c143_43_ok <| n17_allOk_cons n17_c143_47_ok <|
  n17_allOk_cons n17_c143_53_ok <| n17_allOk_cons n17_c143_59_ok <| n17_allOk_cons n17_c143_61_ok
  <| n17_allOk_cons n17_c143_67_ok <| n17_allOk_cons n77_pp_ck145_7_ok <| n17_allOk_cons
  n77_pp_ck145_31_ok <| n17_allOk_cons n77_pp_ck145_37_ok <| n17_allOk_cons n17_c145_41_ok <|
  n17_allOk_cons n17_c145_43_ok <| n17_allOk_cons n17_c145_47_ok <| n17_allOk_cons n17_c145_53_ok
  <| n17_allOk_cons n17_c145_59_ok <| n17_allOk_cons n77_pp_ck145_61_ok <| n17_allOk_cons
  n77_pp_ck145_67_ok <| n17_allOk_cons n77_pp_ck147_53_ok <| n17_allOk_cons n77_pp_ck147_59_ok <|
  n17_allOk_cons n17_c147_61_ok <| n17_allOk_cons n17_c147_67_ok <| n17_allOk_cons
  n77_pp_ck153_5_ok <| n17_allOk_cons n17_c153_7_ok <| n17_allOk_cons n17_c153_19_ok <|
  n17_allOk_cons n77_pp_ck153_23_ok <| n17_allOk_cons n77_pp_ck153_29_ok <| n17_allOk_cons
  n17_c153_31_ok <| n17_allOk_cons n17_c153_37_ok <| n17_allOk_cons n17_c153_41_ok <|
  n17_allOk_cons n17_c153_43_ok <| n17_allOk_cons n17_c153_47_ok <| n17_allOk_cons n17_c153_53_ok
  <| n17_allOk_cons n17_c153_59_ok <| n17_allOk_cons n17_c153_61_ok <| n17_allOk_cons
  n77_pp_ck155_7_ok <| n17_allOk_cons n77_pp_ck155_37_ok <| n17_allOk_cons n77_pp_ck155_41_ok <|
  n17_allOk_cons n77_pp_ck155_43_ok <| n17_allOk_cons n17_c155_47_ok <| n17_allOk_cons
  n17_c155_53_ok <| n17_allOk_cons n17_c155_59_ok <| n17_allOk_cons n17_c155_61_ok <|
  n17_allOk_cons n17_c159_59_ok <| n17_allOk_cons n77_pp_ck159_61_ok <| n17_allOk_cons
  n77_pp_ck161_3_ok <| n17_allOk_cons n77_pp_ck161_5_ok <| n17_allOk_cons n17_c161_29_ok <|
  n17_allOk_cons n77_pp_ck161_31_ok <| n17_allOk_cons n77_pp_ck161_37_ok <| n17_allOk_cons
  n17_c161_41_ok <| n17_allOk_cons n17_c161_43_ok <| n17_allOk_cons n17_c161_47_ok <|
  n17_allOk_cons n77_pp_ck161_53_ok <| n17_allOk_cons n17_c161_59_ok <| n17_allOk_cons
  n17_c161_61_ok <| n17_allOk_cons n17_c165_7_ok <| n17_allOk_cons n77_pp_ck165_13_ok <|
  n17_allOk_cons n17_c165_17_ok <| n17_allOk_cons n17_c165_19_ok <| n17_allOk_cons n17_c165_23_ok
  <| n17_allOk_cons n17_c165_29_ok <| n17_allOk_cons n17_c165_31_ok <| n17_allOk_cons
  n17_c165_37_ok <| n17_allOk_cons n17_c165_41_ok <| n17_allOk_cons n17_c165_43_ok <|
  n17_allOk_cons n17_c165_47_ok <| n17_allOk_cons n17_c165_53_ok <| n17_allOk_cons n17_c165_59_ok
  <| n17_allOk_cons n77_pp_ck171_5_ok <| n17_allOk_cons n17_c171_7_ok <| n17_allOk_cons
  n17_c171_23_ok <| n17_allOk_cons n17_c171_29_ok <| n17_allOk_cons n17_c171_31_ok <|
  n17_allOk_cons n17_c171_37_ok <| n17_allOk_cons n17_c171_41_ok <| n17_allOk_cons n17_c171_43_ok
  <| n17_allOk_cons n17_c171_47_ok <| n17_allOk_cons n17_c171_53_ok <| n17_allOk_cons
  n77_pp_ck175_3_ok <| n17_allOk_cons n17_c175_29_ok <| n17_allOk_cons n77_pp_ck175_31_ok <|
  n17_allOk_cons n77_pp_ck175_37_ok <| n17_allOk_cons n17_c175_41_ok <| n17_allOk_cons
  n17_c175_43_ok <| n17_allOk_cons n17_c175_47_ok <| n17_allOk_cons n17_c175_53_ok <|
  n17_allOk_cons n17_c185_7_ok <| n17_allOk_cons n17_c185_41_ok <| n17_allOk_cons n17_c185_43_ok <|
  n17_allOk_cons n17_c185_47_ok <| n17_allOk_cons n17_c185_53_ok <| n17_allOk_cons
  n77_pp_ck187_3_ok <| n17_allOk_cons n77_pp_ck187_5_ok <| n17_allOk_cons n17_c187_7_ok <|
  n17_allOk_cons n17_c187_19_ok <| n17_allOk_cons n17_c187_23_ok <| n17_allOk_cons
  n77_pp_ck187_29_ok <| n17_allOk_cons n77_pp_ck187_31_ok <| n17_allOk_cons n17_c187_37_ok <|
  n17_allOk_cons n17_c187_41_ok <| n17_allOk_cons n17_c187_43_ok <| n17_allOk_cons n17_c187_47_ok
  <| n17_allOk_cons n17_c187_53_ok <| n17_allOk_cons n17_c189_29_ok <| n17_allOk_cons
  n17_c189_31_ok <| n17_allOk_cons n17_c189_37_ok <| n17_allOk_cons n17_c189_41_ok <|
  n17_allOk_cons n17_c189_43_ok <| n17_allOk_cons n17_c189_47_ok <| n17_allOk_cons n17_c195_7_ok <|
  n17_allOk_cons n77_pp_ck195_17_ok <| n17_allOk_cons n17_c195_19_ok <| n17_allOk_cons
  n17_c195_23_ok <| n17_allOk_cons n17_c195_29_ok <| n17_allOk_cons n17_c195_31_ok <|
  n17_allOk_cons n17_c195_37_ok <| n17_allOk_cons n17_c195_41_ok <| n17_allOk_cons n17_c195_43_ok
  <| n17_allOk_cons n17_c195_47_ok <| n17_allOk_cons n77_pp_ck203_31_ok <| n17_allOk_cons
  n77_pp_ck203_37_ok <| n17_allOk_cons n17_c203_41_ok <| n17_allOk_cons n17_c203_43_ok <|
  n17_allOk_cons n77_pp_ck203_47_ok <| n17_allOk_cons n77_pp_ck205_43_ok <| n17_allOk_cons
  n17_c205_47_ok <| n17_allOk_cons n77_pp_ck207_5_ok <| n17_allOk_cons n77_pp_ck207_29_ok <|
  n17_allOk_cons n17_c207_31_ok <| n17_allOk_cons n77_pp_ck207_37_ok <| n17_allOk_cons
  n77_pp_ck207_41_ok <| n17_allOk_cons n17_c207_43_ok <| n17_allOk_cons n17_c207_47_ok <|
  n17_allOk_cons n77_pp_ck209_3_ok <| n17_allOk_cons n77_pp_ck209_5_ok <| n17_allOk_cons
  n17_c209_23_ok <| n17_allOk_cons n17_c209_29_ok <| n17_allOk_cons n17_c209_31_ok <|
  n17_allOk_cons n17_c209_37_ok <| n17_allOk_cons n77_pp_ck209_41_ok <| n17_allOk_cons
  n17_c209_43_ok <| n17_allOk_cons n17_c209_47_ok <| n17_allOk_cons n17_c217_37_ok <|
  n17_allOk_cons n17_c217_41_ok <| n17_allOk_cons n17_c217_43_ok <| n17_allOk_cons
  n77_pp_ck221_3_ok <| n17_allOk_cons n17_c221_5_ok <| n17_allOk_cons n77_pp_ck221_19_ok <|
  n17_allOk_cons n17_c221_23_ok <| n17_allOk_cons n77_pp_ck221_29_ok <| n17_allOk_cons
  n17_c221_31_ok <| n17_allOk_cons n17_c221_37_ok <| n17_allOk_cons n17_c221_41_ok <|
  n17_allOk_cons n17_c221_43_ok <| n17_allOk_cons n17_c225_29_ok <| n17_allOk_cons
  n77_pp_ck225_31_ok <| n17_allOk_cons n17_c225_37_ok <| n17_allOk_cons n17_c225_41_ok <|
  n17_allOk_cons n17_c225_43_ok <| n17_allOk_cons n17_c231_5_ok <| n17_allOk_cons n17_c231_13_ok <|
  n17_allOk_cons n17_c231_17_ok <| n17_allOk_cons n77_pp_ck231_19_ok <| n17_allOk_cons
  n17_c231_23_ok <| n17_allOk_cons n17_c231_29_ok <| n17_allOk_cons n17_c231_31_ok <|
  n17_allOk_cons n17_c231_37_ok <| n17_allOk_cons n17_c231_41_ok <| n17_allOk_cons n17_c231_43_ok
  <| n17_allOk_cons n77_pp_ck247_3_ok <| n17_allOk_cons n17_c247_5_ok <| n17_allOk_cons
  n17_c247_23_ok <| n17_allOk_cons n17_c247_29_ok <| n17_allOk_cons n17_c247_31_ok <|
  n17_allOk_cons n17_c247_37_ok <| n17_allOk_cons n77_pp_ck253_3_ok <| n17_allOk_cons
  n77_pp_ck253_5_ok <| n17_allOk_cons n77_pp_ck253_29_ok <| n17_allOk_cons n77_pp_ck253_31_ok <|
  n17_allOk_cons n77_pp_ck253_37_ok <| n17_allOk_cons n17_c255_19_ok <| n17_allOk_cons
  n17_c255_23_ok <| n17_allOk_cons n77_pp_ck255_29_ok <| n17_allOk_cons n17_c255_31_ok <|
  n17_allOk_cons n17_c255_37_ok <| n17_allOk_cons n77_pp_ck261_31_ok <| n17_allOk_cons
  n77_pp_ck261_37_ok <| n17_allOk_cons n17_c273_5_ok <| n17_allOk_cons n77_pp_ck273_17_ok <|
  n17_allOk_cons n17_c273_19_ok <| n17_allOk_cons n17_c273_23_ok <| n17_allOk_cons n17_c273_29_ok
  <| n17_allOk_cons n17_c273_31_ok <| n17_allOk_cons n17_c275_3_ok <| n17_allOk_cons n17_c275_29_ok
  <| n17_allOk_cons n17_c275_31_ok <| n17_allOk_cons n77_pp_ck285_23_ok <| n17_allOk_cons
  n17_c285_29_ok <| n17_allOk_cons n17_c285_31_ok <| n17_allOk_cons n17_c297_29_ok <|
  n17_allOk_cons n77_pp_ck297_31_ok <| n17_allOk_cons n77_pp_ck299_3_ok <| n17_allOk_cons
  n17_c299_5_ok <| n17_allOk_cons n17_c299_29_ok <| n17_allOk_cons n77_pp_ck299_31_ok <|
  n17_allOk_cons n17_c315_11_ok <| n17_allOk_cons n17_c315_13_ok <| n17_allOk_cons n17_c315_17_ok
  <| n17_allOk_cons n17_c315_19_ok <| n17_allOk_cons n17_c315_23_ok <| n17_allOk_cons
  n17_c315_29_ok <| n17_allOk_cons n17_c315_31_ok <| n17_allOk_cons n77_pp_ck319_31_ok <|
  n17_allOk_cons n77_pp_ck323_3_ok <| n17_allOk_cons n77_pp_ck323_5_ok <| n17_allOk_cons
  n77_pp_ck323_23_ok <| n17_allOk_cons n77_pp_ck323_29_ok <| n17_allOk_cons n77_pp_ck325_3_ok <|
  n17_allOk_cons n17_c325_29_ok <| n17_allOk_cons n17_c357_5_ok <| n17_allOk_cons
  n77_pp_ck357_19_ok <| n17_allOk_cons n17_c357_23_ok <| n17_allOk_cons n77_pp_ck385_13_ok <|
  n17_allOk_cons n17_c385_17_ok <| n17_allOk_cons n77_pp_ck385_19_ok <| n17_allOk_cons
  n17_c385_23_ok <| n17_allOk_cons n77_pp_ck391_5_ok <| n17_allOk_cons n17_c399_5_ok <|
  n17_allOk_cons n17_c399_23_ok <| n17_allOk_cons n77_pp_ck429_17_ok <| n17_allOk_cons
  n77_pp_ck429_19_ok <| n17_allOk_cons n17_c429_23_ok <| n17_allOk_cons n77_pp_ck455_17_ok <|
  n17_allOk_cons n17_c455_19_ok <| n17_allOk_cons n77_pp_ck495_13_ok <| n17_allOk_cons
  n17_c495_17_ok <| n17_allOk_cons n17_c495_19_ok <| n17_allOk_cons n17_c585_17_ok <|
  n17_allOk_cons n77_pp_ck693_13_ok <| n17_allOk_nil

/-- The keys `65536 r + ℓ` of the first pairs. -/
def n77_pp_firstKeys : List ℕ :=
  [6881291, 6881293, 6881297, 6881299, 6881303, 6881309, 6881311, 6881317, 6881321, 6881323,
  6881327, 6881333, 6881339, 6881341, 6881347, 6881351, 6881353, 6881359, 6881363, 6881369,
  7274503, 7274537, 7274539, 7274543, 7274549, 7274555, 7274557, 7274563, 7274567, 7274569,
  7274575, 7274579, 7274585, 7536643, 7536647, 7536669, 7536671, 7536677, 7536681, 7536683,
  7536687, 7536693, 7536699, 7536701, 7536707, 7536711, 7536713, 7536719, 7536723, 7667717,
  7667719, 7667729, 7667731, 7667735, 7667741, 7667743, 7667749, 7667753, 7667755, 7667759,
  7667765, 7667771, 7667773, 7667779, 7667783, 7667785, 7667791, 7667795, 7798787, 7798789,
  7798803, 7798807, 7798813, 7798815, 7798821, 7798825, 7798827, 7798831, 7798837, 7798843,
  7798845, 7798851, 7798855, 7798857, 7798863, 7798867, 8060935, 8060971, 8060975, 8060981,
  8060987, 8060989, 8060995, 8060999, 8061001, 8061007, 8454151, 8454191, 8454197, 8454203,
  8454205, 8454211, 8454215, 8454217, 8716291, 8716293, 8716311, 8716317, 8716319, 8716325,
  8716329, 8716331, 8716335, 8716341, 8716347, 8716349, 8716355, 8716359, 8716361, 8847367,
  8847389, 8847391, 8847397, 8847401, 8847403, 8847407, 8847413, 8847419, 8847421, 8847427,
  8847431, 8847433, 9240583, 9240629, 9240635, 9240637, 9240643, 9371651, 9371653, 9371655,
  9371665, 9371667, 9371671, 9371677, 9371679, 9371685, 9371689, 9371691, 9371695, 9371701,
  9371707, 9371709, 9371715, 9502727, 9502751, 9502757, 9502761, 9502763, 9502767, 9502773,
  9502779, 9502781, 9502787, 9633845, 9633851, 9633853, 9633859, 10027013, 10027015, 10027027,
  10027031, 10027037, 10027039, 10027045, 10027049, 10027051, 10027055, 10027061, 10027067,
  10027069, 10158087, 10158117, 10158121, 10158123, 10158127, 10158133, 10158139, 10158141,
  10420283, 10420285, 10551299, 10551301, 10551325, 10551327, 10551333, 10551337, 10551339,
  10551343, 10551349, 10551355, 10551357, 10813447, 10813453, 10813457, 10813459, 10813463,
  10813469, 10813471, 10813477, 10813481, 10813483, 10813487, 10813493, 10813499, 11206661,
  11206663, 11206679, 11206685, 11206687, 11206693, 11206697, 11206699, 11206703, 11206709,
  11468803, 11468829, 11468831, 11468837, 11468841, 11468843, 11468847, 11468853, 12124167,
  12124201, 12124203, 12124207, 12124213, 12255235, 12255237, 12255239, 12255251, 12255255,
  12255261, 12255263, 12255269, 12255273, 12255275, 12255279, 12255285, 12386333, 12386335,
  12386341, 12386345, 12386347, 12386351, 12779527, 12779537, 12779539, 12779543, 12779549,
  12779551, 12779557, 12779561, 12779563, 12779567, 13303839, 13303845, 13303849, 13303851,
  13303855, 13434923, 13434927, 13565957, 13565981, 13565983, 13565989, 13565993, 13565995,
  13565999, 13697027, 13697029, 13697047, 13697053, 13697055, 13697061, 13697065, 13697067,
  13697071, 14221349, 14221353, 14221355, 14483459, 14483461, 14483475, 14483479, 14483485,
  14483487, 14483493, 14483497, 14483499, 14745629, 14745631, 14745637, 14745641, 14745643,
  15138821, 15138829, 15138833, 15138835, 15138839, 15138845, 15138847, 15138853, 15138857,
  15138859, 16187395, 16187397, 16187415, 16187421, 16187423, 16187429, 16580611, 16580613,
  16580637, 16580639, 16580645, 16711699, 16711703, 16711709, 16711711, 16711717, 17104927,
  17104933, 17891333, 17891345, 17891347, 17891351, 17891357, 17891359, 18022403, 18022429,
  18022431, 18677783, 18677789, 18677791, 19464221, 19464223, 19595267, 19595269, 19595293,
  19595295, 20643851, 20643853, 20643857, 20643859, 20643863, 20643869, 20643871, 20906015,
  21168131, 21168133, 21168151, 21168157, 21299203, 21299229, 23396357, 23396371, 23396375,
  25231373, 25231377, 25231379, 25231383, 25624581, 26148869, 26148887, 28114961, 28114963,
  28114967, 29818897, 29818899, 32440333, 32440337, 32440339, 38338577, 45416461]

theorem n77_pp_firstKeys_eq :
    (n77_pp_firstCerts.map fun C ↦ C.r * 65536 + C.l) = n77_pp_firstKeys := by
  decide +kernel

theorem n77_pp_firstCerts_pr :
    (n77_pp_firstCerts.all fun C ↦ n17_pr C.l && decide (C.l < 65536)) = true := by
  decide +kernel

/-- The check for `h`: the factorisation `F` of `h`, its largest prime power `ℓ^a`, and for
`r = h/ℓ^a > 99` a certificate for `(r, ℓ)`. -/
def n77_pp_okB (h : ℕ) : Bool :=
  let F := n77_pp_fact 100 2 h
  let b := n77_pp_best F
  ((F.map fun q ↦ q.1 ^ q.2).prod == h) &&
    (F.all fun q ↦ n17_pr q.1 && decide (1 ≤ q.2) && (h % q.1 ^ q.2 == 0) &&
      ((h / q.1 ^ q.2) % q.1 != 0)) &&
    F.contains b && (F.all fun q ↦ decide (q.1 ^ q.2 ≤ b.1 ^ b.2)) &&
    (decide (h / b.1 ^ b.2 ≤ 99) || n77_pp_firstKeys.contains (h / b.1 ^ b.2 * 65536 + b.1))

theorem n77_pp_okB_0 :
    ((List.range' 0 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_1 :
    ((List.range' 1000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_2 :
    ((List.range' 2000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_3 :
    ((List.range' 3000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_4 :
    ((List.range' 4000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_5 :
    ((List.range' 5000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_6 :
    ((List.range' 6000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_7 :
    ((List.range' 7000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_8 :
    ((List.range' 8000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

theorem n77_pp_okB_9 :
    ((List.range' 9000 1000).all fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
  decide +kernel

lemma n77_pp_okB_of {h : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (h9 : h ≤ 9999) : n77_pp_okB h = true := by
  have key : ((List.range' (1000 * (h / 1000)) 1000).all
      fun h ↦ h % 2 == 0 || h < 3 || n77_pp_okB h) = true := by
    have : h / 1000 < 10 := by omega
    interval_cases (h / 1000)
    · exact n77_pp_okB_0
    · exact n77_pp_okB_1
    · exact n77_pp_okB_2
    · exact n77_pp_okB_3
    · exact n77_pp_okB_4
    · exact n77_pp_okB_5
    · exact n77_pp_okB_6
    · exact n77_pp_okB_7
    · exact n77_pp_okB_8
    · exact n77_pp_okB_9
  have := List.all_eq_true.1 key h (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with (h1 | h1) | h1
  · exact absurd (Nat.even_iff.2 h1) (Nat.not_even_iff_odd.2 hodd)
  · omega
  · exact h1

lemma n77_pp_exp_eq {p e a m r : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hr : ¬ p ∣ r)
    (h : p ^ e * m = p ^ a * r) : e = a := by
  rcases lt_trichotomy e a with hlt | heq | hgt
  · exfalso; apply hm
    have e1 : p ^ e * m = p ^ e * (p ^ (a - e) * r) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) e1]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) r
  · exact heq
  · exfalso; apply hr
    have e1 : p ^ a * r = p ^ a * (p ^ (e - a) * m) := by
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) e1]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m

/-- The facts behind `n77_pp_okB h = true`. -/
lemma n77_pp_okB_spec {h : ℕ} (hok : n77_pp_okB h = true) :
    let b := n77_pp_best (n77_pp_fact 100 2 h)
    b.1.Prime ∧ 1 ≤ b.2 ∧ h = h / b.1 ^ b.2 * b.1 ^ b.2 ∧ ¬ b.1 ∣ h / b.1 ^ b.2 ∧
      (∀ r' ℓ' a' : ℕ, ℓ'.Prime → h = r' * ℓ' ^ a' → ¬ ℓ' ∣ r' → h / b.1 ^ b.2 ≤ r') ∧
      (h / b.1 ^ b.2 ≤ 99 ∨ h / b.1 ^ b.2 * 65536 + b.1 ∈ n77_pp_firstKeys) := by
  intro b
  set F := n77_pp_fact 100 2 h with hF
  simp only [n77_pp_okB, ← hF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨hprod, hall⟩, hb⟩, hmax⟩, hcert⟩ := hok
  have hq : ∀ q ∈ F, q.1.Prime ∧ 1 ≤ q.2 ∧ h % q.1 ^ q.2 = 0 ∧ ¬ (h / q.1 ^ q.2) % q.1 = 0 :=
    fun q hq ↦ by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall q hq
      exact ⟨n17_pr_sound h1, h2, h3, h4⟩
  obtain ⟨hbp, hb1, hbd, hbn⟩ := hq b hb
  have hdecomp : ∀ q ∈ F, h = h / q.1 ^ q.2 * q.1 ^ q.2 := fun q hq' ↦
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hq q hq').2.2.1)).symm
  refine ⟨hbp, hb1, hdecomp b hb, fun hd ↦ hbn (Nat.mod_eq_zero_of_dvd hd), ?_, hcert⟩
  intro r' ℓ' a' hℓ' hh hlr
  by_cases ha0 : a' = 0
  · subst ha0
    rw [pow_zero, mul_one] at hh
    rw [← hh]
    exact Nat.div_le_self _ _
  have hdvd : ℓ' ∣ (F.map fun q ↦ q.1 ^ q.2).prod := by
    rw [hprod, hh]; exact dvd_mul_of_dvd_right (dvd_pow_self ℓ' ha0) r'
  obtain ⟨z, hz, hzd⟩ := (Nat.Prime.prime hℓ').dvd_prod_iff.1 hdvd
  obtain ⟨q, hqF, rfl⟩ := List.mem_map.1 hz
  obtain ⟨hqp, hq1, hqd, hqn⟩ := hq q hqF
  have he : ℓ' = q.1 := (Nat.prime_dvd_prime_iff_eq hℓ' hqp).1 (hℓ'.dvd_of_dvd_pow hzd)
  subst he
  have hpos : 0 < q.1 ^ q.2 := pow_pos hqp.pos _
  have hea : q.2 = a' := n77_pp_exp_eq hqp (fun hd ↦ hqn (Nat.mod_eq_zero_of_dvd hd)) hlr (by
    rw [mul_comm, ← hdecomp q hqF, hh, mul_comm])
  have hr' : r' = h / q.1 ^ q.2 := by
    rw [hea, hh, Nat.mul_div_cancel _ (pow_pos hqp.pos _)]
  rw [hr']
  exact Nat.div_le_div_left (hmax q hqF) hpos

/-- Condition (c) at a pair with a certificate. -/
lemma n77_pp_condC_cert {r ℓ : ℕ} (hℓ6 : ℓ < 65536) (hm : r * 65536 + ℓ ∈ n77_pp_firstKeys) :
    ∃ hℓ : ℓ.Prime, @n77_pp_CondC r ℓ ⟨hℓ⟩ := by
  rw [← n77_pp_firstKeys_eq] at hm
  obtain ⟨C, hC, hCe⟩ := List.mem_map.1 hm
  have h1 := List.all_eq_true.1 n77_pp_firstCerts_pr C hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hpr, hl6⟩ := h1
  have hr : C.r = r := by omega
  have hl : C.l = ℓ := by omega
  subst hr hl
  exact ⟨n17_pr_sound hpr, n77_pp_condC_of_chk (n77_pp_firstCerts_ok C hC) (n17_pr_sound hpr)⟩

/-- **The first prime of `h`** (the order of v261 §3: increasing cofactor): for every odd `h`
with `3 ≤ h ≤ 9999` there are `r`, `ℓ`, `a` with `h = r ℓ^a`, `ℓ ∤ r`, `a ≥ 1`, `r` the smallest
cofactor of `h` (`r ≤ r'` for all `h = r' ℓ'^{a'}` with `ℓ'` prime, `ℓ' ∤ r'`), and condition (c)
of Theorem 303 holds at `(r, ℓ)`. -/
theorem n77_pp_first_min {h : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (h9 : h ≤ 9999) :
    ∃ r ℓ a : ℕ, ∃ hℓ : ℓ.Prime, 1 ≤ a ∧ h = r * ℓ ^ a ∧ ¬ ℓ ∣ r ∧
      (∀ r' ℓ' a' : ℕ, ℓ'.Prime → h = r' * ℓ' ^ a' → ¬ ℓ' ∣ r' → r ≤ r') ∧
      @n77_pp_CondC r ℓ ⟨hℓ⟩ := by
  have hok := n77_pp_okB_of hodd h3 h9
  obtain ⟨hbp, hb1, hdec, hbn, hmin, hcert⟩ := n77_pp_okB_spec hok
  set b := n77_pp_best (n77_pp_fact 100 2 h)
  set r := h / b.1 ^ b.2
  have hFact : Fact b.1.Prime := ⟨hbp⟩
  have hrodd : Odd r := by
    have : Odd (r * b.1 ^ b.2) := hdec ▸ hodd
    exact (Nat.odd_mul.1 this).1
  have hb2 : b.1 ≠ 2 := by
    rintro e
    have : Odd (r * b.1 ^ b.2) := hdec ▸ hodd
    rw [e] at this
    exact (Nat.not_even_iff_odd.2 (Nat.odd_mul.1 this).2) (Nat.even_pow.2 ⟨even_two, by omega⟩)
  refine ⟨r, b.1, b.2, hbp, hb1, hdec, hbn, hmin, ?_⟩
  rcases hcert with hr | hr
  · rcases Nat.lt_or_ge r 3 with h1 | h1
    · have : r = 1 := by rcases hrodd with ⟨k, hk⟩; omega
      rw [this]; exact n77_pp_condC_one _
    · exact n77_pp_condC_of hrodd h1 hr hbp hb2 hbn
  · have hb6 : b.1 < 65536 := by
      have := Nat.le_of_dvd (by omega) (Dvd.intro_left _ hdec.symm)
      have := Nat.le_self_pow (by omega : b.2 ≠ 0) b.1
      omega
    obtain ⟨hℓ, hc⟩ := n77_pp_condC_cert hb6 hr
    exact hc

/-- **Corollary 139 (b)** (v272), the whole statement: at each of the 14 pairs `(r, ℓ)` of v261 §3
at which `ℓ ∣ N_r` condition (c) of Theorem 303 holds; so every odd `h ≤ 9999` is certified
through its first prime in the order of v261 (the prime `ℓ` with the smallest cofactor
`r = h/ℓ^a`, `ℓ^a ∥ h`): condition (c) holds at `(r, ℓ)`, and with it (Theorem 303) for every
primitive `h`-th root of unity `p` there is no pair of zeros `T`, `T′` of `𝒲_{[h]}(·; p)`,
`𝒲_{[h]}(·; p⁻¹)` with `TT′ = 1`, `𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1`, `φ₀(−p) ≠ 0`, `φ₁(−p) ≠ 0`.

Scope: condition (c) is `n77_pp_CondC`; the pair `(r, ℓ)` at `h` is characterised by the
minimality of `r`. For `r = 1` condition (c) is trivial and `h` is a prime power.

[formalises: v272 Corollary 139 (b)] -/
theorem n77_pp_corollary139b_whole :
    (∀ q ∈ n77_pp_pairs14, ∃ hℓ : q.2.Prime, @n77_pp_CondC q.1 q.2 ⟨hℓ⟩) ∧
    ∀ h : ℕ, Odd h → 3 ≤ h → h ≤ 9999 →
      ∃ r ℓ a : ℕ, ∃ hℓ : ℓ.Prime, 1 ≤ a ∧ h = r * ℓ ^ a ∧ ¬ ℓ ∣ r ∧
        (∀ r' ℓ' a' : ℕ, ℓ'.Prime → h = r' * ℓ' ^ a' → ¬ ℓ' ∣ r' → r ≤ r') ∧
        @n77_pp_CondC r ℓ ⟨hℓ⟩ ∧ ∀ p : ℂ, IsPrimitiveRoot p h →
          (¬ ∃ T T' : ℂ, zf_W h p T = 0 ∧ zf_W h p⁻¹ T' = 0 ∧ T * T' = 1) ∧
          (∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0) ∧ zf_phi0 h p ≠ 0 ∧ zf_phi1 h p ≠ 0 := by
  refine ⟨n77_pp_corollary139b, fun h hodd h3 h9 ↦ ?_⟩
  obtain ⟨r, ℓ, a, hℓ, ha, hh, hlr, hmin, hc⟩ := n77_pp_first_min hodd h3 h9
  refine ⟨r, ℓ, a, hℓ, ha, hh, hlr, hmin, hc, fun p hp ↦ ?_⟩
  have hFact : Fact ℓ.Prime := ⟨hℓ⟩
  have hrodd : Odd r := (Nat.odd_mul.1 (hh ▸ hodd)).1
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 (Nat.odd_mul.1 (hh ▸ hodd)).2)
      (Nat.even_pow.2 ⟨even_two, by omega⟩)
  subst hh
  exact n77_pp_noZero_of hrodd hℓ hℓ2 hlr ha (fun h3' _ hρ ↦ by
    have e := n77_pp_equiv (by omega) hlr hρ
    exact e.1.2 (e.2.2 hc)) hp

/-- **Corollary 139** (v272): (a) and (b).

(a) For `h = r ℓ^a` with `r` odd, `r ≤ 15`, `ℓ` an odd prime, `ℓ ∤ r`, `a ≥ 1`, and every primitive
`h`-th root of unity `p`: `𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1` (also no pair `T T′ = 1` of zeros,
and `φ₀(−p)`, `φ₁(−p) ≠ 0`). (b) Condition (c) at the 14 pairs, and every odd `h ≤ 9999` through
its first prime, with the same conclusions (also `φ₀(−p)`, `φ₁(−p) ≠ 0`).

Scope: as in `n77_pp_corollary139a` and `n77_pp_corollary139b_whole`.

[formalises: v272 Corollary 139] -/
theorem n77_pp_corollary139 :
    (∀ r ℓ a : ℕ, Odd r → r ≤ 15 → ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ r → 1 ≤ a →
      ∀ p : ℂ, IsPrimitiveRoot p (r * ℓ ^ a) →
        (¬ ∃ T T' : ℂ, zf_W (r * ℓ ^ a) p T = 0 ∧ zf_W (r * ℓ ^ a) p⁻¹ T' = 0 ∧ T * T' = 1) ∧
        (∀ T : ℂ, ‖T‖ = 1 → zf_W (r * ℓ ^ a) p T ≠ 0) ∧
        zf_phi0 (r * ℓ ^ a) p ≠ 0 ∧ zf_phi1 (r * ℓ ^ a) p ≠ 0) ∧
    (∀ q ∈ n77_pp_pairs14, ∃ hℓ : q.2.Prime, @n77_pp_CondC q.1 q.2 ⟨hℓ⟩) ∧
    ∀ h : ℕ, Odd h → 3 ≤ h → h ≤ 9999 →
      ∃ r ℓ a : ℕ, ∃ hℓ : ℓ.Prime, 1 ≤ a ∧ h = r * ℓ ^ a ∧ ¬ ℓ ∣ r ∧
        (∀ r' ℓ' a' : ℕ, ℓ'.Prime → h = r' * ℓ' ^ a' → ¬ ℓ' ∣ r' → r ≤ r') ∧
        @n77_pp_CondC r ℓ ⟨hℓ⟩ ∧ ∀ p : ℂ, IsPrimitiveRoot p h →
          (¬ ∃ T T' : ℂ, zf_W h p T = 0 ∧ zf_W h p⁻¹ T' = 0 ∧ T * T' = 1) ∧
          (∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0) ∧ zf_phi0 h p ≠ 0 ∧ zf_phi1 h p ≠ 0 :=
  ⟨fun _ _ _ hr hr15 hℓ hℓ2 hlr ha _ hp ↦ n77_pp_corollary139a hr hr15 hℓ hℓ2 hlr ha hp,
    n77_pp_corollary139b_whole⟩

end MockTheta.N77

end
