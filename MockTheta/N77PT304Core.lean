module

public import MockTheta.N77PT303
public import QSeries.Arithmetic.KronListCyc
public import QSeries.Arithmetic.KronPack
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# v273 Theorem 304: the certificate framework

For odd `r ≥ 3` a certificate consists of the reduced coefficients `c_n(x)`, `c_n(x^{r−1})`
modulo `Φ_r` (lists `A`, `Bb`, checked through the recursion `c_{n+1} = c_n (−x^{2n+2} +
x^{4n+3})`) and the `T`-coefficients of `U`, all packed (`n77_pp_rows`). The kernel
computes `V` and `c` with `U·A + V·B ≡ c (mod Φ_r)` by packed arithmetic (`n77_pp_VC`; nothing
about this computation is proved, the identity is checked afterwards by `QSeries.KronList.check`).
If the entries of `c` have gcd `g` (`c` reduced, of length at most `φ(r)`), then no prime
`ℓ ∤ r·g` divides `R_r` in `ℤ[ρ]` (`n77_pp_cert_not_dvd`): at a primitive `r`-th root of unity
`x₀` of `𝔽̄_ℓ` with `c(x₀) ≠ 0` the identity makes `A_r`, `B_r` coprime, so `R_r(x₀) ≠ 0`.
-/

@[expose] public section

open Polynomial Finset QSeries.KronList QSeries.KronInt MockTheta.Z2 MockTheta.N1
open scoped Nat QTheory

namespace MockTheta.N77

/-! ### Cyclotomic polynomials of odd order up to 99 -/

set_option maxHeartbeats 2000000 in
-- elaborating the long list literal
/-- `Φ_d` for odd `d ≤ 99` (entry `d`; even entries empty). -/
def n77_pp_tab : List (List ℤ) :=
  [[], [-1, 1], [], [1, 1, 1], [], [1, 1, 1, 1, 1], [], [1, 1, 1, 1, 1, 1, 1], [], [1, 0, 0, 1, 0,
    0, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [],
    [1, -1, 0, 1, -1, 1, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1, 0, 1, -1, 0, 1, 0, -1,
    1, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [], [1, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1,
    1, 0, -1, 1], [], [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0,
    -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1,
    1, 0, -1, 1, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1], [], [1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1], [], [1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [], [1, -1,
    0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0,
    -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1, 0,
    0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 0,
    0, -1, 1, 0, 0, 0, -1, 1], [], [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1,
    0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1], [], [1, -1, 0, 0, 0,
    1, -1, 0, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 0, 1, -1, 1, 0, -1, 1, -1, 1, 0, -1,
    1, -1, 1, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1, 0, 1, -1, 0,
    1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0,
    -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1], [], [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1], [], [1, -1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 1,
    -1, 0, 0, 1, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 1, 0,
    0, -1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1], [], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1,
    -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1,
    1, 0, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1], [], [1,
    -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1,
    1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1],
    [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [1, -1,
    0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0,
    0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0,
    0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1], [], [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1,
    -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0,
    -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1], [], [1, -1, 0, 0, 0, 1, -1, 0, 0, 0,
    1, -1, 0, 0, 0, 1, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 1, 0,
    0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0,
    0, -1, 1], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1], [], [1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1,
    0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0,
    0, 0, 0, 0, -1, 0, 0, 1]]

lemma n77_pp_tab_ok : cycAll 64 n77_pp_tab 99 = true := by decide +kernel

lemma n77_pp_tab_eq {r : ℕ} (hr : r ≤ 99) (ho : Odd r) :
    lp (n77_pp_tab.getD r []) = cyclotomic r ℤ :=
  cyc_of_cycAll n77_pp_tab_ok r hr ho

/-! ### The recursion for `c_n` -/

lemma n77_pp_c_succ {D : Type*} [CommRing D] (u : D) (n : ℕ) :
    n1_c u (n + 1) = n1_c u n * (-u ^ (2 * n + 2) + u ^ (4 * n + 3)) := by
  simp only [n1_c, qPochhammer, prod_range_succ]
  ring

/-- The check of the recursion `c_{n+1}(u) = c_n(u)(−u^{2n+2} + u^{4n+3})` for `u = x^s`, with the
exponents of `x` reduced modulo `r`. -/
def n77_pp_recOK (B L : ℕ) (Φ : List ℤ) (r s : ℕ) (A : List (List ℤ)) : Bool :=
  A.head? == some [1] && (List.range (A.length - 1)).all fun n ↦
    check2 B (B * (2 * L + 4)) r L 1 [([A.getD n []], [mono (s * (2 * n + 2) % r) (-1)]),
      ([A.getD n []], [mono (s * (4 * n + 3) % r) 1]), ([A.getD (n + 1) []], [[-1]])] [] Φ

lemma n77_pp_evT_single {D : Type*} [CommRing D] (a : List ℤ) (x t : D) :
    evT [a] x t = (lp a).eval₂ (Int.castRingHom D) x := by
  simp [evT]

lemma n77_pp_lp_mono_eval {D : Type*} [CommRing D] (e : ℕ) (a : ℤ) (x : D) :
    (lp (mono e a)).eval₂ (Int.castRingHom D) x = a * x ^ e := by
  rw [lp_mono, eval₂_mul, eval₂_C, eval₂_X_pow]; rfl

lemma n77_pp_lp_single {D : Type*} [CommRing D] (a : ℤ) (x : D) :
    (lp [a]).eval₂ (Int.castRingHom D) x = a := by
  rw [lp, lp_nil, mul_zero, add_zero, eval₂_C]; rfl

theorem n77_pp_recOK_sound {B L : ℕ} {Φ : List ℤ} {r s : ℕ} {A : List (List ℤ)}
    (h : n77_pp_recOK B L Φ r s A = true) {D : Type*} [CommRing D] {x : D}
    (hx : (lp Φ).eval₂ (Int.castRingHom D) x = 0) (hxr : x ^ r = 1) :
    ∀ n, n < A.length → (lp (A.getD n [])).eval₂ (Int.castRingHom D) x = n1_c (x ^ s) n := by
  simp only [n77_pp_recOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h0, hs⟩ := h
  intro n
  induction n with
  | zero =>
    intro hn
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hn)
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    simp [n1_c, qPochhammer, lp]
  | succ n ih =>
    intro hn
    have e := check2_sound (hs n (by omega)) x 0 hx
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n77_pp_evT_single,
      n77_pp_lp_mono_eval, n77_pp_lp_single, lp_nil, eval₂_zero, add_zero] at e
    rw [n77_pp_c_succ, ← ih (by omega), ← pow_mul, ← pow_mul, pow_eq_pow_mod _ hxr,
      pow_eq_pow_mod (s * (4 * n + 3)) hxr, mul_comm s, mul_comm s]
    rw [mul_comm (2 * n + 2) s, mul_comm (4 * n + 3) s] at *
    have e2 : (lp (A.getD (n + 1) [])).eval₂ (Int.castRingHom D) x =
        (lp (A.getD n [])).eval₂ (Int.castRingHom D) x * (-1 * x ^ (s * (2 * n + 2) % r)) +
        (lp (A.getD n [])).eval₂ (Int.castRingHom D) x * (1 * x ^ (s * (4 * n + 3) % r)) := by
      push_cast at e ⊢
      linear_combination -e
    rw [e2]; ring

/-! ### Packed `U`, and `V`, `c` by packed arithmetic -/

/-- A natural number from chunks: `Σ lᵢ (10^95)ⁱ`. -/
def n77_pp_join : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 10 ^ 95 * n77_pp_join l

/-- Reduction modulo `Φ(2^B)` to the balanced range. -/
def n77_pp_red (Phv P : ℤ) : ℤ := P - Phv * ((2 * P + Phv) / (2 * Phv))

/-- `X / 2^{Ck}`, rounded. -/
def n77_pp_hi (C k : ℕ) (X : ℤ) : ℤ := (2 * X + (2 ^ C) ^ k) / (2 * (2 ^ C) ^ k)

/-- The balanced base-`2^C` digit `k` of `X` (rounding the lower digits away). -/
def n77_pp_dig (C k : ℕ) (X : ℤ) : ℤ := bal C (n77_pp_hi C k X)

/-- Long division by a monic polynomial of degree `d` in `T`, with everything packed in one
integer `G`: the `T`-coefficients at `2^C`, inside them the `x`-coefficients at `2^B`
(`Phv = Φ(2^B)`); the quotient is accumulated in `G` from `2^O` on (`BT' = BT − 2^O`). -/
def n77_pp_divP (C : ℕ) (Phv BT' : ℤ) (d : ℕ) : ℕ → ℤ → ℤ
  | 0, G => G
  | s + 1, G => n77_pp_divP C Phv BT' d s
      (G - n77_pp_red Phv (n77_pp_dig C (d + s) G) * BT' * (2 ^ C) ^ s)

/-- `V` and `c` from `U`: `c` is the remainder of `U·A` modulo `B` (monic in `T`). -/
def n77_pp_VC (B C ph : ℕ) (Φ : List ℤ) (U A Brev : List (List ℤ)) :
    List (List ℤ) × List ℤ :=
  (fun G : ℤ ↦ ((dl C (A.length - 1) (n77_pp_hi C (2 * A.length) G)).map fun x ↦ dlF B ph (-x),
      dlF B ph (n77_pp_red (evF B Φ) (n77_pp_dig C 0 G))))
    (n77_pp_divP C (evF B Φ) (evF C (Brev.map (evF B)) - (2 ^ C) ^ (2 * A.length)) (A.length - 1)
      (A.length - 1) (evF C (U.map (evF B)) * evF C (A.map (evF B))))

/-- Rows of polynomials (degree below `ph`), each packed at `2^B` modulo `2^{B·ph}` and given in
chunks; trailing zeros removed. -/
def n77_pp_rows (B ph : ℕ) (Uc : List (List ℕ)) : List (List ℤ) :=
  Uc.map fun l ↦ ((dl B ph (n77_pp_join l)).reverse.dropWhile (· == 0)).reverse

/-- The main check, for `U`, `V`, `c` given. -/
def n77_pp_mainOK (B C r g : ℕ) (Φ : List ℤ) (A Bb U V : List (List ℤ)) (c : List ℤ) :
    Bool :=
  decide (A.length = (r - 1) / 2 + 1) && decide (Bb.length = (r - 1) / 2 + 1) &&
    check2 B C (Φ.length - 1) (2 * (Φ.length - 1)) (2 * ((r - 1) / 2))
      [(U, A), (V, Bb.reverse)] c Φ && decide (c.length ≤ φ r) && lgcd c == g

/-! ### Soundness -/

lemma n77_pp_evT_A {D : Type*} [CommRing D] {r : ℕ} {A : List (List ℤ)}
    (hA : A.length = (r - 1) / 2 + 1) {x : D}
    (hc : ∀ n, n < A.length → (lp (A.getD n [])).eval₂ (Int.castRingHom D) x = n1_c x n)
    (t : D) : evT A x t = n1_W r x t := by
  rw [evT, n1_W, hA]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [hc n (by rw [hA]; exact mem_range.1 hn)]

lemma n77_pp_evT_B {D : Type*} [CommRing D] {r : ℕ} {Bb : List (List ℤ)}
    (hB : Bb.length = (r - 1) / 2 + 1) {u x : D}
    (hc : ∀ n, n < Bb.length → (lp (Bb.getD n [])).eval₂ (Int.castRingHom D) x = n1_c u n)
    (t : D) : evT Bb.reverse x t = n1_B r u t := by
  rw [evT, n1_B, List.length_reverse, hB, ← sum_range_reflect]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn := mem_range.1 hn
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hB]; omega), List.getElem_reverse,
    ← List.getD_eq_getElem _ [] (by omega), hc _ (by omega)]
  congr 2; omega

/-- **Soundness of a certificate.** -/
theorem n77_pp_cert_hub {r ℓ g B E Brec : ℕ} [Fact ℓ.Prime] (hr : 3 ≤ r) (hlr : ¬ ℓ ∣ r)
    (hg : ¬ ℓ ∣ g) {Φ c : List ℤ} {A Bb U V : List (List ℤ)} (hΦ : lp Φ = cyclotomic r ℤ)
    (hrA : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r 1 A = true)
    (hrB : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r (r - 1) Bb = true)
    (hm : n77_pp_mainOK B E r g Φ A Bb U V c = true) : n77_pp_Hub r ℓ := by
  simp only [n77_pp_mainOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hlA, hlB⟩, hchk⟩, hcl⟩, hgc⟩ := hm
  have hr0 : 0 < r := by omega
  set K := n77_pp_Fb ℓ
  -- `c` is not divisible by `ℓ` modulo `Φ_r`
  have hM : ¬ n77_pp_ModL r ℓ (lp c) := by
    intro hM
    have h0 : (lp c).map (Int.castRingHom (ZMod ℓ)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hM ?_
      rw [natDegree_cyclotomic]
      refine lt_of_le_of_lt (natDegree_map_le) ?_
      refine lt_of_le_of_lt (natDegree_lp_le c) ?_
      have := Nat.totient_pos.2 hr0
      omega
    apply hg
    rw [← hgc]
    refine dvd_lgcd fun i ↦ ?_
    have := congrArg (fun p ↦ p.coeff i) h0
    simp only [coeff_map, coeff_zero, coeff_lp, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨x0, hx0, hcx⟩ := (n77_pp_modL_iff_hub hr0 hlr (lp c)).1 hM
  refine ⟨x0, hx0, ?_⟩
  rw [eval_map] at hcx
  have hxΦ : (lp Φ).eval₂ (Int.castRingHom K) x0 = 0 := by
    rw [hΦ, ← eval_map, map_cyclotomic]
    exact (hx0.isRoot_cyclotomic hr0)
  have hxr : x0 ^ r = 1 := hx0.pow_eq_one
  have hA := n77_pp_recOK_sound hrA hxΦ hxr
  have hB := n77_pp_recOK_sound hrB hxΦ hxr
  simp only [pow_one] at hA
  set d := (r - 1) / 2
  set f := eval₂RingHom (Int.castRingHom K) x0
  have hid : (T2 U).map f * zf_Apol d x0 + (T2 V).map f * zf_Bpol d (x0 ^ (r - 1)) =
      C ((lp c).eval₂ (Int.castRingHom K) x0) := by
    refine Polynomial.funext fun t ↦ ?_
    have e := check2_sound hchk x0 t hxΦ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
    rw [eval_add, eval_mul, eval_mul, T2_map_eval, T2_map_eval, n77_pp_Apol_eval,
      n77_pp_Bpol_eval, eval_C, ← n77_pp_evT_A hlA hA, ← n77_pp_evT_B hlB hB, e]
  rw [n77_pp_Rgen_eval]
  refine (n77_pp_res_ne_zero_iff d x0 (x0 ^ (r - 1))).2 ?_
  refine ⟨C ((lp c).eval₂ (Int.castRingHom K) x0)⁻¹ * (T2 U).map f,
    C ((lp c).eval₂ (Int.castRingHom K) x0)⁻¹ * (T2 V).map f, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hid, ← C_mul, inv_mul_cancel₀ hcx, C_1]

/-- **No prime `ℓ ∤ r g` divides `R_r`**, from a certificate. -/
theorem n77_pp_cert_not_dvd {r ℓ g B E Brec : ℕ} (hr : 3 ≤ r) (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ r)
    (hg : ¬ ℓ ∣ g) {Φ c : List ℤ} {A Bb U V : List (List ℤ)} (hΦ : lp Φ = cyclotomic r ℤ)
    (hrA : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r 1 A = true)
    (hrB : n77_pp_recOK Brec (Φ.length - 1 + r) Φ r (r - 1) Bb = true)
    (hm : n77_pp_mainOK B E r g Φ A Bb U V c = true) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) :
    ¬ n77_pp_DvdR r ℓ ρ := by
  have := Fact.mk hℓ
  exact (n77_pp_a_iff_hub (by omega) hlr hρ).2 (n77_pp_cert_hub hr hlr hg hΦ hrA hrB hm)

end MockTheta.N77
