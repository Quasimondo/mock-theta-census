module

public import MockTheta.N77UM106Cy
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# v261 Observation M106: certificates split into two factors of `Φ_r` modulo `ℓ`

For the largest cofactors the certificate with `g = Φ_r mod ℓ` exceeds the size of the numbers the
kernel computes with. Then `Φ_r ≡ g₁ g₂ (mod ℓ)` with two certificates for `g₁`, `g₂`
(`n77_uu_n1pair`): each certificate shows that `g_i(x)` is a unit in every commutative ring with
`ℓ = 0`, `xu = 1`, `A_r(x, t) = 0`, `B_r(u, t) = 0` (`n77_uu_unitC`, by the check in the quotient
by `g_i(x)`), so `Φ_r(x) = g₁(x) g₂(x)` is a unit there, and `Φ_r(x) = 0` forces `1 = 0`. The
identity `g₁ g₂ = Φ_r + ℓ H` is checked at `2^B` (`n77_uu_prodOK`).
-/

@[expose] public section

open Finset Polynomial QSeries.Kron MockTheta.N1 MockTheta.N17

namespace MockTheta.N77

/-- The coefficients of the packed `g` of a certificate. -/
def n77_uu_dig (C : N17Cert) : List ℤ :=
  (List.range (C.f + 1)).map fun i ↦
    (((n17_load C.k C.K (C.f + 1) C.G) / (2 ^ C.K) ^ i % 2 ^ C.K : ℕ) : ℤ)

lemma n77_uu_n1B_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ) (u t : R) :
    φ (n1_B r u t) = n1_B r (φ u) (φ t) := by
  simp [n1_B, map_sum, n1_c_map]

/-- The check with the parameters as variables: `g(x)` is a unit. -/
theorem n77_uu_unit_core {r l f K k d G Mn mu s nt mq mH : ℕ} {U V : List ℕ}
    {inv : List (ℕ × List ℕ)} (hcond : n17_Cond r l f K k d G) (hl : l.Prime) (hd : d = (r - 1) / 2)
    (hmain : n17_main ⟨l, G, Mn, mu, s, mask K k f, mask K (K - k - 1) nt, mq, f * K,
      (f - 1) * K, mH⟩ K k f r d U V inv = true) (R : Type) [CommRing R] (x u t : R)
    (hl0 : (l : R) = 0) (hxu : x * u = 1) (hA : n1_W r x t = 0) (hB : n1_B r u t = 0) :
    IsUnit ((QSeries.KronList.lp ((List.range (f + 1)).map fun i ↦
      ((G / (2 ^ K) ^ i % 2 ^ K : ℕ) : ℤ))).eval₂ (Int.castRingHom R) x) := by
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
  have hglp : QSeries.KronList.lp ((List.range (f + 1)).map fun i ↦
      ((G / (2 ^ K) ^ i % 2 ^ K : ℕ) : ℤ)) = g := by
    ext i
    rw [QSeries.KronList.coeff_lp, hg, coeff_map, up_coeff hB2]
    by_cases hi : i < f + 1
    · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    · rw [List.getD_eq_default _ _ (by simp; omega), digit_eq_zero (by positivity) hGl (by omega)]
      simp
  rw [hglp]
  -- the quotient by `g(x)`
  set I : Ideal R := Ideal.span {g.eval₂ (Int.castRingHom R) x}
  set π := Ideal.Quotient.mk I
  have hπg : n17_sg K f (π x) (π t) G = 0 := by
    rw [← hgev, ← RingHom.ext_int (π.comp (Int.castRingHom R)) (Int.castRingHom _),
      ← hom_eval₂ g (Int.castRingHom R) π x]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hl0' : (l : R ⧸ I) = 0 := by rw [← map_natCast π, hl0, map_zero]
  obtain ⟨u0, hu0, -, -, α, β, hαβ⟩ := n17_main_sound H hr hd1 hbd2 hmain (π x) (π t) hl0' hπg
  have hu : u0 = π u := by
    calc u0 = u0 * (π x * π u) := by rw [← map_mul, hxu, map_one, mul_one]
      _ = π x * u0 * π u := by ring
      _ = π u := by rw [hu0, one_mul]
  rw [hu, ← n1_W_map, ← n77_uu_n1B_map, hA, hB, map_zero, mul_zero, mul_zero,
    add_zero] at hαβ
  have htop : I = ⊤ := Ideal.Quotient.subsingleton_iff.1 ⟨fun a b ↦ by
    rw [← mul_one a, ← mul_one b, ← hαβ, mul_zero, mul_zero]⟩
  exact Ideal.span_singleton_eq_top.1 htop

/-- A passing certificate makes `g(x)` a unit. -/
theorem n77_uu_unitC {C : N17Cert} (h : n17_chk C = true) (hℓ : C.l.Prime) (R : Type)
    [CommRing R] (x u t : R) (hl0 : (C.l : R) = 0) (hxu : x * u = 1) (hA : n1_W C.r x t = 0)
    (hB : n1_B C.r u t = 0) :
    IsUnit ((QSeries.KronList.lp (n77_uu_dig C)).eval₂ (Int.castRingHom R) x) := by
  simp only [n17_chk, n17_frc_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact n77_uu_unit_core h.1 hℓ rfl h.2 R x u t hl0 hxu hA hB

/-- The check of `a·b = Φ + ℓ H` at `2^B`. -/
def n77_uu_prodOK (B : ℕ) (a b Φ H : List ℤ) (l : ℕ) : Bool :=
  QSeries.KronList.ev B a * QSeries.KronList.ev B b ==
      QSeries.KronList.ev B Φ + l * QSeries.KronList.ev B H &&
    decide (2 * (QSeries.KronList.asum a * QSeries.KronList.asum b + QSeries.KronList.asum Φ +
      l * QSeries.KronList.asum H) < 2 ^ B) &&
    decide (Φ.length ≤ a.length + b.length) && decide (H.length ≤ a.length + b.length)

theorem n77_uu_prodOK_sound {B l : ℕ} {a b Φ H : List ℤ} (h : n77_uu_prodOK B a b Φ H l = true) :
    QSeries.KronList.lp a * QSeries.KronList.lp b =
      QSeries.KronList.lp Φ + C (l : ℤ) * QSeries.KronList.lp H := by
  open QSeries.KronList QSeries.KronInt in
  simp only [n77_uu_prodOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, hb⟩, hΦ⟩, hH⟩ := h
  rw [← sub_eq_zero]
  refine eq_zero_of_eval (L := a.length + b.length) (B := B) ?_ (fun i hi ↦ ?_) ?_
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((tl_sub _ _ _).trans (Nat.add_le_add
      ((tl_mul _ _ _).trans (Nat.mul_le_mul (tl_lp _ _) (tl_lp _ _)))
      ((tl_add _ _ _).trans (Nat.add_le_add (tl_lp _ _)
        (show tl _ (C (l : ℤ) * lp H) ≤ l * asum H by
          rw [tl_C_mul]; simpa using Nat.mul_le_mul_left l (tl_lp _ H))))))) ?_
    simpa [add_assoc] using hb
  · have h1 : (lp a * lp b).coeff i = 0 := by
      rw [coeff_mul]
      refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_antidiagonal] at hj
      by_cases h : a.length ≤ j.1
      · rw [coeff_lp_eq_zero h, zero_mul]
      · rw [coeff_lp_eq_zero (show b.length ≤ j.2 by omega), mul_zero]
    rw [coeff_sub, coeff_add, h1, coeff_lp_eq_zero (by omega), coeff_C_mul,
      coeff_lp_eq_zero (by omega)]
    simp
  · rw [eval_sub, eval_add, eval_mul, eval_mul, eval_C, lp_eval, lp_eval, lp_eval, lp_eval, hv]
    ring

/-- **Two certificates for a factorisation `Φ_r ≡ g₁ g₂ (mod ℓ)` give `n1_Cert r ℓ`.** -/
theorem n77_uu_n1pair {C₁ C₂ : N17Cert} (h₁ : n17_chk C₁ = true) (h₂ : n17_chk C₂ = true)
    (hr : C₂.r = C₁.r) (hl : C₂.l = C₁.l) (hℓ : C₁.l.Prime) {B : ℕ} {Φ H : List ℤ}
    (hΦ : QSeries.KronList.lp Φ = cyclotomic C₁.r ℤ)
    (hp : n77_uu_prodOK B (n77_uu_dig C₁) (n77_uu_dig C₂) Φ H C₁.l = true) :
    n1_Cert C₁.r C₁.l := by
  intro R _ x u t hl0 hΦ0 hxu hA hB
  have u1 := n77_uu_unitC h₁ hℓ R x u t hl0 hxu hA hB
  have u2 := n77_uu_unitC h₂ (hl ▸ hℓ) R x u t (hl ▸ hl0) hxu (hr ▸ hA) (hr ▸ hB)
  have he := congrArg (fun p ↦ p.eval₂ (Int.castRingHom R) x) (n77_uu_prodOK_sound hp)
  simp only [eval₂_mul, eval₂_add, eval₂_C, hΦ] at he
  rw [show (cyclotomic C₁.r ℤ).eval₂ (Int.castRingHom R) x = 0 from hΦ0] at he
  simp only [eq_intCast, Int.cast_natCast, hl0, zero_mul, add_zero] at he
  have := (u1.mul u2)
  rw [he] at this
  exact (isUnit_zero_iff.1 this).symm

end MockTheta.N77

end
