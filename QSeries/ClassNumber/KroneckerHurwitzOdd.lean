module

public import QSeries.ClassNumber.HeckeTrace
public import QSeries.ClassNumber.KroneckerHurwitz
import Mathlib.Tactic

/-!
# The Kronecker–Hurwitz class number relation for odd `M`

For odd `M ≥ 1`,
`Σ_{s² < M} H(M − s²) = σ(M)/3 − λ(M)/2 + [M = □]/6` (`sum_oddTraceSet_hurwitzH`), i.e.
`Σ_{s ∈ ℤ} H(M − s²) = σ(M)/3 − λ(M)/2` with `H(0) = −1/12` (`classSum_odd`).

The proof is elementary, after Popa–Zagier's proof of the Eichler–Selberg trace formula. Let
`τ_g = Σ_{det N = n, N ≡ g (mod 2)} T̃(N)` for the six classes `g ∈ SL₂(𝔽₂)`, with `T̃ = hk` the
Hecke element of `HeckeElement`.
* The two equations (16) give twelve linear relations between the `τ_g` and the residue sums of
  the auxiliary elements `F`, `G`, `T₁`, `J` (`relF`, `relG`).
* Relation (A) of `HeckeTrace` gives `τ_I + τ_T − τ_S − τ_V = 2σ(n)` (`detSum_hk_even`).
* The decomposition `T̃ = −E + H + (coboundaries)` (`relE`) with `E = 2·tw` and the
  Kronecker–Hurwitz relation for `4n` (via `hrSum_eq`) give `Σ_g τ_g = −2σ(n)`.
These relations force `τ_I = σ(n)/3` (`tauI_eq`). On the other hand
`τ_I = −4 Σ_{N ≡ I} tw(N) + Σ_{ad = n, a < d} (d − a) + [n = □]/3`, and the matrices
`N ≡ I (mod 2)` with reduced form are the `[[s − B, −2C], [2A, s + B]]` with `[A, B, C]` reduced
of discriminant `s² − n`, so `Σ_{s² < n} H(n − s²) = 2 Σ_{N ≡ I} tw(N)`.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace QSeries.ClassNumber

open QSeries.Arithmetic.BQF

/-! ## The auxiliary elements as functions of matrices -/

/-- `T₁`, `J`, `E`, `H`, `X`, `Y`, `Z` and `tw` (all symmetrised) as functions of matrices. -/
def fT1 (N : Mat4) : ℚ := fn4 (symm4 pzT1) N
def fJ (N : Mat4) : ℚ := fn4 (symm4 pzJ) N
def fE (N : Mat4) : ℚ := fn4 (symm4 pzE) N
def fH (N : Mat4) : ℚ := fn4 (symm4 pzH) N
def fX (N : Mat4) : ℚ := fn4 (symm4 pzX) N
def fY (N : Mat4) : ℚ := fn4 (symm4 pzY) N
def fZ (N : Mat4) : ℚ := fn4 (symm4 pzZ) N
def ftw (N : Mat4) : ℚ := fn4 (symm4 triW) N

lemma hk_eq_F (N : Mat4) :
    hk N = -fF N - fF (eF1 N) - fF (eF2 N) + fT1 N - fT1 (eRS N) := by
  obtain ⟨a, b, c, d⟩ := N
  exact heckeW_eq_F a b c d

lemma hk_eq_G (N : Mat4) :
    hk N = -fG N - fG (eG1 N) + fT1 N - fT1 (eRUi N) + 12⁻¹ * (fJ N - fJ (eRUi N)) := by
  obtain ⟨a, b, c, d⟩ := N
  dsimp only [hk, fG, fT1, fJ, fn4, eG1, eRUi, mkE, Equiv.coe_fn_mk]
  rw [heckeW_eq_G]
  ring

lemma hk_eq_E (N : Mat4) : hk N = -fE N + fH N + fX N - fX (eX1 N) + fY N - fY (eY1 N) +
    fZ N - fZ (eY1 N) := by
  obtain ⟨a, b, c, d⟩ := N
  exact heckeW_eq_E a b c d

lemma fE_eq (N : Mat4) : fE N = ftw (eRefl N) + ftw (eConjS N) := by
  obtain ⟨a, b, c, d⟩ := N
  exact symm4_pzE_eq a b c d

section Rel

variable {n : ℤ}

/-- **The first equation (16), summed.** -/
lemma relF {P P1 P2 P3 : Mat4 → Prop} (h1 : ∀ N, P1 (eF1 N) ↔ P N)
    (h2 : ∀ N, P2 (eF2 N) ↔ P N) (h3 : ∀ N, P3 (eRS N) ↔ P N) :
    detSum n P hk = -detSum n P fF - detSum n P1 fF - detSum n P2 fF + detSum n P fT1 -
      detSum n P3 fT1 := by
  have hF := finDet_fF (n := n)
  have hT : FinDet n fT1 := finDet_T1
  have hF1 := hF.comp eF1 det_eF1
  have hF2 := hF.comp eF2 det_eF2
  have hT3 := hT.comp eRS det_eRS
  rw [detSum_congr fun N _ _ ↦ hk_eq_F N, detSum_sub (((hF.neg.sub hF1).sub hF2).add hT) hT3,
    detSum_add ((hF.neg.sub hF1).sub hF2) hT, detSum_sub (hF.neg.sub hF1) hF2,
    detSum_sub hF.neg hF1, detSum_neg, detSum_equiv eF1 det_eF1 h1,
    detSum_equiv eF2 det_eF2 h2, detSum_equiv eRS det_eRS h3]

/-- **The second equation (16), summed.** -/
lemma relG {P P1 P2 : Mat4 → Prop} (h1 : ∀ N, P1 (eG1 N) ↔ P N)
    (h2 : ∀ N, P2 (eRUi N) ↔ P N) :
    detSum n P hk = -detSum n P fG - detSum n P1 fG + detSum n P fT1 - detSum n P2 fT1 +
      12⁻¹ * (detSum n P fJ - detSum n P2 fJ) := by
  have hG := finDet_fG (n := n)
  have hT : FinDet n fT1 := finDet_T1
  have hJ : FinDet n fJ := finDet_J
  have hG1 := hG.comp eG1 det_eG1
  have hT2 := hT.comp eRUi det_eRUi
  have hJ2 := hJ.comp eRUi det_eRUi
  rw [detSum_congr fun N _ _ ↦ hk_eq_G N,
    detSum_add (((hG.neg.sub hG1).add hT).sub hT2) ((hJ.sub hJ2).const_mul _),
    detSum_const_mul, detSum_sub hJ hJ2, detSum_sub ((hG.neg.sub hG1).add hT) hT2,
    detSum_add (hG.neg.sub hG1) hT, detSum_sub hG.neg hG1, detSum_neg,
    detSum_equiv eG1 det_eG1 h1, detSum_equiv eRUi det_eRUi h2,
    detSum_equiv (f := fJ) eRUi det_eRUi h2]

/-- **Equation (14), summed** over a set invariant under `X ↦ SXS` and `X ↦ UXU⁻¹`. -/
lemma relE {P : Mat4 → Prop} (h1 : ∀ N, P (eX1 N) ↔ P N) (h2 : ∀ N, P (eY1 N) ↔ P N) :
    detSum n P hk = -detSum n P fE + detSum n P fH := by
  have hE : FinDet n fE := finDet_E
  have hH : FinDet n fH := finDet_H
  have hX : FinDet n fX := finDet_X
  have hY : FinDet n fY := finDet_Y
  have hZ : FinDet n fZ := finDet_Z
  have hX1 := hX.comp eX1 det_eX1
  have hY1 := hY.comp eY1 det_eY1
  have hZ1 := hZ.comp eY1 det_eY1
  rw [detSum_congr fun N _ _ ↦ hk_eq_E N,
    detSum_sub (((((hE.neg.add hH).add hX).sub hX1).add hY).sub hY1 |>.add hZ) hZ1,
    detSum_add (((((hE.neg.add hH).add hX).sub hX1).add hY).sub hY1) hZ,
    detSum_sub ((((hE.neg.add hH).add hX).sub hX1).add hY) hY1,
    detSum_add (((hE.neg.add hH).add hX).sub hX1) hY,
    detSum_sub ((hE.neg.add hH).add hX) hX1, detSum_add (hE.neg.add hH) hX,
    detSum_add hE.neg hH, detSum_neg, detSum_equiv eX1 det_eX1 h1,
    detSum_equiv eY1 det_eY1 h2, detSum_equiv (f := fZ) eY1 det_eY1 h2]
  ring

/-- `Σ E = 2 Σ tw` over a set invariant under the reflection and `X ↦ S⁻¹XS`. -/
lemma detSum_fE {P : Mat4 → Prop} (h1 : ∀ N, P (eRefl N) ↔ P N)
    (h2 : ∀ N, P (eConjS N) ↔ P N) : detSum n P fE = 2 * detSum n P ftw := by
  have hT : FinDet n ftw := finDet_tw
  rw [detSum_congr fun N _ _ ↦ fE_eq N,
    detSum_add (hT.comp eRefl det_eRefl) (hT.comp eConjS det_eConjS),
    detSum_equiv eRefl det_eRefl h1, detSum_equiv eConjS det_eConjS h2]
  ring

/-- `Σ f̂ = 2 Σ f` over a set invariant under `N ↦ −N`. -/
lemma detSum_symm4 {P : Mat4 → Prop} (f : ℤ → ℤ → ℤ → ℤ → ℚ) (hf : FinDet n (fn4 f))
    (h : ∀ N, P (eNeg N) ↔ P N) : detSum n P (fn4 (symm4 f)) = 2 * detSum n P (fn4 f) := by
  have e : ∀ N, fn4 (symm4 f) N = fn4 f N + fn4 f (eNeg N) := fun _ ↦ rfl
  rw [detSum_congr fun N _ _ ↦ e N, detSum_add hf (hf.comp eNeg det_eNeg),
    detSum_equiv eNeg det_eNeg h]
  ring

end Rel

/-! ## Residue classes modulo 2 -/

/-- `N ≡ [[p, q], [r, s]] (mod 2)` (`p, q, r, s ∈ {0, 1}`). -/
def cls (p q r s : ℤ) (N : Mat4) : Prop :=
  N.1 % 2 = p ∧ N.2.1 % 2 = q ∧ N.2.2.1 % 2 = r ∧ N.2.2.2 % 2 = s

instance (p q r s : ℤ) : DecidablePred (cls p q r s) := fun _ ↦ by unfold cls; infer_instance

/-- Transfers of residue classes along the maps of `HeckeTrace`. -/
syntax "cls_tac" : tactic
macro_rules
  | `(tactic| cls_tac) => `(tactic|
      (rintro ⟨a, b, c, d⟩
       simp only [cls, eF1, eF2, eRS, eG1, eRUi, eX1, eY1, eRefl, eConjS, eNeg, eLSi, mkE,
         Equiv.coe_fn_mk]
       omega))

lemma FinDet.ite {n : ℤ} {f : Mat4 → ℚ} (hf : FinDet n f) (Q : Mat4 → Prop) [DecidablePred Q] :
    FinDet n fun N ↦ if Q N then f N else 0 :=
  hf.subset fun N hN ↦ ⟨hN.1, fun h ↦ hN.2 (by simp [h])⟩

lemma detSum_eq_ite {n : ℤ} {f : Mat4 → ℚ} (Q : Mat4 → Prop) [DecidablePred Q] :
    detSum n Q f = detSum n (fun _ ↦ True) (fun N ↦ if Q N then f N else 0) := by
  classical
  unfold detSum
  refine finsum_congr fun N ↦ ?_
  by_cases h1 : det4 N = n <;> by_cases h2 : Q N <;> simp [h1, h2]

/-- For odd `n`, a matrix of determinant `n` lies in exactly one of the six classes. -/
lemma ite_six {n : ℤ} (hn : n % 2 = 1) {N : Mat4} (hdet : det4 N = n) (x : ℚ) :
    (if cls 1 0 0 1 N then x else 0) + (if cls 1 1 0 1 N then x else 0) +
      (if cls 0 1 1 0 N then x else 0) + (if cls 1 1 1 0 N then x else 0) +
      (if cls 1 0 1 1 N then x else 0) + (if cls 0 1 1 1 N then x else 0) = x := by
  obtain ⟨a, b, c, d⟩ := N
  simp only [det4] at hdet
  have hm : (a % 2) * (d % 2) - (b % 2) * (c % 2) ≡ a * d - b * c [ZMOD 2] :=
    ((Int.mod_modEq a 2).mul (Int.mod_modEq d 2)).sub
      ((Int.mod_modEq b 2).mul (Int.mod_modEq c 2))
  rw [Int.ModEq, hdet, hn] at hm
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
  simp [cls, ha, hb, hc, hd] at hm ⊢

/-- For odd `n`, a sum over determinant `n` splits into the six residue classes. -/
lemma detSum_six {n : ℤ} (hn : n % 2 = 1) {f : Mat4 → ℚ} (hf : FinDet n f) :
    detSum n (fun _ ↦ True) f = detSum n (cls 1 0 0 1) f + detSum n (cls 1 1 0 1) f +
      detSum n (cls 0 1 1 0) f + detSum n (cls 1 1 1 0) f + detSum n (cls 1 0 1 1) f +
      detSum n (cls 0 1 1 1) f := by
  classical
  simp only [detSum_eq_ite (f := f) (cls _ _ _ _)]
  rw [← detSum_add (hf.ite _) (hf.ite _), ← detSum_add ((hf.ite _).add (hf.ite _)) (hf.ite _),
    ← detSum_add (((hf.ite _).add (hf.ite _)).add (hf.ite _)) (hf.ite _),
    ← detSum_add ((((hf.ite _).add (hf.ite _)).add (hf.ite _)).add (hf.ite _)) (hf.ite _),
    ← detSum_add (((((hf.ite _).add (hf.ite _)).add (hf.ite _)).add (hf.ite _)).add
      (hf.ite _)) (hf.ite _)]
  exact detSum_congr fun N hN _ ↦ (ite_six hn hN (f N)).symm

lemma detSum_ite_pos {n : ℤ} {P Q : Mat4 → Prop} [DecidablePred Q] {f : Mat4 → ℚ}
    (h : ∀ N, P N → Q N) : detSum n P (fun N ↦ if Q N then f N else 0) = detSum n P f :=
  detSum_congr fun N _ hN ↦ if_pos (h N hN)

lemma detSum_ite_neg {n : ℤ} {P Q : Mat4 → Prop} [DecidablePred Q] {f : Mat4 → ℚ}
    (h : ∀ N, P N → ¬Q N) : detSum n P (fun N ↦ if Q N then f N else 0) = 0 :=
  detSum_eq_zero fun N _ hN ↦ if_neg (h N hN)

/-- `Σ_{c even} T̃ = τ_I + τ_T`. -/
lemma detSum_c_even {n : ℤ} (hn : n % 2 = 1) :
    detSum n (fun N ↦ 2 ∣ N.2.2.1) hk = detSum n (cls 1 0 0 1) hk + detSum n (cls 1 1 0 1) hk := by
  rw [detSum_eq_ite, detSum_six hn (finDet_hk.ite _),
    detSum_ite_pos fun N (h : cls 1 0 0 1 N) ↦ by unfold cls at h; omega,
    detSum_ite_pos fun N (h : cls 1 1 0 1 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 0 1 1 0 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 1 1 1 0 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 1 0 1 1 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 0 1 1 1 N) ↦ by unfold cls at h; omega]
  ring

/-- `Σ_{a even} T̃ = τ_S + τ_V`. -/
lemma detSum_a_even {n : ℤ} (hn : n % 2 = 1) :
    detSum n (fun N ↦ 2 ∣ N.1) hk = detSum n (cls 0 1 1 0) hk + detSum n (cls 0 1 1 1) hk := by
  rw [detSum_eq_ite, detSum_six hn (finDet_hk.ite _),
    detSum_ite_neg fun N (h : cls 1 0 0 1 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 1 1 0 1 N) ↦ by unfold cls at h; omega,
    detSum_ite_pos fun N (h : cls 0 1 1 0 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 1 1 1 0 N) ↦ by unfold cls at h; omega,
    detSum_ite_neg fun N (h : cls 1 0 1 1 N) ↦ by unfold cls at h; omega,
    detSum_ite_pos fun N (h : cls 0 1 1 1 N) ↦ by unfold cls at h; omega]
  ring

/-! ## The `tw`- and `H`-sums -/

/-- A half-reduced matrix of determinant `n` lies in the box `[−3n, 3n]⁴`. -/
lemma tw_mem_matSet {n : ℕ} {N : Mat4} (hdet : det4 N = n) (h : tw N ≠ 0) : N ∈ matSet n := by
  obtain ⟨a, b, c, d⟩ := N
  obtain ⟨h1, h2, h3, h4⟩ := triW_ne_zero h
  simp only [det4] at hdet
  have hn4 : 4 * (n : ℤ) = (a + d) ^ 2 - (d - a) ^ 2 - 4 * b * c := by rw [← hdet]; ring
  have hx : (d - a) ^ 2 ≤ c ^ 2 := by nlinarith
  have hbc : c * c ≤ -b * c := by nlinarith
  have hy : (a + d) ^ 2 + 3 * c ^ 2 ≤ 4 * n := by nlinarith
  have hc : c ≤ c ^ 2 := Int.le_self_sq c
  have hy1 : a + d ≤ (a + d) ^ 2 := Int.le_self_sq _
  have hy2 : -(a + d) ≤ (a + d) ^ 2 := by nlinarith [Int.le_self_sq (-(a + d))]
  have hb1 : -b ≤ -b * c := by nlinarith
  have hb2 : 4 * (-b * c) ≤ 4 * n + c ^ 2 := by nlinarith
  rw [mem_matSet, mem_box]
  refine ⟨?_, hdet⟩
  simp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> nlinarith

lemma finDet_twf {n : ℤ} : FinDet n (fn4 triW) :=
  finDet_of_box (4 * n) fun N h1 h2 ↦ by
    obtain ⟨a, b, c, d⟩ := N; exact triW_mem_box h1 h2

/-- `Σ_{det N = n, P N} tw(N)` as a sum over `matSet n`. -/
lemma detSum_tw {n : ℕ} (P : Mat4 → Prop) [DecidablePred P] :
    detSum n P (fn4 triW) = ∑ N ∈ matSet n, if P N then tw N else 0 := by
  rw [detSum_eq_sum (f := fn4 triW) (matSet n) fun N h1 _ h3 ↦ tw_mem_matSet h1 h3, sum_filter]
  refine sum_congr rfl fun N hN ↦ ?_
  have hd := (mem_matSet.mp hN).2
  by_cases hP : P N <;> simp [hP, hd, tw, fn4]

/-- The `H`-sum over the divisor pairs `qp = n`: the matrices `[[q, b], [0, p]]`. -/
lemma detSum_pzH {n : ℕ} (hn : 0 < n) (P : Mat4 → Prop) [DecidablePred P] :
    detSum n P (fn4 pzH) = ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Icc (0 : ℤ) n,
      if P ((x.1 : ℤ), b, 0, (x.2 : ℤ)) then pzW3 ((x.1 : ℤ) - x.2) (-b) 0 else 0 := by
  set φ : (ℕ × ℕ) × ℤ → Mat4 := fun y ↦ ((y.1.1 : ℤ), y.2, 0, (y.1.2 : ℤ))
  have hφ : Set.InjOn φ (n.divisorsAntidiagonal ×ˢ Icc (0 : ℤ) n : Finset _) := by
    rintro ⟨⟨q, p⟩, b⟩ - ⟨⟨q', p'⟩, b'⟩ - h
    simp only [φ, Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    rfl
  have hs : ∀ N, det4 N = n → P N → fn4 pzH N ≠ 0 →
      N ∈ (n.divisorsAntidiagonal ×ˢ Icc (0 : ℤ) n).image φ := by
    rintro ⟨a, b, c, d⟩ hdet - h
    simp only [fn4, pzH] at h
    by_cases h0 : c = 0 ∧ 0 < a
    · rw [if_pos h0] at h
      obtain ⟨h1, h2⟩ := pzW3_ne_zero h
      obtain ⟨rfl, ha⟩ := h0
      simp only [det4, mul_zero, sub_zero] at hdet
      have hd : 0 < d := by
        by_contra hd; push_neg at hd
        have : a * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hd
        omega
      have hdn : d ≤ n := by nlinarith
      rw [mem_image]
      refine ⟨⟨(a.toNat, d.toNat), b⟩, ?_, ?_⟩
      · rw [mem_product, Nat.mem_divisorsAntidiagonal, mem_Icc]
        refine ⟨⟨?_, hn.ne'⟩, by omega, by omega⟩
        have : ((a.toNat * d.toNat : ℕ) : ℤ) = a * d := by
          push_cast; rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le]
        exact_mod_cast this.trans hdet
      · show ((a.toNat : ℤ), b, 0, (d.toNat : ℤ)) = (a, b, 0, d)
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le]
    · rw [if_neg h0] at h; exact absurd rfl h
  rw [detSum_eq_sum _ hs, sum_filter, sum_image hφ, sum_product]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hq : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hx; omega
  have hdet : det4 (φ (x, b)) = n := by
    simp only [φ, det4, mul_zero, sub_zero]; exact_mod_cast hx.1
  by_cases hP : P (φ (x, b))
  · rw [if_pos ⟨hdet, hP⟩]
    simp only [φ] at hP ⊢
    rw [if_pos hP]
    simp [fn4, pzH, hq]
  · rw [if_neg fun h ↦ hP h.2]
    simp only [φ] at hP
    rw [if_neg hP]

/-- The root sum: `Σ_{0 ≤ b ≤ n} pzW3(q − p, −b, 0) = rootVal q p` for `p ≤ n`. -/
lemma sum_pzW3_root {n q p : ℕ} (hpn : p ≤ n) :
    ∑ b ∈ Icc (0 : ℤ) n, pzW3 ((q : ℤ) - p) (-b) 0 = rootVal q p := by
  unfold rootVal
  rcases lt_trichotomy q p with h | h | h
  · rw [if_pos h, ← sum_subset (s₁ := Icc (0 : ℤ) (p - q)) (fun b hb ↦ by
        simp only [mem_Icc] at hb ⊢; omega) fun b hb hb' ↦ by
        simp only [mem_Icc] at hb hb'; unfold pzW3; rw [if_neg (by omega)],
      sum_Icc_ends _ (by omega), sum_Ioo_const _ (by omega) 1 fun b h1 h2 ↦ by
        unfold pzW3; pz_tac]
    unfold pzW3
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    push_cast; ring
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, sum_eq_single_of_mem (0 : ℤ) (by simp) fun b hb hb0 ↦ by
      simp only [mem_Icc] at hb; unfold pzW3; rw [if_neg (by omega)]]
    unfold pzW3; norm_num
  · rw [if_neg (by omega), if_neg (by omega)]
    refine sum_eq_zero fun b hb ↦ ?_
    simp only [mem_Icc] at hb
    unfold pzW3; rw [if_neg (by omega)]

/-- The root sum over even `b`, for odd `q`, `p`. -/
def halfVal (q p : ℕ) : ℚ := if q < p then ((p : ℚ) - q) / 2 else if q = p then 1 / 6 else 0

lemma sum_pzW3_half {n q p : ℕ} (hpn : p ≤ n) (hq : q % 2 = 1) (hp : p % 2 = 1) :
    ∑ b ∈ Icc (0 : ℤ) n, (if b % 2 = 0 then pzW3 ((q : ℤ) - p) (-b) 0 else 0) =
      halfVal q p := by
  unfold halfVal
  rcases lt_trichotomy q p with h | h | h
  · set m : ℤ := ((p : ℤ) - q) / 2 with hm
    have hm2 : 2 * m = p - q := by omega
    rw [if_pos h, ← sum_filter,
      ← sum_subset (s₁ := (Icc (0 : ℤ) m).image (2 * ·)) (fun b hb ↦ by
        rw [mem_image] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        simp only [mem_Icc] at hk
        simp only [mem_filter, mem_Icc]; omega) fun b hb hb' ↦ by
        simp only [mem_filter, mem_Icc] at hb
        unfold pzW3
        rw [if_neg]
        intro h'
        apply hb'
        rw [mem_image]
        exact ⟨b / 2, by simp only [mem_Icc]; omega, by omega⟩,
      sum_image fun x _ y _ h ↦ by simpa using h,
      sum_Icc_ends _ (by omega), sum_Ioo_const _ (by omega) 1 fun b h1 h2 ↦ by
        unfold pzW3; pz_tac]
    unfold pzW3
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    have : ((m : ℚ)) = ((p : ℚ) - q) / 2 := by
      have : ((2 * m : ℤ) : ℚ) = ((p - q : ℤ) : ℚ) := by rw [hm2]
      push_cast at this; linarith
    push_cast; rw [this]; ring
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, sum_eq_single_of_mem (0 : ℤ) (by simp) fun b hb hb0 ↦ by
      simp only [mem_Icc] at hb; unfold pzW3; split_ifs <;> first | rfl | (exfalso; omega)]
    unfold pzW3; norm_num
  · rw [if_neg (by omega), if_neg (by omega)]
    refine sum_eq_zero fun b hb ↦ ?_
    simp only [mem_Icc] at hb
    unfold pzW3; split_ifs <;> first | rfl | (exfalso; omega)

lemma finDet_pzH {n : ℤ} : FinDet n (fn4 pzH) :=
  finDet_of_box (4 * n) fun N h1 h2 ↦ by
    obtain ⟨a, b, c, d⟩ := N; exact pzH_mem_box h1 h2

lemma mem_antidiag_pos {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal) :
    0 < x.1 ∧ 0 < x.2 ∧ x.2 ≤ n := by
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hx; omega
  have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hx; omega
  exact ⟨h1, h2, hx.1 ▸ Nat.le_mul_of_pos_left _ h1⟩

/-- `Σ_{qp = n} q = σ(n)`, with the terms `q < p`, `q = p`, `q > p` regrouped. -/
lemma sum_antidiag_lt {n : ℕ} :
    ∑ x ∈ n.divisorsAntidiagonal, ((if x.1 < x.2 then ((x.1 : ℚ) + x.2) else 0) +
      if x.1 = x.2 then (x.1 : ℚ) else 0) = σ 1 n := by
  have hsw : ∑ x ∈ n.divisorsAntidiagonal, (if x.1 < x.2 then (x.2 : ℚ) else 0) =
      ∑ x ∈ n.divisorsAntidiagonal, (if x.2 < x.1 then (x.1 : ℚ) else 0) := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro x hx; simpa using Nat.swap_mem_divisorsAntidiagonal.mpr hx
    · intro x hx; simpa using Nat.swap_mem_divisorsAntidiagonal.mpr hx
    · intro x _; simp
    · intro x _; simp
    · intro x _; simp
  have hs : (σ 1 n : ℚ) = ∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℚ) := by
    rw [sigma_one_apply, Nat.cast_sum, Nat.sum_divisorsAntidiagonal (fun q _ ↦ (q : ℚ))]
  rw [hs]
  have e : ∀ x : ℕ × ℕ, ((if x.1 < x.2 then ((x.1 : ℚ) + x.2) else 0) +
      if x.1 = x.2 then (x.1 : ℚ) else 0) = (if x.1 < x.2 then (x.1 : ℚ) else 0) +
      (if x.1 < x.2 then (x.2 : ℚ) else 0) + if x.1 = x.2 then (x.1 : ℚ) else 0 := by
    intro x; split_ifs <;> ring
  rw [sum_congr rfl fun x _ ↦ e x, sum_add_distrib, sum_add_distrib, hsw, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases lt_trichotomy x.1 x.2 with h | h | h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_pos h, if_neg (by omega)]; ring

/-- `Σ_{qp = n} (2·rootVal − 4·gVal) = −2σ(n)`. -/
lemma sum_root_gVal (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (2 * rootVal x.1 x.2 - 4 * gVal x.1 x.2) = -2 * σ 1 n := by
  rw [← sum_antidiag_lt, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold rootVal gVal
  split_ifs <;> first | omega | ring

/-- `Σ_{qp = n} 2·halfVal = σ(n) − λ(n) + [n = □]/3`. -/
lemma sum_halfVal {n : ℕ} (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, 2 * halfVal x.1 x.2 =
      σ 1 n - lamMin n + (if IsSquare n then 1 / 3 else 0) := by
  have hs : (σ 1 n : ℚ) = ∑ x ∈ n.divisorsAntidiagonal, (x.2 : ℚ) := by
    rw [sigma_one_apply, Nat.cast_sum, Nat.sum_divisorsAntidiagonal' (fun _ p ↦ (p : ℚ))]
  have hl : (lamMin n : ℚ) = ∑ x ∈ n.divisorsAntidiagonal, ((min x.1 x.2 : ℕ) : ℚ) := by
    rw [lamMin, Nat.cast_sum, Nat.sum_divisorsAntidiagonal (fun q p ↦ ((min q p : ℕ) : ℚ))]
  have hd := sum_antidiag_diag n hn
  have e : (if IsSquare n then (1 / 3 : ℚ) else 0) =
      (1 / 3) * ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = x.2 then (1 : ℚ) else 0) := by
    rw [hd]; split_ifs <;> ring
  rw [hs, hl, e, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold halfVal
  rcases lt_trichotomy x.1 x.2 with h | h | h
  · rw [if_pos h, if_neg h.ne, min_eq_left h.le]; ring
  · rw [if_neg (by omega), if_pos h, if_pos h, h, min_self]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), min_eq_right h.le]; ring

/-! ## The residue sums of `T̃` -/

/-- **The total sum.** `Σ_{det N = n} T̃(N) = −2σ(n)` for `n ≥ 1` (from (14) and the
Kronecker–Hurwitz relation for `4n` in the form `hrSum_eq`). -/
theorem detSum_hk_total {n : ℕ} (hn : 0 < n) :
    detSum n (fun _ ↦ True) hk = -2 * σ 1 n := by
  have h1 : detSum (n : ℤ) (fun _ ↦ True) ftw = 2 * detSum n (fun _ ↦ True) (fn4 triW) :=
    detSum_symm4 triW finDet_twf fun _ ↦ Iff.rfl
  have h2 : detSum (n : ℤ) (fun _ ↦ True) fH = 2 * detSum n (fun _ ↦ True) (fn4 pzH) :=
    detSum_symm4 pzH finDet_pzH fun _ ↦ Iff.rfl
  rw [relE (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl), detSum_fE (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl),
    h1, h2, detSum_tw, detSum_pzH hn]
  simp only [if_true]
  have e : ∀ x ∈ n.divisorsAntidiagonal,
      ∑ b ∈ Icc (0 : ℤ) n, pzW3 ((x.1 : ℤ) - x.2) (-b) 0 = rootVal x.1 x.2 :=
    fun x hx ↦ sum_pzW3_root (mem_antidiag_pos hx).2.2
  rw [← hrSum, hrSum_eq n hn, sum_congr rfl e, ← sum_root_gVal n, sum_sub_distrib, ← mul_sum,
    ← mul_sum]
  ring

/-- **The class `I`.** `τ_I = −4 Σ_{N ≡ I} tw(N) + Σ_{qp = n} 2·halfVal(q, p)` for odd `n`. -/
theorem detSum_hk_I {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    detSum n (cls 1 0 0 1) hk = -4 * ∑ N ∈ matSet n, (if cls 1 0 0 1 N then tw N else 0) +
      ∑ x ∈ n.divisorsAntidiagonal, 2 * halfVal x.1 x.2 := by
  have h1 : detSum (n : ℤ) (cls 1 0 0 1) ftw = 2 * detSum n (cls 1 0 0 1) (fn4 triW) :=
    detSum_symm4 triW finDet_twf (by cls_tac)
  have h2 : detSum (n : ℤ) (cls 1 0 0 1) fH = 2 * detSum n (cls 1 0 0 1) (fn4 pzH) :=
    detSum_symm4 pzH finDet_pzH (by cls_tac)
  have e : ∀ x ∈ n.divisorsAntidiagonal, (∑ b ∈ Icc (0 : ℤ) n,
      if cls 1 0 0 1 ((x.1 : ℤ), b, 0, (x.2 : ℤ)) then pzW3 ((x.1 : ℤ) - x.2) (-b) 0 else 0) =
      halfVal x.1 x.2 := by
    intro x hx
    have hx' := hx
    rw [Nat.mem_divisorsAntidiagonal] at hx'
    have hpq : Odd (x.1 * x.2) := by rw [hx'.1]; exact Nat.odd_iff.mpr hodd
    obtain ⟨hq, hp⟩ := Nat.odd_mul.mp hpq
    rw [Nat.odd_iff] at hq hp
    rw [← sum_pzW3_half (mem_antidiag_pos hx).2.2 hq hp]
    refine sum_congr rfl fun b _ ↦ if_congr ?_ rfl rfl
    simp only [cls]
    omega
  rw [relE (by cls_tac) (by cls_tac), detSum_fE (by cls_tac) (by cls_tac), h1, h2, detSum_tw,
    detSum_pzH hn, sum_congr rfl e, ← mul_sum]
  ring

/-- **`τ_I = σ(n)/3`** for odd `n ≥ 1`: the residue-class relations of the two equations (16),
relation (A) and the total sum determine it. -/
theorem tauI_eq {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    detSum n (cls 1 0 0 1) hk = σ 1 n / 3 := by
  have hn' : (n : ℤ) % 2 = 1 := by omega
  have rFI := relF (n := n) (P := cls 1 0 0 1) (P1 := cls 1 0 1 1) (P2 := cls 1 1 1 0)
    (P3 := cls 0 1 1 0) (by cls_tac) (by cls_tac) (by cls_tac)
  have rGI := relG (n := n) (P := cls 1 0 0 1) (P1 := cls 1 1 0 1) (P2 := cls 0 1 1 1)
    (by cls_tac) (by cls_tac)
  have rFT := relF (n := n) (P := cls 1 1 0 1) (P1 := cls 1 0 0 1) (P2 := cls 1 0 1 1)
    (P3 := cls 1 1 1 0) (by cls_tac) (by cls_tac) (by cls_tac)
  have rGT := relG (n := n) (P := cls 1 1 0 1) (P1 := cls 1 1 1 0) (P2 := cls 1 0 1 1)
    (by cls_tac) (by cls_tac)
  have rFS := relF (n := n) (P := cls 0 1 1 0) (P1 := cls 0 1 1 1) (P2 := cls 1 1 0 1)
    (P3 := cls 1 0 0 1) (by cls_tac) (by cls_tac) (by cls_tac)
  have rGS := relG (n := n) (P := cls 0 1 1 0) (P1 := cls 0 1 1 1) (P2 := cls 1 1 0 1)
    (by cls_tac) (by cls_tac)
  have rFU := relF (n := n) (P := cls 1 1 1 0) (P1 := cls 0 1 1 0) (P2 := cls 0 1 1 1)
    (P3 := cls 1 1 0 1) (by cls_tac) (by cls_tac) (by cls_tac)
  have rGU := relG (n := n) (P := cls 1 1 1 0) (P1 := cls 0 1 1 0) (P2 := cls 1 0 0 1)
    (by cls_tac) (by cls_tac)
  have rFR := relF (n := n) (P := cls 1 0 1 1) (P1 := cls 1 1 1 0) (P2 := cls 0 1 1 0)
    (P3 := cls 0 1 1 1) (by cls_tac) (by cls_tac) (by cls_tac)
  have rGR := relG (n := n) (P := cls 1 0 1 1) (P1 := cls 1 0 0 1) (P2 := cls 0 1 1 0)
    (by cls_tac) (by cls_tac)
  have rFV := relF (n := n) (P := cls 0 1 1 1) (P1 := cls 1 1 0 1) (P2 := cls 1 0 0 1)
    (P3 := cls 1 0 1 1) (by cls_tac) (by cls_tac) (by cls_tac)
  have rGV := relG (n := n) (P := cls 0 1 1 1) (P1 := cls 1 0 1 1) (P2 := cls 1 1 1 0)
    (by cls_tac) (by cls_tac)
  have rA := detSum_hk_even hn (Nat.odd_iff.mpr hodd)
  rw [detSum_c_even hn', detSum_a_even hn'] at rA
  have rT := detSum_hk_total hn
  rw [detSum_six hn' finDet_hk] at rT
  linarith

/-! ## Reduced forms and the class `I` -/

/-- Within the class `I`: the reduced forms with `B ≥ 0` plus the reflections of those with
`B < 0` give twice the `χ⁻`-weight. -/
theorem sum_redW_I (n : ℕ) : ∑ N ∈ matSet n, (if cls 1 0 0 1 N then redW N else 0) =
    2 * ∑ N ∈ matSet n, (if cls 1 0 0 1 N then tw N else 0) := by
  have hsplit : ∑ N ∈ matSet n, (if cls 1 0 0 1 N then redW N else 0) =
      ∑ N ∈ matSet n, (if 0 ≤ N.2.2.2 - N.1 then (if cls 1 0 0 1 N then redW N else 0) else 0) +
        ∑ N ∈ matSet n,
          (if N.2.2.2 - N.1 < 0 then (if cls 1 0 0 1 N then redW N else 0) else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun N _ ↦ by split_ifs <;> first | omega | simp
  have hrefl : ∑ N ∈ matSet n,
      (if N.2.2.2 - N.1 < 0 then (if cls 1 0 0 1 N then redW N else 0) else 0) =
      ∑ N ∈ matSet n, (if 0 < N.2.2.2 - N.1 then
        (if cls 1 0 0 1 N then redW (refl4 N) else 0) else 0) := by
    refine sum_nbij' refl4 refl4 ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hN
      rw [mem_matSet, mem_box] at hN ⊢
      dsimp only [refl4, det4] at hN ⊢
      exact ⟨by omega, by rw [← hN.2]; ring⟩
    · rintro ⟨a, b, c, d⟩ hN
      rw [mem_matSet, mem_box] at hN ⊢
      dsimp only [refl4, det4] at hN ⊢
      exact ⟨by omega, by rw [← hN.2]; ring⟩
    · rintro ⟨a, b, c, d⟩ _; simp [refl4]
    · rintro ⟨a, b, c, d⟩ _; simp [refl4]
    · rintro ⟨a, b, c, d⟩ _
      have h1 : cls 1 0 0 1 (refl4 (a, b, c, d)) ↔ cls 1 0 0 1 (a, b, c, d) := by
        simp only [cls, refl4]; omega
      have h2 : (d - a < 0) ↔ (0 < -d - -a) := by omega
      dsimp only [refl4] at h1 ⊢
      simp only [neg_neg, h1]
      exact if_congr h2 rfl rfl
  rw [hsplit, hrefl, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun N _ ↦ ?_
  obtain ⟨a, b, c, d⟩ := N
  by_cases h : cls 1 0 0 1 (a, b, c, d)
  · simp only [if_pos h]
    exact redW_add_refl a b c d
  · simp only [if_neg h, ite_self, mul_zero, add_zero]

/-- `redW` of `[[s − B, −2C], [2A, s + B]]`: the weight of `[A, B, C]` if it is reduced. -/
lemma redW_dbl (s A B C : ℤ) : redW (s - B, -2 * C, 2 * A, s + B) =
    if 0 < A ∧ |B| ≤ A ∧ A ≤ C ∧ ((|B| = A ∨ A = C) → 0 ≤ B) then formWeight (A, B, C)
    else 0 := by
  have e1 : s + B - (s - B) = 2 * B := by ring
  have e2 : -(-2 * C) = 2 * C := by ring
  have e3 : |2 * B| = 2 * |B| := by rw [abs_mul, abs_two]
  rw [redW]
  simp only [IsRedN, formOf, formWeight, e1, e2, e3]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `s ∈ ℤ` with `s² < n`. -/
def oddTraceSet (n : ℕ) : Finset ℤ := (Icc (-(n : ℤ)) n).filter fun s ↦ s ^ 2 < n

/-- **Forms versus matrices in the class `I`.** For odd `n`, `Σ_{s² < n} H(n − s²)` counts the
matrices `N ≡ I (mod 2)` of determinant `n` with reduced form: `[A, B, C]` of discriminant
`s² − n` corresponds to `[[s − B, −2C], [2A, s + B]]`. -/
theorem sum_oddTraceSet_eq {n : ℕ} (hodd : n % 2 = 1) :
    ∑ s ∈ oddTraceSet n, hurwitzH ((n : ℤ) - s ^ 2).toNat =
      ∑ N ∈ matSet n, (if cls 1 0 0 1 N then redW N else 0) := by
  have hpos : ∀ s ∈ oddTraceSet n, 0 < ((n : ℤ) - s ^ 2).toNat := by
    intro s hs
    simp only [oddTraceSet, mem_filter] at hs
    omega
  have hcast : ∀ s ∈ oddTraceSet n, ((((n : ℤ) - s ^ 2).toNat : ℕ) : ℤ) = n - s ^ 2 := by
    intro s hs
    have := hpos s hs
    omega
  have hn2 : ∀ s B A C : ℤ, (n : ℤ) = (s - B) * (s + B) + 4 * A * C → (s - B) % 2 = 1 := by
    intro s B A C h
    rcases Int.emod_two_eq_zero_or_one (s - B) with h0 | h0
    · exfalso
      have hev : Even ((n : ℤ)) := by
        rw [h]
        exact (Even.mul_right (Int.even_iff.mpr h0) _).add ⟨2 * A * C, by ring⟩
      have : ¬Even (n : ℤ) := by rw [Int.not_even_iff_odd, Int.odd_iff]; omega
      exact this hev
    · exact h0
  rw [sum_congr rfl fun s hs ↦ hurwitzH_of_pos (hpos s hs), sum_sigma']
  refine sum_bij_ne_zero (fun x _ _ ↦ ((x.1 - x.2.2.1, -2 * x.2.2.2, 2 * x.2.1, x.1 + x.2.2.1) :
    Mat4)) ?_ ?_ ?_ ?_
  · rintro ⟨s, A, B, C⟩ hx _
    rw [mem_sigma] at hx
    obtain ⟨hs, hf⟩ := hx
    have hD := hcast s hs
    obtain ⟨hdisc, hB, hAC, -⟩ := (mem_red (hpos s hs) _).mp hf
    simp only at hdisc hB hAC
    rw [hD] at hdisc
    have hs' := hs
    simp only [oddTraceSet, mem_filter, mem_Icc] at hs'
    have hA : 0 < A := by
      rcases (abs_nonneg B).lt_or_eq with h | h
      · linarith
      · have hB0 : B = 0 := abs_eq_zero.mp h.symm
        subst hB0
        nlinarith
    have hB' := abs_le.mp hB
    have h3A : 3 * (A * A) ≤ n := by nlinarith
    have hAn : A ≤ n := by nlinarith
    have hCn : 2 * C ≤ n := by nlinarith
    rw [mem_matSet, mem_box]
    dsimp only [det4]
    refine ⟨?_, by linear_combination (-1 : ℤ) * hdisc⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> omega
  · rintro ⟨s, A, B, C⟩ _ _ ⟨s', A', B', C'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : s = s' := by omega
    have e2 : B = B' := by omega
    have e3 : C = C' := by omega
    have e4 : A = A' := by omega
    subst e1 e2 e3 e4
    rfl
  · rintro ⟨a, b, c, d⟩ hN h
    have hcl : cls 1 0 0 1 (a, b, c, d) := by
      by_contra h0; exact h (by simp [h0])
    have hr : IsRedN (a, b, c, d) := by
      by_contra h0; exact h (by simp [redW, h0])
    rw [mem_matSet] at hN
    obtain ⟨-, hdet⟩ := hN
    simp only [cls] at hcl
    obtain ⟨s, B, A, C, rfl, rfl, rfl, rfl⟩ : ∃ s B A C : ℤ,
        a = s - B ∧ b = -2 * C ∧ c = 2 * A ∧ d = s + B :=
      ⟨(a + d) / 2, (d - a) / 2, c / 2, -b / 2, by omega, by omega, by omega, by omega⟩
    simp only [det4] at hdet
    obtain ⟨hc, hBA, hAC, hbd⟩ := hr
    simp only at hc hBA hAC hbd
    have e1 : s + B - (s - B) = 2 * B := by ring
    have e3 : |2 * B| = 2 * |B| := by rw [abs_mul, abs_two]
    rw [e1, e3] at hBA hbd
    have hB' := abs_le.mp (show |B| ≤ A by omega)
    have hD : 0 < (n : ℤ) - s ^ 2 := by nlinarith
    have hsn : s ^ 2 < n := by omega
    have hs : s ∈ oddTraceSet n := by
      simp only [oddTraceSet, mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, hsn⟩ <;> nlinarith [Int.le_self_sq s, Int.le_self_sq (-s)]
    refine ⟨⟨s, (A, B, C)⟩, ?_, (formWeight_pos _).ne', rfl⟩
    rw [mem_sigma]
    refine ⟨hs, (mem_red (hpos s hs) _).mpr ⟨?_, by simp only; omega, by simp only; omega, ?_⟩⟩
    · simp only; rw [hcast s hs]; linear_combination (-1 : ℤ) * hdet
    · simp only; intro h'; have := hbd (by omega); omega
  · rintro ⟨s, A, B, C⟩ hx _
    rw [mem_sigma] at hx
    obtain ⟨hs, hf⟩ := hx
    have hD := hcast s hs
    obtain ⟨hdisc, hB, hAC, hbd⟩ := (mem_red (hpos s hs) _).mp hf
    simp only at hdisc hB hAC hbd
    rw [hD] at hdisc
    have hA : 0 < A := by
      rcases (abs_nonneg B).lt_or_eq with h | h
      · linarith
      · have hB0 : B = 0 := abs_eq_zero.mp h.symm
        subst hB0
        have := hpos s hs
        nlinarith
    have hcl : cls 1 0 0 1 (s - B, -2 * C, 2 * A, s + B) := by
      have := hn2 s B A C (by linear_combination hdisc)
      simp only [cls]; omega
    dsimp only
    rw [if_pos hcl, redW_dbl, if_pos ⟨hA, hB, hAC, hbd⟩]

/-- **The Kronecker–Hurwitz class number relation for odd `n`, strict form.** For odd `n ≥ 1`,
`Σ_{s² < n} H(n − s²) = σ(n)/3 − λ(n)/2 + [n = □]/6`. -/
theorem sum_oddTraceSet_hurwitzH {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    ∑ s ∈ oddTraceSet n, hurwitzH ((n : ℤ) - s ^ 2).toNat =
      σ 1 n / 3 - lamMin n / 2 + (if IsSquare n then 1 / 6 else 0) := by
  rw [sum_oddTraceSet_eq hodd, sum_redW_I]
  have h1 := tauI_eq hn hodd
  have h2 := detSum_hk_I hn hodd
  have h3 := sum_halfVal hn
  rw [h3] at h2
  split_ifs at h2 ⊢ <;> linarith

/-- The terms `s² = n` of `classSum n`: `classSum n = Σ_{s² < n} H(n − s²) − [n = □]/6`. -/
lemma classSum_eq_oddTraceSet {n : ℕ} (hn : 0 < n) :
    classSum n = ∑ s ∈ oddTraceSet n, hurwitzH ((n : ℤ) - s ^ 2).toNat +
      (if IsSquare n then -1 / 6 else 0) := by
  unfold classSum
  set r := n.sqrt with hr
  rw [← sum_filter_add_sum_filter_not (Icc (-(r : ℤ)) r) (fun s : ℤ ↦ s ^ 2 < (n : ℤ))]
  congr 1
  · have hset : (Icc (-(r : ℤ)) r).filter (fun s : ℤ ↦ s ^ 2 < (n : ℤ)) = oddTraceSet n := by
      ext t
      simp only [oddTraceSet, mem_filter, mem_Icc]
      constructor
      · rintro ⟨-, ht⟩
        refine ⟨⟨?_, ?_⟩, ht⟩ <;> nlinarith [Int.le_self_sq t, Int.le_self_sq (-t)]
      · rintro ⟨-, ht⟩
        refine ⟨?_, ht⟩
        have hle : t.natAbs ≤ r := by
          rw [hr, Nat.le_sqrt']
          have : ((t.natAbs ^ 2 : ℕ) : ℤ) = t ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
          omega
        omega
    rw [hset]
    refine sum_congr rfl fun t _ ↦ ?_
    congr 1
    have : ((t.natAbs ^ 2 : ℕ) : ℤ) = t ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
    generalize t.natAbs ^ 2 = k at this ⊢
    omega
  · have hval : ∀ s ∈ (Icc (-(r : ℤ)) r).filter (fun s : ℤ ↦ ¬s ^ 2 < (n : ℤ)),
        hurwitzH (n - s.natAbs ^ 2) = -1 / 12 := by
      intro s hs
      rw [mem_filter, mem_Icc] at hs
      have hle : s.natAbs ≤ r := by omega
      rw [hr, Nat.le_sqrt'] at hle
      have : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      rw [show n - s.natAbs ^ 2 = 0 by omega, hurwitzH_zero]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    split_ifs with hsq
    · obtain ⟨m, rfl⟩ := hsq
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hn
        · exact h
      have hrm : r = m := by rw [hr, Nat.sqrt_eq]
      have : (Icc (-(r : ℤ)) r).filter (fun s ↦ ¬s ^ 2 < ((m * m : ℕ) : ℤ)) =
          {(m : ℤ), -(m : ℤ)} := by
        ext s
        simp only [mem_filter, mem_Icc, mem_insert, mem_singleton, hrm]
        push_cast
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have h4 : s ^ 2 = (m : ℤ) ^ 2 := by nlinarith
          have h5 : (s - m) * (s + m) = 0 := by ring_nf; ring_nf at h4; linarith
          rcases mul_eq_zero.mp h5 with h | h
          · left; linarith
          · right; linarith
        · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by nlinarith⟩
      rw [this, card_pair (by omega)]
      norm_num
    · have : (Icc (-(r : ℤ)) r).filter (fun s : ℤ ↦ ¬s ^ 2 < (n : ℤ)) = ∅ := by
        ext s
        simp only [mem_filter, mem_Icc, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro hs h4
        have hle : s.natAbs ≤ r := by omega
        rw [hr, Nat.le_sqrt'] at hle
        have : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
        apply hsq
        refine ⟨s.natAbs, ?_⟩
        have h' : ((s.natAbs * s.natAbs : ℕ) : ℤ) = s ^ 2 := by
          rw [Nat.cast_mul, Int.natAbs_mul_self', sq]
        omega
      rw [this, card_empty]
      norm_num

/-- **The Kronecker–Hurwitz class number relation for odd `n`.** For odd `n ≥ 1`,
`Σ_{s ∈ ℤ} H(n − s²) = σ(n)/3 − λ(n)/2` (with `H(0) = −1/12`). -/
theorem classSum_odd {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    classSum n = σ 1 n / 3 - lamMin n / 2 := by
  rw [classSum_eq_oddTraceSet hn, sum_oddTraceSet_hurwitzH hn hodd]
  split_ifs <;> ring

end QSeries.ClassNumber
