module

public import QSeries.IndefTwo.ThetaHatLinLaws
public import QSeries.Indefinite.ThetaHatMoebius
import Mathlib.Tactic

/-!
# The direct Möbius law of the weight-2 completed theta function on `Γ₀(M)`

For even positive integers `N₁, N₂`, `c₁, c₂` in the negative cone, any direction `w` and the
weight-2 completed theta function `Θ̂_w(a, b; τ)` of `QSeries.IndefTwo.ThetaHatLin`, take the
characteristic `a = 0` and the `2`-torsion twist `b = ν = (ε₁/(2N₁), ε₂/(2N₂))` (`twistV`), so
that `e(B(r, ν)) = (−1)^{ε₁r₁ + ε₂r₂}` on `ℤ²`. We prove (`thetaHatLin_moebius_pos`): for every
`γ = (a b; c d) ∈ SL₂(ℤ)` with `c > 0` and `2N₁, 2N₂ ∣ c` (no condition on `b`, `d`),

  `Θ̂_w(0, ν; γτ) = (cτ + d)²·K·Θ̂_w(0, ν; τ)`,   `K = T₁·conj(T₂)/(c√(N₁N₂))`,
  `Tᵢ = Σ_{r mod c} e(aNᵢr²/(2c) + εᵢr/2)` (`twGauss`),

and `thetaHatLin_moebius` (`thetaHatLin_moebius_SL2` for `γ ∈ SL₂(ℤ)`, `τ ∈ ℍ`): the same for
every `γ` with `2N₁, 2N₂ ∣ c`, with the constant `moebK` (`K` for `c > 0`, `K(−γ)` for `c < 0`,
`1` for `c = 0`, where `Θ̂(0, ν; τ + m) = Θ̂(0, ν; τ)`, `thetaHatLin_add_int`). The evaluation of
`K` as a Jacobi symbol is in `QSeries.IndefTwo.MoebiusGauss`. The proof follows
`QSeries.Indefinite.ThetaHatMoebius`:

1. `γτ = a/c − 1/(c²w)`, `w = τ + d/c`; splitting `n = r + cm`, the twist is constant on the
   cosets and the term scales by `c` (`moeb2_coset_term`):
   `Θ̂(0, ν; a/c + z/c²) = c·Σ_r e((a/c)Q(r) + B(r, ν))·Θ̂((r/c), 0; z)`;
2. the S-law `thetaHatLin_S` at `w`, and `Θ̂(p, α; τ + t)` as a twisted series
   (`thetaHatLin_add_real`);
3. the coefficient of the term `p + n` factors into one-dimensional sums
   `Σ_{r mod c} e((aX² + 2VX + dV²)/(2Nc) + εr/2)`, `X = Nr`, which vanish unless `N ∣ V`
   (shift `r ↦ r + c/N`) and are `e(εV/(2N))·T` for `N ∣ V` (`moeb2_gauss_one`: completing the
   square with `ad − bc = 1`).
-/

@[expose] public section

noncomputable section

open Complex Real
open QSeries.Indefinite
open scoped MatrixGroups

namespace QSeries.IndefTwo

/-- The `2`-torsion twist `ν = (ε₁/(2N₁), ε₂/(2N₂))`: `e(B(r, ν)) = (−1)^{ε₁r₁ + ε₂r₂}`. -/
def twistV (N1 N2 : ℕ) (e1 e2 : ℤ) : ℝ × ℝ := ((e1 : ℝ) / (2 * N1), (e2 : ℝ) / (2 * N2))

/-- The twisted one-dimensional Gauss sum `Σ_{r mod C} e(aNr²/(2C) + εr/2)`. -/
def twGauss (N : ℕ) (a e : ℤ) (C : ℕ) : ℂ :=
  ∑ r : Fin C, moebE (((a * (N * (r : ℕ)) ^ 2 : ℤ) : ℝ) / (2 * N * C) + e * (r : ℕ) / 2)

lemma Bf_twistV (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (e1 e2 : ℤ) (r : ℝ × ℝ) :
    Bf N1 N2 r (twistV N1 N2 e1 e2) = e1 * r.1 / 2 - e2 * r.2 / 2 := by
  have h1 : (N1 : ℝ) ≠ 0 := NeZero.ne _
  have h2 : (N2 : ℝ) ≠ 0 := NeZero.ne _
  simp only [Bf, twistV]; field_simp

lemma Bf_zero_right (N1 N2 : ℝ) (r : ℝ × ℝ) : Bf N1 N2 r 0 = 0 := by simp [Bf]

/-- The term of `Θ̂_w(a, b)` is the untwisted term times `e(B(r, b))`. -/
lemma linTerm_eq_mul (N1 N2 : ℝ) (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) :
    linTerm N1 N2 w c1 c2 b τ r = linTerm N1 N2 w c1 c2 0 τ r * moebE (Bf N1 N2 r b) := by
  simp only [linTerm, Bf_zero_right, moebE]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one]

/-! ### Step 1: the cosets of `cℤ²` -/

lemma moeb2_coset_term (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1) (hN2 : Even N2)
    (w c1 c2 : ℝ × ℝ) (e1 e2 a : ℤ) (C : ℕ) (hC : 0 < C) (hCe : Even C) (z : ℂ) (j l : ℕ)
    (n : ℤ × ℤ) :
    linTerm N1 N2 w c1 c2 (twistV N1 N2 e1 e2)
        ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) (lpt 0 (n.1 * C + j, n.2 * C + l)) =
      C * moebE (a / C * Qf N1 N2 ((j : ℝ), (l : ℝ)) +
          Bf N1 N2 ((j : ℝ), (l : ℝ)) (twistV N1 N2 e1 e2)) *
        linTerm N1 N2 w c1 c2 0 z (lpt ((j : ℝ) / C, (l : ℝ) / C) n) := by
  have hN1r : (N1 : ℝ) ≠ 0 := NeZero.ne _
  have hN2r : (N2 : ℝ) ≠ 0 := NeZero.ne _
  have hCr : (C : ℝ) ≠ 0 := by positivity
  have hCp : (0 : ℝ) < C := by positivity
  have him : ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)).im = z.im / C ^ 2 := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, zero_add]
  set P := lpt (0 : ℝ × ℝ) (n.1 * C + j, n.2 * C + l)
  set P' := lpt ((j : ℝ) / C, (l : ℝ) / C) n
  have hB : ∀ c : ℝ × ℝ, Bf N1 N2 c P = C * Bf N1 N2 c P' := by
    intro c; simp only [P, P', Bf, lpt, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero]; push_cast; field_simp; ring
  have hB' : Bf N1 N2 P w = C * Bf N1 N2 P' w := by
    rw [Bf_comm, hB, Bf_comm]
  have hsq : √(z.im / C ^ 2) = √z.im / C := by
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hCp.le]
  have hrho : ∀ c : ℝ × ℝ, rhoC N1 N2 c (z.im / C ^ 2) P = rhoC N1 N2 c z.im P' := by
    intro c
    simp only [rhoC]
    congr 1
    rw [hsq, hB]
    field_simp
  have hg : ∀ c : ℝ × ℝ, gaussC N1 N2 w c (z.im / C ^ 2) P = gaussC N1 N2 w c z.im P' / C := by
    intro c
    simp only [gaussC]
    rw [hsq, hB]
    have : √z.im / C * (C * Bf N1 N2 c P') = √z.im * Bf N1 N2 c P' := by field_simp
    rw [this]
    field_simp
  have hQ : Qf N1 N2 P = C ^ 2 * Qf N1 N2 P' := by
    simp only [P, P', Qf, lpt, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    push_cast; field_simp; ring
  obtain ⟨u1, hu1⟩ := hN1
  obtain ⟨u2, hu2⟩ := hN2
  obtain ⟨k, hk⟩ := hCe
  have hu1r : (N1 : ℝ) = u1 + u1 := by exact_mod_cast hu1
  have hu2r : (N2 : ℝ) = u2 + u2 := by exact_mod_cast hu2
  have hkr : (C : ℝ) = k + k := by exact_mod_cast hk
  have hint : a / C * Qf N1 N2 P + Bf N1 N2 P (twistV N1 N2 e1 e2) -
      (a / C * Qf N1 N2 ((j : ℝ), (l : ℝ)) + Bf N1 N2 ((j : ℝ), (l : ℝ)) (twistV N1 N2 e1 e2)) =
      ((a * u1 * (n.1 ^ 2 * C + 2 * n.1 * j) - a * u2 * (n.2 ^ 2 * C + 2 * n.2 * l) +
        e1 * n.1 * k - e2 * n.2 * k : ℤ) : ℝ) := by
    rw [Bf_twistV, Bf_twistV]
    simp only [P, Qf, lpt, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    push_cast
    rw [hu1r, hu2r] at *
    field_simp
    rw [hkr]
    ring
  have hexp : cexp (2 * π * I * ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) *
      Qf N1 N2 P) * cexp (2 * π * I * Bf N1 N2 P (twistV N1 N2 e1 e2)) =
      moebE (a / C * Qf N1 N2 P + Bf N1 N2 P (twistV N1 N2 e1 e2)) *
        cexp (2 * π * I * z * Qf N1 N2 P') := by
    have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hCr
    rw [moebE, ← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hQ]; push_cast; field_simp
    ring
  have hbr : Bf N1 N2 P w * (rhoC N1 N2 c1 (z.im / C ^ 2) P - rhoC N1 N2 c2 (z.im / C ^ 2) P) -
      (gaussC N1 N2 w c1 (z.im / C ^ 2) P - gaussC N1 N2 w c2 (z.im / C ^ 2) P) /
        (4 * π * (z.im / C ^ 2)) =
      C * (Bf N1 N2 P' w * (rhoC N1 N2 c1 z.im P' - rhoC N1 N2 c2 z.im P') -
        (gaussC N1 N2 w c1 z.im P' - gaussC N1 N2 w c2 z.im P') / (4 * π * z.im)) := by
    rw [hB', hrho, hrho, hg, hg]
    rcases eq_or_ne z.im 0 with h0 | h0
    · simp [h0]; ring
    field_simp
  simp only [linTerm, him, Bf_zero_right]
  rw [hbr, mul_assoc, hexp, moebE_eq_of_sub _ _ _ hint]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring

/-- Step 1: `Θ̂(0, ν; a/c + z/c²) = c·Σ_{r ∈ [0,c)²} e((a/c)Q(r) + B(r, ν))·Θ̂(r/c, 0; z)`. -/
lemma thetaHatLin_moeb_coset (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (e1 e2 a : ℤ) (C : ℕ) (hC : 0 < C) (hCe : Even C) (z : ℂ) (hz : 0 < z.im) :
    thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2)
        ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) =
      C * ∑ j : Fin C, ∑ l : Fin C,
        moebE (a / C * Qf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) +
          Bf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) (twistV N1 N2 e1 e2)) *
          thetaHatLin N1 N2 w c1 c2 (((j : ℕ) : ℝ) / C, ((l : ℕ) : ℝ) / C) 0 z := by
  have : NeZero C := ⟨hC.ne'⟩
  have hN1r : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2r : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have him : 0 < ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)).im := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, zero_add]; positivity
  rw [thetaHatLin, tsum_coset C C
    (fun n ↦ linTerm N1 N2 w c1 c2 (twistV N1 N2 e1 e2)
      ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) (lpt 0 n))
    (summable_norm_linTerm hN1r hN2r h1 h2 w (0 : ℝ × ℝ) (twistV N1 N2 e1 e2) _ him).of_norm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [thetaHatLin, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [moeb2_coset_term N1 N2 hN1 hN2 w c1 c2 e1 e2 a C hC hCe z j l n]
  ring

/-- `Θ̂(p, α; τ + t)` for real `t` as a twisted series at `τ`. -/
lemma thetaHatLin_add_real (N1 N2 : ℝ) (w c1 c2 p α : ℝ × ℝ) (τ : ℂ) (t : ℝ) :
    thetaHatLin N1 N2 w c1 c2 p α (τ + (t : ℂ)) =
      ∑' n, linTerm N1 N2 w c1 c2 0 τ (lpt p n) *
        moebE (t * Qf N1 N2 (lpt p n) + Bf N1 N2 (lpt p n) α) := by
  rw [thetaHatLin]
  refine tsum_congr fun n ↦ ?_
  have him : (τ + (t : ℂ)).im = τ.im := by simp
  simp only [linTerm, him, Bf_zero_right, moebE_add]
  simp only [moebE]
  push_cast
  rw [mul_add, add_mul, Complex.exp_add]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring_nf

/-! ### Step 3: the Gauss sums -/

/-- **The one-dimensional twisted Gauss sum** `Σ_{r mod C} e((aX² + 2VX + dV²)/(2NC) + εr/2)`,
`X = Nr`, vanishes unless `N ∣ V`, and is `e(εV/(2N))·T` for `N ∣ V`, `T = twGauss N a ε C`. -/
lemma moeb2_gauss_one (N C : ℕ) (hN : Even N) (hN0 : 0 < N) (hC : 0 < C) {a b d : ℤ}
    (hdet : a * d - b * C = 1) (hc : 2 * (N : ℤ) ∣ C) (e V : ℤ) :
    ∑ r : Fin C, moebE (((a * (N * (r : ℕ)) ^ 2 + 2 * V * (N * (r : ℕ)) + d * V ^ 2 : ℤ) : ℝ) /
      (2 * N * C) + e * (r : ℕ) / 2) =
      if (N : ℤ) ∣ V then moebE (e * V / (2 * N)) * twGauss N a e C else 0 := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hCr : (C : ℝ) ≠ 0 := by positivity
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨u, hu⟩ := hN
  have hc'r : (C : ℝ) = 2 * N * c' := by exact_mod_cast hc'
  have hur : (N : ℝ) = u + u := by exact_mod_cast hu
  have hc0 : (c' : ℝ) ≠ 0 := by
    rintro h; rw [h, mul_zero] at hc'r; exact hCr hc'r
  set f : ℤ → ℂ := fun r ↦ moebE (((a * (N * r) ^ 2 + 2 * V * (N * r) + d * V ^ 2 : ℤ) : ℝ) /
      (2 * N * C) + e * r / 2) with hf
  have e0 : ∀ r : Fin C, moebE (((a * (N * (r : ℕ)) ^ 2 + 2 * V * (N * (r : ℕ)) +
      d * V ^ 2 : ℤ) : ℝ) / (2 * N * C) + e * (r : ℕ) / 2) = f (r : ℕ) := by
    intro r; simp only [hf]; push_cast; rfl
  have hper : ∀ r, f (r + C) = f r := by
    intro r
    refine moebE_eq_of_sub _ _ (a * N * r + a * u * C + V + e * N * c') ?_
    push_cast
    field_simp
    rw [hc'r, hur]
    ring
  simp_rw [e0]
  split_ifs with hV
  · obtain ⟨v, rfl⟩ := hV
    -- `d` is odd
    obtain ⟨t, ht⟩ : ∃ t, d = 2 * t + 1 := by
      have : d * a = 1 + b * (2 * N * c') := by rw [← hc']; linarith
      rcases Int.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso
        have h2 : (2 : ℤ) ∣ 1 := ⟨t * a - b * N * c', by rw [ht] at this; linarith⟩
        omega
      · exact ⟨t, ht⟩
    set g : ℤ → ℂ := fun r ↦ moebE (((a * (N * r) ^ 2 : ℤ) : ℝ) / (2 * N * C) + e * r / 2)
      with hg
    have hgper : ∀ r, g (r + C) = g r := by
      intro r
      refine moebE_eq_of_sub _ _ (a * N * r + a * u * C + e * N * c') ?_
      push_cast
      field_simp
      rw [hc'r, hur]
      ring
    have hfg : ∀ r : ℤ, f r = moebE (e * ((N * v : ℤ) : ℝ) / (2 * N)) * g (r + d * v) := by
      intro r
      rw [← moebE_add]
      refine moebE_eq_of_sub _ _ (-(u * b * (2 * v * r + d * v ^ 2)) - e * v * (t + 1)) ?_
      have hdetr : (a : ℝ) * d - b * C = 1 := by exact_mod_cast hdet
      have htr : (d : ℝ) = 2 * t + 1 := by exact_mod_cast ht
      push_cast
      field_simp
      linear_combination (-(N : ℝ) * (2 * v * r + v ^ 2 * d)) * hdetr + (-(C * e * v : ℝ)) * htr +
        (-(2 * v * r + v ^ 2 * d) * b * C : ℝ) * hur
    simp_rw [hfg, ← Finset.mul_sum]
    congr 1
    rw [moeb_sum_shift C g hgper (d * v), twGauss]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [hg]; push_cast; rfl
  · have hshift : ∀ r, f (r + 2 * c') = f r * moebE (V / N) := by
      intro r
      rw [← moebE_add]
      refine moebE_eq_of_sub _ _ (a * r + a * c' + e * c') ?_
      push_cast
      field_simp
      rw [hc'r]
      ring
    have hT := moeb_sum_shift C f hper (2 * c')
    simp_rw [hshift] at hT
    rw [← Finset.sum_mul] at hT
    have hne : moebE (V / N) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := moebE_eq_one h1
      apply hV
      refine ⟨m, ?_⟩
      have : (V : ℝ) = N * m := by field_simp at hm; linarith
      exact_mod_cast this
    have h0 : (∑ r : Fin C, f (r : ℕ)) * (moebE (V / N) - 1) = 0 := by
      rw [mul_sub, hT, mul_one, sub_self]
    exact (mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hne)

/-- The two-dimensional Gauss sum attached to the term `p + n` factors into two
one-dimensional ones; it vanishes unless `N₁ ∣ p₁` and `N₂ ∣ p₂`. -/
lemma moeb2_gsum (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1) (hN2 : Even N2)
    {a b d : ℤ} (C : ℕ) (hC : 0 < C) (hdet : a * d - b * C = 1) (hc1 : 2 * (N1 : ℤ) ∣ C)
    (hc2 : 2 * (N2 : ℤ) ∣ C) (e1 e2 : ℤ) (p1 p2 : ℕ) (n : ℤ × ℤ) :
    ∑ j : Fin C, ∑ l : Fin C,
      moebE (a / C * Qf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) +
          Bf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) (twistV N1 N2 e1 e2)) *
        moebE (d / C * Qf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n) +
          Bf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n)
            (((j : ℕ) : ℝ) / C, ((l : ℕ) : ℝ) / C)) =
      (if (N1 : ℤ) ∣ p1 then twGauss N1 a e1 C else 0) *
        (if (N2 : ℤ) ∣ p2 then starRingEnd ℂ (twGauss N2 a e2 C) else 0) *
          moebE (e1 * ((p1 + N1 * n.1 : ℤ) : ℝ) / (2 * N1) -
            e2 * ((p2 + N2 * n.2 : ℤ) : ℝ) / (2 * N2)) := by
  have hN1r : (N1 : ℝ) ≠ 0 := NeZero.ne _
  have hN2r : (N2 : ℝ) ≠ 0 := NeZero.ne _
  have hCr : (C : ℝ) ≠ 0 := by positivity
  have hN10 : 0 < N1 := Nat.pos_of_ne_zero (NeZero.ne N1)
  have hN20 : 0 < N2 := Nat.pos_of_ne_zero (NeZero.ne N2)
  set V1 : ℤ := p1 + N1 * n.1 with hV1
  set V2 : ℤ := p2 + N2 * n.2 with hV2
  have e : ∀ j l : Fin C,
      moebE (a / C * Qf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) +
          Bf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) (twistV N1 N2 e1 e2)) *
        moebE (d / C * Qf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n) +
          Bf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n)
            (((j : ℕ) : ℝ) / C, ((l : ℕ) : ℝ) / C)) =
      moebE (((a * (N1 * (j : ℕ)) ^ 2 + 2 * V1 * (N1 * (j : ℕ)) + d * V1 ^ 2 : ℤ) : ℝ) /
        (2 * N1 * C) + e1 * (j : ℕ) / 2) *
      starRingEnd ℂ (moebE (((a * (N2 * (l : ℕ)) ^ 2 + 2 * V2 * (N2 * (l : ℕ)) +
        d * V2 ^ 2 : ℤ) : ℝ) / (2 * N2 * C) + e2 * (l : ℕ) / 2)) := by
    intro j l
    rw [conj_moebE, ← moebE_add, ← moebE_add, Bf_twistV]
    congr 1
    simp only [V1, V2, Qf, Bf, lpt, Prod.fst_add, Prod.snd_add]
    push_cast
    field_simp
    ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  rw [moeb2_gauss_one N1 C hN1 hN10 hC hdet hc1, moeb2_gauss_one N2 C hN2 hN20 hC hdet hc2]
  have c1 : (N1 : ℤ) ∣ V1 ↔ (N1 : ℤ) ∣ p1 := by
    simp only [V1]; exact (dvd_add_left (dvd_mul_right _ _))
  have c2 : (N2 : ℤ) ∣ V2 ↔ (N2 : ℤ) ∣ p2 := by
    simp only [V2]; exact (dvd_add_left (dvd_mul_right _ _))
  simp only [c1, c2]
  split_ifs with h1 h2 h2
  · rw [map_mul, conj_moebE, sub_eq_add_neg, moebE_add]
    ring
  all_goals simp

lemma fin_dvd_iff_eq_zero (N : ℕ) [NeZero N] (p : Fin N) : (N : ℤ) ∣ ((p : ℕ) : ℤ) ↔ p = 0 := by
  constructor
  · intro h
    have h' : N ∣ (p : ℕ) := by exact_mod_cast h
    rcases h' with ⟨k, hk⟩
    have := p.2
    rcases k with _ | k
    · ext; simpa using hk
    · exfalso; rw [hk] at this; nlinarith
  · rintro rfl; simp

/-- **The direct Möbius law of `Θ̂_w`** for `c = C ∈ ℕ`, `C > 0`, with the constant
`T₁·conj(T₂)/(C√(N₁N₂))`, `Tᵢ = twGauss Nᵢ a εᵢ C`. -/
theorem thetaHatLin_moebius_nat (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (e1 e2 : ℤ) {a b d : ℤ} (C : ℕ) (hC : 0 < C) (hdet : a * d - b * C = 1)
    (hc1 : 2 * (N1 : ℤ) ∣ C) (hc2 : 2 * (N2 : ℤ) ∣ C) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) ((a * τ + b) / (C * τ + d)) =
      (C * τ + d) ^ 2 * (twGauss N1 a e1 C * starRingEnd ℂ (twGauss N2 a e2 C) /
        (C * (√((N1 : ℝ) * N2) : ℂ))) * thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) τ := by
  have hN1r : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2r : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hCr.ne'
  have hCe : Even C := by
    have h2 : (2 : ℤ) ∣ C := dvd_trans (dvd_mul_right 2 _) hc1
    exact even_iff_two_dvd.2 (by exact_mod_cast h2)
  set σ : ℂ := τ + (((d : ℝ) / C : ℝ) : ℂ) with hσ
  have hσim : σ.im = τ.im := by simp [σ]
  have hσ0 : 0 < σ.im := hσim ▸ hτ
  have hz : 0 < (-1 / σ).im := by rw [im_neg_inv]; positivity
  have hσne : σ ≠ 0 := fun h ↦ by rw [h] at hσ0; simp at hσ0
  have hCσ : (C : ℂ) * τ + d = C * σ := by simp only [σ]; push_cast; field_simp
  have hden : (C : ℂ) * τ + d ≠ 0 := by rw [hCσ]; exact mul_ne_zero hCc hσne
  have hγ : (a * τ + b) / (C * τ + d) =
      (((a : ℝ) / C : ℝ) : ℂ) + (-1 / σ) / (((C : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hdetc : (a : ℂ) * d - b * C = 1 := by exact_mod_cast hdet
    rw [div_eq_iff hden, hCσ]
    push_cast
    field_simp
    simp only [σ]
    push_cast
    field_simp
    linear_combination -hdetc
  rw [hγ, thetaHatLin_moeb_coset N1 N2 hN1 hN2 h1 h2 w e1 e2 a C hC hCe _ hz]
  have hS : ∀ x : ℝ × ℝ, thetaHatLin N1 N2 w c1 c2 x 0 (-1 / σ) =
      (σ ^ 2 / (√((N1 : ℝ) * N2) : ℂ)) * ∑ p1 : Fin N1, ∑ p2 : Fin N2,
        thetaHatLin N1 N2 w c1 c2 (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) x σ := by
    intro x
    rw [thetaHatLin_S N1 N2 h1 h2 w x 0 σ hσ0, Bf_zero_right]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero, zero_add]
  simp_rw [hS, hσ, thetaHatLin_add_real]
  rw [moeb_sum_rearr]
  have key : ∀ (p1 : Fin N1) (p2 : Fin N2), (∑ j : Fin C, ∑ l : Fin C,
      moebE (a / C * Qf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) +
          Bf N1 N2 (((j : ℕ) : ℝ), ((l : ℕ) : ℝ)) (twistV N1 N2 e1 e2)) *
        ∑' n : ℤ × ℤ,
          linTerm N1 N2 w c1 c2 0 τ (lpt (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) n) *
          moebE (d / C * Qf N1 N2 (lpt (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) n) +
            Bf N1 N2 (lpt (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) n)
              (((j : ℕ) : ℝ) / C, ((l : ℕ) : ℝ) / C))) =
      ((if (N1 : ℤ) ∣ ((p1 : ℕ) : ℤ) then twGauss N1 a e1 C else 0) *
        (if (N2 : ℤ) ∣ ((p2 : ℕ) : ℤ) then starRingEnd ℂ (twGauss N2 a e2 C) else 0)) *
        ∑' n : ℤ × ℤ,
          linTerm N1 N2 w c1 c2 0 τ (lpt (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) n) *
            moebE (e1 * (((p1 : ℕ) : ℤ) + N1 * n.1 : ℤ) / (2 * N1) -
              e2 * (((p2 : ℕ) : ℤ) + N2 * n.2 : ℤ) / (2 * N2)) := by
    intro p1 p2
    rw [moeb_swap_tsum _ _ _ (summable_norm_linTerm hN1r hN2r h1 h2 w _ 0 τ hτ)
      fun _ _ _ ↦ norm_moebE _]
    simp_rw [moeb2_gsum N1 N2 hN1 hN2 C hC hdet hc1 hc2 e1 e2]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  simp_rw [key, fin_dvd_iff_eq_zero]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have hlin : ∑' n : ℤ × ℤ, linTerm N1 N2 w c1 c2 0 τ
      (lpt ((((0 : Fin N1) : ℕ) : ℝ) / N1, (((0 : Fin N2) : ℕ) : ℝ) / N2) n) *
        moebE (e1 * ((((0 : Fin N1) : ℕ) : ℤ) + N1 * n.1 : ℤ) / (2 * N1) -
          e2 * ((((0 : Fin N2) : ℕ) : ℤ) + N2 * n.2 : ℤ) / (2 * N2)) =
      thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) τ := by
    rw [thetaHatLin]
    refine tsum_congr fun n ↦ ?_
    rw [linTerm_eq_mul _ _ _ _ _ (twistV N1 N2 e1 e2), Bf_twistV]
    have h1 : (N1 : ℝ) ≠ 0 := hN1r.ne'
    have h2 : (N2 : ℝ) ≠ 0 := hN2r.ne'
    simp only [lpt, Fin.val_zero, Nat.cast_zero, zero_div, Prod.mk_zero_zero, zero_add,
      Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    congr 2
    push_cast
    field_simp
  rw [hlin]
  have hs : (√((N1 : ℝ) * N2) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  push_cast
  field_simp

/-! ### All `c`, and the `SL₂(ℤ)` form -/

/-- `Θ̂_w(0, ν; τ + m) = Θ̂_w(0, ν; τ)` for even `N₁, N₂` and `m ∈ ℤ`. -/
lemma thetaHatLin_add_int (N1 N2 : ℕ) (hN1 : Even N1) (hN2 : Even N2) (w c1 c2 ν : ℝ × ℝ)
    (τ : ℂ) (m : ℤ) :
    thetaHatLin N1 N2 w c1 c2 0 ν (τ + m) = thetaHatLin N1 N2 w c1 c2 0 ν τ := by
  have e := thetaHatLin_add_real (N1 : ℝ) N2 w c1 c2 0 ν τ m
  push_cast at e
  rw [e, thetaHatLin]
  refine tsum_congr fun n ↦ ?_
  rw [linTerm_eq_mul _ _ _ _ _ ν]
  congr 1
  obtain ⟨u1, hu1⟩ := hN1
  obtain ⟨u2, hu2⟩ := hN2
  refine moebE_eq_of_sub _ _ (m * (u1 * n.1 ^ 2 - u2 * n.2 ^ 2)) ?_
  simp only [Qf, lpt, zero_add]
  rw [hu1, hu2]
  push_cast
  ring

/-- The constant `T₁·conj(T₂)/(C√(N₁N₂))` of the Möbius law for `c = C > 0`. -/
def moebKpos (N1 N2 : ℕ) (e1 e2 a : ℤ) (C : ℕ) : ℂ :=
  twGauss N1 a e1 C * starRingEnd ℂ (twGauss N2 a e2 C) / (C * (√((N1 : ℝ) * N2) : ℂ))

/-- The constant of the Möbius law of `Θ̂_w(0, ν)` under `(a b; c d)`: `moebKpos` at `(a, c)` for
`c > 0`, at `(−a, −c)` for `c < 0`, and `1` for `c = 0`. -/
def moebK (N1 N2 : ℕ) (e1 e2 a c : ℤ) : ℂ :=
  if 0 < c then moebKpos N1 N2 e1 e2 a c.toNat
  else if c < 0 then moebKpos N1 N2 e1 e2 (-a) (-c).toNat else 1

/-- **The direct Möbius law of `Θ̂_w`** for `c > 0`: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `c > 0`
and `2N₁, 2N₂ ∣ c`, `Θ̂_w(0, ν; γτ) = (cτ + d)²·K·Θ̂_w(0, ν; τ)` with
`K = T₁·conj(T₂)/(c√(N₁N₂))`, `Tᵢ = Σ_{r mod c} e(aNᵢr²/(2c) + εᵢr/2)`. -/
theorem thetaHatLin_moebius_pos (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (e1 e2 : ℤ) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 0 < c)
    (hc1 : 2 * (N1 : ℤ) ∣ c) (hc2 : 2 * (N2 : ℤ) ∣ c) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) ((a * τ + b) / (c * τ + d)) =
      (c * τ + d) ^ 2 * moebKpos N1 N2 e1 e2 a c.toNat *
        thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) τ := by
  obtain ⟨C, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
  have hC : 0 < C := by exact_mod_cast hc
  rw [Int.toNat_natCast]
  push_cast
  exact thetaHatLin_moebius_nat N1 N2 hN1 hN2 h1 h2 w e1 e2 C hC hdet hc1 hc2 τ hτ

/-- **The direct Möbius law of `Θ̂_w` on `Γ₀`**: for every `γ = (a b; c d) ∈ SL₂(ℤ)` with
`2N₁, 2N₂ ∣ c` and the twist `ν = (ε₁/(2N₁), ε₂/(2N₂))`,
`Θ̂_w(0, ν; γτ) = (cτ + d)²·moebK·Θ̂_w(0, ν; τ)`. -/
theorem thetaHatLin_moebius (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (e1 e2 : ℤ) {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (hc1 : 2 * (N1 : ℤ) ∣ c) (hc2 : 2 * (N2 : ℤ) ∣ c) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) ((a * τ + b) / (c * τ + d)) =
      (c * τ + d) ^ 2 * moebK N1 N2 e1 e2 a c *
        thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) τ := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hdet' : (-a) * (-d) - (-b) * (-c) = 1 := by linarith
    have e := thetaHatLin_moebius_pos N1 N2 hN1 hN2 h1 h2 w e1 e2 hdet' (by omega)
      ((dvd_neg).2 hc1) ((dvd_neg).2 hc2) τ hτ
    have hq : ((-a : ℤ) * τ + (-b : ℤ)) / ((-c : ℤ) * τ + (-d : ℤ)) =
        (a * τ + b) / (c * τ + d) := by
      push_cast
      rw [show -(a : ℂ) * τ + -b = -(a * τ + b) by ring,
        show -(c : ℂ) * τ + -d = -(c * τ + d) by ring, neg_div_neg_eq]
    rw [hq] at e
    rw [e]
    simp only [moebK, show ¬ (0 < c) by omega, hc, ↓reduceIte]
    push_cast
    ring
  · have had : a * d = 1 := by linarith
    have hd : d = 1 ∨ d = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    simp only [moebK, lt_irrefl, ↓reduceIte]
    rcases hd with rfl | rfl
    · have ha : a = 1 := by linarith
      subst ha
      have := thetaHatLin_add_int N1 N2 hN1 hN2 w c1 c2 (twistV N1 N2 e1 e2) τ b
      push_cast
      simpa [add_comm] using this
    · have ha : a = -1 := by linarith
      subst ha
      have := thetaHatLin_add_int N1 N2 hN1 hN2 w c1 c2 (twistV N1 N2 e1 e2) τ (-b)
      push_cast at this ⊢
      rw [show (-1 * τ + b) / (0 * τ + -1) = τ + -(b : ℂ) by ring, this]
      ring
  · simp only [moebK, hc, ↓reduceIte]
    exact thetaHatLin_moebius_pos N1 N2 hN1 hN2 h1 h2 w e1 e2 hdet hc hc1 hc2 τ hτ

/-- **The Möbius law in `SL₂(ℤ)` form**: for `γ ∈ SL₂(ℤ)` with `2N₁, 2N₂ ∣ c` and `τ ∈ ℍ`,
`Θ̂_w(0, ν; γτ) = (cτ + d)²·moebK·Θ̂_w(0, ν; τ)`. -/
theorem thetaHatLin_moebius_SL2 (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (e1 e2 : ℤ) {γ : SL(2, ℤ)} (hc1 : 2 * (N1 : ℤ) ∣ γ 1 0)
    (hc2 : 2 * (N2 : ℤ) ∣ γ 1 0) (τ : UpperHalfPlane) :
    thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) ((γ • τ : UpperHalfPlane) : ℂ) =
      QSeries.Modular.dnm γ τ ^ 2 * moebK N1 N2 e1 e2 (γ 0 0) (γ 1 0) *
        thetaHatLin N1 N2 w c1 c2 0 (twistV N1 N2 e1 e2) τ := by
  rw [QSeries.Modular.coe_smul_eq, QSeries.Modular.dnm]
  exact thetaHatLin_moebius N1 N2 hN1 hN2 h1 h2 w e1 e2 (QSeries.Modular.det_entries γ) hc1 hc2
    τ τ.im_pos

end QSeries.IndefTwo
