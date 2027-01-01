module

public import QSeries.Indefinite.ThetaHat
import Mathlib.Tactic

/-!
# The direct Möbius law of `ϑ̂` for congruence matrices

For even positive integers `N₁, N₂`, `c₁, c₂` in the negative cone and the completed theta
functions `ϑ̂_{μ,0} = ϑ̂^{c₁,c₂}_{μ,0}` of `QSeries.Indefinite.ThetaHat` with characteristics
`μ = (k₁/N₁, k₂/N₂) ∈ A⁻¹ℤ²`, we prove (`thetaHat_moebius`, `thetaHat_moebius_explicit`): for
`γ = (a b; c d) ∈ SL₂(ℤ)` with `c > 0`, `2N₁, 2N₂ ∣ b`, `2N₁, 2N₂ ∣ c`, `d ≡ 1 mod N₁, N₂`,

  `ϑ̂_{μ,0}(γτ) = (cτ + d)·K·ϑ̂_{μ,0}(τ)`,   `K = G₀/(c√(N₁N₂))`,
  `G₀ = Σ_{r ∈ (ℤ/c)²} e(a·Q(r)/c)`,

with one constant `K` for all characteristics `μ`. The proof is direct (no induction over
generators of `SL₂(ℤ)`):

1. `γτ = a/c − 1/(c²w)`, `w = τ + d/c`; splitting `n = r + cm`, `r ∈ [0, c)²` (`tsum_coset`),
   `ϑ̂_{μ,0}(γτ) = Σ_r e((a/c)Q(μ+r))·ϑ̂_{(μ+r)/c,0}(−1/w)` (`thetaHat_moeb_coset`);
2. the S-law `thetaHat_S` at `w`, and `ϑ̂_{p,α}(τ + t)` as a twisted series at `τ`
   (`thetaHat_add_real`);
3. after interchanging the finite sums with the series (`moeb_swap_tsum`), the coefficient of
   the term `ν = p + n` is a product of two one-dimensional Gauss sums (`moeb_gsum`), which
   vanish unless `ν ≡ −μ mod ℤ²` (`moeb_gauss_one`: completing the square with `ad − bc = 1`,
   then shifting the summation variable by `c/N`, which multiplies the sum by `e(aY/N)`);
4. the surviving term is `ϑ̂_{−μ,0}(τ) = −ϑ̂_{μ,0}(τ)` (`thetaHat_add_int`, `thetaHat_neg`).
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

/-- `e(t) = exp(2πit)`. -/
def moebE (t : ℝ) : ℂ := cexp (2 * π * I * t)

lemma moebE_add (s t : ℝ) : moebE (s + t) = moebE s * moebE t := by
  simp only [moebE, ← Complex.exp_add]; congr 1; push_cast; ring

lemma moebE_int (n : ℤ) : moebE n = 1 := by
  rw [moebE, Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

lemma moebE_eq_of_sub (s t : ℝ) (n : ℤ) (h : s - t = n) : moebE s = moebE t := by
  rw [show s = t + n by linarith, moebE_add, moebE_int, mul_one]

lemma norm_moebE (t : ℝ) : ‖moebE t‖ = 1 := by
  rw [moebE, show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_moebE (t : ℝ) : starRingEnd ℂ (moebE t) = moebE (-t) := by
  rw [moebE, ← Complex.exp_conj, moebE]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring

lemma moebE_eq_one {t : ℝ} (h : moebE t = 1) : ∃ n : ℤ, t = n := by
  rw [moebE, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have : (t : ℂ) = n := mul_left_cancel₀ h2 (by linear_combination hn)
  exact_mod_cast this

lemma moeb_sum_shift (C : ℕ) (g : ℤ → ℂ) (hg : ∀ r, g (r + C) = g r) (s : ℤ) :
    ∑ r : Fin C, g ((r : ℕ) + s) = ∑ r : Fin C, g (r : ℕ) := by
  have hnat : ∀ t : ℕ, ∑ r : Fin C, g ((r : ℕ) + (t : ℤ)) = ∑ r : Fin C, g (r : ℕ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, Fin.sum_univ_eq_sum_range (fun r ↦ g ((r : ℤ) + ((t + 1 : ℕ) : ℤ))),
        Fin.sum_univ_eq_sum_range (fun r ↦ g ((r : ℤ) + (t : ℤ)))]
      have h1 := Finset.sum_range_succ' (fun r : ℕ ↦ g ((r : ℤ) + t)) C
      have h2 := Finset.sum_range_succ (fun r : ℕ ↦ g ((r : ℤ) + t)) C
      have h3 : g ((C : ℤ) + t) = g (((0 : ℕ) : ℤ) + t) := by rw [add_comm, hg]; simp
      have h4 : ∑ r ∈ Finset.range C, g (((r + 1 : ℕ) : ℤ) + t) =
          ∑ r ∈ Finset.range C, g ((r : ℤ) + ((t + 1 : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun r _ ↦ by congr 1; push_cast; ring
      rw [← h4]
      have := h1.symm.trans h2
      rw [h3] at this
      exact add_right_cancel this
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC; simp
  have hp : Function.Periodic g (C : ℤ) := hg
  have hs : s = (s % C).toNat + (s / C) * C := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have := Int.emod_add_mul_ediv s C
    linarith [mul_comm (s / C) (C : ℤ)]
  rw [← hnat (s % C).toNat]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc g ((r : ℕ) + s) = g ((r : ℕ) + ((s % C).toNat : ℤ) + (s / C) * C) := by
        rw [add_assoc, ← hs]
    _ = _ := (hp.int_mul (s / C)) _

/-- The one-dimensional Gauss sum `Σ_{r mod C} e((aX² + 2VX + dV²)/(2NC))`, `X = k + Nr`,
vanishes unless `N ∣ k + V`, and is then independent of `k, V`. -/
lemma moeb_gauss_one (N C : ℕ) (hN : Even N) (hN0 : 0 < N) (hC : 0 < C) {a b d : ℤ}
    (hdet : a * d - b * C = 1) (hb : 2 * (N : ℤ) ∣ b) (hc : 2 * (N : ℤ) ∣ C)
    (hd : (N : ℤ) ∣ d - 1) (k V : ℤ) :
    ∑ r : Fin C, moebE (((a * (k + N * (r : ℕ)) ^ 2 + 2 * V * (k + N * (r : ℕ)) +
      d * V ^ 2 : ℤ) : ℝ) / (2 * N * C)) =
      if (N : ℤ) ∣ k + V then
        ∑ r : Fin C, moebE (((a * (N * (r : ℕ)) ^ 2 : ℤ) : ℝ) / (2 * N * C))
      else 0 := by
  set g : ℤ → ℤ → ℂ := fun Y r ↦ moebE (((a * (Y + N * r) ^ 2 : ℤ) : ℝ) / (2 * N * C))
    with hg
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hCr : (C : ℝ) ≠ 0 := by positivity
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨n', hn'⟩ := hN
  have hdet' : (a : ℝ) * d - 2 * N * b' * C = 1 := by exact_mod_cast hdet
  have hc'r : (C : ℝ) = 2 * N * c' := by exact_mod_cast hc'
  have hn'r : (N : ℝ) = n' + n' := by exact_mod_cast hn'
  have e1 : ∀ r : Fin C, moebE (((a * (k + N * (r : ℕ)) ^ 2 + 2 * V * (k + N * (r : ℕ)) +
      d * V ^ 2 : ℤ) : ℝ) / (2 * N * C)) = g (k + d * V) (r : ℕ) := by
    intro r
    refine moebE_eq_of_sub _ _ (-(b' * (2 * (k + N * (r : ℕ)) * V + d * V ^ 2))) ?_
    push_cast
    field_simp
    linear_combination (-(2 * (k + N * (r : ℕ)) * V + d * V ^ 2)) * hdet'
  have hper : ∀ Y r, g Y (r + C) = g Y r := by
    intro Y r
    refine moebE_eq_of_sub _ _ (a * (Y + N * r) + a * n' * C) ?_
    push_cast
    field_simp
    rw [hn'r]
    ring
  have hshift : ∀ Y r, g Y (r + 2 * c') = g Y r * moebE (a * Y / N) := by
    intro Y r
    rw [← moebE_add]
    refine moebE_eq_of_sub _ _ (a * r + a * c') ?_
    have hc0 : (c' : ℝ) ≠ 0 := by
      rintro h; rw [h, mul_zero] at hc'r; exact hCr hc'r
    push_cast
    rw [hc'r]
    field_simp
    ring
  simp_rw [e1]
  split_ifs with hkV
  · obtain ⟨y, hy⟩ : (N : ℤ) ∣ k + d * V := by
      obtain ⟨e, he⟩ := hd
      obtain ⟨f, hf⟩ := hkV
      exact ⟨f + e * V, by linear_combination hf + V * he⟩
    rw [hy]
    have e2 : ∀ r : Fin C, g (N * y) (r : ℕ) = g 0 ((r : ℕ) + y) := by
      intro r; simp only [hg]; congr 4; ring
    have e3 : ∀ r : Fin C, moebE (((a * (N * (r : ℕ)) ^ 2 : ℤ) : ℝ) / (2 * N * C)) =
        g 0 (r : ℕ) := by
      intro r; simp only [hg, zero_add]
    simp_rw [e2, e3]
    exact moeb_sum_shift C (g 0) (hper 0) y
  · have hT := moeb_sum_shift C (g (k + d * V)) (hper _) (2 * c')
    simp_rw [hshift] at hT
    rw [← Finset.sum_mul] at hT
    have hne : moebE (a * ((k + d * V : ℤ) : ℝ) / N) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := moebE_eq_one h1
      have hm' : a * (k + d * V) = N * m := by
        have : (a : ℝ) * ((k + d * V : ℤ) : ℝ) = N * m := by
          field_simp at hm; linarith
        exact_mod_cast this
      apply hkV
      obtain ⟨e, he⟩ := hd
      refine ⟨d * m - 2 * b' * C * (k + d * V) - e * V, ?_⟩
      linear_combination (-(k + d * V)) * hdet + d * hm' - V * he
    have h0 : (∑ r : Fin C, g (k + d * V) (r : ℕ)) *
        (moebE (a * ((k + d * V : ℤ) : ℝ) / N) - 1) = 0 := by
      rw [mul_sub, hT, mul_one, sub_self]
    exact (mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hne)

lemma moeb_coset_term (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1) (hN2 : Even N2)
    (c1 c2 : ℝ × ℝ) (a : ℤ) (C : ℕ) (hC : 0 < C) (k1 k2 : ℤ) (z : ℂ) (j l : ℕ)
    (n : ℤ × ℤ) :
    thetaHatTerm N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0
        ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) (n.1 * C + j, n.2 * C + l) =
      moebE (a / C * Qf N1 N2 ((k1 : ℝ) / N1 + j, (k2 : ℝ) / N2 + l)) *
        thetaHatTerm N1 N2 c1 c2 (((k1 : ℝ) / N1 + j) / C, ((k2 : ℝ) / N2 + l) / C) 0 z n := by
  have hN1r : (N1 : ℝ) ≠ 0 := NeZero.ne _
  have hN2r : (N2 : ℝ) ≠ 0 := NeZero.ne _
  have hCr : (C : ℝ) ≠ 0 := by positivity
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hCr
  have him : ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)).im = z.im / C ^ 2 := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, zero_add]
  simp only [thetaHatTerm, him]
  set P := lpt ((k1 : ℝ) / N1, (k2 : ℝ) / N2) (n.1 * C + j, n.2 * C + l)
  set P' := lpt (((k1 : ℝ) / N1 + j) / C, ((k2 : ℝ) / N2 + l) / C) n
  have hB : ∀ c : ℝ × ℝ, Bf N1 N2 c P = C * Bf N1 N2 c P' := by
    intro c; simp only [P, P', Bf, lpt, Prod.fst_add, Prod.snd_add]; push_cast; field_simp; ring
  have hrho : ∀ c : ℝ × ℝ, rhoC N1 N2 c (z.im / C ^ 2) P = rhoC N1 N2 c z.im P' := by
    intro c
    simp only [rhoC]
    congr 2
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), hB]
    field_simp
  have hQ : Qf N1 N2 P = C ^ 2 * Qf N1 N2 P' := by
    simp only [P, P', Qf, lpt, Prod.fst_add, Prod.snd_add]; push_cast; field_simp; ring
  have h0 : ∀ r : ℝ × ℝ, Bf N1 N2 r 0 = 0 := fun r ↦ by simp [Bf]
  obtain ⟨u1, hu1⟩ := hN1
  obtain ⟨u2, hu2⟩ := hN2
  have hu1r : (N1 : ℝ) = u1 + u1 := by exact_mod_cast hu1
  have hu2r : (N2 : ℝ) = u2 + u2 := by exact_mod_cast hu2
  have hint : a / C * Qf N1 N2 P - a / C * Qf N1 N2 ((k1 : ℝ) / N1 + j, (k2 : ℝ) / N2 + l) =
      ((a * (k1 + N1 * j) * n.1 + a * u1 * n.1 ^ 2 * C - a * (k2 + N2 * l) * n.2 -
        a * u2 * n.2 ^ 2 * C : ℤ) : ℝ) := by
    simp only [P, Qf, lpt, Prod.fst_add, Prod.snd_add]; push_cast; field_simp; rw [hu1r, hu2r]; ring
  have hexp : cexp (2 * π * I * ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) *
      Qf N1 N2 P) = moebE (a / C * Qf N1 N2 P) * cexp (2 * π * I * z * Qf N1 N2 P') := by
    rw [moebE, ← Complex.exp_add]; congr 1; rw [hQ]; push_cast; field_simp
  rw [hrho, hrho, h0, h0, hexp, moebE_eq_of_sub _ _ _ hint]
  ring

/-- Step 1: splitting `ℤ²` into the cosets of `cℤ²`,
`ϑ̂_{μ,0}(a/c + z/c²) = Σ_{r ∈ [0,c)²} e((a/c)Q(μ+r))·ϑ̂_{(μ+r)/c,0}(z)`. -/
lemma thetaHat_moeb_coset (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1) (hN2 : Even N2)
    {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a : ℤ) (C : ℕ)
    (hC : 0 < C) (k1 k2 : ℤ) (z : ℂ) (hz : 0 < z.im) :
    thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0
        ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)) =
      ∑ j : Fin C, ∑ l : Fin C,
        moebE (a / C * Qf N1 N2 ((k1 : ℝ) / N1 + (j : ℕ), (k2 : ℝ) / N2 + (l : ℕ))) *
          thetaHat N1 N2 c1 c2 (((k1 : ℝ) / N1 + (j : ℕ)) / C, ((k2 : ℝ) / N2 + (l : ℕ)) / C)
            0 z := by
  have : NeZero C := ⟨hC.ne'⟩
  have hN1r : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2r : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have him : 0 < ((((a : ℝ) / C : ℝ) : ℂ) + z / (((C : ℝ) ^ 2 : ℝ) : ℂ)).im := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, zero_add]; positivity
  rw [thetaHat, tsum_coset C C _ (summable_thetaHatTerm hN1r hN2r h1 h2 _ _ _ him)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [thetaHat, ← tsum_mul_left]
  exact tsum_congr fun n ↦ moeb_coset_term N1 N2 hN1 hN2 c1 c2 a C hC k1 k2 z j l n

/-- `ϑ̂_{p,α}(τ + t)` for real `t` as a twisted series at `τ`. -/
lemma thetaHat_add_real (N1 N2 : ℝ) (c1 c2 p α : ℝ × ℝ) (τ : ℂ) (t : ℝ) :
    thetaHat N1 N2 c1 c2 p α (τ + (t : ℂ)) =
      ∑' n, thetaHatTerm N1 N2 c1 c2 p 0 τ n *
        moebE (t * Qf N1 N2 (lpt p n) + Bf N1 N2 (lpt p n) α) := by
  rw [thetaHat]
  refine tsum_congr fun n ↦ ?_
  have him : (τ + (t : ℂ)).im = τ.im := by simp
  have h0 : ∀ r : ℝ × ℝ, Bf N1 N2 r 0 = 0 := fun r ↦ by simp [Bf]
  simp only [thetaHatTerm, him, h0, moebE_add]
  simp only [moebE]
  push_cast
  rw [mul_add, add_mul, Complex.exp_add]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring_nf

/-- The one-dimensional Gauss sum `Σ_{r mod C} e(aNr²/(2C))`. -/
def moebGauss (N : ℕ) (a : ℤ) (C : ℕ) : ℂ :=
  ∑ r : Fin C, moebE (((a * (N * (r : ℕ)) ^ 2 : ℤ) : ℝ) / (2 * N * C))

/-- The two-dimensional Gauss sum attached to the term `ν = p + n` factors into two
one-dimensional ones. -/
lemma moeb_gsum (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1) (hN2 : Even N2) {a b d : ℤ}
    (C : ℕ) (hC : 0 < C) (hdet : a * d - b * C = 1) (hb1 : 2 * (N1 : ℤ) ∣ b)
    (hb2 : 2 * (N2 : ℤ) ∣ b) (hc1 : 2 * (N1 : ℤ) ∣ C) (hc2 : 2 * (N2 : ℤ) ∣ C)
    (hd1 : (N1 : ℤ) ∣ d - 1) (hd2 : (N2 : ℤ) ∣ d - 1) (k1 k2 : ℤ) (p1 p2 : ℕ) (n : ℤ × ℤ) :
    ∑ j : Fin C, ∑ l : Fin C,
      moebE (a / C * Qf N1 N2 ((k1 : ℝ) / N1 + (j : ℕ), (k2 : ℝ) / N2 + (l : ℕ))) *
        moebE (d / C * Qf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n) +
          Bf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n)
            (((k1 : ℝ) / N1 + (j : ℕ)) / C, ((k2 : ℝ) / N2 + (l : ℕ)) / C)) =
      (if (N1 : ℤ) ∣ k1 + p1 then moebGauss N1 a C else 0) *
        (if (N2 : ℤ) ∣ k2 + p2 then starRingEnd ℂ (moebGauss N2 a C) else 0) := by
  have hN1r : (N1 : ℝ) ≠ 0 := NeZero.ne _
  have hN2r : (N2 : ℝ) ≠ 0 := NeZero.ne _
  have hCr : (C : ℝ) ≠ 0 := by positivity
  have hN10 : 0 < N1 := Nat.pos_of_ne_zero (NeZero.ne N1)
  have hN20 : 0 < N2 := Nat.pos_of_ne_zero (NeZero.ne N2)
  set V1 : ℤ := p1 + N1 * n.1
  set V2 : ℤ := p2 + N2 * n.2
  have e : ∀ j l : Fin C,
      moebE (a / C * Qf N1 N2 ((k1 : ℝ) / N1 + (j : ℕ), (k2 : ℝ) / N2 + (l : ℕ))) *
        moebE (d / C * Qf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n) +
          Bf N1 N2 (lpt ((p1 : ℝ) / N1, (p2 : ℝ) / N2) n)
            (((k1 : ℝ) / N1 + (j : ℕ)) / C, ((k2 : ℝ) / N2 + (l : ℕ)) / C)) =
      moebE (((a * (k1 + N1 * (j : ℕ)) ^ 2 + 2 * V1 * (k1 + N1 * (j : ℕ)) +
        d * V1 ^ 2 : ℤ) : ℝ) / (2 * N1 * C)) *
      starRingEnd ℂ (moebE (((a * (k2 + N2 * (l : ℕ)) ^ 2 + 2 * V2 * (k2 + N2 * (l : ℕ)) +
        d * V2 ^ 2 : ℤ) : ℝ) / (2 * N2 * C))) := by
    intro j l
    rw [conj_moebE, ← moebE_add, ← moebE_add]
    congr 1
    simp only [V1, V2, Qf, Bf, lpt, Prod.fst_add, Prod.snd_add]
    push_cast
    field_simp
    ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  rw [moeb_gauss_one N1 C hN1 hN10 hC hdet hb1 hc1 hd1,
    moeb_gauss_one N2 C hN2 hN20 hC hdet hb2 hc2 hd2]
  have c1 : (N1 : ℤ) ∣ k1 + V1 ↔ (N1 : ℤ) ∣ k1 + p1 := by
    simp only [V1, ← add_assoc]; exact dvd_add_left (dvd_mul_right _ _)
  have c2 : (N2 : ℤ) ∣ k2 + V2 ↔ (N2 : ℤ) ∣ k2 + p2 := by
    simp only [V2, ← add_assoc]; exact dvd_add_left (dvd_mul_right _ _)
  simp only [c1, c2, moebGauss, apply_ite (starRingEnd ℂ), map_zero]

lemma moeb_swap_tsum {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι → κ → ℂ) (T : ℤ × ℤ → ℂ)
    (M : ι → κ → ℤ × ℤ → ℂ) (hT : Summable fun n ↦ ‖T n‖) (hM : ∀ i k n, ‖M i k n‖ = 1) :
    ∑ i, ∑ k, E i k * ∑' n, T n * M i k n = ∑' n, T n * ∑ i, ∑ k, E i k * M i k n := by
  have hs : ∀ i k, Summable fun n ↦ E i k * (T n * M i k n) := fun i k ↦
    (Summable.of_norm_bounded (f := fun n ↦ T n * M i k n) hT
      fun n ↦ le_of_eq (by rw [norm_mul, hM, mul_one])).mul_left _
  simp_rw [← tsum_mul_left]
  simp_rw [← Summable.tsum_finsetSum (fun k _ ↦ hs _ k)]
  rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_sum (fun k _ ↦ hs i k))]
  refine tsum_congr fun n ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma moeb_sum_rearr {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (E : α → β → ℂ) (κ : ℂ) (S : γ → δ → α → β → ℂ) :
    ∑ a, ∑ b, E a b * (κ * ∑ c, ∑ d, S c d a b) =
      κ * ∑ c, ∑ d, ∑ a, ∑ b, E a b * S c d a b := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun a b ↦ ∑ c, ∑ d, E a b * (κ * S c d a b))]
  rw [← Fintype.sum_prod_type' (fun c d ↦ ∑ a, ∑ b, κ * (E a b * S c d a b))]
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

lemma moeb_exists_fin_dvd (N : ℕ) [NeZero N] (k : ℤ) :
    ∃ j0 : Fin N, ∀ p : Fin N, (N : ℤ) ∣ k + (p : ℕ) ↔ p = j0 := by
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 := Int.emod_nonneg (-k) hN.ne'
  have h1 := Int.emod_lt_of_pos (-k) hN
  refine ⟨⟨((-k) % N).toNat, by omega⟩, fun p ↦ ?_⟩
  rw [Fin.ext_iff]
  simp only
  have hp : ((p : ℕ) : ℤ) % N = (p : ℕ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.2)
  constructor
  · intro h
    have : -k ≡ (p : ℕ) [ZMOD N] := Int.modEq_iff_dvd.2 (by simpa [add_comm] using h)
    unfold Int.ModEq at this
    omega
  · intro h
    have : -k ≡ (p : ℕ) [ZMOD N] := by
      unfold Int.ModEq; rw [hp]; omega
    simpa [add_comm] using Int.modEq_iff_dvd.1 this

/-- The Möbius law with `c = C ∈ ℕ` and the constant as a product of two Gauss sums. -/
theorem thetaHat_moebius_nat (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    {a b d : ℤ} (C : ℕ) (hC : 0 < C) (hdet : a * d - b * C = 1) (hb1 : 2 * (N1 : ℤ) ∣ b)
    (hb2 : 2 * (N2 : ℤ) ∣ b) (hc1 : 2 * (N1 : ℤ) ∣ C) (hc2 : 2 * (N2 : ℤ) ∣ C)
    (hd1 : (N1 : ℤ) ∣ d - 1) (hd2 : (N2 : ℤ) ∣ d - 1) (k1 k2 : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 ((a * τ + b) / (C * τ + d)) =
      (C * τ + d) * (moebGauss N1 a C * starRingEnd ℂ (moebGauss N2 a C) /
        (C * (√((N1 : ℝ) * N2) : ℂ))) *
        thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 τ := by
  have hN1r : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2r : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hCr.ne'
  set w : ℂ := τ + (((d : ℝ) / C : ℝ) : ℂ) with hw
  have hwim : w.im = τ.im := by simp [w]
  have hw0 : 0 < w.im := hwim ▸ hτ
  have hz : 0 < (-1 / w).im := by rw [im_neg_inv]; positivity
  have hwne : w ≠ 0 := fun h ↦ by rw [h] at hw0; simp at hw0
  have hCw : (C : ℂ) * τ + d = C * w := by simp only [w]; push_cast; field_simp
  have hden : (C : ℂ) * τ + d ≠ 0 := by rw [hCw]; exact mul_ne_zero hCc hwne
  have hγ : (a * τ + b) / (C * τ + d) =
      (((a : ℝ) / C : ℝ) : ℂ) + (-1 / w) / (((C : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hdetc : (a : ℂ) * d - b * C = 1 := by exact_mod_cast hdet
    rw [div_eq_iff hden, hCw]
    push_cast
    field_simp
    simp only [w]
    push_cast
    field_simp
    linear_combination -hdetc
  rw [hγ, thetaHat_moeb_coset N1 N2 hN1 hN2 h1 h2 a C hC k1 k2 _ hz]
  have hS : ∀ x : ℝ × ℝ, thetaHat N1 N2 c1 c2 x 0 (-1 / w) =
      (-w / (√((N1 : ℝ) * N2) : ℂ)) * ∑ p1 : Fin N1, ∑ p2 : Fin N2,
        thetaHat N1 N2 c1 c2 (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) x w := by
    intro x
    rw [thetaHat_S N1 N2 h1 h2 x 0 w hw0]
    simp only [Bf, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, neg_zero, zero_add]
  simp_rw [hS, hw, thetaHat_add_real]
  rw [moeb_sum_rearr]
  have key : ∀ (p1 : Fin N1) (p2 : Fin N2), (∑ j : Fin C, ∑ l : Fin C,
      moebE (a / C * Qf N1 N2 ((k1 : ℝ) / N1 + (j : ℕ), (k2 : ℝ) / N2 + (l : ℕ))) *
        ∑' n : ℤ × ℤ, thetaHatTerm N1 N2 c1 c2 (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) 0 τ n *
          moebE (d / C * Qf N1 N2 (lpt (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) n) +
            Bf N1 N2 (lpt (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) n)
              (((k1 : ℝ) / N1 + (j : ℕ)) / C, ((k2 : ℝ) / N2 + (l : ℕ)) / C))) =
      thetaHat N1 N2 c1 c2 (((p1 : ℕ) : ℝ) / N1, ((p2 : ℕ) : ℝ) / N2) 0 τ *
        ((if (N1 : ℤ) ∣ k1 + (p1 : ℕ) then moebGauss N1 a C else 0) *
          (if (N2 : ℤ) ∣ k2 + (p2 : ℕ) then starRingEnd ℂ (moebGauss N2 a C) else 0)) := by
    intro p1 p2
    rw [moeb_swap_tsum _ _ _ (summable_norm_thetaHatTerm hN1r hN2r h1 h2 _ 0 τ hτ)
      fun _ _ _ ↦ norm_moebE _]
    simp_rw [moeb_gsum N1 N2 hN1 hN2 C hC hdet hb1 hb2 hc1 hc2 hd1 hd2 k1 k2]
    rw [tsum_mul_right]
    rfl
  simp_rw [key]
  obtain ⟨j0, hj0⟩ := moeb_exists_fin_dvd N1 k1
  obtain ⟨l0, hl0⟩ := moeb_exists_fin_dvd N2 k2
  simp only [hj0, hl0, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  obtain ⟨m1, hm1⟩ := (hj0 j0).2 rfl
  obtain ⟨m2, hm2⟩ := (hl0 l0).2 rfl
  have hp : ((((j0 : ℕ) : ℝ) / N1, ((l0 : ℕ) : ℝ) / N2) : ℝ × ℝ) =
      -((k1 : ℝ) / N1, (k2 : ℝ) / N2) +
        ((((m1, m2) : ℤ × ℤ).1 : ℝ), (((m1, m2) : ℤ × ℤ).2 : ℝ)) := by
    have hm1r : (k1 : ℝ) + ((j0 : ℕ) : ℝ) = N1 * m1 := by exact_mod_cast hm1
    have hm2r : (k2 : ℝ) + ((l0 : ℕ) : ℝ) = N2 * m2 := by exact_mod_cast hm2
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> field_simp
    · linear_combination hm1r
    · linear_combination hm2r
  have hneg := thetaHat_neg (N1 := N1) (N2 := N2) c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 τ
  rw [neg_zero] at hneg
  rw [hp, thetaHat_add_int, hneg]
  have hs : (√((N1 : ℝ) * N2) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  push_cast
  field_simp

lemma moebGauss_mul_conj (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (a : ℤ) (C : ℕ) (hC : 0 < C) :
    moebGauss N1 a C * starRingEnd ℂ (moebGauss N2 a C) =
      ∑ r ∈ Finset.range C ×ˢ Finset.range C,
        cexp (2 * π * I * ((a : ℂ) * Qf N1 N2 ((r.1 : ℝ), (r.2 : ℝ)) / C)) := by
  have hN1r : (N1 : ℝ) ≠ 0 := NeZero.ne _
  have hN2r : (N2 : ℝ) ≠ 0 := NeZero.ne _
  have hCr : (C : ℝ) ≠ 0 := by positivity
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hCr
  rw [moebGauss, moebGauss, map_sum, Finset.sum_mul_sum, Finset.sum_product,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conj_moebE, ← moebE_add, moebE]
  congr 1
  simp only [Qf]
  push_cast
  field_simp
  ring

/-- **The direct Möbius law of `ϑ̂`** for congruence matrices, with the explicit constant
`K = G₀/(c√(N₁N₂))`, `G₀ = Σ_{r ∈ (ℤ/c)²} e(a·Q(r)/c)`: for `γ = (a b; c d) ∈ SL₂(ℤ)` with
`c > 0`, `2N₁, 2N₂ ∣ b, c` and `d ≡ 1 mod N₁, N₂`, and every `μ = (k₁/N₁, k₂/N₂) ∈ A⁻¹ℤ²`,
`ϑ̂_{μ,0}(γτ) = (cτ + d)·K·ϑ̂_{μ,0}(τ)`. -/
theorem thetaHat_moebius_explicit (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1)
    (hN2 : Even N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 0 < c) (hb1 : 2 * (N1 : ℤ) ∣ b)
    (hb2 : 2 * (N2 : ℤ) ∣ b) (hc1 : 2 * (N1 : ℤ) ∣ c) (hc2 : 2 * (N2 : ℤ) ∣ c)
    (hd1 : (N1 : ℤ) ∣ d - 1) (hd2 : (N2 : ℤ) ∣ d - 1) (k1 k2 : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 ((a * τ + b) / (c * τ + d)) =
      (c * τ + d) * ((∑ r ∈ Finset.range c.toNat ×ˢ Finset.range c.toNat,
        cexp (2 * π * I * ((a : ℂ) * Qf N1 N2 ((r.1 : ℝ), (r.2 : ℝ)) / c))) /
          (c * (√((N1 : ℝ) * N2) : ℂ))) *
        thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 τ := by
  obtain ⟨C, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
  have hC : 0 < C := by exact_mod_cast hc
  rw [Int.toNat_natCast]
  push_cast
  rw [← moebGauss_mul_conj N1 N2 a C hC]
  exact thetaHat_moebius_nat N1 N2 hN1 hN2 h1 h2 C hC hdet hb1 hb2 hc1 hc2 hd1 hd2 k1 k2 τ hτ

/-- **The direct Möbius law of `ϑ̂`** for congruence matrices: for `γ = (a b; c d) ∈ SL₂(ℤ)`
with `c > 0`, `2N₁, 2N₂ ∣ b, c` and `d ≡ 1 mod N₁, N₂`, there is one constant `K`, independent
of the characteristic `μ = (k₁/N₁, k₂/N₂)`, with `ϑ̂_{μ,0}(γτ) = (cτ + d)·K·ϑ̂_{μ,0}(τ)`
(`K` is given in `thetaHat_moebius_explicit`). -/
theorem thetaHat_moebius (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (hN1 : Even N1) (hN2 : Even N2)
    {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (hc : 0 < c) (hb1 : 2 * (N1 : ℤ) ∣ b) (hb2 : 2 * (N2 : ℤ) ∣ b)
    (hc1 : 2 * (N1 : ℤ) ∣ c) (hc2 : 2 * (N2 : ℤ) ∣ c) (hd1 : (N1 : ℤ) ∣ d - 1)
    (hd2 : (N2 : ℤ) ∣ d - 1) :
    ∃ K : ℂ, ∀ (k1 k2 : ℤ) (τ : ℂ), 0 < τ.im →
      thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 ((a * τ + b) / (c * τ + d)) =
        (c * τ + d) * K * thetaHat N1 N2 c1 c2 ((k1 : ℝ) / N1, (k2 : ℝ) / N2) 0 τ :=
  ⟨_, fun k1 k2 τ hτ ↦ thetaHat_moebius_explicit N1 N2 hN1 hN2 h1 h2 hdet hc hb1 hb2 hc1 hc2
    hd1 hd2 k1 k2 τ hτ⟩

end QSeries.Indefinite
