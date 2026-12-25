module

public import QSeries.Modular.ThetaResidue
import Mathlib.Tactic

/-!
# Theta series of residue classes under general `Γ₀(2K)`-type matrices

`thetaRes_moebius_unit` generalises `thetaRes_moebius`: for `(a b; c d) ∈ SL(2, ℤ)` with
`c > 0`, `2K ∣ b`, `2K ∣ c` (no condition `a ≡ d ≡ 1 mod K`), the residue class is
multiplied by `a`:
`θ_{K,ν}((aτ + b)/(cτ + d)) = (−i(cτ + d)/(Kc))^{1/2} g(aK, c) θ_{K,ν'}(τ)` for
`ν' ≡ aν mod K`. `thetaRes_moebius_unit_self` is the case `ν' = ν`, `K ∣ (a − 1)ν`.
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups
open UpperHalfPlane hiding I

noncomputable section

namespace QSeries.Modular

/-- **Theta series of residue classes under `(a b; c d)`, general unit `a`**: for
`ad − bc = 1`, `c > 0`, `2K ∣ b`, `2K ∣ c` and `ν' ≡ aν mod K`,
`θ_{K,ν}((aτ + b)/(cτ + d)) = (−i(cτ + d)/(Kc))^{1/2} g(aK, c) θ_{K,ν'}(τ)`
(Poisson summation in the residue classes mod `Kc`). -/
theorem thetaRes_moebius_unit {K : ℕ} (hK : 0 < K) (ν ν' : ℤ) {a b d : ℤ} {C : ℕ}
    (hdet : a * d - b * C = 1) (hC : 0 < C) (hKC : 2 * K ∣ C) (hKb : (2 * K : ℤ) ∣ b)
    (hν : (K : ℤ) ∣ ν' - a * ν) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaRes K ν ((a * τ + b) / (C * τ + d)) =
      (-I * ((C * τ + d) / (K * C))) ^ (1 / 2 : ℂ) * gaussQ (a * K) C * thetaRes K ν' τ := by
  have : NeZero C := ⟨hC.ne'⟩
  obtain ⟨C₀, hC₀⟩ := hKC
  obtain ⟨b₀, hb₀⟩ := hKb
  have hCz : (C : ℤ) = 2 * K * C₀ := by exact_mod_cast hC₀
  have hadK : a * d = 1 + K * (2 * b * C₀) := by linear_combination hdet + b * hCz
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hCc : (C : ℂ) = 2 * K * C₀ := by exact_mod_cast hC₀
  have hC₀0 : (C₀ : ℂ) ≠ 0 := fun h ↦ hC0 (by rw [hCc, h, mul_zero])
  set w : ℂ := C * τ + d with hw
  have hwim : w.im = C * τ.im := by simp [hw]
  have hwpos : 0 < w.im := by rw [hwim]; exact mul_pos (by exact_mod_cast hC) hτ
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hwpos; exact lt_irrefl _ hwpos
  have hdetC : (a : ℂ) * d - b * C = 1 := by exact_mod_cast hdet
  have hbc : (b : ℂ) = 2 * K * b₀ := by exact_mod_cast hb₀
  set σ : ℂ := (a * τ + b) / w with hσ
  have hσ' : σ = a / C - 1 / (C * w) := by
    rw [hσ]; field_simp; rw [hw]; linear_combination (-1 : ℂ) * hdetC
  have hσim : 0 < σ.im := by
    have h1 : ((a : ℂ) / C).im = 0 := by
      rw [show (a : ℂ) / C = ((a / C : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    have h2 : ((C : ℂ) * w).im = C * w.im := by simp
    have h3 : 0 < normSq ((C : ℂ) * w) := normSq_pos.2 (mul_ne_zero hC0 hw0)
    have : 0 < (C : ℝ) * w.im := mul_pos (by exact_mod_cast hC) hwpos
    rw [hσ', sub_im, one_div, inv_im, h1, h2]
    rw [neg_div, zero_sub, neg_neg]
    exact div_pos this h3
  -- the series of `θ_{K,ν}(σ)`, split into the residue classes mod `C`
  set f : ℤ → ℂ := fun n ↦ cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * σ / K) with hf
  have hfs : Summable f := (hasSum_thetaRes hK ν hσim).summable
  let e : ℤ ≃ Fin C × ℤ := (Int.divModEquiv C).trans (Equiv.prodComm _ _)
  have hfe : Summable (f ∘ e.symm) := (e.symm.summable_iff).2 hfs
  have hsplit : thetaRes K ν σ = ∑ r : Fin C, ∑' m : ℤ, f (m * C + ((r : ℕ) : ℤ)) := by
    have h1 : HasSum (f ∘ e.symm) (thetaRes K ν σ) :=
      (e.symm.hasSum_iff).2 (hasSum_thetaRes hK ν hσim)
    have h2 := h1.prod_fiberwise fun r ↦ (hfe.prod_factor r).hasSum
    rw [h2.unique (hasSum_fintype _)]
    rfl
  -- each residue class by Poisson summation
  set s : ℂ := (-I * (w / (K * C))) ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, cpow_eq_zero_iff]
    exact fun h ↦ (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (div_ne_zero hw0 (mul_ne_zero hK0 hC0)))
      h.1
  have hterm : ∀ j t : ℤ, f (t * C + j) =
      cexp (π * I * a * ((K * j + ν : ℤ) : ℂ) ^ 2 / (K * C)) *
        (cexp (-(π * I * ((K * j + ν : ℤ) : ℂ) ^ 2 / (K * C * w))) *
          jacobiTheta₂_term t (-((K * j + ν : ℤ) : ℂ) / w) (-(K * C) / w)) := by
    intro j t
    rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
    simp only [f]
    conv_rhs => rw [← cexp_add_int_mul _ (a * (K * j + ν) * t + a * K ^ 2 * C₀ * t ^ 2)]
    congr 1
    rw [hσ']
    push_cast
    rw [hCc]
    field_simp
    ring
  have hres : ∀ j : ℤ, ∑' t : ℤ, f (t * C + j) =
      cexp (π * I * a * ((K * j + ν : ℤ) : ℂ) ^ 2 / (K * C)) * s *
        jacobiTheta₂ (-((K * j + ν : ℤ) : ℂ) / (K * C)) (w / (K * C)) := by
    intro j
    rw [tsum_congr (hterm j), tsum_mul_left, tsum_mul_left]
    change _ * (_ * jacobiTheta₂ _ _) = _
    have hFE := jacobiTheta₂_functional_equation (-((K * j + ν : ℤ) : ℂ) / (K * C)) (w / (K * C))
    rw [show -((K * j + ν : ℤ) : ℂ) / (K * C) / (w / (K * C)) = -((K * j + ν : ℤ) : ℂ) / w by
        field_simp,
      show -1 / (w / (K * C)) = -(K * C) / w by field_simp] at hFE
    have hE : cexp (-(π * I * ((K * j + ν : ℤ) : ℂ) ^ 2 / (K * C * w))) =
        cexp (-π * I * (-((K * j + ν : ℤ) : ℂ) / (K * C)) ^ 2 / (w / (K * C))) := by
      congr 1; field_simp
    rw [hE, hFE, ← hs]
    field_simp
  -- the theta series in `w/(KC)`
  have hwC : w / (K * C) = τ / K + d / (K * C) := by rw [hw]; field_simp
  have hwCim : 0 < (w / (K * C)).im := by
    rw [hwC, add_im, show (d : ℂ) / (K * C) = ((d / (K * C) : ℝ) : ℂ) by push_cast; rfl, ofReal_im,
      add_zero, show τ / (K : ℂ) = τ / ((K : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]
    exact div_pos hτ (by exact_mod_cast hK)
  have hθ₂ : ∀ R : ℤ, HasSum (fun m : ℤ ↦ cexp (π * I * (m : ℂ) ^ 2 * τ / K) *
      cexp (π * I * (d * m ^ 2 - 2 * m * R) / (K * C))) (jacobiTheta₂ (-(R : ℂ) / (K * C))
        (w / (K * C))) := by
    intro R
    have := ((summable_jacobiTheta₂_term_iff (-(R : ℂ) / (K * C)) (w / (K * C))).2 hwCim).hasSum
    change HasSum _ (jacobiTheta₂ _ _) at this
    convert this using 1
    ext m
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    rw [hw]
    field_simp
    ring
  have hall : HasSum (fun m : ℤ ↦ ∑ r : Fin C,
      cexp (π * I * a * ((K * ((r : ℕ) : ℤ) + ν : ℤ) : ℂ) ^ 2 / (K * C)) * s *
        (cexp (π * I * (m : ℂ) ^ 2 * τ / K) *
          cexp (π * I * (d * m ^ 2 - 2 * m * ((K * ((r : ℕ) : ℤ) + ν : ℤ) : ℂ)) / (K * C))))
      (thetaRes K ν σ) := by
    rw [hsplit]
    refine hasSum_sum fun r _ ↦ ?_
    rw [hres]
    exact (hθ₂ _).mul_left _
  -- the Gauss sums with a linear term
  set h : ℤ → ℂ := fun x ↦ cexp (π * I * a * (x : ℂ) ^ 2 / (K * C)) with hh
  have hper : ∀ x : ℤ, h (x + K * C) = h x := by
    intro x
    simp only [h]
    conv_lhs => rw [← cexp_add_int_mul _ (-(a * x + a * K ^ 2 * C₀))]
    congr 1
    push_cast
    rw [hCc]
    field_simp
    ring
  set H : ℤ → ℂ := fun t ↦ ∑ j : Fin C, h (K * ((j : ℕ) : ℤ) + t) with hH
  have hHp : ∀ t : ℤ, ∀ j : ℤ, h (K * (j + C) + t) = h (K * j + t) := by
    intro t j
    rw [show (K : ℤ) * (j + C) + t = (K * j + t) + K * C by ring, hper]
  have hH1 : ∀ t : ℤ, H (t + K) = H t := by
    intro t
    have := sum_fin_shift (C := C) (fun j ↦ h (K * j + t)) (hHp t) 1
    simp only [H]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  have hH2 : ∀ t : ℤ, H t = cexp (2 * π * I * a * t / K) * H t := by
    intro t
    have := sum_fin_shift (C := C) (fun j ↦ h (K * j + t)) (hHp t) (2 * C₀)
    simp only [H]
    conv_lhs => rw [← this]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [h]
    rw [← Complex.exp_add]
    conv_lhs => rw [← cexp_add_int_mul _ (-(a * ((j : ℕ) : ℤ) + a * C₀))]
    congr 1
    push_cast
    rw [hCc]
    field_simp
    ring
  have hHz : ∀ t : ℤ, ¬ (K : ℤ) ∣ t → H t = 0 := by
    intro t ht
    have h2 := hH2 t
    have hne : cexp (2 * π * I * a * t / K) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hn' : (a : ℂ) * t = n * K := by
        have := hn
        field_simp at this
        linear_combination this
      have hn'' : a * t = n * K := by exact_mod_cast hn'
      apply ht
      exact ⟨d * n - 2 * b * C₀ * t, by linear_combination d * hn'' - t * hadK⟩
    have : (1 - cexp (2 * π * I * a * t / K)) * H t = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  have hHv : ∀ t' : ℤ, H (K * t') = gaussQ (a * K) C := by
    intro t'
    have h0 : H 0 = gaussQ (a * K) C := by
      simp only [H, h, add_zero]
      rw [gaussQ_eq_sum_fin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      push_cast
      field_simp
    induction t' using Int.induction_on with
    | zero => simpa using h0
    | succ k ih => rw [mul_add, mul_one, hH1, ih]
    | pred k ih =>
      rw [← ih]
      conv_rhs => rw [show (K : ℤ) * -(k : ℤ) = K * (-(k : ℤ) - 1) + K by ring, hH1]
  have hgauss : ∀ m : ℤ, ∑ r : Fin C,
      cexp (π * I * a * ((K * ((r : ℕ) : ℤ) + ν : ℤ) : ℂ) ^ 2 / (K * C)) * s *
        (cexp (π * I * (m : ℂ) ^ 2 * τ / K) *
          cexp (π * I * (d * m ^ 2 - 2 * m * ((K * ((r : ℕ) : ℤ) + ν : ℤ) : ℂ)) / (K * C))) =
      s * cexp (π * I * (m : ℂ) ^ 2 * τ / K) * H (ν - d * m) := by
    intro m
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set R : ℤ := K * ((r : ℕ) : ℤ) + ν
    have e1 : cexp (π * I * a * (R : ℂ) ^ 2 / (K * C)) *
        cexp (π * I * (d * m ^ 2 - 2 * m * (R : ℂ)) / (K * C)) =
        h (K * ((r : ℕ) : ℤ) + (ν - d * m)) := by
      rw [← Complex.exp_add]
      simp only [h]
      rw [← cexp_add_int_mul _ (b₀ * (d * m ^ 2 - 2 * m * R))]
      congr 1
      have hR : ((K * ((r : ℕ) : ℤ) + (ν - d * m) : ℤ) : ℂ) = (R : ℂ) - d * m := by
        simp only [R]; push_cast; ring
      rw [hR]
      rw [hbc] at hdetC
      have hN : (π : ℂ) * I * a * ((R : ℂ) - d * m) ^ 2 = π * I * a * R ^ 2 +
          π * I * (d * m ^ 2 - 2 * m * R) + (b₀ * (d * m ^ 2 - 2 * m * R) : ℂ) * (2 * π * I) *
            (K * C) := by
        linear_combination (π * I * (d * m ^ 2 - 2 * m * R)) * hdetC
      rw [hN]
      push_cast
      field_simp
    rw [← e1]
    ring
  simp_rw [hgauss] at hall
  -- reindex the residue class `m ≡ ν' mod K`
  have hsel : HasSum (fun m : ℤ ↦ if (K : ℤ) ∣ m - ν' then cexp (π * I * (m : ℂ) ^ 2 * τ / K)
      else 0) (thetaRes K ν' τ) := by
    have hinj : Function.Injective (fun n : ℤ ↦ (K : ℤ) * n + ν') := by
      intro x y hxy
      have : (K : ℤ) * x = K * y := by simpa using hxy
      exact mul_left_cancel₀ (by exact_mod_cast hK.ne') this
    rw [← hinj.hasSum_iff]
    · convert hasSum_thetaRes hK ν' hτ using 1
      ext n
      simp only [Function.comp_apply, add_sub_cancel_right, dvd_mul_right, ↓reduceIte]
    · intro m hm
      split_ifs with h1
      · obtain ⟨n, hn⟩ := h1
        exact absurd ⟨n, by simp only; linarith⟩ hm
      · rfl
  have hfin := hsel.mul_left (s * gaussQ (a * K) C)
  have heq : ∀ m : ℤ, s * cexp (π * I * (m : ℂ) ^ 2 * τ / K) * H (ν - d * m) =
      s * gaussQ (a * K) C * (if (K : ℤ) ∣ m - ν' then cexp (π * I * (m : ℂ) ^ 2 * τ / K)
        else 0) := by
    intro m
    obtain ⟨w', hw'⟩ := hν
    by_cases hm : (K : ℤ) ∣ m - ν'
    · simp only [hm, ↓reduceIte]
      obtain ⟨v, hv⟩ := hm
      rw [show ν - d * m = K * (-(2 * b * C₀ * ν + d * w' + d * v)) by
        linear_combination -d * hv - d * hw' - ν * hadK, hHv]
      ring
    · simp only [hm, ↓reduceIte]
      rw [hHz, mul_zero, mul_zero]
      rintro ⟨v, hv⟩
      exact hm ⟨-(w' + a * v + 2 * b * C₀ * m), by
        linear_combination -a * hv - hw' - m * hadK⟩
  simp_rw [heq] at hall
  exact hall.unique hfin

/-- `thetaRes_moebius_unit` for `ν' = ν`, when `K ∣ (a − 1)ν`. -/
theorem thetaRes_moebius_unit_self {K : ℕ} (hK : 0 < K) (ν : ℤ) {a b d : ℤ} {C : ℕ}
    (hdet : a * d - b * C = 1) (hC : 0 < C) (hKC : 2 * K ∣ C) (hKb : (2 * K : ℤ) ∣ b)
    (hν : (K : ℤ) ∣ (a - 1) * ν) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaRes K ν ((a * τ + b) / (C * τ + d)) =
      (-I * ((C * τ + d) / (K * C))) ^ (1 / 2 : ℂ) * gaussQ (a * K) C * thetaRes K ν τ :=
  thetaRes_moebius_unit hK ν ν hdet hC hKC hKb
    (by rw [show ν - a * ν = -((a - 1) * ν) by ring]; exact hν.neg_right) hτ

end QSeries.Modular
