module

public import QSeries.Modular.ThetaCongruence
import Mathlib.Tactic

/-!
# Theta series of residue classes

`thetaRes K ν τ = θ_{K,ν}(τ) = Σ_{M ≡ ν (K)} e^{πiM²τ/K}` (the theta series of the coset
`ν/√K + √K ℤ` of the lattice `√K ℤ` with the form `x²/2`). We prove

* `thetaRes_eq`, `thetaRes_eq_thetaChar`: `θ_{K,ν}(τ) = e^{πiν²τ/K} ϑ₂(ντ, Kτ)
  = e^{πiα/2} Θ_{(α, −1/2)}(Kτ)`, `α = ν/K − 1/2`;
* `thetaRes_add_int`: `θ_{K,ν}(τ + n) = θ_{K,ν}(τ)` for `2K ∣ n`;
* `thetaRes_moebius`: **the transformation through a Gauss sum** (Poisson summation in the
  residue classes mod `Kc`): for `(a b; c d) ∈ SL(2, ℤ)` with `c > 0`, `2K ∣ b`, `2K ∣ c`,
  `a ≡ d ≡ 1 mod K`,
  `θ_{K,ν}((aτ + b)/(cτ + d)) = (−i(cτ + d)/(Kc))^{1/2} g(aK, c) θ_{K,ν}(τ)`; the multiplier
  does not depend on `ν`;
* `gaussQ_mul_scale`, `gaussQ_one_two_mul`: `g(xK, KA) = K g(x, A)` for even `A`, and
  `g(1, 2A) = (1 + i)√A` (from `jacobiTheta_moebius` at `(1 0; 2A 1)` and the `S`-law of `θ`
  at `τ = i/(2A)`).
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups
open UpperHalfPlane hiding I

noncomputable section

namespace QSeries.Modular

/-- `θ_{K,ν}(τ) = Σ_{M ≡ ν (K)} e^{πiM²τ/K}`. -/
def thetaRes (K : ℕ) (ν : ℤ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * τ / K)

lemma thetaRes_term {K : ℕ} (hK : 0 < K) (ν n : ℤ) (τ : ℂ) :
    cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * τ / K) =
      cexp (π * I * ν ^ 2 * τ / K) * jacobiTheta₂_term n (ν * τ) (K * τ) := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma im_natCast_mul_pos' {K : ℕ} (hK : 0 < K) {τ : ℂ} (hτ : 0 < τ.im) : 0 < ((K : ℂ) * τ).im := by
  simpa using mul_pos (by exact_mod_cast hK : (0 : ℝ) < K) hτ

lemma hasSum_thetaRes {K : ℕ} (hK : 0 < K) (ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ cexp (π * I * ((K * n + ν : ℤ) : ℂ) ^ 2 * τ / K)) (thetaRes K ν τ) := by
  refine Summable.hasSum ?_
  simp_rw [thetaRes_term hK]
  exact ((summable_jacobiTheta₂_term_iff _ _).2 (im_natCast_mul_pos' hK hτ)).mul_left _

/-- `θ_{K,ν}(τ) = e^{πiν²τ/K} ϑ₂(ντ, Kτ)`. -/
lemma thetaRes_eq {K : ℕ} (hK : 0 < K) (ν : ℤ) (τ : ℂ) :
    thetaRes K ν τ = cexp (π * I * ν ^ 2 * τ / K) * jacobiTheta₂ (ν * τ) (K * τ) := by
  rw [thetaRes, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr fun n ↦ thetaRes_term hK ν n τ

/-- `θ_{K,ν}(τ) = e^{πiα/2} Θ_{(α, −1/2)}(Kτ)`, `α = ν/K − 1/2`. -/
lemma thetaRes_eq_thetaChar {K : ℕ} (hK : 0 < K) (ν : ℤ) (τ : ℂ) :
    thetaRes K ν τ = cexp (π * I * (((ν / K - 1 / 2) / 2 : ℝ) : ℂ)) *
      thetaChar ((ν / K - 1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) (K * τ) := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [thetaRes_eq hK, thetaChar, oddTheta]
  have harg : (((ν / K - 1 / 2 : ℝ) : ℂ)) * (K * τ) + ((-1 / 2 : ℝ) : ℂ) + 1 / 2 + (K * τ) / 2 =
      ν * τ := by
    push_cast; field_simp; ring
  rw [harg, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

lemma differentiableAt_thetaRes {K : ℕ} (hK : 0 < K) (ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (thetaRes K ν) τ := by
  have h : thetaRes K ν = fun τ ↦ cexp (π * I * (((ν / K - 1 / 2) / 2 : ℝ) : ℂ)) *
      thetaChar ((ν / K - 1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ) (K * τ) :=
    funext fun τ ↦ thetaRes_eq_thetaChar hK ν τ
  rw [h]
  refine DifferentiableAt.const_mul ?_ _
  exact (differentiableAt_thetaChar _ _ (im_natCast_mul_pos' hK hτ)).comp τ
    ((differentiableAt_id).const_mul _)

/-- **`T`-law**: `θ_{K,ν}(τ + n) = θ_{K,ν}(τ)` for `2K ∣ n`. -/
lemma thetaRes_add_int {K : ℕ} (hK : 0 < K) (ν : ℤ) (τ : ℂ) {n : ℤ} (hn : (2 * K : ℤ) ∣ n) :
    thetaRes K ν (τ + n) = thetaRes K ν τ := by
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  obtain ⟨j, rfl⟩ := hn
  refine tsum_congr fun m ↦ ?_
  conv_rhs => rw [← cexp_add_int_mul _ ((K * m + ν) ^ 2 * j)]
  congr 1
  push_cast
  field_simp

/-! ## The transformation through a Gauss sum -/

/-- **Theta series of residue classes under `(a b; c d)`**: for `ad − bc = 1`, `c > 0`,
`2K ∣ b`, `2K ∣ c` and `a ≡ d ≡ 1 mod K`,
`θ_{K,ν}((aτ + b)/(cτ + d)) = (−i(cτ + d)/(Kc))^{1/2} g(aK, c) θ_{K,ν}(τ)`
(Poisson summation in the residue classes mod `Kc`). -/
theorem thetaRes_moebius {K : ℕ} (hK : 0 < K) (ν : ℤ) {a b d : ℤ} {C : ℕ}
    (hdet : a * d - b * C = 1) (hC : 0 < C) (hKC : 2 * K ∣ C) (hKb : (2 * K : ℤ) ∣ b)
    (ha : (K : ℤ) ∣ a - 1) (hd : (K : ℤ) ∣ d - 1) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaRes K ν ((a * τ + b) / (C * τ + d)) =
      (-I * ((C * τ + d) / (K * C))) ^ (1 / 2 : ℂ) * gaussQ (a * K) C * thetaRes K ν τ := by
  have : NeZero C := ⟨hC.ne'⟩
  obtain ⟨C₀, hC₀⟩ := hKC
  obtain ⟨b₀, hb₀⟩ := hKb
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
      obtain ⟨u, hu⟩ := ha
      exact ⟨n - u * t, by linear_combination hn'' - t * hu⟩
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
  -- reindex the residue class `m ≡ ν mod K`
  have hsel : HasSum (fun m : ℤ ↦ if (K : ℤ) ∣ m - ν then cexp (π * I * (m : ℂ) ^ 2 * τ / K)
      else 0) (thetaRes K ν τ) := by
    have hinj : Function.Injective (fun n : ℤ ↦ (K : ℤ) * n + ν) := by
      intro x y hxy
      have : (K : ℤ) * x = K * y := by simpa using hxy
      exact mul_left_cancel₀ (by exact_mod_cast hK.ne') this
    rw [← hinj.hasSum_iff]
    · convert hasSum_thetaRes hK ν hτ using 1
      ext n
      simp only [Function.comp_apply, add_sub_cancel_right, dvd_mul_right, ↓reduceIte]
    · intro m hm
      split_ifs with h1
      · obtain ⟨n, hn⟩ := h1
        exact absurd ⟨n, by simp only; linarith⟩ hm
      · rfl
  have hfin := hsel.mul_left (s * gaussQ (a * K) C)
  have heq : ∀ m : ℤ, s * cexp (π * I * (m : ℂ) ^ 2 * τ / K) * H (ν - d * m) =
      s * gaussQ (a * K) C * (if (K : ℤ) ∣ m - ν then cexp (π * I * (m : ℂ) ^ 2 * τ / K)
        else 0) := by
    intro m
    obtain ⟨u, hu⟩ := hd
    by_cases hm : (K : ℤ) ∣ m - ν
    · simp only [hm, ↓reduceIte]
      obtain ⟨v, hv⟩ := hm
      rw [show ν - d * m = K * (-(v + u * m)) by linear_combination -hv - m * hu, hHv]
      ring
    · simp only [hm, ↓reduceIte]
      rw [hHz, mul_zero, mul_zero]
      rintro ⟨v, hv⟩
      exact hm ⟨-(v + u * m), by linear_combination -hv - m * hu⟩
  simp_rw [heq] at hall
  exact hall.unique hfin

/-! ## Gauss sums -/

/-- `g(xK, KA) = K g(x, A)` for even `A`. -/
lemma gaussQ_mul_scale (x : ℤ) (K : ℕ) {A : ℕ} (hA : Even A) :
    gaussQ (x * K) (K * A) = K * gaussQ x A := by
  rcases Nat.eq_zero_or_pos A with rfl | hA0
  · simp [gaussQ]
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp [gaussQ]
  have hA0' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
  have hK0' : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  set F : ℕ → ℂ := fun r ↦ cexp (π * I * x * (r : ℂ) ^ 2 / A) with hF
  have hterm : ∀ r : ℕ,
      cexp (π * I * ((x * K : ℤ) : ℂ) * (r : ℂ) ^ 2 / ((K * A : ℕ) : ℂ)) = F r := by
    intro r; simp only [F]; congr 1; push_cast; field_simp
  rw [gaussQ, Finset.sum_congr rfl fun r _ ↦ hterm r]
  have hper : ∀ n m : ℕ, F (n + A * m) = F n := fun n m ↦ by
    simpa [F] using cexp_quad_nat (a := x) hA hA0 n m
  clear hterm
  induction K with
  | zero => simp
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [gaussQ, F]
    rw [show (K + 1) * A = K * A + A by ring, Finset.sum_range_add,
      ih hK (by exact_mod_cast hK.ne')]
    have : ∑ r ∈ Finset.range A, F (K * A + r) = gaussQ x A := by
      rw [gaussQ]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show K * A + r = r + A * K by ring, hper]
    rw [this]
    push_cast
    ring

/-- `θ(−1/z) = (−iz)^{1/2} θ(z)`. -/
lemma jacobiTheta_neg_inv {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-1 / z) = (-I * z) ^ (1 / 2 : ℂ) * jacobiTheta z := by
  have := jacobiTheta_S_smul ⟨z, hz⟩
  rw [UpperHalfPlane.modular_S_smul] at this
  convert this using 2
  simp [neg_div]

lemma jacobiTheta_sub_two_mul (z : ℂ) (A : ℕ) : jacobiTheta (z - 2 * A) = jacobiTheta z := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [← ih, ← jacobiTheta_two_add (z - 2 * ((A + 1 : ℕ) : ℂ))]
    congr 1
    push_cast
    ring

/-- **The quadratic Gauss sum** `g(1, 2A) = Σ_{r<2A} e^{πir²/(2A)} = (1 + i)√A`. -/
theorem gaussQ_one_two_mul {A : ℕ} (hA : 0 < A) :
    gaussQ 1 (2 * A) = (1 + I) * (Real.sqrt A : ℂ) := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  set τ₀ : ℂ := I / (2 * A) with hτ₀
  have hτ₀im : 0 < τ₀.im := by
    rw [hτ₀, show I / (2 * (A : ℂ)) = ((1 / (2 * A) : ℝ) : ℂ) * I by push_cast; ring,
      mul_comm, I_mul_im, ofReal_re]
    positivity
  have hθ0 : jacobiTheta τ₀ ≠ 0 := jacobiTheta_ne_zero ⟨τ₀, hτ₀im⟩
  -- the Gauss-sum side
  have hM := jacobiTheta_moebius (a := 1) (b := 0) (d := 1) (C := 2 * A) (by ring)
    (by omega) ⟨A, by push_cast; ring⟩ ⟨0, by simp⟩ hτ₀im
  -- the `S`-law side
  set z₀ : ℂ := -1 / τ₀ - 2 * A with hz₀
  have hz₀' : z₀ = 2 * A * I - 2 * A := by
    rw [hz₀, hτ₀]; field_simp; ring_nf; rw [I_sq]; ring
  have hz₀im : 0 < z₀.im := by
    rw [hz₀']; simpa using hA
  have harg : ((1 : ℤ) * τ₀ + (0 : ℤ)) / (((2 * A : ℕ) : ℂ) * τ₀ + (1 : ℤ)) = -1 / z₀ := by
    have hI1 : I + 1 ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    have hI2 : I - 1 ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    rw [hz₀', hτ₀]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [harg, jacobiTheta_neg_inv hz₀im, hz₀, jacobiTheta_sub_two_mul,
    jacobiTheta_neg_inv hτ₀im] at hM
  rw [← hz₀, hz₀'] at hM
  have e1 : -I * (2 * A * I - 2 * A) = ((2 * A : ℝ) : ℂ) * (1 + I) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have e2 : -I * τ₀ = ((1 / (2 * A) : ℝ) : ℂ) := by
    rw [hτ₀]; push_cast; field_simp; rw [I_sq]; ring
  have e3 : -I * ((((2 * A : ℕ) : ℂ) * τ₀ + (1 : ℤ)) / ((2 * A : ℕ) : ℂ)) =
      ((1 / (2 * A) : ℝ) : ℂ) * (1 - I) := by
    rw [hτ₀]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [e1, e2, e3] at hM
  have hsplit : ∀ (r : ℝ) (u : ℂ), 0 < r →
      (r * u) ^ (1 / 2 : ℂ) = (r : ℂ) ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ) :=
    fun r u hr ↦ by
      refine mul_cpow ?_ _
      rw [arg_ofReal_of_nonneg hr.le, zero_add]
      exact arg_mem_Ioc u
  rw [hsplit _ _ (by positivity), hsplit _ _ (by positivity)] at hM
  set u : ℂ := (1 + I) ^ (1 / 2 : ℂ) with hu
  set u' : ℂ := (1 - I) ^ (1 / 2 : ℂ) with hu'
  set ρ : ℂ := (((1 / (2 * A) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) with hρ
  have hρ0 : ρ ≠ 0 := by
    rw [hρ, Ne, cpow_eq_zero_iff]; exact fun h ↦ by
      have := h.1; rw [ofReal_eq_zero] at this; exact absurd this (by positivity)
  have key : u' * gaussQ 1 (2 * A) = ((2 * A : ℝ) : ℂ) ^ (1 / 2 : ℂ) * u := by
    have : ρ * (u' * gaussQ 1 (2 * A) - ((2 * A : ℝ) : ℂ) ^ (1 / 2 : ℂ) * u) *
        jacobiTheta τ₀ = 0 := by
      push_cast at hM ⊢
      linear_combination -hM
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hρ0)
    · exact absurd h hθ0
  -- `u' = conj u`, `u u' = √2`
  have hconj : u' = (starRingEnd ℂ) u := by
    rw [hu', hu, show (1 - I) = (starRingEnd ℂ) (1 + I) by rw [map_add, map_one, conj_I]; ring,
      conj_cpow _ _ (by
        rw [show (1 + I) = ((1 : ℝ) : ℂ) + (1 : ℝ) * I by push_cast; ring]
        intro h
        have := Complex.arg_eq_pi_iff.1 h
        norm_num at this)]
    congr 2
    rw [map_div₀, map_one, map_ofNat]
  have hsq : (u * u') ^ 2 = 2 := by
    rw [mul_pow, hu, hu', show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, cpow_nat_inv_pow _
      two_ne_zero, cpow_nat_inv_pow _ two_ne_zero]
    ring_nf; rw [I_sq]; ring
  have hreal : u * u' = ((normSq u : ℝ) : ℂ) := by
    rw [hconj, mul_conj]
  have hnn : 0 ≤ normSq u := normSq_nonneg u
  have hrt : normSq u = Real.sqrt 2 := by
    rw [hreal] at hsq
    have h2 : (normSq u) ^ 2 = 2 := by exact_mod_cast hsq
    rw [← h2, Real.sqrt_sq hnn]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsA : ((2 * A : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 * Real.sqrt A : ℝ) : ℂ) := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rfl
  have huu : u ^ 2 = 1 + I := by
    rw [hu, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, cpow_nat_inv_pow _ two_ne_zero]
  -- solve for `g`
  have : ((Real.sqrt 2 : ℝ) : ℂ) * gaussQ 1 (2 * A) =
      ((Real.sqrt 2 : ℝ) : ℂ) * ((1 + I) * (Real.sqrt A : ℂ)) := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) * gaussQ 1 (2 * A) = (u * u') * gaussQ 1 (2 * A) := by
          rw [hreal, hrt]
      _ = u * (u' * gaussQ 1 (2 * A)) := by ring
      _ = u * (((Real.sqrt 2 * Real.sqrt A : ℝ) : ℂ) * u) := by rw [key, hsA]
      _ = ((Real.sqrt 2 : ℝ) : ℂ) * (u ^ 2 * (Real.sqrt A : ℂ)) := by push_cast; ring
      _ = _ := by rw [huu]
  exact mul_left_cancel₀ (by exact_mod_cast hs2.ne') this

end QSeries.Modular
