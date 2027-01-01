module

public import QSeries.ClassNumber.ZagierTheorem
public import QSeries.IndefTwo.MoebiusGauss
public import QSeries.Modular.ThetaPairForm
import Mathlib.Tactic

/-!
# `θ(Mτ)` and `Ĥ(Mτ)` on `Γ₀(4M)`, the odd theta series, and `U₂` at `2τ`

With `θ(τ) = Σ_n q^{n²}` (`th3`) and Zagier's `Ĥ` (`zagierHat`):

* `th3_scale_moebius`: for `M > 0` and `γ = (a b; c d) ∈ SL₂(ℤ)` with `4M ∣ c`,
  `θ(M·γτ)θ(τ) = (M / d)·θ(γτ)θ(Mτ)`, `(M / d)` the Jacobi symbol of `d mod 4M`
  (`moebChi M 1 d`); so `θ(Mτ)` has the multiplier of `θ` times `(M / d)` (Shimura). The proof
  compares the Gauss sums of the two theta laws: `√M·g(a, 2k) = (M / a)·g(a, 2Mk)` from the
  Jacobi-symbol evaluation `moebKpos_eq` of `QSeries.IndefTwo.MoebiusGauss`;
* `zagierHat_scale_moebius`: `Ĥ(M·γτ)θ(τ)³ = (M / d)·θ(γτ)³Ĥ(Mτ)` (Zagier's theorem
  `zagierHat_Gamma0_four` at `Mτ`);
* `hasSum_th3_odd`, `two_mul_oddTh`: `Σ_{k odd} q^{k²} = θ(τ) − θ(4τ)`, and the odd theta series
  `oddTh τ = Σ_{n ≥ 1 odd} q^{n²}` (over `ℕ`) is `(θ(τ) − θ(4τ))/2`;
* `oddTh_scale_moebius`: for `16M ∣ c`, `oddTh(M·γτ)θ(τ) = (M / d)·θ(γτ)·oddTh(Mτ)` (from
  `th3_scale_moebius` at `M` and `4M`, with `(4M / d) = (M / d)`, `moebChi_four_mul`);
  `moebChi_eq_jacobi_of_dvd`: `(M / d)` read off at `d mod 4L` for any `M ∣ L`;
* `unaryU2_two_mul`: `U₂(0, 0; 2τ)` for `N = 2` is `U₂(0, 0; τ)/2` for `N = 4`; so the
  non-holomorphic part of `Ĥ(2τ)` is `U₂^{(4)}(0, 0; τ)/16`.
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Indefinite QSeries.Modular QSeries.IndefTwo

namespace QSeries.ClassNumber

/-! ## Odd parts of `θ` -/

lemma summable_th3Term {σ : ℂ} (hσ : 0 < σ.im) : Summable (th3Term σ) :=
  (summable_norm_th3Term σ hσ).of_norm

lemma th3Term_two_mul (σ : ℂ) (k : ℤ) : th3Term σ (2 * k) = th3Term (4 * σ) k := by
  rw [th3Term, th3Term]; congr 1; push_cast; ring

/-- **The odd part of `θ`**: `Σ_{k odd} q^{k²} = θ(σ) − θ(4σ)`. -/
theorem hasSum_th3_odd {σ : ℂ} (hσ : 0 < σ.im) :
    HasSum (fun k : ℤ ↦ if k % 2 = 1 then th3Term σ k else 0) (th3 σ - th3 (4 * σ)) := by
  have h4 : 0 < (4 * σ).im := by simp; linarith
  have hall : HasSum (th3Term σ) (th3 σ) := (summable_th3Term hσ).hasSum
  have hs4 : HasSum (th3Term (4 * σ)) (th3 (4 * σ)) := (summable_th3Term h4).hasSum
  have heven : HasSum (fun k : ℤ ↦ if k % 2 = 0 then th3Term σ k else 0) (th3 (4 * σ)) := by
    have hinj : Function.Injective (fun k : ℤ ↦ 2 * k) := fun x y h ↦ by simpa using h
    rw [← hinj.hasSum_iff]
    · convert hs4 using 1
      funext k
      simp only [Function.comp_apply, Int.mul_emod_right, ↓reduceIte, th3Term_two_mul]
    · intro k hk
      have : k % 2 ≠ 0 := by
        intro h0; exact hk ⟨k / 2, by simp only; omega⟩
      simp [this]
  convert hall.sub heven using 1
  funext k
  split_ifs with h1 h2 <;> first | ring1 | (exfalso; omega)

lemma th3Term_neg (σ : ℂ) (k : ℤ) : th3Term σ (-k) = th3Term σ k := by
  rw [th3Term, th3Term]; push_cast; ring_nf

/-- `oddTh σ = Σ_{n ≥ 1 odd} e^{2πiσn²}`. -/
def oddTh (σ : ℂ) : ℂ :=
  ∑' n : ℕ, if n % 2 = 1 then cexp (2 * π * I * σ * (n : ℂ) ^ 2) else 0

lemma oddTerm_eq (σ : ℂ) (n : ℕ) :
    (if n % 2 = 1 then cexp (2 * π * I * σ * (n : ℂ) ^ 2) else 0) =
      if (n : ℤ) % 2 = 1 then th3Term σ n else 0 := by
  have : ((n : ℤ) % 2 = 1) ↔ n % 2 = 1 := by omega
  simp only [this, th3Term, Int.cast_natCast]

/-- **The odd theta series**: `2·oddTh σ = θ(σ) − θ(4σ)`, and the series converges. -/
theorem hasSum_oddTh {σ : ℂ} (hσ : 0 < σ.im) :
    HasSum (fun n : ℕ ↦ if n % 2 = 1 then cexp (2 * π * I * σ * (n : ℂ) ^ 2) else 0)
      ((th3 σ - th3 (4 * σ)) / 2) := by
  have h := (hasSum_th3_odd hσ).nat_add_neg
  simp only [show ((0 : ℤ) % 2 = 1) = False by decide, ite_false, add_zero] at h
  have h2 := h.div_const 2
  convert h2 using 1
  funext n
  have hp : ((-(n : ℤ)) % 2 = 1) ↔ ((n : ℤ) % 2 = 1) := by omega
  rw [oddTerm_eq]
  simp only [hp, th3Term_neg]
  split_ifs <;> ring

theorem two_mul_oddTh {σ : ℂ} (hσ : 0 < σ.im) : 2 * oddTh σ = th3 σ - th3 (4 * σ) := by
  rw [oddTh, (hasSum_oddTh hσ).tsum_eq]; ring

/-! ## `θ(Mτ)` and `Ĥ(Mτ)` on `Γ₀(4M)` -/

lemma moebChi_one_right (M : ℕ) (hM : 0 < M) : moebChi M 1 1 = 1 := by
  rw [moebChi]
  have : ((1 : ℤ) % ((4 * (M * 1) : ℕ) : ℤ)).toNat = 1 := by
    rw [Int.emod_eq_of_lt (by norm_num) (by push_cast; omega)]; rfl
  rw [this, jacobiSym.one_right]

/-- **The Gauss sums of `θ(Mτ)` and `θ(τ)`**: `√M·g(a, 2k) = (M / a)·g(a, 2Mk)` for
`ad − 4Mkb = 1`. -/
lemma sqrt_gauss_scale {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {a b d : ℤ}
    (hdet : a * d - b * (4 * M * k) = 1) :
    (√(M : ℝ) : ℂ) * gaussQ a (2 * k) = moebChi M 1 a * gaussQ a (2 * M * k) := by
  set C : ℕ := 2 * M * k with hC
  have hC0 : 0 < C := by positivity
  have hdet' : a * d - (2 * b) * (C : ℤ) = 1 := by rw [hC]; push_cast; linear_combination hdet
  have hK := moebKpos_eq M 1 hM one_pos 0 0 C hC0 hdet' ⟨k, by rw [hC]; push_cast; ring⟩
    ⟨M * k, by rw [hC]; push_cast; ring⟩
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨j * d - b * 2 * M * k, by rw [← hdet, hj]; ring⟩
      omega
    · exact h
  rw [moebKpos, twGauss_eq_mul_gaussQ hM ha 0 hC0 (k := k) (by rw [hC]),
    twGauss_eq_mul_gaussQ one_pos ha 0 hC0 (k := M * k) (by rw [hC]; ring)] at hK
  simp only [zero_pow two_ne_zero, Int.cast_zero, mul_zero, zero_mul, zero_div, sub_zero,
    neg_zero, Complex.exp_zero, one_mul, Nat.cast_one, mul_one] at hK
  rw [show 2 * (M * k) = C by rw [hC]; ring] at hK
  have hcop : IsCoprime a (C : ℤ) := ⟨d, -(2 * b), by linear_combination hdet'⟩
  have hconj := gaussQ_mul_conj ⟨M * k, by rw [hC]; ring⟩ hC0 hcop
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hC0' : (C : ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
  have hs : (√(M : ℝ) : ℂ) * √(M : ℝ) = M := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have hs0 : (√(M : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by exact_mod_cast hM)).ne'
  rw [div_eq_iff (mul_ne_zero hC0' hs0)] at hK
  refine mul_left_cancel₀ (mul_ne_zero hC0' hs0) ?_
  linear_combination ((C : ℂ) * gaussQ a (2 * k)) * hs + gaussQ a C * hK -
    ((M : ℂ) * gaussQ a (2 * k)) * hconj

/-- `(M / d)` takes the values `0, ±1`, so it is its own cube. -/
lemma moebChi_cube (N1 N2 : ℕ) (x : ℤ) : (moebChi N1 N2 x : ℂ) ^ 3 = moebChi N1 N2 x := by
  rw [moebChi]
  rcases jacobiSym.trichotomy ((N1 * N2 : ℕ) : ℤ) ((x % ((4 * (N1 * N2) : ℕ) : ℤ)).toNat) with
    h | h | h <;> rw [h] <;> norm_num

/-- **`θ(Mτ)` under `Γ₀(4M)`, `c > 0`**: for `ad − 4Mkb = 1`,
`θ(M·γτ)θ(τ) = (M / d)·θ(γτ)θ(Mτ)`. -/
theorem th3_scale_moebius_pos {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {a b d : ℤ}
    (hdet : a * d - b * (4 * M * k) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    th3 (M * ((a * τ + b) / (((4 * M * k : ℤ) : ℂ) * τ + d))) * th3 τ =
      moebChi M 1 d * (th3 ((a * τ + b) / (((4 * M * k : ℤ) : ℂ) * τ + d)) * th3 (M * τ)) := by
  have hMτ : 0 < ((M : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have h1 := th3_moebius_G4 (k := M * k) (by positivity) (a := a) (b := b) (d := d)
    (by push_cast; linear_combination hdet) hτ
  have h2 := th3_moebius_G4 (k := k) hk (a := a) (b := M * b) (d := d)
    (by linear_combination hdet) hMτ
  set w : ℂ := ((4 * M * k : ℤ) : ℂ) * τ + d with hw
  have hw0 : w ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 : w.im = 4 * M * k * τ.im := by simp [hw]
    rw [h2, Complex.zero_im] at h1
    have : (0 : ℝ) < 4 * M * k * τ.im := by positivity
    linarith
  have e1 : (((4 * ((M * k : ℕ) : ℤ)) : ℤ) : ℂ) * τ + d = w := by rw [hw]; push_cast; ring
  have e2 : (((4 * (k : ℤ)) : ℤ) : ℂ) * (M * τ) + d = w := by rw [hw]; push_cast; ring
  have e3 : (M : ℂ) * ((a * τ + b) / w) = (a * (M * τ) + ((M * b : ℤ) : ℂ)) / w := by
    field_simp; push_cast; ring
  rw [e1] at h1
  rw [e2, ← e3] at h2
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e4 : -I * (w / ((2 * k : ℕ) : ℂ)) =
      ((M : ℝ) : ℂ) * (-I * (w / ((2 * (M * k) : ℕ) : ℂ))) := by
    push_cast; field_simp
  rw [e4, cpow_half_ofReal_mul (by exact_mod_cast hM)] at h2
  have hg := sqrt_gauss_scale hM hk (a := a) (b := b) (d := d) hdet
  rw [moebChi_eq_of_det M 1 hM one_pos hdet ⟨k, by push_cast; ring⟩] at hg
  rw [show 2 * M * k = 2 * (M * k) by ring] at hg
  rw [h1, h2]
  linear_combination ((-I * (w / ((2 * (M * k) : ℕ) : ℂ))) ^ (1 / 2 : ℂ) * th3 τ *
    th3 (M * τ)) * hg

lemma odd_d_of_four_dvd {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 4 ∣ c) : Odd d := by
  obtain ⟨k, hk⟩ := hc
  rcases Int.even_or_odd d with ⟨j, hj⟩ | h
  · exfalso
    have : (2 : ℤ) ∣ 1 := ⟨a * j - b * 2 * k, by rw [← hdet, hj, hk]; ring⟩
    omega
  · exact h

/-- **`θ(Mτ)` under `Γ₀(4M)`**: for `ad − bc = 1` with `4M ∣ c`,
`θ(M·γτ)θ(τ) = (M / d)·θ(γτ)θ(Mτ)` (`(M / d) = moebChi M 1 d`; the hypothesis
`(M / −1) = 1` is the evenness of the character `(M / ·)`). -/
theorem th3_scale_moebius {M : ℕ} (hM : 0 < M) (hneg : moebChi M 1 (-1) = 1) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (hc : 4 * (M : ℤ) ∣ c) {τ : ℂ} (hτ : 0 < τ.im) :
    th3 (M * ((a * τ + b) / (c * τ + d))) * th3 τ =
      moebChi M 1 d * (th3 ((a * τ + b) / (c * τ + d)) * th3 (M * τ)) := by
  have hd := odd_d_of_four_dvd hdet (dvd_trans ⟨M, by ring⟩ hc)
  obtain ⟨k, rfl⟩ := hc
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    have hm0 : 0 < m := by omega
    have h := th3_scale_moebius_pos hM hm0 (a := -a) (b := -b) (d := -d)
      (by rw [hm] at hdet; linear_combination hdet) hτ
    have e1 : (((4 * M * m : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ)) =
        -((((4 * (M : ℤ) * k) : ℤ) : ℂ) * τ + d) := by
      rw [hm]; push_cast; ring
    have e2 : (((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ)) = -(a * τ + b) := by push_cast; ring
    have hχ : moebChi M 1 (-d) = moebChi M 1 d := by
      have := moebChi_mul M 1 hM one_pos (x := -1) (y := d) ⟨-1, by norm_num⟩ hd
      rw [neg_one_mul] at this; rw [this, hneg, one_mul]
    rw [e1, e2, neg_div_neg_eq, hχ] at h
    exact h
  · have had : a * d = 1 := by linarith
    have hMτ : ∀ n : ℤ, th3 (M * (τ + n)) = th3 (M * τ) := fun n ↦ by
      rw [show (M : ℂ) * (τ + n) = M * τ + ((M * n : ℤ) : ℂ) by push_cast; ring, th3_add_int]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : ((1 : ℤ) * τ + b) / (((4 * (M : ℤ) * 0 : ℤ) : ℂ) * τ + (1 : ℤ)) = τ + b := by
        push_cast; ring
      rw [e, hMτ, th3_add_int, moebChi_one_right M hM]
      push_cast; ring
    · have e : ((-1 : ℤ) * τ + b) / (((4 * (M : ℤ) * 0 : ℤ) : ℂ) * τ + (-1 : ℤ)) =
          τ + ((-b : ℤ) : ℂ) := by
        push_cast; ring
      rw [e, hMτ, th3_add_int, hneg]
      push_cast; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hm : 0 < m := by exact_mod_cast hk
    exact th3_scale_moebius_pos hM hm (by linear_combination hdet) hτ

/-- **`Ĥ(Mτ)` under `Γ₀(4M)`**: for `ad − bc = 1` with `4M ∣ c`,
`Ĥ(M·γτ)θ(τ)³ = (M / d)·θ(γτ)³Ĥ(Mτ)`. -/
theorem zagierHat_scale_moebius {M : ℕ} (hM : 0 < M) (hneg : moebChi M 1 (-1) = 1)
    {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 4 * (M : ℤ) ∣ c) {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat (M * ((a * τ + b) / (c * τ + d))) * th3 τ ^ 3 =
      moebChi M 1 d * (th3 ((a * τ + b) / (c * τ + d)) ^ 3 * zagierHat (M * τ)) := by
  have hMτ : 0 < ((M : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have hS := th3_scale_moebius hM hneg hdet hc hτ
  obtain ⟨k, rfl⟩ := hc
  have hZ := zagierHat_Gamma0_four (a := a) (b := M * b) (c := 4 * k) (d := d)
    (by linear_combination hdet) ⟨k, rfl⟩ hMτ
  have e : (a * (M * τ) + ((M * b : ℤ) : ℂ)) / (((4 * k : ℤ) : ℂ) * (M * τ) + d) =
      M * ((a * τ + b) / (((4 * (M : ℤ) * k : ℤ) : ℂ) * τ + d)) := by
    rw [mul_div_assoc']
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [e] at hZ
  have h0 : th3 (M * τ) ^ 3 ≠ 0 := pow_ne_zero 3 (th3_ne_zero hMτ)
  refine mul_right_cancel₀ h0 ?_
  set X := th3 (M * ((a * τ + b) / (((4 * (M : ℤ) * k : ℤ) : ℂ) * τ + d)))
  set Y := th3 ((a * τ + b) / (((4 * (M : ℤ) * k : ℤ) : ℂ) * τ + d))
  set χ : ℂ := (moebChi M 1 d : ℂ)
  have hχ : χ ^ 3 = χ := moebChi_cube M 1 d
  linear_combination th3 τ ^ 3 * hZ + zagierHat (M * τ) * (X ^ 2 * th3 τ ^ 2 +
    X * th3 τ * χ * Y * th3 (M * τ) + χ ^ 2 * Y ^ 2 * th3 (M * τ) ^ 2) * hS +
    zagierHat (M * τ) * Y ^ 3 * th3 (M * τ) ^ 3 * hχ

/-! ## Jacobi symbols of `d` at several moduli, and the law of the odd theta series -/

/-- `(M / d)` as a Jacobi symbol at the residue of `d` modulo any multiple `4L` of `4M`. -/
lemma moebChi_eq_jacobi_of_dvd {M L : ℕ} (hML : M ∣ L) (hL : 0 < L) {d : ℤ} (hd : Odd d) :
    moebChi M 1 d = jacobiSym M ((d % ((4 * L : ℕ) : ℤ)).toNat) := by
  have h4L : (0 : ℤ) < ((4 * L : ℕ) : ℤ) := by positivity
  set n := (d % ((4 * L : ℕ) : ℤ)).toNat with hn
  have hn' : (n : ℤ) = d % ((4 * L : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h4L.ne')
  have hno : Odd n := by
    have h2 : (2 : ℤ) ∣ ((4 * L : ℕ) : ℤ) := ⟨2 * L, by push_cast; ring⟩
    have : (n : ℤ) % 2 = 1 := by
      rw [hn', Int.emod_emod_of_dvd _ h2]; obtain ⟨t, rfl⟩ := hd; omega
    rw [Nat.odd_iff]; omega
  rw [moebChi, jacobiSym.mod_right' M hno, mul_one]
  congr 1
  have h4M : (0 : ℤ) < ((4 * M : ℕ) : ℤ) := by
    have : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hML; omega)
    positivity
  have hdvd : ((4 * M : ℕ) : ℤ) ∣ ((4 * L : ℕ) : ℤ) := by
    obtain ⟨t, rfl⟩ := hML; exact ⟨t, by push_cast; ring⟩
  have e1 : (((d % ((4 * M : ℕ) : ℤ)).toNat : ℕ) : ℤ) = d % ((4 * M : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ h4M.ne')
  have e2 : ((n % (4 * M) : ℕ) : ℤ) = d % ((4 * M : ℕ) : ℤ) := by
    push_cast; rw [hn', Int.emod_emod_of_dvd _ (by exact_mod_cast hdvd)]
  exact_mod_cast (e1.trans e2.symm)

/-- `(4M / d) = (M / d)` for odd `d`. -/
lemma moebChi_four_mul {M : ℕ} (hM : 0 < M) {d : ℤ} (hd : Odd d) :
    moebChi (4 * M) 1 d = moebChi M 1 d := by
  rw [moebChi_eq_jacobi_of_dvd (L := 4 * M) (dvd_refl _) (by omega) hd,
    moebChi_eq_jacobi_of_dvd (L := 4 * M) ⟨4, by ring⟩ (by omega) hd]
  set n := (d % ((4 * (4 * M) : ℕ) : ℤ)).toNat with hn
  have h16 : (0 : ℤ) < ((4 * (4 * M) : ℕ) : ℤ) := by positivity
  have hn' : (n : ℤ) = d % ((4 * (4 * M) : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ h16.ne')
  have hno : (n : ℤ) % 2 = 1 := by
    have h2 : (2 : ℤ) ∣ ((4 * (4 * M) : ℕ) : ℤ) := ⟨8 * M, by push_cast; ring⟩
    rw [hn', Int.emod_emod_of_dvd _ h2]; obtain ⟨t, rfl⟩ := hd; omega
  have hg : (2 : ℤ).gcd (n : ℤ) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨-((n : ℤ) / 2), 1, by omega⟩
  rw [show ((4 * M : ℕ) : ℤ) = 2 ^ 2 * (M : ℤ) by push_cast; ring, jacobiSym.mul_left,
    jacobiSym.sq_one' hg, one_mul]

/-- **The odd theta series under `Γ₀(16M)`**: `oddTh(M·γτ)θ(τ) = (M / d)·θ(γτ)·oddTh(Mτ)`. -/
theorem oddTh_scale_moebius {M : ℕ} (hM : 0 < M) (hneg : moebChi M 1 (-1) = 1) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (hc : 16 * (M : ℤ) ∣ c) {τ : ℂ} (hτ : 0 < τ.im) :
    oddTh (M * ((a * τ + b) / (c * τ + d))) * th3 τ =
      moebChi M 1 d * (th3 ((a * τ + b) / (c * τ + d)) * oddTh (M * τ)) := by
  have hd := odd_d_of_four_dvd hdet (dvd_trans ⟨4 * M, by ring⟩ hc)
  have hw := im_moebius_pos hdet hτ
  have hMw : 0 < ((M : ℂ) * ((a * τ + b) / (c * τ + d))).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have hMτ : 0 < ((M : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have h4neg : moebChi (4 * M) 1 (-1) = 1 := by
    rw [moebChi_four_mul hM (by decide : Odd (-1 : ℤ)), hneg]
  have h1 := th3_scale_moebius hM hneg hdet (dvd_trans ⟨4, by ring⟩ hc) hτ
  have h2 := th3_scale_moebius (M := 4 * M) (by omega) h4neg hdet
    (by obtain ⟨t, ht⟩ := hc; exact ⟨t, by rw [ht]; push_cast; ring⟩) hτ
  rw [moebChi_four_mul hM hd] at h2
  have e1 := two_mul_oddTh hMw
  have e2 := two_mul_oddTh hMτ
  have c1 : ((4 * M : ℕ) : ℂ) * ((a * τ + b) / (c * τ + d)) =
      4 * ((M : ℂ) * ((a * τ + b) / (c * τ + d))) := by push_cast; ring
  have c2 : ((4 * M : ℕ) : ℂ) * τ = 4 * ((M : ℂ) * τ) := by push_cast; ring
  rw [c1] at h2; rw [c2] at h2
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  linear_combination th3 τ * e1 - (moebChi M 1 d : ℂ) * th3 ((a * τ + b) / (c * τ + d)) * e2 +
    h1 - h2

/-! ## `U₂` at `2τ` -/

/-- `U₂(0, 0; 2τ)` for `N = 2` is `U₂(0, 0; τ)/2` for `N = 4`. -/
theorem unaryU2_two_mul {τ : ℂ} (hτ : 0 < τ.im) : unaryU2 2 0 0 (2 * τ) = unaryU2 4 0 0 τ / 2 := by
  rw [unaryU2, unaryU2, ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  have him : (2 * τ).im = 2 * τ.im := by simp
  have hq : qeD 2 0 0 (2 * τ) m = qeD 4 0 0 τ m := by
    rw [qeD, qeD]; congr 2 <;> push_cast <;> ring_nf
  have hp : phiU 2 (2 * τ).im (0 + m) = phiU 4 τ.im (0 + m) / 2 := by
    rw [him, phiU, phiU, erfU, erfU, show (2 : ℝ) * 2 * (2 * τ.im) = 2 * 4 * τ.im by ring,
      show -2 * π * 2 * (2 * τ.im) * (0 + (m : ℝ)) ^ 2 = -2 * π * 4 * τ.im * (0 + (m : ℝ)) ^ 2 by
        ring]
    have : τ.im ≠ 0 := hτ.ne'
    field_simp; ring
  rw [hq, hp]
  push_cast
  ring

end QSeries.ClassNumber
