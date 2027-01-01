module

public import MockTheta.N17Check
import Mathlib.Tactic

/-!
# v261 Corollary 125 (4): soundness of the kernel checker

`n17_chk_sound`: if `n17_chk C = true` for a certificate `C` with `ℓ` prime, then
`𝒲_{[h]}(T; p) ≠ 0` for `|T| = 1`, `h = r·ℓ^a` (every `a ≥ 0`) and every primitive `h`-th root of
unity `p`.

The steps: each product that the checker accepts is an identity in every commutative ring with
`ℓ = 0`, `g(x) = 0` (`n17_vmul_sound`, by `QSeries.Kron.sig_identity`); so the lists the checker
computes hold `x^{2j+1}` and `c_j(x)` (`n17_seq_sound`), `x^r = 1`, the `x^{r/q} − 1` are units
(`n17_units_sound`), and `αA_r + βB_r = 1` (`n17_bez_sound`). With `x` the root of `g` in
`𝔽_ℓ[X]/(g)` modulo a maximal ideal this gives a root of `g` of order `r` in a field, and with
arbitrary `x` the coprimality of `A_r`, `B_r`; these are the hypotheses of `n17_noZero`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

namespace MockTheta.N17

open MockTheta.N1 QSeries.Kron

/-! ### What the checker's functions return -/

lemma n17_bar_elim {α : Type} {p : α → Prop} {c : N17Ctx} {mHi mQ P W0 : ℕ}
    {kont : ℕ → ℕ → ℕ → α} (h : p (n17_bar c mHi mQ P W0 kont)) : ∃ Q W rem, p (kont Q W rem) := by
  simp only [n17_bar, n17_frc_eq] at h
  exact ⟨_, _, _, h⟩

lemma n17_vfin_spec {c : N17Ctx} {P Q W rem r' : ℕ} (h : n17_vfin c P Q W rem = some r') :
    r' = rem ∧ n17_vok c P Q W rem = true := by
  unfold n17_vfin at h
  cases hv : n17_vok c P Q W rem <;> simp [hv] at h
  exact ⟨h.symm, rfl⟩

lemma n17_vmul_spec {c : N17Ctx} {a b rem : ℕ} (h : n17_vmul c a b = some rem) :
    ∃ Q W, a * b + c.G * Q = rem + c.l * W ∧ Q &&& c.mF = Q ∧ W &&& c.mw = W ∧
      rem &&& c.mF = rem := by
  rw [n17_vmul, n17_frc_eq] at h
  obtain ⟨Q, W, r0, e⟩ := n17_bar_elim (p := fun o ↦ o = some rem) h
  obtain ⟨rfl, hv⟩ := n17_vfin_spec e
  simp only [n17_vok, Bool.and_eq_true] at hv
  exact ⟨Q, W, Nat.eq_of_beq_eq_true hv.1, Nat.eq_of_beq_eq_true hv.2.1,
    Nat.eq_of_beq_eq_true hv.2.2.1, Nat.eq_of_beq_eq_true hv.2.2.2⟩

/-! ### Elements of `F` and their values -/

/-- A packed element of `F`: `f` digits `< 2^k` in base `2^K`. -/
def n17_FE (K k f N : ℕ) : Prop := N < (2 ^ K) ^ f ∧ Dg K (2 ^ k) N

/-- The value of a packed number at `x`, `t` (rows of length `2f`). -/
noncomputable def n17_sg (K f : ℕ) {R : Type} [CommRing R] (x t : R) (N : ℕ) : R :=
  sig (2 * f) x t (up (2 ^ K) N)

/-- The facts about the numbers of `N17Ctx` that the proofs use. -/
structure N17Hyp (c : N17Ctx) (K k f nt : ℕ) : Prop where
  hf : 1 ≤ f
  hk : 1 ≤ k
  hl1 : 1 ≤ c.l
  hl : c.l ≤ 2 ^ k
  hK : k + 2 ≤ K
  hbd : (5 * f + 1) * 4 ^ k < 2 ^ K
  hmF : c.mF = mask K k f
  hmw : c.mw = mask K (K - k - 1) nt
  hG : c.G < (2 ^ K) ^ (f + 1)
  hGd : Dg K (2 ^ k) c.G

lemma n17_rhs_lt {K k l dr dW : ℕ} (hK : k + 2 ≤ K) (hl : l ≤ 2 ^ k) (h1 : dr < 2 ^ k)
    (h2 : dW < 2 ^ (K - k - 1)) : dr + l * dW < 2 ^ K := by
  have e : 2 ^ K = 2 * (2 ^ k * 2 ^ (K - k - 1)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have h3 : l * dW ≤ 2 ^ k * dW := Nat.mul_le_mul_right _ hl
  have h4 : 2 ^ k * (dW + 1) ≤ 2 ^ k * 2 ^ (K - k - 1) := Nat.mul_le_mul_left _ h2
  have h5 : 0 < 2 ^ k * 2 ^ (K - k - 1) := by positivity
  rw [e]; linarith

lemma n17_dg_one {K k : ℕ} (hK : 0 < K) (hk : 1 ≤ k) : Dg K (2 ^ k) 1 := fun i ↦ by
  have h2 : 2 ≤ 2 ^ k := two_le_pow hk
  have hB : 2 ≤ 2 ^ K := two_le_pow hK
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]; omega
  · have : 1 < (2 ^ K) ^ i := Nat.one_lt_pow hi.ne' (by omega)
    rw [Nat.div_eq_of_lt this, Nat.zero_mod]; omega

section Sem

variable {c : N17Ctx} {K k f nt : ℕ}

lemma n17_FE.mono (h : n17_FE K k f a) : Dg K (2 ^ (k + 1)) a := fun i ↦
  lt_of_lt_of_le (h.2 i) (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma n17_FE.lt_succ (h : n17_FE K k f a) : a < (2 ^ K) ^ (f + 1) :=
  lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by positivity) (by omega))

/-- A product accepted by the checker: bounds for the result, and the identity in every
commutative ring with `ℓ = 0`, `g(x) = 0`. -/
theorem n17_vmul_sound (H : N17Hyp c K k f nt) {a b rem : ℕ} (h : n17_vmul c a b = some rem)
    (ha : a < (2 ^ K) ^ f) (hda : Dg K (2 ^ (k + 1)) a) (hb : b < (2 ^ K) ^ (f + 1))
    (hdb : Dg K (2 ^ (k + 1)) b) :
    n17_FE K k f rem ∧ ∀ {R : Type} [CommRing R] (x t : R), (c.l : R) = 0 →
      n17_sg K f x t c.G = 0 → n17_sg K f x t a * n17_sg K f x t b = n17_sg K f x t rem := by
  obtain ⟨Q, W, e, hQ, hW, hr⟩ := n17_vmul_spec h
  have hK0 : 0 < K := by have := H.hK; omega
  have hkK : k ≤ K := by have := H.hK; omega
  have hf := H.hf
  rw [H.hmF] at hQ hr
  rw [H.hmw] at hW
  obtain ⟨hQd, hQl⟩ := mask_spec hK0 hkK hQ
  obtain ⟨hrd, hrl⟩ := mask_spec hK0 hkK hr
  obtain ⟨hWd, -⟩ := mask_spec hK0 (by omega : K - k - 1 ≤ K) hW
  refine ⟨⟨hrl, hrd⟩, fun x t hl0 hG0 ↦ ?_⟩
  have hB2 := two_le_pow hK0
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hbd := H.hbd
  have key := sig_identity hK0 (m := 2 * f) (by omega) (a1 := a) (b1 := b) (a2 := 0) (b2 := 0)
    (G := c.G) (Q := Q) (c := rem) (l := c.l) (W := W) (by simpa using e)
    (B1 := f * (2 ^ (k + 1) * 2 ^ (k + 1))) (B2 := 0) (B3 := (f + 1) * (2 ^ k * 2 ^ k))
    (coeff_mul_le (fun i ↦ by rw [up_coeff hB2]; exact (hda i).le)
      (fun i ↦ by rw [up_coeff hB2]; exact (hdb i).le)
      (fun i hi ↦ by rw [up_coeff hB2]; exact digit_eq_zero (by positivity) ha hi))
    (fun i ↦ by simp [up_zero hB2])
    (coeff_mul_le (fun i ↦ by rw [up_coeff hB2]; exact (H.hGd i).le)
      (fun i ↦ by rw [up_coeff hB2]; exact (hQd i).le)
      (fun i hi ↦ by rw [up_coeff hB2]; exact digit_eq_zero (by positivity) H.hG hi))
    (by rw [pow_succ']; rw [h4] at hbd; nlinarith [hbd])
    (fun i ↦ n17_rhs_lt H.hK H.hl (hrd i) (hWd i))
    (ea1 := f) (eb1 := f + 1) (Xs_of_lt ha) (Xs_of_lt hb) (by omega)
    (ea2 := 0) (eb2 := 0) (Xs_of_lt (by simp)) (Xs_of_lt (by simp)) (by omega)
    (eG := f + 1) (eQ := f) (Xs_of_lt H.hG) (Xs_of_lt hQl) (by omega) x t
  simp only [n17_sg] at hG0 ⊢
  rw [up_zero hB2, sig_zero, hG0, hl0] at key
  simpa using key

lemma n17_sg_one {R : Type} [CommRing R] (hK : 0 < K) (x t : R) : n17_sg K f x t 1 = 1 := by
  rw [n17_sg, up_one (two_le_pow hK), sig_one]

lemma n17_fe_one (hK : 0 < K) (hk : 1 ≤ k) (hf : 1 ≤ f) : n17_FE K k f 1 :=
  ⟨Nat.one_lt_pow (by omega) (by have := two_le_pow hK; omega), n17_dg_one hK hk⟩

/-- Subtracting `1` in `F`: `ℓ − 1` is added to the lowest digit. -/
lemma n17_addc (H : N17Hyp c K k f nt) {p : ℕ} (hp : n17_FE K k f p) :
    (p + (c.l - 1) < (2 ^ K) ^ (f + 1) ∧ Dg K (2 ^ (k + 1)) (p + (c.l - 1))) ∧
    ∀ {R : Type} [CommRing R] (x t : R), (c.l : R) = 0 →
      n17_sg K f x t (p + (c.l - 1)) = n17_sg K f x t p - 1 := by
  have hK0 : 0 < K := by have := H.hK; omega
  have hB2 := two_le_pow hK0
  have hf := H.hf
  have hl := H.hl
  have hl1 := H.hl1
  have h2k : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by have := H.hK; omega)
  have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hp0 : p % 2 ^ K < 2 ^ k := by simpa using hp.2 0
  have hup : up (2 ^ K) (p + (c.l - 1)) = up (2 ^ K) p + C (c.l - 1) :=
    up_add_small hB2 (by omega)
  refine ⟨⟨?_, fun i ↦ ?_⟩, fun x t hl0 ↦ ?_⟩
  · have h1 : 2 ^ K ≤ (2 ^ K) ^ f := by
      calc 2 ^ K = (2 ^ K) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ K) ^ f := Nat.pow_le_pow_right (by positivity) hf
    have h2 : 2 * (2 ^ K) ^ f ≤ (2 ^ K) ^ (f + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hB2
    have := hp.1
    omega
  · rw [← up_coeff hB2, hup, coeff_add, coeff_C, up_coeff hB2]
    have := hp.2 i
    split_ifs <;> omega
  · rw [n17_sg, hup, sig_add, ← monomial_zero_left, sig_monomial, Nat.cast_sub hl1, hl0]
    simp [n17_sg, sub_eq_add_neg]

lemma n17_c_succ {R : Type} [CommRing R] (y : R) (n : ℕ) :
    n1_c y (n + 1) = n1_c y n * (y ^ (2 * n + 2) * (y ^ (2 * n + 1) - 1)) := by
  rw [n1_c, n1_c, qPochhammer_succ']; ring

lemma n17_c_zero {R : Type} [CommRing R] (y : R) : n1_c y 0 = 1 := by simp [n1_c]

/-- The list computed by `n17_seq`: the pairs `(y^{2j+1}, c_j(y))`. -/
theorem n17_seq_sound (H : N17Hyp c K k f nt) {Y Y2 : ℕ} (hY : n17_FE K k f Y)
    (hY2 : n17_FE K k f Y2) : ∀ (n p cc : ℕ) (L : List (ℕ × ℕ)),
    n17_seq c Y Y2 n p cc = some L → n17_FE K k f p → n17_FE K k f cc →
    L.length = n + 1 ∧
    (∀ j, j ≤ n → n17_FE K k f (L.getD j (0, 0)).1 ∧ n17_FE K k f (L.getD j (0, 0)).2) ∧
    ∀ {R : Type} [CommRing R] (x t y : R) (n0 : ℕ), (c.l : R) = 0 → n17_sg K f x t c.G = 0 →
      n17_sg K f x t Y = y → n17_sg K f x t Y2 = y ^ 2 → n17_sg K f x t p = y ^ (2 * n0 + 1) →
      n17_sg K f x t cc = n1_c y n0 → ∀ j, j ≤ n →
        n17_sg K f x t (L.getD j (0, 0)).1 = y ^ (2 * (n0 + j) + 1) ∧
        n17_sg K f x t (L.getD j (0, 0)).2 = n1_c y (n0 + j) := by
  intro n
  induction n with
  | zero =>
    intro p cc L h hp hc
    simp only [n17_seq, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun j hj ↦ ?_, fun x t y n0 _ _ _ _ hp' hc' j hj ↦ ?_⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨hp, hc⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨hp', hc'⟩
  | succ n ih =>
    intro p cc L h hp hc
    cases h1 : n17_vmul c p Y with
    | none => simp only [n17_seq, h1] at h; exact absurd h (by simp)
    | some m1 =>
    cases h2 : n17_vmul c cc m1 with
    | none => simp only [n17_seq, h1, h2] at h; exact absurd h (by simp)
    | some m2 =>
    cases h3 : n17_vmul c m2 (p + (c.l - 1)) with
    | none => simp only [n17_seq, h1, h2, h3] at h; exact absurd h (by simp)
    | some c' =>
    cases h4 : n17_vmul c p Y2 with
    | none => simp only [n17_seq, h1, h2, h3, h4] at h; exact absurd h (by simp)
    | some p' =>
    cases h5 : n17_seq c Y Y2 n p' c' with
    | none => simp only [n17_seq, h1, h2, h3, h4, h5] at h; exact absurd h (by simp)
    | some L' =>
    simp only [n17_seq, h1, h2, h3, h4, h5, Option.some.injEq] at h
    subst h
    obtain ⟨hm1, s1⟩ := n17_vmul_sound H h1 hp.1 hp.mono hY.lt_succ hY.mono
    obtain ⟨hm2, s2⟩ := n17_vmul_sound H h2 hc.1 hc.mono hm1.lt_succ hm1.mono
    obtain ⟨⟨ha1, ha2⟩, sa⟩ := n17_addc H hp
    obtain ⟨hc', s3⟩ := n17_vmul_sound H h3 hm2.1 hm2.mono ha1 ha2
    obtain ⟨hp', s4⟩ := n17_vmul_sound H h4 hp.1 hp.mono hY2.lt_succ hY2.mono
    obtain ⟨hlen, hfe, hsem⟩ := ih p' c' L' h5 hp' hc'
    refine ⟨by simp [hlen], fun j hj ↦ ?_, fun x t y n0 hl0 hG0 hy hy2 hps hcs j hj ↦ ?_⟩
    · rcases j with _ | j
      · exact ⟨hp, hc⟩
      · rw [List.getD_cons_succ]; exact hfe j (by omega)
    · rcases j with _ | j
      · exact ⟨hps, hcs⟩
      · rw [List.getD_cons_succ]
        have e1 : n17_sg K f x t p' = y ^ (2 * (n0 + 1) + 1) := by
          rw [← s4 x t hl0 hG0, hps, hy2]; ring
        have e2 : n17_sg K f x t c' = n1_c y (n0 + 1) := by
          rw [← s3 x t hl0 hG0, ← s2 x t hl0 hG0, ← s1 x t hl0 hG0, sa x t hl0, hps, hcs, hy,
            n17_c_succ]
          ring
        have := hsem x t y (n0 + 1) hl0 hG0 hy hy2 e1 e2 j (by omega)
        rwa [show n0 + 1 + j = n0 + (j + 1) by omega] at this

/-! ### Primes and units -/

lemma n17_prA_sound (q : ℕ) : ∀ fu m, n17_prA q fu m = true →
    ∀ m', m ≤ m' → m' * m' ≤ q → ¬ m' ∣ q := by
  intro fu
  induction fu with
  | zero => intro m h; simp [n17_prA] at h
  | succ fu ih =>
    intro m h m' hm hq
    rw [n17_prA] at h
    split_ifs at h with h1 h2
    · have : m * m ≤ m' * m' := Nat.mul_le_mul hm hm
      omega
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (m + 1) h m' hlt hq

lemma n17_pr_sound {q : ℕ} (h : n17_pr q = true) : q.Prime := by
  simp only [n17_pr, Bool.and_eq_true] at h
  exact Nat.prime_def_le_sqrt.2 ⟨Nat.le_of_ble_eq_true h.1, fun m hm hs ↦
    n17_prA_sound q 200 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

/-- The units: `x^{r/q} − 1` is invertible for every prime `q ∣ r`. -/
theorem n17_units_sound (H : N17Hyp c K k f nt) {r d : ℕ} (hr : r = 2 * d + 1)
    {LA : List (ℕ × ℕ)} {inv : List (ℕ × List ℕ)} (h : n17_units c K k f r LA inv = true)
    (hLA : ∀ j, j ≤ d → n17_FE K k f (LA.getD j (0, 0)).1) {R : Type} [CommRing R] (x t : R)
    (hl0 : (c.l : R) = 0) (hG0 : n17_sg K f x t c.G = 0)
    (hs : ∀ j, j ≤ d → n17_sg K f x t (LA.getD j (0, 0)).1 = x ^ (2 * j + 1)) :
    ∀ q : ℕ, q.Prime → q ∣ r → ∃ w : R, (x ^ (r / q) - 1) * w = 1 := by
  have hK0 : 0 < K := by have := H.hK; omega
  have hkK : k ≤ K := by have := H.hK; omega
  simp only [n17_units, Bool.and_eq_true, List.all_eq_true, n17_frc_eq] at h
  obtain ⟨hall, hprod⟩ := h
  intro q hq hqr
  have h1 : r ∣ (inv.map Prod.fst).prod ^ r := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hprod)
  have h2 : q ∣ (inv.map Prod.fst).prod := hq.dvd_of_dvd_pow (hqr.trans h1)
  obtain ⟨q', hq'mem, hqq'⟩ := (Prime.dvd_prod_iff hq.prime).1 h2
  obtain ⟨qw, hqw, rfl⟩ := List.mem_map.1 hq'mem
  have hu := hall qw hqw
  simp only [n17_unit1, Bool.and_eq_true] at hu
  obtain ⟨hpr, -, hwm, hv⟩ := hu
  obtain rfl : q = qw.1 := (Nat.prime_dvd_prime_iff_eq hq (n17_pr_sound hpr)).1 hqq'
  set w := n17_load k K f qw.2
  have hwm' : w &&& mask K k f = w := by rw [← H.hmF]; exact Nat.eq_of_beq_eq_true hwm
  obtain ⟨hwd, hwl⟩ := mask_spec hK0 hkK hwm'
  have hw : n17_FE K k f w := ⟨hwl, hwd⟩
  -- the index of `x^{r/q}`
  have hodd : Odd (qw.1 * (r / qw.1)) := by
    rw [Nat.mul_div_cancel' hqr, hr]; exact ⟨d, rfl⟩
  obtain ⟨j, hj⟩ := (Nat.odd_mul.1 hodd).2
  have hle : r / qw.1 ≤ r := Nat.div_le_self _ _
  have hjd : j ≤ d := by omega
  have hidx : (r / qw.1 - 1) / 2 = j := by omega
  rw [hidx] at hv
  cases hvm : n17_vmul c w ((LA.getD j (0, 0)).1 + (c.l - 1)) with
  | none => rw [hvm] at hv; exact absurd hv (by simp)
  | some one =>
    rw [hvm] at hv
    obtain rfl : one = 1 := Nat.eq_of_beq_eq_true hv
    obtain ⟨⟨ha1, ha2⟩, sa⟩ := n17_addc H (hLA j hjd)
    obtain ⟨-, s1⟩ := n17_vmul_sound H hvm hw.1 hw.mono ha1 ha2
    refine ⟨n17_sg K f x t w, ?_⟩
    have := s1 x t hl0 hG0
    rw [sa x t hl0, hs j hjd, n17_sg_one hK0] at this
    rw [hj, mul_comm]; exact this

/-! ### The Bezout identity -/

lemma n17_getD_map_snd (L : List (ℕ × ℕ)) (j : ℕ) :
    (L.map Prod.snd).getD j 0 = (L.getD j (0, 0)).2 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? <;> rfl

lemma n17_getD_reverse {L : List ℕ} {d j : ℕ} (hlen : L.length = d + 1) (hj : j ≤ d) :
    L.reverse.getD j 0 = L.getD (d - j) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega), hlen]
  congr 2

lemma n17_bez_spec {d : ℕ} {LA LB : List (ℕ × ℕ)} {U V : List ℕ}
    (h : n17_bez c K k f d LA LB U V = true) :
    ∃ Up Vp Q W, n17_bok c (asm ((2 ^ K) ^ (2 * f)) (LA.map Prod.snd))
      (asm ((2 ^ K) ^ (2 * f)) (LB.map Prod.snd).reverse) Up Vp Q W
      (c.mF * rep (2 ^ (K * (2 * f))) d) (c.mF * rep (2 ^ (K * (2 * f))) (2 * d)) = true := by
  simp only [n17_bez, n17_frc_eq] at h
  obtain ⟨Q, W, r0, e⟩ := n17_bar_elim (p := fun o ↦ o = true) h
  exact ⟨_, _, Q, W, e⟩

/-- The Bezout identity accepted by the checker, in every commutative ring with `ℓ = 0`,
`g(x) = 0`. -/
theorem n17_bez_sound (H : N17Hyp c K k f nt) {d : ℕ}
    (hbd2 : (4 * d * f + f + 1) * 4 ^ k < 2 ^ K) {LA LB : List (ℕ × ℕ)} {U V : List ℕ}
    (h : n17_bez c K k f d LA LB U V = true)
    (hLA : ∀ a ∈ LA.map Prod.snd, n17_FE K k f a) (hLB : ∀ a ∈ LB.map Prod.snd, n17_FE K k f a)
    (hlenA : LA.length = d + 1) (hlenB : LB.length = d + 1) {R : Type} [CommRing R] (x t : R)
    (hl0 : (c.l : R) = 0) (hG0 : n17_sg K f x t c.G = 0) :
    ∃ α β : R, α * (∑ j ∈ range (d + 1), n17_sg K f x t ((LA.map Prod.snd).getD j 0) * t ^ j) +
      β * (∑ j ∈ range (d + 1),
        n17_sg K f x t ((LB.map Prod.snd).reverse.getD j 0) * t ^ j) = 1 := by
  have hK0 : 0 < K := by have := H.hK; omega
  have hkK : k ≤ K := by have := H.hK; omega
  have hf := H.hf
  have hB2 := two_le_pow hK0
  obtain ⟨Up, Vp, Q, W, hb⟩ := n17_bez_spec h
  simp only [n17_bok, Bool.and_eq_true] at hb
  obtain ⟨e, hU, hV, hQ, hW⟩ := hb
  have e' : Up * asm ((2 ^ K) ^ (2 * f)) (LA.map Prod.snd) +
      Vp * asm ((2 ^ K) ^ (2 * f)) (LB.map Prod.snd).reverse + c.G * Q = 1 + c.l * W :=
    Nat.eq_of_beq_eq_true e
  have hU' : Up &&& (mask K k f * rep (2 ^ (K * (2 * f))) d) = Up := by
    rw [← H.hmF]; exact Nat.eq_of_beq_eq_true hU
  have hV' : Vp &&& (mask K k f * rep (2 ^ (K * (2 * f))) d) = Vp := by
    rw [← H.hmF]; exact Nat.eq_of_beq_eq_true hV
  have hQ' : Q &&& (mask K k f * rep (2 ^ (K * (2 * f))) (2 * d)) = Q := by
    rw [← H.hmF]; exact Nat.eq_of_beq_eq_true hQ
  have hW' : W &&& mask K (K - k - 1) nt = W := by
    rw [← H.hmw]; exact Nat.eq_of_beq_eq_true hW
  obtain ⟨hUd, hUx, hUl⟩ := mask2_spec hK0 hkK (by omega : f ≤ 2 * f) hU'
  obtain ⟨hVd, hVx, hVl⟩ := mask2_spec hK0 hkK (by omega : f ≤ 2 * f) hV'
  obtain ⟨hQd, hQx, -⟩ := mask2_spec hK0 hkK (by omega : f ≤ 2 * f) hQ'
  obtain ⟨hWd, -⟩ := mask_spec hK0 (by omega : K - k - 1 ≤ K) hW'
  have h2k : 0 < 2 ^ k := by positivity
  obtain ⟨hAd, hAx, -, hAs⟩ := asm_spec x t hK0 (by omega : 0 < 2 * f) (by omega : f ≤ 2 * f)
    h2k (LA.map Prod.snd) hLA
  have hrevB : ∀ a ∈ (LB.map Prod.snd).reverse, n17_FE K k f a := fun a ha ↦
    hLB a (List.mem_reverse.1 ha)
  obtain ⟨hBd, hBx, -, hBs⟩ := asm_spec x t hK0 (by omega : 0 < 2 * f) (by omega : f ≤ 2 * f)
    h2k (LB.map Prod.snd).reverse hrevB
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have key := sig_identity hK0 (m := 2 * f) (by omega) e'
    (B1 := 2 * f * d * (2 ^ k * 2 ^ k)) (B2 := 2 * f * d * (2 ^ k * 2 ^ k))
    (B3 := (f + 1) * (2 ^ k * 2 ^ k))
    (coeff_mul_le (fun i ↦ by rw [up_coeff hB2]; exact (hUd i).le)
      (fun i ↦ by rw [up_coeff hB2]; exact (hAd i).le)
      (fun i hi ↦ by rw [up_coeff hB2]; exact digit_eq_zero (by positivity) hUl hi))
    (coeff_mul_le (fun i ↦ by rw [up_coeff hB2]; exact (hVd i).le)
      (fun i ↦ by rw [up_coeff hB2]; exact (hBd i).le)
      (fun i hi ↦ by rw [up_coeff hB2]; exact digit_eq_zero (by positivity) hVl hi))
    (coeff_mul_le (fun i ↦ by rw [up_coeff hB2]; exact (H.hGd i).le)
      (fun i ↦ by rw [up_coeff hB2]; exact (hQd i).le)
      (fun i hi ↦ by rw [up_coeff hB2]; exact digit_eq_zero (by positivity) H.hG hi))
    (by rw [h4] at hbd2; nlinarith [hbd2])
    (fun i ↦ n17_rhs_lt H.hK H.hl (n17_dg_one hK0 H.hk i) (hWd i))
    hUx hAx (by omega) hVx hBx (by omega) (Xs_of_lt H.hG) hQx (by omega) x t
  simp only [n17_sg] at hG0 ⊢
  rw [hG0, hl0, up_one hB2, sig_one, hAs, hBs] at key
  refine ⟨sig (2 * f) x t (up (2 ^ K) Up), sig (2 * f) x t (up (2 ^ K) Vp), ?_⟩
  rw [List.length_map, hlenA] at key
  rw [List.length_reverse, List.length_map, hlenB] at key
  simpa using key

/-! ### The whole check -/

lemma n17_all_of_getD {L : List (ℕ × ℕ)} {n : ℕ} (hlen : L.length = n + 1) {P : ℕ → Prop}
    (h : ∀ j, j ≤ n → P (L.getD j (0, 0)).2) : ∀ a ∈ L.map Prod.snd, P a := by
  intro a ha
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpr
  have := h j (by omega)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    using this

/-- The whole check, in a commutative ring with `ℓ = 0`, `g(x) = 0`: `x` is invertible,
`x^r = 1`, `x^{r/q} − 1` is invertible for the primes `q ∣ r`, and `αA_r + βB_r = 1`. -/
theorem n17_main_sound (H : N17Hyp c K k f nt) {r d : ℕ} (hr : r = 2 * d + 1) (hd : 1 ≤ d)
    (hbd2 : (4 * d * f + f + 1) * 4 ^ k < 2 ^ K) {U V : List ℕ} {inv : List (ℕ × List ℕ)}
    (h : n17_main c K k f r d U V inv = true) {R : Type} [CommRing R] (x t : R)
    (hl0 : (c.l : R) = 0) (hG0 : n17_sg K f x t c.G = 0) :
    ∃ u : R, x * u = 1 ∧ x ^ r = 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ r → ∃ w : R, (x ^ (r / q) - 1) * w = 1) ∧
      ∃ α β : R, α * n1_W r x t + β * n1_B r u t = 1 := by
  have hK0 : 0 < K := by have := H.hK; omega
  have hf := H.hf
  have hB2 := two_le_pow hK0
  have h1' := n17_fe_one (f := f) hK0 H.hk hf
  -- the packed `x`
  have hXl : 2 ^ K < (2 ^ K) ^ (f + 1) := by
    calc 2 ^ K = (2 ^ K) ^ 1 := (pow_one _).symm
      _ < (2 ^ K) ^ (f + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hXup : up (2 ^ K) (2 ^ K) = X :=
    (up_unique hB2 (fun i ↦ by rw [coeff_X]; split_ifs <;> omega) (by simp)).symm
  have hXd : Dg K (2 ^ (k + 1)) (2 ^ K) := fun i ↦ by
    rw [← up_coeff hB2, hXup, coeff_X]
    have : 2 ≤ 2 ^ (k + 1) := two_le_pow (by omega)
    split_ifs <;> omega
  have hXs : n17_sg K f x t (2 ^ K) = x := by
    rw [n17_sg, hXup, ← monomial_one_one_eq_X, sig_monomial, Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega)]
    simp
  cases h1 : n17_vmul c 1 (2 ^ K) with
  | none => simp only [n17_main, h1] at h; exact absurd h (by simp)
  | some Y0 =>
  cases h2 : n17_vmul c Y0 Y0 with
  | none => simp only [n17_main, h1, h2] at h; exact absurd h (by simp)
  | some Y2 =>
  cases h3 : n17_seq c Y0 Y2 d Y0 1 with
  | none => simp only [n17_main, h1, h2, h3] at h; exact absurd h (by simp)
  | some LA =>
  cases h4 : n17_vmul c (LA.getD (d - 1) (0, 0)).1 Y0 with
  | none => simp only [n17_main, h1, h2, h3, h4] at h; exact absurd h (by simp)
  | some U0 =>
  simp only [n17_main, h1, h2, h3, h4] at h
  cases h5 : n17_vmul c U0 Y0 with
  | none => simp only [n17_main2, h5] at h; exact absurd h (by simp)
  | some one =>
  cases h6 : n17_vmul c U0 U0 with
  | none => simp only [n17_main2, h5, h6] at h; exact absurd h (by simp)
  | some U2 =>
  cases h7 : n17_seq c U0 U2 d U0 1 with
  | none => simp only [n17_main2, h5, h6, h7] at h; exact absurd h (by simp)
  | some LB =>
  simp only [n17_main2, h5, h6, h7, Bool.and_eq_true] at h
  obtain ⟨hone, hunits, hbez⟩ := h
  obtain rfl : one = 1 := Nat.eq_of_beq_eq_true hone
  -- `x`, `x²`, the first list
  obtain ⟨hY0, sY0⟩ := n17_vmul_sound H h1 h1'.1 h1'.mono hXl hXd
  have eY0 : n17_sg K f x t Y0 = x := by
    rw [← sY0 x t hl0 hG0, n17_sg_one hK0, hXs, one_mul]
  obtain ⟨hY2, sY2⟩ := n17_vmul_sound H h2 hY0.1 hY0.mono hY0.lt_succ hY0.mono
  have eY2 : n17_sg K f x t Y2 = x ^ 2 := by rw [← sY2 x t hl0 hG0, eY0]; ring
  obtain ⟨hlenA, hfeA, hsemA⟩ := n17_seq_sound H hY0 hY2 d Y0 1 LA h3 hY0 h1'
  have semA := hsemA x t x 0 hl0 hG0 eY0 eY2 (by rw [eY0]; ring)
    (by rw [n17_sg_one hK0, n17_c_zero])
  simp only [zero_add] at semA
  -- `u = 1/x`
  obtain ⟨hU0, sU0⟩ := n17_vmul_sound H h4 (hfeA (d - 1) (by omega)).1.1
    (hfeA (d - 1) (by omega)).1.mono hY0.lt_succ hY0.mono
  have eU0 : n17_sg K f x t U0 = x ^ (2 * d) := by
    rw [← sU0 x t hl0 hG0, (semA (d - 1) (by omega)).1, eY0, ← pow_succ]
    congr 1; omega
  obtain ⟨-, s5⟩ := n17_vmul_sound H h5 hU0.1 hU0.mono hY0.lt_succ hY0.mono
  have hux : n17_sg K f x t U0 * x = 1 := by
    have := s5 x t hl0 hG0
    rwa [eY0, n17_sg_one hK0] at this
  obtain ⟨hU2, s6⟩ := n17_vmul_sound H h6 hU0.1 hU0.mono hU0.lt_succ hU0.mono
  have eU2 : n17_sg K f x t U2 = n17_sg K f x t U0 ^ 2 := by rw [← s6 x t hl0 hG0]; ring
  obtain ⟨hlenB, hfeB, hsemB⟩ := n17_seq_sound H hU0 hU2 d U0 1 LB h7 hU0 h1'
  have semB := hsemB x t (n17_sg K f x t U0) 0 hl0 hG0 rfl eU2 (by ring)
    (by rw [n17_sg_one hK0, n17_c_zero])
  simp only [zero_add] at semB
  refine ⟨n17_sg K f x t U0, by rw [mul_comm]; exact hux, ?_, ?_, ?_⟩
  · rw [hr, pow_succ, ← eU0]; exact hux
  · exact n17_units_sound H hr hunits (fun j hj ↦ (hfeA j hj).1) x t hl0 hG0
      (fun j hj ↦ (semA j hj).1)
  · obtain ⟨α, β, hαβ⟩ := n17_bez_sound H hbd2 hbez
      (n17_all_of_getD hlenA fun j hj ↦ (hfeA j hj).2)
      (n17_all_of_getD hlenB fun j hj ↦ (hfeB j hj).2) hlenA hlenB x t hl0 hG0
    refine ⟨α, β, ?_⟩
    have hd' : (r - 1) / 2 = d := by omega
    have eA : ∑ j ∈ range (d + 1), n17_sg K f x t ((LA.map Prod.snd).getD j 0) * t ^ j =
        n1_W r x t := by
      rw [n1_W, hd']
      refine sum_congr rfl fun j hj ↦ ?_
      rw [n17_getD_map_snd, (semA j (by have := mem_range.1 hj; omega)).2]
    have eB : ∑ j ∈ range (d + 1),
        n17_sg K f x t ((LB.map Prod.snd).reverse.getD j 0) * t ^ j =
        n1_B r (n17_sg K f x t U0) t := by
      rw [n1_B, hd']
      refine Eq.trans ?_
        (sum_range_reflect (fun n ↦ n1_c (n17_sg K f x t U0) n * t ^ (d - n)) (d + 1))
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ d := by have := mem_range.1 hj; omega
      rw [n17_getD_reverse (by rw [List.length_map, hlenB]) hj', n17_getD_map_snd,
        (semB (d - j) (by omega)).2]
      have e1 : d + 1 - 1 - j = d - j := by omega
      have e2 : d - (d - j) = j := by omega
      simp only [e1, e2]
    rw [eA, eB] at hαβ
    exact hαβ

end Sem

/-! ### Soundness -/

/-- The check with the parameters as variables. -/
theorem n17_core {r l f K k d G Mn mu s nt mq mH : ℕ} {U V : List ℕ} {inv : List (ℕ × List ℕ)}
    (hcond : n17_Cond r l f K k d G) (hl : l.Prime) (hd : d = (r - 1) / 2)
    (hmain : n17_main ⟨l, G, Mn, mu, s, mask K k f, mask K (K - k - 1) nt, mq, f * K,
      (f - 1) * K, mH⟩ K k f r d U V inv = true) {a : ℕ} {p : ℂ}
    (hp : IsPrimitiveRoot p (r * l ^ a)) {T : ℂ} (hT : ‖T‖ = 1) :
    Z2.zf_W (r * l ^ a) p T ≠ 0 := by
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
  have h3 : 3 ≤ r * l ^ a := by
    have := Nat.one_le_pow a l hl.pos
    calc 3 ≤ r * 1 := by omega
      _ ≤ r * l ^ a := Nat.mul_le_mul_left _ this
  refine n17_noZero hl (Nat.odd_iff.2 hodd) h3 g ?_ ?_ hp hT
  · -- a root of `g` of order `r` in a field of characteristic `ℓ`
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
    have : Nontrivial (AdjoinRoot gl) := AdjoinRoot.nontrivial gl hdeg
    obtain ⟨𝔫, h𝔫⟩ := Ideal.exists_maximal (AdjoinRoot gl)
    let : Field (AdjoinRoot gl ⧸ 𝔫) := Ideal.Quotient.field 𝔫
    set π := Ideal.Quotient.mk 𝔫 with hπ
    set x0 := π (AdjoinRoot.root gl) with hx0
    have hl0 : ((l : ℕ) : AdjoinRoot gl ⧸ 𝔫) = 0 := by
      have h1 : ((l : ℕ) : AdjoinRoot gl) = 0 := by
        rw [← map_natCast (AdjoinRoot.of gl), ZMod.natCast_self, map_zero]
      rw [← map_natCast π, h1, map_zero]
    have hg0 : g.eval₂ (Int.castRingHom (AdjoinRoot gl ⧸ 𝔫)) x0 = 0 := by
      have h1 : g.eval₂ (Int.castRingHom (AdjoinRoot gl)) (AdjoinRoot.root gl) = 0 := by
        have := AdjoinRoot.eval₂_root gl
        rwa [hgl, eval₂_map, RingHom.ext_int ((AdjoinRoot.of gl).comp
          (Int.castRingHom (ZMod l))) (Int.castRingHom _)] at this
      have := congrArg π h1
      rwa [hom_eval₂, map_zero, RingHom.ext_int (π.comp (Int.castRingHom _))
        (Int.castRingHom _)] at this
    obtain ⟨u0, hu0, hxr, hunits, -⟩ := n17_main_sound H hr hd1 hbd2 hmain x0 0 hl0
      (by rw [← hgev x0 0]; exact hg0)
    have ho : orderOf x0 = r := orderOf_eq_of_pow_and_pow_div_prime hxr
      fun q hq hqr hcontra ↦ by
        obtain ⟨w, hw⟩ := hunits q hq hqr
        rw [hcontra, sub_self, zero_mul] at hw
        exact zero_ne_one hw
    exact ⟨AdjoinRoot gl ⧸ 𝔫, inferInstance, x0, ho ▸ IsPrimitiveRoot.orderOf x0, hl0, hg0⟩
  · -- `A_r`, `B_r` have no common root
    intro R _ x u t hl0 hg0 hxu hA hB
    obtain ⟨u0, hu0, -, -, α, β, hαβ⟩ := n17_main_sound H hr hd1 hbd2 hmain x t hl0
      (by rw [← hgev x t]; exact hg0)
    have hu : u0 = u := by
      calc u0 = u0 * (x * u) := by rw [hxu, mul_one]
        _ = x * u0 * u := by ring
        _ = u := by rw [hu0, one_mul]
    rw [hu, hA, hB] at hαβ
    simpa using hαβ.symm

/-- **Soundness of the checker**: a certificate `C` with `n17_chk C = true` and `ℓ` prime gives
`𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1` for `h = r·ℓ^a`, every `a ≥ 0` and every primitive `h`-th root
of unity `p`. -/
theorem n17_chk_sound {C : N17Cert} (h : n17_chk C = true) (hℓ : C.l.Prime) {a : ℕ} {p : ℂ}
    (hp : IsPrimitiveRoot p (C.r * C.l ^ a)) {T : ℂ} (hT : ‖T‖ = 1) :
    Z2.zf_W (C.r * C.l ^ a) p T ≠ 0 := by
  simp only [n17_chk, n17_frc_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact n17_core h.1 hℓ rfl h.2 hp hT


end MockTheta.N17

end
