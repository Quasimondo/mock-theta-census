module

public import MockTheta.N17Sound
public import MockTheta.N1Cor125
@IMPORTS@
import Mathlib.Tactic

/-!
# v261 Corollary 125 (4), and Corollaries 125, 127 whole

`𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1` for every odd `h` with `3 ≤ h ≤ 9999` and every primitive `h`-th
root of unity `p` (`n17_corollary125_4`). Every such `h` is written as `h = r·ℓ^a`, `a ≥ 1`, `ℓ`
prime, where the pair `(r, ℓ)` is

* one of the @NGEN@ pairs of `n17_gen`, in the range of Corollary 125 (1)–(3) (`r = 1`; `r = 3`,
  `ℓ ≥ 5`; `r = 5`, `ℓ ≠ 29`; `r = 7`, `ℓ ∉ {2, 338687}`), or
* one of the @NCERT@ pairs with a certificate in `N17D01`–`N17D@NMOD@` that passes the kernel
  checker `n17_chk` (sound by `n17_chk_sound`).

That every odd `h` in the range is covered is one more kernel computation (`n17_cover`): the
numbers `r·ℓ^a < 10000` are collected as the bits of one natural number.

`n17_corollary125`, `n17_corollary127` combine this with the parts (1), (2)
(`Z2.corollary125_1_2`) and (3) (`N1.corollary125_3`).
-/

@[expose] public section

namespace MockTheta.N17

/-! ### The tables -/

/-- All certificates. -/
def n17_tab : List N17Cert :=
@TABDEF@

theorem n17_tab_ok : n17_AllOk n17_tab :=
@TABOK@

set_option maxRecDepth 100000 in
/-- The pairs `(r, ℓ)` in the range of Corollary 125 (1)–(3) that are used for the cover. -/
def n17_gen : List (ℕ × ℕ) :=
@GENDEF@

/-- The ranges of Corollary 125 (1)–(3) for the pair `(r, ℓ)`, `ℓ` prime. -/
def n17_GenOk (r l : ℕ) : Prop :=
  r = 1 ∧ l ≠ 2 ∨ r = 3 ∧ 5 ≤ l ∨ r = 5 ∧ l ≠ 29 ∨ r = 7 ∧ l ≠ 2 ∧ l ≠ 338687

instance (r l : ℕ) : Decidable (n17_GenOk r l) := by unfold n17_GenOk; infer_instance

theorem n17_gen_ok : (n17_gen.all fun e ↦ n17_pr e.2 && decide (n17_GenOk e.1 e.2)) = true := by
  decide +kernel

theorem n17_tab_pr : (n17_tab.all fun C ↦ n17_pr C.l) = true := by decide +kernel

/-- No zero on the circle for `h = r·ℓ^a`, `a ≥ 1`. -/
def n17_Good (r l : ℕ) : Prop :=
  ∀ a, 1 ≤ a → ∀ p : ℂ, IsPrimitiveRoot p (r * l ^ a) → ∀ T : ℂ, ‖T‖ = 1 →
    Z2.zf_W (r * l ^ a) p T ≠ 0

lemma n17_good_gen {e : ℕ × ℕ} (he : e ∈ n17_gen) : n17_Good e.1 e.2 := by
  obtain ⟨r, l⟩ := e
  have h := List.all_eq_true.1 n17_gen_ok (r, l) he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpr, hg⟩ := h
  have hl := n17_pr_sound hpr
  intro a ha p hp T hT
  rcases hg with ⟨rfl, h2⟩ | ⟨rfl, h5⟩ | ⟨rfl, h29⟩ | ⟨rfl, h2, h3⟩
  · rw [one_mul] at hp ⊢
    exact (Z2.corollary125_1_2 hl ha hT).1 h2 p hp
  · exact (Z2.corollary125_1_2 hl ha hT).2 h5 p hp
  · exact (N1.corollary125_3 hl hT).1 h29 p hp
  · exact (N1.corollary125_3 hl hT).2 h2 h3 p hp

lemma n17_good_tab {C : N17Cert} (hC : C ∈ n17_tab) : n17_Good C.r C.l := fun _ _ _ hp _ hT ↦
  n17_chk_sound (n17_tab_ok C hC) (n17_pr_sound (List.all_eq_true.1 n17_tab_pr C hC)) hp hT

/-! ### The cover -/

/-- All pairs `(r, ℓ)`. -/
def n17_ents : List (ℕ × ℕ) := n17_gen ++ n17_tab.map fun C ↦ (C.r, C.l)

/-- The bits `v·ℓ^j < 10000`, `j ≥ 0`. -/
def n17_bits (l : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fu + 1, v => if v < 10000 then 2 ^ v ||| n17_bits l fu (v * l) else 0

/-- The bits `r·ℓ^a < 10000`, `a ≥ 1`, for all pairs of the list. -/
def n17_cov : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | e :: L, acc => n17_frc (acc ||| n17_bits e.2 14 (e.1 * e.2)) fun acc' ↦ n17_cov L acc'

lemma n17_bits_sound (l : ℕ) : ∀ fu v h, (n17_bits l fu v).testBit h = true →
    ∃ j, h = v * l ^ j := by
  intro fu
  induction fu with
  | zero => intro v h hb; simp [n17_bits] at hb
  | succ fu ih =>
    intro v h hb
    rw [n17_bits] at hb
    split_ifs at hb
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      rcases hb with rfl | hb
      · exact ⟨0, by simp⟩
      · obtain ⟨j, rfl⟩ := ih _ _ hb
        exact ⟨j + 1, by ring⟩
    · simp at hb

lemma n17_cov_sound : ∀ (L : List (ℕ × ℕ)) (acc h : ℕ), (n17_cov L acc).testBit h = true →
    acc.testBit h = true ∨ ∃ e ∈ L, ∃ a, 1 ≤ a ∧ h = e.1 * e.2 ^ a := by
  intro L
  induction L with
  | nil => intro acc h hb; exact Or.inl hb
  | cons e L ih =>
    intro acc h hb
    rw [n17_cov, n17_frc_eq] at hb
    rcases ih _ _ hb with h1 | ⟨e', he', a, ha, rfl⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · obtain ⟨j, rfl⟩ := n17_bits_sound _ _ _ _ h1
        exact Or.inr ⟨e, List.mem_cons_self, j + 1, by omega, by ring⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', a, ha, rfl⟩

/-- Every odd `h` with `3 ≤ h ≤ 9999` is `r·ℓ^a` for a pair of the list. -/
theorem n17_cover : (n17_frc (n17_cov n17_ents 0) fun cov ↦
    (List.range 4999).all fun i ↦ cov.testBit (2 * i + 3)) = true := by decide +kernel

/-- Beyond the text: the exception `ℓ = 29` of Corollary 125 (3) for `r = 5` is not needed.
`N₅ = 29²`, so `A₅`, `B₅` have a common root modulo one of the two primes above `29`, but not
modulo the other one (the certificate `n17_c5_29` uses the factor `g = x² + 6x + 1` of
`Φ₅ = (x² + 6x + 1)(x² + 24x + 1)` modulo `29`). The same holds for the other 13 pairs `(r, ℓ)`
with `ℓ ∣ N_r` listed in §3 of the addendum: all of them have certificates in the tables. -/
theorem n17_noZero_5_29 {a : ℕ} {p : ℂ} (hp : IsPrimitiveRoot p (5 * 29 ^ a)) {T : ℂ}
    (hT : ‖T‖ = 1) : Z2.zf_W (5 * 29 ^ a) p T ≠ 0 :=
  n17_chk_sound n17_c5_29_ok (by norm_num [n17_c5_29]) hp hT

/-! ### The corollaries -/

/-- **Corollary 125 (4)** (v261): `𝒲_{[h]}(T; p) ≠ 0` for `|T| = 1` and every primitive `h`-th
root of unity `p`, for every odd `h` with `3 ≤ h ≤ 9999`.

Scope: `𝒲_{[h]}(T; p)` is `Z2.zf_W h p T` (as in `Z2.corollary125_1_2`). The proof follows
Theorem 293 with one change: instead of `ℓ ∤ N_r` (coprimality of `A_r`, `B_r` modulo every prime
above `ℓ`), coprimality over `𝔽_ℓ[x]/(g)` for one irreducible factor `g` of `Φ_r` modulo `ℓ` is
used (`n17_noZero`; the prime of `ℤ̄` above `ℓ` can be chosen). The exact computations of §3 are
replaced by @NCERT@ certificates (`g`, Bezout cofactors, inverses of `x^{r/q} − 1`), each
checked in the kernel by `n17_chk` (Kronecker substitution, `decide +kernel`), and @NGEN@ pairs
`(r, ℓ)` in the range of parts (1)–(3); irreducibility of `g` is not needed and not checked.

[formalises: v261 Corollary 125 (4)] -/
theorem n17_corollary125_4 {h : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (h9 : h ≤ 9999) {p : ℂ}
    (hp : IsPrimitiveRoot p h) {T : ℂ} (hT : ‖T‖ = 1) : Z2.zf_W h p T ≠ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, h = 2 * i + 3 := by
    obtain ⟨j, rfl⟩ := hodd
    exact ⟨j - 1, by omega⟩
  have hc := n17_cover
  rw [n17_frc_eq, List.all_eq_true] at hc
  rcases n17_cov_sound _ _ _ (hc i (List.mem_range.2 (by omega))) with h0 | ⟨e, he, a, ha, hh⟩
  · simp at h0
  · have hg : n17_Good e.1 e.2 := by
      rcases List.mem_append.1 he with he | he
      · exact n17_good_gen he
      · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 he
        exact n17_good_tab hC
    rw [hh] at hp ⊢
    exact hg a ha p hp T hT

/-- **Corollary 125** (v261): `𝒲_{[h]}(T; p)` has no zero on `|T| = 1`, for every primitive
`h`-th root of unity `p`, in each of the cases (1) `h = ℓ^a`, `ℓ` an odd prime, `a ≥ 1`;
(2) `h = 3ℓ^a`, `ℓ ≥ 5` prime, `a ≥ 1`; (3) `h = 5ℓ^a` with `ℓ ≠ 29`, and `h = 7ℓ^a` with
`ℓ ∉ {2, 338687}`, `ℓ` prime; (4) every odd `h` with `3 ≤ h ≤ 9999`.

Scope: `𝒲_{[h]}(T; p)` is `Z2.zf_W h p T`, the terminating sum `Σ_{n ≤ (h−1)/2} c_n Tⁿ`. In (3)
every `a ≥ 0` is allowed, and `ℓ = 5` resp. `ℓ = 7` (prime powers, the text excludes them as
they are in (1)); `ℓ = 2` is excluded for `r = 7` only. The computations behind (3) and (4) are
checked in Lean: (3) by Bezout identities (`N1.corollary125_3`), (4) by @NCERT@ certificates
checked in the kernel (`n17_corollary125_4`).

[formalises: v261 Corollary 125] -/
theorem n17_corollary125 {T : ℂ} (hT : ‖T‖ = 1) :
    (∀ ℓ a : ℕ, ℓ.Prime → ℓ ≠ 2 → 1 ≤ a → ∀ p : ℂ, IsPrimitiveRoot p (ℓ ^ a) →
      Z2.zf_W (ℓ ^ a) p T ≠ 0) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → ∀ p : ℂ, IsPrimitiveRoot p (3 * ℓ ^ a) →
      Z2.zf_W (3 * ℓ ^ a) p T ≠ 0) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → ℓ ≠ 29 → ∀ p : ℂ, IsPrimitiveRoot p (5 * ℓ ^ a) →
      Z2.zf_W (5 * ℓ ^ a) p T ≠ 0) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≠ 338687 → ∀ p : ℂ, IsPrimitiveRoot p (7 * ℓ ^ a) →
      Z2.zf_W (7 * ℓ ^ a) p T ≠ 0) ∧
    (∀ h : ℕ, Odd h → 3 ≤ h → h ≤ 9999 → ∀ p : ℂ, IsPrimitiveRoot p h → Z2.zf_W h p T ≠ 0) :=
  ⟨fun _ _ hl h2 ha p hp ↦ (Z2.corollary125_1_2 hl ha hT).1 h2 p hp,
    fun _ _ hl h5 ha p hp ↦ (Z2.corollary125_1_2 hl ha hT).2 h5 p hp,
    fun _ _ hl h29 p hp ↦ (N1.corollary125_3 hl hT).1 h29 p hp,
    fun _ _ hl h2 h3 p hp ↦ (N1.corollary125_3 hl hT).2 h2 h3 p hp,
    fun _ hodd h3 h9 _ hp ↦ n17_corollary125_4 hodd h3 h9 hp hT⟩

/-- **Corollary 127** (v261): `φ₀(−ζ) ≠ 0` and `φ₁(−ζ) ≠ 0` for every primitive root of unity
`ζ` whose odd order `h` is in the range of Corollary 125: the odd prime powers, `3ℓ^a`, `5ℓ^a`
(`ℓ ≠ 29`), `7ℓ^a` (`ℓ ≠ 338687`), and every odd `h ≤ 9999`.

Scope: `φ₀(−ζ)`, `φ₁(−ζ)` are the terminating sums `Z2.zf_phi0`, `Z2.zf_phi1` (as in
`Z2.corollary127_1_2`; the terms with `k > (h − 1)/2` vanish for odd `h`); `h` odd means `ℓ ≠ 2`
in every case, `a ≥ 1` in the first two cases (`h = 1` and `h = 3` are not of the form `3ℓ^a`
with `ℓ ≥ 5`, `a ≥ 1`; `h = 3` is a prime power), `a ≥ 0` for `5ℓ^a`, `7ℓ^a`, and `3 ≤ h` in the
last case. From `φ₀(−ζ) = 𝒲_{[h]}(1/ζ; ζ)`, `φ₁(−ζ) = −ζ 𝒲_{[h]}(ζ; ζ)` and Corollary 125.

[formalises: v261 Corollary 127] -/
theorem n17_corollary127 {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h)
    (hh : (∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ 1 ≤ a ∧ h = ℓ ^ a) ∨
      (∃ ℓ a : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ 1 ≤ a ∧ h = 3 * ℓ ^ a) ∨
      (∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 29 ∧ h = 5 * ℓ ^ a) ∨
      (∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 338687 ∧ h = 7 * ℓ ^ a) ∨
      (Odd h ∧ 3 ≤ h ∧ h ≤ 9999)) :
    Z2.zf_phi0 h ζ ≠ 0 ∧ Z2.zf_phi1 h ζ ≠ 0 := by
  have hW : 0 < h ∧ ∀ T : ℂ, ‖T‖ = 1 → Z2.zf_W h ζ T ≠ 0 := by
    rcases hh with ⟨ℓ, a, hl, h2, ha, rfl⟩ | ⟨ℓ, a, hl, h5, ha, rfl⟩ | ⟨ℓ, a, hl, -, h29, rfl⟩ |
      ⟨ℓ, a, hl, h2, h3, rfl⟩ | ⟨hodd, h3, h9⟩
    · exact ⟨pow_pos hl.pos a, fun T hT ↦ (n17_corollary125 hT).1 ℓ a hl h2 ha ζ hζ⟩
    · exact ⟨by have := pow_pos hl.pos a; omega,
        fun T hT ↦ (n17_corollary125 hT).2.1 ℓ a hl h5 ha ζ hζ⟩
    · exact ⟨by have := pow_pos hl.pos a; omega,
        fun T hT ↦ (n17_corollary125 hT).2.2.1 ℓ a hl h29 ζ hζ⟩
    · exact ⟨by have := pow_pos hl.pos a; omega,
        fun T hT ↦ (n17_corollary125 hT).2.2.2.1 ℓ a hl h2 h3 ζ hζ⟩
    · exact ⟨by omega, fun T hT ↦ (n17_corollary125 hT).2.2.2.2 h hodd h3 h9 ζ hζ⟩
  obtain ⟨hpos, hW⟩ := hW
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hpos.ne'
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hpos.ne'
  refine ⟨?_, ?_⟩
  · rw [Z2.zf_phi0_eq hζ0]
    exact hW _ (by rw [norm_inv, hn, inv_one])
  · rw [Z2.zf_phi1_eq]
    exact mul_ne_zero (neg_ne_zero.2 hζ0) (hW _ hn)

end MockTheta.N17

end
