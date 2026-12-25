module

public import MockTheta.N76CCor109Z
import Mathlib.Tactic

/-!
# v234 Observation M97: the zero counts

`n77_f_Za m h`: the zeros `z` of `A(h/m; z)` on `|z| = 1` with `|w| < 1`; `n77_f_Zb m h`: the
`j < m`
with `W_j = A(h/m; ζ^j) = 0`. From `N76.n76_cm97` they are `{1}`, `{ζ}` or `∅` (resp. `{0}`, `{1}`
or `∅`), and summed over the fractions they give the counts of the text: `32` zeros for odd
`3 ≤ m ≤ 27` (all at `m = 5, 15, 25`), `344` zeros for odd `3 ≤ m ≤ 99`, over `2006` fractions.
-/

@[expose] public section

open Complex Finset MockTheta.Z2

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

/-- The zeros of `A(h/m; z)` on `|z| = 1` with `|w| < 1`. -/
def n77_f_Za (m h : ℕ) : Set ℂ :=
  {z | ‖z‖ = 1 ∧ ∃ w y : ℂ, w ^ 2 + w = (z ^ m)⁻¹ ∧ y ^ m = w ∧ ‖w‖ < 1 ∧
    zf_Wc m (cexp (2 * Real.pi * I * (h / m))) z y 0 = 0}

/-- The `j < m` with `W_j = A(h/m; ζ^j) = 0` (some `|w| < 1`). -/
def n77_f_Zb (m h : ℕ) : Set ℕ :=
  {j | j < m ∧ ∃ w y : ℂ, w ^ 2 + w = (((cexp (2 * Real.pi * I * (h / m))) ^ j) ^ m)⁻¹ ∧
    y ^ m = w ∧ ‖w‖ < 1 ∧
    zf_Wc m (cexp (2 * Real.pi * I * (h / m))) ((cexp (2 * Real.pi * I * (h / m))) ^ j) y 0 = 0}

/-- Cyclic data at a root of unity `z`: `w = 1/φ` and an `m`-th root `y`. -/
lemma n77_f_data {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ^ m = 1) :
    ∃ w y : ℂ, w ^ 2 + w = (z ^ m)⁻¹ ∧ y ^ m = w ∧ ‖w‖ < 1 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((zf_wφ : ℝ) : ℂ) hm
  refine ⟨_, y, ?_, hy, ?_⟩
  · rw [hz]; simpa using zf_wφ_eq 0
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos zf_wφ_pos]
    unfold zf_wφ
    have : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- The class of `(m, h)` with a zero at `z = 1`. -/
def n77_f_c1 (m h : ℕ) : Bool := m % 5 == 0 && (h % 5 == 2 || h % 5 == 3)

/-- The class of `(m, h)` with a zero at `z = ζ`. -/
def n77_f_c2 (m h : ℕ) : Bool := m % 5 == 0 && (h % 5 == 1 || h % 5 == 4)

lemma n77_f_Za_eq {m h : ℕ} (hodd : Odd m) (h3 : 3 ≤ m) (h501 : m ≤ 501) (hcop : h.Coprime m) :
    n77_f_Za m h = if n77_f_c1 m h then {1} else if n77_f_c2 m h then
      {cexp (2 * Real.pi * I * (h / m))} else ∅ := by
  set ζ := cexp (2 * Real.pi * I * (h / m))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  have hiff := fun {z w y : ℂ} ↦ n76_cm97.1 (z := z) (w := w) (y := y) hodd (Or.inr ⟨h3, h501⟩)
    hcop (rfl : ζ = _)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hodd.pos.ne'
  have hne : (1 : ℂ) ≠ ζ := fun e ↦ by
    have := hζ.pow_eq_one_iff_dvd 1; rw [← e, one_pow] at this
    have := Nat.le_of_dvd one_pos (this.1 rfl); omega
  ext z
  simp only [n77_f_Za, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, w, y, hw, hy, hw1, hW⟩
    obtain ⟨h5, hc⟩ := (hiff hz hw hy hw1).1 hW
    rcases hc with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · simp [n77_f_c1, h5, hh]
    · have : n77_f_c1 m h = false := by
        simp only [n77_f_c1, h5]; rcases hh with hh | hh <;> simp [hh]
      simp [this, n77_f_c2, h5, hh]
  · intro hz
    split_ifs at hz with h1 h2
    · rw [Set.mem_singleton_iff.1 hz]
      obtain ⟨w, y, hw, hy, hw1⟩ := n77_f_data hodd.pos (one_pow m)
      refine ⟨norm_one, w, y, hw, hy, hw1, (hiff norm_one hw hy hw1).2 ?_⟩
      simp only [n77_f_c1, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
      exact ⟨h1.1, Or.inl ⟨rfl, h1.2⟩⟩
    · rw [Set.mem_singleton_iff.1 hz]
      obtain ⟨w, y, hw, hy, hw1⟩ := n77_f_data hodd.pos hζ.pow_eq_one
      refine ⟨hζn, w, y, hw, hy, hw1, (hiff hζn hw hy hw1).2 ?_⟩
      simp only [n77_f_c2, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h2
      exact ⟨h2.1, Or.inr ⟨rfl, h2.2⟩⟩
    · exact absurd hz (Set.notMem_empty z)

lemma n77_f_Za_ncard {m h : ℕ} (hodd : Odd m) (h3 : 3 ≤ m) (h501 : m ≤ 501)
    (hcop : h.Coprime m) :
    (n77_f_Za m h).ncard = if n77_f_c1 m h || n77_f_c2 m h then 1 else 0 := by
  rw [n77_f_Za_eq hodd h3 h501 hcop]
  split_ifs with h1 h2 h3' <;> simp_all

lemma n77_f_Zb_eq {m h : ℕ} (hodd : Odd m) (h3 : 3 ≤ m) (h501 : m ≤ 501) (hcop : h.Coprime m) :
    n77_f_Zb m h = if n77_f_c1 m h then {0} else if n77_f_c2 m h then {1} else ∅ := by
  set ζ := cexp (2 * Real.pi * I * (h / m))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  have hiff := fun j {w y : ℂ} ↦ n76_cm97.2 (w := w) (y := y) hodd (by omega)
    (Or.inr (Or.inr h501)) hcop (rfl : ζ = _) j
  have hd : ∀ j, ∃ w y : ℂ, w ^ 2 + w = ((ζ ^ j) ^ m)⁻¹ ∧ y ^ m = w ∧ ‖w‖ < 1 := fun j ↦
    n77_f_data hodd.pos (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  ext j
  simp only [n77_f_Zb, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hj, w, y, hw, hy, hw1, hW⟩
    obtain ⟨h5, hc⟩ := (hiff j hw hy hw1).1 hW
    rw [Nat.mod_eq_of_lt hj] at hc
    rcases hc with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · simp [n77_f_c1, h5, hh]
    · have : n77_f_c1 m h = false := by
        simp only [n77_f_c1, h5]; rcases hh with hh | hh <;> simp [hh]
      simp [this, n77_f_c2, h5, hh]
  · intro hj
    split_ifs at hj with h1 h2
    · rw [Set.mem_singleton_iff.1 hj]
      obtain ⟨w, y, hw, hy, hw1⟩ := hd 0
      refine ⟨by omega, w, y, hw, hy, hw1, (hiff 0 hw hy hw1).2 ?_⟩
      simp only [n77_f_c1, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
      exact ⟨h1.1, Or.inl ⟨Nat.zero_mod m, h1.2⟩⟩
    · rw [Set.mem_singleton_iff.1 hj]
      obtain ⟨w, y, hw, hy, hw1⟩ := hd 1
      refine ⟨by omega, w, y, hw, hy, hw1, (hiff 1 hw hy hw1).2 ?_⟩
      simp only [n77_f_c2, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h2
      exact ⟨h2.1, Or.inr ⟨Nat.mod_eq_of_lt (by omega), h2.2⟩⟩
    · exact absurd hj (Set.notMem_empty j)

lemma n77_f_Zb_ncard {m h : ℕ} (hodd : Odd m) (h3 : 3 ≤ m) (h501 : m ≤ 501)
    (hcop : h.Coprime m) :
    (n77_f_Zb m h).ncard = if n77_f_c1 m h || n77_f_c2 m h then 1 else 0 := by
  rw [n77_f_Zb_eq hodd h3 h501 hcop]
  split_ifs with h1 h2 h3' <;> simp_all

/-- The odd `m` with `3 ≤ m ≤ M`. -/
def n77_f_ms (M : ℕ) : Finset ℕ := (range (M + 1)).filter fun m ↦ m % 2 = 1 ∧ 3 ≤ m

/-- The residues prime to `m`. -/
def n77_f_hs97 (m : ℕ) : Finset ℕ := (range m).filter fun h ↦ h.Coprime m

lemma n77_f_sum_eq {M : ℕ} (hM : M ≤ 501) {f : ℕ → ℕ → ℕ}
    (hf : ∀ m h, Odd m → 3 ≤ m → m ≤ 501 → h.Coprime m →
      f m h = if n77_f_c1 m h || n77_f_c2 m h then 1 else 0) :
    ∑ m ∈ n77_f_ms M, ∑ h ∈ n77_f_hs97 m, f m h =
      ∑ m ∈ n77_f_ms M, ∑ h ∈ n77_f_hs97 m, if n77_f_c1 m h || n77_f_c2 m h then 1 else 0 := by
  refine sum_congr rfl fun m hm ↦ sum_congr rfl fun h hh ↦ ?_
  simp only [n77_f_ms, mem_filter, mem_range] at hm
  simp only [n77_f_hs97, mem_filter] at hh
  exact hf m h (Nat.odd_iff.2 hm.2.1) hm.2.2 (by omega) hh.2

/-- **The zero counts of Observation M97** of v234: (a) for odd `3 ≤ m ≤ 27` and all
`h < m` prime to `m`, the zeros of `A(h/m; z)` on `|z| = 1` with `|w| < 1` number `32` (all at
`m = 5, 15, 25`); (b) for odd `3 ≤ m ≤ 99` (`2006` fractions) and `j < m`, the zeros of
`W_j = A(h/m; ζ^j)` number `344`. -/
theorem n77_f_m97_counts :
    ∑ m ∈ n77_f_ms 27, ∑ h ∈ n77_f_hs97 m, (n77_f_Za m h).ncard = 32 ∧
    (∀ m ∈ n77_f_ms 27, m ≠ 5 → m ≠ 15 → m ≠ 25 →
      ∀ h ∈ n77_f_hs97 m, n77_f_Za m h = ∅) ∧
    ∑ m ∈ n77_f_ms 99, (n77_f_hs97 m).card = 2006 ∧
    ∑ m ∈ n77_f_ms 99, ∑ h ∈ n77_f_hs97 m, (n77_f_Zb m h).ncard = 344 := by
  refine ⟨?_, ?_, by decide +kernel, ?_⟩
  · rw [n77_f_sum_eq (by norm_num) fun m h ho h3 h5 hc ↦ n77_f_Za_ncard ho h3 h5 hc]
    decide +kernel
  · intro m hm h5 h15 h25 h hh
    simp only [n77_f_ms, mem_filter, mem_range] at hm
    simp only [n77_f_hs97, mem_filter] at hh
    rw [n77_f_Za_eq (Nat.odd_iff.2 hm.2.1) hm.2.2 (by omega) hh.2]
    have : m % 5 ≠ 0 := by omega
    simp [n77_f_c1, n77_f_c2, this]
  · rw [n77_f_sum_eq (by norm_num) fun m h ho h3 h5 hc ↦ n77_f_Zb_ncard ho h3 h5 hc]
    decide +kernel

end MockTheta.N77
