module

public import MockTheta.N77FM107
public import MockTheta.Z2Cor99
import Mathlib.Tactic

/-!
# v234 Observation M97 (b): a lower bound for the other `W_j`, the checker

At `z = ζ^j` (`ζ = e^{2πih/m}`) the cyclic data are `w = 1/φ`, `y = φ^{−1/m} > 0`, and
`W_j = A(h/m; ζ^j) = zf_Wc m ζ (ζ^j) y 0 = Σ_{r<m} d_r ζ^{jr}` with `d_r = zf_cc ζ 1 y r`.
`n77_f_wb_chk` evaluates the `d_r` once per `h` on balls at scale `2¹²⁸`, then each `W_j` by Horner,
and checks `|W_j| ≥ B/2¹²⁸` for every `h` of a list and `j` that is not a
zero of Corollary 99 (c); `n77_f_wb_of_chk` is its soundness, `n77_f_wb_of_chunks` combines lists
that cover the residues prime to `m`. The ball of `y` comes from integer bounds
`lo, hi` with `lo^m < 2¹²⁸ᵐ/φ < hi^m` (`n77_f_y_mem`).
-/

@[expose] public section

open Complex Finset QSeries.Ball QSeries.Ball.CBall

noncomputable section

namespace MockTheta.N77

open MockTheta.Z2 MockTheta.N76

/-! ### The ball of `y = φ^{−1/m}` -/

lemma n77_f_y_lo {m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {lo : ℤ}
    (hlo : 0 ≤ lo) (h : (2 * lo ^ m + S128 ^ m) ^ 2 < 5 * S128 ^ (2 * m)) :
    (lo : ℝ) / S128 ≤ y := by
  have hS : (0 : ℝ) < S128 := rs_pos S128_pos
  have h1 : ((2 * lo ^ m + S128 ^ m : ℤ) : ℝ) < √5 * (S128 : ℝ) ^ m := by
    have hp : (0 : ℝ) ≤ ((2 * lo ^ m + S128 ^ m : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ 2 * lo ^ m + S128 ^ m := by
        have := S128_pos; positivity
      exact_mod_cast this
    rw [← Real.sqrt_sq hp, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (S128 : ℝ) ^ m),
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have : (((2 * lo ^ m + S128 ^ m) ^ 2 : ℤ) : ℝ) < ((5 * S128 ^ (2 * m) : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at this ⊢
    rw [← pow_mul, mul_comm m 2]; linarith
  push_cast at h1
  have h2 : ((lo : ℝ) / S128) ^ m < y ^ m := by
    rw [hy, zf_wφ, div_pow, div_lt_iff₀ (by positivity)]
    nlinarith
  exact (pow_lt_pow_iff_left₀ (by positivity) hy0.le hm.ne').1 h2 |>.le

lemma n77_f_y_hi {m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {hi : ℤ}
    (hhi : 0 ≤ hi) (h : 5 * S128 ^ (2 * m) < (2 * hi ^ m + S128 ^ m) ^ 2) :
    y ≤ (hi : ℝ) / S128 := by
  have hS : (0 : ℝ) < S128 := rs_pos S128_pos
  have h1 : √5 * (S128 : ℝ) ^ m < ((2 * hi ^ m + S128 ^ m : ℤ) : ℝ) := by
    have hp : (0 : ℝ) ≤ ((2 * hi ^ m + S128 ^ m : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ 2 * hi ^ m + S128 ^ m := by
        have := S128_pos; positivity
      exact_mod_cast this
    rw [← Real.sqrt_sq hp, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (S128 : ℝ) ^ m),
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_lt_sqrt (by positivity)
    have : ((5 * S128 ^ (2 * m) : ℤ) : ℝ) < (((2 * hi ^ m + S128 ^ m) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at this ⊢
    rw [← pow_mul, mul_comm m 2]; linarith
  push_cast at h1
  have h2 : y ^ m < ((hi : ℝ) / S128) ^ m := by
    rw [hy, zf_wφ, div_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  exact (pow_lt_pow_iff_left₀ hy0.le (by positivity) hm.ne').1 h2 |>.le

/-- `2¹²⁸` as a natural number. -/
def n77_f_SN : ℕ := 340282366920938463463374607431768211456

/-- The bounds on `lo`, `hi` for `m` (in `ℕ`, where the kernel computes powers fast). -/
def n77_f_yok (m lo hi : ℕ) : Bool :=
  decide (lo ≤ hi ∧ (2 * lo ^ m + n77_f_SN ^ m) ^ 2 < 5 * n77_f_SN ^ (2 * m) ∧
    5 * n77_f_SN ^ (2 * m) < (2 * hi ^ m + n77_f_SN ^ m) ^ 2)

/-- The ball of `y` from `lo`, `hi`. -/
def n77_f_yb (lo hi : ℕ) : CBall := ⟨((lo : ℤ) + hi) / 2, 0, ((hi : ℤ) - lo) / 2 + 1⟩

lemma n77_f_y_mem {m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {lo hi : ℕ}
    (h : n77_f_yok m lo hi = true) : MemS S128 (y : ℂ) (n77_f_yb lo hi) := by
  simp only [n77_f_yok, decide_eq_true_eq] at h
  obtain ⟨hle, h1, h2⟩ := h
  have e : ((n77_f_SN : ℕ) : ℤ) = S128 := by norm_num [n77_f_SN, S128]
  have h1' : (2 * (lo : ℤ) ^ m + S128 ^ m) ^ 2 < 5 * S128 ^ (2 * m) := by
    rw [← e]; exact_mod_cast h1
  have h2' : 5 * S128 ^ (2 * m) < (2 * (hi : ℤ) ^ m + S128 ^ m) ^ 2 := by
    rw [← e]; exact_mod_cast h2
  have hS := S128_pos
  have a1 := n77_f_y_lo hm hy0 hy (by positivity) h1'
  have a2 := n77_f_y_hi hm hy0 hy (by positivity) h2'
  have hle' : (lo : ℤ) ≤ hi := by exact_mod_cast hle
  unfold n77_f_yb
  generalize (lo : ℤ) = L at *
  generalize (hi : ℤ) = H at *
  refine memS_ofReal S128_pos (le_trans ?_ a1) (le_trans a2 ?_)
  · apply div_le_div_of_nonneg_right _ (by exact_mod_cast hS.le)
    exact_mod_cast (by omega)
  · apply div_le_div_of_nonneg_right _ (by exact_mod_cast hS.le)
    exact_mod_cast (by omega)

/-! ### `W(z) = Σ_{r<m} d_r z^r` on balls, by Horner -/

lemma n77_f_cc_z (ζ z y : ℂ) : ∀ r, zf_cc ζ z y r = zf_cc ζ 1 y r * z ^ r
  | 0 => by simp [zf_cc]
  | r + 1 => by
    simp only [zf_cc]; rw [n77_f_cc_z ζ z y r]; ring

/-- `[d_r, …, d_{r+k−1}]` from the balls `d` of `d_r = zf_cc ζ 1 y r` and `p` of `ζ^r`. -/
def n77_f_dl (zb yb : CBall) : ℕ → CBall → CBall → List CBall
  | 0, _, _ => []
  | k + 1, d, p =>
    let p1 := n77_f_q_mul p zb
    d :: n77_f_dl zb yb k (n77_f_q_mul d (n77_f_q_mul (n77_f_q_mul yb p1)
      (add (oneS S128) (n77_f_q_mul p1 yb)))) p1

/-- Horner: `d_0 + z (d_1 + z (…))`. -/
def n77_f_hor (zb : CBall) : List CBall → CBall
  | [] => zero
  | d :: ds => add d (n77_f_q_mul zb (n77_f_hor zb ds))

lemma n77_f_hor_mem {ζ y z : ℂ} {zb yb zzb : CBall} (hz : MemS S128 ζ zb) (hy : MemS S128 y yb)
    (hzz : MemS S128 z zzb) : ∀ (k r : ℕ) (d p : CBall), MemS S128 (zf_cc ζ 1 y r) d →
    MemS S128 (ζ ^ r) p →
    MemS S128 (∑ i ∈ range k, zf_cc ζ 1 y (r + i) * z ^ i) (n77_f_hor zzb (n77_f_dl zb yb k d p))
  | 0, _, _, _, _, _ => by simpa [n77_f_dl, n77_f_hor] using mem_zeroS
  | k + 1, r, d, p, hd, hp => by
    have hp1 : MemS S128 (ζ ^ (r + 1)) (n77_f_q_mul p zb) := by
      rw [pow_succ]; exact n77_f_q_mem_mul hp hz
    have hd1 : MemS S128 (zf_cc ζ 1 y (r + 1)) (n77_f_q_mul d (n77_f_q_mul (n77_f_q_mul yb
        (n77_f_q_mul p zb)) (add (oneS S128) (n77_f_q_mul (n77_f_q_mul p zb) yb)))) := by
      have e : zf_cc ζ 1 y (r + 1) =
          zf_cc ζ 1 y r * (y * ζ ^ (r + 1) * (1 + ζ ^ (r + 1) * y)) := by
        simp only [zf_cc]; ring
      rw [e]
      exact n77_f_q_mem_mul hd (n77_f_q_mem_mul (n77_f_q_mem_mul hy hp1)
        (mem_addS (mem_oneS S128_pos) (n77_f_q_mem_mul hp1 hy)))
    have ih := n77_f_hor_mem hz hy hzz k (r + 1) _ _ hd1 hp1
    have e : ∑ i ∈ range (k + 1), zf_cc ζ 1 y (r + i) * z ^ i =
        zf_cc ζ 1 y r + z * ∑ i ∈ range k, zf_cc ζ 1 y (r + 1 + i) * z ^ i := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, add_zero, pow_succ]
      rw [add_comm]; congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show r + (i + 1) = r + 1 + i by ring]; ring
    rw [e]
    exact mem_addS hd (n77_f_q_mem_mul hzz ih)

/-- The zeros of Corollary 99 (c). -/
def n77_f_isZ (m h j : ℕ) : Bool :=
  m % 5 == 0 && ((j % m == 0 && (h % 5 == 2 || h % 5 == 3)) ||
    (j % m == 1 && (h % 5 == 1 || h % 5 == 4)))

/-- The `j` loop: `j, j+1, …, j+k−1` with `pz` the ball of `ζ^j`. -/
def n77_f_jall (m h : ℕ) (B : ℤ) (zb : CBall) (ds : List CBall) : ℕ → ℕ → CBall → Bool
  | 0, _, _ => true
  | k + 1, j, pz => (n77_f_isZ m h j || absGe (n77_f_hor pz ds) B) &&
      n77_f_jall m h B zb ds k (j + 1) (n77_f_q_mul pz zb)

lemma n77_f_jall_spec {m h : ℕ} {B : ℤ} {zb : CBall} {ds : List CBall} {ζ : ℂ}
    (hz : MemS S128 ζ zb) {P : ℂ → Prop}
    (hP : ∀ (j : ℕ) (pz : CBall), MemS S128 (ζ ^ j) pz →
      absGe (n77_f_hor pz ds) B = true → P (ζ ^ j)) :
    ∀ (k j : ℕ) (pz : CBall), MemS S128 (ζ ^ j) pz → n77_f_jall m h B zb ds k j pz = true →
      ∀ i < k, n77_f_isZ m h (j + i) = false → P (ζ ^ (j + i))
  | 0, _, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, j, pz, hpz, hc, i, hi, hZ => by
    simp only [n77_f_jall, Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    rcases i with _ | i
    · rcases h1 with h1 | h1
      · simp only [add_zero] at hZ; rw [hZ] at h1; exact absurd h1 Bool.false_ne_true
      · exact hP j pz hpz h1
    · have hpz1 : MemS S128 (ζ ^ (j + 1)) (n77_f_q_mul pz zb) := by
        rw [pow_succ]; exact n77_f_q_mem_mul hpz hz
      have := n77_f_jall_spec hz hP k (j + 1) _ hpz1 h2 i (by omega)
        (by rw [show j + 1 + i = j + (i + 1) by ring]; exact hZ)
      rwa [show j + 1 + i = j + (i + 1) by ring] at this

/-- The check for `m` and the residues `L`: `|W_j| ≥ B/2¹²⁸` for all `h ∈ L` and `j < m` not a
zero. -/
def n77_f_wb_chk (m lo hi : ℕ) (B : ℤ) (L : List ℕ) : Bool :=
  n77_f_yok m lo hi && Option.any (fun Q1 ↦
    L.all fun h ↦
      let zb := n77_f_q_pw Q1 h
      n77_f_jall m h B zb (n77_f_dl zb (n77_f_yb lo hi) m (oneS S128) (oneS S128)) m 0
        (oneS S128))
    (expB8S S128 130 (n77_f_q_x0 m))

lemma n77_f_Wc_eq (m : ℕ) (ζ z y : ℂ) :
    zf_Wc m ζ z y 0 = ∑ r ∈ range m, zf_cc ζ 1 y (0 + r) * z ^ r := by
  simp only [zf_Wc, Int.zero_mul, zpow_zero, mul_one, zero_add]
  exact sum_congr rfl fun r _ ↦ n77_f_cc_z ζ z y r

/-- Soundness. -/
theorem n77_f_wb_of_chk {m lo hi : ℕ} {B : ℤ} {L : List ℕ} (hm : 0 < m)
    (hc : n77_f_wb_chk m lo hi B L = true) {h j : ℕ} {ζ : ℂ} (hcop : h.Coprime m)
    (hL : h % m ∈ L) (hζd : ζ = cexp (2 * Real.pi * I * (h / m)))
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) (hZ : n77_f_isZ m h j = false) :
    (B : ℝ) / S128 ≤ ‖zf_Wc m ζ (ζ ^ j) y 0‖ := by
  simp only [n77_f_wb_chk, Bool.and_eq_true] at hc
  obtain ⟨hyok, hc⟩ := hc
  obtain ⟨Q1, hE, hc⟩ := n76_m107_any hc
  have hQ1 : MemS S128 (cexp (2 * Real.pi * I / m)) Q1 := by
    have hx : MemS S128 (I * (Real.pi + Real.pi) / ((m : ℤ) : ℂ)) (n77_f_q_x0 m) :=
      mem_divIntS S128_pos (mem_mulIS (mem_addS mem_piB128 mem_piB128)) (by exact_mod_cast hm)
    have he : 2 * Real.pi * I / m = I * (Real.pi + Real.pi) / ((m : ℤ) : ℂ) := by
      push_cast; ring
    rw [he]; exact mem_expB8S S128_pos hx hE
  have hprim : IsPrimitiveRoot (cexp (2 * Real.pi * I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  have hζ : ζ = cexp (2 * Real.pi * I / m) ^ (h % m) := by
    have e1 : ζ = cexp (2 * Real.pi * I / m) ^ h := by
      rw [hζd, ← Complex.exp_nat_mul,
        show (h : ℂ) * (2 * Real.pi * I / m) = 2 * Real.pi * I * (h / m) by ring]
    rw [e1]
    conv_lhs => rw [← Nat.mod_add_div h m, pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  have hζm : ζ ^ m = 1 := by
    rw [hζ]; exact (hprim.pow_of_coprime _ (by
      change Nat.gcd (h % m) m = 1; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop)).pow_eq_one
  have hzj : ζ ^ j = ζ ^ (j % m) := by
    conv_lhs => rw [← Nat.mod_add_div j m, pow_add, pow_mul, hζm, one_pow, mul_one]
  rw [List.all_eq_true] at hc
  have hc := hc _ hL
  have hzb := n77_f_q_mem_pw hQ1 (h % m)
  rw [← hζ] at hzb
  have hZ' : n77_f_isZ m (h % m) (0 + j % m) = false := by
    rw [zero_add]
    unfold n77_f_isZ at hZ ⊢
    by_cases hm5 : m % 5 = 0
    · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm5), Nat.mod_mod]; exact hZ
    · simp [hm5]
  have hyb := n77_f_y_mem hm hy0 hy hyok
  have key := n77_f_jall_spec hzb (P := fun z ↦ (B : ℝ) / S128 ≤ ‖zf_Wc m ζ z y 0‖)
    (fun j' pz hpz hg ↦ by
      have := absGe_specS S128_pos (n77_f_hor_mem hzb hyb hpz m 0 _ _
        (by simpa [zf_cc] using mem_oneS S128_pos) (by simpa using mem_oneS S128_pos)) hg
      rw [n77_f_Wc_eq]; exact this)
    m 0 (oneS S128) (by simpa using mem_oneS S128_pos) hc (j % m) (Nat.mod_lt _ hm) hZ'
  rw [zero_add, ← hzj] at key
  exact key

lemma n77_f_isZ_sub {m h : ℕ} (j : ℕ) (hh : h ≤ m) : n77_f_isZ m (m - h) j = n77_f_isZ m h j := by
  unfold n77_f_isZ
  by_cases hm5 : m % 5 = 0
  · have : h % 5 = 0 ∨ h % 5 = 1 ∨ h % 5 = 2 ∨ h % 5 = 3 ∨ h % 5 = 4 := by omega
    rcases this with e | e | e | e | e
    · have e2 : (m - h) % 5 = 0 := by omega
      simp [e, e2]
    · have e2 : (m - h) % 5 = 4 := by omega
      simp [e, e2]
    · have e2 : (m - h) % 5 = 3 := by omega
      simp [e, e2]
    · have e2 : (m - h) % 5 = 2 := by omega
      simp [e, e2]
    · have e2 : (m - h) % 5 = 1 := by omega
      simp [e, e2]
  · rw [show (m % 5 == 0) = false by simpa using hm5]; rfl

lemma n77_f_cc_conj (ζ z : ℂ) (y : ℝ) : ∀ r,
    zf_cc (starRingEnd ℂ ζ) (starRingEnd ℂ z) y r = starRingEnd ℂ (zf_cc ζ z y r)
  | 0 => by simp [zf_cc]
  | r + 1 => by
    simp only [zf_cc, n77_f_cc_conj ζ z y r, map_mul, map_add, map_pow, map_one,
      Complex.conj_ofReal]

lemma n77_f_Wc_conj (m : ℕ) (ζ : ℂ) (y : ℝ) (j : ℕ) :
    ‖zf_Wc m (starRingEnd ℂ ζ) (starRingEnd ℂ ζ ^ j) y 0‖ = ‖zf_Wc m ζ (ζ ^ j) y 0‖ := by
  simp only [zf_Wc, Int.zero_mul, zpow_zero, mul_one, ← map_pow, n77_f_cc_conj, ← map_sum]
  exact Complex.norm_conj _

/-- Chunks of residues covering those prime to `m`, up to `h ↦ m − h` (complex conjugation). -/
theorem n77_f_wb_of_chunks {m lo hi : ℕ} {B : ℤ} (hm1 : 1 < m) {Ls : List (List ℕ)}
    (hcs : Ls.all (n77_f_wb_chk m lo hi B) = true)
    (hcov : ∀ h < m, h.Coprime m → ∃ L ∈ Ls, h ∈ L ∨ m - h ∈ L)
    {h j : ℕ} {ζ : ℂ} (hcop : h.Coprime m) (hζd : ζ = cexp (2 * Real.pi * I * (h / m)))
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) (hZ : n77_f_isZ m h j = false) :
    (B : ℝ) / S128 ≤ ‖zf_Wc m ζ (ζ ^ j) y 0‖ := by
  have hm : 0 < m := by omega
  have hc' : (h % m).Coprime m := by
    change Nat.gcd (h % m) m = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
  have hlt := Nat.mod_lt h hm
  obtain ⟨L, hL, hhL | hhL⟩ := hcov (h % m) hlt hc'
  · exact n77_f_wb_of_chk hm (List.all_eq_true.1 hcs L hL) hcop hhL hζd
      hy0 hy hZ
  · -- `ζ` is the conjugate of `ζ' = e^{2πi(m − h%m)/m}`
    set h' := m - h % m with hh'
    have hcop' : h'.Coprime m := by
      rw [hh']; exact (Nat.coprime_self_sub_left hlt.le).2 hc'
    have hζ' : starRingEnd ℂ ζ = cexp (2 * Real.pi * I * (h' / m)) := by
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have e1 : cexp (2 * Real.pi * I * (h / m)) =
          cexp (2 * Real.pi * I * ((h % m : ℕ) / m)) := by
        have ea : 2 * Real.pi * I * (h / m) =
            2 * Real.pi * I * ((h % m : ℕ) / m) + (h / m : ℕ) * (2 * Real.pi * I) := by
          have : (h : ℂ) = (h % m : ℕ) + m * (h / m : ℕ) := by
            exact_mod_cast (Nat.mod_add_div h m).symm
          rw [this]; field_simp
        rw [ea, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      rw [hζd, e1, ← Complex.exp_conj]
      have ec : starRingEnd ℂ (2 * Real.pi * I * ((h % m : ℕ) / m)) =
          2 * Real.pi * I * (h' / m) - 2 * Real.pi * I := by
        simp only [map_mul, map_div₀, map_natCast, Complex.conj_ofReal, Complex.conj_I,
          map_ofNat]
        rw [hh', Nat.cast_sub hlt.le]; field_simp; ring
      rw [ec, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hZ' : n77_f_isZ m h' j = false := by
      rw [hh', n77_f_isZ_sub j hlt.le]
      unfold n77_f_isZ at hZ ⊢
      by_cases hm5 : m % 5 = 0
      · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm5)]; exact hZ
      · simp [hm5]
    have := n77_f_wb_of_chk hm (List.all_eq_true.1 hcs L hL) hcop'
      (by rwa [Nat.mod_eq_of_lt (Nat.sub_lt hm (by
        rcases Nat.eq_zero_or_pos (h % m) with e | e
        · rw [e, Nat.coprime_zero_left] at hc'; omega
        · exact e))]) hζ' hy0 hy hZ'
    rwa [n77_f_Wc_conj] at this

end MockTheta.N77
