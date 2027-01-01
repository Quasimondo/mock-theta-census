module

public import MockTheta.N76CCor109
import Mathlib.Tactic

/-!
# v246 Corollary 109: kernel certificates for odd `461 ≤ m ≤ 501`

For each odd `m` in the range a prime `p ≡ 1 (mod m)` and `q` of order `m` mod `p` (the smallest
such `p` that certifies, found by a Python search) with `n76_c109_chk m p q = true`, checked by
`decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N76

theorem n76_c109_k461 : n76_c109_chk 461 2767 64 = true := by decide +kernel
theorem n76_c109_k463 : n76_c109_chk 463 5557 4096 = true := by decide +kernel
theorem n76_c109_k465 : n76_c109_chk 465 1861 16 = true := by decide +kernel
theorem n76_c109_k467 : n76_c109_chk 467 2803 64 = true := by decide +kernel
theorem n76_c109_k469 : n76_c109_chk 469 1877 16 = true := by decide +kernel
theorem n76_c109_k471 : n76_c109_chk 471 3769 256 = true := by decide +kernel
theorem n76_c109_k473 : n76_c109_chk 473 947 4 = true := by decide +kernel
theorem n76_c109_k475 : n76_c109_chk 475 1901 16 = true := by decide +kernel
theorem n76_c109_k477 : n76_c109_chk 477 6679 805 = true := by decide +kernel
theorem n76_c109_k479 : n76_c109_chk 479 3833 256 = true := by decide +kernel
theorem n76_c109_k481 : n76_c109_chk 481 2887 64 = true := by decide +kernel
theorem n76_c109_k483 : n76_c109_chk 483 967 4 = true := by decide +kernel
theorem n76_c109_k485 : n76_c109_chk 485 971 9 = true := by decide +kernel
theorem n76_c109_k487 : n76_c109_chk 487 1949 16 = true := by decide +kernel
theorem n76_c109_k489 : n76_c109_chk 489 5869 4096 = true := by decide +kernel
theorem n76_c109_k491 : n76_c109_chk 491 983 4 = true := by decide +kernel
theorem n76_c109_k493 : n76_c109_chk 493 1973 16 = true := by decide +kernel
theorem n76_c109_k495 : n76_c109_chk 495 991 4 = true := by decide +kernel
theorem n76_c109_k497 : n76_c109_chk 497 6959 2136 = true := by decide +kernel
theorem n76_c109_k499 : n76_c109_chk 499 1997 16 = true := by decide +kernel
theorem n76_c109_k501 : n76_c109_chk 501 5011 1024 = true := by decide +kernel

/-- Certificates for every odd `461 ≤ m ≤ 501`. -/
theorem n76_c109_re : ∀ m : ℕ, Odd m → 461 ≤ m → m ≤ 501 →
    ∃ p q : ℕ, p.Prime ∧ n76_c109_chk m p q = true := by
  intro m hodd h1 h2
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 230 ≤ k := by omega
  have hk2 : k ≤ 250 := by omega
  interval_cases k
  · exact ⟨2767, 64, by norm_num, n76_c109_k461⟩
  · exact ⟨5557, 4096, by norm_num, n76_c109_k463⟩
  · exact ⟨1861, 16, by norm_num, n76_c109_k465⟩
  · exact ⟨2803, 64, by norm_num, n76_c109_k467⟩
  · exact ⟨1877, 16, by norm_num, n76_c109_k469⟩
  · exact ⟨3769, 256, by norm_num, n76_c109_k471⟩
  · exact ⟨947, 4, by norm_num, n76_c109_k473⟩
  · exact ⟨1901, 16, by norm_num, n76_c109_k475⟩
  · exact ⟨6679, 805, by norm_num, n76_c109_k477⟩
  · exact ⟨3833, 256, by norm_num, n76_c109_k479⟩
  · exact ⟨2887, 64, by norm_num, n76_c109_k481⟩
  · exact ⟨967, 4, by norm_num, n76_c109_k483⟩
  · exact ⟨971, 9, by norm_num, n76_c109_k485⟩
  · exact ⟨1949, 16, by norm_num, n76_c109_k487⟩
  · exact ⟨5869, 4096, by norm_num, n76_c109_k489⟩
  · exact ⟨983, 4, by norm_num, n76_c109_k491⟩
  · exact ⟨1973, 16, by norm_num, n76_c109_k493⟩
  · exact ⟨991, 4, by norm_num, n76_c109_k495⟩
  · exact ⟨6959, 2136, by norm_num, n76_c109_k497⟩
  · exact ⟨1997, 16, by norm_num, n76_c109_k499⟩
  · exact ⟨5011, 1024, by norm_num, n76_c109_k501⟩

end MockTheta.N76
