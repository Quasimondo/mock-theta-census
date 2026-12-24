module

public import MockTheta.N76CCor109
import Mathlib.Tactic

/-!
# v246 Corollary 109: kernel certificates for odd `371 ≤ m ≤ 419`

For each odd `m` in the range a prime `p ≡ 1 (mod m)` and `q` of order `m` mod `p` (the smallest
such `p` that certifies, found by a Python search) with `n76_c109_chk m p q = true`, checked by
`decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N76

theorem n76_c109_k371 : n76_c109_chk 371 743 4 = true := by decide +kernel
theorem n76_c109_k373 : n76_c109_chk 373 1493 16 = true := by decide +kernel
theorem n76_c109_k375 : n76_c109_chk 375 751 4 = true := by decide +kernel
theorem n76_c109_k377 : n76_c109_chk 377 5279 547 = true := by decide +kernel
theorem n76_c109_k379 : n76_c109_chk 379 4549 4096 = true := by decide +kernel
theorem n76_c109_k381 : n76_c109_chk 381 2287 1012 = true := by decide +kernel
theorem n76_c109_k383 : n76_c109_chk 383 4597 4096 = true := by decide +kernel
theorem n76_c109_k385 : n76_c109_chk 385 2311 64 = true := by decide +kernel
theorem n76_c109_k387 : n76_c109_chk 387 1549 16 = true := by decide +kernel
theorem n76_c109_k389 : n76_c109_chk 389 9337 7964 = true := by decide +kernel
theorem n76_c109_k391 : n76_c109_chk 391 2347 64 = true := by decide +kernel
theorem n76_c109_k393 : n76_c109_chk 393 787 4 = true := by decide +kernel
theorem n76_c109_k395 : n76_c109_chk 395 2371 64 = true := by decide +kernel
theorem n76_c109_k397 : n76_c109_chk 397 2383 64 = true := by decide +kernel
theorem n76_c109_k399 : n76_c109_chk 399 1597 804 = true := by decide +kernel
theorem n76_c109_k401 : n76_c109_chk 401 3209 256 = true := by decide +kernel
theorem n76_c109_k403 : n76_c109_chk 403 1613 81 = true := by decide +kernel
theorem n76_c109_k405 : n76_c109_chk 405 811 9 = true := by decide +kernel
theorem n76_c109_k407 : n76_c109_chk 407 3257 256 = true := by decide +kernel
theorem n76_c109_k409 : n76_c109_chk 409 1637 16 = true := by decide +kernel
theorem n76_c109_k411 : n76_c109_chk 411 823 4 = true := by decide +kernel
theorem n76_c109_k413 : n76_c109_chk 413 827 4 = true := by decide +kernel
theorem n76_c109_k415 : n76_c109_chk 415 11621 1977 = true := by decide +kernel
theorem n76_c109_k417 : n76_c109_chk 417 1669 16 = true := by decide +kernel
theorem n76_c109_k419 : n76_c109_chk 419 839 4 = true := by decide +kernel

/-- Certificates for every odd `371 ≤ m ≤ 419`. -/
theorem n76_c109_rc : ∀ m : ℕ, Odd m → 371 ≤ m → m ≤ 419 →
    ∃ p q : ℕ, p.Prime ∧ n76_c109_chk m p q = true := by
  intro m hodd h1 h2
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 185 ≤ k := by omega
  have hk2 : k ≤ 209 := by omega
  interval_cases k
  · exact ⟨743, 4, by norm_num, n76_c109_k371⟩
  · exact ⟨1493, 16, by norm_num, n76_c109_k373⟩
  · exact ⟨751, 4, by norm_num, n76_c109_k375⟩
  · exact ⟨5279, 547, by norm_num, n76_c109_k377⟩
  · exact ⟨4549, 4096, by norm_num, n76_c109_k379⟩
  · exact ⟨2287, 1012, by norm_num, n76_c109_k381⟩
  · exact ⟨4597, 4096, by norm_num, n76_c109_k383⟩
  · exact ⟨2311, 64, by norm_num, n76_c109_k385⟩
  · exact ⟨1549, 16, by norm_num, n76_c109_k387⟩
  · exact ⟨9337, 7964, by norm_num, n76_c109_k389⟩
  · exact ⟨2347, 64, by norm_num, n76_c109_k391⟩
  · exact ⟨787, 4, by norm_num, n76_c109_k393⟩
  · exact ⟨2371, 64, by norm_num, n76_c109_k395⟩
  · exact ⟨2383, 64, by norm_num, n76_c109_k397⟩
  · exact ⟨1597, 804, by norm_num, n76_c109_k399⟩
  · exact ⟨3209, 256, by norm_num, n76_c109_k401⟩
  · exact ⟨1613, 81, by norm_num, n76_c109_k403⟩
  · exact ⟨811, 9, by norm_num, n76_c109_k405⟩
  · exact ⟨3257, 256, by norm_num, n76_c109_k407⟩
  · exact ⟨1637, 16, by norm_num, n76_c109_k409⟩
  · exact ⟨823, 4, by norm_num, n76_c109_k411⟩
  · exact ⟨827, 4, by norm_num, n76_c109_k413⟩
  · exact ⟨11621, 1977, by norm_num, n76_c109_k415⟩
  · exact ⟨1669, 16, by norm_num, n76_c109_k417⟩
  · exact ⟨839, 4, by norm_num, n76_c109_k419⟩

end MockTheta.N76
