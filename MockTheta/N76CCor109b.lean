module

public import MockTheta.N76CCor109
import Mathlib.Tactic

/-!
# v246 Corollary 109: kernel certificates for odd `297 ≤ m ≤ 369`

For each odd `m` in the range a prime `p ≡ 1 (mod m)` and `q` of order `m` mod `p` (the smallest
such `p` that certifies, found by a Python search) with `n76_c109_chk m p q = true`, checked by
`decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N76

theorem n76_c109_k297 : n76_c109_chk 297 1783 64 = true := by decide +kernel
theorem n76_c109_k299 : n76_c109_chk 299 599 4 = true := by decide +kernel
theorem n76_c109_k301 : n76_c109_chk 301 3011 1024 = true := by decide +kernel
theorem n76_c109_k303 : n76_c109_chk 303 607 4 = true := by decide +kernel
theorem n76_c109_k305 : n76_c109_chk 305 1831 64 = true := by decide +kernel
theorem n76_c109_k307 : n76_c109_chk 307 1229 16 = true := by decide +kernel
theorem n76_c109_k309 : n76_c109_chk 309 619 4 = true := by decide +kernel
theorem n76_c109_k311 : n76_c109_chk 311 1867 64 = true := by decide +kernel
theorem n76_c109_k313 : n76_c109_chk 313 1879 64 = true := by decide +kernel
theorem n76_c109_k315 : n76_c109_chk 315 631 9 = true := by decide +kernel
theorem n76_c109_k317 : n76_c109_chk 317 8243 2601 = true := by decide +kernel
theorem n76_c109_k319 : n76_c109_chk 319 1277 16 = true := by decide +kernel
theorem n76_c109_k321 : n76_c109_chk 321 643 49 = true := by decide +kernel
theorem n76_c109_k323 : n76_c109_chk 323 647 4 = true := by decide +kernel
theorem n76_c109_k325 : n76_c109_chk 325 1301 16 = true := by decide +kernel
theorem n76_c109_k327 : n76_c109_chk 327 2617 256 = true := by decide +kernel
theorem n76_c109_k329 : n76_c109_chk 329 659 4 = true := by decide +kernel
theorem n76_c109_k331 : n76_c109_chk 331 1987 64 = true := by decide +kernel
theorem n76_c109_k333 : n76_c109_chk 333 1999 729 = true := by decide +kernel
theorem n76_c109_k335 : n76_c109_chk 335 2011 729 = true := by decide +kernel
theorem n76_c109_k337 : n76_c109_chk 337 3371 1024 = true := by decide +kernel
theorem n76_c109_k339 : n76_c109_chk 339 2713 256 = true := by decide +kernel
theorem n76_c109_k341 : n76_c109_chk 341 683 25 = true := by decide +kernel
theorem n76_c109_k343 : n76_c109_chk 343 1373 16 = true := by decide +kernel
theorem n76_c109_k345 : n76_c109_chk 345 691 9 = true := by decide +kernel
theorem n76_c109_k347 : n76_c109_chk 347 2083 64 = true := by decide +kernel
theorem n76_c109_k349 : n76_c109_chk 349 3491 1024 = true := by decide +kernel
theorem n76_c109_k351 : n76_c109_chk 351 3511 1024 = true := by decide +kernel
theorem n76_c109_k353 : n76_c109_chk 353 4943 1555 = true := by decide +kernel
theorem n76_c109_k355 : n76_c109_chk 355 2131 64 = true := by decide +kernel
theorem n76_c109_k357 : n76_c109_chk 357 1429 81 = true := by decide +kernel
theorem n76_c109_k359 : n76_c109_chk 359 719 4 = true := by decide +kernel
theorem n76_c109_k361 : n76_c109_chk 361 10831 10639 = true := by decide +kernel
theorem n76_c109_k363 : n76_c109_chk 363 727 25 = true := by decide +kernel
theorem n76_c109_k365 : n76_c109_chk 365 6571 900 = true := by decide +kernel
theorem n76_c109_k367 : n76_c109_chk 367 2203 64 = true := by decide +kernel
theorem n76_c109_k369 : n76_c109_chk 369 739 9 = true := by decide +kernel

/-- Certificates for every odd `297 ≤ m ≤ 369`. -/
theorem n76_c109_rb : ∀ m : ℕ, Odd m → 297 ≤ m → m ≤ 369 →
    ∃ p q : ℕ, p.Prime ∧ n76_c109_chk m p q = true := by
  intro m hodd h1 h2
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 148 ≤ k := by omega
  have hk2 : k ≤ 184 := by omega
  interval_cases k
  · exact ⟨1783, 64, by norm_num, n76_c109_k297⟩
  · exact ⟨599, 4, by norm_num, n76_c109_k299⟩
  · exact ⟨3011, 1024, by norm_num, n76_c109_k301⟩
  · exact ⟨607, 4, by norm_num, n76_c109_k303⟩
  · exact ⟨1831, 64, by norm_num, n76_c109_k305⟩
  · exact ⟨1229, 16, by norm_num, n76_c109_k307⟩
  · exact ⟨619, 4, by norm_num, n76_c109_k309⟩
  · exact ⟨1867, 64, by norm_num, n76_c109_k311⟩
  · exact ⟨1879, 64, by norm_num, n76_c109_k313⟩
  · exact ⟨631, 9, by norm_num, n76_c109_k315⟩
  · exact ⟨8243, 2601, by norm_num, n76_c109_k317⟩
  · exact ⟨1277, 16, by norm_num, n76_c109_k319⟩
  · exact ⟨643, 49, by norm_num, n76_c109_k321⟩
  · exact ⟨647, 4, by norm_num, n76_c109_k323⟩
  · exact ⟨1301, 16, by norm_num, n76_c109_k325⟩
  · exact ⟨2617, 256, by norm_num, n76_c109_k327⟩
  · exact ⟨659, 4, by norm_num, n76_c109_k329⟩
  · exact ⟨1987, 64, by norm_num, n76_c109_k331⟩
  · exact ⟨1999, 729, by norm_num, n76_c109_k333⟩
  · exact ⟨2011, 729, by norm_num, n76_c109_k335⟩
  · exact ⟨3371, 1024, by norm_num, n76_c109_k337⟩
  · exact ⟨2713, 256, by norm_num, n76_c109_k339⟩
  · exact ⟨683, 25, by norm_num, n76_c109_k341⟩
  · exact ⟨1373, 16, by norm_num, n76_c109_k343⟩
  · exact ⟨691, 9, by norm_num, n76_c109_k345⟩
  · exact ⟨2083, 64, by norm_num, n76_c109_k347⟩
  · exact ⟨3491, 1024, by norm_num, n76_c109_k349⟩
  · exact ⟨3511, 1024, by norm_num, n76_c109_k351⟩
  · exact ⟨4943, 1555, by norm_num, n76_c109_k353⟩
  · exact ⟨2131, 64, by norm_num, n76_c109_k355⟩
  · exact ⟨1429, 81, by norm_num, n76_c109_k357⟩
  · exact ⟨719, 4, by norm_num, n76_c109_k359⟩
  · exact ⟨10831, 10639, by norm_num, n76_c109_k361⟩
  · exact ⟨727, 25, by norm_num, n76_c109_k363⟩
  · exact ⟨6571, 900, by norm_num, n76_c109_k365⟩
  · exact ⟨2203, 64, by norm_num, n76_c109_k367⟩
  · exact ⟨739, 9, by norm_num, n76_c109_k369⟩

end MockTheta.N76
