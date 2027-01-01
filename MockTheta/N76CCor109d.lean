module

public import MockTheta.N76CCor109
import Mathlib.Tactic

/-!
# v246 Corollary 109: kernel certificates for odd `421 ≤ m ≤ 459`

For each odd `m` in the range a prime `p ≡ 1 (mod m)` and `q` of order `m` mod `p` (the smallest
such `p` that certifies, found by a Python search) with `n76_c109_chk m p q = true`, checked by
`decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N76

theorem n76_c109_k421 : n76_c109_chk 421 4211 1024 = true := by decide +kernel
theorem n76_c109_k423 : n76_c109_chk 423 1693 16 = true := by decide +kernel
theorem n76_c109_k425 : n76_c109_chk 425 2551 64 = true := by decide +kernel
theorem n76_c109_k427 : n76_c109_chk 427 1709 81 = true := by decide +kernel
theorem n76_c109_k429 : n76_c109_chk 429 859 4 = true := by decide +kernel
theorem n76_c109_k431 : n76_c109_chk 431 863 4 = true := by decide +kernel
theorem n76_c109_k433 : n76_c109_chk 433 1733 16 = true := by decide +kernel
theorem n76_c109_k435 : n76_c109_chk 435 1741 16 = true := by decide +kernel
theorem n76_c109_k437 : n76_c109_chk 437 7867 2533 = true := by decide +kernel
theorem n76_c109_k439 : n76_c109_chk 439 4391 1024 = true := by decide +kernel
theorem n76_c109_k441 : n76_c109_chk 441 883 4 = true := by decide +kernel
theorem n76_c109_k443 : n76_c109_chk 443 887 4 = true := by decide +kernel
theorem n76_c109_k445 : n76_c109_chk 445 2671 64 = true := by decide +kernel
theorem n76_c109_k447 : n76_c109_chk 447 1789 81 = true := by decide +kernel
theorem n76_c109_k449 : n76_c109_chk 449 3593 256 = true := by decide +kernel
theorem n76_c109_k451 : n76_c109_chk 451 2707 64 = true := by decide +kernel
theorem n76_c109_k453 : n76_c109_chk 453 907 4 = true := by decide +kernel
theorem n76_c109_k455 : n76_c109_chk 455 911 9 = true := by decide +kernel
theorem n76_c109_k457 : n76_c109_chk 457 13711 5992 = true := by decide +kernel
theorem n76_c109_k459 : n76_c109_chk 459 919 25 = true := by decide +kernel

/-- Certificates for every odd `421 ≤ m ≤ 459`. -/
theorem n76_c109_rd : ∀ m : ℕ, Odd m → 421 ≤ m → m ≤ 459 →
    ∃ p q : ℕ, p.Prime ∧ n76_c109_chk m p q = true := by
  intro m hodd h1 h2
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 210 ≤ k := by omega
  have hk2 : k ≤ 229 := by omega
  interval_cases k
  · exact ⟨4211, 1024, by norm_num, n76_c109_k421⟩
  · exact ⟨1693, 16, by norm_num, n76_c109_k423⟩
  · exact ⟨2551, 64, by norm_num, n76_c109_k425⟩
  · exact ⟨1709, 81, by norm_num, n76_c109_k427⟩
  · exact ⟨859, 4, by norm_num, n76_c109_k429⟩
  · exact ⟨863, 4, by norm_num, n76_c109_k431⟩
  · exact ⟨1733, 16, by norm_num, n76_c109_k433⟩
  · exact ⟨1741, 16, by norm_num, n76_c109_k435⟩
  · exact ⟨7867, 2533, by norm_num, n76_c109_k437⟩
  · exact ⟨4391, 1024, by norm_num, n76_c109_k439⟩
  · exact ⟨883, 4, by norm_num, n76_c109_k441⟩
  · exact ⟨887, 4, by norm_num, n76_c109_k443⟩
  · exact ⟨2671, 64, by norm_num, n76_c109_k445⟩
  · exact ⟨1789, 81, by norm_num, n76_c109_k447⟩
  · exact ⟨3593, 256, by norm_num, n76_c109_k449⟩
  · exact ⟨2707, 64, by norm_num, n76_c109_k451⟩
  · exact ⟨907, 4, by norm_num, n76_c109_k453⟩
  · exact ⟨911, 9, by norm_num, n76_c109_k455⟩
  · exact ⟨13711, 5992, by norm_num, n76_c109_k457⟩
  · exact ⟨919, 25, by norm_num, n76_c109_k459⟩

end MockTheta.N76
