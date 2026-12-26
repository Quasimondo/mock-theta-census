module

public import MockTheta.N77SBoxes362

/-!
# Certificates for v267 Lemma P362, boxes 64–64 of the table (`decide +kernel`)
-/

@[expose] public section

namespace MockTheta.N77

/-- The sub-boxes for the box `[94/100, 95/100]`. -/
def n77_ss_L362_64 : List n77_ss_Cfg := [
    ⟨17339939429286978519, 17386056289471252398, 4500, 23485, 6042, 0, 0, 0, -24859, -83, 4096, [0,
      1024, 3072, 4096], [0, 1024, 3072, 4096], 4096, [0, 512, 1536, 3584, 4096], 4096, [0, 512,
      1536, 3584, 4096], 4096, [0, 4096]⟩,
    ⟨17386056289471252398, 17432173149655526277, 4500, 23725, 5794, 0, 0, 0, -25085, -299, 4096,
      [0, 1024, 3072, 4096], [0, 1024, 3072, 4096], 4096, [0, 512, 1536, 3584, 4096], 4096, [0,
      512, 1536, 3584, 4096], 4096, [0, 4096]⟩,
    ⟨17432173149655526277, 17478290009839800156, 4500, 23965, 5546, 0, 0, 0, -25312, -514, 4096,
      [0, 1024, 3072, 4096], [0, 1024, 3072, 4096], 4096, [0, 512, 1536, 3584, 4096], 4096, [0,
      512, 1536, 3584, 4096], 4096, [0, 4096]⟩,
    ⟨17478290009839800156, 17524406870024074036, 4500, 24205, 5298, 0, 0, 0, -25538, -729, 4096,
      [0, 1024, 3072, 4096], [0, 1024, 3072, 4096], 4096, [0, 512, 1536, 3584, 4096], 4096, [0,
      512, 1536, 3584, 4096], 4096, [0, 4096]⟩]

theorem n77_ss_c362_64_0 :
    n77_ss_box362 (n77_ss_tabk 64) (n77_ss_L362_64.getD 0 n77_ss_cfg0) = true := by
  decide +kernel

theorem n77_ss_c362_64_1 :
    n77_ss_box362 (n77_ss_tabk 64) (n77_ss_L362_64.getD 1 n77_ss_cfg0) = true := by
  decide +kernel

theorem n77_ss_c362_64_2 :
    n77_ss_box362 (n77_ss_tabk 64) (n77_ss_L362_64.getD 2 n77_ss_cfg0) = true := by
  decide +kernel

theorem n77_ss_c362_64_3 :
    n77_ss_box362 (n77_ss_tabk 64) (n77_ss_L362_64.getD 3 n77_ss_cfg0) = true := by
  decide +kernel

theorem n77_ss_c362_64 : n77_ss_tboxL 100 (n77_ss_tabk 64) n77_ss_L362_64 = true ∧
    ∀ c ∈ n77_ss_L362_64, n77_ss_box362 (n77_ss_tabk 64) c = true :=
  ⟨by decide +kernel, n77_ss_all_of_idx fun i hi ↦ by
    have hl : n77_ss_L362_64.length = 4 := rfl
    rw [hl] at hi
    interval_cases i
    exacts [n77_ss_c362_64_0, n77_ss_c362_64_1, n77_ss_c362_64_2, n77_ss_c362_64_3]⟩

end MockTheta.N77
