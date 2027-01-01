module

public import MockTheta.N76CCor109
import Mathlib.Tactic

/-!
# v246 Corollary 109: kernel certificates for odd `5 ≤ m ≤ 295`

For each odd `m` in the range a prime `p ≡ 1 (mod m)` and `q` of order `m` mod `p` (the smallest
such `p` that certifies, found by a Python search) with `n76_c109_chk m p q = true`, checked by
`decide +kernel`.
-/

@[expose] public section

namespace MockTheta.N76

theorem n76_c109_k5 : n76_c109_chk 5 11 4 = true := by decide +kernel
theorem n76_c109_k7 : n76_c109_chk 7 29 16 = true := by decide +kernel
theorem n76_c109_k9 : n76_c109_chk 9 19 4 = true := by decide +kernel
theorem n76_c109_k11 : n76_c109_chk 11 23 4 = true := by decide +kernel
theorem n76_c109_k13 : n76_c109_chk 13 53 16 = true := by decide +kernel
theorem n76_c109_k15 : n76_c109_chk 15 31 9 = true := by decide +kernel
theorem n76_c109_k17 : n76_c109_chk 17 103 64 = true := by decide +kernel
theorem n76_c109_k19 : n76_c109_chk 19 191 69 = true := by decide +kernel
theorem n76_c109_k21 : n76_c109_chk 21 43 9 = true := by decide +kernel
theorem n76_c109_k23 : n76_c109_chk 23 47 4 = true := by decide +kernel
theorem n76_c109_k25 : n76_c109_chk 25 101 16 = true := by decide +kernel
theorem n76_c109_k27 : n76_c109_chk 27 109 81 = true := by decide +kernel
theorem n76_c109_k29 : n76_c109_chk 29 233 23 = true := by decide +kernel
theorem n76_c109_k31 : n76_c109_chk 31 311 91 = true := by decide +kernel
theorem n76_c109_k33 : n76_c109_chk 33 67 4 = true := by decide +kernel
theorem n76_c109_k35 : n76_c109_chk 35 71 4 = true := by decide +kernel
theorem n76_c109_k37 : n76_c109_chk 37 149 16 = true := by decide +kernel
theorem n76_c109_k39 : n76_c109_chk 39 79 4 = true := by decide +kernel
theorem n76_c109_k41 : n76_c109_chk 41 83 4 = true := by decide +kernel
theorem n76_c109_k43 : n76_c109_chk 43 173 16 = true := by decide +kernel
theorem n76_c109_k45 : n76_c109_chk 45 181 16 = true := by decide +kernel
theorem n76_c109_k47 : n76_c109_chk 47 283 64 = true := by decide +kernel
theorem n76_c109_k49 : n76_c109_chk 49 197 16 = true := by decide +kernel
theorem n76_c109_k51 : n76_c109_chk 51 103 4 = true := by decide +kernel
theorem n76_c109_k53 : n76_c109_chk 53 107 4 = true := by decide +kernel
theorem n76_c109_k55 : n76_c109_chk 55 331 67 = true := by decide +kernel
theorem n76_c109_k57 : n76_c109_chk 57 229 81 = true := by decide +kernel
theorem n76_c109_k59 : n76_c109_chk 59 709 551 = true := by decide +kernel
theorem n76_c109_k61 : n76_c109_chk 61 367 64 = true := by decide +kernel
theorem n76_c109_k63 : n76_c109_chk 63 127 9 = true := by decide +kernel
theorem n76_c109_k65 : n76_c109_chk 65 131 4 = true := by decide +kernel
theorem n76_c109_k67 : n76_c109_chk 67 269 16 = true := by decide +kernel
theorem n76_c109_k69 : n76_c109_chk 69 139 4 = true := by decide +kernel
theorem n76_c109_k71 : n76_c109_chk 71 569 256 = true := by decide +kernel
theorem n76_c109_k73 : n76_c109_chk 73 293 16 = true := by decide +kernel
theorem n76_c109_k75 : n76_c109_chk 75 151 25 = true := by decide +kernel
theorem n76_c109_k77 : n76_c109_chk 77 463 64 = true := by decide +kernel
theorem n76_c109_k79 : n76_c109_chk 79 317 16 = true := by decide +kernel
theorem n76_c109_k81 : n76_c109_chk 81 163 4 = true := by decide +kernel
theorem n76_c109_k83 : n76_c109_chk 83 167 4 = true := by decide +kernel
theorem n76_c109_k85 : n76_c109_chk 85 1021 12 = true := by decide +kernel
theorem n76_c109_k87 : n76_c109_chk 87 349 16 = true := by decide +kernel
theorem n76_c109_k89 : n76_c109_chk 89 179 4 = true := by decide +kernel
theorem n76_c109_k91 : n76_c109_chk 91 547 64 = true := by decide +kernel
theorem n76_c109_k93 : n76_c109_chk 93 373 16 = true := by decide +kernel
theorem n76_c109_k95 : n76_c109_chk 95 191 4 = true := by decide +kernel
theorem n76_c109_k97 : n76_c109_chk 97 389 16 = true := by decide +kernel
theorem n76_c109_k99 : n76_c109_chk 99 199 4 = true := by decide +kernel
theorem n76_c109_k101 : n76_c109_chk 101 607 64 = true := by decide +kernel
theorem n76_c109_k103 : n76_c109_chk 103 619 64 = true := by decide +kernel
theorem n76_c109_k105 : n76_c109_chk 105 211 4 = true := by decide +kernel
theorem n76_c109_k107 : n76_c109_chk 107 643 64 = true := by decide +kernel
theorem n76_c109_k109 : n76_c109_chk 109 1091 1024 = true := by decide +kernel
theorem n76_c109_k111 : n76_c109_chk 111 223 9 = true := by decide +kernel
theorem n76_c109_k113 : n76_c109_chk 113 227 4 = true := by decide +kernel
theorem n76_c109_k115 : n76_c109_chk 115 461 16 = true := by decide +kernel
theorem n76_c109_k117 : n76_c109_chk 117 937 256 = true := by decide +kernel
theorem n76_c109_k119 : n76_c109_chk 119 239 4 = true := by decide +kernel
theorem n76_c109_k121 : n76_c109_chk 121 727 64 = true := by decide +kernel
theorem n76_c109_k123 : n76_c109_chk 123 739 729 = true := by decide +kernel
theorem n76_c109_k125 : n76_c109_chk 125 251 9 = true := by decide +kernel
theorem n76_c109_k127 : n76_c109_chk 127 509 16 = true := by decide +kernel
theorem n76_c109_k129 : n76_c109_chk 129 1033 256 = true := by decide +kernel
theorem n76_c109_k131 : n76_c109_chk 131 263 4 = true := by decide +kernel
theorem n76_c109_k133 : n76_c109_chk 133 1597 902 = true := by decide +kernel
theorem n76_c109_k135 : n76_c109_chk 135 271 4 = true := by decide +kernel
theorem n76_c109_k137 : n76_c109_chk 137 823 64 = true := by decide +kernel
theorem n76_c109_k139 : n76_c109_chk 139 557 16 = true := by decide +kernel
theorem n76_c109_k141 : n76_c109_chk 141 283 9 = true := by decide +kernel
theorem n76_c109_k143 : n76_c109_chk 143 859 64 = true := by decide +kernel
theorem n76_c109_k145 : n76_c109_chk 145 1451 1024 = true := by decide +kernel
theorem n76_c109_k147 : n76_c109_chk 147 883 64 = true := by decide +kernel
theorem n76_c109_k149 : n76_c109_chk 149 1193 256 = true := by decide +kernel
theorem n76_c109_k151 : n76_c109_chk 151 907 64 = true := by decide +kernel
theorem n76_c109_k153 : n76_c109_chk 153 307 25 = true := by decide +kernel
theorem n76_c109_k155 : n76_c109_chk 155 311 4 = true := by decide +kernel
theorem n76_c109_k157 : n76_c109_chk 157 1571 1024 = true := by decide +kernel
theorem n76_c109_k159 : n76_c109_chk 159 3181 2025 = true := by decide +kernel
theorem n76_c109_k161 : n76_c109_chk 161 967 64 = true := by decide +kernel
theorem n76_c109_k163 : n76_c109_chk 163 653 16 = true := by decide +kernel
theorem n76_c109_k165 : n76_c109_chk 165 331 9 = true := by decide +kernel
theorem n76_c109_k167 : n76_c109_chk 167 2339 11 = true := by decide +kernel
theorem n76_c109_k169 : n76_c109_chk 169 677 16 = true := by decide +kernel
theorem n76_c109_k171 : n76_c109_chk 171 2053 2043 = true := by decide +kernel
theorem n76_c109_k173 : n76_c109_chk 173 347 4 = true := by decide +kernel
theorem n76_c109_k175 : n76_c109_chk 175 701 16 = true := by decide +kernel
theorem n76_c109_k177 : n76_c109_chk 177 709 16 = true := by decide +kernel
theorem n76_c109_k179 : n76_c109_chk 179 359 4 = true := by decide +kernel
theorem n76_c109_k181 : n76_c109_chk 181 1087 64 = true := by decide +kernel
theorem n76_c109_k183 : n76_c109_chk 183 367 4 = true := by decide +kernel
theorem n76_c109_k185 : n76_c109_chk 185 1481 256 = true := by decide +kernel
theorem n76_c109_k187 : n76_c109_chk 187 1123 64 = true := by decide +kernel
theorem n76_c109_k189 : n76_c109_chk 189 379 4 = true := by decide +kernel
theorem n76_c109_k191 : n76_c109_chk 191 383 4 = true := by decide +kernel
theorem n76_c109_k193 : n76_c109_chk 193 773 16 = true := by decide +kernel
theorem n76_c109_k195 : n76_c109_chk 195 1171 64 = true := by decide +kernel
theorem n76_c109_k197 : n76_c109_chk 197 3547 3213 = true := by decide +kernel
theorem n76_c109_k199 : n76_c109_chk 199 797 16 = true := by decide +kernel
theorem n76_c109_k201 : n76_c109_chk 201 1609 256 = true := by decide +kernel
theorem n76_c109_k203 : n76_c109_chk 203 2437 1659 = true := by decide +kernel
theorem n76_c109_k205 : n76_c109_chk 205 821 16 = true := by decide +kernel
theorem n76_c109_k207 : n76_c109_chk 207 829 16 = true := by decide +kernel
theorem n76_c109_k209 : n76_c109_chk 209 419 4 = true := by decide +kernel
theorem n76_c109_k211 : n76_c109_chk 211 2111 1024 = true := by decide +kernel
theorem n76_c109_k213 : n76_c109_chk 213 853 16 = true := by decide +kernel
theorem n76_c109_k215 : n76_c109_chk 215 431 25 = true := by decide +kernel
theorem n76_c109_k217 : n76_c109_chk 217 1303 64 = true := by decide +kernel
theorem n76_c109_k219 : n76_c109_chk 219 439 25 = true := by decide +kernel
theorem n76_c109_k221 : n76_c109_chk 221 443 4 = true := by decide +kernel
theorem n76_c109_k223 : n76_c109_chk 223 2677 1419 = true := by decide +kernel
theorem n76_c109_k225 : n76_c109_chk 225 1801 1158 = true := by decide +kernel
theorem n76_c109_k227 : n76_c109_chk 227 5449 5194 = true := by decide +kernel
theorem n76_c109_k229 : n76_c109_chk 229 2749 1347 = true := by decide +kernel
theorem n76_c109_k231 : n76_c109_chk 231 463 4 = true := by decide +kernel
theorem n76_c109_k233 : n76_c109_chk 233 467 4 = true := by decide +kernel
theorem n76_c109_k235 : n76_c109_chk 235 941 16 = true := by decide +kernel
theorem n76_c109_k237 : n76_c109_chk 237 1423 729 = true := by decide +kernel
theorem n76_c109_k239 : n76_c109_chk 239 479 4 = true := by decide +kernel
theorem n76_c109_k241 : n76_c109_chk 241 1447 64 = true := by decide +kernel
theorem n76_c109_k243 : n76_c109_chk 243 487 4 = true := by decide +kernel
theorem n76_c109_k245 : n76_c109_chk 245 491 4 = true := by decide +kernel
theorem n76_c109_k247 : n76_c109_chk 247 1483 64 = true := by decide +kernel
theorem n76_c109_k249 : n76_c109_chk 249 499 25 = true := by decide +kernel
theorem n76_c109_k251 : n76_c109_chk 251 503 4 = true := by decide +kernel
theorem n76_c109_k253 : n76_c109_chk 253 1013 81 = true := by decide +kernel
theorem n76_c109_k255 : n76_c109_chk 255 1021 625 = true := by decide +kernel
theorem n76_c109_k257 : n76_c109_chk 257 1543 64 = true := by decide +kernel
theorem n76_c109_k259 : n76_c109_chk 259 2591 1024 = true := by decide +kernel
theorem n76_c109_k261 : n76_c109_chk 261 523 4 = true := by decide +kernel
theorem n76_c109_k263 : n76_c109_chk 263 1579 64 = true := by decide +kernel
theorem n76_c109_k265 : n76_c109_chk 265 1061 16 = true := by decide +kernel
theorem n76_c109_k267 : n76_c109_chk 267 1069 81 = true := by decide +kernel
theorem n76_c109_k269 : n76_c109_chk 269 2153 256 = true := by decide +kernel
theorem n76_c109_k271 : n76_c109_chk 271 1627 64 = true := by decide +kernel
theorem n76_c109_k273 : n76_c109_chk 273 547 4 = true := by decide +kernel
theorem n76_c109_k275 : n76_c109_chk 275 3301 3281 = true := by decide +kernel
theorem n76_c109_k277 : n76_c109_chk 277 1109 16 = true := by decide +kernel
theorem n76_c109_k279 : n76_c109_chk 279 1117 16 = true := by decide +kernel
theorem n76_c109_k281 : n76_c109_chk 281 563 4 = true := by decide +kernel
theorem n76_c109_k283 : n76_c109_chk 283 1699 64 = true := by decide +kernel
theorem n76_c109_k285 : n76_c109_chk 285 571 9 = true := by decide +kernel
theorem n76_c109_k287 : n76_c109_chk 287 1723 64 = true := by decide +kernel
theorem n76_c109_k289 : n76_c109_chk 289 3469 627 = true := by decide +kernel
theorem n76_c109_k291 : n76_c109_chk 291 1747 64 = true := by decide +kernel
theorem n76_c109_k293 : n76_c109_chk 293 587 4 = true := by decide +kernel
theorem n76_c109_k295 : n76_c109_chk 295 1181 625 = true := by decide +kernel

/-- Certificates for every odd `5 ≤ m ≤ 295`. -/
theorem n76_c109_ra : ∀ m : ℕ, Odd m → 5 ≤ m → m ≤ 295 →
    ∃ p q : ℕ, p.Prime ∧ n76_c109_chk m p q = true := by
  intro m hodd h1 h2
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 147 := by omega
  interval_cases k
  · exact ⟨11, 4, by norm_num, n76_c109_k5⟩
  · exact ⟨29, 16, by norm_num, n76_c109_k7⟩
  · exact ⟨19, 4, by norm_num, n76_c109_k9⟩
  · exact ⟨23, 4, by norm_num, n76_c109_k11⟩
  · exact ⟨53, 16, by norm_num, n76_c109_k13⟩
  · exact ⟨31, 9, by norm_num, n76_c109_k15⟩
  · exact ⟨103, 64, by norm_num, n76_c109_k17⟩
  · exact ⟨191, 69, by norm_num, n76_c109_k19⟩
  · exact ⟨43, 9, by norm_num, n76_c109_k21⟩
  · exact ⟨47, 4, by norm_num, n76_c109_k23⟩
  · exact ⟨101, 16, by norm_num, n76_c109_k25⟩
  · exact ⟨109, 81, by norm_num, n76_c109_k27⟩
  · exact ⟨233, 23, by norm_num, n76_c109_k29⟩
  · exact ⟨311, 91, by norm_num, n76_c109_k31⟩
  · exact ⟨67, 4, by norm_num, n76_c109_k33⟩
  · exact ⟨71, 4, by norm_num, n76_c109_k35⟩
  · exact ⟨149, 16, by norm_num, n76_c109_k37⟩
  · exact ⟨79, 4, by norm_num, n76_c109_k39⟩
  · exact ⟨83, 4, by norm_num, n76_c109_k41⟩
  · exact ⟨173, 16, by norm_num, n76_c109_k43⟩
  · exact ⟨181, 16, by norm_num, n76_c109_k45⟩
  · exact ⟨283, 64, by norm_num, n76_c109_k47⟩
  · exact ⟨197, 16, by norm_num, n76_c109_k49⟩
  · exact ⟨103, 4, by norm_num, n76_c109_k51⟩
  · exact ⟨107, 4, by norm_num, n76_c109_k53⟩
  · exact ⟨331, 67, by norm_num, n76_c109_k55⟩
  · exact ⟨229, 81, by norm_num, n76_c109_k57⟩
  · exact ⟨709, 551, by norm_num, n76_c109_k59⟩
  · exact ⟨367, 64, by norm_num, n76_c109_k61⟩
  · exact ⟨127, 9, by norm_num, n76_c109_k63⟩
  · exact ⟨131, 4, by norm_num, n76_c109_k65⟩
  · exact ⟨269, 16, by norm_num, n76_c109_k67⟩
  · exact ⟨139, 4, by norm_num, n76_c109_k69⟩
  · exact ⟨569, 256, by norm_num, n76_c109_k71⟩
  · exact ⟨293, 16, by norm_num, n76_c109_k73⟩
  · exact ⟨151, 25, by norm_num, n76_c109_k75⟩
  · exact ⟨463, 64, by norm_num, n76_c109_k77⟩
  · exact ⟨317, 16, by norm_num, n76_c109_k79⟩
  · exact ⟨163, 4, by norm_num, n76_c109_k81⟩
  · exact ⟨167, 4, by norm_num, n76_c109_k83⟩
  · exact ⟨1021, 12, by norm_num, n76_c109_k85⟩
  · exact ⟨349, 16, by norm_num, n76_c109_k87⟩
  · exact ⟨179, 4, by norm_num, n76_c109_k89⟩
  · exact ⟨547, 64, by norm_num, n76_c109_k91⟩
  · exact ⟨373, 16, by norm_num, n76_c109_k93⟩
  · exact ⟨191, 4, by norm_num, n76_c109_k95⟩
  · exact ⟨389, 16, by norm_num, n76_c109_k97⟩
  · exact ⟨199, 4, by norm_num, n76_c109_k99⟩
  · exact ⟨607, 64, by norm_num, n76_c109_k101⟩
  · exact ⟨619, 64, by norm_num, n76_c109_k103⟩
  · exact ⟨211, 4, by norm_num, n76_c109_k105⟩
  · exact ⟨643, 64, by norm_num, n76_c109_k107⟩
  · exact ⟨1091, 1024, by norm_num, n76_c109_k109⟩
  · exact ⟨223, 9, by norm_num, n76_c109_k111⟩
  · exact ⟨227, 4, by norm_num, n76_c109_k113⟩
  · exact ⟨461, 16, by norm_num, n76_c109_k115⟩
  · exact ⟨937, 256, by norm_num, n76_c109_k117⟩
  · exact ⟨239, 4, by norm_num, n76_c109_k119⟩
  · exact ⟨727, 64, by norm_num, n76_c109_k121⟩
  · exact ⟨739, 729, by norm_num, n76_c109_k123⟩
  · exact ⟨251, 9, by norm_num, n76_c109_k125⟩
  · exact ⟨509, 16, by norm_num, n76_c109_k127⟩
  · exact ⟨1033, 256, by norm_num, n76_c109_k129⟩
  · exact ⟨263, 4, by norm_num, n76_c109_k131⟩
  · exact ⟨1597, 902, by norm_num, n76_c109_k133⟩
  · exact ⟨271, 4, by norm_num, n76_c109_k135⟩
  · exact ⟨823, 64, by norm_num, n76_c109_k137⟩
  · exact ⟨557, 16, by norm_num, n76_c109_k139⟩
  · exact ⟨283, 9, by norm_num, n76_c109_k141⟩
  · exact ⟨859, 64, by norm_num, n76_c109_k143⟩
  · exact ⟨1451, 1024, by norm_num, n76_c109_k145⟩
  · exact ⟨883, 64, by norm_num, n76_c109_k147⟩
  · exact ⟨1193, 256, by norm_num, n76_c109_k149⟩
  · exact ⟨907, 64, by norm_num, n76_c109_k151⟩
  · exact ⟨307, 25, by norm_num, n76_c109_k153⟩
  · exact ⟨311, 4, by norm_num, n76_c109_k155⟩
  · exact ⟨1571, 1024, by norm_num, n76_c109_k157⟩
  · exact ⟨3181, 2025, by norm_num, n76_c109_k159⟩
  · exact ⟨967, 64, by norm_num, n76_c109_k161⟩
  · exact ⟨653, 16, by norm_num, n76_c109_k163⟩
  · exact ⟨331, 9, by norm_num, n76_c109_k165⟩
  · exact ⟨2339, 11, by norm_num, n76_c109_k167⟩
  · exact ⟨677, 16, by norm_num, n76_c109_k169⟩
  · exact ⟨2053, 2043, by norm_num, n76_c109_k171⟩
  · exact ⟨347, 4, by norm_num, n76_c109_k173⟩
  · exact ⟨701, 16, by norm_num, n76_c109_k175⟩
  · exact ⟨709, 16, by norm_num, n76_c109_k177⟩
  · exact ⟨359, 4, by norm_num, n76_c109_k179⟩
  · exact ⟨1087, 64, by norm_num, n76_c109_k181⟩
  · exact ⟨367, 4, by norm_num, n76_c109_k183⟩
  · exact ⟨1481, 256, by norm_num, n76_c109_k185⟩
  · exact ⟨1123, 64, by norm_num, n76_c109_k187⟩
  · exact ⟨379, 4, by norm_num, n76_c109_k189⟩
  · exact ⟨383, 4, by norm_num, n76_c109_k191⟩
  · exact ⟨773, 16, by norm_num, n76_c109_k193⟩
  · exact ⟨1171, 64, by norm_num, n76_c109_k195⟩
  · exact ⟨3547, 3213, by norm_num, n76_c109_k197⟩
  · exact ⟨797, 16, by norm_num, n76_c109_k199⟩
  · exact ⟨1609, 256, by norm_num, n76_c109_k201⟩
  · exact ⟨2437, 1659, by norm_num, n76_c109_k203⟩
  · exact ⟨821, 16, by norm_num, n76_c109_k205⟩
  · exact ⟨829, 16, by norm_num, n76_c109_k207⟩
  · exact ⟨419, 4, by norm_num, n76_c109_k209⟩
  · exact ⟨2111, 1024, by norm_num, n76_c109_k211⟩
  · exact ⟨853, 16, by norm_num, n76_c109_k213⟩
  · exact ⟨431, 25, by norm_num, n76_c109_k215⟩
  · exact ⟨1303, 64, by norm_num, n76_c109_k217⟩
  · exact ⟨439, 25, by norm_num, n76_c109_k219⟩
  · exact ⟨443, 4, by norm_num, n76_c109_k221⟩
  · exact ⟨2677, 1419, by norm_num, n76_c109_k223⟩
  · exact ⟨1801, 1158, by norm_num, n76_c109_k225⟩
  · exact ⟨5449, 5194, by norm_num, n76_c109_k227⟩
  · exact ⟨2749, 1347, by norm_num, n76_c109_k229⟩
  · exact ⟨463, 4, by norm_num, n76_c109_k231⟩
  · exact ⟨467, 4, by norm_num, n76_c109_k233⟩
  · exact ⟨941, 16, by norm_num, n76_c109_k235⟩
  · exact ⟨1423, 729, by norm_num, n76_c109_k237⟩
  · exact ⟨479, 4, by norm_num, n76_c109_k239⟩
  · exact ⟨1447, 64, by norm_num, n76_c109_k241⟩
  · exact ⟨487, 4, by norm_num, n76_c109_k243⟩
  · exact ⟨491, 4, by norm_num, n76_c109_k245⟩
  · exact ⟨1483, 64, by norm_num, n76_c109_k247⟩
  · exact ⟨499, 25, by norm_num, n76_c109_k249⟩
  · exact ⟨503, 4, by norm_num, n76_c109_k251⟩
  · exact ⟨1013, 81, by norm_num, n76_c109_k253⟩
  · exact ⟨1021, 625, by norm_num, n76_c109_k255⟩
  · exact ⟨1543, 64, by norm_num, n76_c109_k257⟩
  · exact ⟨2591, 1024, by norm_num, n76_c109_k259⟩
  · exact ⟨523, 4, by norm_num, n76_c109_k261⟩
  · exact ⟨1579, 64, by norm_num, n76_c109_k263⟩
  · exact ⟨1061, 16, by norm_num, n76_c109_k265⟩
  · exact ⟨1069, 81, by norm_num, n76_c109_k267⟩
  · exact ⟨2153, 256, by norm_num, n76_c109_k269⟩
  · exact ⟨1627, 64, by norm_num, n76_c109_k271⟩
  · exact ⟨547, 4, by norm_num, n76_c109_k273⟩
  · exact ⟨3301, 3281, by norm_num, n76_c109_k275⟩
  · exact ⟨1109, 16, by norm_num, n76_c109_k277⟩
  · exact ⟨1117, 16, by norm_num, n76_c109_k279⟩
  · exact ⟨563, 4, by norm_num, n76_c109_k281⟩
  · exact ⟨1699, 64, by norm_num, n76_c109_k283⟩
  · exact ⟨571, 9, by norm_num, n76_c109_k285⟩
  · exact ⟨1723, 64, by norm_num, n76_c109_k287⟩
  · exact ⟨3469, 627, by norm_num, n76_c109_k289⟩
  · exact ⟨1747, 64, by norm_num, n76_c109_k291⟩
  · exact ⟨587, 4, by norm_num, n76_c109_k293⟩
  · exact ⟨1181, 625, by norm_num, n76_c109_k295⟩

end MockTheta.N76
