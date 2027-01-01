module

public import MockTheta.N17Check

/-!
# v261 Corollary 125 (4): certificates, part 1 of 24

The certificates for the 340 pairs `(r, ℓ)` from `(5, 29)` to
`(13, 5)`, each with the kernel check `n17_chk C = true` (`decide +kernel`).
Generated data (format: `N17Cert` in `N17Check`); the numbers are hexadecimal.
-/

@[expose] public section

namespace MockTheta.N17

/-- The certificate for `(r, ℓ) = (5, 29)`. -/
def n17_c5_29 : N17Cert where
  r := 5
  l := 29
  f := 2
  K := 38
  k := 5
  s := 23
  mu := 289263
  G := [0x4c1]
  M := [0x386]
  U := [0xab918]
  V := [0x1ec85]
  inv := [(5, [0x24a])]

set_option maxRecDepth 100000 in
theorem n17_c5_29_ok : n17_chk n17_c5_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 5)`. -/
def n17_c9_5 : N17Cert where
  r := 9
  l := 5
  f := 6
  K := 26
  k := 3
  s := 15
  mu := 6554
  G := [0x40201]
  M := [0x20040]
  U := [0x85c21428844c0a2614]
  V := [0x44208180c6a42cc663]
  inv := [(3, [0x601])]

set_option maxRecDepth 100000 in
theorem n17_c9_5_ok : n17_chk n17_c9_5 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 7)`. -/
def n17_c9_7 : N17Cert where
  r := 9
  l := 7
  f := 3
  K := 26
  k := 3
  s := 15
  mu := 4682
  G := [0x203]
  M := [0x180]
  U := [0xca4c0c0b6]
  V := [0x2ad0b215a]
  inv := [(3, [0x5])]

set_option maxRecDepth 100000 in
theorem n17_c9_7_ok : n17_chk n17_c9_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 11)`. -/
def n17_c9_11 : N17Cert where
  r := 9
  l := 11
  f := 6
  K := 34
  k := 4
  s := 20
  mu := 95326
  G := [0x1001001]
  M := [0xa00100]
  U := [0x40aa178312982a220a9605a0]
  V := [0x34811577204834a31905443]
  inv := [(3, [0x7003])]

set_option maxRecDepth 100000 in
theorem n17_c9_11_ok : n17_chk n17_c9_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 13)`. -/
def n17_c9_13 : N17Cert where
  r := 9
  l := 13
  f := 3
  K := 32
  k := 4
  s := 19
  mu := 40330
  G := [0x1004]
  M := [0xc00]
  U := [0xba0065ba885b]
  V := [0x902379153712]
  inv := [(3, [0x5])]

set_option maxRecDepth 100000 in
theorem n17_c9_13_ok : n17_chk n17_c9_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 17)`. -/
def n17_c9_17 : N17Cert where
  r := 9
  l := 17
  f := 2
  K := 32
  k := 5
  s := 20
  mu := 61681
  G := [0x461]
  M := [0x203]
  U := [0x5152c1858d]
  V := [0x3b5c630904]
  inv := [(3, [0x64])]

set_option maxRecDepth 100000 in
theorem n17_c9_17_ok : n17_chk n17_c9_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 19)`. -/
def n17_c9_19 : N17Cert where
  r := 9
  l := 19
  f := 1
  K := 30
  k := 5
  s := 19
  mu := 27595
  G := [0x22]
  M := [0x12]
  U := [0x2464f]
  V := [0x29203]
  inv := [(3, [0x2])]

set_option maxRecDepth 100000 in
theorem n17_c9_19_ok : n17_chk n17_c9_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 23)`. -/
def n17_c9_23 : N17Cert where
  r := 9
  l := 23
  f := 6
  K := 40
  k := 5
  s := 24
  mu := 729445
  G := [0x40008001]
  M := [0x2c000400]
  U := [0x244226a2a06cca19941519de53460c]
  V := [0x950c7b31c33a1af0854a508d53a885]
  inv := [(3, [0x78007])]

set_option maxRecDepth 100000 in
theorem n17_c9_23_ok : n17_chk n17_c9_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 29)`. -/
def n17_c9_29 : N17Cert where
  r := 9
  l := 29
  f := 6
  K := 42
  k := 5
  s := 25
  mu := 1157050
  G := [0x40008001]
  M := [0x38000400]
  U := [0x6c90fc097693aaba203c4bb747e551]
  V := [0x216efbaab7135c6a923546878a41c9]
  inv := [(3, [0x98009])]

set_option maxRecDepth 100000 in
theorem n17_c9_29_ok : n17_chk n17_c9_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 31)`. -/
def n17_c9_31 : N17Cert where
  r := 9
  l := 31
  f := 3
  K := 40
  k := 5
  s := 24
  mu := 541201
  G := [0x8006]
  M := [0x7800]
  U := [0xa0a92c1ab2e247d]
  V := [0xc8a707c99b17832]
  inv := [(3, [0x16])]

set_option maxRecDepth 100000 in
theorem n17_c9_31_ok : n17_chk n17_c9_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 37)`. -/
def n17_c9_37 : N17Cert where
  r := 9
  l := 37
  f := 1
  K := 36
  k := 6
  s := 23
  mu := 226720
  G := [0x43]
  M := [0x24]
  U := [0x7202cd]
  V := [0x7a318c]
  inv := [(3, [0x21])]

set_option maxRecDepth 100000 in
theorem n17_c9_37_ok : n17_chk n17_c9_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 41)`. -/
def n17_c9_41 : N17Cert where
  r := 9
  l := 41
  f := 6
  K := 46
  k := 6
  s := 28
  mu := 6547207
  G := [0x1000040001]
  M := [0xa00001000]
  U := [0x96699a3a19e72cb1a7a191e51e43dc697961]
  V := [0x24986861d0947959151994673cb4852cf0c5]
  inv := [(3, [0x6c000d])]

set_option maxRecDepth 100000 in
theorem n17_c9_41_ok : n17_chk n17_c9_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 43)`. -/
def n17_c9_43 : N17Cert where
  r := 9
  l := 43
  f := 3
  K := 42
  k := 6
  s := 26
  mu := 1560672
  G := [0x40007]
  M := [0x2a000]
  U := [0x68084b64238e5d431e]
  V := [0x1e79900e0d23674d2]
  inv := [(3, [0x10])]

set_option maxRecDepth 100000 in
theorem n17_c9_43_ok : n17_chk n17_c9_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 47)`. -/
def n17_c9_47 : N17Cert where
  r := 9
  l := 47
  f := 6
  K := 46
  k := 6
  s := 28
  mu := 5711393
  G := [0x1000040001]
  M := [0xb80001000]
  U := [0x3b67a90b92b2910f2503818ab309595266]
  V := [0x98660fb8070b041a48186acf2a1b18b2c4c4]
  inv := [(3, [0x7c000f])]

set_option maxRecDepth 100000 in
theorem n17_c9_47_ok : n17_chk n17_c9_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 53)`. -/
def n17_c9_53 : N17Cert where
  r := 9
  l := 53
  f := 2
  K := 42
  k := 6
  s := 26
  mu := 1266205
  G := [0x1481]
  M := [0xd12]
  U := [0x1917f19195ec]
  V := [0x212224a5d02b]
  inv := [(3, [0x40b])]

set_option maxRecDepth 100000 in
theorem n17_c9_53_ok : n17_chk n17_c9_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 59)`. -/
def n17_c9_59 : N17Cert where
  r := 9
  l := 59
  f := 6
  K := 48
  k := 6
  s := 29
  mu := 9099507
  G := [0x1000040001]
  M := [0xe80001000]
  U := [0x7f757937996bc15921a108cac174829e24f6]
  V := [0x337a141a2562b6d5781d1b546534ee8a1086]
  inv := [(3, [0x9c0013])]

set_option maxRecDepth 100000 in
theorem n17_c9_59_ok : n17_chk n17_c9_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 61)`. -/
def n17_c9_61 : N17Cert where
  r := 9
  l := 61
  f := 3
  K := 46
  k := 6
  s := 28
  mu := 4400582
  G := [0x4000e]
  M := [0x3c000]
  U := [0xd2b4246b84554dc43b]
  V := [0xd8dc67b91b53b0f05d]
  inv := [(3, [0x4])]

set_option maxRecDepth 100000 in
theorem n17_c9_61_ok : n17_chk n17_c9_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 67)`. -/
def n17_c9_67 : N17Cert where
  r := 9
  l := 67
  f := 3
  K := 46
  k := 7
  s := 29
  mu := 8012999
  G := [0x20001e]
  M := [0x108000]
  U := [0x108d1314c9d49c76ee039]
  V := [0x3a8193a58e860c2804d36]
  inv := [(3, [0x36])]

set_option maxRecDepth 100000 in
theorem n17_c9_67_ok : n17_chk n17_c9_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 71)`. -/
def n17_c9_71 : N17Cert where
  r := 9
  l := 71
  f := 2
  K := 44
  k := 7
  s := 28
  mu := 3780782
  G := [0x4801]
  M := [0x2310]
  U := [0x5880687804c335]
  V := [0x38f48c13ea5f02]
  inv := [(3, [0x1cc1])]

set_option maxRecDepth 100000 in
theorem n17_c9_71_ok : n17_chk n17_c9_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 73)`. -/
def n17_c9_73 : N17Cert where
  r := 9
  l := 73
  f := 1
  K := 42
  k := 7
  s := 27
  mu := 1838600
  G := [0x92]
  M := [0x48]
  U := [0x4711d10]
  V := [0x8291111]
  inv := [(3, [0x15])]

set_option maxRecDepth 100000 in
theorem n17_c9_73_ok : n17_chk n17_c9_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 79)`. -/
def n17_c9_79 : N17Cert where
  r := 9
  l := 79
  f := 3
  K := 48
  k := 7
  s := 30
  mu := 13591669
  G := [0x200018]
  M := [0x138000]
  U := [0x987664e00a80406880d26]
  V := [0x8e24ac59c74c2a6eb0713]
  inv := [(3, [0x3c])]

set_option maxRecDepth 100000 in
theorem n17_c9_79_ok : n17_chk n17_c9_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 83)`. -/
def n17_c9_83 : N17Cert where
  r := 9
  l := 83
  f := 6
  K := 52
  k := 7
  s := 32
  mu := 51746594
  G := [0x40000200001]
  M := [0x29000004000]
  U := [0x7e2451214b4d36850d7ab05194250e4611b100a912]
  V := [0x70d5a353e5e23802590356e4a6ad802a5196270b16]
  inv := [(3, [0x6e0001b])]

set_option maxRecDepth 100000 in
theorem n17_c9_83_ok : n17_chk n17_c9_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 89)`. -/
def n17_c9_89 : N17Cert where
  r := 9
  l := 89
  f := 2
  K := 46
  k := 7
  s := 29
  mu := 6032258
  G := [0x4601]
  M := [0x2c0c]
  U := [0x1251a105631f3b]
  V := [0xac6c79c3a24ad0]
  inv := [(3, [0x2399])]

set_option maxRecDepth 100000 in
theorem n17_c9_89_ok : n17_chk n17_c9_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 97)`. -/
def n17_c9_97 : N17Cert where
  r := 9
  l := 97
  f := 3
  K := 50
  k := 7
  s := 31
  mu := 22139007
  G := [0x200024]
  M := [0x180000]
  U := [0x8e60487063c63ca4e1bb9]
  V := [0x33182c12215e1d623975a]
  inv := [(3, [0x4c])]

set_option maxRecDepth 100000 in
theorem n17_c9_97_ok : n17_chk n17_c9_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 101)`. -/
def n17_c9_101 : N17Cert where
  r := 9
  l := 101
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 85048858
  G := [0x40000200001]
  M := [0x32000004000]
  U := [0x3c19ca29a9cdbdaf2a026b40da2369349bca6dd4e4]
  V := [0xa67ecc8ab689496ea311d56a03ac1436886b252228]
  inv := [(3, [0x8600021])]

set_option maxRecDepth 100000 in
theorem n17_c9_101_ok : n17_chk n17_c9_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 103)`. -/
def n17_c9_103 : N17Cert where
  r := 9
  l := 103
  f := 3
  K := 50
  k := 7
  s := 31
  mu := 20849356
  G := [0x20002f]
  M := [0x198000]
  U := [0x170188c905810d725ac93]
  V := [0x1cec33baf5d1bb0e9f0c6]
  inv := [(3, [0xf])]

set_option maxRecDepth 100000 in
theorem n17_c9_103_ok : n17_chk n17_c9_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 107)`. -/
def n17_c9_107 : N17Cert where
  r := 9
  l := 107
  f := 2
  K := 48
  k := 7
  s := 30
  mu := 10034971
  G := [0x4381]
  M := [0x3507]
  U := [0xd2fb16102beb8d]
  V := [0xbb96f94ae1ae1d]
  inv := [(3, [0x2de8])]

set_option maxRecDepth 100000 in
theorem n17_c9_107_ok : n17_chk n17_c9_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 109)`. -/
def n17_c9_109 : N17Cert where
  r := 9
  l := 109
  f := 1
  K := 46
  k := 7
  s := 29
  mu := 4925422
  G := [0x84]
  M := [0x6c]
  U := [0xd37c2b8]
  V := [0x7ada725]
  inv := [(3, [0x39])]

set_option maxRecDepth 100000 in
theorem n17_c9_109_ok : n17_chk n17_c9_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 113)`. -/
def n17_c9_113 : N17Cert where
  r := 9
  l := 113
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 76017121
  G := [0x40000200001]
  M := [0x38000004000]
  U := [0x4b4204a5e01f471a28d398a1f5e31d8284a7246b62]
  V := [0xc68815501bd0a9b399c4a723568a00ac6de2a255e6]
  inv := [(3, [0x9600025])]

set_option maxRecDepth 100000 in
theorem n17_c9_113_ok : n17_chk n17_c9_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 127)`. -/
def n17_c9_127 : N17Cert where
  r := 9
  l := 127
  f := 1
  K := 46
  k := 7
  s := 29
  mu := 4227331
  G := [0x98]
  M := [0x7e]
  U := [0x3c62c0d]
  V := [0x3d9260]
  inv := [(3, [0x78])]

set_option maxRecDepth 100000 in
theorem n17_c9_127_ok : n17_chk n17_c9_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 131)`. -/
def n17_c9_131 : N17Cert where
  r := 9
  l := 131
  f := 6
  K := 56
  k := 8
  s := 35
  mu := 262288080
  G := [0x1000001000001]
  M := [0x820000010000]
  U := [0x256c2808111f7d3a5439461f5254035e7e374a395c26370f]
  V := [0x450b5750266f3a692769665d0b443a160c43700d0c452770]
  inv := [(3, [0x5700002b])]

set_option maxRecDepth 100000 in
theorem n17_c9_131_ok : n17_chk n17_c9_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 137)`. -/
def n17_c9_137 : N17Cert where
  r := 9
  l := 137
  f := 6
  K := 56
  k := 8
  s := 35
  mu := 250801010
  G := [0x1000001000001]
  M := [0x880000010000]
  U := [0x1096f3a543d557a5d735b306b055a0c0b4f453e761a2f86]
  V := [0x6e4e67165b0330542e615d4981681a19417119343c1e2f17]
  inv := [(3, [0x5b00002d])]

set_option maxRecDepth 100000 in
theorem n17_c9_137_ok : n17_chk n17_c9_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 139)`. -/
def n17_c9_139 : N17Cert where
  r := 9
  l := 139
  f := 3
  K := 52
  k := 8
  s := 33
  mu := 61798091
  G := [0x100002b]
  M := [0x8a0000]
  U := [0x18712385055d467e413c4159]
  V := [0x4e2226295e2f3b693147111a]
  inv := [(3, [0x3c])]

set_option maxRecDepth 100000 in
theorem n17_c9_139_ok : n17_chk n17_c9_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 149)`. -/
def n17_c9_149 : N17Cert where
  r := 9
  l := 149
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 461204542
  G := [0x1000001000001]
  M := [0x940000010000]
  U := [0x4c875914553b74617c766174221e314052571f0b2a063839]
  V := [0x2a1f132b794f8a1b1960264b3e3a351e42372e873a1f1f3c]
  inv := [(3, [0x63000031])]

set_option maxRecDepth 100000 in
theorem n17_c9_149_ok : n17_chk n17_c9_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 151)`. -/
def n17_c9_151 : N17Cert where
  r := 9
  l := 151
  f := 3
  K := 54
  k := 8
  s := 34
  mu := 113773969
  G := [0x1000021]
  M := [0x960000]
  U := [0x517e115c3d660b608e4b0222]
  V := [0x4b64101f3a8d0d687a648c46]
  inv := [(3, [0x6f])]

set_option maxRecDepth 100000 in
theorem n17_c9_151_ok : n17_chk n17_c9_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 157)`. -/
def n17_c9_157 : N17Cert where
  r := 9
  l := 157
  f := 3
  K := 54
  k := 8
  s := 34
  mu := 109425919
  G := [0x100000d]
  M := [0x9c0000]
  U := [0x342098661b8b306f704c2c24]
  V := [0x3d0f9079535a3585025a5d78]
  inv := [(3, [0x38])]

set_option maxRecDepth 100000 in
theorem n17_c9_157_ok : n17_chk n17_c9_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 163)`. -/
def n17_c9_163 : N17Cert where
  r := 9
  l := 163
  f := 1
  K := 50
  k := 8
  s := 32
  mu := 26349493
  G := [0x117]
  M := [0xa2]
  U := [0x80803358]
  V := [0x1e7b0e0f]
  inv := [(3, [0x8f])]

set_option maxRecDepth 100000 in
theorem n17_c9_163_ok : n17_chk n17_c9_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 167)`. -/
def n17_c9_167 : N17Cert where
  r := 9
  l := 167
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 411493873
  G := [0x1000001000001]
  M := [0xa60000010000]
  U := [0x5a8790279c6e036f509e864b897b48725254600f7b9f6e85]
  V := [0x604599210467454503709963020a5e0a1d8fa27e92137b20]
  inv := [(3, [0x6f000037])]

set_option maxRecDepth 100000 in
theorem n17_c9_167_ok : n17_chk n17_c9_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 173)`. -/
def n17_c9_173 : N17Cert where
  r := 9
  l := 173
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 397222409
  G := [0x1000001000001]
  M := [0xac0000010000]
  U := [0x6369543a200a4926637d6c160938692894a15434129f421d]
  V := [0x1f5e7b4d8f7c708148967371578f66a2747c62a794976a1c]
  inv := [(3, [0x73000039])]

set_option maxRecDepth 100000 in
theorem n17_c9_173_ok : n17_chk n17_c9_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 179)`. -/
def n17_c9_179 : N17Cert where
  r := 9
  l := 179
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 95976923
  G := [0x12201]
  M := [0xb222]
  U := [0xa915085d4e8b26ab]
  V := [0xaa956114a5121084]
  inv := [(3, [0x98a7])]

set_option maxRecDepth 100000 in
theorem n17_c9_179_ok : n17_chk n17_c9_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 181)`. -/
def n17_c9_181 : N17Cert where
  r := 9
  l := 181
  f := 1
  K := 50
  k := 8
  s := 32
  mu := 23729102
  G := [0x165]
  M := [0xb4]
  U := [0x74860347]
  V := [0x229d9240]
  inv := [(3, [0x4c])]

set_option maxRecDepth 100000 in
theorem n17_c9_181_ok : n17_chk n17_c9_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 191)`. -/
def n17_c9_191 : N17Cert where
  r := 9
  l := 191
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 719575673
  G := [0x1000001000001]
  M := [0xbe0000010000]
  U := [0x6234155d691a9dbebe72044a9c167882a1ad2c56275c9031]
  V := [0x23800f43716725247c99280f9b8e20425f4023b2af8faf8e]
  inv := [(3, [0x7f00003f])]

set_option maxRecDepth 100000 in
theorem n17_c9_191_ok : n17_chk n17_c9_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 193)`. -/
def n17_c9_193 : N17Cert where
  r := 9
  l := 193
  f := 3
  K := 56
  k := 8
  s := 35
  mu := 178029733
  G := [0x1000055]
  M := [0xc00000]
  U := [0x325d0542b4305a68436c9e28]
  V := [0x6bb20cab1555879e8d4cb4a5]
  inv := [(3, [0x5c])]

set_option maxRecDepth 100000 in
theorem n17_c9_193_ok : n17_chk n17_c9_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 197)`. -/
def n17_c9_197 : N17Cert where
  r := 9
  l := 197
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 87207458
  G := [0x10601]
  M := [0xc406]
  U := [0x8b6046367c739c7f]
  V := [0x2f17213a201a4934]
  inv := [(3, [0x363f])]

set_option maxRecDepth 100000 in
theorem n17_c9_197_ok : n17_chk n17_c9_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 199)`. -/
def n17_c9_199 : N17Cert where
  r := 9
  l := 199
  f := 1
  K := 50
  k := 8
  s := 32
  mu := 21582751
  G := [0x113]
  M := [0xc6]
  U := [0x261a08a7]
  V := [0xb05e49bd]
  inv := [(3, [0xa3])]

set_option maxRecDepth 100000 in
theorem n17_c9_199_ok : n17_chk n17_c9_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 211)`. -/
def n17_c9_211 : N17Cert where
  r := 9
  l := 211
  f := 3
  K := 56
  k := 8
  s := 35
  mu := 162842362
  G := [0x100000f]
  M := [0xd20000]
  U := [0x55067ec0a0513343bf4ece06]
  V := [0xc12c1b8c2f82207f4b488bb3]
  inv := [(3, [0x91])]

set_option maxRecDepth 100000 in
theorem n17_c9_211_ok : n17_chk n17_c9_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 223)`. -/
def n17_c9_223 : N17Cert where
  r := 9
  l := 223
  f := 3
  K := 56
  k := 8
  s := 35
  mu := 154079545
  G := [0x1000028]
  M := [0xde0000]
  U := [0x3d4d00c33cd802aed64e8295]
  V := [0xd700b86ad125b1ba0d1f1994]
  inv := [(3, [0x57])]

set_option maxRecDepth 100000 in
theorem n17_c9_223_ok : n17_chk n17_c9_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 227)`. -/
def n17_c9_227 : N17Cert where
  r := 9
  l := 227
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 605457945
  G := [0x1000001000001]
  M := [0xe20000010000]
  U := [0x84b6983cd064872e3a7f97b3a0b8e1448bd87b84d531c48d]
  V := [0x87e1d8399aa9cab0a2ba8b3d8a3b9e20ae7db79cb0561d29]
  inv := [(3, [0x9700004b])]

set_option maxRecDepth 100000 in
theorem n17_c9_227_ok : n17_chk n17_c9_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 229)`. -/
def n17_c9_229 : N17Cert where
  r := 9
  l := 229
  f := 3
  K := 58
  k := 8
  s := 36
  mu := 300085052
  G := [0x100005f]
  M := [0xe40000]
  U := [0xb246d38c62b953298575b404]
  V := [0x133679c9284b36ad4da9e429]
  inv := [(3, [0x1f])]

set_option maxRecDepth 100000 in
theorem n17_c9_229_ok : n17_chk n17_c9_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 233)`. -/
def n17_c9_233 : N17Cert where
  r := 9
  l := 233
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 147466689
  G := [0x18001]
  M := [0xe880]
  U := [0x1a40ad4a8bcf1911]
  V := [0x64e53a78ac1cf56]
  inv := [(3, [0x8370])]

set_option maxRecDepth 100000 in
theorem n17_c9_233_ok : n17_chk n17_c9_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 239)`. -/
def n17_c9_239 : N17Cert where
  r := 9
  l := 239
  f := 6
  K := 62
  k := 8
  s := 38
  mu := 1150116766
  G := [0x1000001000001]
  M := [0xee0000010000]
  U := [0x43239c51176fad40199cccb53ac54d592382e1ba4c4c2869]
  V := [0x860ac5aa91c9ed2f25d6824f1f552641308bb186d1922d4b]
  inv := [(3, [0x9f00004f])]

set_option maxRecDepth 100000 in
theorem n17_c9_239_ok : n17_chk n17_c9_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 241)`. -/
def n17_c9_241 : N17Cert where
  r := 9
  l := 241
  f := 3
  K := 58
  k := 8
  s := 36
  mu := 285143057
  G := [0x1000010]
  M := [0xf00000]
  U := [0x58a388e0106234ac48eaa2ad]
  V := [0xea4a7fc0d8292e38c4bb172b]
  inv := [(3, [0x55])]

set_option maxRecDepth 100000 in
theorem n17_c9_241_ok : n17_chk n17_c9_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 251)`. -/
def n17_c9_251 : N17Cert where
  r := 9
  l := 251
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 136891388
  G := [0x18101]
  M := [0xfa81]
  U := [0x39010c87009ff281]
  V := [0xdbab8e1291149cf8]
  inv := [(3, [0x3b28])]

set_option maxRecDepth 100000 in
theorem n17_c9_251_ok : n17_chk n17_c9_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 257)`. -/
def n17_c9_257 : N17Cert where
  r := 9
  l := 257
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 2139127681
  G := [0x40000008000001]
  M := [0x20000000040000]
  U := [0x453102884119500c864ba10cefa56089b8a7568b18c2162ae18e3b]
  V := [0x5bb14249802a75ea69763882a5f71969a4ad09135ec14581a53042]
  inv := [(3, [0x558000055])]

set_option maxRecDepth 100000 in
theorem n17_c9_257_ok : n17_chk n17_c9_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 263)`. -/
def n17_c9_263 : N17Cert where
  r := 9
  l := 263
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 2090326289
  G := [0x40000008000001]
  M := [0x20c00000040000]
  U := [0x68bb97a4e3cb7d82897701915052a811688679b5824285a2cc6642]
  V := [0x25b7904a33c19480770e920882055ad05c553190544cb113d88406]
  inv := [(3, [0x578000057])]

set_option maxRecDepth 100000 in
theorem n17_c9_263_ok : n17_chk n17_c9_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 269)`. -/
def n17_c9_269 : N17Cert where
  r := 9
  l := 269
  f := 2
  K := 56
  k := 9
  s := 36
  mu := 255462739
  G := [0x4f401]
  M := [0x2187a]
  U := [0x1b10c804f6ea403cfd]
  V := [0x61a89a8e640be4780a]
  inv := [(3, [0x12c8a])]

set_option maxRecDepth 100000 in
theorem n17_c9_269_ok : n17_chk n17_c9_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 271)`. -/
def n17_c9_271 : N17Cert where
  r := 9
  l := 271
  f := 1
  K := 54
  k := 9
  s := 35
  mu := 126788703
  G := [0x20d]
  M := [0x10e]
  U := [0x6b8393839]
  V := [0x7fb41f23e]
  inv := [(3, [0x9])]

set_option maxRecDepth 100000 in
theorem n17_c9_271_ok : n17_chk n17_c9_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 277)`. -/
def n17_c9_277 : N17Cert where
  r := 9
  l := 277
  f := 3
  K := 58
  k := 9
  s := 37
  mu := 496169508
  G := [0x8000075]
  M := [0x4500000]
  U := [0x2abe1dc7860c41c42536bbc3859]
  V := [0x2b9d5891016a6114df6e94c7eb4]
  inv := [(3, [0xdf])]

set_option maxRecDepth 100000 in
theorem n17_c9_277_ok : n17_chk n17_c9_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 281)`. -/
def n17_c9_281 : N17Cert where
  r := 9
  l := 281
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 1956426384
  G := [0x40000008000001]
  M := [0x23000000040000]
  U := [0x9a8c492168ddfa4a038bdb85e2a37ddc367d0e464ed86c14a492]
  V := [0x7a430fe923a00cf85e4da45cc5a0f4606edf83bd994043aa8116cc]
  inv := [(3, [0x5d800005d])]

set_option maxRecDepth 100000 in
theorem n17_c9_281_ok : n17_chk n17_c9_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 283)`. -/
def n17_c9_283 : N17Cert where
  r := 9
  l := 283
  f := 3
  K := 60
  k := 9
  s := 38
  mu := 971300025
  G := [0x800002d]
  M := [0x4680000]
  U := [0x33930a9148310d64f23f80922db]
  V := [0x1b87c4d15478ce1612350b8e81e]
  inv := [(3, [0xcb])]

set_option maxRecDepth 100000 in
theorem n17_c9_283_ok : n17_chk n17_c9_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 293)`. -/
def n17_c9_293 : N17Cert where
  r := 9
  l := 293
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 1876299707
  G := [0x40000008000001]
  M := [0x24800000040000]
  U := [0x6b9f590d66a9d508dd780ac2e2d368f1e8e4113906ed983a60cab2]
  V := [0x69c5c06f0758eca08225481aa0f8b979ca8a531fcf60a51901d474]
  inv := [(3, [0x618000061])]

set_option maxRecDepth 100000 in
theorem n17_c9_293_ok : n17_chk n17_c9_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 307)`. -/
def n17_c9_307 : N17Cert where
  r := 9
  l := 307
  f := 1
  K := 54
  k := 9
  s := 35
  mu := 111920972
  G := [0x214]
  M := [0x132]
  U := [0x371f8a6d8]
  V := [0x4c8005c67]
  inv := [(3, [0xd2])]

set_option maxRecDepth 100000 in
theorem n17_c9_307_ok : n17_chk n17_c9_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 311)`. -/
def n17_c9_311 : N17Cert where
  r := 9
  l := 311
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3535407164
  G := [0x40000008000001]
  M := [0x26c00000040000]
  U := [0x4d8722e77940d854408c204dee631a1c967393c0148ef6015a16a6]
  V := [0x71980d82d4aa68745111094de74158e4b25a66a1c30f70d37a0106]
  inv := [(3, [0x678000067])]

set_option maxRecDepth 100000 in
theorem n17_c9_311_ok : n17_chk n17_c9_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 313)`. -/
def n17_c9_313 : N17Cert where
  r := 9
  l := 313
  f := 3
  K := 60
  k := 9
  s := 38
  mu := 878204176
  G := [0x8000063]
  M := [0x4e00000]
  U := [0x5c3c46c154a6008d775b75127c]
  V := [0x3f3411272843f1c8d63428e205e]
  inv := [(3, [0xf1])]

set_option maxRecDepth 100000 in
theorem n17_c9_313_ok : n17_chk n17_c9_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 317)`. -/
def n17_c9_317 : N17Cert where
  r := 9
  l := 317
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3468490940
  G := [0x40000008000001]
  M := [0x27800000040000]
  U := [0x10aedf4ed7a871646d7a2b1a60f541c890892730c32281da3936c2]
  V := [0x24b242cd87498db4c7922acc40874cb154411519d8c568b0d92672]
  inv := [(3, [0x698000069])]

set_option maxRecDepth 100000 in
theorem n17_c9_317_ok : n17_chk n17_c9_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 331)`. -/
def n17_c9_331 : N17Cert where
  r := 9
  l := 331
  f := 3
  K := 60
  k := 9
  s := 38
  mu := 830446849
  G := [0x8000020]
  M := [0x5280000]
  U := [0x1fad98e09499f04208232b90877]
  V := [0x3a104b50434b515e4a57c7c8ec9]
  inv := [(3, [0xa])]

set_option maxRecDepth 100000 in
theorem n17_c9_331_ok : n17_chk n17_c9_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 337)`. -/
def n17_c9_337 : N17Cert where
  r := 9
  l := 337
  f := 3
  K := 60
  k := 9
  s := 38
  mu := 815661445
  G := [0x8000081]
  M := [0x5400000]
  U := [0x66895b2fc598ecdf13a41c56a0b]
  V := [0x7105d18a43fb0e69000c8d0da8d]
  inv := [(3, [0x10b])]

set_option maxRecDepth 100000 in
theorem n17_c9_337_ok : n17_chk n17_c9_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 347)`. -/
def n17_c9_347 : N17Cert where
  r := 9
  l := 347
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3168621406
  G := [0x40000008000001]
  M := [0x2b400000040000]
  U := [0x75b8940c718b11ee298d2753d3a00a12acdf7a969b04d5e8d266fb]
  V := [0x8358d8c83502d863ea8c36b10e0883ab0a291af8b51c8f2052848]
  inv := [(3, [0x738000073])]

set_option maxRecDepth 100000 in
theorem n17_c9_347_ok : n17_chk n17_c9_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 349)`. -/
def n17_c9_349 : N17Cert where
  r := 9
  l := 349
  f := 3
  K := 60
  k := 9
  s := 38
  mu := 787615780
  G := [0x800007b]
  M := [0x5700000]
  U := [0xa594812de7c29504c709d1d781f]
  V := [0x33d0aa426504a29129a8aaaa691]
  inv := [(3, [0x111])]

set_option maxRecDepth 100000 in
theorem n17_c9_349_ok : n17_chk n17_c9_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 353)`. -/
def n17_c9_353 : N17Cert where
  r := 9
  l := 353
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3114763819
  G := [0x40000008000001]
  M := [0x2c000000040000]
  U := [0x804e791921159d8aa082cab03f6c9ec14cfaa0a1195b090e43745]
  V := [0x941be109b2f8c1107c5d45029023ac481ea647430055b83d61eb1a]
  inv := [(3, [0x758000075])]

set_option maxRecDepth 100000 in
theorem n17_c9_353_ok : n17_chk n17_c9_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 359)`. -/
def n17_c9_359 : N17Cert where
  r := 9
  l := 359
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 765676622
  G := [0x47401]
  M := [0x2cc3a]
  U := [0x139ec3b61b1b61392b]
  V := [0x9d1d65962481363834]
  inv := [(3, [0x27753])]

set_option maxRecDepth 100000 in
theorem n17_c9_359_ok : n17_chk n17_c9_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 367)`. -/
def n17_c9_367 : N17Cert where
  r := 9
  l := 367
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1497972245
  G := [0x8000054]
  M := [0x5b80000]
  U := [0x243ea4834223740c129e2f50a5d]
  V := [0xafb85428b0a81c971e8f139ac9a]
  inv := [(3, [0x110])]

set_option maxRecDepth 100000 in
theorem n17_c9_367_ok : n17_chk n17_c9_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 373)`. -/
def n17_c9_373 : N17Cert where
  r := 9
  l := 373
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1473876177
  G := [0x8000059]
  M := [0x5d00000]
  U := [0x35a88c4ce99391273b2bb266f0b]
  V := [0x8213dbb4e6a0a9fb0845a454170]
  inv := [(3, [0x1d])]

set_option maxRecDepth 100000 in
theorem n17_c9_373_ok : n17_chk n17_c9_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 379)`. -/
def n17_c9_379 : N17Cert where
  r := 9
  l := 379
  f := 1
  K := 56
  k := 9
  s := 36
  mu := 181317881
  G := [0x228]
  M := [0x17a]
  U := [0x3c519e963]
  V := [0xbccfa46ac]
  inv := [(3, [0xeb])]

set_option maxRecDepth 100000 in
theorem n17_c9_379_ok : n17_chk n17_c9_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 383)`. -/
def n17_c9_383 : N17Cert where
  r := 9
  l := 383
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5741575080
  G := [0x40000008000001]
  M := [0x2fc00000040000]
  U := [0x1ba2ae64307bc68b3f16b15ad35130c2015700a841a9038ce06ae7]
  V := [0xb0092b75215a95687d70aae561360a28fad0af1629e5a0e1b86684]
  inv := [(3, [0x7f800007f])]

set_option maxRecDepth 100000 in
theorem n17_c9_383_ok : n17_chk n17_c9_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 389)`. -/
def n17_c9_389 : N17Cert where
  r := 9
  l := 389
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5653016082
  G := [0x40000008000001]
  M := [0x30800000040000]
  U := [0x29245c29aa4924874a2b2442771530c299466aa4a053395b30c6b8]
  V := [0xab99d5ab4553d9a0d14b34a7e7f71299fa9d3956d3a1e095929056]
  inv := [(3, [0x818000081])]

set_option maxRecDepth 100000 in
theorem n17_c9_389_ok : n17_chk n17_c9_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 397)`. -/
def n17_c9_397 : N17Cert where
  r := 9
  l := 397
  f := 1
  K := 56
  k := 9
  s := 36
  mu := 173096919
  G := [0x255]
  M := [0x18c]
  U := [0xc3bb70425]
  V := [0x1d50a50e2]
  inv := [(3, [0x181])]

set_option maxRecDepth 100000 in
theorem n17_c9_397_ok : n17_chk n17_c9_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 401)`. -/
def n17_c9_401 : N17Cert where
  r := 9
  l := 401
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5483848518
  G := [0x40000008000001]
  M := [0x32000000040000]
  U := [0x17300129b632ce225b90e31cef24f07a2b5a13b267a6019041d57e]
  V := [0x715d894d084a2a00a663315246f7f85e5e02b64a6e2757550e2575]
  inv := [(3, [0x858000085])]

set_option maxRecDepth 100000 in
theorem n17_c9_401_ok : n17_chk n17_c9_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 409)`. -/
def n17_c9_409 : N17Cert where
  r := 9
  l := 409
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1344146245
  G := [0x8000036]
  M := [0x6600000]
  U := [0x33a32ec071d9e50f4f52cbd08c6]
  V := [0xc71a68cedc1032876b3f5b59e89]
  inv := [(3, [0x122])]

set_option maxRecDepth 100000 in
theorem n17_c9_409_ok : n17_chk n17_c9_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 419)`. -/
def n17_c9_419 : N17Cert where
  r := 9
  l := 419
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5248265527
  G := [0x40000008000001]
  M := [0x34400000040000]
  U := [0x62463885ae5c277125e3c5101d5f26930f47ee2d4a5867baf2823]
  V := [0xc9e5470d54c892847a81cba3e5e7b3513d03740b9f55e800161837]
  inv := [(3, [0x8b800008b])]

set_option maxRecDepth 100000 in
theorem n17_c9_419_ok : n17_chk n17_c9_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 421)`. -/
def n17_c9_421 : N17Cert where
  r := 9
  l := 421
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1305833288
  G := [0x8000015]
  M := [0x6900000]
  U := [0x685d73f69bb58607388232332d6]
  V := [0x480486aebb5191f110a1812bc89]
  inv := [(3, [0x11f])]

set_option maxRecDepth 100000 in
theorem n17_c9_421_ok : n17_chk n17_c9_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 431)`. -/
def n17_c9_431 : N17Cert where
  r := 9
  l := 431
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 637767766
  G := [0x4e201]
  M := [0x35c71]
  U := [0x77acee43c5943e2092]
  V := [0x9f47a851a1dc0e397a]
  inv := [(3, [0x6cf9])]

set_option maxRecDepth 100000 in
theorem n17_c9_431_ok : n17_chk n17_c9_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 433)`. -/
def n17_c9_433 : N17Cert where
  r := 9
  l := 433
  f := 1
  K := 58
  k := 9
  s := 37
  mu := 317410978
  G := [0x210]
  M := [0x1b0]
  U := [0xbad821c75]
  V := [0x4be6a3b4a]
  inv := [(3, [0xd2])]

set_option maxRecDepth 100000 in
theorem n17_c9_433_ok : n17_chk n17_c9_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 439)`. -/
def n17_c9_439 : N17Cert where
  r := 9
  l := 439
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1252291148
  G := [0x80000ac]
  M := [0x6d80000]
  U := [0x94edae4e0271346ef068c794a51]
  V := [0x1b3c537836af23826466021408]
  inv := [(3, [0xcb])]

set_option maxRecDepth 100000 in
theorem n17_c9_439_ok : n17_chk n17_c9_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 443)`. -/
def n17_c9_443 : N17Cert where
  r := 9
  l := 443
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 4963935115
  G := [0x40000008000001]
  M := [0x37400000040000]
  U := [0x1c02e6ecd0dd6a577492d309e535387ab07f4bc8954404f8eccb35]
  V := [0xcd6336f6a91aa22343249af4564a817cb91bc458a2586129c85b60]
  inv := [(3, [0x938000093])]

set_option maxRecDepth 100000 in
theorem n17_c9_443_ok : n17_chk n17_c9_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 449)`. -/
def n17_c9_449 : N17Cert where
  r := 9
  l := 449
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1224400477
  G := [0x4ce01]
  M := [0x38067]
  U := [0x36d2d5930f86eb84f]
  V := [0x308489cd46752df074]
  inv := [(3, [0x719e])]

set_option maxRecDepth 100000 in
theorem n17_c9_449_ok : n17_chk n17_c9_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 457)`. -/
def n17_c9_457 : N17Cert where
  r := 9
  l := 457
  f := 3
  K := 64
  k := 9
  s := 40
  mu := 2405933540
  G := [0x8000086]
  M := [0x7200000]
  U := [0x5e1ec74057e4db89c363de86292]
  V := [0x2c46d579d2c31de536c5220d1b0]
  inv := [(3, [0x2c])]

set_option maxRecDepth 100000 in
theorem n17_c9_457_ok : n17_chk n17_c9_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 461)`. -/
def n17_c9_461 : N17Cert where
  r := 9
  l := 461
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 4770115522
  G := [0x40000008000001]
  M := [0x39800000040000]
  U := [0x102f590b5824c87154d118e2fa37998e4f64ca1080a2581bf692f3]
  V := [0xb1d081c8e0218358bf00a031ee05de74f97a078c64edd238b09335]
  inv := [(3, [0x998000099])]

set_option maxRecDepth 100000 in
theorem n17_c9_461_ok : n17_chk n17_c9_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 463)`. -/
def n17_c9_463 : N17Cert where
  r := 9
  l := 463
  f := 3
  K := 64
  k := 9
  s := 40
  mu := 2374755136
  G := [0x8000016]
  M := [0x7380000]
  U := [0xac6021117c0129690988e101e9d]
  V := [0x76a18226f0d1423575bdf2b3778]
  inv := [(3, [0xa1])]

set_option maxRecDepth 100000 in
theorem n17_c9_463_ok : n17_chk n17_c9_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 467)`. -/
def n17_c9_467 : N17Cert where
  r := 9
  l := 467
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1177207311
  G := [0x42801]
  M := [0x3a414]
  U := [0xa72a0eecab0a606a68]
  V := [0xc29100525a122a7f49]
  inv := [(3, [0x29d30])]

set_option maxRecDepth 100000 in
theorem n17_c9_467_ok : n17_chk n17_c9_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 479)`. -/
def n17_c9_479 : N17Cert where
  r := 9
  l := 479
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 9181725493
  G := [0x40000008000001]
  M := [0x3bc00000040000]
  U := [0x3e5de144806a2545178aa572ceb039c4c9d572b07abc4749755e55]
  V := [0x9c28139b8225d0081b353da252fdd8a6a43d2ca1412528ec17873c]
  inv := [(3, [0x9f800009f])]

set_option maxRecDepth 100000 in
theorem n17_c9_479_ok : n17_chk n17_c9_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 487)`. -/
def n17_c9_487 : N17Cert where
  r := 9
  l := 487
  f := 1
  K := 58
  k := 9
  s := 37
  mu := 282215511
  G := [0x25f]
  M := [0x1e6]
  U := [0x9cb7e4efd]
  V := [0x2a6b132bc]
  inv := [(3, [0x199])]

set_option maxRecDepth 100000 in
theorem n17_c9_487_ok : n17_chk n17_c9_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 491)`. -/
def n17_c9_491 : N17Cert where
  r := 9
  l := 491
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 8957324870
  G := [0x40000008000001]
  M := [0x3d400000040000]
  U := [0x6adbe73d9e74d832b88bbe7ba427101c551702dcd076d61cb0160e]
  V := [0xba0ad94571a251d67fc5138693f71b1781667e1e455aa87a828773]
  inv := [(3, [0xa380000a3])]

set_option maxRecDepth 100000 in
theorem n17_c9_491_ok : n17_chk n17_c9_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 499)`. -/
def n17_c9_499 : N17Cert where
  r := 9
  l := 499
  f := 3
  K := 64
  k := 9
  s := 40
  mu := 2203430116
  G := [0x800008c]
  M := [0x7c80000]
  U := [0xbc34e36159d0a50cebd33682dee]
  V := [0xb6a55d94e9b63a2c034627c041b]
  inv := [(3, [0x2e])]

set_option maxRecDepth 100000 in
theorem n17_c9_499_ok : n17_chk n17_c9_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 503)`. -/
def n17_c9_503 : N17Cert where
  r := 9
  l := 503
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1092953905
  G := [0x50201]
  M := [0x3ec81]
  U := [0x31047632047dcc0e8a]
  V := [0x4b4996dab20fa34eaa]
  inv := [(3, [0x1347c])]

set_option maxRecDepth 100000 in
theorem n17_c9_503_ok : n17_chk n17_c9_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 509)`. -/
def n17_c9_509 : N17Cert where
  r := 9
  l := 509
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 8640562891
  G := [0x40000008000001]
  M := [0x3f800000040000]
  U := [0x87e5c7edf1f57d3b5846e37f281bbb4e530a50502ab82a934d7ea7]
  V := [0x995012143ed4c011141769d091922b62321666edc52396a9aa39c5]
  inv := [(3, [0xa980000a9])]

set_option maxRecDepth 100000 in
theorem n17_c9_509_ok : n17_chk n17_c9_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 521)`. -/
def n17_c9_521 : N17Cert where
  r := 9
  l := 521
  f := 2
  K := 62
  k := 10
  s := 40
  mu := 2110387002
  G := [0x107c01]
  M := [0x8201f]
  U := [0x7691577dad48cdd0a9d9]
  V := [0x217c309f17f0a319c0e]
  inv := [(3, [0x325fe])]

set_option maxRecDepth 100000 in
theorem n17_c9_521_ok : n17_chk n17_c9_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 523)`. -/
def n17_c9_523 : N17Cert where
  r := 9
  l := 523
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 1051158344
  G := [0x437]
  M := [0x20a]
  U := [0x4a028018e3]
  V := [0x3256e0b934]
  inv := [(3, [0xc2])]

set_option maxRecDepth 100000 in
theorem n17_c9_523_ok : n17_chk n17_c9_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 541)`. -/
def n17_c9_541 : N17Cert where
  r := 9
  l := 541
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 1016184499
  G := [0x424]
  M := [0x21c]
  U := [0x650915ecb4]
  V := [0x5813f2760d]
  inv := [(3, [0xdf])]

set_option maxRecDepth 100000 in
theorem n17_c9_541_ok : n17_chk n17_c9_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 547)`. -/
def n17_c9_547 : N17Cert where
  r := 9
  l := 547
  f := 3
  K := 64
  k := 10
  s := 41
  mu := 4020152204
  G := [0x40000029]
  M := [0x22200000]
  U := [0x3096b0a0767a91869c002148c530b6]
  V := [0x15ab554842c01c4749d66cfe1e85a]
  inv := [(3, [0xd])]

set_option maxRecDepth 100000 in
theorem n17_c9_547_ok : n17_chk n17_c9_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 557)`. -/
def n17_c9_557 : N17Cert where
  r := 9
  l := 557
  f := 2
  K := 62
  k := 10
  s := 40
  mu := 1973988560
  G := [0x112c01]
  M := [0x8b04b]
  U := [0x400c6288597595b139b1]
  V := [0x300d355d1d0b5a421c1a]
  inv := [(3, [0x86ca0])]

set_option maxRecDepth 100000 in
theorem n17_c9_557_ok : n17_chk n17_c9_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 563)`. -/
def n17_c9_563 : N17Cert where
  r := 9
  l := 563
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15623611052
  G := [0x1000000040000001]
  M := [0x8c8000000100000]
  U := [0x194f239a072b60f2f0f088dc74162800140674c20e45e2950b0e8057c436]
  V := [0x641b46cc2c1b12f7a544654875f085425821d4712a81b769643c4162a837]
  inv := [(3, [0x5dc00000bb])]

set_option maxRecDepth 100000 in
theorem n17_c9_563_ok : n17_chk n17_c9_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 569)`. -/
def n17_c9_569 : N17Cert where
  r := 9
  l := 569
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15458862957
  G := [0x1000000040000001]
  M := [0x8e0000000100000]
  U := [0x5b4410c57d82d9c57d63181304f1510ae09795fe25d812f02a7920e56cbf]
  V := [0x5d9a68248a75e0e85d035b47317049815a94759d2b0548acda1344a4f1ba]
  inv := [(3, [0x5ec00000bd])]

set_option maxRecDepth 100000 in
theorem n17_c9_569_ok : n17_chk n17_c9_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 571)`. -/
def n17_c9_571 : N17Cert where
  r := 9
  l := 571
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 7702358164
  G := [0x4000006e]
  M := [0x23a00000]
  U := [0x75434715b6201ee1e4e769a0423599]
  V := [0x67d62074880e5d9774a803a0c6cc4d]
  inv := [(3, [0x24])]

set_option maxRecDepth 100000 in
theorem n17_c9_571_ok : n17_chk n17_c9_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 577)`. -/
def n17_c9_577 : N17Cert where
  r := 9
  l := 577
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 952783040
  G := [0x41f]
  M := [0x240]
  U := [0x789f13bdeb]
  V := [0x6362274cff]
  inv := [(3, [0x139])]

set_option maxRecDepth 100000 in
theorem n17_c9_577_ok : n17_chk n17_c9_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 587)`. -/
def n17_c9_587 : N17Cert where
  r := 9
  l := 587
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 14984826273
  G := [0x1000000040000001]
  M := [0x928000000100000]
  U := [0x409bc3743b6a5021a881480d31b9507462a485ce7d45b660c58003d4fd25]
  V := [0x6b5ff029e6640bb164350bdc825d0b1846220d5b4e452208197ed1d49888]
  inv := [(3, [0x61c00000c3])]

set_option maxRecDepth 100000 in
theorem n17_c9_587_ok : n17_chk n17_c9_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 593)`. -/
def n17_c9_593 : N17Cert where
  r := 9
  l := 593
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3708302286
  G := [0x114001]
  M := [0x94050]
  U := [0x4a55b65465625e67b122]
  V := [0x4252a73088396435d4a4]
  inv := [(3, [0x3bd70])]

set_option maxRecDepth 100000 in
theorem n17_c9_593_ok : n17_chk n17_c9_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 599)`. -/
def n17_c9_599 : N17Cert where
  r := 9
  l := 599
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 29369258839
  G := [0x1000000040000001]
  M := [0x958000000100000]
  U := [0x18d76808ec5d9cf4b4e08484f6c2376e88520c5d410ba8615b3ca025a521]
  V := [0x130ff2f04c661298545d2d1352460e25d5d48a415da2e1507733d177de42]
  inv := [(3, [0x63c00000c7])]

set_option maxRecDepth 100000 in
theorem n17_c9_599_ok : n17_chk n17_c9_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 601)`. -/
def n17_c9_601 : N17Cert where
  r := 9
  l := 601
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 7317881051
  G := [0x40000019]
  M := [0x25800000]
  U := [0x1fc2a084495720f641b874d0a2ee08]
  V := [0x76df67f98229d652555781c8a6b00d]
  inv := [(3, [0xd0])]

set_option maxRecDepth 100000 in
theorem n17_c9_601_ok : n17_chk n17_c9_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 607)`. -/
def n17_c9_607 : N17Cert where
  r := 9
  l := 607
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 7245546147
  G := [0x400000d3]
  M := [0x25e00000]
  U := [0x4b49247cb689c2177a4a016594fd36]
  V := [0x2a561879c0860446cd24514607e0b9]
  inv := [(3, [0x110])]

set_option maxRecDepth 100000 in
theorem n17_c9_607_ok : n17_chk n17_c9_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 613)`. -/
def n17_c9_613 : N17Cert where
  r := 9
  l := 613
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 896828408
  G := [0x415]
  M := [0x264]
  U := [0x8d0e7075a9]
  V := [0x93c604fe04]
  inv := [(3, [0x1ae])]

set_option maxRecDepth 100000 in
theorem n17_c9_613_ok : n17_chk n17_c9_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 617)`. -/
def n17_c9_617 : N17Cert where
  r := 9
  l := 617
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 28512457123
  G := [0x1000000040000001]
  M := [0x9a0000000100000]
  U := [0x879691100f5890d4fe6861c94511e912e22118ca0a8e34258a2d8f956484]
  V := [0x25d9d56cac6ad8849dfa57253029a1591fe390c03c0cd4609134df628926]
  inv := [(3, [0x66c00000cd])]

set_option maxRecDepth 100000 in
theorem n17_c9_617_ok : n17_chk n17_c9_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 619)`. -/
def n17_c9_619 : N17Cert where
  r := 9
  l := 619
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 7105083217
  G := [0x400000fd]
  M := [0x26a00000]
  U := [0x4022587a3208dc80c9e9209bd41093]
  V := [0x348e78b5aa042015cdb005d465b0b6]
  inv := [(3, [0x122])]

set_option maxRecDepth 100000 in
theorem n17_c9_619_ok : n17_chk n17_c9_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 631)`. -/
def n17_c9_631 : N17Cert where
  r := 9
  l := 631
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 871245347
  G := [0x48a]
  M := [0x276]
  U := [0x130e54dc0e]
  V := [0x884140d256]
  inv := [(3, [0x268])]

set_option maxRecDepth 100000 in
theorem n17_c9_631_ok : n17_chk n17_c9_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 641)`. -/
def n17_c9_641 : N17Cert where
  r := 9
  l := 641
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 27444908026
  G := [0x1000000040000001]
  M := [0xa00000000100000]
  U := [0x19d254c09c9ce6d1d83a92425134274d11e058f772d889805e76de79a8cb]
  V := [0x64d727882a0f13507dec404b76cdc274d116bc4849cf96310d3f9b35a276]
  inv := [(3, [0x6ac00000d5])]

set_option maxRecDepth 100000 in
theorem n17_c9_641_ok : n17_chk n17_c9_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 643)`. -/
def n17_c9_643 : N17Cert where
  r := 9
  l := 643
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6839885710
  G := [0x400000b2]
  M := [0x28200000]
  U := [0x249132245c7fd8524d7f26d3812a38]
  V := [0x734e82865f3a5f930a4c4d594719fc]
  inv := [(3, [0x111])]

set_option maxRecDepth 100000 in
theorem n17_c9_643_ok : n17_chk n17_c9_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 647)`. -/
def n17_c9_647 : N17Cert where
  r := 9
  l := 647
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3398799468
  G := [0x13f001]
  M := [0xa18fc]
  U := [0x3b0930a96a765a0220ca]
  V := [0xc83d6d404331a359905]
  inv := [(3, [0x63c83])]

set_option maxRecDepth 100000 in
theorem n17_c9_647_ok : n17_chk n17_c9_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 653)`. -/
def n17_c9_653 : N17Cert where
  r := 9
  l := 653
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 26940560559
  G := [0x1000000040000001]
  M := [0xa30000000100000]
  U := [0x30d84920a653a841e4441989c9f8ca08c226ec356282748a405e5e60b263]
  V := [0x238cf15d3006e49130ec73d6c746771c81e6bcfe3c66d7345c5c8cb3a214]
  inv := [(3, [0x6cc00000d9])]

set_option maxRecDepth 100000 in
theorem n17_c9_653_ok : n17_chk n17_c9_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 659)`. -/
def n17_c9_659 : N17Cert where
  r := 9
  l := 659
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 26695274726
  G := [0x1000000040000001]
  M := [0xa48000000100000]
  U := [0x89c8c3a5c80012d5fd272891956d020be7d144097a6412fcf310806a1d85]
  V := [0x3be6b4740067d4f5f425292519c9d70bd456983999e4090a7d7d4044d9f7]
  inv := [(3, [0x6dc00000db])]

set_option maxRecDepth 100000 in
theorem n17_c9_659_ok : n17_chk n17_c9_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 661)`. -/
def n17_c9_661 : N17Cert where
  r := 9
  l := 661
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6653625585
  G := [0x40000129]
  M := [0x29400000]
  U := [0x9315f0b9a521cfd7797c284af4b913]
  V := [0x4360b6302f544f7244ba469542048b]
  inv := [(3, [0x21b])]

set_option maxRecDepth 100000 in
theorem n17_c9_661_ok : n17_chk n17_c9_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 673)`. -/
def n17_c9_673 : N17Cert where
  r := 9
  l := 673
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6534987387
  G := [0x40000100]
  M := [0x2a000000]
  U := [0x1848d594ed4725c809127984650d7f]
  V := [0x3e91374a6b51c2e600ec489551856d]
  inv := [(3, [0x135])]

set_option maxRecDepth 100000 in
theorem n17_c9_673_ok : n17_chk n17_c9_673 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 677)`. -/
def n17_c9_677 : N17Cert where
  r := 9
  l := 677
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 25985503759
  G := [0x1000000040000001]
  M := [0xa90000000100000]
  U := [0x11d02909be2560950d006dc6837d6f1c668a18a78dd6b5cd6ea0d6c3b2a0]
  V := [0x91129394e6750d58ea1ba71ce9581e874a14258516a0a8aced3909300a3f]
  inv := [(3, [0x70c00000e1])]

set_option maxRecDepth 100000 in
theorem n17_c9_677_ok : n17_chk n17_c9_677 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 683)`. -/
def n17_c9_683 : N17Cert where
  r := 9
  l := 683
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3219653376
  G := [0x153c01]
  M := [0xaa94f]
  U := [0xa8e84061ef8ad015c0b4]
  V := [0x446936e44e2a9217f642]
  inv := [(3, [0x27557])]

set_option maxRecDepth 100000 in
theorem n17_c9_683_ok : n17_chk n17_c9_683 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 691)`. -/
def n17_c9_691 : N17Cert where
  r := 9
  l := 691
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6364756167
  G := [0x400000fe]
  M := [0x2b200000]
  U := [0x319ad689380767620a9944dbf52200]
  V := [0x17c803b8337b8406042ca98790f214]
  inv := [(3, [0x54])]

set_option maxRecDepth 100000 in
theorem n17_c9_691_ok : n17_chk n17_c9_691 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 701)`. -/
def n17_c9_701 : N17Cert where
  r := 9
  l := 701
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3136980394
  G := [0x102401]
  M := [0xaf009]
  U := [0x5e8da1224d6cd500a953]
  V := [0x6ddb11ba15190ed3dc0e]
  inv := [(3, [0x33ce6])]

set_option maxRecDepth 100000 in
theorem n17_c9_701_ok : n17_chk n17_c9_701 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 709)`. -/
def n17_c9_709 : N17Cert where
  r := 9
  l := 709
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6203168563
  G := [0x400000e4]
  M := [0x2c400000]
  U := [0x415800b86d74c36ae55e2d676a445f]
  V := [0x42a3b8d4b07661342074649ea33579]
  inv := [(3, [0x224])]

set_option maxRecDepth 100000 in
theorem n17_c9_709_ok : n17_chk n17_c9_709 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 719)`. -/
def n17_c9_719 : N17Cert where
  r := 9
  l := 719
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 6116893618
  G := [0x103401]
  M := [0xb380d]
  U := [0x9526e058f60648aab2a3]
  V := [0x83d5e24cff2f8cb19ce4]
  inv := [(3, [0xa5eca])]

set_option maxRecDepth 100000 in
theorem n17_c9_719_ok : n17_chk n17_c9_719 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 727)`. -/
def n17_c9_727 : N17Cert where
  r := 9
  l := 727
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 12099165093
  G := [0x4000011a]
  M := [0x2d600000]
  U := [0x80ac7a60c22cd484005d2da3353278]
  V := [0xc0bd189e78a956a41d26a57608242]
  inv := [(3, [0x242])]

set_option maxRecDepth 100000 in
theorem n17_c9_727_ok : n17_chk n17_c9_727 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 733)`. -/
def n17_c9_733 : N17Cert where
  r := 9
  l := 733
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 12000126907
  G := [0x40000134]
  M := [0x2dc00000]
  U := [0x715942e065501a94ab83a12c90016]
  V := [0x6be99366a55244300a9c8021db580e]
  inv := [(3, [0x66])]

set_option maxRecDepth 100000 in
theorem n17_c9_733_ok : n17_chk n17_c9_733 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 739)`. -/
def n17_c9_739 : N17Cert where
  r := 9
  l := 739
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1487837115
  G := [0x40f]
  M := [0x2e2]
  U := [0x18dca28150]
  V := [0x564d080c5]
  inv := [(3, [0x8b])]

set_option maxRecDepth 100000 in
theorem n17_c9_739_ok : n17_chk n17_c9_739 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 743)`. -/
def n17_c9_743 : N17Cert where
  r := 9
  l := 743
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 23677235592
  G := [0x1000000040000001]
  M := [0xb98000000100000]
  U := [0x35c009a68820cfc6d229a52be089798e6827ccf5795686c446526df85d76]
  V := [0x17a2ed5eb6a852b835382dd9dad48d65758ec0304ae7608a24d3d5cd88]
  inv := [(3, [0x7bc00000f7])]

set_option maxRecDepth 100000 in
theorem n17_c9_743_ok : n17_chk n17_c9_743 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 751)`. -/
def n17_c9_751 : N17Cert where
  r := 9
  l := 751
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 11712507354
  G := [0x40000049]
  M := [0x2ee00000]
  U := [0x8296e2ad6ead9f62d86bab8a3b5808]
  V := [0x650ee2995b0d64480cb57bdfd3e2c8]
  inv := [(3, [0x112])]

set_option maxRecDepth 100000 in
theorem n17_c9_751_ok : n17_chk n17_c9_751 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 757)`. -/
def n17_c9_757 : N17Cert where
  r := 9
  l := 757
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1452459218
  G := [0x454]
  M := [0x2f4]
  U := [0x360477988c]
  V := [0xab5ae3086b]
  inv := [(3, [0x1ef])]

set_option maxRecDepth 100000 in
theorem n17_c9_757_ok : n17_chk n17_c9_757 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 761)`. -/
def n17_c9_761 : N17Cert where
  r := 9
  l := 761
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 46234391707
  G := [0x1000000040000001]
  M := [0xbe0000000100000]
  U := [0x614d67383520c896b69219cc39467d350a0692a742cdd8206c422047aa82]
  V := [0x1dc883dd70579968bccc7056d0eced8243c010cc9e94ab56a13fd580a1ab]
  inv := [(3, [0x7ec00000fd])]

set_option maxRecDepth 100000 in
theorem n17_c9_761_ok : n17_chk n17_c9_761 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 769)`. -/
def n17_c9_769 : N17Cert where
  r := 9
  l := 769
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 11438352435
  G := [0x40000169]
  M := [0x30000000]
  U := [0x77ac588a16ac52a869b2b308537ee2]
  V := [0x2d29d226ce8710822168b7cb642d70]
  inv := [(3, [0x178])]

set_option maxRecDepth 100000 in
theorem n17_c9_769_ok : n17_chk n17_c9_769 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 773)`. -/
def n17_c9_773 : N17Cert where
  r := 9
  l := 773
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 5689581516
  G := [0x10a401]
  M := [0xc1029]
  U := [0xa0ad694d54750820764d]
  V := [0x4157c9a9325089972a0d]
  inv := [(3, [0x355f5])]

set_option maxRecDepth 100000 in
theorem n17_c9_773_ok : n17_chk n17_c9_773 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 787)`. -/
def n17_c9_787 : N17Cert where
  r := 9
  l := 787
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 11176738275
  G := [0x4000017c]
  M := [0x31200000]
  U := [0x405459e222088aade819a6f294170]
  V := [0x85df122c5028aa79c1f24bc412321e]
  inv := [(3, [0x7e])]

set_option maxRecDepth 100000 in
theorem n17_c9_787_ok : n17_chk n17_c9_787 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 797)`. -/
def n17_c9_797 : N17Cert where
  r := 9
  l := 797
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 44146012659
  G := [0x1000000040000001]
  M := [0xc70000000100000]
  U := [0x325906e4af78ab26662978808280944a9aaa5ec7772d44586eabcb579c4b]
  V := [0x6290f138945065bb057b3267640a006216ec04f06a561396384a9713c670]
  inv := [(3, [0x84c0000109])]

set_option maxRecDepth 100000 in
theorem n17_c9_797_ok : n17_chk n17_c9_797 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 809)`. -/
def n17_c9_809 : N17Cert where
  r := 9
  l := 809
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 5436398655
  G := [0x13ac01]
  M := [0xca0eb]
  U := [0xa4a8bb9578b323366da3]
  V := [0xc9d6439804c1f013ac89]
  inv := [(3, [0x31eda])]

set_option maxRecDepth 100000 in
theorem n17_c9_809_ok : n17_chk n17_c9_809 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 811)`. -/
def n17_c9_811 : N17Cert where
  r := 9
  l := 811
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1355748000
  G := [0x40f]
  M := [0x32a]
  U := [0x42e4799e6d]
  V := [0xa571972a9b]
  inv := [(3, [0x2b])]

set_option maxRecDepth 100000 in
theorem n17_c9_811_ok : n17_chk n17_c9_811 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 821)`. -/
def n17_c9_821 : N17Cert where
  r := 9
  l := 821
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 42855508026
  G := [0x1000000040000001]
  M := [0xcd0000000100000]
  U := [0x7d729b82171202764b108c1bf5ad22734e5102373ad7d5ad979e17e41a81]
  V := [0x90ffb3e5db02aa064eb06de82a724c0984b7b09b1d722283f875cc53879]
  inv := [(3, [0x88c0000111])]

set_option maxRecDepth 100000 in
theorem n17_c9_821_ok : n17_chk n17_c9_821 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 823)`. -/
def n17_c9_823 : N17Cert where
  r := 9
  l := 823
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 10687840854
  G := [0x400000af]
  M := [0x33600000]
  U := [0xb33349428a068840a171a8ceebe486]
  V := [0x26b5990f3c371125cc535127399b9]
  inv := [(3, [0x14c])]

set_option maxRecDepth 100000 in
theorem n17_c9_823_ok : n17_chk n17_c9_823 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 827)`. -/
def n17_c9_827 : N17Cert where
  r := 9
  l := 827
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 5318073170
  G := [0x154801]
  M := [0xce952]
  U := [0x4818f6ccbd5a47e4f6c1]
  V := [0x8b8259f127971e075e91]
  inv := [(3, [0xc51b6])]

set_option maxRecDepth 100000 in
theorem n17_c9_827_ok : n17_chk n17_c9_827 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 829)`. -/
def n17_c9_829 : N17Cert where
  r := 9
  l := 829
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2652621539
  G := [0x4bf]
  M := [0x33c]
  U := [0x5125f474b2]
  V := [0xc464a8d5ec]
  inv := [(3, [0x252])]

set_option maxRecDepth 100000 in
theorem n17_c9_829_ok : n17_chk n17_c9_829 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 839)`. -/
def n17_c9_839 : N17Cert where
  r := 9
  l := 839
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 41936081155
  G := [0x1000000040000001]
  M := [0xd18000000100000]
  U := [0x81c9b52acd861fa6c4f961e9f8e567cce51ca4b56390e71ca8400e68ad69]
  V := [0x5dab03d446282ce4f9da27ed7448e724f36ba617972a1c3dda12e8eb3ec7]
  inv := [(3, [0x8bc0000117])]

set_option maxRecDepth 100000 in
theorem n17_c9_839_ok : n17_chk n17_c9_839 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 853)`. -/
def n17_c9_853 : N17Cert where
  r := 9
  l := 853
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 10311949616
  G := [0x400000dd]
  M := [0x35400000]
  U := [0x82b446dc99108dbd225273e7c45d3e]
  V := [0xcd859b56b72db59d8a860ef873f16]
  inv := [(3, [0x49])]

set_option maxRecDepth 100000 in
theorem n17_c9_853_ok : n17_chk n17_c9_853 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 857)`. -/
def n17_c9_857 : N17Cert where
  r := 9
  l := 857
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 41055276650
  G := [0x1000000040000001]
  M := [0xd60000000100000]
  U := [0xb319bc45f13002c747212421a5390e851aa69ed1691560cb449aca39270f]
  V := [0x784d8a4519b55b213ce0628d6341af164e272ada5ba9f01d6d3e2960664c]
  inv := [(3, [0x8ec000011d])]

set_option maxRecDepth 100000 in
theorem n17_c9_857_ok : n17_chk n17_c9_857 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 859)`. -/
def n17_c9_859 : N17Cert where
  r := 9
  l := 859
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 10239922029
  G := [0x40000105]
  M := [0x35a00000]
  U := [0x5e1076708c4080875186cbb4ca52eb]
  V := [0x119e29da6e90cabad60fb567f5119d]
  inv := [(3, [0x293])]

set_option maxRecDepth 100000 in
theorem n17_c9_859_ok : n17_chk n17_c9_859 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 863)`. -/
def n17_c9_863 : N17Cert where
  r := 9
  l := 863
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 5096230025
  G := [0x114001]
  M := [0xd7850]
  U := [0xc51e44b0617ec115ddd1]
  V := [0x6367e3d0a286673a007d]
  inv := [(3, [0x72224])]

set_option maxRecDepth 100000 in
theorem n17_c9_863_ok : n17_chk n17_c9_863 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 877)`. -/
def n17_c9_877 : N17Cert where
  r := 9
  l := 877
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 10029752591
  G := [0x4000011b]
  M := [0x36c00000]
  U := [0xbfafd3891c578a0b3ebd06d51cb8b8]
  V := [0x540c7776903c13a9be11c3015cc323]
  inv := [(3, [0x182])]

set_option maxRecDepth 100000 in
theorem n17_c9_877_ok : n17_chk n17_c9_877 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 881)`. -/
def n17_c9_881 : N17Cert where
  r := 9
  l := 881
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 4992107278
  G := [0x169801]
  M := [0xdc1a6]
  U := [0x35b315467687ce60bd6f]
  V := [0xa2682a64bc043319a25b]
  inv := [(3, [0x88dbe])]

set_option maxRecDepth 100000 in
theorem n17_c9_881_ok : n17_chk n17_c9_881 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 883)`. -/
def n17_c9_883 : N17Cert where
  r := 9
  l := 883
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2490400063
  G := [0x4f2]
  M := [0x372]
  U := [0x196611e97f]
  V := [0x965b3bccc]
  inv := [(3, [0x70])]

set_option maxRecDepth 100000 in
theorem n17_c9_883_ok : n17_chk n17_c9_883 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 887)`. -/
def n17_c9_887 : N17Cert where
  r := 9
  l := 887
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 39666710360
  G := [0x1000000040000001]
  M := [0xdd8000000100000]
  U := [0xc445e0748a86ad70f89fcf66a11d97980dd68a8348c09c8a89140325dee3]
  V := [0x9772029ca078245c4dfda50e41809dcf901a7290ac6ea5dd0dd2afaa0633]
  inv := [(3, [0x93c0000127])]

set_option maxRecDepth 100000 in
theorem n17_c9_887_ok : n17_chk n17_c9_887 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 907)`. -/
def n17_c9_907 : N17Cert where
  r := 9
  l := 907
  f := 3
  K := 70
  k := 10
  s := 44
  mu := 19396015485
  G := [0x40000181]
  M := [0x38a00000]
  U := [0xb746ac05d630146d5a16526ed50656]
  V := [0x9359e6032c730ca8b9ac71320b111a]
  inv := [(3, [0x1ae])]

set_option maxRecDepth 100000 in
theorem n17_c9_907_ok : n17_chk n17_c9_907 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 911)`. -/
def n17_c9_911 : N17Cert where
  r := 9
  l := 911
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 38621703720
  G := [0x1000000040000001]
  M := [0xe38000000100000]
  U := [0xb4dcf816db3cef82d53e975c326d0bcd346778e48ead2b2abe2544e4bb78]
  V := [0x6c50fddcb67155b8f00c3126892936c3c839e81d72f64a94fe350cb020ee]
  inv := [(3, [0x97c000012f])]

set_option maxRecDepth 100000 in
theorem n17_c9_911_ok : n17_chk n17_c9_911 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 919)`. -/
def n17_c9_919 : N17Cert where
  r := 9
  l := 919
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2392843587
  G := [0x45f]
  M := [0x396]
  U := [0x37905979a5]
  V := [0xc2a35e09b2]
  inv := [(3, [0x385])]

set_option maxRecDepth 100000 in
theorem n17_c9_919_ok : n17_chk n17_c9_919 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 929)`. -/
def n17_c9_929 : N17Cert where
  r := 9
  l := 929
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 37873382227
  G := [0x1000000040000001]
  M := [0xe80000000100000]
  U := [0x6e01aa8d2acdceda2d787e2aeb44bad256ac81566e4d75dde5dfccd9c6e8]
  V := [0xd4efa6a93e36987d7281c0eece819dd61bdc0b315179925141a919b0f87d]
  inv := [(3, [0x9ac0000135])]

set_option maxRecDepth 100000 in
theorem n17_c9_929_ok : n17_chk n17_c9_929 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 937)`. -/
def n17_c9_937 : N17Cert where
  r := 9
  l := 937
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2346876474
  G := [0x40d]
  M := [0x3a8]
  U := [0xd00b98c84b]
  V := [0x93b3309679]
  inv := [(3, [0x6b])]

set_option maxRecDepth 100000 in
theorem n17_c9_937_ok : n17_chk n17_c9_937 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 941)`. -/
def n17_c9_941 : N17Cert where
  r := 9
  l := 941
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 74780812092
  G := [0x1000000040000001]
  M := [0xeb0000000100000]
  U := [0x120b965b6f9f9aae0a2cdb4d6ce4c1c4caf2cf5aacac196a4f706851e13f]
  V := [0x60a9864b8d970d843aef003911241520a910d1f1482f7ba0a499785d0f3c]
  inv := [(3, [0x9cc0000139])]

set_option maxRecDepth 100000 in
theorem n17_c9_941_ok : n17_chk n17_c9_941 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 947)`. -/
def n17_c9_947 : N17Cert where
  r := 9
  l := 947
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 74307016028
  G := [0x1000000040000001]
  M := [0xec8000000100000]
  U := [0xea0962febee9a50b04146f3a630c896a726beb75c9d14bc36b81b3be39de]
  V := [0x7c576af8271db928d245ea828dd751bf5dc6c74aa8c4d0608fe6948c5372]
  inv := [(3, [0x9dc000013b])]

set_option maxRecDepth 100000 in
theorem n17_c9_947_ok : n17_chk n17_c9_947 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 953)`. -/
def n17_c9_953 : N17Cert where
  r := 9
  l := 953
  f := 2
  K := 68
  k := 10
  s := 43
  mu := 9229898240
  G := [0x144401]
  M := [0xee111]
  U := [0xe1d21511ab75b15466cc]
  V := [0x1cf2341c913c8bf3b6d9]
  inv := [(3, [0x3f4e2])]

set_option maxRecDepth 100000 in
theorem n17_c9_953_ok : n17_chk n17_c9_953 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 967)`. -/
def n17_c9_967 : N17Cert where
  r := 9
  l := 967
  f := 3
  K := 70
  k := 10
  s := 44
  mu := 18192539860
  G := [0x4000008f]
  M := [0x3c600000]
  U := [0x61f11dbc37c5e5aa7304c19c6671c9]
  V := [0x88908701307fc60b9103698b9cbeb1]
  inv := [(3, [0x2f])]

set_option maxRecDepth 100000 in
theorem n17_c9_967_ok : n17_chk n17_c9_967 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 971)`. -/
def n17_c9_971 : N17Cert where
  r := 9
  l := 971
  f := 2
  K := 68
  k := 10
  s := 43
  mu := 9058798170
  G := [0x11b001]
  M := [0xf286c]
  U := [0x3284bd2e31367122878a]
  V := [0x29a5ea55ac6de21f0ebd]
  inv := [(3, [0x5011f])]

set_option maxRecDepth 100000 in
theorem n17_c9_971_ok : n17_chk n17_c9_971 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 977)`. -/
def n17_c9_977 : N17Cert where
  r := 9
  l := 977
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 72025326692
  G := [0x1000000040000001]
  M := [0xf40000000100000]
  U := [0xa478b09da663ea2be06bb7eade663673e68802761e167a73217d2afc8138]
  V := [0x34b5cb06f5e341170ed3cf6862ea49bda434e51f2e4b4b189fa143b37b6a]
  inv := [(3, [0xa2c0000145])]

set_option maxRecDepth 100000 in
theorem n17_c9_977_ok : n17_chk n17_c9_977 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 983)`. -/
def n17_c9_983 : N17Cert where
  r := 9
  l := 983
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 71585701097
  G := [0x1000000040000001]
  M := [0xf58000000100000]
  U := [0xb235c689ffc6cbe70903c8373c3887b804531a4c7bebff051e3921aeaab2]
  V := [0x5c6c896e34674aa76e4d24948d8462b7a962d33e990758c38b2340f18a88]
  inv := [(3, [0xa3c0000147])]

set_option maxRecDepth 100000 in
theorem n17_c9_983_ok : n17_chk n17_c9_983 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 991)`. -/
def n17_c9_991 : N17Cert where
  r := 9
  l := 991
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2218994204
  G := [0x437]
  M := [0x3de]
  U := [0xbe0f78e933]
  V := [0x858b5a3a8f]
  inv := [(3, [0x124])]

set_option maxRecDepth 100000 in
theorem n17_c9_991_ok : n17_chk n17_c9_991 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 997)`. -/
def n17_c9_997 : N17Cert where
  r := 9
  l := 997
  f := 3
  K := 70
  k := 10
  s := 44
  mu := 17645121409
  G := [0x40000131]
  M := [0x3e400000]
  U := [0x6082c0421cd0b6a1010b6f6cdebf41]
  V := [0xd87b53f325c13a8c7a5d1f4120dc72]
  inv := [(3, [0x65])]

set_option maxRecDepth 100000 in
theorem n17_c9_997_ok : n17_chk n17_c9_997 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1009)`. -/
def n17_c9_1009 : N17Cert where
  r := 9
  l := 1009
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2179408579
  G := [0x43a]
  M := [0x3f0]
  U := [0x3c90571ad0]
  V := [0xb8ede0446f]
  inv := [(3, [0x31d])]

set_option maxRecDepth 100000 in
theorem n17_c9_1009_ok : n17_chk n17_c9_1009 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1013)`. -/
def n17_c9_1013 : N17Cert where
  r := 9
  l := 1013
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 69465690205
  G := [0x1000000040000001]
  M := [0xfd0000000100000]
  U := [0x64f602f4023fa5eb9c7c6b9e618a68b4401fbe20530ec47c5b550e6e1999]
  V := [0x6fdbe2f8fb340c4358271ff41f2fd358334e02d912ef0a163204c25db703]
  inv := [(3, [0xa8c0000151])]

set_option maxRecDepth 100000 in
theorem n17_c9_1013_ok : n17_chk n17_c9_1013 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1019)`. -/
def n17_c9_1019 : N17Cert where
  r := 9
  l := 1019
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 69056667496
  G := [0x1000000040000001]
  M := [0xfe8000000100000]
  U := [0x5bc86d317b4055a2f0bb8d0c85ff2e64378d0a3324b66e9b8f2df8c3a8ae]
  V := [0x9a60df5cf8fa0523cdb189927e870a49d5393dba5da0d093beac3ad46a8b]
  inv := [(3, [0xa9c0000153])]

set_option maxRecDepth 100000 in
theorem n17_c9_1019_ok : n17_chk n17_c9_1019 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1021)`. -/
def n17_c9_1021 : N17Cert where
  r := 9
  l := 1021
  f := 3
  K := 70
  k := 10
  s := 44
  mu := 17230348722
  G := [0x40000171]
  M := [0x3fc00000]
  U := [0x6d3c02e28dcc6b71075bde7822efc3]
  V := [0x2ddd5b932760ad49cd28c4d165a0ba]
  inv := [(3, [0x323])]

set_option maxRecDepth 100000 in
theorem n17_c9_1021_ok : n17_chk n17_c9_1021 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1031)`. -/
def n17_c9_1031 : N17Cert where
  r := 9
  l := 1031
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 136505808299
  G := [0x40000000200000001]
  M := [0x20300000000400000]
  U := [0x6ec2d18d9283b830826b96566465123ab3c43b9b61bb4405d1bd98e5b20410f953]
  V := [0x3d6b1171a7a382951be1cc57800c3998c0c8db0b490927a3c869b147a6d4873929]
  inv := [(3, [0x55e00000157])]

set_option maxRecDepth 100000 in
theorem n17_c9_1031_ok : n17_chk n17_c9_1031 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1033)`. -/
def n17_c9_1033 : N17Cert where
  r := 9
  l := 1033
  f := 3
  K := 70
  k := 11
  s := 45
  mu := 34060379564
  G := [0x2000000c4]
  M := [0x102000000]
  U := [0x1e276154ab38006f0e69f34823cc6e060]
  V := [0x51405c5d8af6b47e84921e7c643d4897d]
  inv := [(3, [0x199])]

set_option maxRecDepth 100000 in
theorem n17_c9_1033_ok : n17_chk n17_c9_1033 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1039)`. -/
def n17_c9_1039 : N17Cert where
  r := 9
  l := 1039
  f := 3
  K := 70
  k := 11
  s := 45
  mu := 33863688248
  G := [0x20000008d]
  M := [0x103800000]
  U := [0x5747ed848b977277894862736ac1193dd]
  V := [0x45ac48593a24fa408148be3ae27c0887f]
  inv := [(3, [0x2e3])]

set_option maxRecDepth 100000 in
theorem n17_c9_1039_ok : n17_chk n17_c9_1039 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1049)`. -/
def n17_c9_1049 : N17Cert where
  r := 9
  l := 1049
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 134163477937
  G := [0x40000000200000001]
  M := [0x20c00000000400000]
  U := [0x10c5545a2d055a3454a98b5b240d57a6f4d874830bbc09c0812b37104aa30009c1]
  V := [0x347f4aa02b34c6497607a61c9e4cb1fc57a535eda8e71e4f01c2af80eaed13225]
  inv := [(3, [0x5760000015d])]

set_option maxRecDepth 100000 in
theorem n17_c9_1049_ok : n17_chk n17_c9_1049 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1051)`. -/
def n17_c9_1051 : N17Cert where
  r := 9
  l := 1051
  f := 3
  K := 70
  k := 11
  s := 45
  mu := 33477042901
  G := [0x2000000b5]
  M := [0x106800000]
  U := [0x754704200a36c2e18fa918477004480f4]
  V := [0x5e6d6d453be5d63551f29239afade50b7]
  inv := [(3, [0x19a])]

set_option maxRecDepth 100000 in
theorem n17_c9_1051_ok : n17_chk n17_c9_1051 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1061)`. -/
def n17_c9_1061 : N17Cert where
  r := 9
  l := 1061
  f := 2
  K := 68
  k := 11
  s := 44
  mu := 16580759703
  G := [0x442801]
  M := [0x212085]
  U := [0x644b07e97b0be6b968b92]
  V := [0x7ea2581f32d6f6c75bda52]
  inv := [(3, [0xeb3f8])]

set_option maxRecDepth 100000 in
theorem n17_c9_1061_ok : n17_chk n17_c9_1061 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1063)`. -/
def n17_c9_1063 : N17Cert where
  r := 9
  l := 1063
  f := 1
  K := 66
  k := 11
  s := 43
  mu := 8274781771
  G := [0x8c9]
  M := [0x426]
  U := [0x59a731259a4]
  V := [0x60a13a0a9b3]
  inv := [(3, [0x72])]

set_option maxRecDepth 100000 in
theorem n17_c9_1063_ok : n17_chk n17_c9_1063 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1069)`. -/
def n17_c9_1069 : N17Cert where
  r := 9
  l := 1069
  f := 3
  K := 70
  k := 11
  s := 45
  mu := 32913350879
  G := [0x200000057]
  M := [0x10b000000]
  U := [0x476944fb23e7b27e0b605c53e5297f3c3]
  V := [0x2ce9e0dc38a1defd82fae653c194c43fa]
  inv := [(3, [0x2e5])]

set_option maxRecDepth 100000 in
theorem n17_c9_1069_ok : n17_chk n17_c9_1069 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1087)`. -/
def n17_c9_1087 : N17Cert where
  r := 9
  l := 1087
  f := 3
  K := 70
  k := 11
  s := 45
  mu := 32368327589
  G := [0x200000102]
  M := [0x10f800000]
  U := [0x7d87f4cda0b35ab0ddda1828e8253a300]
  V := [0x50eeb5e90fe39641dbc02e37c264ea8ef]
  inv := [(3, [0x32a])]

set_option maxRecDepth 100000 in
theorem n17_c9_1087_ok : n17_chk n17_c9_1087 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1091)`. -/
def n17_c9_1091 : N17Cert where
  r := 9
  l := 1091
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 128998614442
  G := [0x40000000200000001]
  M := [0x22100000000400000]
  U := [0x8503ddd33ff4a6ca082bff5aa229b48870eab98fcb9e262ba4cab464304b4e2329]
  V := [0x2bc75c3d98d6a2fc8e443b198c6c2eac34b4e399622d73ec90e00b95f4354e5087]
  inv := [(3, [0x5ae0000016b])]

set_option maxRecDepth 100000 in
theorem n17_c9_1091_ok : n17_chk n17_c9_1091 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1093)`. -/
def n17_c9_1093 : N17Cert where
  r := 9
  l := 1093
  f := 3
  K := 70
  k := 11
  s := 45
  mu := 32190642351
  G := [0x200000098]
  M := [0x111000000]
  U := [0x886215b8aca0d207c319997cca1c5b42f]
  V := [0x56c9f05ac012ac478789437caa70ba2d0]
  inv := [(3, [0x32])]

set_option maxRecDepth 100000 in
theorem n17_c9_1093_ok : n17_chk n17_c9_1093 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1097)`. -/
def n17_c9_1097 : N17Cert where
  r := 9
  l := 1097
  f := 2
  K := 68
  k := 11
  s := 44
  mu := 16036632675
  G := [0x429801]
  M := [0x224053]
  U := [0x16c8c467a3940cf191aa19]
  V := [0x6a8889c18441f00282fa2a]
  inv := [(3, [0x1f1abf])]

set_option maxRecDepth 100000 in
theorem n17_c9_1097_ok : n17_chk n17_c9_1097 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1103)`. -/
def n17_c9_1103 : N17Cert where
  r := 9
  l := 1103
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 127595184366
  G := [0x40000000200000001]
  M := [0x22700000000400000]
  U := [0x3471055c12e69a755b60ef5cca38940cb541070c63150ca7756940e4067d908386]
  V := [0x541d8afb0663e2690faa6270e6e182535b1094bc93e2b60657a8c4372e7cd9bd0]
  inv := [(3, [0x5be0000016f])]

set_option maxRecDepth 100000 in
theorem n17_c9_1103_ok : n17_chk n17_c9_1103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1109)`. -/
def n17_c9_1109 : N17Cert where
  r := 9
  l := 1109
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 126904858752
  G := [0x40000000200000001]
  M := [0x22a00000000400000]
  U := [0x63044965a3f0a653c343ff67804497add158f2973935434fb1323e629e7cc4c8a7]
  V := [0x23e12545b5c0d02786a0b637066c51a7b794bd868c3c46419012902613089560cc]
  inv := [(3, [0x5c600000171])]

set_option maxRecDepth 100000 in
theorem n17_c9_1109_ok : n17_chk n17_c9_1109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 3)`. -/
def n17_c11_3 : N17Cert where
  r := 11
  l := 3
  f := 5
  K := 18
  k := 2
  s := 10
  mu := 342
  G := [0x49a]
  M := [0x225]
  U := [0x2909a905618]
  V := [0x200894a2a5240]
  inv := [(11, [0x144])]

set_option maxRecDepth 100000 in
theorem n17_c11_3_ok : n17_chk n17_c11_3 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 5)`. -/
def n17_c11_5 : N17Cert where
  r := 11
  l := 5
  f := 5
  K := 24
  k := 3
  s := 14
  mu := 3277
  G := [0xa84c]
  M := [0x441b]
  U := [0x6da0a42614e1408911]
  V := [0x48c45146c94d80a36e3]
  inv := [(11, [0x3862])]

set_option maxRecDepth 100000 in
theorem n17_c11_5_ok : n17_chk n17_c11_5 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 7)`. -/
def n17_c11_7 : N17Cert where
  r := 11
  l := 7
  f := 10
  K := 32
  k := 3
  s := 18
  mu := 37450
  G := [0x49249249]
  M := [0x31000000]
  U := [0x2a2d646299b4ad6d5adb32b3434764ea66dd69]
  V := [0x2b8ddaf338d1adaa3632c4211a6adcd6d4e6c0]
  inv := [(11, [0x2b3a2159])]

set_option maxRecDepth 100000 in
theorem n17_c11_7_ok : n17_chk n17_c11_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 13)`. -/
def n17_c11_13 : N17Cert where
  r := 11
  l := 13
  f := 10
  K := 38
  k := 4
  s := 22
  mu := 322639
  G := [0x11111111111]
  M := [0xc100000000]
  U := [0x621ac1b06b671209a8443790262567895067135aabc0038661]
  V := [0x45aa94b66b18baa545a12ba5475c3c926a47804b49bb023c9b]
  inv := [(11, [0x718293a4b5])]

set_option maxRecDepth 100000 in
theorem n17_c11_13_ok : n17_chk n17_c11_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 17)`. -/
def n17_c11_17 : N17Cert where
  r := 11
  l := 17
  f := 10
  K := 40
  k := 5
  s := 24
  mu := 986896
  G := [0x4210842108421]
  M := [0x2010000000000]
  U := [0x18c38c8b7b9e7320cd6042c428216b0eb200251b4615c06e00ce66118c41ce3]
  V := [0xc2021e7539cb690602a5cd1384a2ae063800b3ade3741a6305454948403c85]
  inv := [(11, [0x664b1e121d4d])]

set_option maxRecDepth 100000 in
theorem n17_c11_17_ok : n17_chk n17_c11_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 19)`. -/
def n17_c11_19 : N17Cert where
  r := 11
  l := 19
  f := 10
  K := 42
  k := 5
  s := 25
  mu := 1766023
  G := [0x4210842108421]
  M := [0x2410000000000]
  U := [0x20c7a412041ef31cc5595d032c836018822c0d0424f8858b135e22b1e223120]
  V := [0xc1916257a84043612831f238e41430a590c113414f0bdc454421334e28954c]
  inv := [(11, [0x1858a86f405a6])]

set_option maxRecDepth 100000 in
theorem n17_c11_19_ok : n17_chk n17_c11_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 23)`. -/
def n17_c11_23 : N17Cert where
  r := 11
  l := 23
  f := 1
  K := 32
  k := 5
  s := 20
  mu := 45591
  G := [0x25]
  M := [0x16]
  U := [0x820c30]
  V := [0xc4ad81]
  inv := [(11, [0x13])]

set_option maxRecDepth 100000 in
theorem n17_c11_23_ok : n17_chk n17_c11_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 29)`. -/
def n17_c11_29 : N17Cert where
  r := 11
  l := 29
  f := 10
  K := 46
  k := 5
  s := 27
  mu := 4628198
  G := [0x4210842108421]
  M := [0x3810000000000]
  U := [0x2ea6212c7339802da5d1363c64edaea84c3a9c1bf0eb30c620aeaa2562ddc03]
  V := [0x46c916c3611900513bdc613ddb42beb17eb608ad97600bcbc139502231b4c6]
  inv := [(11, [0x2ad2ea4a15de7])]

set_option maxRecDepth 100000 in
theorem n17_c11_29_ok : n17_chk n17_c11_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 31)`. -/
def n17_c11_31 : N17Cert where
  r := 11
  l := 31
  f := 5
  K := 42
  k := 5
  s := 25
  mu := 1082402
  G := [0x2af053e]
  M := [0x1e55fab]
  U := [0x14a8ba41d5eeccc7a8f19aca2228921d]
  V := [0x12ef5a06b8275f551ccf0321cbc4e2cb]
  inv := [(11, [0xd99a6c])]

set_option maxRecDepth 100000 in
theorem n17_c11_31_ok : n17_chk n17_c11_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 37)`. -/
def n17_c11_37 : N17Cert where
  r := 11
  l := 37
  f := 5
  K := 44
  k := 6
  s := 27
  mu := 3627507
  G := [0x4e901364]
  M := [0x243998cf]
  U := [0x1c21868014e1055017455931808091c379e342]
  V := [0xa05518b0c16a44d331d5a13120055d931d21e]
  inv := [(11, [0x1a51f519])]

set_option maxRecDepth 100000 in
theorem n17_c11_37_ok : n17_chk n17_c11_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 41)`. -/
def n17_c11_41 : N17Cert where
  r := 11
  l := 41
  f := 10
  K := 48
  k := 6
  s := 29
  mu := 13094413
  G := [0x1041041041041041]
  M := [0xa01000000000000]
  U := [0x972509a00e8c36082e06d64d25c19a44d426151b2c411a5de69e09445b81969912104420c]
  V := [0x413126a161a61599e145284730c54e66241d19a6540445464472c931449b60584c5dc696106]
  inv := [(11, [0x68b9561e148374e])]

set_option maxRecDepth 100000 in
theorem n17_c11_41_ok : n17_chk n17_c11_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 43)`. -/
def n17_c11_43 : N17Cert where
  r := 11
  l := 43
  f := 2
  K := 40
  k := 6
  s := 25
  mu := 780336
  G := [0x11c1]
  M := [0xa87]
  U := [0x6c532065634f516]
  V := [0x15a6187c16c0427]
  inv := [(11, [0x4d7])]

set_option maxRecDepth 100000 in
theorem n17_c11_43_ok : n17_chk n17_c11_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 47)`. -/
def n17_c11_47 : N17Cert where
  r := 11
  l := 47
  f := 5
  K := 46
  k := 6
  s := 28
  mu := 5711393
  G := [0x55b8152e]
  M := [0x2e55cb56]
  U := [0x77915e21a0b964081916aab127ee7d2161694]
  V := [0x2b9a052b81980f35a55d3d8a92ae536041344b]
  inv := [(11, [0x88db8c7])]

set_option maxRecDepth 100000 in
theorem n17_c11_47_ok : n17_chk n17_c11_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 53)`. -/
def n17_c11_53 : N17Cert where
  r := 11
  l := 53
  f := 5
  K := 48
  k := 6
  s := 29
  mu := 10129640
  G := [0x4dd01334]
  M := [0x3436acce]
  U := [0x298acc279c47eeb26943b71b8e647a58bafa17]
  V := [0x112d014471256775312d1b34a02715ec22b51d]
  inv := [(11, [0x246ec6e3])]

set_option maxRecDepth 100000 in
theorem n17_c11_53_ok : n17_chk n17_c11_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 59)`. -/
def n17_c11_59 : N17Cert where
  r := 11
  l := 59
  f := 5
  K := 48
  k := 6
  s := 29
  mu := 9099507
  G := [0x48e811fa]
  M := [0x3a235e49]
  U := [0x16dd95e010c867db4da51ab387b162768c5b98]
  V := [0x3408c83658b273ba7d1225db0312755aab3879]
  inv := [(11, [0x375db5f6])]

set_option maxRecDepth 100000 in
theorem n17_c11_59_ok : n17_chk n17_c11_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 61)`. -/
def n17_c11_61 : N17Cert where
  r := 11
  l := 61
  f := 10
  K := 52
  k := 6
  s := 31
  mu := 35204650
  G := [0x1041041041041041]
  M := [0xf01000000000000]
  U := [0x96c6369e4d842a876d5570629b288cea9213e6e57165589dd096bc7250640fcd978d03167ea]
  V := [0x879f18d3a86ede610ce61e44907271737a6a4ec42cec85736ade25eeb35661740de8730cceb]
  inv := [(11, [0x2d686cdc541b9b1])]

set_option maxRecDepth 100000 in
theorem n17_c11_61_ok : n17_chk n17_c11_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 67)`. -/
def n17_c11_67 : N17Cert where
  r := 11
  l := 67
  f := 1
  K := 42
  k := 7
  s := 27
  mu := 2003250
  G := [0x83]
  M := [0x42]
  U := [0x368265eac]
  V := [0x3c80bd59a]
  inv := [(11, [0x32])]

set_option maxRecDepth 100000 in
theorem n17_c11_67_ok : n17_chk n17_c11_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 71)`. -/
def n17_c11_71 : N17Cert where
  r := 11
  l := 71
  f := 5
  K := 50
  k := 7
  s := 31
  mu := 30246249
  G := [0x8f8c04746]
  M := [0x461eea290]
  U := [0x2a684d9272a6118985116c426ade0b709511308ec846]
  V := [0x253a1a12840913bb381d3b804d0c9d0e6da0368f101b]
  inv := [(11, [0x1688ba215])]

set_option maxRecDepth 100000 in
theorem n17_c11_71_ok : n17_chk n17_c11_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 73)`. -/
def n17_c11_73 : N17Cert where
  r := 11
  l := 73
  f := 10
  K := 54
  k := 7
  s := 33
  mu := 117670337
  G := [0x408102040810204081]
  M := [0x240100000000000000]
  U := [
    0x2250a7d7468eb930a6a8060712961b538d508f88ca3bc351454880058a476414c426f1ba88efc68b08c9e88]
  V := [
    0xb8988e0221427de0f2109ac24e347bb5115ca49031b2b70757018080d35584c3b23291eb12904e19743609e]
  inv := [(11, [0x1aa11b0971a0ced393])]

set_option maxRecDepth 100000 in
theorem n17_c11_73_ok : n17_chk n17_c11_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 79)`. -/
def n17_c11_79 : N17Cert where
  r := 11
  l := 79
  f := 10
  K := 54
  k := 7
  s := 33
  mu := 108733350
  G := [0x408102040810204081]
  M := [0x270100000000000000]
  U := [
    0xdca1d304403a09787182d2942d3160e26d142b005e4817e4c0c474661215614c358ab19aa6a1c72a6b39f10]
  V := [
    0x13414a79016362a10e3a78cb56f1251e0cc648182cdab62a295009a8df135c84b0854c844505306bc3099a2c]
  inv := [(11, [0x15876439c9580723a3])]

set_option maxRecDepth 100000 in
theorem n17_c11_79_ok : n17_chk n17_c11_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 83)`. -/
def n17_c11_83 : N17Cert where
  r := 11
  l := 83
  f := 10
  K := 54
  k := 7
  s := 33
  mu := 103493188
  G := [0x408102040810204081]
  M := [0x290100000000000000]
  U := [
    0x2426223d30f67147a3448a6a28efc581488189c95147c757182ab2430c907e0c32c3631b9294810370ea5208]
  V := [
    0x22bb553822a560049880cc7a32e9a2b62c2e7140c5403e642a6927f259404b0560774652b51ab159a4a4ca0e]
  inv := [(11, [0x79e5af25872c95a43])]

set_option maxRecDepth 100000 in
theorem n17_c11_83_ok : n17_chk n17_c11_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 89)`. -/
def n17_c11_89 : N17Cert where
  r := 11
  l := 89
  f := 1
  K := 44
  k := 7
  s := 28
  mu := 3016129
  G := [0x8b]
  M := [0x58]
  U := [0x3e0608a0a]
  V := [0x33941e3af]
  inv := [(11, [0x25])]

set_option maxRecDepth 100000 in
theorem n17_c11_89_ok : n17_chk n17_c11_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 97)`. -/
def n17_c11_97 : N17Cert where
  r := 11
  l := 97
  f := 5
  K := 52
  k := 7
  s := 32
  mu := 44278014
  G := [0x9ec004ee0]
  M := [0x603d16f9f]
  U := [0x18aa490e01cc12946c8edd3a94a0d92f4429d4cfd1c7]
  V := [0x22913c9b62c4a70dbf714187570ea5603c698046594e]
  inv := [(11, [0x17442d116])]

set_option maxRecDepth 100000 in
theorem n17_c11_97_ok : n17_chk n17_c11_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 101)`. -/
def n17_c11_101 : N17Cert where
  r := 11
  l := 101
  f := 10
  K := 56
  k := 7
  s := 34
  mu := 170097715
  G := [0x408102040810204081]
  M := [0x320100000000000000]
  U := [
    0x28d542350dc14d29d5a31501f3a51f589e1655b4e76d3d0049c3e4c51924c8b685f93545e01ea4f3cc061329]
  V := [
    0x29a49578f8d60e6a5b8e7a45165618a7498d64d5f90f2733606dd082413560c410c0a99ad1007b0117b596d0]
  inv := [(11, [0x1b89804a49ba492dad])]

set_option maxRecDepth 100000 in
theorem n17_c11_101_ok : n17_chk n17_c11_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 103)`. -/
def n17_c11_103 : N17Cert where
  r := 11
  l := 103
  f := 5
  K := 52
  k := 7
  s := 32
  mu := 41698712
  G := [0x92cc048e6]
  M := [0x66255f293]
  U := [0x3a40a660e2891a052c917ca9ed701e8f1df527ed83de]
  V := [0x5d4cec2b91ea4bbe9d3ce478ca6ec41638e4d87920b5]
  inv := [(11, [0x322f30bb1])]

set_option maxRecDepth 100000 in
theorem n17_c11_103_ok : n17_chk n17_c11_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 107)`. -/
def n17_c11_107 : N17Cert where
  r := 11
  l := 107
  f := 10
  K := 56
  k := 7
  s := 34
  mu := 160559526
  G := [0x408102040810204081]
  M := [0x350100000000000000]
  U := [
    0x2e950ac0eb09933254a0d87a8c4e29a262a644782f5aac236d08c0f2f458577deccd51da96616e666975ad14]
  V := [
    0x18cbedc3350a20323488ad9e68a0bbb259090c2cbf1b5147c22b090662254aa1b40eb210748ad62b5536e41]
  inv := [(11, [0x221dc2e89d760266a6])]

set_option maxRecDepth 100000 in
theorem n17_c11_107_ok : n17_chk n17_c11_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 109)`. -/
def n17_c11_109 : N17Cert where
  r := 11
  l := 109
  f := 2
  K := 48
  k := 7
  s := 30
  mu := 9850843
  G := [0x4e01]
  M := [0x361c]
  U := [0x701970c0d1acb10a7]
  V := [0x27bea224352748eee4]
  inv := [(11, [0x22a7])]

set_option maxRecDepth 100000 in
theorem n17_c11_109_ok : n17_chk n17_c11_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 113)`. -/
def n17_c11_113 : N17Cert where
  r := 11
  l := 113
  f := 5
  K := 54
  k := 7
  s := 33
  mu := 76017121
  G := [0x8be004570]
  M := [0x7017a378c]
  U := [0x5b5e05267bbb2dbcb80afc00364f215cb8ee6d189c88]
  V := [0x1c5ad5be86e95631063241299a015d10e4d685909ed1]
  inv := [(11, [0x2b805602a])]

set_option maxRecDepth 100000 in
theorem n17_c11_113_ok : n17_chk n17_c11_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 127)`. -/
def n17_c11_127 : N17Cert where
  r := 11
  l := 127
  f := 10
  K := 58
  k := 7
  s := 35
  mu := 270549122
  G := [0x408102040810204081]
  M := [0x3f0100000000000000]
  U := [
    0xa8dcd8b4849462669303e045aa9c61799a6117b843812177365ebc94a63795ccd91639fd031a08a0f55be3b]
  V := [
    0x169c3b38c18f5d0e745f491777fde7bab1e687242c437100f21733da327054e7596f0db252fcb051df6d06ba]
  inv := [(11, [0xbae8b7398b44e6867])]

set_option maxRecDepth 100000 in
theorem n17_c11_127_ok : n17_chk n17_c11_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 131)`. -/
def n17_c11_131 : N17Cert where
  r := 11
  l := 131
  f := 2
  K := 50
  k := 8
  s := 32
  mu := 32786010
  G := [0x10a01]
  M := [0x820a]
  U := [0x270c14810e487b51604b]
  V := [0x19190681072943094440]
  inv := [(11, [0x780a])]

set_option maxRecDepth 100000 in
theorem n17_c11_131_ok : n17_chk n17_c11_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 137)`. -/
def n17_c11_137 : N17Cert where
  r := 11
  l := 137
  f := 5
  K := 56
  k := 8
  s := 35
  mu := 250801010
  G := [0x13b88013a88]
  M := [0x883b50873c]
  U := [0x2e047d84722d5f77064e7e775d3f5c025702682f5f3c786172]
  V := [0xe41025c2f327d70007f3d54254100267d6842760c5263636b]
  inv := [(11, [0x30035c032f])]

set_option maxRecDepth 100000 in
theorem n17_c11_137_ok : n17_chk n17_c11_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 139)`. -/
def n17_c11_139 : N17Cert where
  r := 11
  l := 139
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 988769450
  G := [0x101010101010101010101]
  M := [0x8a010000000000000000]
  U := [
    0x310b531915,
    0x24486f121b092e3388823d745503106e64577d76820755054a6f8331864603646a82195b03685215621b1d4044]
  V := [
    0x506b887e0b,
    0x87284c53277a2b743a35857103155e5d8478000323114a66136f84302e195b58096b4e4878856800326c7d320a]
  inv := [(11, [0x653f197e58320c714b25])]

set_option maxRecDepth 100000 in
theorem n17_c11_139_ok : n17_chk n17_c11_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 149)`. -/
def n17_c11_149 : N17Cert where
  r := 11
  l := 149
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 922409084
  G := [0x101010101010101010101]
  M := [0x94010000000000000000]
  U := [
    0x887b4f4906,
    0x556a743d7192591d717975374f252a6d3f3f2601762b6e0a817e3a71580024761f06342e717387383a23173b31]
  V := [
    0x112b641d81,
    0x936f274c416283332a16570b6663652a4a126c4873043f1b2d8160856488350f82513d17200b89064e181c8f5f]
  inv := [(11, [0x1b36516c870d28435e79])]

set_option maxRecDepth 100000 in
theorem n17_c11_149_ok : n17_chk n17_c11_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 151)`. -/
def n17_c11_151 : N17Cert where
  r := 11
  l := 151
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 910191745
  G := [0x101010101010101010101]
  M := [0x96010000000000000000]
  U := [
    0x1015720d47,
    0x8c4851171571358c07412a747757272b4389704c921487165b591f26064258663f008e5631701e165431466d55]
  V := [
    0x8100345371,
    0x514c96733a5e36593e18898f841c422d520804726e26845d89368e7f5d33704c33911061009269769576525c42]
  inv := [(11, [0x602989521b7b440d6d36])]

set_option maxRecDepth 100000 in
theorem n17_c11_151_ok : n17_chk n17_c11_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 157)`. -/
def n17_c11_157 : N17Cert where
  r := 11
  l := 157
  f := 5
  K := 56
  k := 8
  s := 35
  mu := 218851837
  G := [0x1319c01309c]
  M := [0x9c316e9b32]
  U := [0x51117e1d78546f045a2540257a8e1f8a2190597055998f2276]
  V := [0x213c5c75867e0e202990791c25286b44780b603f9322613704]
  inv := [(11, [0x7b1b3d1b7a])]

set_option maxRecDepth 100000 in
theorem n17_c11_157_ok : n17_chk n17_c11_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 163)`. -/
def n17_c11_163 : N17Cert where
  r := 11
  l := 163
  f := 5
  K := 56
  k := 8
  s := 35
  mu := 210795941
  G := [0x11da2011ca2]
  M := [0xa21d88a11e]
  U := [0x673d7f517e7f563d0e3073375f9c088e435d38575a07741914]
  V := [0x1a250155645c25221d1ca0194c644c0d80829b569306588844]
  inv := [(11, [0x146f5b6f13])]

set_option maxRecDepth 100000 in
theorem n17_c11_163_ok : n17_chk n17_c11_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 167)`. -/
def n17_c11_167 : N17Cert where
  r := 11
  l := 167
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 822987746
  G := [0x101010101010101010101]
  M := [0xa6010000000000000000]
  U := [
    0x5377066014,
    0x435b105a329e7218925711034f090e877f11437b41557461858f4a867b38545125599d76004d8c9c9c5e522a10]
  V := [
    0x2c78a28514,
    0x5a9c13356f2e1d4b2e8f3634901339373f01313b9525572149a5785e5909429d5316314d7b3888738e016a539b]
  inv := [(11, [0x5b0f6a1e792d883c974b])]

set_option maxRecDepth 100000 in
theorem n17_c11_167_ok : n17_chk n17_c11_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 173)`. -/
def n17_c11_173 : N17Cert where
  r := 11
  l := 173
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1588889636
  G := [0x101010101010101010101]
  M := [0xac010000000000000000]
  U := [
    0x431a147f95,
    0x6142748c940365a99e430834353d04050e4a1f8a378c0194485a5f291c4514445eab692dab51862b992b4e8ca9]
  V := [
    0x466f4e0113,
    0x7c3a285812637344045939842da18d8c90173109243f546e621f888462730d235aa36a51231d4026409b996575]
  inv := [(11, [0x6e2f9d5e1f8d4e0f7d3e])]

set_option maxRecDepth 100000 in
theorem n17_c11_173_ok : n17_chk n17_c11_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 179)`. -/
def n17_c11_179 : N17Cert where
  r := 11
  l := 179
  f := 5
  K := 58
  k := 8
  s := 36
  mu := 383907692
  G := [0x146b20145b2]
  M := [0xb2466fb147]
  U := [0x93ad75b25a1299922a6165646b52a91ea51f1a4b8568318324]
  V := [0x7625925818021a0a849a51a9a67f7a8f5d2e3a8209179c6fac]
  inv := [(11, [0x5e3388335d])]

set_option maxRecDepth 100000 in
theorem n17_c11_179_ok : n17_chk n17_c11_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 181)`. -/
def n17_c11_181 : N17Cert where
  r := 11
  l := 181
  f := 5
  K := 58
  k := 8
  s := 36
  mu := 379665618
  G := [0x141b40140b4]
  M := [0xb44176b342]
  U := [0xb341415240b04f4da45b69a77b5f48ac6c427f2c685d564265]
  V := [0x9a4a608c0b33793555b0351311adad459393552a460f360600]
  inv := [(11, [0x5e3289325d])]

set_option maxRecDepth 100000 in
theorem n17_c11_181_ok : n17_chk n17_c11_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 191)`. -/
def n17_c11_191 : N17Cert where
  r := 11
  l := 191
  f := 5
  K := 58
  k := 8
  s := 36
  mu := 359787837
  G := [0x136be0135be]
  M := [0xbe368bbd37]
  U := [0x6820398492659b9466aa90727534a4994f0c672a6eb460b80a]
  V := [0x599a23317f9a5d02b025187216462f298c48182a38bc3d905b]
  inv := [(11, [0xa699b299a5])]

set_option maxRecDepth 100000 in
theorem n17_c11_191_ok : n17_chk n17_c11_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 193)`. -/
def n17_c11_193 : N17Cert where
  r := 11
  l := 193
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1424237860
  G := [0x101010101010101010101]
  M := [0xc0010000000000000000]
  U := [
    0x6f15288d3f,
    0xa874698eba2873b673509b651a6c1cae23b8692ba3a67f756e069081257f5c9115985b5a9530ae697ca4a63b80]
  V := [
    0x756e0b9337,
    0x979829925e0d762b12846da66783b12c584b24a0b14a25ac1a2770a0ba549aa02307b3822c067553bb18229a7d]
  inv := [(11, [0x2346698caf1134577a9d])]

set_option maxRecDepth 100000 in
theorem n17_c11_193_ok : n17_chk n17_c11_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 197)`. -/
def n17_c11_197 : N17Cert where
  r := 11
  l := 197
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 87207458
  G := [0x10901]
  M := [0xc409]
  U := [0xacab3593439365563e6f]
  V := [0x265e7987278007331f1a]
  inv := [(11, [0xb311])]

set_option maxRecDepth 100000 in
theorem n17_c11_197_ok : n17_chk n17_c11_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 199)`. -/
def n17_c11_199 : N17Cert where
  r := 11
  l := 199
  f := 1
  K := 50
  k := 8
  s := 32
  mu := 21582751
  G := [0x10b]
  M := [0xc6]
  U := [0x2e4dbe2bae]
  V := [0x203d6f6a42]
  inv := [(11, [0x74])]

set_option maxRecDepth 100000 in
theorem n17_c11_199_ok : n17_chk n17_c11_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 211)`. -/
def n17_c11_211 : N17Cert where
  r := 11
  l := 211
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1302738896
  G := [0x101010101010101010101]
  M := [0xd2010000000000000000]
  U := [
    0x8102dc704,
    0x1181457cc13e25ad8445b34e7637cdd1685907006e8d29118f1d8f6b64032c264c3842ab072a07d1876ec60f82]
  V := [
    0x1102059517,
    0xb358c29c06220a3fc5b56c1242159930cdbe238abf0e2129524e2b618b432e665b528b95399bbeb2244e3fb872]
  inv := [(11, [0x731386269939ac4cbf5f])]

set_option maxRecDepth 100000 in
theorem n17_c11_211_ok : n17_chk n17_c11_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 223)`. -/
def n17_c11_223 : N17Cert where
  r := 11
  l := 223
  f := 5
  K := 60
  k := 8
  s := 37
  mu := 616318178
  G := [0x132de0131de]
  M := [0xde32afdd33]
  U := [0xc32667ac429d62994b354c429b8230d621bcdcc5b5307bbc63]
  V := [0x1059321f0f6825486b446bc9b27db08cae4e5b41b642792405]
  inv := [(11, [0x90d040d08])]

set_option maxRecDepth 100000 in
theorem n17_c11_223_ok : n17_chk n17_c11_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 227)`. -/
def n17_c11_227 : N17Cert where
  r := 11
  l := 227
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2421831780
  G := [0x101010101010101010101]
  M := [0xe2010000000000000000]
  U := [
    0xaeb95f1357,
    0x7c579fbd7c5805a398c9559593c18a17d33ee01c9bad1d6e576f86b3a5b5123285332d3d8ed052db62283ab46b]
  V := [
    0x24d2c44656,
    0x3d952edb0f048d5230d92e638f1b1e8f136ddb730cb43e0899ab7701337c0e7b467f7c612a021fdd253690db7a]
  inv := [(11, [0xa56729ce905214b97b3d])]

set_option maxRecDepth 100000 in
theorem n17_c11_227_ok : n17_chk n17_c11_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 229)`. -/
def n17_c11_229 : N17Cert where
  r := 11
  l := 229
  f := 5
  K := 60
  k := 8
  s := 37
  mu := 600170103
  G := [0x166e40165e4]
  M := [0xe46681e367]
  U := [0xc93c57ca014848dc9d098eaf4092038595e0245c8ce2d618a5]
  V := [0x916b03b33e99a498d9460d8236c5c25744a8a0bd1f4324ccaa]
  inv := [(11, [0xb9305c30b8])]

set_option maxRecDepth 100000 in
theorem n17_c11_229_ok : n17_chk n17_c11_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 233)`. -/
def n17_c11_233 : N17Cert where
  r := 11
  l := 233
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2359467013
  G := [0x101010101010101010101]
  M := [0xe8010000000000000000]
  U := [
    0x6897df9a1c,
    0x5a04bb021d2a85c84a5d97a513d62bc962b4108f9cc7a0588c5f683fb45a127309a05a280d5e6a71912521767a]
  V := [
    0xc02423d87e,
    0x5f7c6eb0aa855a6408085bd7916e4b7896c852c3348b6ab0003f068861796a0944a587648f388e3fde925bd947]
  inv := [(11, [0x7f15942aa93fbe54d369])]

set_option maxRecDepth 100000 in
theorem n17_c11_233_ok : n17_chk n17_c11_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 239)`. -/
def n17_c11_239 : N17Cert where
  r := 11
  l := 239
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2300233531
  G := [0x101010101010101010101]
  M := [0xee010000000000000000]
  U := [
    0x254bde5e26,
    0xcd423d42e4430a47d7be7914846b4b1709b54c5a9216464bc2860620da84b85d8bb3d83ec11e3e1c611b083e83]
  V := [
    0xb3a858798a,
    0xbbd085c0cb6d6131557012d56c99172fb23b176a89e53b34c664dac2bfbe5424088d452ac0b038428485bba133]
  inv := [(11, [0x9841d9822bc36c15ad56])]

set_option maxRecDepth 100000 in
theorem n17_c11_239_ok : n17_chk n17_c11_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 241)`. -/
def n17_c11_241 : N17Cert where
  r := 11
  l := 241
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 142571529
  G := [0x13f01]
  M := [0xf03f]
  U := [0xa7d0e92a4fb32f3477]
  V := [0x8b3cb218d3026410562c]
  inv := [(11, [0x9858])]

set_option maxRecDepth 100000 in
theorem n17_c11_241_ok : n17_chk n17_c11_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 251)`. -/
def n17_c11_251 : N17Cert where
  r := 11
  l := 251
  f := 5
  K := 60
  k := 8
  s := 37
  mu := 547565552
  G := [0x130fa012ffa]
  M := [0xfa30cdf931]
  U := [0x249c2cf7d20707bba5ddf49dbe949d1cce7102287e079fa65d]
  V := [0x593d870799a03000e81a390f255c61c05b95ad6f1b1a650d0c]
  inv := [(11, [0xd6c3e8c3d5])]

set_option maxRecDepth 100000 in
theorem n17_c11_251_ok : n17_chk n17_c11_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 257)`. -/
def n17_c11_257 : N17Cert where
  r := 11
  l := 257
  f := 5
  K := 60
  k := 9
  s := 38
  mu := 1069563841
  G := [0x26280004c300]
  M := [0x10031285fe63]
  U := [0xb87d9e53c61359fc0adc5d11536de619ddf2ff1424886f032330c630]
  V := [0xda3e2b1bc411c1512c70759d52e2613958f0f83b21540e07abc4f0b3]
  inv := [(11, [0xe46abc9aae3])]

set_option maxRecDepth 100000 in
theorem n17_c11_257_ok : n17_chk n17_c11_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 263)`. -/
def n17_c11_263 : N17Cert where
  r := 11
  l := 263
  f := 2
  K := 56
  k := 9
  s := 36
  mu := 261290787
  G := [0x45e01]
  M := [0x20c2f]
  U := [0x19824280eccc252f2f46aa9]
  V := [0x1624c212b5d29e69bd84a0d]
  inv := [(11, [0x14265])]

set_option maxRecDepth 100000 in
theorem n17_c11_263_ok : n17_chk n17_c11_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 269)`. -/
def n17_c11_269 : N17Cert where
  r := 11
  l := 269
  f := 5
  K := 62
  k := 9
  s := 39
  mu := 2043701911
  G := [0x240860047f0c]
  M := [0x10c2033e1641]
  U := [0x7307a817c0575a70bedf2ca984e3b4abc8c82264b9a088174801bb05]
  V := [0x1e34bc5ba25590dc36ad400fc1ec12a954fa234f0c828eb2a28cbea2]
  inv := [(11, [0x245e2617823])]

set_option maxRecDepth 100000 in
theorem n17_c11_269_ok : n17_chk n17_c11_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 271)`. -/
def n17_c11_271 : N17Cert where
  r := 11
  l := 271
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 8114476958
  G := [0x40201008040201008040201]
  M := [0x21c01000000000000000000]
  U := [
    0x178584639a14f44b8c19506,
    0x564088c71849ec0a865b3201840480999013428a82c8025925c86007be0cac43b89cf0156f3181ca721bd5263c]
  V := [
    0x5ec26905cf04c14959ba7a,
    0x4a849aeb9742c45e6984a809c2652b39581d85ad9f2c04b434d4206101d0cac65b15850857a44baf48527d3008]
  inv := [(11, [0x18a7b18bd958620c3752649])]

set_option maxRecDepth 100000 in
theorem n17_c11_271_ok : n17_chk n17_c11_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 277)`. -/
def n17_c11_277 : N17Cert where
  r := 11
  l := 277
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7938712114
  G := [0x40201008040201008040201]
  M := [0x22801000000000000000000]
  U := [
    0x8c4481ae528e6439a1c806,
    0xe851f2753ca95c8a74200ce87649bc546817c1160114649cce29436ad0808138171deb767108bc935dc41dcac]
  V := [
    0x1f640238583cf1729187a9c,
    0x4aa9c45140f0a1c4aa5b2e574d20a354dcce061cd54201f36dd10c3a954a0da7fc48b2017e35c560f6f415f666]
  inv := [(11, [0x12e19580c9924b71191f67d])]

set_option maxRecDepth 100000 in
theorem n17_c11_277_ok : n17_chk n17_c11_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 281)`. -/
def n17_c11_281 : N17Cert where
  r := 11
  l := 281
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7825705536
  G := [0x40201008040201008040201]
  M := [0x23001000000000000000000]
  U := [
    0x15cbb62920ec2220151b632,
    0x3b914fa4622028e22a5a014aa00693896c9b2dc0478fc0220e2c5b7e3190ca95ba1416cc288f5567d89bdda8fb]
  V := [
    0x12f0f1f2c52714483c93ec7,
    0x202d108bb0ab28d0430316598b42c278ea613aa64c9032b2a010fd7a449f8761235d004d229e04c00091160d07]
  inv := [(11, [0x66664cb31fe19261fd64e5])]

set_option maxRecDepth 100000 in
theorem n17_c11_281_ok : n17_chk n17_c11_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 283)`. -/
def n17_c11_283 : N17Cert where
  r := 11
  l := 283
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7770400197
  G := [0x40201008040201008040201]
  M := [0x23401000000000000000000]
  U := [
    0xd2ef4c8b59e3a621ccb2a7,
    0x112ce24b76d01d16fc2bb214634223443b104ebb898f661418cafc3a88c2c238805da22d6a8ed40053700026f4]
  V := [
    0x190a46ab4490640d94c1a14,
    0x52ad452dc5c9edff04291a1d693728e032264d335520b7cabdfade7ab6c60b81145c150e82b6076a8750b802cb]
  inv := [(11, [0x1684d80a6866e7400659a66])]

set_option maxRecDepth 100000 in
theorem n17_c11_283_ok : n17_chk n17_c11_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 293)`. -/
def n17_c11_293 : N17Cert where
  r := 11
  l := 293
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7505198825
  G := [0x40201008040201008040201]
  M := [0x24801000000000000000000]
  U := [
    0x22a5d428913efa5b3049685,
    0x381c998d92b430e4ee5425a424d2d97460106625dd4172e229ac7d1f05d6c7e4c980d50240bd9827c86b119ceb]
  V := [
    0x23ef88523e1ebd6aacccb14,
    0x5c9ea18af5599da6dc31974064b4d851ce152f129e859480cda22c6382519074f95cac9162ae0a0d4640dc0e3f]
  inv := [(11, [0x1aa851ac29746a0d3bd3e4f])]

set_option maxRecDepth 100000 in
theorem n17_c11_293_ok : n17_chk n17_c11_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 307)`. -/
def n17_c11_307 : N17Cert where
  r := 11
  l := 307
  f := 2
  K := 58
  k := 9
  s := 37
  mu := 447683888
  G := [0x40e01]
  M := [0x26407]
  U := [0x583560b8a46d88bb30d312]
  V := [0xd8ea13119702c6fbee1676]
  inv := [(11, [0x4510])]

set_option maxRecDepth 100000 in
theorem n17_c11_307_ok : n17_chk n17_c11_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 311)`. -/
def n17_c11_311 : N17Cert where
  r := 11
  l := 311
  f := 5
  K := 62
  k := 9
  s := 39
  mu := 1767703582
  G := [0x21f9b0043d36]
  M := [0x1360fc6a6a20]
  U := [0xd82a1f8586d45ac1232c65a7d9ee539c2250ef39a1c08b5519487672]
  V := [0x4958345252c6b9659c9e8cb1598a4030e8749e83b3ca2404e2e42e6d]
  inv := [(11, [0x10475475d503])]

set_option maxRecDepth 100000 in
theorem n17_c11_311_ok : n17_chk n17_c11_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 313)`. -/
def n17_c11_313 : N17Cert where
  r := 11
  l := 313
  f := 5
  K := 62
  k := 9
  s := 39
  mu := 1756408352
  G := [0x2459c0048938]
  M := [0x13822bda6e46]
  U := [0xf88a1c15f326aaad18505d35c32741821818df6c181c4b27dbf48c6b]
  V := [0xca063b8911b7008d4ea50f9ace52005911fc2d72938f6eb13bc84e13]
  inv := [(11, [0x129422510928])]

set_option maxRecDepth 100000 in
theorem n17_c11_313_ok : n17_chk n17_c11_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 317)`. -/
def n17_c11_317 : N17Cert where
  r := 11
  l := 317
  f := 5
  K := 62
  k := 9
  s := 39
  mu := 1734245470
  G := [0x25d9e004b93c]
  M := [0x13c2eb8a765e]
  U := [0x3647999e4c0012c616f0758e89090552dcc2836a001aadc161c1b487]
  V := [0x10e2e330e47e5a28088ba5888cee9d50c1e04760498089210f954e43a]
  inv := [(11, [0x131462611930])]

set_option maxRecDepth 100000 in
theorem n17_c11_317_ok : n17_chk n17_c11_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 331)`. -/
def n17_c11_331 : N17Cert where
  r := 11
  l := 331
  f := 1
  K := 56
  k := 9
  s := 36
  mu := 207611713
  G := [0x226]
  M := [0x14a]
  U := [0x14698b8a66a2]
  V := [0x4e4811a62d3]
  inv := [(11, [0x13a])]

set_option maxRecDepth 100000 in
theorem n17_c11_331_ok : n17_chk n17_c11_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 337)`. -/
def n17_c11_337 : N17Cert where
  r := 11
  l := 337
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 6525291560
  G := [0x40201008040201008040201]
  M := [0x2a001000000000000000000]
  U := [
    0x1230338b70607e3a30c0b2a,
    0x150458b207112c970e890de387174c84702c25d3da1177e1ed0e775bad4ab1d2889950768a4ada2a0872a466c4]
  V := [
    0x71130b2208045873d222fb,
    0xeb5e9d3344a9d051ba5ccc88dba227042eb1cabe622f62a6e84341f8dcec962907a9f446342e843c9cc1c40e3]
  inv := [(11, [0x1ea991ecc9ac7a0f44d6e5b])]

set_option maxRecDepth 100000 in
theorem n17_c11_337_ok : n17_chk n17_c11_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 347)`. -/
def n17_c11_347 : N17Cert where
  r := 11
  l := 347
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 12674485623
  G := [0x40201008040201008040201]
  M := [0x2b401000000000000000000]
  U := [
    0x1bc9e1590db338521d87467,
    0x2c2e82d189e99dc753a38c67a4d09171388393bed7c0e8bad90c1495d0256f62c8a1c44c14496081a492ccf8a5]
  V := [
    0x29f25a71e64048201710b38,
    0x552769b498e03d74635098ca0a42dcbeb2cf8f3d100635f12d42f59215974dd5853158ba7bb56a74b8f4702418]
  inv := [(11, [0x7e7e5ebf2761f2f275b91b])]

set_option maxRecDepth 100000 in
theorem n17_c11_347_ok : n17_chk n17_c11_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 349)`. -/
def n17_c11_349 : N17Cert where
  r := 11
  l := 349
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 12601852468
  G := [0x40201008040201008040201]
  M := [0x2b801000000000000000000]
  U := [
    0x23aa90129a05479640220b6,
    0x7a4c50e8651a7ceaef57bec330d86bb9e0c5a8b88f90d3a90e10de272627304aa90e393124a497ee16730426fb]
  V := [
    0x12bd8e08d5458a8a8a7557,
    0x9dbb69312764f4fa6675be8b52c3297a02e71c27c06ea5a2e0f00719930075c872a8ceb0820d4b2a46653d4a72]
  inv := [(11, [0x1bc5f9eaf87f1d4f07dfa7e])]

set_option maxRecDepth 100000 in
theorem n17_c11_349_ok : n17_chk n17_c11_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 353)`. -/
def n17_c11_353 : N17Cert where
  r := 11
  l := 353
  f := 1
  K := 56
  k := 9
  s := 36
  mu := 194672739
  G := [0x210]
  M := [0x160]
  U := [0xf39b2421298]
  V := [0x13c599347a25]
  inv := [(11, [0x53])]

set_option maxRecDepth 100000 in
theorem n17_c11_353_ok : n17_chk n17_c11_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 359)`. -/
def n17_c11_359 : N17Cert where
  r := 11
  l := 359
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 12250825937
  G := [0x40201008040201008040201]
  M := [0x2cc01000000000000000000]
  U := [
    0x22f580ead4ac62209d17708,
    0x6105db8c1ae8216ae58a8227424933ba084461b3dca5f274c586314347c80c4522f23a6c151106d18099cdb696]
  V := [
    0x704a44a6c1aba351659059,
    0x4e56666da499665f259516a32e444d2272e840bb4745e7db408e631abc96cfc60c516c29783b0bf0cae4cd22ae]
  inv := [(11, [0x20aa320d19c882104958661])]

set_option maxRecDepth 100000 in
theorem n17_c11_359_ok : n17_chk n17_c11_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 367)`. -/
def n17_c11_367 : N17Cert where
  r := 11
  l := 367
  f := 5
  K := 64
  k := 9
  s := 40
  mu := 2995944490
  G := [0x281b7005016e]
  M := [0x16e40bc2da82]
  U := [0x1621a3da5010150422e301b59c926a62bc4c8eaa5b02da3a35ad276af]
  V := [0x12531bfcbf1c2d2eac22065c04c62aa08aad235061442f2254aea0475]
  inv := [(11, [0x165542c95164])]

set_option maxRecDepth 100000 in
theorem n17_c11_367_ok : n17_chk n17_c11_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 373)`. -/
def n17_c11_373 : N17Cert where
  r := 11
  l := 373
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 736938089
  G := [0x4f801]
  M := [0x2e87c]
  U := [0x1aa6ca23cad208112a96103]
  V := [0x1b67ca1441e5491c484e872]
  inv := [(11, [0x952a])]

set_option maxRecDepth 100000 in
theorem n17_c11_373_ok : n17_chk n17_c11_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 379)`. -/
def n17_c11_379 : N17Cert where
  r := 11
  l := 379
  f := 5
  K := 64
  k := 9
  s := 40
  mu := 2901086090
  G := [0x22cbd004577a]
  M := [0x17a16546f22d]
  U := [0x4a8cbbd0ad91228a6d5d4b9804cedb5be57d62218543f3768d565d28]
  V := [0x1030da6cce6f2f00e5d43ba26904dfb2312bc4437d152504b635948f4]
  inv := [(11, [0x13e8fd723f3d])]

set_option maxRecDepth 100000 in
theorem n17_c11_379_ok : n17_chk n17_c11_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 383)`. -/
def n17_c11_383 : N17Cert where
  r := 11
  l := 383
  f := 5
  K := 64
  k := 9
  s := 40
  mu := 2870787540
  G := [0x214bf004277e]
  M := [0x17e0a5b6fa15]
  U := [0x4b1e25516125a5df59870c5d900192f4108137510aa632b06ae079]
  V := [0x220a3a4b0294a3588b083da786f599245da8304ea966c83b183d16c6]
  inv := [(11, [0x6cb0bd6c26b])]

set_option maxRecDepth 100000 in
theorem n17_c11_383_ok : n17_chk n17_c11_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 389)`. -/
def n17_c11_389 : N17Cert where
  r := 11
  l := 389
  f := 5
  K := 64
  k := 9
  s := 40
  mu := 2826508041
  G := [0x2b2c20056384]
  M := [0x1845935706b3]
  U := [0xde7ad8a74b3169e9c6377c836212ab0b5b03461a116093995afd1ef2]
  V := [0x10131199f6f1105b11ee43e9383ea904bc5180b9abf942ef00a061edb]
  inv := [(11, [0x674d0cd3466])]

set_option maxRecDepth 100000 in
theorem n17_c11_389_ok : n17_chk n17_c11_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 397)`. -/
def n17_c11_397 : N17Cert where
  r := 11
  l := 397
  f := 1
  K := 56
  k := 9
  s := 36
  mu := 173096919
  G := [0x204]
  M := [0x18c]
  U := [0x17d22cd102ea]
  V := [0x15a11ba3abf]
  inv := [(11, [0xee])]

set_option maxRecDepth 100000 in
theorem n17_c11_397_ok : n17_chk n17_c11_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 401)`. -/
def n17_c11_401 : N17Cert where
  r := 11
  l := 401
  f := 5
  K := 64
  k := 9
  s := 40
  mu := 2741924259
  G := [0x295c80052990]
  M := [0x1904abfb1e96]
  U := [0x11eb056ee31477a0ec13c77849009eafb76363308a9c0b5360dc5a4de]
  V := [0x14fc2c1c2d126d89473853a5d6402824dfc1b076ae3a70c195a6c4f6b]
  inv := [(11, [0x1b14034501a])]

set_option maxRecDepth 100000 in
theorem n17_c11_401_ok : n17_chk n17_c11_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 409)`. -/
def n17_c11_409 : N17Cert where
  r := 11
  l := 409
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 10753169954
  G := [0x40201008040201008040201]
  M := [0x33001000000000000000000]
  U := [
    0xb078a219d3aba4886dbd31,
    0x6e19c405b66ad292904ec0f2027641b4947d52c1890ef6580ab7015fa585b76563c5df498a129a24f3fa606d5d]
  V := [
    0x2d2383b7e9808abe065782,
    0x725d33082738ff20c87c0b0071552ca5ea5c603641117be4aced6c7546e7eb45b43b0ed41c571345c0dd5ccd87]
  inv := [(11, [0x1be258212a526fa7252e6b9])]

set_option maxRecDepth 100000 in
theorem n17_c11_409_ok : n17_chk n17_c11_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 419)`. -/
def n17_c11_419 : N17Cert where
  r := 11
  l := 419
  f := 1
  K := 58
  k := 9
  s := 37
  mu := 328016596
  G := [0x247]
  M := [0x1a2]
  U := [0xd40230108ae]
  V := [0xb018acab961]
  inv := [(11, [0x40])]

set_option maxRecDepth 100000 in
theorem n17_c11_419_ok : n17_chk n17_c11_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 421)`. -/
def n17_c11_421 : N17Cert where
  r := 11
  l := 421
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 5223333149
  G := [0x224d200447a4]
  M := [0x1a41260f4625]
  U := [0x19fc3b7e73999f4252a1f9eb2d3c4c79a454d1058050661dca886cc1d]
  V := [0x8c51b01a83e1a0815aa9130dd4e720a5c27aae3614d7ba2c4ab2bebd]
  inv := [(11, [0x533e0a4f852])]

set_option maxRecDepth 100000 in
theorem n17_c11_421_ok : n17_chk n17_c11_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 431)`. -/
def n17_c11_431 : N17Cert where
  r := 11
  l := 431
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 20408568498
  G := [0x40201008040201008040201]
  M := [0x35c01000000000000000000]
  U := [
    0x1f8e1984f03026a1c4ea93f,
    0x60abe72488d0b018bf2bd463eba14d25e09a97d18b41ab48a24771131aa875990d815e496b4334073805f95b14]
  V := [
    0x27b7775a74832c6ac319c16,
    0xc14f9f0bc6835e86de17607428a2666b4f7d7b056ce43ce022a48a301422921a33f8362c35e91f20d02bb94770]
  inv := [(11, [0x1d6278913a7275b02730ec3])]

set_option maxRecDepth 100000 in
theorem n17_c11_431_ok : n17_chk n17_c11_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 433)`. -/
def n17_c11_433 : N17Cert where
  r := 11
  l := 433
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 5078575648
  G := [0x22fd80045db0]
  M := [0x1b017e135e30]
  U := [0x33ba08cd271284a5088c7ccd8f917259f15ce24f36e14a06dc6a2ecd]
  V := [0xa4bda9872b98db68915179aaef9a33e114a21a70b8a30ff1551c9ed4]
  inv := [(11, [0x11c68d99a31b])]

set_option maxRecDepth 100000 in
theorem n17_c11_433_ok : n17_chk n17_c11_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 439)`. -/
def n17_c11_439 : N17Cert where
  r := 11
  l := 439
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 626145574
  G := [0x47c01]
  M := [0x36c3e]
  U := [0x66bf9b39e6db498108eaa9]
  V := [0x3173632b2c888364d1e527]
  inv := [(11, [0x6186])]

set_option maxRecDepth 100000 in
theorem n17_c11_439_ok : n17_chk n17_c11_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 443)`. -/
def n17_c11_443 : N17Cert where
  r := 11
  l := 443
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 4963935115
  G := [0x252dd004a3ba]
  M := [0x1ba295af7253]
  U := [0xd375bb335ad866a5f2f09603f60773c92efad06c52d479b440976907]
  V := [0xfe78561f7b0734861d84994c99b262a9a8e038b40d11590cfe36c0aa]
  inv := [(11, [0x1511f2a07d50])]

set_option maxRecDepth 100000 in
theorem n17_c11_443_ok : n17_chk n17_c11_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 449)`. -/
def n17_c11_449 : N17Cert where
  r := 11
  l := 449
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 4897601906
  G := [0x2b8e00056fc0]
  M := [0x1c05c42f7eb9]
  U := [0x5e24111956374303187a7d374f361255bad03766626f2f349591c9a0]
  V := [0xe74bc7c0499660b65cfd5923aec781350f363016a9d6c352f0fee902]
  inv := [(11, [0x73560e55872])]

set_option maxRecDepth 100000 in
theorem n17_c11_449_ok : n17_chk n17_c11_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 457)`. -/
def n17_c11_457 : N17Cert where
  r := 11
  l := 457
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 19247468320
  G := [0x40201008040201008040201]
  M := [0x39001000000000000000000]
  U := [
    0x1c03368a669c616c2d4e8b4,
    0x75ea1e346c639248a166285159154e04963d85c0c8506951eb7734a0182c54f6f5c431c1d0ee42d438f2097516]
  V := [
    0x33188349eb014d3ddaa1e02,
    0x5a946d0659ce499d02c43b7862694aca2189d3940457773dd8096870bc585a3dc44259aa523d90303d21f63f62]
  inv := [(11, [0xa6a67cd333e293e33e4575])]

set_option maxRecDepth 100000 in
theorem n17_c11_457_ok : n17_chk n17_c11_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 461)`. -/
def n17_c11_461 : N17Cert where
  r := 11
  l := 461
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1192528881
  G := [0x47401]
  M := [0x3983a]
  U := [0xa38005be61c1cba6230733]
  V := [0x3524b714c864b91e08b446e]
  inv := [(11, [0x27691])]

set_option maxRecDepth 100000 in
theorem n17_c11_461_ok : n17_chk n17_c11_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 463)`. -/
def n17_c11_463 : N17Cert where
  r := 11
  l := 463
  f := 1
  K := 58
  k := 9
  s := 37
  mu := 296844392
  G := [0x226]
  M := [0x1ce]
  U := [0xe8520674fc9]
  V := [0x5be63c91707]
  inv := [(11, [0x170])]

set_option maxRecDepth 100000 in
theorem n17_c11_463_ok : n17_chk n17_c11_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 467)`. -/
def n17_c11_467 : N17Cert where
  r := 11
  l := 467
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 4708829242
  G := [0x2b4e900567d2]
  M := [0x1d25a487a2b5]
  U := [0x170be4c8dd9b4ee18ff85d8afcf38a8db20c0926ef02b15d87f01d7b6]
  V := [0x787f511189494aca7e87a6c1b515f1fef06cf03cd8e688634a517939]
  inv := [(11, [0xa0034e40c9f])]

set_option maxRecDepth 100000 in
theorem n17_c11_467_ok : n17_chk n17_c11_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 479)`. -/
def n17_c11_479 : N17Cert where
  r := 11
  l := 479
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 18363450986
  G := [0x40201008040201008040201]
  M := [0x3bc01000000000000000000]
  U := [
    0x2c0be6f8b1d2f2d59289471,
    0xb495b1926ea2a630b74ee21ec72ecb2e60a466ad3410a544b3c795dc4b9091e6895189ceae1cb58251e6f2364]
  V := [
    0xf9dccd3954a5d91ecf21cd,
    0x3761dccbfe5f227f37c6670c300bddfd941450276e4875f804c0055383cb91baba4ea11522bba7b53e0c2ebd69]
  inv := [(11, [0xaeae82d73662b413666187])]

set_option maxRecDepth 100000 in
theorem n17_c11_479_ok : n17_chk n17_c11_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 487)`. -/
def n17_c11_487 : N17Cert where
  r := 11
  l := 487
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 4515448164
  G := [0x2aaf300553e6]
  M := [0x1e6554ffcaab]
  U := [0x10a7358ce4ef1a3bacc4a20c4c6e60860cd079db10cc3b4275a2c9a8a]
  V := [0x7433221172ed10552a77a5aec9116643b2cbcd30ec9f5d9bd9def760]
  inv := [(11, [0x1812d300b580])]

set_option maxRecDepth 100000 in
theorem n17_c11_487_ok : n17_chk n17_c11_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 491)`. -/
def n17_c11_491 : N17Cert where
  r := 11
  l := 491
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 17914649740
  G := [0x40201008040201008040201]
  M := [0x3d401000000000000000000]
  U := [
    0x16e18f24b5c87e148c64989,
    0x9fae77c38664efa100a10ad08207f9cdc35da1a956f86e90645fa0318933cc6048c5abbd614e2386bebd4a9053]
  V := [
    0x2da7859377c431d4c2dab3b,
    0x4441ad36c6a2a93c1db83a7cb0e02ee4430b27eff16ea66aac0f189524c79a2a512d9d5e63956d88ecd66cb193]
  inv := [(11, [0x2cadf2cefa70b2166461685])]

set_option maxRecDepth 100000 in
theorem n17_c11_491_ok : n17_chk n17_c11_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 499)`. -/
def n17_c11_499 : N17Cert where
  r := 11
  l := 499
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 4406860232
  G := [0x257f9004adf2]
  M := [0x1f22be7be258]
  U := [0x19bce23d5145987cac9c2a6cb82b850ba243da00b329776af285dfb02]
  V := [0x223ba80b58780cc005db0c5c20d173ac0270cde7aeafe071ad1c6c75]
  inv := [(11, [0x1a8c173705a7])]

set_option maxRecDepth 100000 in
theorem n17_c11_499_ok : n17_chk n17_c11_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 503)`. -/
def n17_c11_503 : N17Cert where
  r := 11
  l := 503
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 17487262470
  G := [0x40201008040201008040201]
  M := [0x3ec01000000000000000000]
  U := [
    0x117d0767873a441bb26ce29,
    0xbb78da46a30878bc0bcb1b56593c8d199e853891a475f92ea7cafe3eda408ef7c56187cdee91740e8079736658]
  V := [
    0x217e75f4c6235a931bc68a8,
    0x6e5f1ac79eada47a39a9b754cd1c03cea8436efba80df538c6a3cad7b3e046edb0f18b72a940d1363c3e2e635a]
  inv := [(11, [0x28089e4c48b79b720b6dab6])]

set_option maxRecDepth 100000 in
theorem n17_c11_503_ok : n17_chk n17_c11_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 509)`. -/
def n17_c11_509 : N17Cert where
  r := 11
  l := 509
  f := 5
  K := 66
  k := 9
  s := 41
  mu := 4320281446
  G := [0x217fe0042dfc]
  M := [0x1fc0bfa3f618]
  U := [0x19327603423228f6a24657fd138e25f5c469f8e5a3064f2d7589d4da2]
  V := [0x1be66583a7c4f093116522e1b631121e9beb54b64abcf240e3ccd8405]
  inv := [(11, [0x14876e89db47])]

set_option maxRecDepth 100000 in
theorem n17_c11_509_ok : n17_chk n17_c11_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 521)`. -/
def n17_c11_521 : N17Cert where
  r := 11
  l := 521
  f := 5
  K := 66
  k := 10
  s := 42
  mu := 8441548006
  G := [0x4288200109e08]
  M := [0x2080a1e381c29]
  U := [0x2a3686d340f93615926123035573b058338af658647e07e68c700614124d8d]
  V := [0x18b79dc3479784d012020c64f15069d3b63c435c99957cd5715795bce673900]
  inv := [(11, [0xf41a57e1a4f3])]

set_option maxRecDepth 100000 in
theorem n17_c11_521_ok : n17_chk n17_c11_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 523)`. -/
def n17_c11_523 : N17Cert where
  r := 11
  l := 523
  f := 10
  K := 70
  k := 10
  s := 44
  mu := 33637067007
  G := [0x10040100401004010040100401]
  M := [0x8280100000000000000000000]
  U := [
    0x14c14309ec1697a5f8f054cdc2fda923587,
    0x3a5fc148c459d442ac66401f87ac987860339dcd4a9df2d6041c09a7ddd0519f16ac4f054817c42c7d47b46831]
  V := [
    0x318570f1240680147574820bb481260e9ea,
    0x57d57030aa6a438558b96018f6fc3f284592bc9a761ee28df05a5663542b5c2072fc2802c775c0781b17a274b5]
  inv := [(11, [0x17cbe4757c76c2f238ed531ab])]

set_option maxRecDepth 100000 in
theorem n17_c11_523_ok : n17_chk n17_c11_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 541)`. -/
def n17_c11_541 : N17Cert where
  r := 11
  l := 541
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 65035807928
  G := [0x10040100401004010040100401]
  M := [0x8700100000000000000000000]
  U := [
    0x6b9181dce34a4277503775c546295d2f48a,
    0x6cd26140fc3096737ca418cef784dc139d22e96b3cdb741ceb164877d4ca402164acfa27c2e1b8075789461d3e]
  V := [
    0x15cfc718d0654f14121a5f10e2f53e4d947,
    0x55da64800d3448c7885e7e5751b5947346a059877a20a21db03cd0141c1b11ccb598d81ad8d3ed8f18c1b1991a]
  inv := [(11, [0x49c3156062624936e8c47acf5])]

set_option maxRecDepth 100000 in
theorem n17_c11_541_ok : n17_chk n17_c11_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 547)`. -/
def n17_c11_547 : N17Cert where
  r := 11
  l := 547
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 64322435263
  G := [0x10040100401004010040100401]
  M := [0x8880100000000000000000000]
  U := [
    0x6d4e67f9f435ddb5f4776991172c1a750ef,
    0x2ad45020591e0750c8e3572167e42b62e0357cd9705860cdd21dda8460d56c4e5681fd151c3494260c8740998e]
  V := [
    0x81895240d4bd3060c2a278065e86725039,
    0x1f4e34d44a06c024e1ab001613ca006c8b36dd7027ce404d855f1452507d8656a1f1bf2610b178de65d0e3fdaa]
  inv := [(11, [0x570957c52a18dbf3e031634c6])]

set_option maxRecDepth 100000 in
theorem n17_c11_547_ok : n17_chk n17_c11_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 557)`. -/
def n17_c11_557 : N17Cert where
  r := 11
  l := 557
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 63167633912
  G := [0x10040100401004010040100401]
  M := [0x8b00100000000000000000000]
  U := [
    0x3541a1b12f4b4b305e1b1cca60f57b28429,
    0x418fc3444b2f13278c8f401cb06037320b46f54a470543c49c0e0152ec693883c4a4474ed63015c980d7356c00]
  V := [
    0x330c42599888d6c519990cd3710092510d8,
    0x2bc9e488fb2e4bd634976bd3f71a010b4e6020e56f1ba2d5fe139ee85463720526582b0014b600b9511db1ed11]
  inv := [(11, [0x654fd195fa588ca0c9c74bc97])]

set_option maxRecDepth 100000 in
theorem n17_c11_557_ok : n17_chk n17_c11_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 563)`. -/
def n17_c11_563 : N17Cert where
  r := 11
  l := 563
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 62494444208
  G := [0x10040100401004010040100401]
  M := [0x8c80100000000000000000000]
  U := [
    0x7bc090783e2016a1a08939c8e1f9cf7355c,
    0x684ee72212474fb0acae2485d6660a5c9fa11c2202d954fe0b719d44bc7d80116614803e9626c80a0ec0e854fe]
  V := [
    0x164a0105e87fdd00c43a871fb871c14e8d1,
    0x369582b416880e81c4be1549f7e4fa57e091262c4c21849858379141d51a205da169b382867400aa28e0574d85]
  inv := [(11, [0x4cc335986666499730cc7fcff])]

set_option maxRecDepth 100000 in
theorem n17_c11_563_ok : n17_chk n17_c11_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 569)`. -/
def n17_c11_569 : N17Cert where
  r := 11
  l := 569
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 61835451826
  G := [0x10040100401004010040100401]
  M := [0x8e00100000000000000000000]
  U := [
    0x24d19790464dc712256d609fd3114e3dd73,
    0x64cb657df97e4856919d3d51739141559ec735440752f791d7404ba184cf404982a46d494496380f146343b03b]
  V := [
    0x6a9a955147761c053cfe77d003c0842d926,
    0x5418d7d8f426d775f8d987877120e0412074d48c6b1a62e0e8321d27253706d4964e24111628d15d0e45273cf2]
  inv := [(11, [0x5a89b8153619dd140833674ce])]

set_option maxRecDepth 100000 in
theorem n17_c11_569_ok : n17_chk n17_c11_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 571)`. -/
def n17_c11_571 : N17Cert where
  r := 11
  l := 571
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3851179082
  G := [0x101001]
  M := [0x8e804]
  U := [0x8b9b42d60114d321b9bc6441a]
  V := [0x5c877301732342581c5f59437]
  inv := [(11, [0x17ddb])]

set_option maxRecDepth 100000 in
theorem n17_c11_571_ok : n17_chk n17_c11_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 577)`. -/
def n17_c11_577 : N17Cert where
  r := 11
  l := 577
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 15244528635
  G := [0x4b9900012e240]
  M := [0x2402e58a8fcba]
  U := [0x1fb769d00101b31cfb6944a5ec0d3591f671631edcc2b973308d71d07073dc5]
  V := [0x1b5031d92584c008e24d989299237f19a4c8851643430c0b798648594845c6b]
  inv := [(11, [0x566854b68455])]

set_option maxRecDepth 100000 in
theorem n17_c11_577_ok : n17_chk n17_c11_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 587)`. -/
def n17_c11_587 : N17Cert where
  r := 11
  l := 587
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 14984826273
  G := [0x51a928014664a]
  M := [0x24a469339251b]
  U := [0x7685949476020595b669fc51033155607b6125f50c041c38105b7703419154]
  V := [0x1b710550910912e897144ca864ef4c5e0140ee1b9ff67ce6284a97d1bd7c118]
  inv := [(11, [0x13e2ddc42dd3d])]

set_option maxRecDepth 100000 in
theorem n17_c11_587_ok : n17_chk n17_c11_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 593)`. -/
def n17_c11_593 : N17Cert where
  r := 11
  l := 593
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3708302286
  G := [0x121001]
  M := [0x94084]
  U := [0x5adb4418853d61952d868eca2]
  V := [0x884365800a27d7220cce82dac]
  inv := [(11, [0x604cf])]

set_option maxRecDepth 100000 in
theorem n17_c11_593_ok : n17_chk n17_c11_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 599)`. -/
def n17_c11_599 : N17Cert where
  r := 11
  l := 599
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 14684629420
  G := [0x4b6958012d656]
  M := [0x2562d9a3954b7]
  U := [0x16f1663625da34b9bb0642c885dc00402024d03ca30605ce104258bc8e75c0f]
  V := [0x1365a8895b9a6381c62197a0d8f92b9db13cb485a4b315295543a4284050d01]
  inv := [(11, [0x210c4100c420])]

set_option maxRecDepth 100000 in
theorem n17_c11_599_ok : n17_chk n17_c11_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 601)`. -/
def n17_c11_601 : N17Cert where
  r := 11
  l := 601
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 58543048401
  G := [0x10040100401004010040100401]
  M := [0x9600100000000000000000000]
  U := [
    0x2108784193660c80b8c40c5d18dd0154e47,
    0x911203ce1a425d06521a6885e3448c3b15a5ec315dd175ed8106d4071a57385075ddde3187a2cc467712089a0b]
  V := [
    0x2c375e5679393d5c0516b19b2d8d080dca,
    0x7420c3d08f6d1e67f54d1d54e7d8cc451660a60a8688346d4a199986a56022e563614330d333645e1b15f1cd11]
  inv := [(11, [0x6d5111b6225f8da0d9eb51ca3])]

set_option maxRecDepth 100000 in
theorem n17_c11_601_ok : n17_chk n17_c11_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 607)`. -/
def n17_c11_607 : N17Cert where
  r := 11
  l := 607
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 57964369175
  G := [0x10040100401004010040100401]
  M := [0x9780100000000000000000000]
  U := [
    0x939d845e0b47d6f18d568184b3fa5691def,
    0x7c9834b920520fd888d110c4290257465cd8864e6bc6924ced9752c5e8545d92328ca383e5052cb2510b17d1d1]
  V := [
    0x1843489515312326cc4f638a27a4da1000b,
    0x4d13474845460507b8d25d9ff8006d941bd416373c1f713d5b8a99278cff935154f211739e08e8257d1f419a4e]
  inv := [(11, [0x52c376086e6e4a57c0dc89d13])]

set_option maxRecDepth 100000 in
theorem n17_c11_607_ok : n17_chk n17_c11_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 613)`. -/
def n17_c11_613 : N17Cert where
  r := 11
  l := 613
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 57397018090
  G := [0x10040100401004010040100401]
  M := [0x9900100000000000000000000]
  U := [
    0x53da6385232890d201270984e6d47e0b206,
    0x2083d46e1c2e4b7189af8142a685641de488e6592ac1861cf2245755d85053e60389b85a62118c18454875e0c2]
  V := [
    0x330b81902a084a35398e379e049c2526c55,
    0x410381814b07c9618d6a2609a9913f0b96c621b61d1eb858775fc98380e667cb75a814132481fe6146016991cf]
  inv := [(11, [0x618a78b54e1bdf5458376f4de])]

set_option maxRecDepth 100000 in
theorem n17_c11_613_ok : n17_chk n17_c11_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 617)`. -/
def n17_c11_617 : N17Cert where
  r := 11
  l := 617
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 891014286
  G := [0x480]
  M := [0x268]
  U := [0x2554220550e4f]
  V := [0xa5474e8999e3]
  inv := [(11, [0x6e])]

set_option maxRecDepth 100000 in
theorem n17_c11_617_ok : n17_chk n17_c11_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 619)`. -/
def n17_c11_619 : N17Cert where
  r := 11
  l := 619
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 14210166434
  G := [0x4539a80114a6a]
  M := [0x26a14e1a9a454]
  U := [0x21f016023f1376dd9f791334488670c029041217a1f225597e94d8ba0a031f8]
  V := [0x5f5565e7a0ca93ccb05a616e20a535926d40c7464a611796a8530f89e0c080]
  inv := [(11, [0xf058070580e])]

set_option maxRecDepth 100000 in
theorem n17_c11_619_ok : n17_chk n17_c11_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 631)`. -/
def n17_c11_631 : N17Cert where
  r := 11
  l := 631
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 13939925551
  G := [0x4a99d8012a276]
  M := [0x2762a5d09d4aa]
  U := [0x66619bb6ed557ec6b550536c55100a52134827595e6812b1c1e4604203f89d]
  V := [0xc83ba26369c858dab3b1fc34d58951fd158901621e8acb66ea5a29c5565c51]
  inv := [(11, [0x586fd676fc57])]

set_option maxRecDepth 100000 in
theorem n17_c11_631_ok : n17_chk n17_c11_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 641)`. -/
def n17_c11_641 : N17Cert where
  r := 11
  l := 641
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 13722454013
  G := [0x510a000143e80]
  M := [0x280441739fd11]
  U := [0x12e50551508510496f5ba5688603354567406f621df3a8403557b3766e98ca2]
  V := [0x10c96004a002696098245f5438e3986126b484749cb3966d170677600a1f12b]
  inv := [(11, [0x18f958c79598e])]

set_option maxRecDepth 100000 in
theorem n17_c11_641_ok : n17_chk n17_c11_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 643)`. -/
def n17_c11_643 : N17Cert where
  r := 11
  l := 643
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 13679771419
  G := [0x51ca080146e82]
  M := [0x28247169a051d]
  U := [0x592860d1d97f2ce687be513da814b81008d02169911ad43051918be30008e0]
  V := [0x8b79dcc7a0c21d8704f44b199157fd704453410c478166e74e7a9a957418c2]
  inv := [(11, [0x6e799787986d])]

set_option maxRecDepth 100000 in
theorem n17_c11_643_ok : n17_chk n17_c11_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 647)`. -/
def n17_c11_647 : N17Cert where
  r := 11
  l := 647
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 13595197871
  G := [0x463a180118a86]
  M := [0x28618e26a1464]
  U := [0xe153041798a2a15ed0c2303b55442e6120586512575d97a3666a8b60d6b0f5]
  V := [0x12089031a0e07820556a5cd4dc236da3a305121b4917c1d1a14861dc333c037]
  inv := [(11, [0x138241df24137])]

set_option maxRecDepth 100000 in
theorem n17_c11_647_ok : n17_chk n17_c11_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 653)`. -/
def n17_c11_653 : N17Cert where
  r := 11
  l := 653
  f := 5
  K := 68
  k := 10
  s := 43
  mu := 13470280280
  G := [0x41aa30010668c]
  M := [0x28c06a75a2c1b]
  U := [0x2605e28c0400ea041881d729058029ce7951f03bcfe9c5c26885b01539111a8]
  V := [0x1a6175ce86a76820f81fc3f70e0e3d04c961655ccb91362481509435ef668db]
  inv := [(11, [0x40699666983f])]

set_option maxRecDepth 100000 in
theorem n17_c11_653_ok : n17_chk n17_c11_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 659)`. -/
def n17_c11_659 : N17Cert where
  r := 11
  l := 659
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3336909341
  G := [0x102801]
  M := [0xa480a]
  U := [0x7a1e733619050c5675d60e1eb]
  V := [0x57468731ae4ed7b3713877c13]
  inv := [(11, [0x97036])]

set_option maxRecDepth 100000 in
theorem n17_c11_659_ok : n17_chk n17_c11_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 661)`. -/
def n17_c11_661 : N17Cert where
  r := 11
  l := 661
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1663406397
  G := [0x403]
  M := [0x294]
  U := [0x766825441a3e]
  V := [0x2d2418b7d4a5]
  inv := [(11, [0xa5])]

set_option maxRecDepth 100000 in
theorem n17_c11_661_ok : n17_chk n17_c11_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 673)`. -/
def n17_c11_673 : N17Cert where
  r := 11
  l := 673
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 52279899092
  G := [0x10040100401004010040100401]
  M := [0xa800100000000000000000000]
  U := [
    0x5b41e6584181d825307108c6667a93821fd,
    0x2f5864c8c892e2e82e716b18c8309797e9049c2e25e88898202709fa49e60989c641599047406e314cd2c4fa8f]
  V := [
    0x7800465d275fa29a45be82084968d165d78,
    0x7355b3516507c0c890bd0816b3725e3c266a293a659a1804821194f2f4ea254816dd2f26c0f5025f504de2bd65]
  inv := [(11, [0x5bc3d6b07a7a4b7898f498d31])]

set_option maxRecDepth 100000 in
theorem n17_c11_673_ok : n17_chk n17_c11_673 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 677)`. -/
def n17_c11_677 : N17Cert where
  r := 11
  l := 677
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 51971007517
  G := [0x10040100401004010040100401]
  M := [0xa900100000000000000000000]
  U := [
    0xc62a1248d5e62b62906a51c94fce3a31bd,
    0x32cee9cdd317c0c5015c41d073cdc3540b07fe0851e1a11cad7e93001aa36ec9c37d1057a58551ea6d63d6a822]
  V := [
    0x6c642142696c64ea850311d0f1f159270c6,
    0x40ada21246fcce5ad360ee9ea4c6264155138e26e5644cd3e22960a69cc87c742057e028fba2e816889b2294f]
  inv := [(11, [0x1ecf65c5ec99c3d2e1336ba29])]

set_option maxRecDepth 100000 in
theorem n17_c11_677_ok : n17_chk n17_c11_677 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 683)`. -/
def n17_c11_683 : N17Cert where
  r := 11
  l := 683
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1609826688
  G := [0x402]
  M := [0x2aa]
  U := [0x7072a03071fe]
  V := [0x1575506303da9]
  inv := [(11, [0x1c7])]

set_option maxRecDepth 100000 in
theorem n17_c11_683_ok : n17_chk n17_c11_683 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 691)`. -/
def n17_c11_691 : N17Cert where
  r := 11
  l := 691
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 25459024667
  G := [0x42eac8010b6b2]
  M := [0x2b20ba87ac42f]
  U := [0x26d81a764f9aa68d0e589f70f995429cd11dee7792549e634ccd37ba0a88976]
  V := [0x2e1e1f9241494691c868b55b5985757f0a0eda8e7a029e38721f9f9101b810]
  inv := [(11, [0x1c051a39519bf])]

set_option maxRecDepth 100000 in
theorem n17_c11_691_ok : n17_chk n17_c11_691 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 701)`. -/
def n17_c11_701 : N17Cert where
  r := 11
  l := 701
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 100383372579
  G := [0x10040100401004010040100401]
  M := [0xaf00100000000000000000000]
  U := [
    0x840e24e2895ae747f917628e5a021f44c12,
    0x4a072520d11c0a8847417e1d6158867656092262acae1b9234488b321fe8e95aa86a7444c14705c20db739c41]
  V := [
    0x8aebc81553801724ae0d5a25e8dc9c2ca3e,
    0x746815b16e8bd78516489b2271853600e3585e8e97d4856c9e3786e1613190cd8338a530a0463053862179d91b]
  inv := [(11, [0x6f8bf9f57e1fe3d4f83f7f4fe])]

set_option maxRecDepth 100000 in
theorem n17_c11_701_ok : n17_chk n17_c11_701 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 709)`. -/
def n17_c11_709 : N17Cert where
  r := 11
  l := 709
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 24812674252
  G := [0x54cb100152ec4]
  M := [0x2c45317bb0d4d]
  U := [0x213059cf641b28084125587451b92398e970f21a22a2ed3b87e4c0d85a41130]
  V := [0x1db381a72e6249a2712d1ba285f5afd0f8a5cbac0093197e90d5a7ce972cc2e]
  inv := [(11, [0x1bfa78dfa79be])]

set_option maxRecDepth 100000 in
theorem n17_c11_709_ok : n17_chk n17_c11_709 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 719)`. -/
def n17_c11_719 : N17Cert where
  r := 11
  l := 719
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 24467574471
  G := [0x51bb380146ace]
  M := [0x2ce46db6b351c]
  U := [0xd97ae5c196c9088075e13e6965816e153329828965470dd14ce604c7308e86]
  V := [0x1d12264c4a23a52ab921a917806f385b6376069710f654054722f7123101685]
  inv := [(11, [0x2c15496054ac0])]

set_option maxRecDepth 100000 in
theorem n17_c11_719_ok : n17_chk n17_c11_719 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 727)`. -/
def n17_c11_727 : N17Cert where
  r := 11
  l := 727
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1512395637
  G := [0x441]
  M := [0x2d6]
  U := [0x29205ac558942]
  V := [0x2d108d8974e30]
  inv := [(11, [0xb])]

set_option maxRecDepth 100000 in
theorem n17_c11_727_ok : n17_chk n17_c11_727 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 733)`. -/
def n17_c11_733 : N17Cert where
  r := 11
  l := 733
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 96001015250
  G := [0x10040100401004010040100401]
  M := [0xb700100000000000000000000]
  U := [
    0x6d6628147d9799710ec83cd6348c7b64e0f,
    0x2217794099210c80097da35922324700d26238ad31d194f83d15058356d9b4274a1ca1972ad4c8db25a750e9a4]
  V := [
    0x7653e68cee56d9fb442aa74916d0e728d0d,
    0xd15e93a1e4561b54c0743e94716341ed2890d8f8be10b1dc929d2e6881e8edcd77c9f4589b428fa7126a46643]
  inv := [(11, [0x8554d2169a7490a10a5763cc7])]

set_option maxRecDepth 100000 in
theorem n17_c11_733_ok : n17_chk n17_c11_733 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 739)`. -/
def n17_c11_739 : N17Cert where
  r := 11
  l := 739
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 95221575342
  G := [0x10040100401004010040100401]
  M := [0xb880100000000000000000000]
  U := [
    0x89d0715a1636eca4d52291870aac1791e78,
    0xa96027929f2c0905a21ba80583b16d47e0947e053fd58374f09f4cb799c038273a5cecb820a329ee7104736dca]
  V := [
    0xa6a9b43e8a19c4c151778651b902dc9cc33,
    0xaaa84b14ca8b6da90a9e4fdeb8a0d57341970e56042bd845cfa55c36b96290a0c2dde69f63f6999039e68199da]
  inv := [(11, [0x64c4375886864c99710ca7d4f])]

set_option maxRecDepth 100000 in
theorem n17_c11_739_ok : n17_chk n17_c11_739 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 743)`. -/
def n17_c11_743 : N17Cert where
  r := 11
  l := 743
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 94708942366
  G := [0x10040100401004010040100401]
  M := [0xb980100000000000000000000]
  U := [
    0x9d6d3b15400c89401ed8e96f3ae0b11291,
    0x584bd8698d6597d05109b12791a8802da777a26a742c2620502ec659fd396c22a928829326e2cc7b668542be9d]
  V := [
    0x9f8e88fde71f508250eb2421a208687d17e,
    0x648d45149db7d56164106c6d9aa67f0e6296ea730550c5b0f65e54145a062cc147960b791f2031a7164844711e]
  inv := [(11, [0x21d0e6561ca8c43329517625f])]

set_option maxRecDepth 100000 in
theorem n17_c11_743_ok : n17_chk n17_c11_743 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 751)`. -/
def n17_c11_751 : N17Cert where
  r := 11
  l := 751
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 23425014707
  G := [0x4c8bb80131eee]
  M := [0x2ee32229bb4c9]
  U := [0xf6b75e3864ff85d99ba95f4f68b9d2407b27bb5530a980558482b44ae0f6dd]
  V := [0x343bc8f4bdbe9fee5726040bea2ae65515dc002e73a759c5d5272665219e35]
  inv := [(11, [0x2cf51d6751ece])]

set_option maxRecDepth 100000 in
theorem n17_c11_751_ok : n17_chk n17_c11_751 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 757)`. -/
def n17_c11_757 : N17Cert where
  r := 11
  l := 757
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 23239347483
  G := [0x43ebd0010f6f4]
  M := [0x2f40fab9bcc3f]
  U := [0x26f3ba602d8f09b519b492b4a4bb5310234d3f5280f810fc6e4672267c51180]
  V := [0x20a9190356084444c9b0313f08f26095085695f5f13189f6f16611a089ed6e]
  inv := [(11, [0x507c9a27c84f])]

set_option maxRecDepth 100000 in
theorem n17_c11_757_ok : n17_chk n17_c11_757 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 761)`. -/
def n17_c11_761 : N17Cert where
  r := 11
  l := 761
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 92468783414
  G := [0x10040100401004010040100401]
  M := [0xbe00100000000000000000000]
  U := [
    0x968974d20eb11a03669e8f5e4ac9d7ae66d,
    0x5cd17b3675b5c2a23a3798aad61c63420c727a5fb5d2351aaf1c0df004c809ca37f6450fa7501c62386f8a0987]
  V := [
    0x6f976b9a0071c98438088e0067181e420e7,
    0x882db999e32dc2b4422a07df292de06763482192a45fc6302d600e395dce9260d0893311d65652c226607591f7]
  inv := [(11, [0x67c457908a8a4cf9b914acd59])]

set_option maxRecDepth 100000 in
theorem n17_c11_761_ok : n17_chk n17_c11_761 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 769)`. -/
def n17_c11_769 : N17Cert where
  r := 11
  l := 769
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 5719176218
  G := [0x110001]
  M := [0xc0040]
  U := [0x501586b5d01fa4995a0c5f26f]
  V := [0x4186b4a6288652f6ecf51c47a]
  inv := [(11, [0x7d50b])]

set_option maxRecDepth 100000 in
theorem n17_c11_769_ok : n17_chk n17_c11_769 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 773)`. -/
def n17_c11_773 : N17Cert where
  r := 11
  l := 773
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 22758326061
  G := [0x4bbc10012eb04]
  M := [0x3042ee4cc0cbc]
  U := [0x2e966c9e504e7ad50b6e0125c4542ce40365c75669d02624136870ba807f4d2]
  V := [0x16caced37ad9b5c27b4390470d484ac718f68c941017febd2d137a889fab53a]
  inv := [(11, [0x13b7609d7613a])]

set_option maxRecDepth 100000 in
theorem n17_c11_773_ok : n17_chk n17_c11_773 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 787)`. -/
def n17_c11_787 : N17Cert where
  r := 11
  l := 787
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 89413906198
  G := [0x10040100401004010040100401]
  M := [0xc480100000000000000000000]
  U := [
    0x28017bb135b5d2d034b4388c354228bd816,
    0x34e5e39ac54262f650043795095a96c15f694a3a7042c7230d8d0b68241e34ad1701e21aad09aeebb6aa40edf4]
  V := [
    0x946caa960fa10441de6f29c1ba6d6b86710,
    0x8c900b89184715d0051e58017a62b001231c2095570ed9759e141708991a58999536b0b65e960a06bc51967499]
  inv := [(11, [0x23d1e6b63cb2c47359657d283])]

set_option maxRecDepth 100000 in
theorem n17_c11_787_ok : n17_chk n17_c11_787 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 797)`. -/
def n17_c11_797 : N17Cert where
  r := 11
  l := 797
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 22073006330
  G := [0x4ebc70013ab1c]
  M := [0x31c3ae34c6cec]
  U := [0x1c5361bf7b5c3244b94d69a4eeb3369838e9344f44c66309780da81e4d99249]
  V := [0x14f555b17a50bac4e75d44f20d5b88d6805a855c03f9b903b92e74981648c59]
  inv := [(11, [0x104c5210c5103])]

set_option maxRecDepth 100000 in
theorem n17_c11_797_ok : n17_chk n17_c11_797 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 809)`. -/
def n17_c11_809 : N17Cert where
  r := 11
  l := 809
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 86982378465
  G := [0x10040100401004010040100401]
  M := [0xca00100000000000000000000]
  U := [
    0xb46283c64d5ad5e9e8b6c8703c7e1cb20ca,
    0x4b5ce3994373cf4341c7780f53158b93175886819c12a56cf0a8497c56bd96f27729d55af1264273b3cd86edd1]
  V := [
    0x3451fa84ba2c6a19293e7d95d61d9593ebb,
    0xc49d9aacc3694ee750131bc2791a40972ab0bc5074b0a9c1ccc38e25ee6d7d9f9a92efa8958275e409cd098242]
  inv := [(11, [0x24d266e64cb7c493716f80a95])]

set_option maxRecDepth 100000 in
theorem n17_c11_809_ok : n17_chk n17_c11_809 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 811)`. -/
def n17_c11_811 : N17Cert where
  r := 11
  l := 811
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 86767871983
  G := [0x10040100401004010040100401]
  M := [0xca80100000000000000000000]
  U := [
    0xa81aa519013cb1a09a38825a37494d5d88d,
    0xd9d4b6179fd64ad4ab3ec0d8dc8517cf77acd01715f30a0580cf3a4ab02e192291417d639bc722aadcf43077]
  V := [
    0x74e4c92e06d2192f5222f9462261483d6d,
    0x984156b0fc898ae322be2a71c141e9a5993b1e7b1cf007b9a9c730aaf91ab02396393531e2e6ce45698c64fa21]
  inv := [(11, [0x810ddb85ba24e975c04993526])]

set_option maxRecDepth 100000 in
theorem n17_c11_811_ok : n17_chk n17_c11_811 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 821)`. -/
def n17_c11_821 : N17Cert where
  r := 11
  l := 821
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 85711016051
  G := [0x10040100401004010040100401]
  M := [0xcd00100000000000000000000]
  U := [
    0x191585ea3c4b26160d5a45a7079cb2958bb,
    0xd6b2cb9977c50c6106e9e9f02de4c19e6e873319112927a4e9d8007d85fc83274ba499943f350825a1c930cac]
  V := [
    0x10dc110b000f81630d279de0c31c5862c38,
    0x463089f9ff3ef055b5aebf6357f0df98cfcb2327369e942d370f04b62e565daea0b2370de571fe995b5f5b02c2]
  inv := [(11, [0x95575256ea8292a12a9f6fcdf])]

set_option maxRecDepth 100000 in
theorem n17_c11_821_ok : n17_chk n17_c11_821 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 823)`. -/
def n17_c11_823 : N17Cert where
  r := 11
  l := 823
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 21375681707
  G := [0x571cd8015c336]
  M := [0x3365c5c8cd572]
  U := [0x21126e4c6a9b740e52a29cf94419307217babd535e338e01af124777272c9fe]
  V := [0x322986388c22021c5c8c8225105e9aa31b4232a21d2b86a6435c659f29a2ec6]
  inv := [(11, [0x431902119042])]

set_option maxRecDepth 100000 in
theorem n17_c11_823_ok : n17_chk n17_c11_823 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 827)`. -/
def n17_c11_827 : N17Cert where
  r := 11
  l := 827
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 85089170711
  G := [0x10040100401004010040100401]
  M := [0xce80100000000000000000000]
  U := [
    0x518558a8a851a5dbbcd8a600e225980fcc0,
    0xa2222b66428e5cba96c7ae15526e91bc57d159f6640444f920a621189f25471cb4f91c1007d3223b0456391aa7]
  V := [
    0x2d176ba097aed21a2c7c4c5b25fa6dac120,
    0xa56920e0290df336c71d9558349100a48cf60118094b89d2ff8c477a85919d5ec5f022866a89d6688ce2159f2c]
  inv := [(11, [0x70c4b83896964e1a912cbbd77])]

set_option maxRecDepth 100000 in
theorem n17_c11_827_ok : n17_chk n17_c11_827 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 829)`. -/
def n17_c11_829 : N17Cert where
  r := 11
  l := 829
  f := 5
  K := 70
  k := 10
  s := 44
  mu := 21220972310
  G := [0x470cf0011bf3c]
  M := [0x33c1c2cfcec71]
  U := [0x1ce9ceb702b19020cb29d6c14aafa9b0dc76b83f6784932a661177f04c9512b]
  V := [0x1a1d05c98e8234ee99bcc189e76c159fa9a8eb316e49ee3cd68b98cf2358c7]
  inv := [(11, [0xab40055400aa])]

set_option maxRecDepth 100000 in
theorem n17_c11_829_ok : n17_chk n17_c11_829 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 839)`. -/
def n17_c11_839 : N17Cert where
  r := 11
  l := 839
  f := 5
  K := 72
  k := 10
  s := 45
  mu := 41936081155
  G := [0x497d180125b46]
  M := [0x34625eb2d1498]
  U := [0xb390813910625291f3aa5a7717774d7bcf5d111080b2f32594cab9f0597826]
  V := [0x2cecf971629f80a50d98976144ae7fd28b41cf8bb2a1a6b16a887584e983eab]
  inv := [(11, [0x1e5b5cf2b5de4])]

set_option maxRecDepth 100000 in
theorem n17_c11_839_ok : n17_chk n17_c11_839 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 853)`. -/
def n17_c11_853 : N17Cert where
  r := 11
  l := 853
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 82495596926
  G := [0x10040100401004010040100401]
  M := [0xd500100000000000000000000]
  U := [
    0x1ff36784cd2b9e4c184fa8ab82b5303c98d,
    0xa490bbd08bc1ef87b8081ba1c598a48f8e002e240770a595e82f86ad2efd0cdf36f87d2a92d9c9c5571de240ba]
  V := [
    0x973103aaec5c9459d9eb3e9129ceae9b880,
    0x48a262ecae5da998a52c1a2650ca905f616b2e587b4e180c7f3bf1871201a2a4c955584f6b3d0cb60b30f09f33]
  inv := [(11, [0x26d367466cc1c4d3a18387ab9])]

set_option maxRecDepth 100000 in
theorem n17_c11_853_ok : n17_chk n17_c11_853 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 857)`. -/
def n17_c11_857 : N17Cert where
  r := 11
  l := 857
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 5131909582
  G := [0x125001]
  M := [0xd6094]
  U := [0x339538886b7a23098da127d43]
  V := [0x78c1cc931e1f99f64c2c20ab0]
  inv := [(11, [0xcc427])]

set_option maxRecDepth 100000 in
theorem n17_c11_857_ok : n17_chk n17_c11_857 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 859)`. -/
def n17_c11_859 : N17Cert where
  r := 11
  l := 859
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2559980508
  G := [0x442]
  M := [0x35a]
  U := [0x21cc143844b51]
  V := [0xe6d5ab8cb50e]
  inv := [(11, [0x1f4])]

set_option maxRecDepth 100000 in
theorem n17_c11_859_ok : n17_chk n17_c11_859 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 863)`. -/
def n17_c11_863 : N17Cert where
  r := 11
  l := 863
  f := 5
  K := 72
  k := 10
  s := 45
  mu := 40769840196
  G := [0x536d78014d75e]
  M := [0x35e4da2bd7537]
  U := [0x2f42f49554a250ec69b107e9f5bb2588f6392d464ad5f9ae195b67c601849e1]
  V := [0x34c99c4974c5254069b299f974adbab063a884c69c15feac58ddf73acdc80f5]
  inv := [(11, [0x20fc5907c5a0e])]

set_option maxRecDepth 100000 in
theorem n17_c11_863_ok : n17_chk n17_c11_863 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 877)`. -/
def n17_c11_877 : N17Cert where
  r := 11
  l := 877
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 160476041455
  G := [0x10040100401004010040100401]
  M := [0xdb00100000000000000000000]
  U := [
    0x2d558833824acd7087bccb3656b33d36b9,
    0x64f67d4a5440dc01e3337b9120d2a1b60ed581c19689b0e91633ab5d54ce962ad90e30765cc56d65d9e42c048c]
  V := [
    0xb84d3b04c28fb0f1a8fe580d6bd292836a0,
    0x640db38d82cf5977794e8f1c108eb6522ae5328523f1e44b13891c9ac1d404f5750762518fd67da11acb4c081e]
  inv := [(11, [0x8b8efc75de27ecd6384f9f53e])]

set_option maxRecDepth 100000 in
theorem n17_c11_877_ok : n17_chk n17_c11_877 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 881)`. -/
def n17_c11_881 : N17Cert where
  r := 11
  l := 881
  f := 1
  K := 64
  k := 10
  s := 41
  mu := 2496053639
  G := [0x4d7]
  M := [0x370]
  U := [0x1da9d9a84c43a]
  V := [0x343749d549b4c]
  inv := [(11, [0x16b])]

set_option maxRecDepth 100000 in
theorem n17_c11_881_ok : n17_chk n17_c11_881 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 883)`. -/
def n17_c11_883 : N17Cert where
  r := 11
  l := 883
  f := 5
  K := 72
  k := 10
  s := 45
  mu := 39846401007
  G := [0x48fdc80123b72]
  M := [0x37223ee6dc490]
  U := [0xb6cf43a9f4cf2b57616481925f0d6e9b67f529434216d745ecf0d6eee7ef55]
  V := [0x10ab50069e97e1614869b630ec75c2b2f1fe85b71aa2b4adc30d415c569e325]
  inv := [(11, [0x15b820ad8215a])]

set_option maxRecDepth 100000 in
theorem n17_c11_883_ok : n17_chk n17_c11_883 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 887)`. -/
def n17_c11_887 : N17Cert where
  r := 11
  l := 887
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 158666841438
  G := [0x10040100401004010040100401]
  M := [0xdd80100000000000000000000]
  U := [
    0xbd9200d53f6e0ddddb5253c20bfdd59df10,
    0x27ea90f7116bb57b4e4c49ee1b24330a84a37607435e04e65182d9544b60d9480c81e217a8130c545bee581993]
  V := [
    0x2986d0431e38aab8a8663a0cc5fc26bb618,
    0xa26af8727f91f0c95124a1abd61dff79aea6843b8b42f304e42d060095f12d9361d56d2ee42329e017455a76e0]
  inv := [(11, [0xa1593287268d142142d578cf1])]

set_option maxRecDepth 100000 in
theorem n17_c11_887_ok : n17_chk n17_c11_887 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 907)`. -/
def n17_c11_907 : N17Cert where
  r := 11
  l := 907
  f := 5
  K := 72
  k := 10
  s := 45
  mu := 38792030969
  G := [0x561e28015838a]
  M := [0x38a5862ce2562]
  U := [0x2094d41e8a8a0c44245a1a500b3c21783b2ace7186437b43ce16f7582c57c2f]
  V := [0x26079090cac425e4ab45f66436090e2ba0c50f44c7101d8141a4b5ec6b17700]
  inv := [(11, [0xe555c7255ce4])]

set_option maxRecDepth 100000 in
theorem n17_c11_907_ok : n17_chk n17_c11_907 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 3)`. -/
def n17_c13_3 : N17Cert where
  r := 13
  l := 3
  f := 3
  K := 18
  k := 2
  s := 10
  mu := 342
  G := [0x4a]
  M := [0x22]
  U := [0x1068440a6]
  V := [0x2598996a6]
  inv := [(13, [0x14])]

set_option maxRecDepth 100000 in
theorem n17_c13_3_ok : n17_chk n17_c13_3 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 5)`. -/
def n17_c13_5 : N17Cert where
  r := 13
  l := 5
  f := 4
  K := 24
  k := 3
  s := 14
  mu := 3277
  G := [0x1309]
  M := [0x85c]
  U := [0x6826d48240da8d4259]
  V := [0x29a60c50c600648249]
  inv := [(13, [0x659])]

set_option maxRecDepth 100000 in
theorem n17_c13_5_ok : n17_chk n17_c13_5 = true := by decide +kernel

/-- The certificates of this file. -/
def n17_tab01 : List N17Cert :=
  [n17_c5_29, n17_c9_5, n17_c9_7, n17_c9_11, n17_c9_13, n17_c9_17, n17_c9_19, n17_c9_23,
   n17_c9_29, n17_c9_31, n17_c9_37, n17_c9_41, n17_c9_43, n17_c9_47, n17_c9_53, n17_c9_59,
   n17_c9_61, n17_c9_67, n17_c9_71, n17_c9_73, n17_c9_79, n17_c9_83, n17_c9_89, n17_c9_97,
   n17_c9_101, n17_c9_103, n17_c9_107, n17_c9_109, n17_c9_113, n17_c9_127, n17_c9_131,
   n17_c9_137, n17_c9_139, n17_c9_149, n17_c9_151, n17_c9_157, n17_c9_163, n17_c9_167,
   n17_c9_173, n17_c9_179, n17_c9_181, n17_c9_191, n17_c9_193, n17_c9_197, n17_c9_199,
   n17_c9_211, n17_c9_223, n17_c9_227, n17_c9_229, n17_c9_233, n17_c9_239, n17_c9_241,
   n17_c9_251, n17_c9_257, n17_c9_263, n17_c9_269, n17_c9_271, n17_c9_277, n17_c9_281,
   n17_c9_283, n17_c9_293, n17_c9_307, n17_c9_311, n17_c9_313, n17_c9_317, n17_c9_331,
   n17_c9_337, n17_c9_347, n17_c9_349, n17_c9_353, n17_c9_359, n17_c9_367, n17_c9_373,
   n17_c9_379, n17_c9_383, n17_c9_389, n17_c9_397, n17_c9_401, n17_c9_409, n17_c9_419,
   n17_c9_421, n17_c9_431, n17_c9_433, n17_c9_439, n17_c9_443, n17_c9_449, n17_c9_457,
   n17_c9_461, n17_c9_463, n17_c9_467, n17_c9_479, n17_c9_487, n17_c9_491, n17_c9_499,
   n17_c9_503, n17_c9_509, n17_c9_521, n17_c9_523, n17_c9_541, n17_c9_547, n17_c9_557,
   n17_c9_563, n17_c9_569, n17_c9_571, n17_c9_577, n17_c9_587, n17_c9_593, n17_c9_599,
   n17_c9_601, n17_c9_607, n17_c9_613, n17_c9_617, n17_c9_619, n17_c9_631, n17_c9_641,
   n17_c9_643, n17_c9_647, n17_c9_653, n17_c9_659, n17_c9_661, n17_c9_673, n17_c9_677,
   n17_c9_683, n17_c9_691, n17_c9_701, n17_c9_709, n17_c9_719, n17_c9_727, n17_c9_733,
   n17_c9_739, n17_c9_743, n17_c9_751, n17_c9_757, n17_c9_761, n17_c9_769, n17_c9_773,
   n17_c9_787, n17_c9_797, n17_c9_809, n17_c9_811, n17_c9_821, n17_c9_823, n17_c9_827,
   n17_c9_829, n17_c9_839, n17_c9_853, n17_c9_857, n17_c9_859, n17_c9_863, n17_c9_877,
   n17_c9_881, n17_c9_883, n17_c9_887, n17_c9_907, n17_c9_911, n17_c9_919, n17_c9_929,
   n17_c9_937, n17_c9_941, n17_c9_947, n17_c9_953, n17_c9_967, n17_c9_971, n17_c9_977,
   n17_c9_983, n17_c9_991, n17_c9_997, n17_c9_1009, n17_c9_1013, n17_c9_1019, n17_c9_1021,
   n17_c9_1031, n17_c9_1033, n17_c9_1039, n17_c9_1049, n17_c9_1051, n17_c9_1061, n17_c9_1063,
   n17_c9_1069, n17_c9_1087, n17_c9_1091, n17_c9_1093, n17_c9_1097, n17_c9_1103, n17_c9_1109,
   n17_c11_3, n17_c11_5, n17_c11_7, n17_c11_13, n17_c11_17, n17_c11_19, n17_c11_23, n17_c11_29,
   n17_c11_31, n17_c11_37, n17_c11_41, n17_c11_43, n17_c11_47, n17_c11_53, n17_c11_59,
   n17_c11_61, n17_c11_67, n17_c11_71, n17_c11_73, n17_c11_79, n17_c11_83, n17_c11_89,
   n17_c11_97, n17_c11_101, n17_c11_103, n17_c11_107, n17_c11_109, n17_c11_113, n17_c11_127,
   n17_c11_131, n17_c11_137, n17_c11_139, n17_c11_149, n17_c11_151, n17_c11_157, n17_c11_163,
   n17_c11_167, n17_c11_173, n17_c11_179, n17_c11_181, n17_c11_191, n17_c11_193, n17_c11_197,
   n17_c11_199, n17_c11_211, n17_c11_223, n17_c11_227, n17_c11_229, n17_c11_233, n17_c11_239,
   n17_c11_241, n17_c11_251, n17_c11_257, n17_c11_263, n17_c11_269, n17_c11_271, n17_c11_277,
   n17_c11_281, n17_c11_283, n17_c11_293, n17_c11_307, n17_c11_311, n17_c11_313, n17_c11_317,
   n17_c11_331, n17_c11_337, n17_c11_347, n17_c11_349, n17_c11_353, n17_c11_359, n17_c11_367,
   n17_c11_373, n17_c11_379, n17_c11_383, n17_c11_389, n17_c11_397, n17_c11_401, n17_c11_409,
   n17_c11_419, n17_c11_421, n17_c11_431, n17_c11_433, n17_c11_439, n17_c11_443, n17_c11_449,
   n17_c11_457, n17_c11_461, n17_c11_463, n17_c11_467, n17_c11_479, n17_c11_487, n17_c11_491,
   n17_c11_499, n17_c11_503, n17_c11_509, n17_c11_521, n17_c11_523, n17_c11_541, n17_c11_547,
   n17_c11_557, n17_c11_563, n17_c11_569, n17_c11_571, n17_c11_577, n17_c11_587, n17_c11_593,
   n17_c11_599, n17_c11_601, n17_c11_607, n17_c11_613, n17_c11_617, n17_c11_619, n17_c11_631,
   n17_c11_641, n17_c11_643, n17_c11_647, n17_c11_653, n17_c11_659, n17_c11_661, n17_c11_673,
   n17_c11_677, n17_c11_683, n17_c11_691, n17_c11_701, n17_c11_709, n17_c11_719, n17_c11_727,
   n17_c11_733, n17_c11_739, n17_c11_743, n17_c11_751, n17_c11_757, n17_c11_761, n17_c11_769,
   n17_c11_773, n17_c11_787, n17_c11_797, n17_c11_809, n17_c11_811, n17_c11_821, n17_c11_823,
   n17_c11_827, n17_c11_829, n17_c11_839, n17_c11_853, n17_c11_857, n17_c11_859, n17_c11_863,
   n17_c11_877, n17_c11_881, n17_c11_883, n17_c11_887, n17_c11_907, n17_c13_3, n17_c13_5]

set_option maxRecDepth 100000 in
theorem n17_tab01_ok : n17_AllOk n17_tab01 :=
  n17_allOk_cons n17_c5_29_ok <| n17_allOk_cons n17_c9_5_ok <| n17_allOk_cons n17_c9_7_ok <|
    n17_allOk_cons n17_c9_11_ok <| n17_allOk_cons n17_c9_13_ok <| n17_allOk_cons n17_c9_17_ok <|
    n17_allOk_cons n17_c9_19_ok <| n17_allOk_cons n17_c9_23_ok <| n17_allOk_cons n17_c9_29_ok <|
    n17_allOk_cons n17_c9_31_ok <| n17_allOk_cons n17_c9_37_ok <| n17_allOk_cons n17_c9_41_ok <|
    n17_allOk_cons n17_c9_43_ok <| n17_allOk_cons n17_c9_47_ok <| n17_allOk_cons n17_c9_53_ok <|
    n17_allOk_cons n17_c9_59_ok <| n17_allOk_cons n17_c9_61_ok <| n17_allOk_cons n17_c9_67_ok <|
    n17_allOk_cons n17_c9_71_ok <| n17_allOk_cons n17_c9_73_ok <| n17_allOk_cons n17_c9_79_ok <|
    n17_allOk_cons n17_c9_83_ok <| n17_allOk_cons n17_c9_89_ok <| n17_allOk_cons n17_c9_97_ok <|
    n17_allOk_cons n17_c9_101_ok <| n17_allOk_cons n17_c9_103_ok <| n17_allOk_cons n17_c9_107_ok
    <| n17_allOk_cons n17_c9_109_ok <| n17_allOk_cons n17_c9_113_ok <| n17_allOk_cons
    n17_c9_127_ok <| n17_allOk_cons n17_c9_131_ok <| n17_allOk_cons n17_c9_137_ok <|
    n17_allOk_cons n17_c9_139_ok <| n17_allOk_cons n17_c9_149_ok <| n17_allOk_cons n17_c9_151_ok
    <| n17_allOk_cons n17_c9_157_ok <| n17_allOk_cons n17_c9_163_ok <| n17_allOk_cons
    n17_c9_167_ok <| n17_allOk_cons n17_c9_173_ok <| n17_allOk_cons n17_c9_179_ok <|
    n17_allOk_cons n17_c9_181_ok <| n17_allOk_cons n17_c9_191_ok <| n17_allOk_cons n17_c9_193_ok
    <| n17_allOk_cons n17_c9_197_ok <| n17_allOk_cons n17_c9_199_ok <| n17_allOk_cons
    n17_c9_211_ok <| n17_allOk_cons n17_c9_223_ok <| n17_allOk_cons n17_c9_227_ok <|
    n17_allOk_cons n17_c9_229_ok <| n17_allOk_cons n17_c9_233_ok <| n17_allOk_cons n17_c9_239_ok
    <| n17_allOk_cons n17_c9_241_ok <| n17_allOk_cons n17_c9_251_ok <| n17_allOk_cons
    n17_c9_257_ok <| n17_allOk_cons n17_c9_263_ok <| n17_allOk_cons n17_c9_269_ok <|
    n17_allOk_cons n17_c9_271_ok <| n17_allOk_cons n17_c9_277_ok <| n17_allOk_cons n17_c9_281_ok
    <| n17_allOk_cons n17_c9_283_ok <| n17_allOk_cons n17_c9_293_ok <| n17_allOk_cons
    n17_c9_307_ok <| n17_allOk_cons n17_c9_311_ok <| n17_allOk_cons n17_c9_313_ok <|
    n17_allOk_cons n17_c9_317_ok <| n17_allOk_cons n17_c9_331_ok <| n17_allOk_cons n17_c9_337_ok
    <| n17_allOk_cons n17_c9_347_ok <| n17_allOk_cons n17_c9_349_ok <| n17_allOk_cons
    n17_c9_353_ok <| n17_allOk_cons n17_c9_359_ok <| n17_allOk_cons n17_c9_367_ok <|
    n17_allOk_cons n17_c9_373_ok <| n17_allOk_cons n17_c9_379_ok <| n17_allOk_cons n17_c9_383_ok
    <| n17_allOk_cons n17_c9_389_ok <| n17_allOk_cons n17_c9_397_ok <| n17_allOk_cons
    n17_c9_401_ok <| n17_allOk_cons n17_c9_409_ok <| n17_allOk_cons n17_c9_419_ok <|
    n17_allOk_cons n17_c9_421_ok <| n17_allOk_cons n17_c9_431_ok <| n17_allOk_cons n17_c9_433_ok
    <| n17_allOk_cons n17_c9_439_ok <| n17_allOk_cons n17_c9_443_ok <| n17_allOk_cons
    n17_c9_449_ok <| n17_allOk_cons n17_c9_457_ok <| n17_allOk_cons n17_c9_461_ok <|
    n17_allOk_cons n17_c9_463_ok <| n17_allOk_cons n17_c9_467_ok <| n17_allOk_cons n17_c9_479_ok
    <| n17_allOk_cons n17_c9_487_ok <| n17_allOk_cons n17_c9_491_ok <| n17_allOk_cons
    n17_c9_499_ok <| n17_allOk_cons n17_c9_503_ok <| n17_allOk_cons n17_c9_509_ok <|
    n17_allOk_cons n17_c9_521_ok <| n17_allOk_cons n17_c9_523_ok <| n17_allOk_cons n17_c9_541_ok
    <| n17_allOk_cons n17_c9_547_ok <| n17_allOk_cons n17_c9_557_ok <| n17_allOk_cons
    n17_c9_563_ok <| n17_allOk_cons n17_c9_569_ok <| n17_allOk_cons n17_c9_571_ok <|
    n17_allOk_cons n17_c9_577_ok <| n17_allOk_cons n17_c9_587_ok <| n17_allOk_cons n17_c9_593_ok
    <| n17_allOk_cons n17_c9_599_ok <| n17_allOk_cons n17_c9_601_ok <| n17_allOk_cons
    n17_c9_607_ok <| n17_allOk_cons n17_c9_613_ok <| n17_allOk_cons n17_c9_617_ok <|
    n17_allOk_cons n17_c9_619_ok <| n17_allOk_cons n17_c9_631_ok <| n17_allOk_cons n17_c9_641_ok
    <| n17_allOk_cons n17_c9_643_ok <| n17_allOk_cons n17_c9_647_ok <| n17_allOk_cons
    n17_c9_653_ok <| n17_allOk_cons n17_c9_659_ok <| n17_allOk_cons n17_c9_661_ok <|
    n17_allOk_cons n17_c9_673_ok <| n17_allOk_cons n17_c9_677_ok <| n17_allOk_cons n17_c9_683_ok
    <| n17_allOk_cons n17_c9_691_ok <| n17_allOk_cons n17_c9_701_ok <| n17_allOk_cons
    n17_c9_709_ok <| n17_allOk_cons n17_c9_719_ok <| n17_allOk_cons n17_c9_727_ok <|
    n17_allOk_cons n17_c9_733_ok <| n17_allOk_cons n17_c9_739_ok <| n17_allOk_cons n17_c9_743_ok
    <| n17_allOk_cons n17_c9_751_ok <| n17_allOk_cons n17_c9_757_ok <| n17_allOk_cons
    n17_c9_761_ok <| n17_allOk_cons n17_c9_769_ok <| n17_allOk_cons n17_c9_773_ok <|
    n17_allOk_cons n17_c9_787_ok <| n17_allOk_cons n17_c9_797_ok <| n17_allOk_cons n17_c9_809_ok
    <| n17_allOk_cons n17_c9_811_ok <| n17_allOk_cons n17_c9_821_ok <| n17_allOk_cons
    n17_c9_823_ok <| n17_allOk_cons n17_c9_827_ok <| n17_allOk_cons n17_c9_829_ok <|
    n17_allOk_cons n17_c9_839_ok <| n17_allOk_cons n17_c9_853_ok <| n17_allOk_cons n17_c9_857_ok
    <| n17_allOk_cons n17_c9_859_ok <| n17_allOk_cons n17_c9_863_ok <| n17_allOk_cons
    n17_c9_877_ok <| n17_allOk_cons n17_c9_881_ok <| n17_allOk_cons n17_c9_883_ok <|
    n17_allOk_cons n17_c9_887_ok <| n17_allOk_cons n17_c9_907_ok <| n17_allOk_cons n17_c9_911_ok
    <| n17_allOk_cons n17_c9_919_ok <| n17_allOk_cons n17_c9_929_ok <| n17_allOk_cons
    n17_c9_937_ok <| n17_allOk_cons n17_c9_941_ok <| n17_allOk_cons n17_c9_947_ok <|
    n17_allOk_cons n17_c9_953_ok <| n17_allOk_cons n17_c9_967_ok <| n17_allOk_cons n17_c9_971_ok
    <| n17_allOk_cons n17_c9_977_ok <| n17_allOk_cons n17_c9_983_ok <| n17_allOk_cons
    n17_c9_991_ok <| n17_allOk_cons n17_c9_997_ok <| n17_allOk_cons n17_c9_1009_ok <|
    n17_allOk_cons n17_c9_1013_ok <| n17_allOk_cons n17_c9_1019_ok <| n17_allOk_cons
    n17_c9_1021_ok <| n17_allOk_cons n17_c9_1031_ok <| n17_allOk_cons n17_c9_1033_ok <|
    n17_allOk_cons n17_c9_1039_ok <| n17_allOk_cons n17_c9_1049_ok <| n17_allOk_cons
    n17_c9_1051_ok <| n17_allOk_cons n17_c9_1061_ok <| n17_allOk_cons n17_c9_1063_ok <|
    n17_allOk_cons n17_c9_1069_ok <| n17_allOk_cons n17_c9_1087_ok <| n17_allOk_cons
    n17_c9_1091_ok <| n17_allOk_cons n17_c9_1093_ok <| n17_allOk_cons n17_c9_1097_ok <|
    n17_allOk_cons n17_c9_1103_ok <| n17_allOk_cons n17_c9_1109_ok <| n17_allOk_cons
    n17_c11_3_ok <| n17_allOk_cons n17_c11_5_ok <| n17_allOk_cons n17_c11_7_ok <| n17_allOk_cons
    n17_c11_13_ok <| n17_allOk_cons n17_c11_17_ok <| n17_allOk_cons n17_c11_19_ok <|
    n17_allOk_cons n17_c11_23_ok <| n17_allOk_cons n17_c11_29_ok <| n17_allOk_cons n17_c11_31_ok
    <| n17_allOk_cons n17_c11_37_ok <| n17_allOk_cons n17_c11_41_ok <| n17_allOk_cons
    n17_c11_43_ok <| n17_allOk_cons n17_c11_47_ok <| n17_allOk_cons n17_c11_53_ok <|
    n17_allOk_cons n17_c11_59_ok <| n17_allOk_cons n17_c11_61_ok <| n17_allOk_cons n17_c11_67_ok
    <| n17_allOk_cons n17_c11_71_ok <| n17_allOk_cons n17_c11_73_ok <| n17_allOk_cons
    n17_c11_79_ok <| n17_allOk_cons n17_c11_83_ok <| n17_allOk_cons n17_c11_89_ok <|
    n17_allOk_cons n17_c11_97_ok <| n17_allOk_cons n17_c11_101_ok <| n17_allOk_cons
    n17_c11_103_ok <| n17_allOk_cons n17_c11_107_ok <| n17_allOk_cons n17_c11_109_ok <|
    n17_allOk_cons n17_c11_113_ok <| n17_allOk_cons n17_c11_127_ok <| n17_allOk_cons
    n17_c11_131_ok <| n17_allOk_cons n17_c11_137_ok <| n17_allOk_cons n17_c11_139_ok <|
    n17_allOk_cons n17_c11_149_ok <| n17_allOk_cons n17_c11_151_ok <| n17_allOk_cons
    n17_c11_157_ok <| n17_allOk_cons n17_c11_163_ok <| n17_allOk_cons n17_c11_167_ok <|
    n17_allOk_cons n17_c11_173_ok <| n17_allOk_cons n17_c11_179_ok <| n17_allOk_cons
    n17_c11_181_ok <| n17_allOk_cons n17_c11_191_ok <| n17_allOk_cons n17_c11_193_ok <|
    n17_allOk_cons n17_c11_197_ok <| n17_allOk_cons n17_c11_199_ok <| n17_allOk_cons
    n17_c11_211_ok <| n17_allOk_cons n17_c11_223_ok <| n17_allOk_cons n17_c11_227_ok <|
    n17_allOk_cons n17_c11_229_ok <| n17_allOk_cons n17_c11_233_ok <| n17_allOk_cons
    n17_c11_239_ok <| n17_allOk_cons n17_c11_241_ok <| n17_allOk_cons n17_c11_251_ok <|
    n17_allOk_cons n17_c11_257_ok <| n17_allOk_cons n17_c11_263_ok <| n17_allOk_cons
    n17_c11_269_ok <| n17_allOk_cons n17_c11_271_ok <| n17_allOk_cons n17_c11_277_ok <|
    n17_allOk_cons n17_c11_281_ok <| n17_allOk_cons n17_c11_283_ok <| n17_allOk_cons
    n17_c11_293_ok <| n17_allOk_cons n17_c11_307_ok <| n17_allOk_cons n17_c11_311_ok <|
    n17_allOk_cons n17_c11_313_ok <| n17_allOk_cons n17_c11_317_ok <| n17_allOk_cons
    n17_c11_331_ok <| n17_allOk_cons n17_c11_337_ok <| n17_allOk_cons n17_c11_347_ok <|
    n17_allOk_cons n17_c11_349_ok <| n17_allOk_cons n17_c11_353_ok <| n17_allOk_cons
    n17_c11_359_ok <| n17_allOk_cons n17_c11_367_ok <| n17_allOk_cons n17_c11_373_ok <|
    n17_allOk_cons n17_c11_379_ok <| n17_allOk_cons n17_c11_383_ok <| n17_allOk_cons
    n17_c11_389_ok <| n17_allOk_cons n17_c11_397_ok <| n17_allOk_cons n17_c11_401_ok <|
    n17_allOk_cons n17_c11_409_ok <| n17_allOk_cons n17_c11_419_ok <| n17_allOk_cons
    n17_c11_421_ok <| n17_allOk_cons n17_c11_431_ok <| n17_allOk_cons n17_c11_433_ok <|
    n17_allOk_cons n17_c11_439_ok <| n17_allOk_cons n17_c11_443_ok <| n17_allOk_cons
    n17_c11_449_ok <| n17_allOk_cons n17_c11_457_ok <| n17_allOk_cons n17_c11_461_ok <|
    n17_allOk_cons n17_c11_463_ok <| n17_allOk_cons n17_c11_467_ok <| n17_allOk_cons
    n17_c11_479_ok <| n17_allOk_cons n17_c11_487_ok <| n17_allOk_cons n17_c11_491_ok <|
    n17_allOk_cons n17_c11_499_ok <| n17_allOk_cons n17_c11_503_ok <| n17_allOk_cons
    n17_c11_509_ok <| n17_allOk_cons n17_c11_521_ok <| n17_allOk_cons n17_c11_523_ok <|
    n17_allOk_cons n17_c11_541_ok <| n17_allOk_cons n17_c11_547_ok <| n17_allOk_cons
    n17_c11_557_ok <| n17_allOk_cons n17_c11_563_ok <| n17_allOk_cons n17_c11_569_ok <|
    n17_allOk_cons n17_c11_571_ok <| n17_allOk_cons n17_c11_577_ok <| n17_allOk_cons
    n17_c11_587_ok <| n17_allOk_cons n17_c11_593_ok <| n17_allOk_cons n17_c11_599_ok <|
    n17_allOk_cons n17_c11_601_ok <| n17_allOk_cons n17_c11_607_ok <| n17_allOk_cons
    n17_c11_613_ok <| n17_allOk_cons n17_c11_617_ok <| n17_allOk_cons n17_c11_619_ok <|
    n17_allOk_cons n17_c11_631_ok <| n17_allOk_cons n17_c11_641_ok <| n17_allOk_cons
    n17_c11_643_ok <| n17_allOk_cons n17_c11_647_ok <| n17_allOk_cons n17_c11_653_ok <|
    n17_allOk_cons n17_c11_659_ok <| n17_allOk_cons n17_c11_661_ok <| n17_allOk_cons
    n17_c11_673_ok <| n17_allOk_cons n17_c11_677_ok <| n17_allOk_cons n17_c11_683_ok <|
    n17_allOk_cons n17_c11_691_ok <| n17_allOk_cons n17_c11_701_ok <| n17_allOk_cons
    n17_c11_709_ok <| n17_allOk_cons n17_c11_719_ok <| n17_allOk_cons n17_c11_727_ok <|
    n17_allOk_cons n17_c11_733_ok <| n17_allOk_cons n17_c11_739_ok <| n17_allOk_cons
    n17_c11_743_ok <| n17_allOk_cons n17_c11_751_ok <| n17_allOk_cons n17_c11_757_ok <|
    n17_allOk_cons n17_c11_761_ok <| n17_allOk_cons n17_c11_769_ok <| n17_allOk_cons
    n17_c11_773_ok <| n17_allOk_cons n17_c11_787_ok <| n17_allOk_cons n17_c11_797_ok <|
    n17_allOk_cons n17_c11_809_ok <| n17_allOk_cons n17_c11_811_ok <| n17_allOk_cons
    n17_c11_821_ok <| n17_allOk_cons n17_c11_823_ok <| n17_allOk_cons n17_c11_827_ok <|
    n17_allOk_cons n17_c11_829_ok <| n17_allOk_cons n17_c11_839_ok <| n17_allOk_cons
    n17_c11_853_ok <| n17_allOk_cons n17_c11_857_ok <| n17_allOk_cons n17_c11_859_ok <|
    n17_allOk_cons n17_c11_863_ok <| n17_allOk_cons n17_c11_877_ok <| n17_allOk_cons
    n17_c11_881_ok <| n17_allOk_cons n17_c11_883_ok <| n17_allOk_cons n17_c11_887_ok <|
    n17_allOk_cons n17_c11_907_ok <| n17_allOk_cons n17_c13_3_ok <| n17_allOk_cons n17_c13_5_ok
    <| n17_allOk_nil

end MockTheta.N17

end
