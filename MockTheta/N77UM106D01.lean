module

public import MockTheta.N77UM106Cy

/-!
# v261 Observation M106: certificates, part 1 of 35

Certificates for the 337 pairs `(r, ℓ)` with `r` in {9, 11}
(the pairs tested in §3 of v261 at which the criterion passes), each with `g = Φ_r mod ℓ` and the
kernel check `n77_uu_okC C = true` (`decide +kernel`). Generated data (format `N17.N17Cert`,
numbers hexadecimal; the packed `U`, `V` of the largest certificates are given after the
spreading rounds beyond the 16 that `N17.n17_spread` performs).
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N17

/-- The certificate for `(r, ℓ) = (9, 5)`. -/
def n77_uu_c9_5 : N17Cert where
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
theorem n77_uu_c9_5_ok : n77_uu_okC n77_uu_c9_5 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 7)`. -/
def n77_uu_c9_7 : N17Cert where
  r := 9
  l := 7
  f := 6
  K := 30
  k := 3
  s := 17
  mu := 18725
  G := [0x40201]
  M := [0x30040]
  U := [0x465a8e21bc1d895445]
  V := [0x8ae3ae3a500e4dca0b]
  inv := [(3, [0x404])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_7_ok : n77_uu_okC n77_uu_c9_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 11)`. -/
def n77_uu_c9_11 : N17Cert where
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
theorem n77_uu_c9_11_ok : n77_uu_okC n77_uu_c9_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 13)`. -/
def n77_uu_c9_13 : N17Cert where
  r := 9
  l := 13
  f := 6
  K := 36
  k := 4
  s := 21
  mu := 161320
  G := [0x1001001]
  M := [0xc00100]
  U := [0xb6c3894bc3b11832378871b0]
  V := [0x83b2c78aa98a52780562b597]
  inv := [(3, [0x4008])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_13_ok : n77_uu_okC n77_uu_c9_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 17)`. -/
def n77_uu_c9_17 : N17Cert where
  r := 9
  l := 17
  f := 6
  K := 38
  k := 5
  s := 23
  mu := 493448
  G := [0x40008001]
  M := [0x20000400]
  U := [0x840d05412960cef0b56b6ad0f0bd2b]
  V := [0x1c0041b8e5819ea40d464918b4b90e]
  inv := [(3, [0x58005])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_17_ok : n77_uu_okC n77_uu_c9_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 19)`. -/
def n77_uu_c9_19 : N17Cert where
  r := 9
  l := 19
  f := 6
  K := 38
  k := 5
  s := 23
  mu := 441506
  G := [0x40008001]
  M := [0x24000400]
  U := [0x624cb4811179a3130c8488e0d1c603]
  V := [0x5846b046468051059e451985230592]
  inv := [(3, [0x3000c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_19_ok : n77_uu_okC n77_uu_c9_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 23)`. -/
def n77_uu_c9_23 : N17Cert where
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
theorem n77_uu_c9_23_ok : n77_uu_okC n77_uu_c9_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 29)`. -/
def n77_uu_c9_29 : N17Cert where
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
theorem n77_uu_c9_29_ok : n77_uu_okC n77_uu_c9_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 31)`. -/
def n77_uu_c9_31 : N17Cert where
  r := 9
  l := 31
  f := 6
  K := 44
  k := 5
  s := 26
  mu := 2164803
  G := [0x40008001]
  M := [0x3c000400]
  U := [0xf442e5ea58a09a262e40b3197ace20]
  V := [0x5f23d7f10d588160de52545b843ea4]
  inv := [(3, [0x50014])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_31_ok : n77_uu_okC n77_uu_c9_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 37)`. -/
def n77_uu_c9_37 : N17Cert where
  r := 9
  l := 37
  f := 6
  K := 44
  k := 6
  s := 27
  mu := 3627507
  G := [0x1000040001]
  M := [0x900001000]
  U := [0x19658782389959240f10b74d28b80530a214]
  V := [0x20888f19292255d1dd25c2993065e1816197]
  inv := [(3, [0x300018])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_37_ok : n77_uu_okC n77_uu_c9_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 41)`. -/
def n77_uu_c9_41 : N17Cert where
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
theorem n77_uu_c9_41_ok : n77_uu_okC n77_uu_c9_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 43)`. -/
def n77_uu_c9_43 : N17Cert where
  r := 9
  l := 43
  f := 6
  K := 46
  k := 6
  s := 28
  mu := 6242686
  G := [0x1000040001]
  M := [0xa80001000]
  U := [0x10a68b6c0a514a83ea7850c9181622a908d7]
  V := [0x34858500c94085a01e01484375d0dd4511c8]
  inv := [(3, [0x38001c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_43_ok : n77_uu_okC n77_uu_c9_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 47)`. -/
def n77_uu_c9_47 : N17Cert where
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
theorem n77_uu_c9_47_ok : n77_uu_okC n77_uu_c9_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 53)`. -/
def n77_uu_c9_53 : N17Cert where
  r := 9
  l := 53
  f := 6
  K := 48
  k := 6
  s := 29
  mu := 10129640
  G := [0x1000040001]
  M := [0xd00001000]
  U := [0xa92bdf81fd2d45e8d189d50d599884902cec]
  V := [0xd1284a35451e503ba0643318c0d8a9ba455d]
  inv := [(3, [0x8c0011])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_53_ok : n77_uu_okC n77_uu_c9_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 59)`. -/
def n77_uu_c9_59 : N17Cert where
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
theorem n77_uu_c9_59_ok : n77_uu_okC n77_uu_c9_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 61)`. -/
def n77_uu_c9_61 : N17Cert where
  r := 9
  l := 61
  f := 6
  K := 50
  k := 6
  s := 30
  mu := 17602325
  G := [0x1000040001]
  M := [0xf00001000]
  U := [0x335365d4f2ed307ba94c33a70a09a560bb9d]
  V := [0x616bd84244ee8c04d3baec92d4c2352452e1]
  inv := [(3, [0x500028])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_61_ok : n77_uu_okC n77_uu_c9_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 67)`. -/
def n77_uu_c9_67 : N17Cert where
  r := 9
  l := 67
  f := 6
  K := 50
  k := 7
  s := 31
  mu := 32051995
  G := [0x40000200001]
  M := [0x21000004000]
  U := [0x6855a9b7c407a506784be6459a00242c10b4ed1d95]
  V := [0x8a840f265a00f1e8cca732a931984554b63865317]
  inv := [(3, [0x2c0002c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_67_ok : n77_uu_okC n77_uu_c9_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 71)`. -/
def n77_uu_c9_71 : N17Cert where
  r := 9
  l := 71
  f := 6
  K := 50
  k := 7
  s := 31
  mu := 30246249
  G := [0x40000200001]
  M := [0x23000004000]
  U := [0x58e111f34ea2313441e8c407079e763deb7889a33f]
  V := [0x5aa13c04ef58b8765c7182c342b406ace816e601ac]
  inv := [(3, [0x5e00017])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_71_ok : n77_uu_okC n77_uu_c9_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 73)`. -/
def n77_uu_c9_73 : N17Cert where
  r := 9
  l := 73
  f := 6
  K := 50
  k := 7
  s := 31
  mu := 29417585
  G := [0x40000200001]
  M := [0x24000004000]
  U := [0x8a2daaa06d62218c502087884fc216fc19d1c096ab]
  V := [0x50f044078f5b130a6830a04c4e187ced3ac62e9d81]
  inv := [(3, [0x3000030])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_73_ok : n77_uu_okC n77_uu_c9_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 79)`. -/
def n77_uu_c9_79 : N17Cert where
  r := 9
  l := 79
  f := 6
  K := 52
  k := 7
  s := 32
  mu := 54366675
  G := [0x40000200001]
  M := [0x27000004000]
  U := [0x321cfac4e7a610081a23b0e2a70a8671ab520a111b]
  V := [0x7504b29892dfc730056348870c4c0739195723d62c]
  inv := [(3, [0x3400034])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_79_ok : n77_uu_okC n77_uu_c9_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 83)`. -/
def n77_uu_c9_83 : N17Cert where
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
theorem n77_uu_c9_83_ok : n77_uu_okC n77_uu_c9_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 89)`. -/
def n77_uu_c9_89 : N17Cert where
  r := 9
  l := 89
  f := 6
  K := 52
  k := 7
  s := 32
  mu := 48258060
  G := [0x40000200001]
  M := [0x2c000004000]
  U := [0x3cf4936b00e699326d4834eb9238262dea7171453f]
  V := [0xa88c883a0048464e74dae72ccd01905261a36e04b2]
  inv := [(3, [0x760001d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_89_ok : n77_uu_okC n77_uu_c9_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 97)`. -/
def n77_uu_c9_97 : N17Cert where
  r := 9
  l := 97
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 88556027
  G := [0x40000200001]
  M := [0x30000004000]
  U := [0xb005326784d83b4d5ad197966aa67e98294a0ab01b]
  V := [0xbd41a8e5119bc60020785866892fb849d262905c22]
  inv := [(3, [0x4000040])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_97_ok : n77_uu_okC n77_uu_c9_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 101)`. -/
def n77_uu_c9_101 : N17Cert where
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
theorem n77_uu_c9_101_ok : n77_uu_okC n77_uu_c9_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 103)`. -/
def n77_uu_c9_103 : N17Cert where
  r := 9
  l := 103
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 83397424
  G := [0x40000200001]
  M := [0x33000004000]
  U := [0x9e251109798d89c6b69a8ccd92ba9eb50816a710a6]
  V := [0x9806b54067d4c14075a2e834ad80ccf51334970b0b]
  inv := [(3, [0x4400044])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_103_ok : n77_uu_okC n77_uu_c9_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 107)`. -/
def n77_uu_c9_107 : N17Cert where
  r := 9
  l := 107
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 80279763
  G := [0x40000200001]
  M := [0x35000004000]
  U := [0xb2694b874b8a1b284e62a5d359a80ef8f85b359e83]
  V := [0x3b6f1a898d4cd8054322c7e18f5b0b8d1066acd1ae]
  inv := [(3, [0x8e00023])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_107_ok : n77_uu_okC n77_uu_c9_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 109)`. -/
def n77_uu_c9_109 : N17Cert where
  r := 9
  l := 109
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 78806740
  G := [0x40000200001]
  M := [0x36000004000]
  U := [0xd548b919591cad4055893d55b0527495a8c619620a]
  V := [0xa2a18e937907331356fbab591dd403374ddbacb536]
  inv := [(3, [0x4800048])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_109_ok : n77_uu_okC n77_uu_c9_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 113)`. -/
def n77_uu_c9_113 : N17Cert where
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
theorem n77_uu_c9_113_ok : n77_uu_okC n77_uu_c9_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 127)`. -/
def n77_uu_c9_127 : N17Cert where
  r := 9
  l := 127
  f := 6
  K := 56
  k := 7
  s := 34
  mu := 135274561
  G := [0x40000200001]
  M := [0x3f000004000]
  U := [0xd08353b8b6b6e30b371287e88fbe5b0f85d487773f]
  V := [0x3efc42fdee89ab522e31ee95ed11c9cb0738cc207a]
  inv := [(3, [0x5400054])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_127_ok : n77_uu_okC n77_uu_c9_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 131)`. -/
def n77_uu_c9_131 : N17Cert where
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
theorem n77_uu_c9_131_ok : n77_uu_okC n77_uu_c9_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 137)`. -/
def n77_uu_c9_137 : N17Cert where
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
theorem n77_uu_c9_137_ok : n77_uu_okC n77_uu_c9_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 139)`. -/
def n77_uu_c9_139 : N17Cert where
  r := 9
  l := 139
  f := 6
  K := 56
  k := 8
  s := 35
  mu := 247192363
  G := [0x1000001000001]
  M := [0x8a0000010000]
  U := [0x2f5c746326138a411c5a142e695e49898907692b4d7f6b40]
  V := [0x2457a1952022d46051e2e7b091c181d3a6c204327397623]
  inv := [(3, [0x2e00005c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_139_ok : n77_uu_okC n77_uu_c9_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 149)`. -/
def n77_uu_c9_149 : N17Cert where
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
theorem n77_uu_c9_149_ok : n77_uu_okC n77_uu_c9_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 151)`. -/
def n77_uu_c9_151 : N17Cert where
  r := 9
  l := 151
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 455095873
  G := [0x1000001000001]
  M := [0x960000010000]
  U := [0x8f15047740957550761b86465a145d700128671f42017762]
  V := [0x588b486e067f153710783d41848e598d6d272881223d1287]
  inv := [(3, [0x32000064])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_151_ok : n77_uu_okC n77_uu_c9_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 157)`. -/
def n77_uu_c9_157 : N17Cert where
  r := 9
  l := 157
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 437703674
  G := [0x1000001000001]
  M := [0x9c0000010000]
  U := [0x4a728e4865723e106a7b4e6877152e194652492c6a539101]
  V := [0x812d060b8141947181048b289560826a7d7a5a1131040081]
  inv := [(3, [0x34000068])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_157_ok : n77_uu_okC n77_uu_c9_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 163)`. -/
def n77_uu_c9_163 : N17Cert where
  r := 9
  l := 163
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 421591882
  G := [0x1000001000001]
  M := [0xa20000010000]
  U := [0x720d02457c4a5b6d570510733e07021d1b153e305a8e8b6c]
  V := [0x7c9d87756810249467461d8d4799a264657c93855208494b]
  inv := [(3, [0x3600006c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_163_ok : n77_uu_okC n77_uu_c9_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 167)`. -/
def n77_uu_c9_167 : N17Cert where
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
theorem n77_uu_c9_167_ok : n77_uu_okC n77_uu_c9_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 173)`. -/
def n77_uu_c9_173 : N17Cert where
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
theorem n77_uu_c9_173_ok : n77_uu_okC n77_uu_c9_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 179)`. -/
def n77_uu_c9_179 : N17Cert where
  r := 9
  l := 179
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 383907692
  G := [0x1000001000001]
  M := [0xb20000010000]
  U := [0x52594a9c521f59089b715fa6729eaea5739942a7165f09ae]
  V := [0x5b88887056435b579a640cb2744786971ea8047032b00216]
  inv := [(3, [0x7700003b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_179_ok : n77_uu_okC n77_uu_c9_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 181)`. -/
def n77_uu_c9_181 : N17Cert where
  r := 9
  l := 181
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 379665618
  G := [0x1000001000001]
  M := [0xb40000010000]
  U := [0x1d498e2960293a239da80e3e9d108fa4611d31387f254243]
  V := [0x8f75914a3a572d4a67ac690e5c6c6f69085d6612049f9f89]
  inv := [(3, [0x3c000078])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_181_ok : n77_uu_okC n77_uu_c9_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 191)`. -/
def n77_uu_c9_191 : N17Cert where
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
theorem n77_uu_c9_191_ok : n77_uu_okC n77_uu_c9_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 193)`. -/
def n77_uu_c9_193 : N17Cert where
  r := 9
  l := 193
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 712118930
  G := [0x1000001000001]
  M := [0xc00000010000]
  U := [0x8c9abab13bb6893d60839a6647bf9e8e7fb40fad72200250]
  V := [0x751552102122871d1a42aaacad591aac0323479b7b802605]
  inv := [(3, [0x40000080])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_193_ok : n77_uu_okC n77_uu_c9_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 197)`. -/
def n77_uu_c9_197 : N17Cert where
  r := 9
  l := 197
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 697659663
  G := [0x1000001000001]
  M := [0xc40000010000]
  U := [0x2c6944ad0c4cab4a436a2ea625381db16b2e662463114a60]
  V := [0x4fbe07a1a6841294af9e64531b850daa9d35b9a45e292222]
  inv := [(3, [0x83000041])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_197_ok : n77_uu_okC n77_uu_c9_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 199)`. -/
def n77_uu_c9_199 : N17Cert where
  r := 9
  l := 199
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 690648008
  G := [0x1000001000001]
  M := [0xc60000010000]
  U := [0x990353107e96b336420448ba5c0e63b22268780513a56139]
  V := [0xbe950d14933d3f6b68bd55ae55a076a6a46f833cb8227228]
  inv := [(3, [0x42000084])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_199_ok : n77_uu_okC n77_uu_c9_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 211)`. -/
def n77_uu_c9_211 : N17Cert where
  r := 9
  l := 211
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 651369448
  G := [0x1000001000001]
  M := [0xd20000010000]
  U := [0x372a6e420358044619299b22599e9e78741db8bc165f487d]
  V := [0x555cb2ca9ea5bd40a615a358398f4d2ba2af4e3f64bb1dca]
  inv := [(3, [0x4600008c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_211_ok : n77_uu_okC n77_uu_c9_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 223)`. -/
def n77_uu_c9_223 : N17Cert where
  r := 9
  l := 223
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 616318178
  G := [0x1000001000001]
  M := [0xde0000010000]
  U := [0x5161bab3a65182c4b02b5f78653d751ca1d38f2e7800ba2b]
  V := [0x9b6f98abcb1476b62b8f82c4a78a69a783c73bb77aa1d17a]
  inv := [(3, [0x4a000094])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_223_ok : n77_uu_okC n77_uu_c9_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 227)`. -/
def n77_uu_c9_227 : N17Cert where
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
theorem n77_uu_c9_227_ok : n77_uu_okC n77_uu_c9_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 229)`. -/
def n77_uu_c9_229 : N17Cert where
  r := 9
  l := 229
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 600170103
  G := [0x1000001000001]
  M := [0xe40000010000]
  U := [0x3b9ee43ac3748170231dcc4b4b3e236dce17a7add2b57f1f]
  V := [0xd50303666eb172757227a38e9f9c342d6cd05f9f9422db84]
  inv := [(3, [0x4c000098])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_229_ok : n77_uu_okC n77_uu_c9_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 233)`. -/
def n77_uu_c9_233 : N17Cert where
  r := 9
  l := 233
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 589866754
  G := [0x1000001000001]
  M := [0xe80000010000]
  U := [0xd8731c46cc946d4891c68ca83e909572db49912b7ed528e0]
  V := [0x7995cd5716b6121a067c061f8d1a43b6d5ce8dbf378e517e]
  inv := [(3, [0x9b00004d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_233_ok : n77_uu_okC n77_uu_c9_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 239)`. -/
def n77_uu_c9_239 : N17Cert where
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
theorem n77_uu_c9_239_ok : n77_uu_okC n77_uu_c9_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 241)`. -/
def n77_uu_c9_241 : N17Cert where
  r := 9
  l := 241
  f := 6
  K := 62
  k := 8
  s := 38
  mu := 1140572228
  G := [0x1000001000001]
  M := [0xf00000010000]
  U := [0xce01c70ab3bbdfc34db1037da471711934c13cbe92e64563]
  V := [0xee7e6abaa288a67956c5e0d41de4611c593d117068da8014]
  inv := [(3, [0x500000a0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_241_ok : n77_uu_okC n77_uu_c9_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 251)`. -/
def n77_uu_c9_251 : N17Cert where
  r := 9
  l := 251
  f := 6
  K := 62
  k := 8
  s := 38
  mu := 1095131104
  G := [0x1000001000001]
  M := [0xfa0000010000]
  U := [0x76cd9a286f552f6338741610bff6b556518b30c86d35c7cb]
  V := [0x8a28eaa9f76705508423795c03d1b738194f118352656410]
  inv := [(3, [0xa7000053])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_251_ok : n77_uu_okC n77_uu_c9_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 257)`. -/
def n77_uu_c9_257 : N17Cert where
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
theorem n77_uu_c9_257_ok : n77_uu_okC n77_uu_c9_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 263)`. -/
def n77_uu_c9_263 : N17Cert where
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
theorem n77_uu_c9_263_ok : n77_uu_okC n77_uu_c9_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 269)`. -/
def n77_uu_c9_269 : N17Cert where
  r := 9
  l := 269
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 2043701911
  G := [0x40000008000001]
  M := [0x21800000040000]
  U := [0x32bb99c232c2a524026687010565098c9ea86e86d4229540d1d2c6]
  V := [0x2eaf58c050f88806d8214287c3615b35fea44513498d53f03030e9]
  inv := [(3, [0x598000059])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_269_ok : n77_uu_okC n77_uu_c9_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 271)`. -/
def n77_uu_c9_271 : N17Cert where
  r := 9
  l := 271
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 2028619240
  G := [0x40000008000001]
  M := [0x21c00000040000]
  U := [0x3fac0670480165d67032b90c0712f35562c45f04936b761b198483]
  V := [0x71d91e2d021b94ead11328a90785b59a2dd4a235a4ce261d05e8e]
  inv := [(3, [0x2d00000b4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_271_ok : n77_uu_okC n77_uu_c9_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 277)`. -/
def n77_uu_c9_277 : N17Cert where
  r := 9
  l := 277
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 1984678029
  G := [0x40000008000001]
  M := [0x22800000040000]
  U := [0x7d378e2fa5c28d7a69091241aa200b9dae42618e5128a23b28d856]
  V := [0x52b5c000220b11f8233a9d60d0c0c20e04b013359cea151bc4808a]
  inv := [(3, [0x2e00000b8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_277_ok : n77_uu_okC n77_uu_c9_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 281)`. -/
def n77_uu_c9_281 : N17Cert where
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
theorem n77_uu_c9_281_ok : n77_uu_okC n77_uu_c9_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 283)`. -/
def n77_uu_c9_283 : N17Cert where
  r := 9
  l := 283
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 1942600050
  G := [0x40000008000001]
  M := [0x23400000040000]
  U := [0x6b0b40e6f3c1d13cf05907032994c070c6e22b8d970b73992d5a11]
  V := [0x4a41834ce6d130ae5079b9880e804b421a6a138a9bc3870a0cb2fa]
  inv := [(3, [0x2f00000bc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_283_ok : n77_uu_okC n77_uu_c9_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 293)`. -/
def n77_uu_c9_293 : N17Cert where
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
theorem n77_uu_c9_293_ok : n77_uu_okC n77_uu_c9_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 307)`. -/
def n77_uu_c9_307 : N17Cert where
  r := 9
  l := 307
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3581471101
  G := [0x40000008000001]
  M := [0x26400000040000]
  U := [0x8a30cc21691b118ab56d869b6b50b1f464e34705466234a8315a26]
  V := [0xe84128300d35a522c0a200cd1a648dce693288b9829b06a4cb411]
  inv := [(3, [0x3300000cc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_307_ok : n77_uu_okC n77_uu_c9_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 311)`. -/
def n77_uu_c9_311 : N17Cert where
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
theorem n77_uu_c9_311_ok : n77_uu_okC n77_uu_c9_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 313)`. -/
def n77_uu_c9_313 : N17Cert where
  r := 9
  l := 313
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3512816703
  G := [0x40000008000001]
  M := [0x27000000040000]
  U := [0x4b0661a96790f636c0368a0a92d692fcfa880f9682d1533b402131]
  V := [0x7721000d54122660f318289b9357b299c2a81da7018467d98c06d8]
  inv := [(3, [0x3400000d0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_313_ok : n77_uu_okC n77_uu_c9_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 317)`. -/
def n77_uu_c9_317 : N17Cert where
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
theorem n77_uu_c9_317_ok : n77_uu_okC n77_uu_c9_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 331)`. -/
def n77_uu_c9_331 : N17Cert where
  r := 9
  l := 331
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3321787396
  G := [0x40000008000001]
  M := [0x29400000040000]
  U := [0x3f441147b8c4e2500c9435591487e9dc80b957a12764871d10ee65]
  V := [0x58be012991c8bd18347b1a8e48c01c05f30f0bb1e6691a42d49a69]
  inv := [(3, [0x3700000dc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_331_ok : n77_uu_okC n77_uu_c9_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 337)`. -/
def n77_uu_c9_337 : N17Cert where
  r := 9
  l := 337
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3262645780
  G := [0x40000008000001]
  M := [0x2a000000040000]
  U := [0x6a2492c55d319d07933aee3ccb3f8d85d3e52310ea84708a42c36]
  V := [0x839d8f4742809e00f04e288a6639c24434742c8264b067d1a59e27]
  inv := [(3, [0x3800000e0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_337_ok : n77_uu_okC n77_uu_c9_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 347)`. -/
def n77_uu_c9_347 : N17Cert where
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
theorem n77_uu_c9_347_ok : n77_uu_okC n77_uu_c9_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 349)`. -/
def n77_uu_c9_349 : N17Cert where
  r := 9
  l := 349
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3150463117
  G := [0x40000008000001]
  M := [0x2b800000040000]
  U := [0x523d4f105659bc1d0259b1dbec317cae0747a59d4443c07d05de83]
  V := [0x9c54874590823d1f3986ac61ae43d8bd0c654890e935844a6492f4]
  inv := [(3, [0x3a00000e8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_349_ok : n77_uu_okC n77_uu_c9_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 353)`. -/
def n77_uu_c9_353 : N17Cert where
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
theorem n77_uu_c9_353_ok : n77_uu_okC n77_uu_c9_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 359)`. -/
def n77_uu_c9_359 : N17Cert where
  r := 9
  l := 359
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 3062706485
  G := [0x40000008000001]
  M := [0x2cc00000040000]
  U := [0x5698dbcb20e54822eb4a16c8b5151b2066b447b71e1479ca09d296]
  V := [0x1f0d2b1131fa80cc290b95299251e31a76af5fc39f4878a0a88c50]
  inv := [(3, [0x778000077])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_359_ok : n77_uu_okC n77_uu_c9_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 367)`. -/
def n77_uu_c9_367 : N17Cert where
  r := 9
  l := 367
  f := 6
  K := 64
  k := 9
  s := 40
  mu := 2995944490
  G := [0x40000008000001]
  M := [0x2dc00000040000]
  U := [0x8d998d364054c098775fb1536757e3d6bcff17591f65c825893518]
  V := [0x1e8d129515e9cd760196108d2fb5f83ab152b4af5ac9e2c11e24ce]
  inv := [(3, [0x3d00000f4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_367_ok : n77_uu_okC n77_uu_c9_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 373)`. -/
def n77_uu_c9_373 : N17Cert where
  r := 9
  l := 373
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5895504707
  G := [0x40000008000001]
  M := [0x2e800000040000]
  U := [0xea98984d08250c4b217574dadb290945b667dda99854311428e25]
  V := [0x7c245cb459715e8c3aab3f9310ba44fc915f99b3ab2d891422d244]
  inv := [(3, [0x3e00000f8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_373_ok : n77_uu_okC n77_uu_c9_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 379)`. -/
def n77_uu_c9_379 : N17Cert where
  r := 9
  l := 379
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5802172179
  G := [0x40000008000001]
  M := [0x2f400000040000]
  U := [0xb9428865116b8a38bf048791b28255b1431c8e4d5105d1cc0c4972]
  V := [0xa9ac8daf4285810869613d28c44055a8de1b99c36b968a95be012a]
  inv := [(3, [0x3f00000fc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_379_ok : n77_uu_okC n77_uu_c9_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 383)`. -/
def n77_uu_c9_383 : N17Cert where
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
theorem n77_uu_c9_383_ok : n77_uu_okC n77_uu_c9_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 389)`. -/
def n77_uu_c9_389 : N17Cert where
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
theorem n77_uu_c9_389_ok : n77_uu_okC n77_uu_c9_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 397)`. -/
def n77_uu_c9_397 : N17Cert where
  r := 9
  l := 397
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5539101400
  G := [0x40000008000001]
  M := [0x31800000040000]
  U := [0x2cb2226e172186363808c2c5326545dd467f75049b72c9093c5092]
  V := [0x615bb046e3542e1558729b14d2724330b5736cb965224599dca849]
  inv := [(3, [0x420000108])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_397_ok : n77_uu_okC n77_uu_c9_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 401)`. -/
def n77_uu_c9_401 : N17Cert where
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
theorem n77_uu_c9_401_ok : n77_uu_okC n77_uu_c9_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 409)`. -/
def n77_uu_c9_409 : N17Cert where
  r := 9
  l := 409
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5376584977
  G := [0x40000008000001]
  M := [0x33000000040000]
  U := [0x8ea4ca76899d9402532d0f454494ab0e0c0173e5d7a7d4f472a48d]
  V := [0xbca8171324e094dd18348aaeb6d544cd938d56569cedc78a81c43f]
  inv := [(3, [0x440000110])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_409_ok : n77_uu_okC n77_uu_c9_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 419)`. -/
def n77_uu_c9_419 : N17Cert where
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
theorem n77_uu_c9_419_ok : n77_uu_okC n77_uu_c9_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 421)`. -/
def n77_uu_c9_421 : N17Cert where
  r := 9
  l := 421
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5223333149
  G := [0x40000008000001]
  M := [0x34800000040000]
  U := [0x1edc90ae248416540f6bcc218ed4cc6178689568c9b787fa166460]
  V := [0x4c85ab79a1daddc72ec9dcf0a8f938b0c680b14a41f50834fdf2a6]
  inv := [(3, [0x460000118])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_421_ok : n77_uu_okC n77_uu_c9_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 431)`. -/
def n77_uu_c9_431 : N17Cert where
  r := 9
  l := 431
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5102142125
  G := [0x40000008000001]
  M := [0x35c00000040000]
  U := [0x6068e9311b3b7d5213051eca59e66996a0a01fcdc00094888e5209]
  V := [0x124c978d860a45fa89d521df5750e84e2199cf2df58ef425311a00]
  inv := [(3, [0x8f800008f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_431_ok : n77_uu_okC n77_uu_c9_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 433)`. -/
def n77_uu_c9_433 : N17Cert where
  r := 9
  l := 433
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5078575648
  G := [0x40000008000001]
  M := [0x36000000040000]
  U := [0x632fa762428c24ba42b861b48958eea40c0787a643423669048224]
  V := [0x945886abe23a8694ea28aad078b01e50807541e6a2a4cd242e2a99]
  inv := [(3, [0x480000120])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_433_ok : n77_uu_okC n77_uu_c9_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 439)`. -/
def n77_uu_c9_439 : N17Cert where
  r := 9
  l := 439
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5009164592
  G := [0x40000008000001]
  M := [0x36c00000040000]
  U := [0x3184142cc3ae569ec956d3f31a48c3a0a76c61ed43956484454709]
  V := [0xc3e2cf858334a4445da293a5b4f4432a97993280a8b8769972bf2e]
  inv := [(3, [0x490000124])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_439_ok : n77_uu_okC n77_uu_c9_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 443)`. -/
def n77_uu_c9_443 : N17Cert where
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
theorem n77_uu_c9_443_ok : n77_uu_okC n77_uu_c9_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 449)`. -/
def n77_uu_c9_449 : N17Cert where
  r := 9
  l := 449
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 4897601906
  G := [0x40000008000001]
  M := [0x38000000040000]
  U := [0x802352e950cc4971451eefa1d2f7c91a5f1c1d23d32621bde45883]
  V := [0xd6f68376264fde94742268692ba54a804f9cde48eb1925a1e0033]
  inv := [(3, [0x958000095])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_449_ok : n77_uu_okC n77_uu_c9_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 457)`. -/
def n77_uu_c9_457 : N17Cert where
  r := 9
  l := 457
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 4811867080
  G := [0x40000008000001]
  M := [0x39000000040000]
  U := [0xa78088f24c3ec12a2a695031874a44d8544bca55d28bcbb998d47e]
  V := [0xe1bd102c62596eb79457ca655568851380829b999e54ca01d60f62]
  inv := [(3, [0x4c0000130])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_457_ok : n77_uu_okC n77_uu_c9_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 461)`. -/
def n77_uu_c9_461 : N17Cert where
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
theorem n77_uu_c9_461_ok : n77_uu_okC n77_uu_c9_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 463)`. -/
def n77_uu_c9_463 : N17Cert where
  r := 9
  l := 463
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 4749510272
  G := [0x40000008000001]
  M := [0x39c00000040000]
  U := [0x7cb25310a585bf8671cc83cb91336c838f073b9862cde2005a1ab0]
  V := [0xa181f398e904717ec0cc248a703d9355fc6bd6e6f0a85c536cc0f7]
  inv := [(3, [0x4d0000134])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_463_ok : n77_uu_okC n77_uu_c9_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 467)`. -/
def n77_uu_c9_467 : N17Cert where
  r := 9
  l := 467
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 4708829242
  G := [0x40000008000001]
  M := [0x3a400000040000]
  U := [0x9a3e34418d4c023f12675445cf7b2616a31632e1d36859c11a053b]
  V := [0x5f24f027e53724120c0fa5c70dc045a53415cf5fe176b5c5f4676b]
  inv := [(3, [0x9b800009b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_467_ok : n77_uu_okC n77_uu_c9_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 479)`. -/
def n77_uu_c9_479 : N17Cert where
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
theorem n77_uu_c9_479_ok : n77_uu_okC n77_uu_c9_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 487)`. -/
def n77_uu_c9_487 : N17Cert where
  r := 9
  l := 487
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 9030896327
  G := [0x40000008000001]
  M := [0x3cc00000040000]
  U := [0xa73a203a9e9c6f884752c91c1c0f1996dbc0eb4a68d9e8290e19bd]
  V := [0x8b32dac3c3e8727eec4602b1f7e383f5c362c2d26bb90cd926a70f]
  inv := [(3, [0x510000144])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_487_ok : n77_uu_okC n77_uu_c9_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 491)`. -/
def n77_uu_c9_491 : N17Cert where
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
theorem n77_uu_c9_491_ok : n77_uu_okC n77_uu_c9_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 499)`. -/
def n77_uu_c9_499 : N17Cert where
  r := 9
  l := 499
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 8813720464
  G := [0x40000008000001]
  M := [0x3e400000040000]
  U := [0x4a851471608a5438a344701687738a7293e53b92dcafce455ae9ce]
  V := [0xdb828e1c01a6fd0a4dab7ace176a3a40ea96658d73f5b93ddd6799]
  inv := [(3, [0x53000014c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_499_ok : n77_uu_okC n77_uu_c9_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 503)`. -/
def n77_uu_c9_503 : N17Cert where
  r := 9
  l := 503
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 8743631235
  G := [0x40000008000001]
  M := [0x3ec00000040000]
  U := [0x8e8f9c11ea3c55ac941d499de13abab708fc581753100b1253e8b7]
  V := [0x9ed3be81957d830bae6190cf8f49e43ad46c6cd61f58154804d782]
  inv := [(3, [0xa780000a7])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_503_ok : n77_uu_okC n77_uu_c9_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 509)`. -/
def n77_uu_c9_509 : N17Cert where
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
theorem n77_uu_c9_509_ok : n77_uu_okC n77_uu_c9_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 521)`. -/
def n77_uu_c9_521 : N17Cert where
  r := 9
  l := 521
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 16883096012
  G := [0x1000000040000001]
  M := [0x820000000100000]
  U := [0x7849a2d193119a86d9e46413276515195d0468b05c98749d307e0f43e0dc]
  V := [0xedf63a93748d9111924059136c9dd7f9873280b0eceb3d9610445b70110]
  inv := [(3, [0x56c00000ad])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_521_ok : n77_uu_okC n77_uu_c9_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 523)`. -/
def n77_uu_c9_523 : N17Cert where
  r := 9
  l := 523
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 16818533504
  G := [0x1000000040000001]
  M := [0x828000000100000]
  U := [0x2d493109a94c54f3d90350589561e5538f13e52c6b8231dde96a5e048c12]
  V := [0x149454e8830a4145f00f270284b55e078d157073755815a0cf0d9aa55cd6]
  inv := [(3, [0x2b8000015c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_523_ok : n77_uu_okC n77_uu_c9_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 541)`. -/
def n77_uu_c9_541 : N17Cert where
  r := 9
  l := 541
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 16258951982
  G := [0x1000000040000001]
  M := [0x870000000100000]
  U := [0x15971200322ce0669803dce45709d024a52f83f6bd3449dbb0c1ea5c47c]
  V := [0x649450187c6680f135660ccba758701c8d42a1ca745973560d771a27d1cb]
  inv := [(3, [0x2d00000168])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_541_ok : n77_uu_okC n77_uu_c9_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 547)`. -/
def n77_uu_c9_547 : N17Cert where
  r := 9
  l := 547
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 16080608816
  G := [0x1000000040000001]
  M := [0x888000000100000]
  U := [0x612205bcef3c13e11051168ab8448d09c804c17d514100accd50106850ae]
  V := [0x261c6fd7623046445453a9815d54336db768e001a4561c902768054cd7b]
  inv := [(3, [0x2d8000016c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_547_ok : n77_uu_okC n77_uu_c9_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 557)`. -/
def n77_uu_c9_557 : N17Cert where
  r := 9
  l := 557
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15791908478
  G := [0x1000000040000001]
  M := [0x8b0000000100000]
  U := [0x2a5e2350300ad3b82893868643c2036bca5521001ec3b3fca177c8e8acc3]
  V := [0x385de5adac2a5fb6445d259f546d1f85d8d4a9166e9582101a665741e455]
  inv := [(3, [0x5cc00000b9])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_557_ok : n77_uu_okC n77_uu_c9_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 563)`. -/
def n77_uu_c9_563 : N17Cert where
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
theorem n77_uu_c9_563_ok : n77_uu_okC n77_uu_c9_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 569)`. -/
def n77_uu_c9_569 : N17Cert where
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
theorem n77_uu_c9_569_ok : n77_uu_okC n77_uu_c9_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 571)`. -/
def n77_uu_c9_571 : N17Cert where
  r := 9
  l := 571
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15404716327
  G := [0x1000000040000001]
  M := [0x8e8000000100000]
  U := [0x4ad5543cf16fc000ac4c74c1d7b9da6011787c6b15cc55f4611dcac8556e]
  V := [0x1dd492b97400146648757b1855b55c8912c124e70c83227955410cb40c7f]
  inv := [(3, [0x2f8000017c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_571_ok : n77_uu_okC n77_uu_c9_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 577)`. -/
def n77_uu_c9_577 : N17Cert where
  r := 9
  l := 577
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15244528635
  G := [0x1000000040000001]
  M := [0x900000000100000]
  U := [0x892256e48427427586172d50215c948f61a8299477cac3e20f8f9ad44211]
  V := [0x151981786a731ea0346d7d403498d0040fd4f44f02a1d344012112664513]
  inv := [(3, [0x3000000180])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_577_ok : n77_uu_okC n77_uu_c9_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 587)`. -/
def n77_uu_c9_587 : N17Cert where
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
theorem n77_uu_c9_587_ok : n77_uu_okC n77_uu_c9_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 593)`. -/
def n77_uu_c9_593 : N17Cert where
  r := 9
  l := 593
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 29666418288
  G := [0x1000000040000001]
  M := [0x940000000100000]
  U := [0x23cb44d0c54f873225982e963481805f6478ad983419555c1754dbe1a1f6]
  V := [0xd5066bce83e1ad3f555894890b93c656047e62f531532f9e05a4a36a938]
  inv := [(3, [0x62c00000c5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_593_ok : n77_uu_okC n77_uu_c9_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 599)`. -/
def n77_uu_c9_599 : N17Cert where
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
theorem n77_uu_c9_599_ok : n77_uu_okC n77_uu_c9_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 601)`. -/
def n77_uu_c9_601 : N17Cert where
  r := 9
  l := 601
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 29271524201
  G := [0x1000000040000001]
  M := [0x960000000100000]
  U := [0x57812031cf7b14d76c7d63a1175104918a381e0e4d0dc35dfa0ace836189]
  V := [0x88e354194732dc187a470b0714f8ff21c532ae0703a4b3a0ba62e1143910]
  inv := [(3, [0x3200000190])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_601_ok : n77_uu_okC n77_uu_c9_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 607)`. -/
def n77_uu_c9_607 : N17Cert where
  r := 9
  l := 607
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 28982184588
  G := [0x1000000040000001]
  M := [0x978000000100000]
  U := [0x2f17596602888eb204a771c56918843284e6b8030c12428c0a9258b0060c]
  V := [0x17c123b0b77f63495d774c64524051959665cd658c92f31d9c1f4ca071cb]
  inv := [(3, [0x3280000194])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_607_ok : n77_uu_okC n77_uu_c9_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 613)`. -/
def n77_uu_c9_613 : N17Cert where
  r := 9
  l := 613
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 28698509045
  G := [0x1000000040000001]
  M := [0x990000000100000]
  U := [0x6053d8602723c05448bb2cc63874073c9a61a6442fa31089e894c6237e1c]
  V := [0x44ce76a4b895a1e055839381d391bb1b62d0d41f0ad203d8062dc82395a4]
  inv := [(3, [0x3300000198])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_613_ok : n77_uu_okC n77_uu_c9_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 617)`. -/
def n77_uu_c9_617 : N17Cert where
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
theorem n77_uu_c9_617_ok : n77_uu_okC n77_uu_c9_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 619)`. -/
def n77_uu_c9_619 : N17Cert where
  r := 9
  l := 619
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 28420332867
  G := [0x1000000040000001]
  M := [0x9a8000000100000]
  U := [0x77a5b0f9e535c868a4c6256419858a1560f489fd1d1ca60de71222a4899c]
  V := [0xc1b195a51364c47bd4e55004539ec6997b23c325d92c0b2535953c78881]
  inv := [(3, [0x338000019c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_619_ok : n77_uu_okC n77_uu_c9_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 631)`. -/
def n77_uu_c9_631 : N17Cert where
  r := 9
  l := 631
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 27879851101
  G := [0x1000000040000001]
  M := [0x9d8000000100000]
  U := [0x4a49b3e515075fe6c4db8919f3c99f43036625c42ca0009a291de49961c3]
  V := [0x29a030f2205ad0450c4f439e23d16b38e731f655729eb0697d071af784df]
  inv := [(3, [0x34800001a4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_631_ok : n77_uu_okC n77_uu_c9_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 641)`. -/
def n77_uu_c9_641 : N17Cert where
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
theorem n77_uu_c9_641_ok : n77_uu_okC n77_uu_c9_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 643)`. -/
def n77_uu_c9_643 : N17Cert where
  r := 9
  l := 643
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 27359542838
  G := [0x1000000040000001]
  M := [0xa08000000100000]
  U := [0x547942c1a948516e864905424ccd760a2d3b0367ed70789187864d64c18]
  V := [0x461e59d0936403f0f43529216058774fd6298d88929901e4366245069577]
  inv := [(3, [0x35800001ac])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_643_ok : n77_uu_okC n77_uu_c9_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 647)`. -/
def n77_uu_c9_647 : N17Cert where
  r := 9
  l := 647
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 27190395741
  G := [0x1000000040000001]
  M := [0xa18000000100000]
  U := [0x88d9e30d6975c040ea373c4fe91d0a295b4335c1894da04173440fe1d053]
  V := [0xd03e8ba109ed5b106278c5b89fcf17fc55a01276e9e81707d580b1650dd]
  inv := [(3, [0x6bc00000d7])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_647_ok : n77_uu_okC n77_uu_c9_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 653)`. -/
def n77_uu_c9_653 : N17Cert where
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
theorem n77_uu_c9_653_ok : n77_uu_okC n77_uu_c9_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 659)`. -/
def n77_uu_c9_659 : N17Cert where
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
theorem n77_uu_c9_659_ok : n77_uu_okC n77_uu_c9_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 661)`. -/
def n77_uu_c9_661 : N17Cert where
  r := 9
  l := 661
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 26614502337
  G := [0x1000000040000001]
  M := [0xa50000000100000]
  U := [0x24c073526d6fcd71ce3a34ccc3447d9ad067be33311b252d58a0e8e03cd9]
  V := [0xa00198c682041b9888a672d08101943012742d4389505518065369093627]
  inv := [(3, [0x37000001b8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_661_ok : n77_uu_okC n77_uu_c9_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 673)`. -/
def n77_uu_c9_673 : N17Cert where
  r := 9
  l := 673
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 26139949546
  G := [0x1000000040000001]
  M := [0xa80000000100000]
  U := [0xa152c3cd4c36e8994a7b51ccba2cbf4cdad8256d63e6083e6a2817e5e122]
  V := [0x6fa69428101224d6ed7552d223e6913d4cf3aa030f52974cab7c46320190]
  inv := [(3, [0x38000001c0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_673_ok : n77_uu_okC n77_uu_c9_673 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 677)`. -/
def n77_uu_c9_677 : N17Cert where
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
theorem n77_uu_c9_677_ok : n77_uu_okC n77_uu_c9_677 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 683)`. -/
def n77_uu_c9_683 : N17Cert where
  r := 9
  l := 683
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 25757227006
  G := [0x1000000040000001]
  M := [0xaa8000000100000]
  U := [0x7ba3c0f1da269f439d300a8df31475340199fe3560c967860f9618e1895b]
  V := [0x535f70f0dd894748a1065210d13110228b8901415b9990d1e378cc355184]
  inv := [(3, [0x71c00000e3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_683_ok : n77_uu_okC n77_uu_c9_683 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 691)`. -/
def n77_uu_c9_691 : N17Cert where
  r := 9
  l := 691
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 25459024667
  G := [0x1000000040000001]
  M := [0xac8000000100000]
  U := [0x6753b5744446e681c48f76eab68d637292a60d7656dc33b1ba31112a3a20]
  V := [0x6d54f56215386245fe985da51889897f4cc0edc608dce14ca5701d97f935]
  inv := [(3, [0x39800001cc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_691_ok : n77_uu_okC n77_uu_c9_691 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 701)`. -/
def n77_uu_c9_701 : N17Cert where
  r := 9
  l := 701
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 25095843145
  G := [0x1000000040000001]
  M := [0xaf0000000100000]
  U := [0x685c3a0861009fe2c0eaa61ec524949402c5c5b93e2987413a1ecb728d0b]
  V := [0xc4b140eb78f62620cad6853e2be039fc044d9ab210d8206948c59d2466e]
  inv := [(3, [0x74c00000e9])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_701_ok : n77_uu_okC n77_uu_c9_701 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 709)`. -/
def n77_uu_c9_709 : N17Cert where
  r := 9
  l := 709
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 24812674252
  G := [0x1000000040000001]
  M := [0xb10000000100000]
  U := [0x4302490587151b5a20187c17d42d9b20ddb9244e2b50d6084328c0d53d87]
  V := [0x9658c551c91ac5f645495688f52c0b1c8ce3c01748a11358b69556990d6d]
  inv := [(3, [0x3b000001d8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_709_ok : n77_uu_okC n77_uu_c9_709 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 719)`. -/
def n77_uu_c9_719 : N17Cert where
  r := 9
  l := 719
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 24467574471
  G := [0x1000000040000001]
  M := [0xb38000000100000]
  U := [0x35a247e837115e20a98f03e532a4df641cb5ec97404074ae2d89e2418c2e]
  V := [0x8067f77600b1e8243e116f45283e1c63e6a08a00974080d8389f2aeb0243]
  inv := [(3, [0x77c00000ef])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_719_ok : n77_uu_okC n77_uu_c9_719 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 727)`. -/
def n77_uu_c9_727 : N17Cert where
  r := 9
  l := 727
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 24198330185
  G := [0x1000000040000001]
  M := [0xb58000000100000]
  U := [0x9ae3577e501960816c454659b021476dd2f84dd0780a28a16d26a89071b8]
  V := [0x79811145a89b593b2d205fc0b568190a8650048d94ec35acbf348e9180b8]
  inv := [(3, [0x3c800001e4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_727_ok : n77_uu_okC n77_uu_c9_727 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 733)`. -/
def n77_uu_c9_733 : N17Cert where
  r := 9
  l := 733
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 24000253813
  G := [0x1000000040000001]
  M := [0xb70000000100000]
  U := [0xb3c6b8a8724f06e2a8a46786644ed99c8b14826f3b4f3a291f1ad8745ed6]
  V := [0x672195760664eb394c66b0eaf3887a812d07825a5251e625c58fe803ddcd]
  inv := [(3, [0x3d000001e8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_733_ok : n77_uu_okC n77_uu_c9_733 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 739)`. -/
def n77_uu_c9_739 : N17Cert where
  r := 9
  l := 739
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 23805393836
  G := [0x1000000040000001]
  M := [0xb88000000100000]
  U := [0x815026b17a52d45469520c0ee4d8484b9b7628372e97b75acf53ebd86d1f]
  V := [0xb00c2685e57dc49352e026e9a77478349a0a9056532633f57da593925d93]
  inv := [(3, [0x3d800001ec])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_739_ok : n77_uu_okC n77_uu_c9_739 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 743)`. -/
def n77_uu_c9_743 : N17Cert where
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
theorem n77_uu_c9_743_ok : n77_uu_okC n77_uu_c9_743 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 751)`. -/
def n77_uu_c9_751 : N17Cert where
  r := 9
  l := 751
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 46850029413
  G := [0x1000000040000001]
  M := [0xbb8000000100000]
  U := [0xb04a8140a899803889e092da56d622929bc3789938972641a537c4aa7204]
  V := [0x3ddff1b59bb9a655e8eb3609aaba41b8850b593d034ac1b8b059d165267a]
  inv := [(3, [0x3e800001f4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_751_ok : n77_uu_okC n77_uu_c9_751 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 757)`. -/
def n77_uu_c9_757 : N17Cert where
  r := 9
  l := 757
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 46478694966
  G := [0x1000000040000001]
  M := [0xbd0000000100000]
  U := [0x31e280b1420958756ce9861df0ed0b2cd63860ea43df5a6698981948e60e]
  V := [0x99e71612865565546cb6b04756c0db57ea591dfa998f907d2e15d3b919da]
  inv := [(3, [0x3f000001f8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_757_ok : n77_uu_okC n77_uu_c9_757 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 761)`. -/
def n77_uu_c9_761 : N17Cert where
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
theorem n77_uu_c9_761_ok : n77_uu_okC n77_uu_c9_761 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 769)`. -/
def n77_uu_c9_769 : N17Cert where
  r := 9
  l := 769
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 45753409739
  G := [0x1000000040000001]
  M := [0xc00000000100000]
  U := [0xe5a37817652c887a919d8653d46854cb1872867e14a30200590eb7bc3e]
  V := [0x7d467b15462ac097719071d2a5c2d2930698e4a0920345598a3ca5c3b040]
  inv := [(3, [0x4000000200])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_769_ok : n77_uu_okC n77_uu_c9_769 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 773)`. -/
def n77_uu_c9_773 : N17Cert where
  r := 9
  l := 773
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 45516652121
  G := [0x1000000040000001]
  M := [0xc10000000100000]
  U := [0x1f1f688d152e1b81060f502d6af4b242459bbc554696f05df34968b7b4f4]
  V := [0xa2a64e8dd38974b143187c719b627a823f7d4f42e451574a04c95fad20b]
  inv := [(3, [0x80c0000101])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_773_ok : n77_uu_okC n77_uu_c9_773 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 787)`. -/
def n77_uu_c9_787 : N17Cert where
  r := 9
  l := 787
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 44706953099
  G := [0x1000000040000001]
  M := [0xc48000000100000]
  U := [0x6ac5db489a024388a6883ba2d09c496b9548b18fc14c24553073e2c69c14]
  V := [0x7f0c3082f89adee688d295add76ddc2062410c3f2de432846cada8640269]
  inv := [(3, [0x418000020c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_787_ok : n77_uu_okC n77_uu_c9_787 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 797)`. -/
def n77_uu_c9_797 : N17Cert where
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
theorem n77_uu_c9_797_ok : n77_uu_okC n77_uu_c9_797 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 809)`. -/
def n77_uu_c9_809 : N17Cert where
  r := 9
  l := 809
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 43491189233
  G := [0x1000000040000001]
  M := [0xca0000000100000]
  U := [0xa8d3d9058377aa4311e0590ec05b03ad0b8ae7110e5bc2fe4ca894e915a0]
  V := [0xa6eb80dcb863d9705598abb0a5258a85db21045a7a6a99942d3784c6465b]
  inv := [(3, [0x86c000010d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_809_ok : n77_uu_okC n77_uu_c9_809 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 811)`. -/
def n77_uu_c9_811 : N17Cert where
  r := 9
  l := 811
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 43383935992
  G := [0x1000000040000001]
  M := [0xca8000000100000]
  U := [0x6430ab55b8c24f556acf1b6ea3ba3918d16774bbbb0c6872b408ec3c704d]
  V := [0x18d02acc6613185837164fdef5b5532513d9b2c30a4894da11794053d4b4]
  inv := [(3, [0x438000021c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_811_ok : n77_uu_okC n77_uu_c9_811 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 821)`. -/
def n77_uu_c9_821 : N17Cert where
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
theorem n77_uu_c9_821_ok : n77_uu_okC n77_uu_c9_821 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 823)`. -/
def n77_uu_c9_823 : N17Cert where
  r := 9
  l := 823
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 42751363413
  G := [0x1000000040000001]
  M := [0xcd8000000100000]
  U := [0x9a0fbb8ebf4bec2080c320de96600d5462195e464509c0b6904aec255662]
  V := [0x118fc8cae157cca8d2f2a0cb73922f1ddfe829918ccd1529c10d9b39b00f]
  inv := [(3, [0x4480000224])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_823_ok : n77_uu_okC n77_uu_c9_823 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 827)`. -/
def n77_uu_c9_827 : N17Cert where
  r := 9
  l := 827
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 42544585356
  G := [0x1000000040000001]
  M := [0xce8000000100000]
  U := [0x394b372e3458012a21b4b5e8f62311c0e8e9c59e35a3ca850d16196365d0]
  V := [0x48915a2656c16af1666b8db046142ccb8949746c38e4c2ea0a165df635f4]
  inv := [(3, [0x89c0000113])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_827_ok : n77_uu_okC n77_uu_c9_827 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 829)`. -/
def n77_uu_c9_829 : N17Cert where
  r := 9
  l := 829
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 42441944619
  G := [0x1000000040000001]
  M := [0xcf0000000100000]
  U := [0x791df77dc0a25454785f495c5a3581568fb00e4d4a8e82768ba6988aca5e]
  V := [0x374dd1b21caae6f7a5bf1c1c02361b316f30569c08ec19925f31a5757e5d]
  inv := [(3, [0x4500000228])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_829_ok : n77_uu_okC n77_uu_c9_829 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 839)`. -/
def n77_uu_c9_839 : N17Cert where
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
theorem n77_uu_c9_839_ok : n77_uu_okC n77_uu_c9_839 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 853)`. -/
def n77_uu_c9_853 : N17Cert where
  r := 9
  l := 853
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 41247798463
  G := [0x1000000040000001]
  M := [0xd50000000100000]
  U := [0x23403da48730d5556f5681c22bc1f4f453590622ae9708a4a6f1d92055b]
  V := [0xfc73cfd46358187fa6e731dd9324e60cb498804b19a7166c122b2a2a644]
  inv := [(3, [0x4700000238])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_853_ok : n77_uu_okC n77_uu_c9_853 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 857)`. -/
def n77_uu_c9_857 : N17Cert where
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
theorem n77_uu_c9_857_ok : n77_uu_okC n77_uu_c9_857 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 859)`. -/
def n77_uu_c9_859 : N17Cert where
  r := 9
  l := 859
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 40959688113
  G := [0x1000000040000001]
  M := [0xd68000000100000]
  U := [0x7f1934dea6a23456781e7c73359410270f79db2b6c13cb6e3f2644e66933]
  V := [0x7f7115767910a99322b8685a71ff066c4bb3413e5cc255f7287e1b4bd612]
  inv := [(3, [0x478000023c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_859_ok : n77_uu_okC n77_uu_c9_859 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 863)`. -/
def n77_uu_c9_863 : N17Cert where
  r := 9
  l := 863
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 40769840196
  G := [0x1000000040000001]
  M := [0xd78000000100000]
  U := [0x2e21b2d591455ed7b8fbb90ef9b5d9bfc68cb08c6a836bb8a65a6cf6fd44]
  V := [0x1b540350203de284506c279650e2dfc825bbea321bab0821c74aaca2d0fa]
  inv := [(3, [0x8fc000011f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_863_ok : n77_uu_okC n77_uu_c9_863 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 877)`. -/
def n77_uu_c9_877 : N17Cert where
  r := 9
  l := 877
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 40119010364
  G := [0x1000000040000001]
  M := [0xdb0000000100000]
  U := [0x85d8e095c2428adb5524d50f18906574e7ac9dc5549847ed9c40363c06ce]
  V := [0x8c2fe3fc4f59ad8c3d3dc196c7c46a892507c9de8ba0526ccfbd4249f8a9]
  inv := [(3, [0x4900000248])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_877_ok : n77_uu_okC n77_uu_c9_877 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 881)`. -/
def n77_uu_c9_881 : N17Cert where
  r := 9
  l := 881
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 39936858217
  G := [0x1000000040000001]
  M := [0xdc0000000100000]
  U := [0xd2a0d73d9ab9189d52c54722f69a1d42da8c2ec19af4b8069173b573f00c]
  V := [0x2ed7567da791efc9d18d1a0fc3b25a3227688ade1067fa5ad7bff1d488ab]
  inv := [(3, [0x92c0000125])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_881_ok : n77_uu_okC n77_uu_c9_881 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 883)`. -/
def n77_uu_c9_883 : N17Cert where
  r := 9
  l := 883
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 39846401007
  G := [0x1000000040000001]
  M := [0xdc8000000100000]
  U := [0x4c4b45766465d00c589b13c264317bb7f67caf2081e947c04e2ca892c21e]
  V := [0x55ecfd36211cc20d5510a709a1cb3f8ce7722c431861ad64ebd02121caf2]
  inv := [(3, [0x498000024c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_883_ok : n77_uu_okC n77_uu_c9_883 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 887)`. -/
def n77_uu_c9_887 : N17Cert where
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
theorem n77_uu_c9_887_ok : n77_uu_okC n77_uu_c9_887 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 907)`. -/
def n77_uu_c9_907 : N17Cert where
  r := 9
  l := 907
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 38792030969
  G := [0x1000000040000001]
  M := [0xe28000000100000]
  U := [0x31f800ccfd659c249a6f0151d95db5b5aba89865c62ec988ec85eae786ac]
  V := [0x86f2ba6547425533ca0382b3601156cf727eceec32828387c4548e5e728]
  inv := [(3, [0x4b8000025c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_907_ok : n77_uu_okC n77_uu_c9_907 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 911)`. -/
def n77_uu_c9_911 : N17Cert where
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
theorem n77_uu_c9_911_ok : n77_uu_okC n77_uu_c9_911 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 919)`. -/
def n77_uu_c9_919 : N17Cert where
  r := 9
  l := 919
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 38285497377
  G := [0x1000000040000001]
  M := [0xe58000000100000]
  U := [0xb5987c720149e5c6e3d401c64bb65907149b32b212607ee747b854d9652]
  V := [0x9995b7b2a15fc87a08cf1b029dca33a8e3f15b6a239e6185c02354367ca9]
  inv := [(3, [0x4c80000264])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_919_ok : n77_uu_okC n77_uu_c9_919 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 929)`. -/
def n77_uu_c9_929 : N17Cert where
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
theorem n77_uu_c9_929_ok : n77_uu_okC n77_uu_c9_929 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 937)`. -/
def n77_uu_c9_937 : N17Cert where
  r := 9
  l := 937
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 75100047148
  G := [0x1000000040000001]
  M := [0xea0000000100000]
  U := [0x2d0786b77fd7f242c9fe8c53ab75903f6b86298daf2306a2c4cd0bfdd314]
  V := [0x9064ba68de63e1cd9585cf6e1412322cc081145a40952af4276194a0cafe]
  inv := [(3, [0x4e00000270])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_937_ok : n77_uu_okC n77_uu_c9_937 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 941)`. -/
def n77_uu_c9_941 : N17Cert where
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
theorem n77_uu_c9_941_ok : n77_uu_okC n77_uu_c9_941 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 947)`. -/
def n77_uu_c9_947 : N17Cert where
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
theorem n77_uu_c9_947_ok : n77_uu_okC n77_uu_c9_947 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 953)`. -/
def n77_uu_c9_953 : N17Cert where
  r := 9
  l := 953
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 73839185916
  G := [0x1000000040000001]
  M := [0xee0000000100000]
  U := [0xabed601c254fe418a08f1bc274d05a7b6398230632ad9daa65321f50e1ce]
  V := [0xaa7a40b3b52bc9bc509aa132f5692b515ee438ad688966bcfb6e92b29261]
  inv := [(3, [0x9ec000013d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_953_ok : n77_uu_okC n77_uu_c9_953 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 967)`. -/
def n77_uu_c9_967 : N17Cert where
  r := 9
  l := 967
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 72770159440
  G := [0x1000000040000001]
  M := [0xf18000000100000]
  U := [0xa6574c46d0c73c25f1321c8f310dd126c70ab25057797b928b13f67a8496]
  V := [0xcca22c8a0103c3d837c597b98386b3112dc7931a7cc0abb9289646294e39]
  inv := [(3, [0x5080000284])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_967_ok : n77_uu_okC n77_uu_c9_967 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 971)`. -/
def n77_uu_c9_971 : N17Cert where
  r := 9
  l := 971
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 72470385353
  G := [0x1000000040000001]
  M := [0xf28000000100000]
  U := [0xebf764524f654a3110c549d097526b038cd7c5adb62be364fd54b673e2d1]
  V := [0x3fc8f156d778b77b72562e98155edbe9713ca863da2da8ccd3bc4f1b6d8c]
  inv := [(3, [0xa1c0000143])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_971_ok : n77_uu_okC n77_uu_c9_971 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 977)`. -/
def n77_uu_c9_977 : N17Cert where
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
theorem n77_uu_c9_977_ok : n77_uu_okC n77_uu_c9_977 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 983)`. -/
def n77_uu_c9_983 : N17Cert where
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
theorem n77_uu_c9_983_ok : n77_uu_okC n77_uu_c9_983 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 991)`. -/
def n77_uu_c9_991 : N17Cert where
  r := 9
  l := 991
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 71007814509
  G := [0x1000000040000001]
  M := [0xf78000000100000]
  U := [0x11e62bcdf5d402f18a2da054f89d12e9f3454c69f2b6120c1018e43e2194]
  V := [0x262c4ad1add48d52c8c9a4073c442f871aa9226a733ac517be2d41d31176]
  inv := [(3, [0x5280000294])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_991_ok : n77_uu_okC n77_uu_c9_991 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 997)`. -/
def n77_uu_c9_997 : N17Cert where
  r := 9
  l := 997
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 70580485635
  G := [0x1000000040000001]
  M := [0xf90000000100000]
  U := [0x3666194b0156ed954ed2ce8f7b0e33f1b6304a437c7b6acb7947720e2016]
  V := [0x29cd454bb9c928b33c608688423a09114898538a81367093869d01ff78e6]
  inv := [(3, [0x5300000298])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_997_ok : n77_uu_okC n77_uu_c9_997 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1009)`. -/
def n77_uu_c9_1009 : N17Cert where
  r := 9
  l := 1009
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 69741074508
  G := [0x1000000040000001]
  M := [0xfc0000000100000]
  U := [0xe59414e6dcbeb68733a5765a0bc23c5cf53d8da413ecb4e52d5054e90307]
  V := [0xb8468bae566ee02b348d2bc4c34a630332e3f14066693b386fab31bbf09]
  inv := [(3, [0x54000002a0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1009_ok : n77_uu_okC n77_uu_c9_1009 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1013)`. -/
def n77_uu_c9_1013 : N17Cert where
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
theorem n77_uu_c9_1013_ok : n77_uu_okC n77_uu_c9_1013 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1019)`. -/
def n77_uu_c9_1019 : N17Cert where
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
theorem n77_uu_c9_1019_ok : n77_uu_okC n77_uu_c9_1019 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1021)`. -/
def n77_uu_c9_1021 : N17Cert where
  r := 9
  l := 1021
  f := 6
  K := 74
  k := 10
  s := 46
  mu := 68921394886
  G := [0x1000000040000001]
  M := [0xff0000000100000]
  U := [0x8bf25f61d1dfb39f00abcca5e99941b0181fd9fbfb55cf847936b08e96ea]
  V := [0xa206f4697d932901b79963cbc3cba39528b3140f913dd4b260bc6c61714b]
  inv := [(3, [0x55000002a8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1021_ok : n77_uu_okC n77_uu_c9_1021 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1031)`. -/
def n77_uu_c9_1031 : N17Cert where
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
theorem n77_uu_c9_1031_ok : n77_uu_okC n77_uu_c9_1031 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1033)`. -/
def n77_uu_c9_1033 : N17Cert where
  r := 9
  l := 1033
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 136241518253
  G := [0x40000000200000001]
  M := [0x20400000000400000]
  U := [0x54a0006dac53b036ce039c4c4ad8a00b012a1181b2e562ccfcb0ad54f63718fa54]
  V := [0x5e1d4a8a2f0f98e00ff3d42c86e9dd034e343184d80cc10df9dd5ba138491ce]
  inv := [(3, [0x2b0000002b0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1033_ok : n77_uu_okC n77_uu_c9_1033 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1039)`. -/
def n77_uu_c9_1039 : N17Cert where
  r := 9
  l := 1039
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 135454752989
  G := [0x40000000200000001]
  M := [0x20700000000400000]
  U := [0x1d6b1419a495b8adc5f87a20c198f60102d871c8b2c66d49fdc39c331e35983067]
  V := [0x7bcdda02399810b04a731d5f8399913c57acf587a13c3a29306238a480c35f692d]
  inv := [(3, [0x2b4000002b4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1039_ok : n77_uu_okC n77_uu_c9_1039 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1049)`. -/
def n77_uu_c9_1049 : N17Cert where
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
theorem n77_uu_c9_1049_ok : n77_uu_okC n77_uu_c9_1049 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1051)`. -/
def n77_uu_c9_1051 : N17Cert where
  r := 9
  l := 1051
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 133908171604
  G := [0x40000000200000001]
  M := [0x20d00000000400000]
  U := [0x5c0339782a576c955311a77ae3696089b4b43115f89f02ca0d6720a622a4c121bc]
  V := [0x362e045892f26e1a9a5148656f146839312acb11a8d93d4c2db69b72e503d14bac]
  inv := [(3, [0x2bc000002bc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1051_ok : n77_uu_okC n77_uu_c9_1051 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1061)`. -/
def n77_uu_c9_1061 : N17Cert where
  r := 9
  l := 1061
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 132646077621
  G := [0x40000000200000001]
  M := [0x21200000000400000]
  U := [0x49841cef34d14a67197310304a70523c60d284cd00842487952a234632e5928232]
  V := [0x220ac0912366ecafd42b821805809a8c542a86d52a40410d91b49bb4b07f9b538a]
  inv := [(3, [0x58600000161])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1061_ok : n77_uu_okC n77_uu_c9_1061 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1063)`. -/
def n77_uu_c9_1063 : N17Cert where
  r := 9
  l := 1063
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 132396508331
  G := [0x40000000200000001]
  M := [0x21300000000400000]
  U := [0x6225707d29a2844c5a72461fcea037840376d5939c1b44ee9ccb0f835a834223bd]
  V := [0x264e4b2861128395e82b1446201d4a6a31a3604eadf19e7893939853aab8c334c]
  inv := [(3, [0x2c4000002c4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1063_ok : n77_uu_okC n77_uu_c9_1063 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1069)`. -/
def n77_uu_c9_1069 : N17Cert where
  r := 9
  l := 1069
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 131653403513
  G := [0x40000000200000001]
  M := [0x21600000000400000]
  U := [0xb8db5198177c24d574b044302d1910645fa4d8392812a2f20ff21f218d9de5af9]
  V := [0x480704678e411c451abbd54f67342129f72678df12520068bdbc10b1d8614338aa]
  inv := [(3, [0x2c8000002c8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1069_ok : n77_uu_okC n77_uu_c9_1069 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1087)`. -/
def n77_uu_c9_1087 : N17Cert where
  r := 9
  l := 1087
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 129473310355
  G := [0x40000000200000001]
  M := [0x21f00000000400000]
  U := [0x2823a86b07b0122e914a8f266c81d323206a0c4469f210cd09f18ad290aed5ba5e]
  V := [0x3026f529424422f0d649817c07e5b42f26d8a3d25b2044ec7d4d8fd39a7b505ab6]
  inv := [(3, [0x2d4000002d4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1087_ok : n77_uu_okC n77_uu_c9_1087 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1091)`. -/
def n77_uu_c9_1091 : N17Cert where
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
theorem n77_uu_c9_1091_ok : n77_uu_okC n77_uu_c9_1091 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1093)`. -/
def n77_uu_c9_1093 : N17Cert where
  r := 9
  l := 1093
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 128762569402
  G := [0x40000000200000001]
  M := [0x22200000000400000]
  U := [0x2a602d3c09b590be5943d66fe05568a1b7665bd1935c38412d758df7f281c619c1]
  V := [0x848489140327c8fe5dd3d0392a601737b2ccc702800787a0a4912f20990106b8f9]
  inv := [(3, [0x2d8000002d8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1093_ok : n77_uu_okC n77_uu_c9_1093 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1097)`. -/
def n77_uu_c9_1097 : N17Cert where
  r := 9
  l := 1097
  f := 6
  K := 74
  k := 11
  s := 47
  mu := 128293061400
  G := [0x40000000200000001]
  M := [0x22400000000400000]
  U := [0x122c5059a614b43e557a9e1a0de01dbc27087957243a1384482286d046358038ad]
  V := [0x73e8c1911842bc6cdee2a978ebeca6bdb8304cc371281b25e55b962556b6551017]
  inv := [(3, [0x5b60000016d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c9_1097_ok : n77_uu_okC n77_uu_c9_1097 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1103)`. -/
def n77_uu_c9_1103 : N17Cert where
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
theorem n77_uu_c9_1103_ok : n77_uu_okC n77_uu_c9_1103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (9, 1109)`. -/
def n77_uu_c9_1109 : N17Cert where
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
theorem n77_uu_c9_1109_ok : n77_uu_okC n77_uu_c9_1109 = true := by decide +kernel

/-- The certificates for `r = 9`. -/
def n77_uu_T9 : List N17Cert :=
  [n77_uu_c9_5, n77_uu_c9_7, n77_uu_c9_11, n77_uu_c9_13, n77_uu_c9_17, n77_uu_c9_19,
   n77_uu_c9_23, n77_uu_c9_29, n77_uu_c9_31, n77_uu_c9_37, n77_uu_c9_41, n77_uu_c9_43,
   n77_uu_c9_47, n77_uu_c9_53, n77_uu_c9_59, n77_uu_c9_61, n77_uu_c9_67, n77_uu_c9_71,
   n77_uu_c9_73, n77_uu_c9_79, n77_uu_c9_83, n77_uu_c9_89, n77_uu_c9_97, n77_uu_c9_101,
   n77_uu_c9_103, n77_uu_c9_107, n77_uu_c9_109, n77_uu_c9_113, n77_uu_c9_127, n77_uu_c9_131,
   n77_uu_c9_137, n77_uu_c9_139, n77_uu_c9_149, n77_uu_c9_151, n77_uu_c9_157, n77_uu_c9_163,
   n77_uu_c9_167, n77_uu_c9_173, n77_uu_c9_179, n77_uu_c9_181, n77_uu_c9_191, n77_uu_c9_193,
   n77_uu_c9_197, n77_uu_c9_199, n77_uu_c9_211, n77_uu_c9_223, n77_uu_c9_227, n77_uu_c9_229,
   n77_uu_c9_233, n77_uu_c9_239, n77_uu_c9_241, n77_uu_c9_251, n77_uu_c9_257, n77_uu_c9_263,
   n77_uu_c9_269, n77_uu_c9_271, n77_uu_c9_277, n77_uu_c9_281, n77_uu_c9_283, n77_uu_c9_293,
   n77_uu_c9_307, n77_uu_c9_311, n77_uu_c9_313, n77_uu_c9_317, n77_uu_c9_331, n77_uu_c9_337,
   n77_uu_c9_347, n77_uu_c9_349, n77_uu_c9_353, n77_uu_c9_359, n77_uu_c9_367, n77_uu_c9_373,
   n77_uu_c9_379, n77_uu_c9_383, n77_uu_c9_389, n77_uu_c9_397, n77_uu_c9_401, n77_uu_c9_409,
   n77_uu_c9_419, n77_uu_c9_421, n77_uu_c9_431, n77_uu_c9_433, n77_uu_c9_439, n77_uu_c9_443,
   n77_uu_c9_449, n77_uu_c9_457, n77_uu_c9_461, n77_uu_c9_463, n77_uu_c9_467, n77_uu_c9_479,
   n77_uu_c9_487, n77_uu_c9_491, n77_uu_c9_499, n77_uu_c9_503, n77_uu_c9_509, n77_uu_c9_521,
   n77_uu_c9_523, n77_uu_c9_541, n77_uu_c9_547, n77_uu_c9_557, n77_uu_c9_563, n77_uu_c9_569,
   n77_uu_c9_571, n77_uu_c9_577, n77_uu_c9_587, n77_uu_c9_593, n77_uu_c9_599, n77_uu_c9_601,
   n77_uu_c9_607, n77_uu_c9_613, n77_uu_c9_617, n77_uu_c9_619, n77_uu_c9_631, n77_uu_c9_641,
   n77_uu_c9_643, n77_uu_c9_647, n77_uu_c9_653, n77_uu_c9_659, n77_uu_c9_661, n77_uu_c9_673,
   n77_uu_c9_677, n77_uu_c9_683, n77_uu_c9_691, n77_uu_c9_701, n77_uu_c9_709, n77_uu_c9_719,
   n77_uu_c9_727, n77_uu_c9_733, n77_uu_c9_739, n77_uu_c9_743, n77_uu_c9_751, n77_uu_c9_757,
   n77_uu_c9_761, n77_uu_c9_769, n77_uu_c9_773, n77_uu_c9_787, n77_uu_c9_797, n77_uu_c9_809,
   n77_uu_c9_811, n77_uu_c9_821, n77_uu_c9_823, n77_uu_c9_827, n77_uu_c9_829, n77_uu_c9_839,
   n77_uu_c9_853, n77_uu_c9_857, n77_uu_c9_859, n77_uu_c9_863, n77_uu_c9_877, n77_uu_c9_881,
   n77_uu_c9_883, n77_uu_c9_887, n77_uu_c9_907, n77_uu_c9_911, n77_uu_c9_919, n77_uu_c9_929,
   n77_uu_c9_937, n77_uu_c9_941, n77_uu_c9_947, n77_uu_c9_953, n77_uu_c9_967, n77_uu_c9_971,
   n77_uu_c9_977, n77_uu_c9_983, n77_uu_c9_991, n77_uu_c9_997, n77_uu_c9_1009, n77_uu_c9_1013,
   n77_uu_c9_1019, n77_uu_c9_1021, n77_uu_c9_1031, n77_uu_c9_1033, n77_uu_c9_1039,
   n77_uu_c9_1049, n77_uu_c9_1051, n77_uu_c9_1061, n77_uu_c9_1063, n77_uu_c9_1069,
   n77_uu_c9_1087, n77_uu_c9_1091, n77_uu_c9_1093, n77_uu_c9_1097, n77_uu_c9_1103,
   n77_uu_c9_1109]

theorem n77_uu_T9_ok : n77_uu_AllOk n77_uu_T9 :=
  n77_uu_allOk_cons n77_uu_c9_5_ok <| n77_uu_allOk_cons n77_uu_c9_7_ok <| n77_uu_allOk_cons
    n77_uu_c9_11_ok <| n77_uu_allOk_cons n77_uu_c9_13_ok <| n77_uu_allOk_cons n77_uu_c9_17_ok <|
    n77_uu_allOk_cons n77_uu_c9_19_ok <| n77_uu_allOk_cons n77_uu_c9_23_ok <| n77_uu_allOk_cons
    n77_uu_c9_29_ok <| n77_uu_allOk_cons n77_uu_c9_31_ok <| n77_uu_allOk_cons n77_uu_c9_37_ok <|
    n77_uu_allOk_cons n77_uu_c9_41_ok <| n77_uu_allOk_cons n77_uu_c9_43_ok <| n77_uu_allOk_cons
    n77_uu_c9_47_ok <| n77_uu_allOk_cons n77_uu_c9_53_ok <| n77_uu_allOk_cons n77_uu_c9_59_ok <|
    n77_uu_allOk_cons n77_uu_c9_61_ok <| n77_uu_allOk_cons n77_uu_c9_67_ok <| n77_uu_allOk_cons
    n77_uu_c9_71_ok <| n77_uu_allOk_cons n77_uu_c9_73_ok <| n77_uu_allOk_cons n77_uu_c9_79_ok <|
    n77_uu_allOk_cons n77_uu_c9_83_ok <| n77_uu_allOk_cons n77_uu_c9_89_ok <| n77_uu_allOk_cons
    n77_uu_c9_97_ok <| n77_uu_allOk_cons n77_uu_c9_101_ok <| n77_uu_allOk_cons n77_uu_c9_103_ok
    <| n77_uu_allOk_cons n77_uu_c9_107_ok <| n77_uu_allOk_cons n77_uu_c9_109_ok <|
    n77_uu_allOk_cons n77_uu_c9_113_ok <| n77_uu_allOk_cons n77_uu_c9_127_ok <|
    n77_uu_allOk_cons n77_uu_c9_131_ok <| n77_uu_allOk_cons n77_uu_c9_137_ok <|
    n77_uu_allOk_cons n77_uu_c9_139_ok <| n77_uu_allOk_cons n77_uu_c9_149_ok <|
    n77_uu_allOk_cons n77_uu_c9_151_ok <| n77_uu_allOk_cons n77_uu_c9_157_ok <|
    n77_uu_allOk_cons n77_uu_c9_163_ok <| n77_uu_allOk_cons n77_uu_c9_167_ok <|
    n77_uu_allOk_cons n77_uu_c9_173_ok <| n77_uu_allOk_cons n77_uu_c9_179_ok <|
    n77_uu_allOk_cons n77_uu_c9_181_ok <| n77_uu_allOk_cons n77_uu_c9_191_ok <|
    n77_uu_allOk_cons n77_uu_c9_193_ok <| n77_uu_allOk_cons n77_uu_c9_197_ok <|
    n77_uu_allOk_cons n77_uu_c9_199_ok <| n77_uu_allOk_cons n77_uu_c9_211_ok <|
    n77_uu_allOk_cons n77_uu_c9_223_ok <| n77_uu_allOk_cons n77_uu_c9_227_ok <|
    n77_uu_allOk_cons n77_uu_c9_229_ok <| n77_uu_allOk_cons n77_uu_c9_233_ok <|
    n77_uu_allOk_cons n77_uu_c9_239_ok <| n77_uu_allOk_cons n77_uu_c9_241_ok <|
    n77_uu_allOk_cons n77_uu_c9_251_ok <| n77_uu_allOk_cons n77_uu_c9_257_ok <|
    n77_uu_allOk_cons n77_uu_c9_263_ok <| n77_uu_allOk_cons n77_uu_c9_269_ok <|
    n77_uu_allOk_cons n77_uu_c9_271_ok <| n77_uu_allOk_cons n77_uu_c9_277_ok <|
    n77_uu_allOk_cons n77_uu_c9_281_ok <| n77_uu_allOk_cons n77_uu_c9_283_ok <|
    n77_uu_allOk_cons n77_uu_c9_293_ok <| n77_uu_allOk_cons n77_uu_c9_307_ok <|
    n77_uu_allOk_cons n77_uu_c9_311_ok <| n77_uu_allOk_cons n77_uu_c9_313_ok <|
    n77_uu_allOk_cons n77_uu_c9_317_ok <| n77_uu_allOk_cons n77_uu_c9_331_ok <|
    n77_uu_allOk_cons n77_uu_c9_337_ok <| n77_uu_allOk_cons n77_uu_c9_347_ok <|
    n77_uu_allOk_cons n77_uu_c9_349_ok <| n77_uu_allOk_cons n77_uu_c9_353_ok <|
    n77_uu_allOk_cons n77_uu_c9_359_ok <| n77_uu_allOk_cons n77_uu_c9_367_ok <|
    n77_uu_allOk_cons n77_uu_c9_373_ok <| n77_uu_allOk_cons n77_uu_c9_379_ok <|
    n77_uu_allOk_cons n77_uu_c9_383_ok <| n77_uu_allOk_cons n77_uu_c9_389_ok <|
    n77_uu_allOk_cons n77_uu_c9_397_ok <| n77_uu_allOk_cons n77_uu_c9_401_ok <|
    n77_uu_allOk_cons n77_uu_c9_409_ok <| n77_uu_allOk_cons n77_uu_c9_419_ok <|
    n77_uu_allOk_cons n77_uu_c9_421_ok <| n77_uu_allOk_cons n77_uu_c9_431_ok <|
    n77_uu_allOk_cons n77_uu_c9_433_ok <| n77_uu_allOk_cons n77_uu_c9_439_ok <|
    n77_uu_allOk_cons n77_uu_c9_443_ok <| n77_uu_allOk_cons n77_uu_c9_449_ok <|
    n77_uu_allOk_cons n77_uu_c9_457_ok <| n77_uu_allOk_cons n77_uu_c9_461_ok <|
    n77_uu_allOk_cons n77_uu_c9_463_ok <| n77_uu_allOk_cons n77_uu_c9_467_ok <|
    n77_uu_allOk_cons n77_uu_c9_479_ok <| n77_uu_allOk_cons n77_uu_c9_487_ok <|
    n77_uu_allOk_cons n77_uu_c9_491_ok <| n77_uu_allOk_cons n77_uu_c9_499_ok <|
    n77_uu_allOk_cons n77_uu_c9_503_ok <| n77_uu_allOk_cons n77_uu_c9_509_ok <|
    n77_uu_allOk_cons n77_uu_c9_521_ok <| n77_uu_allOk_cons n77_uu_c9_523_ok <|
    n77_uu_allOk_cons n77_uu_c9_541_ok <| n77_uu_allOk_cons n77_uu_c9_547_ok <|
    n77_uu_allOk_cons n77_uu_c9_557_ok <| n77_uu_allOk_cons n77_uu_c9_563_ok <|
    n77_uu_allOk_cons n77_uu_c9_569_ok <| n77_uu_allOk_cons n77_uu_c9_571_ok <|
    n77_uu_allOk_cons n77_uu_c9_577_ok <| n77_uu_allOk_cons n77_uu_c9_587_ok <|
    n77_uu_allOk_cons n77_uu_c9_593_ok <| n77_uu_allOk_cons n77_uu_c9_599_ok <|
    n77_uu_allOk_cons n77_uu_c9_601_ok <| n77_uu_allOk_cons n77_uu_c9_607_ok <|
    n77_uu_allOk_cons n77_uu_c9_613_ok <| n77_uu_allOk_cons n77_uu_c9_617_ok <|
    n77_uu_allOk_cons n77_uu_c9_619_ok <| n77_uu_allOk_cons n77_uu_c9_631_ok <|
    n77_uu_allOk_cons n77_uu_c9_641_ok <| n77_uu_allOk_cons n77_uu_c9_643_ok <|
    n77_uu_allOk_cons n77_uu_c9_647_ok <| n77_uu_allOk_cons n77_uu_c9_653_ok <|
    n77_uu_allOk_cons n77_uu_c9_659_ok <| n77_uu_allOk_cons n77_uu_c9_661_ok <|
    n77_uu_allOk_cons n77_uu_c9_673_ok <| n77_uu_allOk_cons n77_uu_c9_677_ok <|
    n77_uu_allOk_cons n77_uu_c9_683_ok <| n77_uu_allOk_cons n77_uu_c9_691_ok <|
    n77_uu_allOk_cons n77_uu_c9_701_ok <| n77_uu_allOk_cons n77_uu_c9_709_ok <|
    n77_uu_allOk_cons n77_uu_c9_719_ok <| n77_uu_allOk_cons n77_uu_c9_727_ok <|
    n77_uu_allOk_cons n77_uu_c9_733_ok <| n77_uu_allOk_cons n77_uu_c9_739_ok <|
    n77_uu_allOk_cons n77_uu_c9_743_ok <| n77_uu_allOk_cons n77_uu_c9_751_ok <|
    n77_uu_allOk_cons n77_uu_c9_757_ok <| n77_uu_allOk_cons n77_uu_c9_761_ok <|
    n77_uu_allOk_cons n77_uu_c9_769_ok <| n77_uu_allOk_cons n77_uu_c9_773_ok <|
    n77_uu_allOk_cons n77_uu_c9_787_ok <| n77_uu_allOk_cons n77_uu_c9_797_ok <|
    n77_uu_allOk_cons n77_uu_c9_809_ok <| n77_uu_allOk_cons n77_uu_c9_811_ok <|
    n77_uu_allOk_cons n77_uu_c9_821_ok <| n77_uu_allOk_cons n77_uu_c9_823_ok <|
    n77_uu_allOk_cons n77_uu_c9_827_ok <| n77_uu_allOk_cons n77_uu_c9_829_ok <|
    n77_uu_allOk_cons n77_uu_c9_839_ok <| n77_uu_allOk_cons n77_uu_c9_853_ok <|
    n77_uu_allOk_cons n77_uu_c9_857_ok <| n77_uu_allOk_cons n77_uu_c9_859_ok <|
    n77_uu_allOk_cons n77_uu_c9_863_ok <| n77_uu_allOk_cons n77_uu_c9_877_ok <|
    n77_uu_allOk_cons n77_uu_c9_881_ok <| n77_uu_allOk_cons n77_uu_c9_883_ok <|
    n77_uu_allOk_cons n77_uu_c9_887_ok <| n77_uu_allOk_cons n77_uu_c9_907_ok <|
    n77_uu_allOk_cons n77_uu_c9_911_ok <| n77_uu_allOk_cons n77_uu_c9_919_ok <|
    n77_uu_allOk_cons n77_uu_c9_929_ok <| n77_uu_allOk_cons n77_uu_c9_937_ok <|
    n77_uu_allOk_cons n77_uu_c9_941_ok <| n77_uu_allOk_cons n77_uu_c9_947_ok <|
    n77_uu_allOk_cons n77_uu_c9_953_ok <| n77_uu_allOk_cons n77_uu_c9_967_ok <|
    n77_uu_allOk_cons n77_uu_c9_971_ok <| n77_uu_allOk_cons n77_uu_c9_977_ok <|
    n77_uu_allOk_cons n77_uu_c9_983_ok <| n77_uu_allOk_cons n77_uu_c9_991_ok <|
    n77_uu_allOk_cons n77_uu_c9_997_ok <| n77_uu_allOk_cons n77_uu_c9_1009_ok <|
    n77_uu_allOk_cons n77_uu_c9_1013_ok <| n77_uu_allOk_cons n77_uu_c9_1019_ok <|
    n77_uu_allOk_cons n77_uu_c9_1021_ok <| n77_uu_allOk_cons n77_uu_c9_1031_ok <|
    n77_uu_allOk_cons n77_uu_c9_1033_ok <| n77_uu_allOk_cons n77_uu_c9_1039_ok <|
    n77_uu_allOk_cons n77_uu_c9_1049_ok <| n77_uu_allOk_cons n77_uu_c9_1051_ok <|
    n77_uu_allOk_cons n77_uu_c9_1061_ok <| n77_uu_allOk_cons n77_uu_c9_1063_ok <|
    n77_uu_allOk_cons n77_uu_c9_1069_ok <| n77_uu_allOk_cons n77_uu_c9_1087_ok <|
    n77_uu_allOk_cons n77_uu_c9_1091_ok <| n77_uu_allOk_cons n77_uu_c9_1093_ok <|
    n77_uu_allOk_cons n77_uu_c9_1097_ok <| n77_uu_allOk_cons n77_uu_c9_1103_ok <|
    n77_uu_allOk_cons n77_uu_c9_1109_ok <| n77_uu_allOk_nil

/-- The certificate for `(r, ℓ) = (11, 3)`. -/
def n77_uu_c11_3 : N17Cert where
  r := 11
  l := 3
  f := 10
  K := 22
  k := 2
  s := 12
  mu := 1366
  G := [0x155555]
  M := [0x90000]
  U := [0x8284a62564a2a01180415010]
  V := [0x6811116255aa598851912a148]
  inv := [(11, [0x61861])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_3_ok : n77_uu_okC n77_uu_c11_3 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 5)`. -/
def n77_uu_c11_5 : N17Cert where
  r := 11
  l := 5
  f := 10
  K := 28
  k := 3
  s := 16
  mu := 13108
  G := [0x49249249]
  M := [0x21000000]
  U := [0x1b42061151c61391b3196494d20a481b253064]
  V := [0x30926101242cb89a00144b92070b20345c261]
  inv := [(11, [0x23444688])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_5_ok : n77_uu_okC n77_uu_c11_5 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 7)`. -/
def n77_uu_c11_7 : N17Cert where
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
theorem n77_uu_c11_7_ok : n77_uu_okC n77_uu_c11_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 13)`. -/
def n77_uu_c11_13 : N17Cert where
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
theorem n77_uu_c11_13_ok : n77_uu_okC n77_uu_c11_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 17)`. -/
def n77_uu_c11_17 : N17Cert where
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
theorem n77_uu_c11_17_ok : n77_uu_okC n77_uu_c11_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 19)`. -/
def n77_uu_c11_19 : N17Cert where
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
theorem n77_uu_c11_19_ok : n77_uu_okC n77_uu_c11_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 23)`. -/
def n77_uu_c11_23 : N17Cert where
  r := 11
  l := 23
  f := 10
  K := 44
  k := 5
  s := 26
  mu := 2917777
  G := [0x4210842108421]
  M := [0x2c10000000000]
  U := [0x26d55186aa0e413cb41b6135ade920541b5813ab968054306d4cd2308c858e6]
  V := [0x12e58aca8a9f05ccce4324fa45421bda8b08291a26234eb11465301dac11d4f]
  inv := [(11, [0x443214c74254])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_23_ok : n77_uu_okC n77_uu_c11_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 29)`. -/
def n77_uu_c11_29 : N17Cert where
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
theorem n77_uu_c11_29_ok : n77_uu_okC n77_uu_c11_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 31)`. -/
def n77_uu_c11_31 : N17Cert where
  r := 11
  l := 31
  f := 10
  K := 46
  k := 5
  s := 27
  mu := 4329605
  G := [0x4210842108421]
  M := [0x3c10000000000]
  U := [0x2c24c2421dfc2aaa75510f5c15fec16efdfb5eb10980a66f4e3a279b47d8d2a]
  V := [0x1bddf41bb6ec422aeae8ce153d52f2e783766633e34de6899c2808347577a4d]
  inv := [(11, [0x1dc5e5162cc50])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_31_ok : n77_uu_okC n77_uu_c11_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 37)`. -/
def n77_uu_c11_37 : N17Cert where
  r := 11
  l := 37
  f := 10
  K := 48
  k := 6
  s := 29
  mu := 14510025
  G := [0x1041041041041041]
  M := [0x901000000000000]
  U := [0x6df4956ca1c001864e2461044203c635388f8638511d35411da79b6da88f3485d2645614595]
  V := [0x44031668d8dc12275958e5c005a8d18114cd6004d00c22a275f29c1871e19176c181975d5a2]
  inv := [(11, [0x29478335784641a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_37_ok : n77_uu_okC n77_uu_c11_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 41)`. -/
def n77_uu_c11_41 : N17Cert where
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
theorem n77_uu_c11_41_ok : n77_uu_okC n77_uu_c11_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 43)`. -/
def n77_uu_c11_43 : N17Cert where
  r := 11
  l := 43
  f := 10
  K := 48
  k := 6
  s := 29
  mu := 12485371
  G := [0x1041041041041041]
  M := [0xa81000000000000]
  U := [0x21a76481895619c8e206475310b7496a2440a8845c5196262de7d27454007990a701e7cf893]
  V := [0x2ea5685cf6927c101c3de00f4674cd8e54da5017cd8552e26c310668a30f2ce4d07d9414980]
  inv := [(11, [0x9e37db5d33cb1c3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_43_ok : n77_uu_okC n77_uu_c11_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 47)`. -/
def n77_uu_c11_47 : N17Cert where
  r := 11
  l := 47
  f := 10
  K := 50
  k := 6
  s := 30
  mu := 22845571
  G := [0x1041041041041041]
  M := [0xb81000000000000]
  U := [0x99600c2aa6878a21507a3866354126244016657a9934b009059aa44de58741d6616e68c32e3]
  V := [0x8aca564406553e84ad6951dd156a183a43eb6079ce9088018a201a70d9df9d3466457a5eb94]
  inv := [(11, [0x46211598866a31d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_47_ok : n77_uu_okC n77_uu_c11_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 53)`. -/
def n77_uu_c11_53 : N17Cert where
  r := 11
  l := 53
  f := 10
  K := 50
  k := 6
  s := 30
  mu := 20259280
  G := [0x1041041041041041]
  M := [0xd01000000000000]
  U := [0xa5614b5741da8801de2b12671130512973c2b5f1c898c5e522a360b44b6db5e920b343905e7]
  V := [0x61f168183b963b084211f548bc635ec066b084c4240890434e160c33318f2038d66436a194b]
  inv := [(11, [0x6304eb3a626111c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_53_ok : n77_uu_okC n77_uu_c11_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 59)`. -/
def n77_uu_c11_59 : N17Cert where
  r := 11
  l := 59
  f := 10
  K := 52
  k := 6
  s := 31
  mu := 36398028
  G := [0x1041041041041041]
  M := [0xe81000000000000]
  U := [0x596a9b986613275507b8941b3acb40e09a9494a2a346e8e01adb51e0a188080252841b9fae8]
  V := [0xb68944656644cae914b087b6dde0a98c7dbaae877858e49ca27d24c4505d31869e231db98d0]
  inv := [(11, [0x420c05565d4a6aa])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_59_ok : n77_uu_okC n77_uu_c11_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 61)`. -/
def n77_uu_c11_61 : N17Cert where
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
theorem n77_uu_c11_61_ok : n77_uu_okC n77_uu_c11_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 67)`. -/
def n77_uu_c11_67 : N17Cert where
  r := 11
  l := 67
  f := 10
  K := 52
  k := 7
  s := 32
  mu := 64103990
  G := [0x408102040810204081]
  M := [0x210100000000000000]
  U := [
    0x18341830d37240553b1ab84094001d8d630971412e458b6a34f2f36953096078eb3745cd8b1a0df0b7434886]
  V := [
    0x39b7e99fb972819b944e11a3446083d74546982425f9750d4ab864adc9174f4f9f4f0211164205a12238b3b]
  inv := [(11, [0x30c2460f2454c1b3c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_67_ok : n77_uu_okC n77_uu_c11_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 71)`. -/
def n77_uu_c11_71 : N17Cert where
  r := 11
  l := 71
  f := 10
  K := 54
  k := 7
  s := 33
  mu := 120984995
  G := [0x408102040810204081]
  M := [0x230100000000000000]
  U := [
    0xa3a243ceaa309cdbf34b85155c255a54680c041c509864addf152650a1a0a607244511e8140345a43c9151f]
  V := [
    0x1302388cc197d05c808d09d2916c879b1e380ba265c8ba384dd215628eb88ab4dbb26c451b6499b0e8031bc6]
  inv := [(11, [0x1d2d404c3406698c8c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_71_ok : n77_uu_okC n77_uu_c11_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 73)`. -/
def n77_uu_c11_73 : N17Cert where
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
theorem n77_uu_c11_73_ok : n77_uu_okC n77_uu_c11_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 79)`. -/
def n77_uu_c11_79 : N17Cert where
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
theorem n77_uu_c11_79_ok : n77_uu_okC n77_uu_c11_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 83)`. -/
def n77_uu_c11_83 : N17Cert where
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
theorem n77_uu_c11_83_ok : n77_uu_okC n77_uu_c11_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 89)`. -/
def n77_uu_c11_89 : N17Cert where
  r := 11
  l := 89
  f := 10
  K := 56
  k := 7
  s := 34
  mu := 193032239
  G := [0x408102040810204081]
  M := [0x2c0100000000000000]
  U := [
    0x149d343119f22524be4b1d4b37ea04806a48cd8a142c2d6caa7258f45689514210fa6ae438514ec497ab9ba4]
  V := [
    0x5587c21fb61c4e0d6721e8105f0412064086025c68438b00608c8ec5f104a4c6a80eee3cb767034e7f14f3a]
  inv := [(11, [0x41030814307102450])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_89_ok : n77_uu_okC n77_uu_c11_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 97)`. -/
def n77_uu_c11_97 : N17Cert where
  r := 11
  l := 97
  f := 10
  K := 56
  k := 7
  s := 34
  mu := 177112054
  G := [0x408102040810204081]
  M := [0x300100000000000000]
  U := [
    0xd201694ecaad05fbb086232a20028b59375c134ec234269581952c480019140723746e22f04893932cdf003]
  V := [
    0x29ca66f80b5497d380289ead633520ba629272d7a9280a587883f3a497c30af17c528369067b32d1c6ef6153]
  inv := [(11, [0x1658473cd4622f4434])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_97_ok : n77_uu_okC n77_uu_c11_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 101)`. -/
def n77_uu_c11_101 : N17Cert where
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
theorem n77_uu_c11_101_ok : n77_uu_okC n77_uu_c11_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 103)`. -/
def n77_uu_c11_103 : N17Cert where
  r := 11
  l := 103
  f := 10
  K := 56
  k := 7
  s := 34
  mu := 166794847
  G := [0x408102040810204081]
  M := [0x330100000000000000]
  U := [
    0x98d61c90ad5dade005c120363cc01a1446da30d15d0bb5c80b7c4314c12d665f992322bc0eec3b56d4087]
  V := [
    0xcd9c1581218cf80b76822f073a5078468de3030b818a169812d0238045b3af04dc497c9c8045c7ddc84aa13]
  inv := [(11, [0xe38a8252c1ba4974a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_103_ok : n77_uu_okC n77_uu_c11_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 107)`. -/
def n77_uu_c11_107 : N17Cert where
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
theorem n77_uu_c11_107_ok : n77_uu_okC n77_uu_c11_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 109)`. -/
def n77_uu_c11_109 : N17Cert where
  r := 11
  l := 109
  f := 10
  K := 58
  k := 7
  s := 35
  mu := 315226958
  G := [0x408102040810204081]
  M := [0x360100000000000000]
  U := [
    0xb070859c113231a9768a10949831818b27341ea4da31c1cc620752de5c08264750b2f0f0a27196ce687e8c1]
  V := [
    0x1bac4193483bed72da0d81f8bc55cc59c60f428972caa8c18726a8ebc36772a5c4118da1bb4f4b30d4c3f183]
  inv := [(11, [0x31d99f15db14e74989])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_109_ok : n77_uu_okC n77_uu_c11_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 113)`. -/
def n77_uu_c11_113 : N17Cert where
  r := 11
  l := 113
  f := 10
  K := 58
  k := 7
  s := 35
  mu := 304068482
  G := [0x408102040810204081]
  M := [0x380100000000000000]
  U := [
    0x1a5e9e0a19166e330963373c36901c33dce82a0a49706844589eeb420d4a24fb46a25268c5dc8b29bbc9e38c]
  V := [
    0x26b721195c4b06c320bf8e8540762861ac42a196825e3cd5454c4cb8338439852685e5b13e3f18663934ec1e]
  inv := [(11, [0x14d214cee147b98f47])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_113_ok : n77_uu_okC n77_uu_c11_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 127)`. -/
def n77_uu_c11_127 : N17Cert where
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
theorem n77_uu_c11_127_ok : n77_uu_okC n77_uu_c11_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 131)`. -/
def n77_uu_c11_131 : N17Cert where
  r := 11
  l := 131
  f := 10
  K := 58
  k := 8
  s := 36
  mu := 524576159
  G := [0x101010101010101010101]
  M := [0x82010000000000000000]
  U := [
    0x247b270525,
    0x35320d60646e0b3d2233790d114063602e18537b3e09370a5d497c720d566326534c731b770e2f213e50203725]
  V := [
    0x7f2b297512,
    0x4f2d1d64675c143e126e140c50085331794d4c4f6d714e4765475c11171f090d2a5f1a6072043070334112667f]
  inv := [(11, [0x776b5f53473b2f23170b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_131_ok : n77_uu_okC n77_uu_c11_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 137)`. -/
def n77_uu_c11_137 : N17Cert where
  r := 11
  l := 137
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 1003204040
  G := [0x101010101010101010101]
  M := [0x88010000000000000000]
  U := [
    0x7647533a1d,
    0x552f481e618472161f5c6a584d87215e2f1f2e2e7f423d16647d6a7f19463820226b83792a532c2661497d7230]
  V := [
    0x46827b7c20,
    0x6d5069030d450b39091916112c6b844a0a501906467a6f7660673f54117e1f512a4d457d09041d276b7a6d6a80]
  inv := [(11, [0x70573e250c7c634a3118])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_137_ok : n77_uu_okC n77_uu_c11_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 139)`. -/
def n77_uu_c11_139 : N17Cert where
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
theorem n77_uu_c11_139_ok : n77_uu_okC n77_uu_c11_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 149)`. -/
def n77_uu_c11_149 : N17Cert where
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
theorem n77_uu_c11_149_ok : n77_uu_okC n77_uu_c11_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 151)`. -/
def n77_uu_c11_151 : N17Cert where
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
theorem n77_uu_c11_151_ok : n77_uu_okC n77_uu_c11_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 157)`. -/
def n77_uu_c11_157 : N17Cert where
  r := 11
  l := 157
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 875407347
  G := [0x101010101010101010101]
  M := [0x9c010000000000000000]
  U := [
    0x577c7f1777,
    0x70c5c0b2e376c5a5b481f7562333b5401286e26491a9737082a8f0b125f6e32863e9b6d439c976033200b0e43]
  V := [
    0x6750767d40,
    0x27988f4890721e294a466a110c7b2267005570265392643e765f26590f9b2692512a23340d1d5b280863069c8b]
  inv := [(11, [0x39720e47801c558e2a63])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_157_ok : n77_uu_okC n77_uu_c11_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 163)`. -/
def n77_uu_c11_163 : N17Cert where
  r := 11
  l := 163
  f := 10
  K := 60
  k := 8
  s := 37
  mu := 843183764
  G := [0x101010101010101010101]
  M := [0xa2010000000000000000]
  U := [
    0x9213068535,
    0x3d4720357b8d8944388a23775ea0449d877f2e31149f075e167493870775005c31652829314b009c3b86380c70]
  V := [
    0xe451b011f,
    0x4d1e098a8c19749d621f9f666a32606b7a308638267a9504220f67836891457f5d8d995643229987756f48341e]
  inv := [(11, [0x4a943b852c761d670e58])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_163_ok : n77_uu_okC n77_uu_c11_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 167)`. -/
def n77_uu_c11_167 : N17Cert where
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
theorem n77_uu_c11_167_ok : n77_uu_okC n77_uu_c11_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 173)`. -/
def n77_uu_c11_173 : N17Cert where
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
theorem n77_uu_c11_173_ok : n77_uu_okC n77_uu_c11_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 179)`. -/
def n77_uu_c11_179 : N17Cert where
  r := 11
  l := 179
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1535630766
  G := [0x101010101010101010101]
  M := [0xb2010000000000000000]
  U := [
    0x4caf26a66e,
    0x549d39856420920c3db0232f7ca8a404205938263751a94c095d0b477f8927442a2114120d1d99a1553b622c14]
  V := [
    0x297c816499,
    0x4f995f3c2e3d844c675f05005b91529c1295467f9b1a7e164b308903748e0c1d595b7781395b157e268a3f6e4d]
  inv := [(11, [0x41821051922061a23071])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_179_ok : n77_uu_okC n77_uu_c11_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 181)`. -/
def n77_uu_c11_181 : N17Cert where
  r := 11
  l := 181
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1518662470
  G := [0x101010101010101010101]
  M := [0xb4010000000000000000]
  U := [
    0x6b642e8617,
    0x849439ae2d110f33ab75425e0807634c79a81c3f9a3d009a017c0474a785a65b856432439f544c20b04e927914]
  V := [
    0x9bb1117e6d,
    0x7c0b1216402c4f2512857048072fb4176ba065639238691c23391c3c7048754ba75b7571b321041e822f446d02]
  inv := [(11, [0x9473523110a483624120])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_181_ok : n77_uu_okC n77_uu_c11_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 191)`. -/
def n77_uu_c11_191 : N17Cert where
  r := 11
  l := 191
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1439151346
  G := [0x101010101010101010101]
  M := [0xbe010000000000000000]
  U := [
    0xa63804706a,
    0x88dbd92005caf872f7119ac2fb35e0e1c4d179634a0270d4314b99235a529a75d854f906b963993ac73b327ad]
  V := [
    0xb0b6397e41,
    0x623e6a8d2746917e1b6d36b35814710eb40dad266f910c0b6c04772879aa0e05ac736a539332a2ada78e370417]
  inv := [(11, [0x34689c114579ad22568a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_191_ok : n77_uu_okC n77_uu_c11_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 193)`. -/
def n77_uu_c11_193 : N17Cert where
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
theorem n77_uu_c11_193_ok : n77_uu_okC n77_uu_c11_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 197)`. -/
def n77_uu_c11_197 : N17Cert where
  r := 11
  l := 197
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1395319325
  G := [0x101010101010101010101]
  M := [0xc4010000000000000000]
  U := [
    0xb763a2753d,
    0x9c5c3e9d919e8e9e0d8392241384c29e615e269e513f374c5a07412c43122f729bb87e88a29e62085dc0895634]
  V := [
    0xa97784c142,
    0xa36853b37e09b215339471aa6abb3183bdc448571783131675665c37384f7f96482bb5a08446a3912cbca9475a]
  inv := [(11, [0xb3a18f7d6b5947352311])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_197_ok : n77_uu_okC n77_uu_c11_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 199)`. -/
def n77_uu_c11_199 : N17Cert where
  r := 11
  l := 199
  f := 10
  K := 62
  k := 8
  s := 38
  mu := 1381296015
  G := [0x101010101010101010101]
  M := [0xc6010000000000000000]
  U := [
    0x9f1a5e7c78,
    0x16082e84b154ab6b2156547e54ad534f484b1f0aba8d53597a09453c7b51b164428cb29c2fa844b9ba00c4a842]
  V := [
    0x4b74198749,
    0xa8486e7c181f382aa3902d21976a91adb299b14f8fbf3e7b765c487792699139730f77758a0d5fb35727242a1d]
  inv := [(11, [0x122436485a6c7e90a2b4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_199_ok : n77_uu_okC n77_uu_c11_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 211)`. -/
def n77_uu_c11_211 : N17Cert where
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
theorem n77_uu_c11_211_ok : n77_uu_okC n77_uu_c11_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 223)`. -/
def n77_uu_c11_223 : N17Cert where
  r := 11
  l := 223
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2465272709
  G := [0x101010101010101010101]
  M := [0xde010000000000000000]
  U := [
    0x2372119405,
    0x52195f4bae2dd6cc59c889789ca1a993728cd66e66bbcb80251519cec533373eb0d00e1544da44af58cac3ad27]
  V := [
    0x73965a9a1d,
    0x9207522a0ba41a025c506e6a3cd55d92954b83033ea790320d2ea48cd775a2540dc8c671cd403116986b31621f]
  inv := [(11, [0x51a21465b62879ca3c8d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_223_ok : n77_uu_okC n77_uu_c11_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 227)`. -/
def n77_uu_c11_227 : N17Cert where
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
theorem n77_uu_c11_227_ok : n77_uu_okC n77_uu_c11_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 229)`. -/
def n77_uu_c11_229 : N17Cert where
  r := 11
  l := 229
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2400680410
  G := [0x101010101010101010101]
  M := [0xe4010000000000000000]
  U := [
    0x4ae1c63a17,
    0x90bcc5578825590a2536bf7211bab31b3a77418ac16dcf87085124babbe26226af6c8a9880d0058e5a170ec5ab]
  V := [
    0x312a08d902,
    0xdf45ce3e165cd4b4563ed61bbe4d3d595cc00b046fb0ae6d1a8435215d1381b4240398be5c659e085c8c135791]
  inv := [(11, [0x68d053bb3ea62991147c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_229_ok : n77_uu_okC n77_uu_c11_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 233)`. -/
def n77_uu_c11_233 : N17Cert where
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
theorem n77_uu_c11_233_ok : n77_uu_okC n77_uu_c11_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 239)`. -/
def n77_uu_c11_239 : N17Cert where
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
theorem n77_uu_c11_239_ok : n77_uu_okC n77_uu_c11_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 241)`. -/
def n77_uu_c11_241 : N17Cert where
  r := 11
  l := 241
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2281144456
  G := [0x101010101010101010101]
  M := [0xf0010000000000000000]
  U := [
    0x105c2dbab1,
    0xade71fa3d80089de75cb5d0dbc817347615c3544798db53c4406ee0be700e0e252dc7dbd69b1abb11a8f2e2cd2]
  V := [
    0x64bf13441e,
    0x4952820be3e0da58563b0e3a7ad64f6d91c714919519df000137837bb7239b1a31245f2a3ec0059a84b6376979]
  inv := [(11, [0xdbc5af99836d57412b15])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_241_ok : n77_uu_okC n77_uu_c11_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 251)`. -/
def n77_uu_c11_251 : N17Cert where
  r := 11
  l := 251
  f := 10
  K := 64
  k := 8
  s := 39
  mu := 2190262207
  G := [0x101010101010101010101]
  M := [0xfa010000000000000000]
  U := [
    0xbf255f6cba,
    0x9c78f2325354abdb568a8e4378b9aae297480f1c296d65591ae1a6bd9d2c831e291cf49d3ee7465becada53e36]
  V := [
    0x3c0292eae2,
    0xab85cc1864b4246977ad641ad2a7c4001413452cbc74eb44c0bf8e52e56568d7688ff13cb93e8be36c1bb7ed97]
  inv := [(11, [0x72e45bcd44b62d9f1688])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_251_ok : n77_uu_okC n77_uu_c11_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 257)`. -/
def n77_uu_c11_257 : N17Cert where
  r := 11
  l := 257
  f := 10
  K := 64
  k := 9
  s := 40
  mu := 4278255361
  G := [0x40201008040201008040201]
  M := [0x20001000000000000000000]
  U := [
    0xae48762e186684cbfd6495,
    0x2282444a862241086e5a35910363fb589ef103b70384a0a391ae3b12a9982ed528f0ee974e3606a806c0c436be]
  V := [
    0x12a384a849880a3f9dc90a9,
    0x26130c2591b19d8c755e8602a754f2a0f060093e552174c3f56e6d1a0fcbef1190d90e2b6d0a9fcf57d88d50f7]
  inv := [(11, [0x8c8c6905cbaa3748b8e8ba])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_257_ok : n77_uu_okC n77_uu_c11_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 263)`. -/
def n77_uu_c11_263 : N17Cert where
  r := 11
  l := 263
  f := 10
  K := 64
  k := 9
  s := 40
  mu := 4180652578
  G := [0x40201008040201008040201]
  M := [0x20c01000000000000000000]
  U := [
    0xd05300830708282825eece,
    0xa2656a3e4182dfe8575088244214a505e1c0332c7c3d24b795eb020289081e291d5d8707f84c40963c888ca4e]
  V := [
    0x16b026a931d290150456aeb,
    0x48e9a0ec7e25dba272db945c2171911562e12898e488341fca0f3452c01a4c19121a1043ead560f851404aac2]
  inv := [(11, [0x1ded75fa9d1e772f91c5e17])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_263_ok : n77_uu_okC n77_uu_c11_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 269)`. -/
def n77_uu_c11_269 : N17Cert where
  r := 11
  l := 269
  f := 10
  K := 64
  k := 9
  s := 40
  mu := 4087403821
  G := [0x40201008040201008040201]
  M := [0x21801000000000000000000]
  U := [
    0xbaff5f9992e46758a5ea4b,
    0x442dd1aa6588306c9b560b80ac41e39c8a9074c14de8d1a280290a31c014a3b242bda860412720c7671839e8b2]
  V := [
    0x1eceb25b6a0068493e9067c,
    0x5301cbcb133a0ce4fb6828432d11511c807442ab55cd1218b4f2a70727a060562b080aea0b87567072036cf401]
  inv := [(11, [0x1b8ab3d12430f461a48c230])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_269_ok : n77_uu_okC n77_uu_c11_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 271)`. -/
def n77_uu_c11_271 : N17Cert where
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
theorem n77_uu_c11_271_ok : n77_uu_okC n77_uu_c11_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 277)`. -/
def n77_uu_c11_277 : N17Cert where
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
theorem n77_uu_c11_277_ok : n77_uu_okC n77_uu_c11_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 281)`. -/
def n77_uu_c11_281 : N17Cert where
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
theorem n77_uu_c11_281_ok : n77_uu_okC n77_uu_c11_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 283)`. -/
def n77_uu_c11_283 : N17Cert where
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
theorem n77_uu_c11_283_ok : n77_uu_okC n77_uu_c11_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 293)`. -/
def n77_uu_c11_293 : N17Cert where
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
theorem n77_uu_c11_293_ok : n77_uu_okC n77_uu_c11_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 307)`. -/
def n77_uu_c11_307 : N17Cert where
  r := 11
  l := 307
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7162942201
  G := [0x40201008040201008040201]
  M := [0x26401000000000000000000]
  U := [
    0x1d4cf8f462024c563fa50dd,
    0x851771a2db2129084b83de87c4ca918ac33e0b81f1e83904f5018606512d87f878bee46b0e578641d0803423]
  V := [
    0x1651b212557eed1b4587518,
    0x3faf212f35e010309d711c0e8748848870d03ecb57c351a3fdb4983a3ed5e600520e50f66d2ca14dd558b5b0cb]
  inv := [(11, [0x22efb6fb0d4e8b3794c6e1b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_307_ok : n77_uu_okC n77_uu_c11_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 311)`. -/
def n77_uu_c11_311 : N17Cert where
  r := 11
  l := 311
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7070814327
  G := [0x40201008040201008040201]
  M := [0x26c01000000000000000000]
  U := [
    0x7c7644910822326249c8ee,
    0x12011e0a42c08c8ed6f95008f618be056582c11088d740055d09f4f9700c120cbaa10093c1540e0d20940d6e4]
  V := [
    0x256e82582538993095c40c7,
    0x8bcc146af46324a2b365a3246f5963ce4eb74c0251d09928c506946c426168d53c8d723d9acc6609f98470f6bc]
  inv := [(11, [0xe2e20e235fc3854c68a8c5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_311_ok : n77_uu_okC n77_uu_c11_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 313)`. -/
def n77_uu_c11_313 : N17Cert where
  r := 11
  l := 313
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 7025633405
  G := [0x40201008040201008040201]
  M := [0x27001000000000000000000]
  U := [
    0x234779a960861f4d3351466,
    0x7a174831e479c0f8698a9357f385d9a5693239a2802d969c98bc186a8d0a2933828e682c52288941a568ad0c62]
  V := [
    0x16ea7063325e5a00c30c83e,
    0x2001634133a31880e11d414fe9e02858731d659f836410a45d46e53f2d4f6ce861554522691bdc429704788a49]
  inv := [(11, [0x200c747154391c71aa8e238])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_313_ok : n77_uu_okC n77_uu_c11_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 317)`. -/
def n77_uu_c11_317 : N17Cert where
  r := 11
  l := 317
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 6936981879
  G := [0x40201008040201008040201]
  M := [0x27801000000000000000000]
  U := [
    0xf328164e466d10b0957acf,
    0x3b2e0c52f7b46ddecb11ac1b50f3c2c8121333be984510410c92c18d8121b1d0a1f5680c7435e4520242fca65b]
  V := [
    0x1daa89729084547d2209f06,
    0x8b19856ba31a8a3c188894e47174d2ecc49a77281eedf6419dc259721296d2e133554acb3c8a0b93289a758aab]
  inv := [(11, [0x1212039c0cace61cb2438ac])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_317_ok : n77_uu_okC n77_uu_c11_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 331)`. -/
def n77_uu_c11_331 : N17Cert where
  r := 11
  l := 331
  f := 10
  K := 66
  k := 9
  s := 41
  mu := 6643574791
  G := [0x40201008040201008040201]
  M := [0x29401000000000000000000]
  U := [
    0x1f4915f06292dc798ccfaf9,
    0x2c2f1cedca230a48f96dc04b91485c91ae3457c1c5af06f38da28c25514fb33461d8c649792d15ead0caea0abd]
  V := [
    0x17a175f8d114fc0d0ae571f,
    0x203008828cb780b1a5f10272b7352116c1a7db225a834b999d1391511019316b25da4c6108a156723ac51e4ec]
  inv := [(11, [0x3c3c2d1e12cb4693c21d2c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_331_ok : n77_uu_okC n77_uu_c11_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 337)`. -/
def n77_uu_c11_337 : N17Cert where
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
theorem n77_uu_c11_337_ok : n77_uu_okC n77_uu_c11_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 347)`. -/
def n77_uu_c11_347 : N17Cert where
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
theorem n77_uu_c11_347_ok : n77_uu_okC n77_uu_c11_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 349)`. -/
def n77_uu_c11_349 : N17Cert where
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
theorem n77_uu_c11_349_ok : n77_uu_okC n77_uu_c11_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 353)`. -/
def n77_uu_c11_353 : N17Cert where
  r := 11
  l := 353
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 12459055273
  G := [0x40201008040201008040201]
  M := [0x2c001000000000000000000]
  U := [
    0x23d18b04652e58682193f2d,
    0xab4429f01875529eb38fa86232915ac18468248c880ac20d448474632865e0a2b8ee2cb98caf0d48c4146116b6]
  V := [
    0x94c25050544fa9cd5cacc9,
    0x9bab8e73c2a139bc035e54ce09e3b971ae48153082514839123c7e7d260f8d230b29b5583e25d46d1558853ee9]
  inv := [(11, [0x40403020140c0704024140])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_353_ok : n77_uu_okC n77_uu_c11_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 359)`. -/
def n77_uu_c11_359 : N17Cert where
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
theorem n77_uu_c11_359_ok : n77_uu_okC n77_uu_c11_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 367)`. -/
def n77_uu_c11_367 : N17Cert where
  r := 11
  l := 367
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 11983777960
  G := [0x40201008040201008040201]
  M := [0x2dc01000000000000000000]
  U := [
    0xa4c89da0e2e546a4b07e67,
    0x429bd5cc236552a2e0271f1546136c9cacdbac43e481fb24967524321a9c4d867130036d609459c9d4da1a1b62]
  V := [
    0x1134b758501e7b75aacd83d,
    0xa49aacad6623a4af453d66209e51d190b387f0360a9b1dc0c0cbb6fc89d1125e36d5d66a41359d47704ad2c01]
  inv := [(11, [0xc8c8960850ae9a69094d0a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_367_ok : n77_uu_okC n77_uu_c11_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 373)`. -/
def n77_uu_c11_373 : N17Cert where
  r := 11
  l := 373
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 11791009414
  G := [0x40201008040201008040201]
  M := [0x2e801000000000000000000]
  U := [
    0x2258564ceaa9fa3d65f0e6,
    0x2d1ae9a809ad491c5ca858db2428355832a56f18d3ea0b1a90d022b11c1e9396e13dee4c1a9cad8820f4ce9511]
  V := [
    0x227c99b943ca88e02190df,
    0x7127c9608739957eeb6cc224cf0a18606f0a16d84f3393482d880e28b6d556a0f5b428f158b11674093b7aaad7]
  inv := [(11, [0x2a73187bb596a9439948621])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_373_ok : n77_uu_okC n77_uu_c11_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 379)`. -/
def n77_uu_c11_379 : N17Cert where
  r := 11
  l := 379
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 11604344357
  G := [0x40201008040201008040201]
  M := [0x2f401000000000000000000]
  U := [
    0x1f10eb7929eaa059a627349,
    0x6822e4d7217d592127493a1b8c2b7821961b658edc6b5070f4ce9849cf2323e9e996230635222850c3897dda02]
  V := [
    0xe93c391e6902a330313f67,
    0x6bca50f38600b8d351ac4206c812f3b0a2850c9dc9c0604b70e6a599c95020d5554dd5028cb35d74376a3e7828]
  inv := [(11, [0x26cf15619c455889b391244])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_379_ok : n77_uu_okC n77_uu_c11_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 383)`. -/
def n77_uu_c11_383 : N17Cert where
  r := 11
  l := 383
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 11483150160
  G := [0x40201008040201008040201]
  M := [0x2fc01000000000000000000]
  U := [
    0x1a24a3c034395e7c26a1725,
    0x6ccdafc6db9b7e1a77b0486824f0531d92f0abaa1e41ebf40572e8afbb81cc4981f9423d91525ba4501ae51532]
  V := [
    0x96361e841b2e2332a81682,
    0x143d4d61188c64944446a48e14fbd9e2e7773629cbae884d0622ffa4ca8865d511be18922c0607095be4a568a1]
  inv := [(11, [0x15d5c45ce4d11622bcc44d0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_383_ok : n77_uu_okC n77_uu_c11_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 389)`. -/
def n77_uu_c11_389 : N17Cert where
  r := 11
  l := 389
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 11306032163
  G := [0x40201008040201008040201]
  M := [0x30801000000000000000000]
  U := [
    0x27e7f21c30d27839b4ec8fb,
    0x76918fc8371ab1ba0ab4433055db647ad86e7ac79b4f112c01ac56324466cc809bf4467299daa125b8ec9ea450]
  V := [
    0x26045a5702517435881825,
    0x17b066b76464a9f0560e5a65e80c08443c7016bc0415e7db9d9ea79c84e16359f4250d42630a184b625ade5f33]
  inv := [(11, [0xd4d49f08d1af7b0919611a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_389_ok : n77_uu_okC n77_uu_c11_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 397)`. -/
def n77_uu_c11_397 : N17Cert where
  r := 11
  l := 397
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 11078202799
  G := [0x40201008040201008040201]
  M := [0x31801000000000000000000]
  U := [
    0xa829041e8676d1eaa9ec1d,
    0xfd18189e6609c82c78038150f7bb2523f2a3b82d01723029a35613c5de9c3894bc2a46c7b59e009656cbe82ea]
  V := [
    0x3c1583df9c4f54f8a12960,
    0x565b8583d3b8e91c2e6b93dda7d4b19dee07339c2865364bf16ad9328bade0b9620a08dc6120eb51f58d762b58]
  inv := [(11, [0x48483624168d87e4828968])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_397_ok : n77_uu_okC n77_uu_c11_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 401)`. -/
def n77_uu_c11_401 : N17Cert where
  r := 11
  l := 401
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 10967697036
  G := [0x40201008040201008040201]
  M := [0x32001000000000000000000]
  U := [
    0x2be798936d107e585dc0386,
    0x92bc87aa454626decb3d0ee80af591a8a6c7a38908a7b9aacd58d9678cd72259fcd30957bd2bdf2ad616405d47]
  V := [
    0x1cd0614a2706823e984da81,
    0x4b800f8bf725a30176434825c4146dbb0d4abe5120976200e17e5a8b887123a3f10de55c1f1cc313d780faeaff]
  inv := [(11, [0x290ff5b1b4496c91b692248])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_401_ok : n77_uu_okC n77_uu_c11_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 409)`. -/
def n77_uu_c11_409 : N17Cert where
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
theorem n77_uu_c11_409_ok : n77_uu_okC n77_uu_c11_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 419)`. -/
def n77_uu_c11_419 : N17Cert where
  r := 11
  l := 419
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 10496531053
  G := [0x40201008040201008040201]
  M := [0x34401000000000000000000]
  U := [
    0x2b62d1dc7a1d2082d5e2365,
    0x65bfd890789d74acbf3fc69044ba74425263c3d12b1018f0bc40bfd12b108f03d9d22d418acd8075903d3a54ca]
  V := [
    0x1e18770e85419a6daa70814,
    0x42608301f2c2907ee9a35ea4c425d06a1ac697e2802d34c5ed3c05163ca6ada341a5f8cd1e16c76753db8c22f4]
  inv := [(11, [0x4c4c392617ce4854c2ad7c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_419_ok : n77_uu_okC n77_uu_c11_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 421)`. -/
def n77_uu_c11_421 : N17Cert where
  r := 11
  l := 421
  f := 10
  K := 68
  k := 9
  s := 42
  mu := 10446666298
  G := [0x40201008040201008040201]
  M := [0x34801000000000000000000]
  U := [
    0x17437ac4ae5a842e62a1836,
    0xa53073c586756e0257122e61cac51b8e667d2e26e7d464a9d4e74e57cd4994e0a36836f7ce32d50e630421b192]
  V := [
    0x14d2e8ee906a8c8aafce81f,
    0x770a05cb47d322c30529dee8572bcdb9887a233d1eb510f40e47777259a4a4f11dc8232715d4e618346ae29a8d]
  inv := [(11, [0x13332132feb04c72df8e50b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_421_ok : n77_uu_okC n77_uu_c11_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 431)`. -/
def n77_uu_c11_431 : N17Cert where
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
theorem n77_uu_c11_431_ok : n77_uu_okC n77_uu_c11_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 433)`. -/
def n77_uu_c11_433 : N17Cert where
  r := 11
  l := 433
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 20314302592
  G := [0x40201008040201008040201]
  M := [0x36001000000000000000000]
  U := [
    0x177317604d56f20d1740739,
    0xcc46d78afc05adc451570746e432f462d41a9c55c3575a95425e9c77685e3a339ae072b1570b8f95f6ad4c1b03]
  V := [
    0x252b6a9d80719408b380e9b,
    0x9b0cc3c528b605af41945a3294268c9251ac95b8af944ba51d6e3d4d30a76009a4347006621831223c166da160]
  inv := [(11, [0xececb109d3b13c4939893a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_433_ok : n77_uu_okC n77_uu_c11_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 439)`. -/
def n77_uu_c11_439 : N17Cert where
  r := 11
  l := 439
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 20036658365
  G := [0x40201008040201008040201]
  M := [0x36c01000000000000000000]
  U := [
    0x1f4743ce31110e2b48cd6f0,
    0x25c1ef05ebd1323c494d85722bf5d885d8168d0145f924a9a5532a35129d05686a472a60c7258ac33b88c2bf76]
  V := [
    0x28c3c1a57260dc4c40ec190,
    0x4fa32228a793b466c337de185003036b608b2360430b039114a8ef31534ee99825c9e6a4068f8d0857160e658b]
  inv := [(11, [0x31f679fc5ddec74f9dc9e27])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_439_ok : n77_uu_okC n77_uu_c11_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 443)`. -/
def n77_uu_c11_443 : N17Cert where
  r := 11
  l := 443
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 19855740457
  G := [0x40201008040201008040201]
  M := [0x37401000000000000000000]
  U := [
    0x18e16c41b4bc46cfc110691,
    0x9bbfda72dcbbc512ebb6b62c04db6c77096438152c9464741746502b29d7a07dd52632c56e02472ad6b1cf4847]
  V := [
    0x112a096894a2c9aa0301666,
    0x3becb5cdb8580d4931d5a26f40896676f3984058400c522548393a94a05c601c2e60a8535685b191cc7ac0492f]
  inv := [(11, [0x1434214326d45078e48f119])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_443_ok : n77_uu_okC n77_uu_c11_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 449)`. -/
def n77_uu_c11_449 : N17Cert where
  r := 11
  l := 449
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 19590407622
  G := [0x40201008040201008040201]
  M := [0x38001000000000000000000]
  U := [
    0x511f80362524e969415624,
    0x3cd888a9cd929a4466645d0931a1c47c2ca33f05516e1310d65dacdaea528ba666f1cce37181f2e79b8cc2691b]
  V := [
    0x31d812116f4a7cb9458e060,
    0x1f5a198e17c03d16cedda1c58264e43dbcd403b84d203a3865961029bf54aea498ccb7a7a4b765ec552bccbd42]
  inv := [(11, [0x1999851dbcf54628c7450f4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_449_ok : n77_uu_okC n77_uu_c11_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 457)`. -/
def n77_uu_c11_457 : N17Cert where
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
theorem n77_uu_c11_457_ok : n77_uu_okC n77_uu_c11_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 461)`. -/
def n77_uu_c11_461 : N17Cert where
  r := 11
  l := 461
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 19080462088
  G := [0x40201008040201008040201]
  M := [0x39801000000000000000000]
  U := [
    0x4ca9be5f4a521a6dd6d689,
    0x9127c1c01e559da51679e80a8132a906c8609c5884b582472746153487aad7e5ce1b5a2e1fb4704038cb27050d]
  V := [
    0x1229dd0716f4b7c28dddcbb,
    0xa1ef486477403eab6c5e568a72a9b230c4cf16cde397e9312e82fb38140cda791e643f7494df5221f6f27f02ce]
  inv := [(11, [0x34779a7c95f6d1539f4a629])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_461_ok : n77_uu_okC n77_uu_c11_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 463)`. -/
def n77_uu_c11_463 : N17Cert where
  r := 11
  l := 463
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 18998041085
  G := [0x40201008040201008040201]
  M := [0x39c01000000000000000000]
  U := [
    0x1685576b8a529745b99ffb2,
    0x2e95d33312e97ab83218578ebac9d5a1e41b913448b7e2cbb8b017b39a6a24e050b8eaadcacfe7cf9420f92e2c]
  V := [
    0x1a4155bc114ed74c5234b3a,
    0x498b5db5d30ded5b50d5ee9b1c7dd0c875a53bc7c51bdcb3d70d79a196ca73877d9668019a5cc434eda07a40b8]
  inv := [(11, [0x54543f2a1a4fc93542f5a4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_463_ok : n77_uu_okC n77_uu_c11_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 467)`. -/
def n77_uu_c11_467 : N17Cert where
  r := 11
  l := 467
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 18835316965
  G := [0x40201008040201008040201]
  M := [0x3a401000000000000000000]
  U := [
    0x2f0f6e85d8988e7a15cd8a,
    0xcd07e4362cff3b7610130c5d5ce85a45d171a7a9e03663a674e4543eb92ffbc04c447946bdc8028c15eacd128d]
  V := [
    0x28e038c48ada0f596c59c93,
    0x79f35610235a559dc83c8635f89a3271447ba5e46b9882d6b10307464e0d0dd3247662ba670238fab8ad51973c]
  inv := [(11, [0x2fd296a1fc55a8a9bf95254])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_467_ok : n77_uu_okC n77_uu_c11_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 479)`. -/
def n77_uu_c11_479 : N17Cert where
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
theorem n77_uu_c11_479_ok : n77_uu_okC n77_uu_c11_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 487)`. -/
def n77_uu_c11_487 : N17Cert where
  r := 11
  l := 487
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 18061792654
  G := [0x40201008040201008040201]
  M := [0x3cc01000000000000000000]
  U := [
    0x1dd7ccc252df74289ddd942,
    0x9a3f2ac84904110a4c182a64b9df35cce8daa64e4179cb987a14fcd8b2d8ae9c497344c772a02d8db3e7806d2]
  V := [
    0x23196490e4bb958c67e8529,
    0x681be479a079f4863fe77560cfdf35fe4773b2d50f7af5f09632eaaa491b087848f6dfb70369c7a340bbccd479]
  inv := [(11, [0x16362163771c5884ee90935])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_487_ok : n77_uu_okC n77_uu_c11_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 491)`. -/
def n77_uu_c11_491 : N17Cert where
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
theorem n77_uu_c11_491_ok : n77_uu_okC n77_uu_c11_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 499)`. -/
def n77_uu_c11_499 : N17Cert where
  r := 11
  l := 499
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 17627440927
  G := [0x40201008040201008040201]
  M := [0x3e401000000000000000000]
  U := [
    0x35bb66251adf8f209866885,
    0x1aabcafd9df6d6e2ec82f7dde4b8f0c9bd73f77d1e253acb1a7580b186947cb8e364e2e378456a6a7b9a3c219]
  V := [
    0x200b977dc78b71bc5f0e7c3,
    0x1800207a879159c55d7ee83ce308d2ec30ebf512f21697e43748fc4fdd3d233ac999359952d6eb193734d6fae4]
  inv := [(11, [0x11110cc0b56b3de2969c56a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_499_ok : n77_uu_okC n77_uu_c11_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 503)`. -/
def n77_uu_c11_503 : N17Cert where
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
theorem n77_uu_c11_503_ok : n77_uu_okC n77_uu_c11_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 509)`. -/
def n77_uu_c11_509 : N17Cert where
  r := 11
  l := 509
  f := 10
  K := 70
  k := 9
  s := 43
  mu := 17281125781
  G := [0x40201008040201008040201]
  M := [0x3f801000000000000000000]
  U := [
    0x393921616a2927556a5598b,
    0x16180969d48423c15306f4bd0f2a3ce7e8b26fe58c0875916d8c302b30f122fb6b8e0ecd63f10b2f57cfcbe4e8]
  V := [
    0x3a7f09418501633a62415bf,
    0xdd96905847d687223b26b229ab50e96050d524a3511cf3f541a1ba096ab4661091b7e8efb4da4ed99e690033a8]
  inv := [(11, [0x173721739f405c8af391543])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_509_ok : n77_uu_okC n77_uu_c11_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 521)`. -/
def n77_uu_c11_521 : N17Cert where
  r := 11
  l := 521
  f := 10
  K := 70
  k := 10
  s := 44
  mu := 33766192024
  G := [0x10040100401004010040100401]
  M := [0x8200100000000000000000000]
  U := [
    0xd01564df3644f3ece67048c5ee0612c40,
    0xe04f1bd151cc67270ad515a3394c0721083ddfb119216d8747758d7dd0f010810a01d10840404a3779a472cd3]
  V := [
    0x304d879152711057956f0d1c16bd3e78435,
    0x3309e5593a7fdd4680c305583164c42cc827404227896664840799d060b57e1fb489063bddb2ac680b81456c08]
  inv := [(11, [0x2391c6a82f2f54b7645e3b17a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_521_ok : n77_uu_okC n77_uu_c11_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 523)`. -/
def n77_uu_c11_523 : N17Cert where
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
theorem n77_uu_c11_523_ok : n77_uu_okC n77_uu_c11_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 541)`. -/
def n77_uu_c11_541 : N17Cert where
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
theorem n77_uu_c11_541_ok : n77_uu_okC n77_uu_c11_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 547)`. -/
def n77_uu_c11_547 : N17Cert where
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
theorem n77_uu_c11_547_ok : n77_uu_okC n77_uu_c11_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 557)`. -/
def n77_uu_c11_557 : N17Cert where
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
theorem n77_uu_c11_557_ok : n77_uu_okC n77_uu_c11_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 563)`. -/
def n77_uu_c11_563 : N17Cert where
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
theorem n77_uu_c11_563_ok : n77_uu_okC n77_uu_c11_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 569)`. -/
def n77_uu_c11_569 : N17Cert where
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
theorem n77_uu_c11_569_ok : n77_uu_okC n77_uu_c11_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 571)`. -/
def n77_uu_c11_571 : N17Cert where
  r := 11
  l := 571
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 61618865305
  G := [0x10040100401004010040100401]
  M := [0x8e80100000000000000000000]
  U := [
    0x37c26280517fd353617b581f0664484adef,
    0x3dcb77c838074550d0c97a1c50487153cdf260b65b6015cc30141454216641da93f4120f62a2258c3e86a09409]
  V := [
    0x40c615a5241d1c4260147cc4a6781275108,
    0x5e1805f83703d1f8bce2549708cd37600c64dc4e4257f334b33655351dba79ccc880f82b15f510254ad1b0e48b]
  inv := [(11, [0x81dd367d6b4dd0333c9b19c33])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_571_ok : n77_uu_okC n77_uu_c11_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 577)`. -/
def n77_uu_c11_577 : N17Cert where
  r := 11
  l := 577
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 60978114539
  G := [0x10040100401004010040100401]
  M := [0x9000100000000000000000000]
  U := [
    0x2991e358b13ad5d49c105a4167909a175cd,
    0x56cd52bce8279ed520520583b8a4d950d8e3f01a3d1a436c5a808a8136054e8194b1c08747f049aa6742e0b81a]
  V := [
    0x2b44955562556405013e798ea1cca34c883,
    0x338b67055a8c8e07120d1702127dcc8d4825fc8c756324ad5c8e83e73d43079e42a0e0209fe3ae260d01d76901]
  inv := [(11, [0x7616f4189d0d20c68d3a34468])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_577_ok : n77_uu_okC n77_uu_c11_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 587)`. -/
def n77_uu_c11_587 : N17Cert where
  r := 11
  l := 587
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 59939305092
  G := [0x10040100401004010040100401]
  M := [0x9280100000000000000000000]
  U := [
    0x570e71e99a240652c53f8f4e6491713bde2,
    0x75d9a704d26c9e3682111746e0841d33c77810332e46115577600617604b23d97385748f564158c91ed03650ca]
  V := [
    0x1ecaa21c721390e78dc85c47948c78685ba,
    0x14d1d78a1a38435435e58283984057465c0102223b23449985200242a4415c54576915354c55ca418fa3a87510]
  inv := [(11, [0x2814078035355758546a429aa])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_587_ok : n77_uu_okC n77_uu_c11_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 593)`. -/
def n77_uu_c11_593 : N17Cert where
  r := 11
  l := 593
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 59332836575
  G := [0x10040100401004010040100401]
  M := [0x9400100000000000000000000]
  U := [
    0x705bd295cc1795686cc2925cc6815552da3,
    0x1ca2b2589d7b83d551f79040d7ad223246493001031d5281f404c6f005953ccd65fc8a19e32804b88122537145]
  V := [
    0x1500868ff83c00819d652a2813504745d4,
    0x8c48718228375465dd8d650424f24676e1a605080a0e6521f80cdd829d4082085290e83ad9884a3d5814246071]
  inv := [(11, [0x86de56bd7950d0d35ca11ac35])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_593_ok : n77_uu_okC n77_uu_c11_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 599)`. -/
def n77_uu_c11_599 : N17Cert where
  r := 11
  l := 599
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 58738517678
  G := [0x10040100401004010040100401]
  M := [0x9580100000000000000000000]
  U := [
    0x7f8fe0a612908c16fa0f0a8f6886123fc03,
    0x6916893c5e34c87598e39419a76077955d950dfe78c3d7a46f75c7f2455d455148c0d19213d8f0ab04c0a498a9]
  V := [
    0x3e52687c6202a0b5e1e755ce587c3764009,
    0x5b18937def93db26d5a368236909398860a560f520c2671e404cd60794ff35c8d190286f90c49da93e0f63f1c7]
  inv := [(11, [0x7a97d440a30da206cd463646c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_599_ok : n77_uu_okC n77_uu_c11_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 601)`. -/
def n77_uu_c11_601 : N17Cert where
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
theorem n77_uu_c11_601_ok : n77_uu_okC n77_uu_c11_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 607)`. -/
def n77_uu_c11_607 : N17Cert where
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
theorem n77_uu_c11_607_ok : n77_uu_okC n77_uu_c11_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 613)`. -/
def n77_uu_c11_613 : N17Cert where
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
theorem n77_uu_c11_613_ok : n77_uu_okC n77_uu_c11_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 617)`. -/
def n77_uu_c11_617 : N17Cert where
  r := 11
  l := 617
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 57024914245
  G := [0x10040100401004010040100401]
  M := [0x9a00100000000000000000000]
  U := [
    0xf1d45cc14214371edec3f65d849f77b9a2,
    0x6880580d595ce262889d779c3771e9335454541e285946a61f199cc2350030221288118a1c5580289454b5b09b]
  V := [
    0x1b94d5a9b88955d8dd191b0932ec804d8ff,
    0x3bc48688ad234804ca679a2157d9cb9744137c755985f16df16b44b3184624dae3a0e271812580c60e1da36c6b]
  inv := [(11, [0xe0702a0e046150621c07e230])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_617_ok : n77_uu_okC n77_uu_c11_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 619)`. -/
def n77_uu_c11_619 : N17Cert where
  r := 11
  l := 619
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 56840665734
  G := [0x10040100401004010040100401]
  M := [0x9a80100000000000000000000]
  U := [
    0x2340d3ec6d5d8170fe5552dd7314b08623d,
    0x8504923e4e8c5118682d8823977c29716590588d7ecdd46de62c47d5e963475d21499b02c0860212940d77c184]
  V := [
    0x3b1585b25d918a5299ee6adea4319c8965d,
    0x2cd051da4c325cb90159835f7440c17e418010e98a51c171586858a6f15e1e08d01cd94f1a46dd4d9222d899b9]
  inv := [(11, [0x385c20e1197e870546322a189])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_619_ok : n77_uu_okC n77_uu_c11_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 631)`. -/
def n77_uu_c11_631 : N17Cert where
  r := 11
  l := 631
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 55759702202
  G := [0x10040100401004010040100401]
  M := [0x9d80100000000000000000000]
  U := [
    0x9cdfb08d814487e77e452e0ac938c334964,
    0x190614d54b3cd8f83da051a3964d81640fb34cda98a49865e31163238844941f695a3188c1364e23822193b4a5]
  V := [
    0x8bc18999280500f7517e6a2735d0af79d3a,
    0x8e506204124fcc30a53a5c0af1bd2a1b17b36d6d58c0a4d469970c86d4818f5b75497e5694e610c06c19965c9c]
  inv := [(11, [0x2b15881039395918f472479ca])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_631_ok : n77_uu_okC n77_uu_c11_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 641)`. -/
def n77_uu_c11_641 : N17Cert where
  r := 11
  l := 641
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 54889816052
  G := [0x10040100401004010040100401]
  M := [0xa000100000000000000000000]
  U := [
    0x5bdb7709412cd8f774362411e1c2279d1e0,
    0x4c0814a9a41414a15a1c0083c9c9f77e91565de54d4e616cc559c0249d481c64e1021b3ea763a60b865267213c]
  V := [
    0x90e4d9c1e69ea2403c438788a38cff15516,
    0x7a85408d291fdc254dc391cf26613994caf209a81fde64b8d6002592e144780cb9be2703e46608197006220c50]
  inv := [(11, [0x3a5d20e92383074576462b997])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_641_ok : n77_uu_okC n77_uu_c11_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 643)`. -/
def n77_uu_c11_643 : N17Cert where
  r := 11
  l := 643
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 54719085675
  G := [0x10040100401004010040100401]
  M := [0xa080100000000000000000000]
  U := [
    0x2c9060a0747d1ec7753c5597c3bcab47572,
    0x59cb970a824ada5665d81c5f8a0133419f0328ad1f4579eca41882d2481d2fa676f8633917b6dc73655024a91d]
  V := [
    0x5d5f2964f0621fe5cd9b0363e78c2946e7b,
    0x4721d1285e95c0f430f39ac405f52e5683f771c990c6a4f5030b04962255538d493d69550428000b96d7e51cef]
  inv := [(11, [0x83999490af0ea4874d5e3a474])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_643_ok : n77_uu_okC n77_uu_c11_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 647)`. -/
def n77_uu_c11_647 : N17Cert where
  r := 11
  l := 647
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 54380791482
  G := [0x10040100401004010040100401]
  M := [0xa180100000000000000000000]
  U := [
    0x7b64359e0d29e4538c0b8c24d95a09310bb,
    0x1ce467a84a66c972f8eb6e26515a702016d5f261441f74a8dc4808760db3028ea7f0b002e3d281e84b90b77455]
  V := [
    0x1ac7b6b0b124e3b94dd4465a47ec7331cb3,
    0x500c09cc4f5b56289496524108a0546913879c36495502321e16e699645e0401f69d6306d001c61a02d6d014cc]
  inv := [(11, [0x49a4c3ae112c1d61d59b0e960])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_647_ok : n77_uu_okC n77_uu_c11_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 653)`. -/
def n77_uu_c11_653 : N17Cert where
  r := 11
  l := 653
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 53881121117
  G := [0x10040100401004010040100401]
  M := [0xa300100000000000000000000]
  U := [
    0x5cc3293977566679967437e5d8c0b08d159,
    0x35e7b5c12a9cc744e1dd1d5783bdcc48829935493e5eb8386c84dc7744f1a317f3e10c779d654509265b426dd1]
  V := [
    0x4309a68967931c35c10246d8b8667003450,
    0x5e7c77e54819ac624206e0d032c712060b9d945450655864931d53224bf56e514cc8c2b91604d243152c318a0]
  inv := [(11, [0x2c9648583b3b59f944764a1da])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_653_ok : n77_uu_okC n77_uu_c11_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 659)`. -/
def n77_uu_c11_659 : N17Cert where
  r := 11
  l := 659
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 53390549452
  G := [0x10040100401004010040100401]
  M := [0xa480100000000000000000000]
  U := [
    0x3c9ae111b858dd17f1af58a314dcdd3c8c9,
    0x6196c32150070fa32cb8a406e58a036d13b349bc8f9c12f4fb360f3580a453c3487cd49266183e773e1336415d]
  V := [
    0x2c0fe6608708c154ac9496d2f0fe2e42670,
    0x7d268879bb2407e0387f7787c9ac64028dd2e63a0b68e545445811ea25d7568b86360d800a9065cb1e4a99a437]
  inv := [(11, [0x95e1b77da359d2b3bcb31dc3b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_659_ok : n77_uu_okC n77_uu_c11_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 661)`. -/
def n77_uu_c11_661 : N17Cert where
  r := 11
  l := 661
  f := 10
  K := 72
  k := 10
  s := 45
  mu := 53229004673
  G := [0x10040100401004010040100401]
  M := [0xa500100000000000000000000]
  U := [
    0x7c22c26c2673dfa9a8ac85969171c150cb0,
    0x21dac8350900022644553f5950d4d76c56f179cc4f59b631a0065e673c3577e073489d994ad7b04c7c58110043]
  V := [
    0x814ce321252d87b9dd199f99d80de423a21,
    0x9659ba00c2819f28f9c13717b4a57017038855a816e3e908b569e8c1e86670c3804857898b63747a544813f872]
  inv := [(11, [0xf0782d0f04b168691e087258])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_661_ok : n77_uu_okC n77_uu_c11_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 673)`. -/
def n77_uu_c11_673 : N17Cert where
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
theorem n77_uu_c11_673_ok : n77_uu_okC n77_uu_c11_673 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 677)`. -/
def n77_uu_c11_677 : N17Cert where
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
theorem n77_uu_c11_677_ok : n77_uu_okC n77_uu_c11_677 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 683)`. -/
def n77_uu_c11_683 : N17Cert where
  r := 11
  l := 683
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 103028908021
  G := [0x10040100401004010040100401]
  M := [0xaa80100000000000000000000]
  U := [
    0x4d82d2c80c87467000ad674211ea8a27495,
    0x2906ea60be9ed9104c5a65036990f6a48b08984e504a6951557509d85d95a48b6008674085a308154f8ba7f8c2]
  V := [
    0xa701d6e4f28ae1e8a069041801d9f541a60,
    0x6d8643e46314c287ba137b4782b87e0163a10ddf1293c7dcbda821b5126322c3e591889e2392440b8da6026dfe]
  inv := [(11, [0xf87c2e8f84d9746c9f08ba6c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_683_ok : n77_uu_okC n77_uu_c11_683 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 691)`. -/
def n77_uu_c11_691 : N17Cert where
  r := 11
  l := 691
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 101836098666
  G := [0x10040100401004010040100401]
  M := [0xac80100000000000000000000]
  U := [
    0x7291e78c499be929ad8c2e0630fc61a7a35,
    0x8705c845cf45cb59459f325d095202174f54e83454e7969d5c93985a989a10821551ea65dc29c8e610de519509]
  V := [
    0xa65882b695771670b1521225a28e98675f9,
    0x779269fe0a650de02080a40f859a7a35419535fd0ed98751bd45e134e8bd7dc1736046145ca2dcb76ad658a190]
  inv := [(11, [0x4ea743ee352f1f61f5b70f978])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_691_ok : n77_uu_okC n77_uu_c11_691 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 701)`. -/
def n77_uu_c11_701 : N17Cert where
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
theorem n77_uu_c11_701_ok : n77_uu_okC n77_uu_c11_701 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 709)`. -/
def n77_uu_c11_709 : N17Cert where
  r := 11
  l := 709
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 99250697007
  G := [0x10040100401004010040100401]
  M := [0xb100100000000000000000000]
  U := [
    0x9ee9b4e5a195c3e1c0861b5f992a6242486,
    0x4ec1a4e6a049e6190a6a2142d479c814a5a45e50398626b191a482f71eae6746b1303d9b0ac2321491646241ff]
  V := [
    0x9706b31c823366979c3a958537605c8d559,
    0x69dbd7c8e111dc1209dd1a85196a9f0ee701604958877959cdae0b28699a988d447a12711eb6fa961c5ea6ee3b]
  inv := [(11, [0x911c3508c11028480d8240480])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_709_ok : n77_uu_okC n77_uu_c11_709 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 719)`. -/
def n77_uu_c11_719 : N17Cert where
  r := 11
  l := 719
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 97870297883
  G := [0x10040100401004010040100401]
  M := [0xb380100000000000000000000]
  U := [
    0xaf66d04074886351548d40e40616c25c534,
    0x3b4a36e49f3feb38e5833e1f59b54e80ea7294043007840605a5d6e4b92f5361ba1617b2aa6754d90447b3fcf8]
  V := [
    0x3c691945281e1808feb35621585a035edd0,
    0x806b4739f6806b13ccacb34e6485d64f44c92c606ad6a89a4fb31e08a9cf95a0743e3f985015a5962ea0d1e6c4]
  inv := [(11, [0x3118893041415c9a348251a0a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_719_ok : n77_uu_okC n77_uu_c11_719 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 727)`. -/
def n77_uu_c11_727 : N17Cert where
  r := 11
  l := 727
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 96793320740
  G := [0x10040100401004010040100401]
  M := [0xb580100000000000000000000]
  U := [
    0x411c71e5d847d718d20f8a4a214e513b113,
    0x180357ba12212a03055b92ea9336852418399c2d16d5b9e9f8430ec8ee3b8205c2dd19685e8a99872f603142cd]
  V := [
    0xac051af00b998f950eaf12acb2b65119e3e,
    0x1197f548867f1e830a683ec6ca6212af979b4ab7a6cdb000735761bb10d3a4a3357a5b8d4ba2a6a26d53e194c4]
  inv := [(11, [0x10884319085298c73a1094a94])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_727_ok : n77_uu_okC n77_uu_c11_727 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 733)`. -/
def n77_uu_c11_733 : N17Cert where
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
theorem n77_uu_c11_733_ok : n77_uu_okC n77_uu_c11_733 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 739)`. -/
def n77_uu_c11_739 : N17Cert where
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
theorem n77_uu_c11_739_ok : n77_uu_okC n77_uu_c11_739 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 743)`. -/
def n77_uu_c11_743 : N17Cert where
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
theorem n77_uu_c11_743_ok : n77_uu_okC n77_uu_c11_743 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 751)`. -/
def n77_uu_c11_751 : N17Cert where
  r := 11
  l := 751
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 93700058826
  G := [0x10040100401004010040100401]
  M := [0xbb80100000000000000000000]
  U := [
    0x55de743de2ba0585c1f0a46400705c2c15b,
    0xa1aee2f27c6d667608010705c234361b17f3203f83c3e85c4591da30f6bd0a2a45e9e00aa5e5b1911212d0ea09]
  V := [
    0x6d20932a9841d3b7fa656fc5c4f0e6224f9,
    0xae00ba58f2090da122118f08fb2252411ccb5a4e37e7373a8f77855b90bd5b57a964fb898fd52ce16082a84e8b]
  inv := [(11, [0x446221115599888666aa331dd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_751_ok : n77_uu_okC n77_uu_c11_751 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 757)`. -/
def n77_uu_c11_757 : N17Cert where
  r := 11
  l := 757
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 92957389931
  G := [0x10040100401004010040100401]
  M := [0xbd00100000000000000000000]
  U := [
    0x1ddf226d4da5848551e9ae40e324f59e95b,
    0x92510c15d6e9c23f4f43e697545a8158e94aed125a2f0d23d54c3e921268a6cf9c9f05922707a693498580c7e]
  V := [
    0x148a339e484411f7ca5845cb8145af8a201,
    0x282095a625302ec18c050babf406783c67d414dfbc5ea7c8ca9bce640c5fb3c9e8e4a9169b91854d3b0b10dcbc]
  inv := [(11, [0x562b044e6b33a26225e11119c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_757_ok : n77_uu_okC n77_uu_c11_757 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 761)`. -/
def n77_uu_c11_761 : N17Cert where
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
theorem n77_uu_c11_761_ok : n77_uu_okC n77_uu_c11_761 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 769)`. -/
def n77_uu_c11_769 : N17Cert where
  r := 11
  l := 769
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 91506819477
  G := [0x10040100401004010040100401]
  M := [0xc000100000000000000000000]
  U := [
    0xa60a79a8851fde8ad19a390f695cef4c4c7,
    0x538d84a87603cd0338b768d00106ac034de5207ab990c551e970173272254e6ba322736681510c3c67c41636e7]
  V := [
    0xb59da3347b14d2227d769f1d9375b795c1f,
    0x32c6c0a5bd45cfa8a0470f0f144e7d65d24955e00980eb698a45c1c278366aa9ab48d649e450b03652d645aad7]
  inv := [(11, [0xaee758bde968d5d45cd122c45])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_769_ok : n77_uu_okC n77_uu_c11_769 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 773)`. -/
def n77_uu_c11_773 : N17Cert where
  r := 11
  l := 773
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 91033304241
  G := [0x10040100401004010040100401]
  M := [0xc100100000000000000000000]
  U := [
    0x9ee7a488f86ed4ba84b7650575655604109,
    0x5196433a5b52913498535c073ba4eb3c8b40b1ff7b9469c5b32a4134465d1968618d944701e6f4074b2349700d]
  V := [
    0x6ba28bf82a1e0c2a62e9b7119691d214e54,
    0x62232af97c2c90390c1cb29e7bd1372fe38599a4a8dfa2ac9d4e2a19d1d17fe3d2946416188a8815651c349487]
  inv := [(11, [0x466321195f9e08c696be349eb])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_773_ok : n77_uu_okC n77_uu_c11_773 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 787)`. -/
def n77_uu_c11_787 : N17Cert where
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
theorem n77_uu_c11_787_ok : n77_uu_okC n77_uu_c11_787 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 797)`. -/
def n77_uu_c11_797 : N17Cert where
  r := 11
  l := 797
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 88292025318
  G := [0x10040100401004010040100401]
  M := [0xc700100000000000000000000]
  U := [
    0x164b69e4306b2d36946b790133753b91e14,
    0x861f0709a823e7c7323ba062f2355a6564e7614d1509a895d13c929696745f93b860b45d9011549ba08de00108]
  V := [
    0x43cac02638a95051218a7dc7556c9a0ede4,
    0x7605b7489f4d13d06a730112c5e8a32f5e5a9a5454672b36368c9033ef056323cac16786a5a45c80c731428682]
  inv := [(11, [0xa31fb5a8d9122d490db248490])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_797_ok : n77_uu_okC n77_uu_c11_797 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 809)`. -/
def n77_uu_c11_809 : N17Cert where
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
theorem n77_uu_c11_809_ok : n77_uu_okC n77_uu_c11_809 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 811)`. -/
def n77_uu_c11_811 : N17Cert where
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
theorem n77_uu_c11_811_ok : n77_uu_okC n77_uu_c11_811 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 821)`. -/
def n77_uu_c11_821 : N17Cert where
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
theorem n77_uu_c11_821_ok : n77_uu_okC n77_uu_c11_821 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 823)`. -/
def n77_uu_c11_823 : N17Cert where
  r := 11
  l := 823
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 85502726826
  G := [0x10040100401004010040100401]
  M := [0xcd80100000000000000000000]
  U := [
    0x401e12680f51f1ea266c0805bbb89f6065e,
    0x7c4561bcdd04b01bf19752e2f18e3e9eee92b0cc341a7626209e142a349f9c8b861c87c157a21cf9b19601ea36]
  V := [
    0x4ce60a2958b0c2c9cd0e1a255830e74e99b,
    0x9b9c602690b9aeb6e2593def4256150fd5a70a270745c9327180f0f148b9795b7992d019c2e52a892caa40d5c1]
  inv := [(11, [0x5daec4aea1382562560b129c0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_823_ok : n77_uu_okC n77_uu_c11_823 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 827)`. -/
def n77_uu_c11_827 : N17Cert where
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
theorem n77_uu_c11_827_ok : n77_uu_okC n77_uu_c11_827 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 829)`. -/
def n77_uu_c11_829 : N17Cert where
  r := 11
  l := 829
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 84883889238
  G := [0x10040100401004010040100401]
  M := [0xcf00100000000000000000000]
  U := [
    0xa31fa70a280f004505a1b7d4e49adaa82f8,
    0xb7650722c859c206d1587373262af9a8c69625006953202aa3a885f314b8c88a1831a1808adb1a6817251c484e]
  V := [
    0x22c5744d9a9dd7f432500861db1563575d6,
    0x2444fb546513982a0e4b9c9b420ad8ab914c1647bc8d0c5f1abb90a389535fe2f1ea5a629bcc3d6397c947e094]
  inv := [(11, [0x389c4a984b4b60fbc4965e25a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_829_ok : n77_uu_okC n77_uu_c11_829 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 839)`. -/
def n77_uu_c11_839 : N17Cert where
  r := 11
  l := 839
  f := 10
  K := 74
  k := 10
  s := 46
  mu := 83872162310
  G := [0x10040100401004010040100401]
  M := [0xd180100000000000000000000]
  U := [
    0x7227811eeacca7868527812f4b2d989e317,
    0xc7863b58c62f8fdd07442f1a017545891760f6c6a8afb716e70d9a3ab521c8b06a9a59b60f6c025099903655b1]
  V := [
    0x17cefa0d57bd293c5aab152e3a658e1bdbb,
    0xa3ed14c13b21884c5233b10c78169147f6fc6720a2f75aa25c98a274d7c706627b060440a0319302a88c952e]
  inv := [(11, [0x4c6621317dab898726fa39215])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_839_ok : n77_uu_okC n77_uu_c11_839 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 853)`. -/
def n77_uu_c11_853 : N17Cert where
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
theorem n77_uu_c11_853_ok : n77_uu_okC n77_uu_c11_853 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 857)`. -/
def n77_uu_c11_857 : N17Cert where
  r := 11
  l := 857
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 164221106599
  G := [0x10040100401004010040100401]
  M := [0xd600100000000000000000000]
  U := [
    0xccd20770f5465772506e1c134a029900813,
    0x9661d4e0722cf6cf2bd39f573de5bb90d97bdb2af8ab71b4acf29831178105a93b2a28d5ba5b0588bc0fb6e0e]
  V := [
    0xfedf3313e585a707741b5421811bd16703,
    0x7486f8629484debc54feb941ab25f352d6291e2db3ee365da62089f0530181a6a8706c8ed3d8569db8a7d6ae12]
  inv := [(11, [0xc2ebd9be2174d854dce926c4d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_857_ok : n77_uu_okC n77_uu_c11_857 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 859)`. -/
def n77_uu_c11_859 : N17Cert where
  r := 11
  l := 859
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 163838752451
  G := [0x10040100401004010040100401]
  M := [0xd680100000000000000000000]
  U := [
    0x9c4a15ba5ac2e53ccd7e5963394b1824b23,
    0x47d71a8b217be2ace0782fe7b7a8c47662c78860a3a6b0180204033456b48d598a069d69b016c65890ecd27a31]
  V := [
    0x8da1ac2b45aba34b3dab8732ea36f9bad88,
    0x5e65f698675e408412a2bb5b459ae17c558ced81afe117b623431a490e0a805bf6911e679293b08dd2d35bcd05]
  inv := [(11, [0x1389c3a938619d488a70afb0c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_859_ok : n77_uu_okC n77_uu_c11_859 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 863)`. -/
def n77_uu_c11_863 : N17Cert where
  r := 11
  l := 863
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 163079360783
  G := [0x10040100401004010040100401]
  M := [0xd780100000000000000000000]
  U := [
    0xa604ebf5cc79cc6c0506285511ccbc1daf3,
    0x935a6885eaa2c859420c9af2a77f1d3a2cb9bf3fbca59b001e901b36f706c0d024a289000720f0eac22bdb7609]
  V := [
    0xcda1d49cd8899643b6a187a7a6a42c201b0,
    0x47e55469523431b8825447cfcd329bc422e7a321c830a71d06adf299ef0431ac92c1a320955c7190c22ca7c712]
  inv := [(11, [0xb0a25620eb13b109cdd64e49c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_863_ok : n77_uu_okC n77_uu_c11_863 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 877)`. -/
def n77_uu_c11_877 : N17Cert where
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
theorem n77_uu_c11_877_ok : n77_uu_okC n77_uu_c11_877 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 881)`. -/
def n77_uu_c11_881 : N17Cert where
  r := 11
  l := 881
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 159747432867
  G := [0x10040100401004010040100401]
  M := [0xdc00100000000000000000000]
  U := [
    0xd911401c69aff207602f2142004af9be341,
    0x1f198c3e190b5c39916960c00ce60ccd8dda4d0b2b7143f44d8a471a88568844db96b0615c2c801e7a9d192a74]
  V := [
    0x3fea765742130b2425c4da557c975139b62,
    0x60586227504c36ab9c687662c9deaf7225121046ab5587ad6697ef02159c7535369ccb3f12f9f0e44315c19990]
  inv := [(11, [0x140a03c140641e08c280b4320])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_881_ok : n77_uu_okC n77_uu_c11_881 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 883)`. -/
def n77_uu_c11_883 : N17Cert where
  r := 11
  l := 883
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 159385604027
  G := [0x10040100401004010040100401]
  M := [0xdc80100000000000000000000]
  U := [
    0x7eac08f81d27908a4552b0810034c4552b6,
    0xb4df55fa482da2351d07709f2b7300a0ccd436457fd32cbad25171660a6275a3bcff075082db39544dca461eb7]
  V := [
    0x8d63e2edaa747208b5569b70529d75ab589,
    0x4729ecb8667e95fc25f4c13374049838c104b019870d523f342053742a70a44f80f0b558a89c2a4e24d5f42b63]
  inv := [(11, [0x5068214191b48a0787223c231])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_883_ok : n77_uu_okC n77_uu_c11_883 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 887)`. -/
def n77_uu_c11_887 : N17Cert where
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
theorem n77_uu_c11_887_ok : n77_uu_okC n77_uu_c11_887 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (11, 907)`. -/
def n77_uu_c11_907 : N17Cert where
  r := 11
  l := 907
  f := 10
  K := 76
  k := 10
  s := 47
  mu := 155168123876
  G := [0x10040100401004010040100401]
  M := [0xe280100000000000000000000]
  U := [
    0x8b2a706f1c022e5769ee06c183ef299b9e8,
    0x4e6d659824dc8343f25f8898fbc5af8941d75b707f76c409c0630277703fc1a8b57860e18fee101d7709c164dc]
  V := [
    0x480824915449afb78b7cd04af7644a2ce25,
    0x8895710696d99e94ea8028d9981f0a33e244a770084ccabb8217a6143332ade4252815cf25e86cbcc2ac7d0d85]
  inv := [(11, [0xb9a41670f714b38a4dee524a4])]

set_option maxRecDepth 100000 in
theorem n77_uu_c11_907_ok : n77_uu_okC n77_uu_c11_907 = true := by decide +kernel

/-- The certificates for `r = 11`. -/
def n77_uu_T11 : List N17Cert :=
  [n77_uu_c11_3, n77_uu_c11_5, n77_uu_c11_7, n77_uu_c11_13, n77_uu_c11_17, n77_uu_c11_19,
   n77_uu_c11_23, n77_uu_c11_29, n77_uu_c11_31, n77_uu_c11_37, n77_uu_c11_41, n77_uu_c11_43,
   n77_uu_c11_47, n77_uu_c11_53, n77_uu_c11_59, n77_uu_c11_61, n77_uu_c11_67, n77_uu_c11_71,
   n77_uu_c11_73, n77_uu_c11_79, n77_uu_c11_83, n77_uu_c11_89, n77_uu_c11_97, n77_uu_c11_101,
   n77_uu_c11_103, n77_uu_c11_107, n77_uu_c11_109, n77_uu_c11_113, n77_uu_c11_127,
   n77_uu_c11_131, n77_uu_c11_137, n77_uu_c11_139, n77_uu_c11_149, n77_uu_c11_151,
   n77_uu_c11_157, n77_uu_c11_163, n77_uu_c11_167, n77_uu_c11_173, n77_uu_c11_179,
   n77_uu_c11_181, n77_uu_c11_191, n77_uu_c11_193, n77_uu_c11_197, n77_uu_c11_199,
   n77_uu_c11_211, n77_uu_c11_223, n77_uu_c11_227, n77_uu_c11_229, n77_uu_c11_233,
   n77_uu_c11_239, n77_uu_c11_241, n77_uu_c11_251, n77_uu_c11_257, n77_uu_c11_263,
   n77_uu_c11_269, n77_uu_c11_271, n77_uu_c11_277, n77_uu_c11_281, n77_uu_c11_283,
   n77_uu_c11_293, n77_uu_c11_307, n77_uu_c11_311, n77_uu_c11_313, n77_uu_c11_317,
   n77_uu_c11_331, n77_uu_c11_337, n77_uu_c11_347, n77_uu_c11_349, n77_uu_c11_353,
   n77_uu_c11_359, n77_uu_c11_367, n77_uu_c11_373, n77_uu_c11_379, n77_uu_c11_383,
   n77_uu_c11_389, n77_uu_c11_397, n77_uu_c11_401, n77_uu_c11_409, n77_uu_c11_419,
   n77_uu_c11_421, n77_uu_c11_431, n77_uu_c11_433, n77_uu_c11_439, n77_uu_c11_443,
   n77_uu_c11_449, n77_uu_c11_457, n77_uu_c11_461, n77_uu_c11_463, n77_uu_c11_467,
   n77_uu_c11_479, n77_uu_c11_487, n77_uu_c11_491, n77_uu_c11_499, n77_uu_c11_503,
   n77_uu_c11_509, n77_uu_c11_521, n77_uu_c11_523, n77_uu_c11_541, n77_uu_c11_547,
   n77_uu_c11_557, n77_uu_c11_563, n77_uu_c11_569, n77_uu_c11_571, n77_uu_c11_577,
   n77_uu_c11_587, n77_uu_c11_593, n77_uu_c11_599, n77_uu_c11_601, n77_uu_c11_607,
   n77_uu_c11_613, n77_uu_c11_617, n77_uu_c11_619, n77_uu_c11_631, n77_uu_c11_641,
   n77_uu_c11_643, n77_uu_c11_647, n77_uu_c11_653, n77_uu_c11_659, n77_uu_c11_661,
   n77_uu_c11_673, n77_uu_c11_677, n77_uu_c11_683, n77_uu_c11_691, n77_uu_c11_701,
   n77_uu_c11_709, n77_uu_c11_719, n77_uu_c11_727, n77_uu_c11_733, n77_uu_c11_739,
   n77_uu_c11_743, n77_uu_c11_751, n77_uu_c11_757, n77_uu_c11_761, n77_uu_c11_769,
   n77_uu_c11_773, n77_uu_c11_787, n77_uu_c11_797, n77_uu_c11_809, n77_uu_c11_811,
   n77_uu_c11_821, n77_uu_c11_823, n77_uu_c11_827, n77_uu_c11_829, n77_uu_c11_839,
   n77_uu_c11_853, n77_uu_c11_857, n77_uu_c11_859, n77_uu_c11_863, n77_uu_c11_877,
   n77_uu_c11_881, n77_uu_c11_883, n77_uu_c11_887, n77_uu_c11_907]

theorem n77_uu_T11_ok : n77_uu_AllOk n77_uu_T11 :=
  n77_uu_allOk_cons n77_uu_c11_3_ok <| n77_uu_allOk_cons n77_uu_c11_5_ok <| n77_uu_allOk_cons
    n77_uu_c11_7_ok <| n77_uu_allOk_cons n77_uu_c11_13_ok <| n77_uu_allOk_cons n77_uu_c11_17_ok
    <| n77_uu_allOk_cons n77_uu_c11_19_ok <| n77_uu_allOk_cons n77_uu_c11_23_ok <|
    n77_uu_allOk_cons n77_uu_c11_29_ok <| n77_uu_allOk_cons n77_uu_c11_31_ok <|
    n77_uu_allOk_cons n77_uu_c11_37_ok <| n77_uu_allOk_cons n77_uu_c11_41_ok <|
    n77_uu_allOk_cons n77_uu_c11_43_ok <| n77_uu_allOk_cons n77_uu_c11_47_ok <|
    n77_uu_allOk_cons n77_uu_c11_53_ok <| n77_uu_allOk_cons n77_uu_c11_59_ok <|
    n77_uu_allOk_cons n77_uu_c11_61_ok <| n77_uu_allOk_cons n77_uu_c11_67_ok <|
    n77_uu_allOk_cons n77_uu_c11_71_ok <| n77_uu_allOk_cons n77_uu_c11_73_ok <|
    n77_uu_allOk_cons n77_uu_c11_79_ok <| n77_uu_allOk_cons n77_uu_c11_83_ok <|
    n77_uu_allOk_cons n77_uu_c11_89_ok <| n77_uu_allOk_cons n77_uu_c11_97_ok <|
    n77_uu_allOk_cons n77_uu_c11_101_ok <| n77_uu_allOk_cons n77_uu_c11_103_ok <|
    n77_uu_allOk_cons n77_uu_c11_107_ok <| n77_uu_allOk_cons n77_uu_c11_109_ok <|
    n77_uu_allOk_cons n77_uu_c11_113_ok <| n77_uu_allOk_cons n77_uu_c11_127_ok <|
    n77_uu_allOk_cons n77_uu_c11_131_ok <| n77_uu_allOk_cons n77_uu_c11_137_ok <|
    n77_uu_allOk_cons n77_uu_c11_139_ok <| n77_uu_allOk_cons n77_uu_c11_149_ok <|
    n77_uu_allOk_cons n77_uu_c11_151_ok <| n77_uu_allOk_cons n77_uu_c11_157_ok <|
    n77_uu_allOk_cons n77_uu_c11_163_ok <| n77_uu_allOk_cons n77_uu_c11_167_ok <|
    n77_uu_allOk_cons n77_uu_c11_173_ok <| n77_uu_allOk_cons n77_uu_c11_179_ok <|
    n77_uu_allOk_cons n77_uu_c11_181_ok <| n77_uu_allOk_cons n77_uu_c11_191_ok <|
    n77_uu_allOk_cons n77_uu_c11_193_ok <| n77_uu_allOk_cons n77_uu_c11_197_ok <|
    n77_uu_allOk_cons n77_uu_c11_199_ok <| n77_uu_allOk_cons n77_uu_c11_211_ok <|
    n77_uu_allOk_cons n77_uu_c11_223_ok <| n77_uu_allOk_cons n77_uu_c11_227_ok <|
    n77_uu_allOk_cons n77_uu_c11_229_ok <| n77_uu_allOk_cons n77_uu_c11_233_ok <|
    n77_uu_allOk_cons n77_uu_c11_239_ok <| n77_uu_allOk_cons n77_uu_c11_241_ok <|
    n77_uu_allOk_cons n77_uu_c11_251_ok <| n77_uu_allOk_cons n77_uu_c11_257_ok <|
    n77_uu_allOk_cons n77_uu_c11_263_ok <| n77_uu_allOk_cons n77_uu_c11_269_ok <|
    n77_uu_allOk_cons n77_uu_c11_271_ok <| n77_uu_allOk_cons n77_uu_c11_277_ok <|
    n77_uu_allOk_cons n77_uu_c11_281_ok <| n77_uu_allOk_cons n77_uu_c11_283_ok <|
    n77_uu_allOk_cons n77_uu_c11_293_ok <| n77_uu_allOk_cons n77_uu_c11_307_ok <|
    n77_uu_allOk_cons n77_uu_c11_311_ok <| n77_uu_allOk_cons n77_uu_c11_313_ok <|
    n77_uu_allOk_cons n77_uu_c11_317_ok <| n77_uu_allOk_cons n77_uu_c11_331_ok <|
    n77_uu_allOk_cons n77_uu_c11_337_ok <| n77_uu_allOk_cons n77_uu_c11_347_ok <|
    n77_uu_allOk_cons n77_uu_c11_349_ok <| n77_uu_allOk_cons n77_uu_c11_353_ok <|
    n77_uu_allOk_cons n77_uu_c11_359_ok <| n77_uu_allOk_cons n77_uu_c11_367_ok <|
    n77_uu_allOk_cons n77_uu_c11_373_ok <| n77_uu_allOk_cons n77_uu_c11_379_ok <|
    n77_uu_allOk_cons n77_uu_c11_383_ok <| n77_uu_allOk_cons n77_uu_c11_389_ok <|
    n77_uu_allOk_cons n77_uu_c11_397_ok <| n77_uu_allOk_cons n77_uu_c11_401_ok <|
    n77_uu_allOk_cons n77_uu_c11_409_ok <| n77_uu_allOk_cons n77_uu_c11_419_ok <|
    n77_uu_allOk_cons n77_uu_c11_421_ok <| n77_uu_allOk_cons n77_uu_c11_431_ok <|
    n77_uu_allOk_cons n77_uu_c11_433_ok <| n77_uu_allOk_cons n77_uu_c11_439_ok <|
    n77_uu_allOk_cons n77_uu_c11_443_ok <| n77_uu_allOk_cons n77_uu_c11_449_ok <|
    n77_uu_allOk_cons n77_uu_c11_457_ok <| n77_uu_allOk_cons n77_uu_c11_461_ok <|
    n77_uu_allOk_cons n77_uu_c11_463_ok <| n77_uu_allOk_cons n77_uu_c11_467_ok <|
    n77_uu_allOk_cons n77_uu_c11_479_ok <| n77_uu_allOk_cons n77_uu_c11_487_ok <|
    n77_uu_allOk_cons n77_uu_c11_491_ok <| n77_uu_allOk_cons n77_uu_c11_499_ok <|
    n77_uu_allOk_cons n77_uu_c11_503_ok <| n77_uu_allOk_cons n77_uu_c11_509_ok <|
    n77_uu_allOk_cons n77_uu_c11_521_ok <| n77_uu_allOk_cons n77_uu_c11_523_ok <|
    n77_uu_allOk_cons n77_uu_c11_541_ok <| n77_uu_allOk_cons n77_uu_c11_547_ok <|
    n77_uu_allOk_cons n77_uu_c11_557_ok <| n77_uu_allOk_cons n77_uu_c11_563_ok <|
    n77_uu_allOk_cons n77_uu_c11_569_ok <| n77_uu_allOk_cons n77_uu_c11_571_ok <|
    n77_uu_allOk_cons n77_uu_c11_577_ok <| n77_uu_allOk_cons n77_uu_c11_587_ok <|
    n77_uu_allOk_cons n77_uu_c11_593_ok <| n77_uu_allOk_cons n77_uu_c11_599_ok <|
    n77_uu_allOk_cons n77_uu_c11_601_ok <| n77_uu_allOk_cons n77_uu_c11_607_ok <|
    n77_uu_allOk_cons n77_uu_c11_613_ok <| n77_uu_allOk_cons n77_uu_c11_617_ok <|
    n77_uu_allOk_cons n77_uu_c11_619_ok <| n77_uu_allOk_cons n77_uu_c11_631_ok <|
    n77_uu_allOk_cons n77_uu_c11_641_ok <| n77_uu_allOk_cons n77_uu_c11_643_ok <|
    n77_uu_allOk_cons n77_uu_c11_647_ok <| n77_uu_allOk_cons n77_uu_c11_653_ok <|
    n77_uu_allOk_cons n77_uu_c11_659_ok <| n77_uu_allOk_cons n77_uu_c11_661_ok <|
    n77_uu_allOk_cons n77_uu_c11_673_ok <| n77_uu_allOk_cons n77_uu_c11_677_ok <|
    n77_uu_allOk_cons n77_uu_c11_683_ok <| n77_uu_allOk_cons n77_uu_c11_691_ok <|
    n77_uu_allOk_cons n77_uu_c11_701_ok <| n77_uu_allOk_cons n77_uu_c11_709_ok <|
    n77_uu_allOk_cons n77_uu_c11_719_ok <| n77_uu_allOk_cons n77_uu_c11_727_ok <|
    n77_uu_allOk_cons n77_uu_c11_733_ok <| n77_uu_allOk_cons n77_uu_c11_739_ok <|
    n77_uu_allOk_cons n77_uu_c11_743_ok <| n77_uu_allOk_cons n77_uu_c11_751_ok <|
    n77_uu_allOk_cons n77_uu_c11_757_ok <| n77_uu_allOk_cons n77_uu_c11_761_ok <|
    n77_uu_allOk_cons n77_uu_c11_769_ok <| n77_uu_allOk_cons n77_uu_c11_773_ok <|
    n77_uu_allOk_cons n77_uu_c11_787_ok <| n77_uu_allOk_cons n77_uu_c11_797_ok <|
    n77_uu_allOk_cons n77_uu_c11_809_ok <| n77_uu_allOk_cons n77_uu_c11_811_ok <|
    n77_uu_allOk_cons n77_uu_c11_821_ok <| n77_uu_allOk_cons n77_uu_c11_823_ok <|
    n77_uu_allOk_cons n77_uu_c11_827_ok <| n77_uu_allOk_cons n77_uu_c11_829_ok <|
    n77_uu_allOk_cons n77_uu_c11_839_ok <| n77_uu_allOk_cons n77_uu_c11_853_ok <|
    n77_uu_allOk_cons n77_uu_c11_857_ok <| n77_uu_allOk_cons n77_uu_c11_859_ok <|
    n77_uu_allOk_cons n77_uu_c11_863_ok <| n77_uu_allOk_cons n77_uu_c11_877_ok <|
    n77_uu_allOk_cons n77_uu_c11_881_ok <| n77_uu_allOk_cons n77_uu_c11_883_ok <|
    n77_uu_allOk_cons n77_uu_c11_887_ok <| n77_uu_allOk_cons n77_uu_c11_907_ok <|
    n77_uu_allOk_nil

end MockTheta.N77

end
