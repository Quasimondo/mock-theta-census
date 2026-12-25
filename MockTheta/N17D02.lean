module

public import MockTheta.N17Check

/-!
# v261 Corollary 125 (4): certificates, part 2 of 24

The certificates for the 292 pairs `(r, ℓ)` from `(13, 7)` to
`(17, 197)`, each with the kernel check `n17_chk C = true` (`decide +kernel`).
Generated data (format: `N17Cert` in `N17Check`); the numbers are hexadecimal.
-/

@[expose] public section

namespace MockTheta.N17

/-- The certificate for `(r, ℓ) = (13, 7)`. -/
def n17_c13_7 : N17Cert where
  r := 13
  l := 7
  f := 12
  K := 34
  k := 3
  s := 19
  mu := 74899
  G := [0x1249249249]
  M := [0xc40000000]
  U := [0x5a648dd4392a1233456418ce87025c32464c2a9ba4bac6d14d6a91]
  V := [0xc1c9ae054526932c30ba8963702600914074380c1655bd5981bc13]
  inv := [(13, [0x29cb814e5])]

set_option maxRecDepth 100000 in
theorem n17_c13_7_ok : n17_chk n17_c13_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 11)`. -/
def n17_c13_11 : N17Cert where
  r := 13
  l := 11
  f := 12
  K := 38
  k := 4
  s := 22
  mu := 381301
  G := [0x1111111111111]
  M := [0xa10000000000]
  U := [0x5006919583509687280922294679745568868a2424565017363a206a6076913981110699]
  V := [0x923195585223818121391270a558a3509065778890704a09549002551823546a52382665]
  inv := [(13, [0x5a4938271605])]

set_option maxRecDepth 100000 in
theorem n17_c13_11_ok : n17_chk n17_c13_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 17)`. -/
def n17_c13_17 : N17Cert where
  r := 13
  l := 17
  f := 6
  K := 38
  k := 5
  s := 23
  mu := 493448
  G := [0x4a2208a1]
  M := [0x20559d46]
  U := [0x48cea138ae69d0433a10631862a5431a1c67846d5296e]
  V := [0x28d5068581808cf2216380cca4252049442310c230d6a]
  inv := [(13, [0x16f1b425])]

set_option maxRecDepth 100000 in
theorem n17_c13_17_ok : n17_chk n17_c13_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 19)`. -/
def n17_c13_19 : N17Cert where
  r := 13
  l := 19
  f := 12
  K := 42
  k := 5
  s := 25
  mu := 1766023
  G := [0x1084210842108421]
  M := [0x904000000000000]
  U := [
    0x95af399a809c6b8c4a932087496300958b5ade990c706402e80ce60a9ed8006d001031862d248a083e4a5c0c1]
  V := [
    0x4908139625525297b08211a452b86b1918083d0964126748832b9cd29205015a361c8400df10c4426b1a408c8b]
  inv := [(13, [0x835472062e5a0a2])]

set_option maxRecDepth 100000 in
theorem n17_c13_19_ok : n17_chk n17_c13_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 23)`. -/
def n17_c13_23 : N17Cert where
  r := 13
  l := 23
  f := 6
  K := 40
  k := 5
  s := 24
  mu := 729445
  G := [0x52240921]
  M := [0x2c96ad8a]
  U := [0x3a8e614cb0b4db143505a0db4215ea119801adc8450d2]
  V := [0x4894a3341685a656a44c2b4615288a5b551108f1b0d4b]
  inv := [(13, [0xa472251])]

set_option maxRecDepth 100000 in
theorem n17_c13_23_ok : n17_chk n17_c13_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 29)`. -/
def n17_c13_29 : N17Cert where
  r := 13
  l := 29
  f := 3
  K := 40
  k := 5
  s := 24
  mu := 578525
  G := [0x8d9c]
  M := [0x7063]
  U := [0x316bf013ae47a6984c94a5c]
  V := [0x19ce3865bcb6b8596786486]
  inv := [(13, [0x6eba])]

set_option maxRecDepth 100000 in
theorem n17_c13_29_ok : n17_chk n17_c13_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 31)`. -/
def n17_c13_31 : N17Cert where
  r := 13
  l := 31
  f := 4
  K := 42
  k := 5
  s := 25
  mu := 1082402
  G := [0x122c81]
  M := [0xf134b]
  U := [0xbe040b9e5edebd6c7bb7b5b359f591]
  V := [0x3bc5c37907306e113277c1c0ba8e4f]
  inv := [(13, [0xe41c2])]

set_option maxRecDepth 100000 in
theorem n17_c13_31_ok : n17_chk n17_c13_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 37)`. -/
def n17_c13_37 : N17Cert where
  r := 13
  l := 37
  f := 12
  K := 48
  k := 6
  s := 29
  mu := 14510025
  G := [0x1041041041041041041]
  M := [0x901000000000000000]
  U := [
    0x81650329d54c744322,
    0x78d3566cd2d25df0577916cd89e12370200288d8c911b0c73e17ce6615e11a31133a24803828212457da5d031c]
  V := [
    0x39481f38f7480222d9,
    0x19e4117011a27cd2c86e26cf34a8d33cc79b7436c11e218e01261e06188d65289209340419484b70f10988881e]
  inv := [(13, [0x46239f2dc219156093])]

set_option maxRecDepth 100000 in
theorem n17_c13_37_ok : n17_chk n17_c13_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 41)`. -/
def n17_c13_41 : N17Cert where
  r := 13
  l := 41
  f := 12
  K := 50
  k := 6
  s := 30
  mu := 26188825
  G := [0x1041041041041041041]
  M := [0xa01000000000000000]
  U := [
    0x65c10b4561133e22dd,
    0x8e50679e480f89821854204705a9a61860da7223164d41956834a19c144994b7094e53212495107a61e72ce6df]
  V := [
    0x5e439f0a22a899784d,
    0xd28098555607a375b0199069a415f4662a58c630c0c31686c61658482177a84c40830458964264e671e55f79f]
  inv := [(13, [0x5836467097cc88f952])]

set_option maxRecDepth 100000 in
theorem n17_c13_41_ok : n17_chk n17_c13_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 43)`. -/
def n17_c13_43 : N17Cert where
  r := 13
  l := 43
  f := 6
  K := 46
  k := 6
  s := 28
  mu := 6242686
  G := [0x13022c2301]
  M := [0xa8c78e74d]
  U := [0x4175581266d94573a27e146494ba4918c0861519231004467991c4]
  V := [0x137a584231e7982a371e54e4151089698dd9189a00a93c46a341c]
  inv := [(13, [0x59c74d394])]

set_option maxRecDepth 100000 in
theorem n17_c13_43_ok : n17_chk n17_c13_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 47)`. -/
def n17_c13_47 : N17Cert where
  r := 13
  l := 47
  f := 4
  K := 44
  k := 6
  s := 27
  mu := 2855697
  G := [0x1258241]
  M := [0xb89958]
  U := [0xa617d319648ea2e193168745a817428ab128]
  V := [0x2aab8355d4aa85c85648475854549f38429e]
  inv := [(13, [0x4136de])]

set_option maxRecDepth 100000 in
theorem n17_c13_47_ok : n17_chk n17_c13_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 53)`. -/
def n17_c13_53 : N17Cert where
  r := 13
  l := 53
  f := 1
  K := 40
  k := 6
  s := 25
  mu := 633103
  G := [0x44]
  M := [0x34]
  U := [0xd8b45782]
  V := [0xa6acad310]
  inv := [(13, [0x15])]

set_option maxRecDepth 100000 in
theorem n17_c13_53_ok : n17_chk n17_c13_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 59)`. -/
def n17_c13_59 : N17Cert where
  r := 13
  l := 59
  f := 12
  K := 52
  k := 6
  s := 31
  mu := 36398028
  G := [0x1041041041041041041]
  M := [0xe81000000000000000]
  U := [
    0x6d56ad8d7343ad7156,
    0x6898a84abc6b5aeaf6dacc5eadd96d223c36a7872ec534203a33d42d2ea339404502433986a277077b50da3986]
  V := [
    0xb22307acf6c4a9e434,
    0xa411d31f64e08b8acaca062f8f082ee430ef45969618f0dd150d39cb8d667f93a596cb6b6b35628a6672af5a9f]
  inv := [(13, [0x2526e4b7610d59fa31])]

set_option maxRecDepth 100000 in
theorem n17_c13_59_ok : n17_chk n17_c13_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 61)`. -/
def n17_c13_61 : N17Cert where
  r := 13
  l := 61
  f := 3
  K := 46
  k := 6
  s := 28
  mu := 4400582
  G := [0x4f9bc]
  M := [0x3c3f9]
  U := [0xb7b6855cd45f76302d0eb070422]
  V := [0x2d04e8e9e3026568a28a89d48a]
  inv := [(13, [0x17096])]

set_option maxRecDepth 100000 in
theorem n17_c13_61_ok : n17_chk n17_c13_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 67)`. -/
def n17_c13_67 : N17Cert where
  r := 13
  l := 67
  f := 12
  K := 54
  k := 7
  s := 33
  mu := 128207979
  G := [0x1020408102040810204081]
  M := [0x840400000000000000000]
  U := [
    0x8279db514860161ed58b82c317be24f13916,
    0xe5e8c840d2961c2c89a7c5869038942c114e4ca442ecdad00e479b4e9822c1038d06106582e7e1471d5419ba4]
  V := [
    0x60e17182619d0f59017132a840a15f05ac10,
    0x465400223d00d3e79f2982b8ab356742b75cf95bb1210938107830874adf908298f1c6424b406ccc7216c34542]
  inv := [(13, [0x481548a5c3d9947065e9e])]

set_option maxRecDepth 100000 in
theorem n17_c13_67_ok : n17_chk n17_c13_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 71)`. -/
def n17_c13_71 : N17Cert where
  r := 13
  l := 71
  f := 12
  K := 54
  k := 7
  s := 33
  mu := 120984995
  G := [0x1020408102040810204081]
  M := [0x8c0400000000000000000]
  U := [
    0x82219115ca85b65815b105a755ab00f03838,
    0x490cc0786d02d76498c35718d1224bc79924bd4275841db74efc03906644b91ae87ae60681311e083954aa1f30]
  V := [
    0x161c6864695a954e14599749901f3e3a1216,
    0x4359466e0d741189188a583112748e069906d44a33d09b423af1c855a1ccb87025f1a8a0d82e567c29d8298609]
  inv := [(13, [0x78c531b20160b65680a8a])]

set_option maxRecDepth 100000 in
theorem n17_c13_71_ok : n17_chk n17_c13_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 73)`. -/
def n17_c13_73 : N17Cert where
  r := 13
  l := 73
  f := 4
  K := 48
  k := 7
  s := 30
  mu := 14708793
  G := [0x12838a01]
  M := [0x9051a0e]
  U := [0x68184192efe0114264a285809d9e248452a56711b6]
  V := [0x6e0d2053cc892a125c9250430a271e6624606b9a08]
  inv := [(13, [0x566d69d])]

set_option maxRecDepth 100000 in
theorem n17_c13_73_ok : n17_chk n17_c13_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 79)`. -/
def n17_c13_79 : N17Cert where
  r := 13
  l := 79
  f := 1
  K := 42
  k := 7
  s := 27
  mu := 1698959
  G := [0x8c]
  M := [0x4e]
  U := [0x21b24d11c16]
  V := [0x17ab6018b3b]
  inv := [(13, [0x6])]

set_option maxRecDepth 100000 in
theorem n17_c13_79_ok : n17_chk n17_c13_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 83)`. -/
def n17_c13_83 : N17Cert where
  r := 13
  l := 83
  f := 4
  K := 50
  k := 7
  s := 31
  mu := 25873297
  G := [0x110dc401]
  M := [0xa422537]
  U := [0x845e929444154374465310cde00817040420231624]
  V := [0x971493e58f044a664ddc4a0383ae60a57bf66655cb]
  inv := [(13, [0x32ecbb9])]

set_option maxRecDepth 100000 in
theorem n17_c13_83_ok : n17_chk n17_c13_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 89)`. -/
def n17_c13_89 : N17Cert where
  r := 13
  l := 89
  f := 12
  K := 56
  k := 7
  s := 34
  mu := 193032239
  G := [0x1020408102040810204081]
  M := [0xb00400000000000000000]
  U := [
    0x6124b283478a1f1c95c9c9a75608780d18d6,
    0x6c4d929948542a4dd82370c00287c52ad11f34817006980964b5fb11d60b471e0c8a825559516211e34b0c899b]
  V := [
    0xcfd49584602832c206b51e9ce13349c9855,
    0x11d14a9c65824424a1bc4f0cba4a855c040c429b93b4c19a00259bb5136741623e2332c89ebe1ed543a2d16184]
  inv := [(13, [0x534914b3710a3d1ad832f])]

set_option maxRecDepth 100000 in
theorem n17_c13_89_ok : n17_chk n17_c13_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 97)`. -/
def n17_c13_97 : N17Cert where
  r := 13
  l := 97
  f := 12
  K := 58
  k := 7
  s := 35
  mu := 354224107
  G := [0x1020408102040810204081]
  M := [0xc00400000000000000000]
  U := [
    0x92624aba22af570754293676228ba109ee09,
    0xaea6070288031b2d8f32589ca2888354c76602cc479741b8865623bb6deba0573aa5d40e534a0cc11951175036]
  V := [
    0xaf22f941f16146b145c1a0a551a77548d010,
    0x6b0f880efc7504f35d24284c4d925822bebd5e1332d2109960a8c456eedc5ca0a5cba0321254729ead586e072e]
  inv := [(13, [0xa50da252c1ecca76b0e8e])]

set_option maxRecDepth 100000 in
theorem n17_c13_97_ok : n17_chk n17_c13_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 101)`. -/
def n17_c13_101 : N17Cert where
  r := 13
  l := 101
  f := 6
  K := 54
  k := 7
  s := 33
  mu := 85048858
  G := [0x49022208901]
  M := [0x3212a452893]
  U := [0x9af9529151c2154aecb9c5755f38b7503155af2a60a7612d6aa0a6598d5265e]
  V := [0x2f1050e1b54d217ef664d6f4c4bd9c113630ced7a0ab4b248906af2ead76a34]
  inv := [(13, [0x2ccb66c4c8b])]

set_option maxRecDepth 100000 in
theorem n17_c13_101_ok : n17_chk n17_c13_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 103)`. -/
def n17_c13_103 : N17Cert where
  r := 13
  l := 103
  f := 2
  K := 48
  k := 7
  s := 30
  mu := 10424678
  G := [0x4b81]
  M := [0x3317]
  U := [0x2b08c1a1c1acd91b8d559]
  V := [0xc7140826ead540a09c7e5]
  inv := [(13, [0x2320])]

set_option maxRecDepth 100000 in
theorem n17_c13_103_ok : n17_chk n17_c13_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 107)`. -/
def n17_c13_107 : N17Cert where
  r := 13
  l := 107
  f := 3
  K := 50
  k := 7
  s := 31
  mu := 20069941
  G := [0x27496a]
  M := [0x1a8ea1]
  U := [0x904570aeb3aabce1f4cbb19390a8839]
  V := [0x138db35650c7ac4b0816c3522aba9065]
  inv := [(13, [0x109b41])]

set_option maxRecDepth 100000 in
theorem n17_c13_107_ok : n17_chk n17_c13_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 109)`. -/
def n17_c13_109 : N17Cert where
  r := 13
  l := 109
  f := 4
  K := 52
  k := 7
  s := 32
  mu := 39403370
  G := [0x15085401]
  M := [0xd8a2221]
  U := [0x7af128c2d108a704f504f8b5193cc13c51e7a0d5d5]
  V := [0x4774f851271de2d886f8652bebaa76ad1002cddea6]
  inv := [(13, [0x2550c5a])]

set_option maxRecDepth 100000 in
theorem n17_c13_109_ok : n17_chk n17_c13_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 113)`. -/
def n17_c13_113 : N17Cert where
  r := 13
  l := 113
  f := 3
  K := 52
  k := 7
  s := 32
  mu := 38008561
  G := [0x25c270]
  M := [0x1c0ba8]
  U := [0x882b7970b7439a3ce0d48a38df61b1f]
  V := [0x3687ad6dee1b33476eb8ea16194df7c7]
  inv := [(13, [0xbabad])]

set_option maxRecDepth 100000 in
theorem n17_c13_113_ok : n17_chk n17_c13_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 127)`. -/
def n17_c13_127 : N17Cert where
  r := 13
  l := 127
  f := 6
  K := 56
  k := 7
  s := 34
  mu := 135274561
  G := [0x57825c09781]
  M := [0x3f2f9ec6730]
  U := [0xac9ea4a77e983940a48ac8b69fa203f042c555262935f159a41e60c6de9ba3d]
  V := [0x22532d5c66da3cbf3a20b8847ba99205cb6bd7e5b5c52e6ebb52b21d9562a29]
  inv := [(13, [0xa47de3dbea])]

set_option maxRecDepth 100000 in
theorem n17_c13_127_ok : n17_chk n17_c13_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 131)`. -/
def n17_c13_131 : N17Cert where
  r := 13
  l := 131
  f := 1
  K := 48
  k := 8
  s := 31
  mu := 16393005
  G := [0x112]
  M := [0x82]
  U := [0x2d4f312b1963]
  V := [0x58432a4d8222]
  inv := [(13, [0x3e])]

set_option maxRecDepth 100000 in
theorem n17_c13_131_ok : n17_chk n17_c13_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 137)`. -/
def n17_c13_137 : N17Cert where
  r := 13
  l := 137
  f := 12
  K := 60
  k := 8
  s := 37
  mu := 1003204040
  G := [0x1010101010101010101010101]
  M := [0x880100000000000000000000]
  U := [
    0x137e5949347d827e1b7d174b1e0a7a74622a201e723527041d0a63,
    0x2b8257311f1526503b0367200a0e43210e81284b5e0306491627782f6d0324575f0a7c3b2e6b415e18150a5236]
  V := [
    0xa18416c4344067c13153f5c422f6a78090178316930615a7b6b1f,
    0x64171f0a01061c532e1d503c633b561c753b62446c19350e877d785a6e2b418381532a0c091e4e820a067e0513]
  inv := [(13, [0x152a3f54697e0a1f34495e73])]

set_option maxRecDepth 100000 in
theorem n17_c13_137_ok : n17_chk n17_c13_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 139)`. -/
def n17_c13_139 : N17Cert where
  r := 13
  l := 139
  f := 3
  K := 52
  k := 8
  s := 33
  mu := 61798091
  G := [0x11b2f8a]
  M := [0x8a1b0d]
  U := [0x42f772b352d2d250412753c386357835b3c]
  V := [0x5a026b29212501303376386365696b777181]
  inv := [(13, [0x4d474c])]

set_option maxRecDepth 100000 in
theorem n17_c13_139_ok : n17_chk n17_c13_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 149)`. -/
def n17_c13_149 : N17Cert where
  r := 13
  l := 149
  f := 12
  K := 60
  k := 8
  s := 37
  mu := 922409084
  G := [0x1010101010101010101010101]
  M := [0x940100000000000000000000]
  U := [
    0x394392543e3b92808b26196b4b05556388324b1061447f491b8c6f,
    0x2f1b834c5e925986447d58121c325c4c1f2e5d306e24784a03096582930581077513528a1d7535912c8b415681]
  V := [
    0x7853060c2564177439190101546771620c863681675d21422a4f87,
    0x57047f55401286234a642e2c3644716b581e166480805f6d4f07520c4a3339426e4a8374112e310a5a78423585]
  inv := [(13, [0x7e675039220b89725b442d16])]

set_option maxRecDepth 100000 in
theorem n17_c13_149_ok : n17_chk n17_c13_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 151)`. -/
def n17_c13_151 : N17Cert where
  r := 13
  l := 151
  f := 4
  K := 56
  k := 8
  s := 35
  mu := 227547937
  G := [0x110581001]
  M := [0x96108658]
  U := [0x847042e880445494d5407730f6f5f406003890f6c648f70]
  V := [0x778741b565d584a256a72477a373e68151418570b782b88]
  inv := [(13, [0x7d0b8b19])]

set_option maxRecDepth 100000 in
theorem n17_c13_151_ok : n17_chk n17_c13_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 157)`. -/
def n17_c13_157 : N17Cert where
  r := 13
  l := 157
  f := 1
  K := 48
  k := 8
  s := 31
  mu := 13678240
  G := [0x104]
  M := [0x9c]
  U := [0x9300461a388c]
  V := [0x12594d1b6091]
  inv := [(13, [0x5e])]

set_option maxRecDepth 100000 in
theorem n17_c13_157_ok : n17_chk n17_c13_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 163)`. -/
def n17_c13_163 : N17Cert where
  r := 13
  l := 163
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1686367528
  G := [0x1010101010101010101010101]
  M := [0xa20100000000000000000000]
  U := [
    0x41018d6f49506475398780082a619237904d9b170a605d3c991b12,
    0x1c462c8b85726a614554803549544d521b252a530e9f435c4a3f5d0c604e0109495d05210870129d7e4d653c25]
  V := [
    0x8a5748977e35539f201b177f1f2058265f516f1b658e3c3f88629e,
    0x89991f9b96444c88065c803358120e251c4e01149e5b8a35264f842e8b878f134400682b53643c6560348f8718]
  inv := [(13, [0x19324b647d960c253e577089])]

set_option maxRecDepth 100000 in
theorem n17_c13_163_ok : n17_chk n17_c13_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 167)`. -/
def n17_c13_167 : N17Cert where
  r := 13
  l := 167
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1645975491
  G := [0x1010101010101010101010101]
  M := [0xa60100000000000000000000]
  U := [
    0x4757329c8659430b552a24360a304a2700339e356fa138288a477c,
    0x417b450944927b9b31a28d1180777296573a15a35541a34a0d6293332f259b0c86968f010406170c38585e9f89]
  V := [
    0x4a47e1208492f3051396f5e486a9d753904981f052a883b982e8c,
    0x146e5f93515c622b519ca2a360223b301e2f75846d946ea43f234e401d764e21782861a540137b3862a16c4ea6]
  inv := [(13, [0x4d9a408d3380267319660c59])]

set_option maxRecDepth 100000 in
theorem n17_c13_167_ok : n17_chk n17_c13_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 173)`. -/
def n17_c13_173 : N17Cert where
  r := 13
  l := 173
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 397222409
  G := [0x1280227022801]
  M := [0xac28842a8329]
  U := [0x49a221b095b572c8b791b8e327d474d6d1189634a993b45948171168b6a9c12189a960c]
  V := [0x54a7444e6c5c248a2e062d740244614ca00a67372e0d793c4f0d483b682c10648e9da79e]
  inv := [(13, [0x9b7f5b512d11])]

set_option maxRecDepth 100000 in
theorem n17_c13_173_ok : n17_chk n17_c13_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 179)`. -/
def n17_c13_179 : N17Cert where
  r := 13
  l := 179
  f := 6
  K := 58
  k := 8
  s := 36
  mu := 383907692
  G := [0x10e020d020e01]
  M := [0xb20ea410a30f]
  U := [0x5d169d0f2651118970a34544414e2d4566440f8c6038413c640d75693d81982f0699b074]
  V := [0x5844290a8bad3013304e1f4da8b243a52aa9079c8cad223e3c456b0144404a41462a6506]
  inv := [(13, [0x6335486a7d4f])]

set_option maxRecDepth 100000 in
theorem n17_c13_179_ok : n17_chk n17_c13_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 181)`. -/
def n17_c13_181 : N17Cert where
  r := 13
  l := 181
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 94916405
  G := [0x12d01]
  M := [0xb42d]
  U := [0xa36fa5899f689c7d3ba4aa0b]
  V := [0x542151394576855c5d8fa661]
  inv := [(13, [0x4d67])]

set_option maxRecDepth 100000 in
theorem n17_c13_181_ok : n17_chk n17_c13_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 191)`. -/
def n17_c13_191 : N17Cert where
  r := 13
  l := 191
  f := 3
  K := 56
  k := 8
  s := 35
  mu := 179893919
  G := [0x1052ebe]
  M := [0xbe0515]
  U := [0x472e45ba9584aa4b2b975f1f364a24922ea3]
  V := [0x1563b7066f48acb06a7aab04ab2c2b8b6f7b]
  inv := [(13, [0xb065af])]

set_option maxRecDepth 100000 in
theorem n17_c13_191_ok : n17_chk n17_c13_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 193)`. -/
def n17_c13_193 : N17Cert where
  r := 13
  l := 193
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2848475720
  G := [0x1010101010101010101010101]
  M := [0xc00100000000000000000000]
  U := [
    0x20663b2f675aa985a27825894208bc25990f95b657a262a706029b,
    0x158e9924a537730e649e748077443023607187133291b636912b09b0aa991f756c5d2d0d11bd860dbaaba42e54]
  V := [
    0x4e2bad4239b39a5cafb24d5437b27a1aaa09299b701f491c59a477,
    0xd6099a4758999b8bb8749964240229d8a39a5290942093115905911954111512e413f76bf5d490a1abf5eabba]
  inv := [(13, [0x59b24aa33b942c851d760e67])]

set_option maxRecDepth 100000 in
theorem n17_c13_193_ok : n17_chk n17_c13_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 197)`. -/
def n17_c13_197 : N17Cert where
  r := 13
  l := 197
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2790638650
  G := [0x1010101010101010101010101]
  M := [0xc40100000000000000000000]
  U := [
    0x8310b294218a1eb83f0071881277a34b5c9a2f9a9c745608321eb7,
    0x316941838871402f7b4da0669a94375c44b5086740a3007f3c074c077463b3482b8d817858191c5f6c4ac286b1]
  V := [
    0xc724a0e52702f511ea38b7d0e73a68404543c3b9d8e6d53209947,
    0x45051f391f532c037094156d9d816f761ca4331a939e5a057c789c1a5493ae9983b9aab15c9fb5344177607ab2]
  inv := [(13, [0x6a0f791e882d973ca64bb55a])]

set_option maxRecDepth 100000 in
theorem n17_c13_197_ok : n17_chk n17_c13_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 199)`. -/
def n17_c13_199 : N17Cert where
  r := 13
  l := 199
  f := 6
  K := 60
  k := 8
  s := 37
  mu := 690648008
  G := [0x1190218021901]
  M := [0xc619ad1bac1a]
  U := [0x8c3e8e8607afc2ac531f271166693408a1189f1c984e3816544a134085401c264c86118e]
  V := [0xb75a82ac139b76447b4e9fae9fb664512b7b4e9c6989c015391a9f0fb8954982247a5200]
  inv := [(13, [0x618681454065])]

set_option maxRecDepth 100000 in
theorem n17_c13_199_ok : n17_chk n17_c13_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 211)`. -/
def n17_c13_211 : N17Cert where
  r := 13
  l := 211
  f := 3
  K := 56
  k := 8
  s := 35
  mu := 162842362
  G := [0x11ca3d2]
  M := [0xd21c0c]
  U := [0x6336380a831fc87f5c15c520016788bc3636]
  V := [0xad6215037a18a1b6529c7494ad9e87814762]
  inv := [(13, [0x5f0c5e])]

set_option maxRecDepth 100000 in
theorem n17_c13_211_ok : n17_chk n17_c13_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 223)`. -/
def n17_c13_223 : N17Cert where
  r := 13
  l := 223
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2465272709
  G := [0x1010101010101010101010101]
  M := [0xde0100000000000000000000]
  U := [
    0x7b61dd5d1639ca5fd5d67976677b455d0eba6b752acca403876fd4,
    0x5316fbd40dcb24e55b215000b85a23f030bd23f3d50b12814c2386d9c03b04f6b0b82c1d8ca701388a7983606]
  V := [
    0x260dbaca6c1e0ba809bf8bab0f539687c297620853496a1a5bcbb2,
    0x80397c2f31bc35452a3116327661968d896c6cce6bc012c7d4d60d9ac095217902833a1e2c0249af1ca227959f]
  inv := [(13, [0x781189229a33ab44bc55cd66])]

set_option maxRecDepth 100000 in
theorem n17_c13_223_ok : n17_chk n17_c13_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 227)`. -/
def n17_c13_227 : N17Cert where
  r := 13
  l := 227
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2421831780
  G := [0x1010101010101010101010101]
  M := [0xe20100000000000000000000]
  U := [
    0x1df99ae19ba76434244dd8581303372a40819cb133dd49b3887a6,
    0x6daa5f2ed84880a244a06dbc90798b442b298ca3d721864895d047ab8e83303677472184b04b6a63c38ca881a2]
  V := [
    0xa4a57f34676d78352a91b2583f2fb94a3569b88f770e46c39f8490,
    0x354dd6946f7e4f82559edfaddc842302dbaa67503f637ec63a9bb89f617f96e18259546d2ccd754c10d3453c0c]
  inv := [(13, [0xc09d7a573411d1ae8b684522])]

set_option maxRecDepth 100000 in
theorem n17_c13_227_ok : n17_chk n17_c13_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 229)`. -/
def n17_c13_229 : N17Cert where
  r := 13
  l := 229
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 300085052
  G := [0x12e082e01]
  M := [0xe42eb608]
  U := [0x1b646fa74adcc6c94b0c3dc56b13d8320722d63630dedb35]
  V := [0xb6ac390b48a80ab5194641d70555a1ab85a633b77776e144]
  inv := [(13, [0x6e846076])]

set_option maxRecDepth 100000 in
theorem n17_c13_229_ok : n17_chk n17_c13_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 233)`. -/
def n17_c13_233 : N17Cert where
  r := 13
  l := 233
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 147466689
  G := [0x10301]
  M := [0xe803]
  U := [0xd74c440876c796b7a6fb8a9]
  V := [0xc704b99779dcbb7546615c49]
  inv := [(13, [0x5d8b])]

set_option maxRecDepth 100000 in
theorem n17_c13_233_ok : n17_chk n17_c13_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 239)`. -/
def n17_c13_239 : N17Cert where
  r := 13
  l := 239
  f := 4
  K := 60
  k := 8
  s := 37
  mu := 575058383
  G := [0x154285401]
  M := [0xee549a28]
  U := [0x553a93be4fafa49ac46f5ee305632f5619794509c2791529]
  V := [0x5c35356689be8275e5957f1c22b54dcf5e1c3b27a1329249]
  inv := [(13, [0x21b03ecd])]

set_option maxRecDepth 100000 in
theorem n17_c13_239_ok : n17_chk n17_c13_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 241)`. -/
def n17_c13_241 : N17Cert where
  r := 13
  l := 241
  f := 12
  K := 66
  k := 8
  s := 40
  mu := 4562288912
  G := [0x1010101010101010101010101]
  M := [0xf00100000000000000000000]
  U := [
    0x40e26b00334e2f12225e01962148cde5c2241f5175d9dfbd8590b6,
    0x859081e268db19b3381dd1b89a3e7002deb109ce9fa9b39e33a7061879b04d7f79c255daa80171d23b508f3b3c]
  V := [
    0xe8c7856149e03e2be742823b3d2ce6301769a004d101d5653c5cc1,
    0x1b57c66c9f8f5a9f9b9944461883a551603fba0138c7c0c151cf0b4e4996c8d5b9c1ccd451846769bc066b8c97]
  inv := [(13, [0x254a6f94b9de12375c81a6cb])]

set_option maxRecDepth 100000 in
theorem n17_c13_241_ok : n17_chk n17_c13_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 251)`. -/
def n17_c13_251 : N17Cert where
  r := 13
  l := 251
  f := 6
  K := 62
  k := 8
  s := 38
  mu := 1095131104
  G := [0x11c021b021c01]
  M := [0xfa1cde1edd1d]
  U := [0x27313ace8d4da53f943952daf15c6e213d872f5fd9b61f364c62ae0374c3ca8652d25440]
  V := [0x346b44e3e51e7bece1905f7413cd7038b167f643436c27e4ebc88359ad5ece7285e04c69]
  inv := [(13, [0x8d496892b16d])]

set_option maxRecDepth 100000 in
theorem n17_c13_251_ok : n17_chk n17_c13_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 257)`. -/
def n17_c13_257 : N17Cert where
  r := 13
  l := 257
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 2139127681
  G := [0x4e60239008e601]
  M := [0x20073469d51874]
  U := [
    0x622b1364d57904c6a00b0500a440997c66a40f051c45f401a0ee8443294ac8a49a71d0e9451b556cc]
  V := [
    0x2a1589e1b20bf196ec151a148f85e24c6eb1098c5845f5b1b40e02278e0a2cb4bac5ba723631da073]
  inv := [(13, [0xd2651b3293697])]

set_option maxRecDepth 100000 in
theorem n17_c13_257_ok : n17_chk n17_c13_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 263)`. -/
def n17_c13_263 : N17Cert where
  r := 13
  l := 263
  f := 3
  K := 58
  k := 9
  s := 37
  mu := 522581573
  G := [0x865cb06]
  M := [0x4183282]
  U := [0x1fc35540a9b6b70dbb592092c8e890785c86db65b]
  V := [0x746671b64b4f0310582c021a01028921f22dc8fd]
  inv := [(13, [0x1d52a74])]

set_option maxRecDepth 100000 in
theorem n17_c13_263_ok : n17_chk n17_c13_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 269)`. -/
def n17_c13_269 : N17Cert where
  r := 13
  l := 269
  f := 3
  K := 58
  k := 9
  s := 37
  mu := 510925478
  G := [0x8d88d0c]
  M := [0x4306c71]
  U := [0xd84d0e380306c6b35ddedd519ed30614c3bd0a55]
  V := [0x22503481df2317f2cde4e916110949e0324c76ac]
  inv := [(13, [0x235be8c])]

set_option maxRecDepth 100000 in
theorem n17_c13_269_ok : n17_chk n17_c13_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 271)`. -/
def n17_c13_271 : N17Cert where
  r := 13
  l := 271
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 8114476958
  G := [0x1008040201008040201008040201]
  M := [0x870040000000000000000000000]
  U := [
    0x2ba6c667e501d40e8a54418881b229097c9c6c00de487100fc10ee2e18d1a70591808445,
    0x27a18441f69ae0864a630a59c631fa91e0353843048784c855fcae6e91c364d01b19d4b97ab10c6235086ddcf9]
  V := [
    0x1bac554d0601b188cf10b75940a58288a2055018c9c1f4c1e0385507bacf8f2679b520e5,
    0x5227dc90032a8930312a37576312b0752af20d2d586cd45ad16c844f00d388080a6d12c644385e0e338940a845]
  inv := [(13, [0x3ebe8d0e529b407cbb14a982891])]

set_option maxRecDepth 100000 in
theorem n17_c13_271_ok : n17_chk n17_c13_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 277)`. -/
def n17_c13_277 : N17Cert where
  r := 13
  l := 277
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 1984678029
  G := [0x4ae022b008ae01]
  M := [0x228575e9657858]
  U := [
    0x1baa45246504142af55fa60b28b5d9d616e14a44c6c3140a918ee54d20c68c747ac9b05d879a41e82]
  V := [
    0xa1b070016f814d30f0681da687699a0eae3180984ed04d284d61f3dae56e1c549f0c442373515e22]
  inv := [(13, [0xfc08820421896])]

set_option maxRecDepth 100000 in
theorem n17_c13_277_ok : n17_chk n17_c13_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 281)`. -/
def n17_c13_281 : N17Cert where
  r := 13
  l := 281
  f := 4
  K := 60
  k := 9
  s := 38
  mu := 978213192
  G := [0x1439a50e01]
  M := [0x8c21d2269]
  U := [0x6b39cdb071a1646464223b5a65d6cbd54a14758d42e196f270a209]
  V := [0x579956a527aa20a83a4c03974af88104d8d7853d596a985238430b]
  inv := [(13, [0x3c05a04a0])]

set_option maxRecDepth 100000 in
theorem n17_c13_281_ok : n17_chk n17_c13_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 283)`. -/
def n17_c13_283 : N17Cert where
  r := 13
  l := 283
  f := 6
  K := 62
  k := 9
  s := 39
  mu := 1942600050
  G := [0x46602190086601]
  M := [0x23433738d5cc34]
  U := [
    0x1a83820bb5808cd03f1042222a6222d42a762686cdc7d5315ccb0677b5c5e748b3edfce660a000257]
  V := [
    0x1308c586b12292128976b911aa34192000c568b1c964a21128466f8984de6ec42344eed42aa8e089c]
  inv := [(13, [0xf00e7f07218a2])]

set_option maxRecDepth 100000 in
theorem n17_c13_283_ok : n17_chk n17_c13_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 293)`. -/
def n17_c13_293 : N17Cert where
  r := 13
  l := 293
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 7505198825
  G := [0x1008040201008040201008040201]
  M := [0x920040000000000000000000000]
  U := [
    0x853d11258919609027828a9f00c3705852f138c7c56eb8436c72b50a2486c79228911495,
    0x52b189695509a09e4966be9166c63bd15f1c5024d3c88629c534491a3d08b1f748e870f212158c09672bb9ce7b]
  V := [
    0x32b7992b46b9b46829044618efc70050eef7402482c211dc6c048f4a8fd304b4e1d56215,
    0x1fa72086955b10f8e67285e1f041148560104b8cd3c412e90494202f3194b1b391ad90a5612e83ea4132c914fb]
  inv := [(13, [0x169690eb470c382c433827594f7])]

set_option maxRecDepth 100000 in
theorem n17_c13_293_ok : n17_chk n17_c13_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 307)`. -/
def n17_c13_307 : N17Cert where
  r := 13
  l := 307
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1790735551
  G := [0x10620c1801]
  M := [0x990324c83]
  U := [0x590d149e48c10d65f3e388f47132bc25d15501715a2715088f272]
  V := [0x840e1fa828d9b19e345b99e0f272d49a54b797b4a4c2d58aa5b0b9]
  inv := [(13, [0x6d951bc57])]

set_option maxRecDepth 100000 in
theorem n17_c13_307_ok : n17_chk n17_c13_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 311)`. -/
def n17_c13_311 : N17Cert where
  r := 13
  l := 311
  f := 2
  K := 58
  k := 9
  s := 37
  mu := 441925896
  G := [0x42601]
  M := [0x26c13]
  U := [0x278b466f5373fa5c5d168f5908a]
  V := [0x1fade5a6774220cb302e141a40c]
  inv := [(13, [0x94ec])]

set_option maxRecDepth 100000 in
theorem n17_c13_311_ok : n17_chk n17_c13_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 313)`. -/
def n17_c13_313 : N17Cert where
  r := 13
  l := 313
  f := 1
  K := 54
  k := 9
  s := 35
  mu := 109775522
  G := [0x213]
  M := [0x138]
  U := [0x8cf1333b1061d]
  V := [0x1f9141da78e0d2]
  inv := [(13, [0x10a])]

set_option maxRecDepth 100000 in
theorem n17_c13_313_ok : n17_chk n17_c13_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 317)`. -/
def n17_c13_317 : N17Cert where
  r := 13
  l := 317
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1734245470
  G := [0x10cc683201]
  M := [0x9e066471a]
  U := [0x21d06a135699dac49973bde40b239ed4ec042834a6de752dc4e38]
  V := [0x1b0a668ee2fb66310e150a4c86d079f0ca3d299a1eed17b4741317]
  inv := [(13, [0x82a057637])]

set_option maxRecDepth 100000 in
theorem n17_c13_317_ok : n17_chk n17_c13_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 331)`. -/
def n17_c13_331 : N17Cert where
  r := 13
  l := 331
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 13287149581
  G := [0x1008040201008040201008040201]
  M := [0xa50040000000000000000000000]
  U := [
    0x5c9886f0b964ee94825cb1c1a48670507aab371e510882129d44415a35dd29865bac5251,
    0x95d083cefa042830f946248967e7181e56c82a2dc09484f139c20e2db9c0ee22513d365b21934f81c33c562d17]
  V := [
    0x2a1e9dee13e225605643311729b48c809a6e55139a70e552091ebd0c074d9114cb15467e,
    0x2e455dd3208bde831d43a04f3380c499e80e6f8f11e4f81bfa91028732100f1652cd72e40e8e46ac2821a9a802]
  inv := [(13, [0x8c395647f2606662fe65a60ca32])]

set_option maxRecDepth 100000 in
theorem n17_c13_331_ok : n17_chk n17_c13_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 337)`. -/
def n17_c13_337 : N17Cert where
  r := 13
  l := 337
  f := 2
  K := 58
  k := 9
  s := 37
  mu := 407830723
  G := [0x48201]
  M := [0x2a041]
  U := [0xa23c194b56ca70bad38fc3d8a39]
  V := [0x522d4a1485a39c26d83586c0c37]
  inv := [(13, [0x156a5])]

set_option maxRecDepth 100000 in
theorem n17_c13_337_ok : n17_chk n17_c13_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 347)`. -/
def n17_c13_347 : N17Cert where
  r := 13
  l := 347
  f := 3
  K := 60
  k := 9
  s := 38
  mu := 792155352
  G := [0xb608d5a]
  M := [0x569b103]
  U := [0x1ea6d3c3a9ce4a208f0c3410d50a662226c827007]
  V := [0x9d05014d0935344ad0fabe354f5b8a937230af15]
  inv := [(13, [0x40040ff])]

set_option maxRecDepth 100000 in
theorem n17_c13_347_ok : n17_chk n17_c13_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 349)`. -/
def n17_c13_349 : N17Cert where
  r := 13
  l := 349
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 12601852468
  G := [0x1008040201008040201008040201]
  M := [0xae0040000000000000000000000]
  U := [
    0x96564fea5a413d687127944847c6a869bcf3240b5a2eb3d128075829a80922e97a7506ac,
    0xa29b538a65f860d35a43c1132617b366682960bfea69c3a492a43c8426542724f835f6721a03a03560cccc26fb]
  V := [
    0x732f80d1d344445f09842401a8f1b8e06d5b8f188c9106f2daacc4682f1eeab821c212a4,
    0x3cb3c99412a2d5bf2f811cce10454d58bcd125bd06acd4e06c90c51028893054a1e4c05a9701e90e08acfe5703]
  inv := [(13, [0x50d090d2735c30a0f11ab5834bb])]

set_option maxRecDepth 100000 in
theorem n17_c13_349_ok : n17_chk n17_c13_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 353)`. -/
def n17_c13_353 : N17Cert where
  r := 13
  l := 353
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 12459055273
  G := [0x1008040201008040201008040201]
  M := [0xb00040000000000000000000000]
  U := [
    0x1d3f0bc589a9d034a47a248b6959f9484607921eccab53480db0908099d1eae348feb087,
    0x72d2de6f21eb14ec49a73f5fe4e9accdeeb185501ee12a0ab6ac685385e7290a9561307f4e4d874211f34a2492]
  V := [
    0x114a470d68f3360a543b2be3098acd16a2d90c99089586d57c0a028927293487c1124d01,
    0x91148d0035d96a1c7910bc9e4ed02d7e0265102a4628c9e20201585bc9cbe4da6cfe6c9760c08dac5a047dd922]
  inv := [(13, [0x5f06db2367a1461e6c9521e8aa2])]

set_option maxRecDepth 100000 in
theorem n17_c13_353_ok : n17_chk n17_c13_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 359)`. -/
def n17_c13_359 : N17Cert where
  r := 13
  l := 359
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1531353243
  G := [0x1232888c01]
  M := [0xb311a40a2]
  U := [0x7c4ee791002d669c715648286285fc5816fd34b163b5b24d71fadb]
  V := [0x305445748ab1b9b2656aa21e25679d79c62a39a56a0964d17894fc]
  inv := [(13, [0x75aad767b])]

set_option maxRecDepth 100000 in
theorem n17_c13_359_ok : n17_chk n17_c13_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 367)`. -/
def n17_c13_367 : N17Cert where
  r := 13
  l := 367
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1497972245
  G := [0xa318b6e]
  M := [0x5b91830]
  U := [0x29ce49635630d1a14f4423d7241197081c56d0cc3]
  V := [0x1296e4741e920aa251db20bacb3daea15d18cfd50]
  inv := [(13, [0x3429ecf])]

set_option maxRecDepth 100000 in
theorem n17_c13_367_ok : n17_chk n17_c13_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 373)`. -/
def n17_c13_373 : N17Cert where
  r := 13
  l := 373
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1473876177
  G := [0x8b09b74]
  M := [0x5d05806]
  U := [0x1aea325cd6e2fe72989665b0fa35ba226f3ecded2]
  V := [0x62e8709a266d17450da8cf624c0f456aa1816c23]
  inv := [(13, [0x541914f])]

set_option maxRecDepth 100000 in
theorem n17_c13_373_ok : n17_chk n17_c13_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 379)`. -/
def n17_c13_379 : N17Cert where
  r := 13
  l := 379
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 11604344357
  G := [0x1008040201008040201008040201]
  M := [0xbd0040000000000000000000000]
  U := [
    0x1437e795ab2511907b9b2a25a756401e9a292fca82d534f3f89acc4eb0e112b130505a6e,
    0x39b61914b210caa64102509a922731e68b041fb5435113d8ca460c1ba19b61c39a968e433780816d1aebc95726]
  V := [
    0x784416026ae32cfe6f55150af60abc588c17b42c912966f545bae9b892daf167b324cb51,
    0xaac1bc15834fedf4a7f852a918804ec500527b31050f31595fcd82127e37158c1eec00b6da7d2377b501ea085]
  inv := [(13, [0x66075d23a8315e4674a0246baae])]

set_option maxRecDepth 100000 in
theorem n17_c13_379_ok : n17_chk n17_c13_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 383)`. -/
def n17_c13_383 : N17Cert where
  r := 13
  l := 383
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 22966300320
  G := [0x1008040201008040201008040201]
  M := [0xbf0040000000000000000000000]
  U := [
    0x762d4dab85aa722a3d92152b006293aa525a34cd1fd02a289c36efbf14d446aa3316ab2f,
    0x5f26daf722f37562edaf9c5c60dbd3218e4d8b861fab5259f634340c4dade33380164cab98179af755388c9120]
  V := [
    0x559055675ab506fced18a6d3d22643cc06394c8e8d4e94b57da43c9507ddc8399bb6df39,
    0x8524a50786f2ea976479cfabf4319b45e2229e5e4da455b9ca9870475364c0b473c9352c3e806f00e1c4bde631]
  inv := [(13, [0xa24259c932c076c32675ac0ea3a])]

set_option maxRecDepth 100000 in
theorem n17_c13_383_ok : n17_chk n17_c13_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 389)`. -/
def n17_c13_389 : N17Cert where
  r := 13
  l := 389
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 706627011
  G := [0x46c01]
  M := [0x30836]
  U := [0x4dd55c419659d48404b2b49c6c]
  V := [0xb5a466970289466507a3b11f2ca]
  inv := [(13, [0x20283])]

set_option maxRecDepth 100000 in
theorem n17_c13_389_ok : n17_chk n17_c13_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 397)`. -/
def n17_c13_397 : N17Cert where
  r := 13
  l := 397
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 22156405598
  G := [0x1008040201008040201008040201]
  M := [0xc60040000000000000000000000]
  U := [
    0x8fc5ca52060a2ad6a1bba41d62904a322f5e569a830fab2950e57b8a60425726e1f69cf2,
    0xa2804340b981054d054b819f08d7336266a114144f013812ed6c5c53e30ba0298058c4a04ab2abb26ba5365e64]
  V := [
    0x532e83f5926b421f543398a00661eadd9ee047d58722527c3264d879390a8eb1fcb0644c,
    0x9d5c2ba66054ba2b7c6e2983d0217cc0258a592ff00db5d92a78ca4fb9a34a515d8872925aa3ed8c69098df6b5]
  inv := [(13, [0x1e9e96ef498db83c5b4c356254f])]

set_option maxRecDepth 100000 in
theorem n17_c13_397_ok : n17_chk n17_c13_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 401)`. -/
def n17_c13_401 : N17Cert where
  r := 13
  l := 401
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 21935394071
  G := [0x1008040201008040201008040201]
  M := [0xc80040000000000000000000000]
  U := [
    0x2b8dca86e638ea5549c81ed63361ed9a98be315dee7077f9009a5f27279208da6cac1015,
    0x5260642b656c74447e61962d31c3158de86266a942a79c80cd684758348228a100d62e18668b2ad427d3e66893]
  V := [
    0xa20c4851e3919d5821c3a8e0d5b4e4e631358c9ddad1e06811412fbeb78465013dc1cc1e,
    0xa15a4ee31a2db6d25a81cf470fe3a0b256cc98606222085358a7655c5c50ca8423890a839608ae68d1bae0af8b]
  inv := [(13, [0x5cdc935533dcd0b9151ebd83cd7])]

set_option maxRecDepth 100000 in
theorem n17_c13_401_ok : n17_chk n17_c13_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 409)`. -/
def n17_c13_409 : N17Cert where
  r := 13
  l := 409
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 21506339908
  G := [0x1008040201008040201008040201]
  M := [0xcc0040000000000000000000000]
  U := [
    0x15870647c42a02e2bf46a95709a380a730e722de82ce575dd9f03d0b61932f9b7a10a210,
    0xb2b6e9b907fb2d131d8a2c0aa6f2b592f071bf2172332c81c2b527aa1f88af395e5f013f735d9592c875ca066e]
  V := [
    0x324e0b8a85a225dc4938c367a3d775242c9f63e05d8749f8aa1e5b66d70f878c09a03b7b,
    0x1aab9112c738917500b811cdc8923bbaac71bfc6474cda70f28f24c721c541d9e2959193713022525bf8e55af7]
  inv := [(13, [0xad46db89d2f07ef33a7daf0fa3e])]

set_option maxRecDepth 100000 in
theorem n17_c13_409_ok : n17_chk n17_c13_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 419)`. -/
def n17_c13_419 : N17Cert where
  r := 13
  l := 419
  f := 3
  K := 62
  k := 9
  s := 39
  mu := 1312066382
  G := [0xaedbda2]
  M := [0x689761e]
  U := [0x1d2f3a3386391afa41bf1e3a56920432b07a80f7]
  V := [0x237139205dc6d39aa65d2562a9fa52cfb03d4a805]
  inv := [(13, [0xaac429])]

set_option maxRecDepth 100000 in
theorem n17_c13_419_ok : n17_chk n17_c13_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 421)`. -/
def n17_c13_421 : N17Cert where
  r := 13
  l := 421
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2611666575
  G := [0x12f504bc01]
  M := [0xd217a8d41]
  U := [0x243583ec4cbd54eb7391b8c6d258392a8b9eb1352b87912cc1ad66]
  V := [0x83c628b5d0be017d76b4688df9ebf6588cd26c952a4c011b7970c7]
  inv := [(13, [0x48cbceb13])]

set_option maxRecDepth 100000 in
theorem n17_c13_421_ok : n17_chk n17_c13_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 431)`. -/
def n17_c13_431 : N17Cert where
  r := 13
  l := 431
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 20408568498
  G := [0x1008040201008040201008040201]
  M := [0xd70040000000000000000000000]
  U := [
    0x658dd70da10a1a287b0030f6c4be3e2acf12a8ddc28c1b052315f16c748683ced307e6d,
    0xa1c45a4ee57be336c697636cd7585de1d33616450b46e61d7665106b001230dcb0b000e0c8d10428f2a9e9f278]
  V := [
    0xcca0d637db861b569e9b80ad8351c23ae041913d522fb0a3cb3133524f5ea313036e94e3,
    0x489008e0ab7458a12ab835dcb6a413559c342908af73d4e9d0649721b797a8550a8a1a28b5dd9f6202b224a39f]
  inv := [(13, [0x7408612429518e9684b62971ac6])]

set_option maxRecDepth 100000 in
theorem n17_c13_431_ok : n17_chk n17_c13_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 433)`. -/
def n17_c13_433 : N17Cert where
  r := 13
  l := 433
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5078575648
  G := [0x530024b8093001]
  M := [0x360988c26a2e99]
  U := [
    0x242029a8bc38cd6edfb1692841d1a2e7117a40b05b9155a49d8ed552cd23c1bb9e35b803328468f37]
  V := [
    0x1e81981a65bb0c896f1817044018dd4ea10b7ebe704d5a0d4e9aa93c4db1a38075c2f437bba20ad00]
  inv := [(13, [0x1920ace0534ce7])]

set_option maxRecDepth 100000 in
theorem n17_c13_433_ok : n17_chk n17_c13_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 439)`. -/
def n17_c13_439 : N17Cert where
  r := 13
  l := 439
  f := 6
  K := 66
  k := 9
  s := 41
  mu := 5009164592
  G := [0x4ca0232008ca01]
  M := [0x36c65a899ea066]
  U := [
    0xba998dcbab0519f4a68d8cd97a125899899e8538dd6ae89b3b073d130f536e42f8a8a2311b2bcc7a3]
  V := [
    0x352b9af0e539112c5f3e384f6b47fd14e2377a2cf41af641df40bfc8e873057d1e383f44d614d760c]
  inv := [(13, [0xf96452c44a53a])]

set_option maxRecDepth 100000 in
theorem n17_c13_439_ok : n17_chk n17_c13_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 443)`. -/
def n17_c13_443 : N17Cert where
  r := 13
  l := 443
  f := 1
  K := 58
  k := 9
  s := 37
  mu := 310245945
  G := [0x23c]
  M := [0x1ba]
  U := [0x21a58a784aacad]
  V := [0x35374acb129e71]
  inv := [(13, [0x131])]

set_option maxRecDepth 100000 in
theorem n17_c13_443_ok : n17_chk n17_c13_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 449)`. -/
def n17_c13_449 : N17Cert where
  r := 13
  l := 449
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 19590407622
  G := [0x1008040201008040201008040201]
  M := [0xe00040000000000000000000000]
  U := [
    0xc7c8056ccbc0ec388d7ed3346c963060e0d379ecadf4dbbb91c864a9952bb0164654605e,
    0x731ee4a7559cf07e58b88b408324b8d6557001e2f3e3bc467ae37b7da14cd5758e713e1ddec1cdb704a4270867]
  V := [
    0x856ecbd1c691556728d36685adba8b02d0b1b7dcd8029336db460f6d3e0d11e95ac54b61,
    0x7e97613a782ed920b522d8c2e8e3d8472e6d6a8e4f734cb910dcc07711b62ee81c6ab36c50c50224ba28867b27]
  inv := [(13, [0x22a299f14ace784467563c66d7b])]

set_option maxRecDepth 100000 in
theorem n17_c13_449_ok : n17_chk n17_c13_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 457)`. -/
def n17_c13_457 : N17Cert where
  r := 13
  l := 457
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 19247468320
  G := [0x1008040201008040201008040201]
  M := [0xe40040000000000000000000000]
  U := [
    0xcb30e9907d3f100e896c01adf5f2ee7c8f84c5e621919e16903ced00a0734d8326c963a6,
    0x46d5f185411159e2c1c8625dada6cab4fe4945be4d8569e84edcc31a8f0a6019691e4a9da521108723565182c1]
  V := [
    0xa6a4bd706b6d4bf87c65ca9abbe2f078f9466a3dd41f258a01b35200f576c2b7c66e65a,
    0xcf3f0a06e3ca573b7ea1f1372f63c6cc934fd341860c5b34f755240151f567d7fd41d2ec16662d87c3b1e80287]
  inv := [(13, [0x7b08e32469e1a6be8cc12bf4ad2])]

set_option maxRecDepth 100000 in
theorem n17_c13_457_ok : n17_chk n17_c13_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 461)`. -/
def n17_c13_461 : N17Cert where
  r := 13
  l := 461
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 19080462088
  G := [0x1008040201008040201008040201]
  M := [0xe60040000000000000000000000]
  U := [
    0xba625831b17b2da66d15302db963da38cb87c7b7ad1597c22954fa61c048dad11c68082f,
    0x30d3a123894de4d112280d6142593b0d728185999f24d413fc5e5843a990b8a42011b6f40a0bc15105830e126e]
  V := [
    0x1eb7b8afe4f9ce3f707e088065404b24faa4804f981c0a9276f2479082d584d836bc8e37,
    0x80498013e9102b70eaaa8d547a528666c717668807385c0949ddb54aed2f0cf6aac5d0b661e4320fc03e7aacba]
  inv := [(13, [0xc34fdf0b13508f53628db511a46])]

set_option maxRecDepth 100000 in
theorem n17_c13_461_ok : n17_chk n17_c13_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 463)`. -/
def n17_c13_463 : N17Cert where
  r := 13
  l := 463
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2374755136
  G := [0x16083d8201]
  M := [0xe73061a0f]
  U := [0x20b040167beb58e39a2d4f58b092aa9a70afa536e15b945d74413c]
  V := [0x70bf6fe17573831091985f05cb3bddad6accc1888f5437d5c16835]
  inv := [(13, [0xccab64235])]

set_option maxRecDepth 100000 in
theorem n17_c13_463_ok : n17_chk n17_c13_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 467)`. -/
def n17_c13_467 : N17Cert where
  r := 13
  l := 467
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1177207311
  G := [0x43801]
  M := [0x3a41c]
  U := [0xa9582ec0629285c75a37bd436eb]
  V := [0xf298d2ee1de993aac71c48a608]
  inv := [(13, [0x2cc6c])]

set_option maxRecDepth 100000 in
theorem n17_c13_467_ok : n17_chk n17_c13_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 479)`. -/
def n17_c13_479 : N17Cert where
  r := 13
  l := 479
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 18363450986
  G := [0x1008040201008040201008040201]
  M := [0xef0040000000000000000000000]
  U := [
    0x9c936cb5feacba43bfeea707c238f74af2ad6aa2f2c90160a98e79406ba4f34312315d31,
    0xad5129b5d878b6c50fb49f48ad42fde44c0d5a27d649edad66f0d7a1a68776ce089e81615776e0686bb2ea6305]
  V := [
    0xdc2ee80141629e5459901bd1731550a229b862f48b89fe4de75ef7b5d5d87cd3b5e68628,
    0xe3bd626bf893f23b2f40629b2ae3d646f1814662cb3bdb01691a2106480f6fee546d5a488c882d9deda1733611]
  inv := [(13, [0x6eee9719549dc0dd4b24c984901])]

set_option maxRecDepth 100000 in
theorem n17_c13_479_ok : n17_chk n17_c13_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 487)`. -/
def n17_c13_487 : N17Cert where
  r := 13
  l := 487
  f := 12
  K := 72
  k := 9
  s := 44
  mu := 36123585307
  G := [0x1008040201008040201008040201]
  M := [0xf30040000000000000000000000]
  U := [
    0x17578d38f814b910463c5cc0760d92abaf81c687224bcaff8990022aaab2c92f034de84c,
    0x1771ca54de9953b15f8ff84f3031c584fafadbafb2773545e164ee1fb921657bf9f424c07abb88cd60090b522b]
  V := [
    0x6e6e05e105a32ad65af238af01eef4bdc9d886b64e27feab0c13859e10584d6460ea8c77,
    0x215d77de6ea1b0154256a06e6bacfe01a36497d2292fd7742397c668deb2992cbf3180b6e906467ceb74905b3c]
  inv := [(13, [0xce5460cbb38097837695b812a4a])]

set_option maxRecDepth 100000 in
theorem n17_c13_487_ok : n17_chk n17_c13_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 491)`. -/
def n17_c13_491 : N17Cert where
  r := 13
  l := 491
  f := 6
  K := 68
  k := 9
  s := 42
  mu := 8957324870
  G := [0x48602210088601]
  M := [0x3d443d39174c44]
  U := [
    0x685a3a6460bdfebbc70f97f61971d20c3e5a013dc1f2fcf2cb2f17292b2e97576ea613c431a3d6652]
  V := [
    0x1d834164b9afd37717537e13c4520080ca4e8f21d3cd534cb84f51d242772a541a132e8751ff9e4c]
  inv := [(13, [0x27bbb2fe2c5ead])]

set_option maxRecDepth 100000 in
theorem n17_c13_491_ok : n17_chk n17_c13_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 499)`. -/
def n17_c13_499 : N17Cert where
  r := 13
  l := 499
  f := 4
  K := 66
  k := 9
  s := 41
  mu := 4406860232
  G := [0x133504cc01]
  M := [0xf919b1941]
  U := [0xa938fa1894a59ea3cc830599d39b7e94e80740f46b84a83306cf6c]
  V := [0x851ee1681762e51475089ae82407ea7b268abc16a36a25c0fb0acb]
  inv := [(13, [0x623921d2e])]

set_option maxRecDepth 100000 in
theorem n17_c13_499_ok : n17_chk n17_c13_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 503)`. -/
def n17_c13_503 : N17Cert where
  r := 13
  l := 503
  f := 3
  K := 64
  k := 9
  s := 40
  mu := 2185907809
  G := [0x968e1f6]
  M := [0x7d8b43c]
  U := [0xf74d523d044053558de856caca2183bf055811d4]
  V := [0x12ce03d0c4176b392779390daa35348f23543d98a]
  inv := [(13, [0x5e01977])]

set_option maxRecDepth 100000 in
theorem n17_c13_503_ok : n17_chk n17_c13_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 509)`. -/
def n17_c13_509 : N17Cert where
  r := 13
  l := 509
  f := 12
  K := 72
  k := 9
  s := 44
  mu := 34562251561
  G := [0x1008040201008040201008040201]
  M := [0xfe0040000000000000000000000]
  U := [
    0xd88078fcddb100816de271c700fb9fcdedac89c496ee951256d2279cb48acb20aa0358a,
    0x50846445be8d89154a7435b7f4be20e22e58186b24141fa6a784b2b0420b37ba0a7394001c33082137091ca446]
  V := [
    0xa7337d84f437d1852e3f215b453bcfa307d3ca26c95b0046deb316e92e9886c56dbd070c,
    0xdca8116e6238085e5edcd387f731ea28f6041c10e2236570aee3aeca246475215addd048a6c549dd0e3a4dfad4]
  inv := [(13, [0x8909e724eb01d70e9cd730faaea])]

set_option maxRecDepth 100000 in
theorem n17_c13_509_ok : n17_chk n17_c13_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 521)`. -/
def n17_c13_521 : N17Cert where
  r := 13
  l := 521
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 1055193501
  G := [0x462]
  M := [0x208]
  U := [0x7e00e35c5056c22]
  V := [0x535ee6c48b59415]
  inv := [(13, [0x1a5])]

set_option maxRecDepth 100000 in
theorem n17_c13_521_ok : n17_chk n17_c13_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 523)`. -/
def n17_c13_523 : N17Cert where
  r := 13
  l := 523
  f := 3
  K := 64
  k := 10
  s := 41
  mu := 4204633376
  G := [0x46d44e0a]
  M := [0x20a1b5a7]
  U := [0x341c01d89476d87171013614a62c370a51a80436035b9]
  V := [0x2cd5950df43d52011d3b4c95150c1c7b8a03d41f58cc7]
  inv := [(13, [0xde5a8dd])]

set_option maxRecDepth 100000 in
theorem n17_c13_523_ok : n17_chk n17_c13_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 541)`. -/
def n17_c13_541 : N17Cert where
  r := 13
  l := 541
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 8129475991
  G := [0x11b59a1b401]
  M := [0x8706d6bd9a]
  U := [0x8652a358b15b4e876173314ea2f9600a0887f5c274532281095b4897ac8f]
  V := [0x3f50c7ce17349485f567369bd6c424721cb24c746ad7f6a42f599de614c2]
  inv := [(13, [0x4d81182ce6])]

set_option maxRecDepth 100000 in
theorem n17_c13_541_ok : n17_chk n17_c13_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 547)`. -/
def n17_c13_547 : N17Cert where
  r := 13
  l := 547
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 1005038051
  G := [0x41c]
  M := [0x222]
  U := [0x599ea7613a534bb]
  V := [0x3144c8616b34078]
  inv := [(13, [0x84])]

set_option maxRecDepth 100000 in
theorem n17_c13_547_ok : n17_chk n17_c13_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 557)`. -/
def n17_c13_557 : N17Cert where
  r := 13
  l := 557
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 63167633912
  G := [0x1004010040100401004010040100401]
  M := [0x8b0010000000000000000000000000]
  U := [
    0x218b1ddfd6e1f0889d4325852c8de1d111709393647a43500494c66a5d1791d11d101358217a88e5442e8602c,
    0x830c655c8546dc27ec1f14d4d305a65850530e0d00cd2669ab5c80b4f07e0e2216a01470d39309c727a065be15]
  V := [
    0x2010220e007411c531601f5eb040cc5606b669f360dfd2bc39605275bce583c47124fe0cd65611ba679358a469,
    0x779ea789d4381a74086889965294dc45dbd840f24d0084f5f7639a758d7724e261f62b775ff87c6c680bb334d1]
  inv := [(13, [0x40602359d72adac20181155560a92b])]

set_option maxRecDepth 100000 in
theorem n17_c13_557_ok : n17_chk n17_c13_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 563)`. -/
def n17_c13_563 : N17Cert where
  r := 13
  l := 563
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15623611052
  G := [0x1438024340243801]
  M := [0x8c90e4911048d0f]
  U := [
    0x750c97dde80e938502224451b475c3440ef4a1de395c116596170c56ec345e5b201a281bd2e8942e0295d6e9a7]
  V := [
    0x138c085a0d4804b348e8188d352ccd7d50c5244534e23094123b09b014a83d9d7834d8750a84e9b31a9644d4f7]
  inv := [(13, [0x1a53180c2f405c9])]

set_option maxRecDepth 100000 in
theorem n17_c13_563_ok : n17_chk n17_c13_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 569)`. -/
def n17_c13_569 : N17Cert where
  r := 13
  l := 569
  f := 6
  K := 68
  k := 10
  s := 43
  mu := 15458862957
  G := [0x137c023780237c01]
  M := [0x8e0df564e1560e0]
  U := [
    0x8d579204a8108830a2386d8604a04255c190dc792682f89cbc698ff895a11ba1f48c892c4f34908d8214d1ae07]
  V := [
    0x6b8c80ecb51e5d2040ff35571891146cd741be0a8b5a7529b47cdf4114bc6c1aa6389044c1e1de0d550c08791b]
  inv := [(13, [0x645eb26d9d134a7])]

set_option maxRecDepth 100000 in
theorem n17_c13_569_ok : n17_chk n17_c13_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 571)`. -/
def n17_c13_571 : N17Cert where
  r := 13
  l := 571
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3851179082
  G := [0x113001]
  M := [0x8e84c]
  U := [0x6b48f6e0910fdda8d831594ec45151]
  V := [0x2c1626a8eb404582c08f6f5a1224bd]
  inv := [(13, [0x2dd83])]

set_option maxRecDepth 100000 in
theorem n17_c13_571_ok : n17_chk n17_c13_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 577)`. -/
def n17_c13_577 : N17Cert where
  r := 13
  l := 577
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7622264318
  G := [0x13781037801]
  M := [0x900de58810]
  U := [0x60981139af6f1901f97b3d95c7490e8aa148ddf1795507151b498840dd02]
  V := [0x42177438f46849d5a12a788ef54e03128ca782066d4662708809586140bb]
  inv := [(13, [0x4793443122])]

set_option maxRecDepth 100000 in
theorem n17_c13_577_ok : n17_chk n17_c13_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 587)`. -/
def n17_c13_587 : N17Cert where
  r := 13
  l := 587
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 59939305092
  G := [0x1004010040100401004010040100401]
  M := [0x928010000000000000000000000000]
  U := [
    0x6052e01d4a3a8554ada4415d96a5a6309ab280430003c855c77f5ca3345868117411960446b47d7a1d0d0004e4,
    0x2044e27e00351071b966290f8304e31783c22d9565dad2ec11756257c8de695fa2d422745485a59d1bd7c65a2c]
  V := [
    0x554c3138408e08a3991a68c190c4045aa26161b32451f67df02a61960dd1591bd864817f8b5888e576405861a9,
    0x8d016061c47ce0c3005a8d8cd6d51f790cb241b489dfb4c82f37e3971245514567559e48d273f48c0084c23148]
  inv := [(13, [0x4f02d5a45a6588770cb47c0e18750e])]

set_option maxRecDepth 100000 in
theorem n17_c13_587_ok : n17_chk n17_c13_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 593)`. -/
def n17_c13_593 : N17Cert where
  r := 13
  l := 593
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7416604572
  G := [0x10f8df0f801]
  M := [0x9403e848df]
  U := [0x238ba49d845e54947173191f091e1462da84b0877c42a2c133538a2844f6]
  V := [0x125828d8a870cfc77d7a5616e265020cd3e4ec614f5c9175528a9870460b]
  inv := [(13, [0x300ec59190])]

set_option maxRecDepth 100000 in
theorem n17_c13_593_ok : n17_chk n17_c13_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 599)`. -/
def n17_c13_599 : N17Cert where
  r := 13
  l := 599
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 917789339
  G := [0x43f]
  M := [0x256]
  U := [0x761175fcee87c58]
  V := [0x719378e61038171]
  inv := [(13, [0x16d])]

set_option maxRecDepth 100000 in
theorem n17_c13_599_ok : n17_chk n17_c13_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 601)`. -/
def n17_c13_601 : N17Cert where
  r := 13
  l := 601
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 7317881051
  G := [0x45009658]
  M := [0x258140f8]
  U := [0x3e63e6f4d6538f1126051f5544d6268ecad3b191730ab]
  V := [0x8d96819482314e72de1d84814205a60063b805e73f44f]
  inv := [(13, [0x7122870])]

set_option maxRecDepth 100000 in
theorem n17_c13_601_ok : n17_chk n17_c13_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 607)`. -/
def n17_c13_607 : N17Cert where
  r := 13
  l := 607
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 7245546147
  G := [0x45457a5e]
  M := [0x25e15242]
  U := [0x3adf306e0948cc50ec2a4653a4ce1e41d9b79a0f891c3]
  V := [0x23c495c2207d41f784045ad7f3c5fd0dd9b8a9c51c823]
  inv := [(13, [0xc8010c7])]

set_option maxRecDepth 100000 in
theorem n17_c13_607_ok : n17_chk n17_c13_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 613)`. -/
def n17_c13_613 : N17Cert where
  r := 13
  l := 613
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 114794036179
  G := [0x1004010040100401004010040100401]
  M := [0x990010000000000000000000000000]
  U := [
    0x6cc16e1713d8af4602c57d7b678d06396908842040268d4672c9e6528bb5eca091c9c765226255a429f936535,
    0x3642724214075ae19dc105d5c639ee1a0493a1887f8ad56a0d89a4411dd00893a3ea4907d99204a00b22f31023]
  V := [
    0x8093f1ea1a5f43e0b9507d80a2b48e170f94a9341a1430c5b411836770db8b418361e820d3516da289ddc52917,
    0x4d19177ca7699aa3c1c1291f950dc525c217c8325f142880393663d060681042e43c1d79dd60c62404018340ad]
  inv := [(13, [0x5282f5e45e6a08d75cbc818eb8d51a])]

set_option maxRecDepth 100000 in
theorem n17_c13_613_ok : n17_chk n17_c13_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 617)`. -/
def n17_c13_617 : N17Cert where
  r := 13
  l := 617
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 114049828489
  G := [0x1004010040100401004010040100401]
  M := [0x9a0010000000000000000000000000]
  U := [
    0x2f89c1121b55e04429be6d040625203a129360cc5cc95329f5498d871de832c9b2408a91c5f8885899c5f0d82f,
    0x8c8fd259b619dbf134891f8a061d2f7e4bd7ad3f15c4f3b10369a2f649b7331a7304b507404581217f5f78bdca]
  V := [
    0x221d160a10b437029d90a2260e6406966349d308d94f94d866e95825d3998c9b9623a731b8932546c9b3711d4,
    0x440b91d88b461f30754510df8248d82508b4d468698b472cda218319999b97575991d61c87b2562a29c310f51a]
  inv := [(13, [0x829ab530ed2382f8e5da5ed1c2f45e])]

set_option maxRecDepth 100000 in
theorem n17_c13_617_ok : n17_chk n17_c13_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 619)`. -/
def n17_c13_619 : N17Cert where
  r := 13
  l := 619
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 14210166434
  G := [0x141cc441c01]
  M := [0x9a90758cc4]
  U := [0x5cf31a8513b4b06803133237104b667da3628e89955f6580d5b5dc4454d]
  V := [0x985c94ec9612e236690222a50134b747611215405be0d355a3139934a13d]
  inv := [(13, [0x1c1db23dfa])]

set_option maxRecDepth 100000 in
theorem n17_c13_619_ok : n17_chk n17_c13_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 631)`. -/
def n17_c13_631 : N17Cert where
  r := 13
  l := 631
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 111519404403
  G := [0x1004010040100401004010040100401]
  M := [0x9d8010000000000000000000000000]
  U := [
    0x3c83a0c8aa344af314406c1ae601df4498a77a202516f769ce1c1e300514075ae6499770a0d890b72ddf887817,
    0x2f94b7c4505d1be375a0849d66edda2689e7cd202a53d5c4b81ad24629d86b5d79cca51dc9b910ad379d9840aa]
  V := [
    0x968732561e6bcc894127672425fcc75acbf32c3104d2853c9513a1f45c95520e32ec9c8053c1024e0d23058e59,
    0x9ba218c815971e63363e250c7784d651d5f1e0cd941d02610226a26481b28417f0251775a561b64466a597c146]
  inv := [(13, [0x184c248d84796460c0913c9536d215])]

set_option maxRecDepth 100000 in
theorem n17_c13_631_ok : n17_chk n17_c13_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 641)`. -/
def n17_c13_641 : N17Cert where
  r := 13
  l := 641
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 27444908026
  G := [0x14ac024a8024ac01]
  M := [0xa012b5552d5512c]
  U := [
    0x731710c9e7781fa09e639c88c620921f86413cef09978410523b20f4a98c3a0073d033431299da740d8893d0fe]
  V := [
    0x9ca7d3a6016c87d280e306e012ea288ed85731159680f6a0bc7a0828d03b5a90808dc55bdcf1909e6502a4e649]
  inv := [(13, [0x29c666d0cc869d9])]

set_option maxRecDepth 100000 in
theorem n17_c13_641_ok : n17_chk n17_c13_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 643)`. -/
def n17_c13_643 : N17Cert where
  r := 13
  l := 643
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 109438171350
  G := [0x1004010040100401004010040100401]
  M := [0xa08010000000000000000000000000]
  U := [
    0x721e93a9d78d09a9be721e96531dfe5925f274b96607e511a908e640f980465157a45a0a0c492ccf17063885b2,
    0xe52513a2f1e5b55ad954d156444655bc3c1f1333593d1b8500226d6d1025bc3114064542048d420615a4731ef]
  V := [
    0x389b1128af9c52a6559a810ef9998337486939e519d43785c94f9e6049118f9a084e6d0b9c2521f227d4646073,
    0x8e724623c279d61ad4370c791ee545d111080484a90c4324d70e272f5ea864ab4ece2998495fd306451a02512]
  inv := [(13, [0x881bd568f725031945ee62d2831462])]

set_option maxRecDepth 100000 in
theorem n17_c13_643_ok : n17_chk n17_c13_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 647)`. -/
def n17_c13_647 : N17Cert where
  r := 13
  l := 647
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 27190395741
  G := [0x1068020640206801]
  M := [0xa181a9b01c9ac1b]
  U := [
    0x3f5872f0a231e2a5cd3d83d63a01036289276a320645947d6f460259b22598c844595835a5b5121b7f6733653e]
  V := [
    0x860581ac476c5bb0617d278913200c3251f9fd4f9e52a6794c16c809f00f4a51e5fccd7ba179b06d4a0ba4bdd4]
  inv := [(13, [0x4c1bc654f132956])]

set_option maxRecDepth 100000 in
theorem n17_c13_647_ok : n17_chk n17_c13_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 653)`. -/
def n17_c13_653 : N17Cert where
  r := 13
  l := 653
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6735140140
  G := [0x58533a8c]
  M := [0x28c6157d]
  U := [0x7b92c2156f5642b4ad278f6802cc52145eca2014280fe]
  V := [0xa200f4e1b249e802a04a2fa18939c81c1d6164f04b4eb]
  inv := [(13, [0x1305bd2f])]

set_option maxRecDepth 100000 in
theorem n17_c13_653_ok : n17_chk n17_c13_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 659)`. -/
def n17_c13_659 : N17Cert where
  r := 13
  l := 659
  f := 3
  K := 66
  k := 10
  s := 42
  mu := 6673818682
  G := [0x4c23ba92]
  M := [0x292308a5]
  U := [0x8b0eb3ad117f93899c908722b2323f1e4772415c7cca3]
  V := [0x9bde08bd8d309a95e500889e6090f0851377ac138b91b]
  inv := [(13, [0x5a68059])]

set_option maxRecDepth 100000 in
theorem n17_c13_659_ok : n17_chk n17_c13_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 661)`. -/
def n17_c13_661 : N17Cert where
  r := 13
  l := 661
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 106458009346
  G := [0x1004010040100401004010040100401]
  M := [0xa50010000000000000000000000000]
  U := [
    0xe14d5c5dd669f0054f1500c3798b568e8712e8a21dc748e60726550407b559995fa581ce1298602835cf6708a,
    0x24c335ede8181a700259888ce76632508f39fa35971a502c440304b4f4c57d59c779ee025c7541908c0f164c92]
  V := [
    0xa44f47b13579de84a80f9bce169a067d4fb13a599ecce86a1d1c10b6d8af3089e53ceca50866149028c3468839,
    0x3159c715aa502429a28b1519d6750f83c1c9300fa2e4970cc69f8242086441456430b4a31308de5845a6550e7b]
  inv := [(13, [0x4c6623fa2f32dfc261c9195960c963])]

set_option maxRecDepth 100000 in
theorem n17_c13_661_ok : n17_chk n17_c13_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 673)`. -/
def n17_c13_673 : N17Cert where
  r := 13
  l := 673
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 26139949546
  G := [0x13600235c0236001]
  M := [0xa80d8720da71cd9]
  U := [
    0x888e65066b9ddfe23575046787967344d86940ed8489a948c8a74234e6112540a23024a54649946c08d997b4d8]
  V := [
    0x1423f92227534ad83c5c09e901b52c53cd1885db818293485326df3a3cda1ae738ec2a4a274a44f8a4e866d1b3]
  inv := [(13, [0x1957d91c5948e3b])]

set_option maxRecDepth 100000 in
theorem n17_c13_673_ok : n17_chk n17_c13_673 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 677)`. -/
def n17_c13_677 : N17Cert where
  r := 13
  l := 677
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1624093985
  G := [0x48b]
  M := [0x2a4]
  U := [0x830ac7dc080ea8b]
  V := [0x781b784c7b040af]
  inv := [(13, [0x161])]

set_option maxRecDepth 100000 in
theorem n17_c13_677_ok : n17_chk n17_c13_677 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 683)`. -/
def n17_c13_683 : N17Cert where
  r := 13
  l := 683
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 103028908021
  G := [0x1004010040100401004010040100401]
  M := [0xaa8010000000000000000000000000]
  U := [
    0x2c06d1618950465270b480a3f044729794b9c1bd85a4d061cba892d7b94eaa54316a0150d6b8fc1321d0418a3e,
    0x11cce37a6c9a85e399405364e5b626108b0a89cf3f1bc79cdb92e114ad99699e7844f89c2116304157624a4a22]
  V := [
    0x8e6931b8567f9df91aa161c39685511897e5d900599cd3a8d95c04f7a557610794d25f875572a90d38c341b5ea,
    0x88dd243d92528fd4213386e2a109f47456472e3c1fcdf4d21c24a78631418f81266cbb05164426079d52c9de36]
  inv := [(13, [0x1a4d24eda4836760d09d4196f76241])]

set_option maxRecDepth 100000 in
theorem n17_c13_683_ok : n17_chk n17_c13_683 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 691)`. -/
def n17_c13_691 : N17Cert where
  r := 13
  l := 691
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 101836098666
  G := [0x1004010040100401004010040100401]
  M := [0xac8010000000000000000000000000]
  U := [
    0x5324e9700b775c682044a6d67950c829cc139c9c6d0ea1ccde37999630356b19f180c4a28e34f9dd365f0381a7,
    0x71956971bd07d094a80b9661967457551a4720cda5c0fa98b36a56d78c0c124764a49202e691922672e065e46d]
  V := [
    0x26de767cf006c4f35e0e605927c1813f4379ba059f5ad936565ba75820632497d65c5a30df55a4794988905cc5,
    0xa50e9332267e43aa3e613b6900449a155b25a22a454718787291610480597fdb37ea8347476a22245c1f5848a6]
  inv := [(13, [0x5d0356a46a7789f84cd4921099f53e])]

set_option maxRecDepth 100000 in
theorem n17_c13_691_ok : n17_chk n17_c13_691 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 701)`. -/
def n17_c13_701 : N17Cert where
  r := 13
  l := 701
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3136980394
  G := [0x121801]
  M := [0xaf086]
  U := [0xae96592a0960049266084c84929d8f]
  V := [0xfa1ad09276a95a505551d356c8a]
  inv := [(13, [0x10e79])]

set_option maxRecDepth 100000 in
theorem n17_c13_701_ok : n17_chk n17_c13_701 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 709)`. -/
def n17_c13_709 : N17Cert where
  r := 13
  l := 709
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 99250697007
  G := [0x1004010040100401004010040100401]
  M := [0xb10010000000000000000000000000]
  U := [
    0x2eaae47c9299c2815e209f5dd8d0d5085409be144b6780c08e8380b2dc015517899d6c8dd1677cb26ec1943dd8,
    0x74d4461a14a264b4390081e9a5bc5c0ca8458e586a6b98f1604915f8ad2b4996c21288735b723d81449411ad45]
  V := [
    0xe23493e453c85e2258fa0c1989a298547022d722ad8aa32ba170f59aa11078623c84e7ee73486ad668f234c34,
    0x104070e21c1f51c90d6697a18322af9ce2d4654679cf42822741d4159c514103355434154948067526e6c2d866]
  inv := [(13, [0x1b4da51db48868e0d8a34417d7aa57])]

set_option maxRecDepth 100000 in
theorem n17_c13_709_ok : n17_chk n17_c13_709 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 719)`. -/
def n17_c13_719 : N17Cert where
  r := 13
  l := 719
  f := 6
  K := 70
  k := 10
  s := 44
  mu := 24467574471
  G := [0x1300022fc0230001]
  M := [0xb38c0838c2834c1]
  U := [
    0x25e336496e02567a7a79b296d07a2368087991d856994b0664ab8f7a344b255873ba0260a937fd222807167008]
  V := [
    0x2646b0f1725d96c63d5a12d439615f2fdd410c526fdca4f69f080c15b996605031d5ff59a6333a54ad8c42e8e5]
  inv := [(13, [0x18d9d98c6b4c66b])]

set_option maxRecDepth 100000 in
theorem n17_c13_719_ok : n17_chk n17_c13_719 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 727)`. -/
def n17_c13_727 : N17Cert where
  r := 13
  l := 727
  f := 2
  K := 66
  k := 10
  s := 42
  mu := 6049582547
  G := [0x105c01]
  M := [0xb5817]
  U := [0x2082b836a22512b3904604d57104e6]
  V := [0x8f12434682b35499e0a6aac40875f4]
  inv := [(13, [0x5e95c])]

set_option maxRecDepth 100000 in
theorem n17_c13_727_ok : n17_chk n17_c13_727 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 733)`. -/
def n17_c13_733 : N17Cert where
  r := 13
  l := 733
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 12000126907
  G := [0x10e0930e001]
  M := [0xb7038a9093]
  U := [0x9d5cb6b9834ee1364aaa69d0e9a18a9c18b0d18b94a669f65a57c914281e]
  V := [0xa48085ac1529a00a00b47d6822bde2838330d9a083d045866c7d04760010]
  inv := [(13, [0x9661b30483])]

set_option maxRecDepth 100000 in
theorem n17_c13_733_ok : n17_chk n17_c13_733 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 739)`. -/
def n17_c13_739 : N17Cert where
  r := 13
  l := 739
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 95221575342
  G := [0x1004010040100401004010040100401]
  M := [0xb88010000000000000000000000000]
  U := [
    0x2d45ea0d78aad4c1b2c07067879272a0e8723dee05cab7a264705baa841c9868e38dcb7ba9e76e5b756d8af5d3,
    0x59e4034ca3559cfa185244ceb285ac9f0c255265b5de9a3512601ab3117c8b0774be2b719a619ccbb149ba0182]
  V := [
    0x3de1c7c2b8634298fe03541152152656564108e39393e10488140e9ac573500e71ada198d13b2027378180fd19,
    0x7629d0386e4b0d66025d49c7fa45dbb1c262c20b10d7981cf48d02d742dca182e1ca3266ea91797eacd3d6bcf6]
  inv := [(13, [0x556aa4727138e382a9ff1c5c60e18d])]

set_option maxRecDepth 100000 in
theorem n17_c13_739_ok : n17_chk n17_c13_739 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 743)`. -/
def n17_c13_743 : N17Cert where
  r := 13
  l := 743
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 94708942366
  G := [0x1004010040100401004010040100401]
  M := [0xb98010000000000000000000000000]
  U := [
    0x4817780dce719d20fd938dcc659edf175e199aae1b01e2b2c95e4185419a92d22ac427998fd5c4ca9ed7c8b87c,
    0x4115f19cde5b1ff6ad391b5586786265c6a490b60402a7123842d78791977e258361bdb8a52084f1b928096c5d]
  V := [
    0x22ce6478e993a1251a0871a7c996a071e69a9db04a42f05554a9a6e522995e2d32ce557fc9e914b9ab69b05aa5,
    0x6d88d571384fcc3a69758807c072275cd119967471d613ec8e4391a216a6a7e3f72d5e981de43d787dc6f854a9]
  inv := [(13, [0x6403972472808ab8ece49d11dab556])]

set_option maxRecDepth 100000 in
theorem n17_c13_743_ok : n17_chk n17_c13_743 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 751)`. -/
def n17_c13_751 : N17Cert where
  r := 13
  l := 751
  f := 6
  K := 72
  k := 10
  s := 45
  mu := 46850029413
  G := [0x10c0020bc020c001]
  M := [0xbb830af832af431]
  U := [
    0x66a980a4341a12d44930a82162907c252b7604918aa3732e55ac44e75e9d6c116a06c2a9d4a2d5124ac8fafce1]
  V := [
    0x456e838223609acba905a49b64fdc736a88738600a5e7b30b18f29b47a60731bc2ac04afca89daa412e7d458e6]
  inv := [(13, [0x1f8a66894c92270])]

set_option maxRecDepth 100000 in
theorem n17_c13_751_ok : n17_chk n17_c13_751 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 757)`. -/
def n17_c13_757 : N17Cert where
  r := 13
  l := 757
  f := 3
  K := 68
  k := 10
  s := 43
  mu := 11619673742
  G := [0x559082f4]
  M := [0x2f456665]
  U := [0x74c80a6d4ca392b0b9a8a318291500755a009c8755091]
  V := [0x749b77b5a274d42aa83e6d2040b1ea171804a8248f49a]
  inv := [(13, [0xfd78cfc])]

set_option maxRecDepth 100000 in
theorem n17_c13_757_ok : n17_chk n17_c13_757 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 761)`. -/
def n17_c13_761 : N17Cert where
  r := 13
  l := 761
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 92468783414
  G := [0x1004010040100401004010040100401]
  M := [0xbe0010000000000000000000000000]
  U := [
    0x661530ac608ee4872639b85478f592b4d8d34d3614dbf995789b6240397a41592959846a148832f5b156e5b23f,
    0x71ddb4b048bd988030fa97c2d3e91ea7e10a3a8d02dddb29a41b827ba9b8329c160a5ea3c2402e215f138511e0]
  V := [
    0x28d6d184cd111060565a3aa2d0d07a08c7992e06872597e5886f0a120d968e0bc33c5f51cae606097a81979191,
    0x74e42b5c1f6b4baaea170857c77c030411f95c0c386df564cf55a75216f8b96005f4ac588bf564923fedd9be35]
  inv := [(13, [0x1d4ea57dd4926be0e8af4919983a83])]

set_option maxRecDepth 100000 in
theorem n17_c13_761_ok : n17_chk n17_c13_761 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 769)`. -/
def n17_c13_769 : N17Cert where
  r := 13
  l := 769
  f := 12
  K := 76
  k := 10
  s := 47
  mu := 183013638954
  G := [0x1004010040100401004010040100401]
  M := [0xc00010000000000000000000000000]
  U := [
    0x1ed4b432ed969c4c00e6b18ed4ba398dcc4bc26aa5ad28f135a0da25aeae0e42d332740254d2c8e90321c9cd98,
    0x295b310af8aeeea60884264755f6029bed67fad0159fc20c9b05ee774a787345ba7ef904ddface5a281661b80d]
  V := [
    0x54189421d2bd80b666ab2c5d5302b29c193654efabe770180d98a0ba76d3239ebb62112683e9ec0aa4c3e04efd,
    0x5faf73e4d22d9fc43ece3ee503f19d406ae94a8eb32037a2840007a76406808045264b84a05228e24a13b06e9d]
  inv := [(13, [0x6783b76476850b193ceca2927b1562])]

set_option maxRecDepth 100000 in
theorem n17_c13_769_ok : n17_chk n17_c13_769 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 7)`. -/
def n17_c15_7 : N17Cert where
  r := 15
  l := 7
  f := 4
  K := 28
  k := 3
  s := 16
  mu := 9363
  G := [0x150a]
  M := [0xc80]
  U := [0x114c5e28a7852003a8931]
  V := [0xba48e48b5c8c32d0099aa]
  inv := [(3, [0x5]), (5, [0x395])]

set_option maxRecDepth 100000 in
theorem n17_c15_7_ok : n17_chk n17_c15_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 11)`. -/
def n17_c15_11 : N17Cert where
  r := 15
  l := 11
  f := 2
  K := 28
  k := 4
  s := 17
  mu := 11916
  G := [0x139]
  M := [0xa3]
  U := [0x1089777421940]
  V := [0x375320aa269607]
  inv := [(3, [0x57]), (5, [0x3])]

set_option maxRecDepth 100000 in
theorem n17_c15_11_ok : n17_chk n17_c15_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 13)`. -/
def n17_c15_13 : N17Cert where
  r := 15
  l := 13
  f := 4
  K := 34
  k := 4
  s := 20
  mu := 80660
  G := [0x13913]
  M := [0xc300]
  U := [0xc867746203757464803623c3946c]
  V := [0xbaa140b04b03766a195c38b606ba]
  inv := [(3, [0x5]), (5, [0xab62])]

set_option maxRecDepth 100000 in
theorem n17_c15_13_ok : n17_chk n17_c15_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 17)`. -/
def n17_c15_17 : N17Cert where
  r := 15
  l := 17
  f := 4
  K := 36
  k := 5
  s := 22
  mu := 246724
  G := [0x12bd61]
  M := [0x814e3]
  U := [0x43cae220c57ad6911ce832dc02148d0b4eb]
  V := [0x3802678546098a35b88a042017048b1880d]
  inv := [(3, [0x41e09]), (5, [0x6b9ab])]

set_option maxRecDepth 100000 in
theorem n17_c15_17_ok : n17_chk n17_c15_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 19)`. -/
def n17_c15_19 : N17Cert where
  r := 15
  l := 19
  f := 2
  K := 34
  k := 5
  s := 21
  mu := 110377
  G := [0x54b]
  M := [0x24a]
  U := [0x61086b0901139952]
  V := [0x14d6248814509928e1]
  inv := [(3, [0x2]), (5, [0x130])]

set_option maxRecDepth 100000 in
theorem n17_c15_19_ok : n17_chk n17_c15_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 23)`. -/
def n17_c15_23 : N17Cert where
  r := 15
  l := 23
  f := 4
  K := 38
  k := 5
  s := 23
  mu := 364723
  G := [0x135601]
  M := [0xb1903]
  U := [0x3992631d6054d136d2adb2ccbb4a3124667]
  V := [0x23cd60b0e8ab4c2220735c08e79cef54932]
  inv := [(3, [0x946c5]), (5, [0x6a50b])]

set_option maxRecDepth 100000 in
theorem n17_c15_23_ok : n17_chk n17_c15_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 29)`. -/
def n17_c15_29 : N17Cert where
  r := 15
  l := 29
  f := 2
  K := 38
  k := 5
  s := 23
  mu := 289263
  G := [0x501]
  M := [0x388]
  U := [0x1b5de560222fa8552a]
  V := [0x8eacb4c1a18c6cf4f]
  inv := [(3, [0x1a8]), (5, [0x2ab])]

set_option maxRecDepth 100000 in
theorem n17_c15_29_ok : n17_chk n17_c15_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 31)`. -/
def n17_c15_31 : N17Cert where
  r := 15
  l := 31
  f := 1
  K := 34
  k := 5
  s := 21
  mu := 67651
  G := [0x23]
  M := [0x1e]
  U := [0x5ce5295d6]
  V := [0x60b3b8b42]
  inv := [(3, [0x8]), (5, [0x15])]

set_option maxRecDepth 100000 in
theorem n17_c15_31_ok : n17_chk n17_c15_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 37)`. -/
def n17_c15_37 : N17Cert where
  r := 15
  l := 37
  f := 4
  K := 42
  k := 6
  s := 26
  mu := 1813754
  G := [0x129a04a]
  M := [0x90a000]
  U := [0x5d18852916c629b44c1218d28d58c14da11a0023cb]
  V := [0x8d15960144d929e5030d47d229165b382298383412]
  inv := [(3, [0x3]), (5, [0x1c245d])]

set_option maxRecDepth 100000 in
theorem n17_c15_37_ok : n17_chk n17_c15_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 41)`. -/
def n17_c15_41 : N17Cert where
  r := 15
  l := 41
  f := 2
  K := 40
  k := 6
  s := 25
  mu := 818401
  G := [0x1292]
  M := [0xa0a]
  U := [0x32018800664069a80651d]
  V := [0x56545f6093e16a54539c4]
  inv := [(3, [0x69b]), (5, [0xb])]

set_option maxRecDepth 100000 in
theorem n17_c15_41_ok : n17_chk n17_c15_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 43)`. -/
def n17_c15_43 : N17Cert where
  r := 15
  l := 43
  f := 4
  K := 44
  k := 6
  s := 27
  mu := 3121343
  G := [0x11a4046]
  M := [0xa86000]
  U := [0x51e91821369b6921a1148a4e8c93c65149890c38e8]
  V := [0x9508613189473c7560841381a693515237e54e0810]
  inv := [(3, [0x10]), (5, [0x89b288])]

set_option maxRecDepth 100000 in
theorem n17_c15_43_ok : n17_chk n17_c15_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 47)`. -/
def n17_c15_47 : N17Cert where
  r := 15
  l := 47
  f := 4
  K := 44
  k := 6
  s := 27
  mu := 2855697
  G := [0x126d941]
  M := [0xb892c3]
  U := [0xb4090431b4a331688d4038c48e00eebae0205c4952]
  V := [0x3691162433209022225d94db4d270e65f98a040963]
  inv := [(3, [0x8e2b8c]), (5, [0x219606])]

set_option maxRecDepth 100000 in
theorem n17_c15_47_ok : n17_chk n17_c15_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 53)`. -/
def n17_c15_53 : N17Cert where
  r := 15
  l := 53
  f := 4
  K := 46
  k := 6
  s := 28
  mu := 5064820
  G := [0x1533801]
  M := [0xd14583]
  U := [0x6443a6c8b62576723389656c14e863a86799c322af]
  V := [0xb5f9830150ad8002aa6eb3e73e8bafc558311e794f]
  inv := [(3, [0x658d1c]), (5, [0x1e2845])]

set_option maxRecDepth 100000 in
theorem n17_c15_53_ok : n17_chk n17_c15_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 59)`. -/
def n17_c15_59 : N17Cert where
  r := 15
  l := 59
  f := 2
  K := 44
  k := 6
  s := 27
  mu := 2274877
  G := [0x1281]
  M := [0xe8a]
  U := [0x1a7728778bd0475d23bcd]
  V := [0x6f7dda9e3a1a3709201eb]
  inv := [(3, [0x7c7]), (5, [0x1c5])]

set_option maxRecDepth 100000 in
theorem n17_c15_59_ok : n17_chk n17_c15_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 61)`. -/
def n17_c15_61 : N17Cert where
  r := 15
  l := 61
  f := 1
  K := 40
  k := 6
  s := 25
  mu := 550073
  G := [0x44]
  M := [0x3c]
  U := [0x2c4a635fb99]
  V := [0x9a5071fc7a]
  inv := [(3, [0x38]), (5, [0xf])]

set_option maxRecDepth 100000 in
theorem n17_c15_61_ok : n17_chk n17_c15_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 67)`. -/
def n17_c15_67 : N17Cert where
  r := 15
  l := 67
  f := 4
  K := 48
  k := 7
  s := 30
  mu := 16025998
  G := [0x13a9409d]
  M := [0x8474000]
  U := [0x5abe128529d91378a5a39603813e40552377ced88820cc736]
  V := [0x72409a86709c3e30a44b884ac89b04c03223c6d48b2e9a12f]
  inv := [(3, [0x36]), (5, [0x1ab8335])]

set_option maxRecDepth 100000 in
theorem n17_c15_67_ok : n17_chk n17_c15_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 71)`. -/
def n17_c15_71 : N17Cert where
  r := 15
  l := 71
  f := 2
  K := 44
  k := 7
  s := 28
  mu := 3780782
  G := [0x4299]
  M := [0x2305]
  U := [0xeb84ac1240663cea0365c834]
  V := [0x1db04e7c7c57105bc61a4421f]
  inv := [(3, [0x9af]), (5, [0x43])]

set_option maxRecDepth 100000 in
theorem n17_c15_71_ok : n17_chk n17_c15_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 73)`. -/
def n17_c15_73 : N17Cert where
  r := 15
  l := 73
  f := 4
  K := 48
  k := 7
  s := 30
  mu := 14708793
  G := [0x11100088]
  M := [0x9020000]
  U := [0x832149452c0181211089f40d01017c0588c30d51b1871d736]
  V := [0x6a55482863199f3ee47125838a2e2c045af2c29e3750510a1]
  inv := [(3, [0x33]), (5, [0x74f0f8e])]

set_option maxRecDepth 100000 in
theorem n17_c15_73_ok : n17_chk n17_c15_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 79)`. -/
def n17_c15_79 : N17Cert where
  r := 15
  l := 79
  f := 2
  K := 46
  k := 7
  s := 29
  mu := 6795835
  G := [0x5637]
  M := [0x272c]
  U := [0x3356e163c0739c847644405]
  V := [0x1ebc36e88110aea7097228125]
  inv := [(3, [0x3c]), (5, [0x26ca])]

set_option maxRecDepth 100000 in
theorem n17_c15_79_ok : n17_chk n17_c15_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 83)`. -/
def n17_c15_83 : N17Cert where
  r := 15
  l := 83
  f := 4
  K := 50
  k := 7
  s := 31
  mu := 25873297
  G := [0x13f45981]
  M := [0xa47d083]
  U := [0x2248a8c6af219e3d3d92a6c19a1c083851e6e2959d54d61b4]
  V := [0x6240f52080c13016446143b05e198829b8b4a9182e68513c2]
  inv := [(3, [0x162a948]), (5, [0x58911aa])]

set_option maxRecDepth 100000 in
theorem n17_c15_83_ok : n17_chk n17_c15_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 89)`. -/
def n17_c15_89 : N17Cert where
  r := 15
  l := 89
  f := 2
  K := 46
  k := 7
  s := 29
  mu := 6032258
  G := [0x4b01]
  M := [0x2c16]
  U := [0x129340d03cd621d1361e81255]
  V := [0x222b9d4954a1ea4c00263de10]
  inv := [(3, [0x1254]), (5, [0x2282])]

set_option maxRecDepth 100000 in
theorem n17_c15_89_ok : n17_chk n17_c15_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 97)`. -/
def n17_c15_97 : N17Cert where
  r := 15
  l := 97
  f := 4
  K := 52
  k := 7
  s := 32
  mu := 44278014
  G := [0x146f40a3]
  M := [0xc08c000]
  U := [0x2551e9323520a42308f270cfcfbfc01872b6ad0c283282c84]
  V := [0x144920a1c9ca49b8e05b40ee0727775e5c0b66a02f808aa96]
  inv := [(3, [0x4c]), (5, [0x261d74d])]

set_option maxRecDepth 100000 in
theorem n17_c15_97_ok : n17_chk n17_c15_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 101)`. -/
def n17_c15_101 : N17Cert where
  r := 15
  l := 101
  f := 2
  K := 48
  k := 7
  s := 30
  mu := 10631108
  G := [0x5254]
  M := [0x3224]
  U := [0x20ccc87d84d10c68357866d44]
  V := [0x1e0b287ab340309e3e21806b7]
  inv := [(3, [0xec3]), (5, [0x48])]

set_option maxRecDepth 100000 in
theorem n17_c15_101_ok : n17_chk n17_c15_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 103)`. -/
def n17_c15_103 : N17Cert where
  r := 15
  l := 103
  f := 4
  K := 52
  k := 7
  s := 32
  mu := 41698712
  G := [0x15ce00ae]
  M := [0xccb8000]
  U := [0x6062b16974f007a8a02837796d93d184615a1e28e4c121bc]
  V := [0x199a0127a149c64d1449866104911d958a0c30871700a5b89]
  inv := [(3, [0xf]), (5, [0xa51cf14])]

set_option maxRecDepth 100000 in
theorem n17_c15_103_ok : n17_chk n17_c15_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 107)`. -/
def n17_c15_107 : N17Cert where
  r := 15
  l := 107
  f := 4
  K := 52
  k := 7
  s := 32
  mu := 40139882
  G := [0x11da6e01]
  M := [0xd438803]
  U := [0xf628244ed2019ab7d2cc706155330bd757d4ed6bd2a48e66]
  V := [0xcf3546375108b404b461b91859e73e1a0bd91457ca298dc36]
  inv := [(3, [0x52a3542]), (5, [0x26d1991])]

set_option maxRecDepth 100000 in
theorem n17_c15_107_ok : n17_chk n17_c15_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 109)`. -/
def n17_c15_109 : N17Cert where
  r := 15
  l := 109
  f := 2
  K := 48
  k := 7
  s := 30
  mu := 9850843
  G := [0x4c2d]
  M := [0x3618]
  U := [0x2163bf246686633653d979c58]
  V := [0x26691ba170f8a5445b3231543]
  inv := [(3, [0x39]), (5, [0x1599])]

set_option maxRecDepth 100000 in
theorem n17_c15_109_ok : n17_chk n17_c15_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 113)`. -/
def n17_c15_113 : N17Cert where
  r := 15
  l := 113
  f := 4
  K := 52
  k := 7
  s := 32
  mu := 38008561
  G := [0x15fbe081]
  M := [0xe0bd883]
  U := [0xba111a7597264e7e58ea61f7b2ceda0efc072e20d19458362]
  V := [0xaeb63efc1716d692ced00a5a6010c4da41d3356da4a0e4c0e]
  inv := [(3, [0x6cd783b]), (5, [0xd074e66])]

set_option maxRecDepth 100000 in
theorem n17_c15_113_ok : n17_chk n17_c15_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 127)`. -/
def n17_c15_127 : N17Cert where
  r := 15
  l := 127
  f := 4
  K := 54
  k := 7
  s := 33
  mu := 67637281
  G := [0x127ac093]
  M := [0xfc4c000]
  U := [0xbc54485a74774d43aef0a0101135ad84789661583921f82df]
  V := [0x58eed94f17055f4b4face7ef3d3606c57ac8811aef5fa7727]
  inv := [(3, [0x6]), (5, [0x3340265])]

set_option maxRecDepth 100000 in
theorem n17_c15_127_ok : n17_chk n17_c15_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 131)`. -/
def n17_c15_131 : N17Cert where
  r := 15
  l := 131
  f := 2
  K := 50
  k := 8
  s := 32
  mu := 32786010
  G := [0x1353a]
  M := [0x8235]
  U := [0x5e0e0d72081d3a5a75357f25110b]
  V := [0x27051a675f0c241f542f51704542]
  inv := [(3, [0x7557]), (5, [0x6b])]

set_option maxRecDepth 100000 in
theorem n17_c15_131_ok : n17_chk n17_c15_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 137)`. -/
def n17_c15_137 : N17Cert where
  r := 15
  l := 137
  f := 4
  K := 54
  k := 8
  s := 34
  mu := 125400505
  G := [0x128876001]
  M := [0x88282a03]
  U := [0x4d041a1f0f3e3e10812800015f51195678833147258282467a4a3014]
  V := [0x160d093c3c3a4c6c2f86273a233363652666575f32246a556e17740d]
  inv := [(3, [0xe0d887b]), (5, [0x666b6a64])]

set_option maxRecDepth 100000 in
theorem n17_c15_137_ok : n17_chk n17_c15_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 139)`. -/
def n17_c15_139 : N17Cert where
  r := 15
  l := 139
  f := 2
  K := 50
  k := 8
  s := 32
  mu := 30899046
  G := [0x11c2a]
  M := [0x8a1c]
  U := [0x5c44712d7d7e2a435c1e094a244d]
  V := [0x196516763306714b5e1c156b7029]
  inv := [(3, [0x4e]), (5, [0x1339])]

set_option maxRecDepth 100000 in
theorem n17_c15_139_ok : n17_chk n17_c15_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 149)`. -/
def n17_c15_149 : N17Cert where
  r := 15
  l := 149
  f := 2
  K := 52
  k := 8
  s := 33
  mu := 57650568
  G := [0x10801]
  M := [0x9408]
  U := [0x7875360745060f4a297846717a67]
  V := [0x66243e672f1a0f1b830990945d53]
  inv := [(3, [0x5984]), (5, [0x252])]

set_option maxRecDepth 100000 in
theorem n17_c15_149_ok : n17_chk n17_c15_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 151)`. -/
def n17_c15_151 : N17Cert where
  r := 15
  l := 151
  f := 1
  K := 48
  k := 8
  s := 31
  mu := 14221747
  G := [0x117]
  M := [0x96]
  U := [0x2f640a77833811]
  V := [0x4b375234450e7f]
  inv := [(3, [0x27]), (5, [0xc])]

set_option maxRecDepth 100000 in
theorem n17_c15_151_ok : n17_chk n17_c15_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 157)`. -/
def n17_c15_157 : N17Cert where
  r := 15
  l := 157
  f := 4
  K := 56
  k := 8
  s := 35
  mu := 218851837
  G := [0x10c90010c]
  M := [0x9c0c0000]
  U := [0x6a3f5694841e82241766534e661d2274916b73149c63625d5f1c206f]
  V := [0x8c315c5945396c295c3c5e039584586f6b33892f262d4874386d0b54]
  inv := [(3, [0x38]), (5, [0x1f80227d])]

set_option maxRecDepth 100000 in
theorem n17_c15_157_ok : n17_chk n17_c15_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 163)`. -/
def n17_c15_163 : N17Cert where
  r := 15
  l := 163
  f := 4
  K := 56
  k := 8
  s := 35
  mu := 210795941
  G := [0x13a68013a]
  M := [0xa23a0000]
  U := [0x1d2c5c94251a00615497695b94183e8a809a188568683f023e4d2985]
  V := [0x8c978018857b8c738e333a7d61383c86792c81a26653312d0e0c4b42]
  inv := [(3, [0x13]), (5, [0x828e4d20])]

set_option maxRecDepth 100000 in
theorem n17_c15_163_ok : n17_chk n17_c15_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 167)`. -/
def n17_c15_167 : N17Cert where
  r := 15
  l := 167
  f := 4
  K := 56
  k := 8
  s := 35
  mu := 205746937
  G := [0x124a58201]
  M := [0xa6242603]
  U := [0x96619d365595889186273c9fa4091779451a39819d922f9c0c845ca1]
  V := [0xa61e878b842d649f8ea12a725b2a5075570b2a00006f997600703133]
  inv := [(3, [0x7c7ba62b]), (5, [0x3c9c9b3a])]

set_option maxRecDepth 100000 in
theorem n17_c15_167_ok : n17_chk n17_c15_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 173)`. -/
def n17_c15_173 : N17Cert where
  r := 15
  l := 173
  f := 4
  K := 56
  k := 8
  s := 35
  mu := 198611205
  G := [0x112ab9a01]
  M := [0xac121403]
  U := [0x613d2e1449879d488c0f3a6e981f57ac730b393b803f9d7750277d53]
  V := [0x9a81a8771395763c41908d5b7671940a0447032e0f197f578b8f491c]
  inv := [(3, [0x7a79ac33]), (5, [0x42969540])]

set_option maxRecDepth 100000 in
theorem n17_c15_173_ok : n17_chk n17_c15_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 179)`. -/
def n17_c15_179 : N17Cert where
  r := 15
  l := 179
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 95976923
  G := [0x10a01]
  M := [0xb20a]
  U := [0x8301954ad2c093b8b7610257665]
  V := [0xaf659f04531566241eac5a680931]
  inv := [(3, [0x3096]), (5, [0x6539])]

set_option maxRecDepth 100000 in
theorem n17_c15_179_ok : n17_chk n17_c15_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 181)`. -/
def n17_c15_181 : N17Cert where
  r := 15
  l := 181
  f := 1
  K := 50
  k := 8
  s := 32
  mu := 23729102
  G := [0x124]
  M := [0xb4]
  U := [0x209e5ba7624114]
  V := [0x3871a623634f90]
  inv := [(3, [0x4c]), (5, [0x35])]

set_option maxRecDepth 100000 in
theorem n17_c15_181_ok : n17_chk n17_c15_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 191)`. -/
def n17_c15_191 : N17Cert where
  r := 15
  l := 191
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 89946960
  G := [0x127b8]
  M := [0xbe27]
  U := [0x6307932b6a52a1bbe5d165b4d60]
  V := [0x846a795742b34b0a916c1c670793]
  inv := [(3, [0x507f]), (5, [0x17])]

set_option maxRecDepth 100000 in
theorem n17_c15_191_ok : n17_chk n17_c15_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 193)`. -/
def n17_c15_193 : N17Cert where
  r := 15
  l := 193
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 356059465
  G := [0x1546c0154]
  M := [0xc0540000]
  U := [0xa9b25e33b36e8e254d53aa6a336f6b778e842a2e552412b83b1f0a03]
  V := [0x53075657be108f0c3198b960113fba5e05670735b4772eb909255f10]
  inv := [(3, [0x5c]), (5, [0x9a5e1126])]

set_option maxRecDepth 100000 in
theorem n17_c15_193_ok : n17_chk n17_c15_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 197)`. -/
def n17_c15_197 : N17Cert where
  r := 15
  l := 197
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 348829832
  G := [0x156c36e01]
  M := [0xc4565803]
  U := [0xb008451324c3be49968f954f4966b8768e150d6c10176b6a373f19ba]
  V := [0x9bc10aba231eb54624439a8d748406983a020c5cbebb6a42b6bcb664]
  inv := [(3, [0x5f5ec466]), (5, [0x3e0d0c3c])]

set_option maxRecDepth 100000 in
theorem n17_c15_197_ok : n17_chk n17_c15_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 199)`. -/
def n17_c15_199 : N17Cert where
  r := 15
  l := 199
  f := 2
  K := 54
  k := 8
  s := 34
  mu := 86331001
  G := [0x1055c]
  M := [0xc605]
  U := [0x1851b09038a63ebb404ca60e1506]
  V := [0x9e05657b5a869d305f4ac322b18b]
  inv := [(3, [0x23]), (5, [0xb536])]

set_option maxRecDepth 100000 in
theorem n17_c15_199_ok : n17_chk n17_c15_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 211)`. -/
def n17_c15_211 : N17Cert where
  r := 15
  l := 211
  f := 1
  K := 52
  k := 8
  s := 33
  mu := 40710591
  G := [0x10a]
  M := [0xd2]
  U := [0x9a686eb71dac39]
  V := [0x1e8dcdca4b5b87]
  inv := [(3, [0x41]), (5, [0x2b])]

set_option maxRecDepth 100000 in
theorem n17_c15_211_ok : n17_chk n17_c15_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 223)`. -/
def n17_c15_223 : N17Cert where
  r := 15
  l := 223
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 308159089
  G := [0x127b70127]
  M := [0xde270000]
  U := [0x5fc43270d6c977573e4d107fc3d9b089d9aed5875092d60858c5a54d]
  V := [0xb204719d2409632ec86192cd67b01d9a52431a8ca77e5362cc7705c6]
  inv := [(3, [0x57]), (5, [0xb261082c])]

set_option maxRecDepth 100000 in
theorem n17_c15_223_ok : n17_chk n17_c15_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 227)`. -/
def n17_c15_227 : N17Cert where
  r := 15
  l := 227
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 302728973
  G := [0x152e19001]
  M := [0xe2525403]
  U := [0x8f6ccb0b88cf79469e2d1d58061a613ba160da003ccc45d2db98d5b9]
  V := [0xb86b9b31673d4c4d3e6bdf66653fd71bc48e4a1d655b65048e56333f]
  inv := [(3, [0x1c1be2c7]), (5, [0xd33231d1])]

set_option maxRecDepth 100000 in
theorem n17_c15_227_ok : n17_chk n17_c15_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 229)`. -/
def n17_c15_229 : N17Cert where
  r := 15
  l := 229
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 150042526
  G := [0x18a5e]
  M := [0xe48a]
  U := [0x390d9ba713d3d319bd322e1d20b8]
  V := [0xba9336d761c6d2e21eb570691009]
  inv := [(3, [0xc5]), (5, [0x6ba9])]

set_option maxRecDepth 100000 in
theorem n17_c15_229_ok : n17_chk n17_c15_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 233)`. -/
def n17_c15_233 : N17Cert where
  r := 15
  l := 233
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 294933377
  G := [0x115e7d301]
  M := [0xe8151703]
  U := [0x38b0477f43ae5b983f426eb1ad2e8c37cac51d967362a7b13ec3a8df]
  V := [0x3e238e758704d9cc896d00214630e6af1227a334b9189d9396896917]
  inv := [(3, [0xa3a2e846]), (5, [0x883c3b86])]

set_option maxRecDepth 100000 in
theorem n17_c15_233_ok : n17_chk n17_c15_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 239)`. -/
def n17_c15_239 : N17Cert where
  r := 15
  l := 239
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 143764596
  G := [0x10901]
  M := [0xee09]
  U := [0x3b40b05250737cdc94e7197dbb66]
  V := [0xd9bcd0ab47d128d90924983083a4]
  inv := [(3, [0xcc51]), (5, [0xbe12])]

set_option maxRecDepth 100000 in
theorem n17_c15_239_ok : n17_chk n17_c15_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 241)`. -/
def n17_c15_241 : N17Cert where
  r := 15
  l := 241
  f := 1
  K := 52
  k := 8
  s := 33
  mu := 35642883
  G := [0x10a]
  M := [0xf0]
  U := [0x15249f52ad4adc]
  V := [0x848362c7ccaf4e]
  inv := [(3, [0x9b]), (5, [0xd])]

set_option maxRecDepth 100000 in
theorem n17_c15_241_ok : n17_chk n17_c15_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 251)`. -/
def n17_c15_251 : N17Cert where
  r := 15
  l := 251
  f := 2
  K := 56
  k := 8
  s := 35
  mu := 136891388
  G := [0x11495]
  M := [0xfa14]
  U := [0x3082df4401c53177e5d23be92c05]
  V := [0xd0dfa242d9019c1557e6950c04a3]
  inv := [(3, [0xcda7]), (5, [0x26])]

set_option maxRecDepth 100000 in
theorem n17_c15_251_ok : n17_chk n17_c15_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 257)`. -/
def n17_c15_257 : N17Cert where
  r := 15
  l := 257
  f := 4
  K := 60
  k := 9
  s := 38
  mu := 1069563841
  G := [0x11bbfd9201]
  M := [0x800dc7203]
  U := [0x6a44b60d1eba840d03783dda325cb9802b05f8a8125c7317c32d45d0158c3f]
  V := [0x2289c88d33d35d8e2c42ab142a53f18510b92b23428e8022b98c702a260a29d]
  inv := [(3, [0x984a00ee]), (5, [0x61af176c1])]

set_option maxRecDepth 100000 in
theorem n17_c15_257_ok : n17_chk n17_c15_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 263)`. -/
def n17_c15_263 : N17Cert where
  r := 15
  l := 263
  f := 4
  K := 60
  k := 9
  s := 38
  mu := 1045163145
  G := [0x1244157c01]
  M := [0x831209403]
  U := [0x45a7146a433018e50366b6d96b358a4c3c1b769c8d057480a4d2d1783bd20ec]
  V := [0x4f370a90440bf0a84e5329538bd80b59a3005513c9cd85aab84e0b4236de217]
  inv := [(3, [0x6431e0c3f]), (5, [0x7c8b056f7])]

set_option maxRecDepth 100000 in
theorem n17_c15_263_ok : n17_chk n17_c15_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 269)`. -/
def n17_c15_269 : N17Cert where
  r := 15
  l := 269
  f := 2
  K := 56
  k := 9
  s := 36
  mu := 255462739
  G := [0x40c01]
  M := [0x21806]
  U := [0x1ae5a21969220972b49ced06d03ca6cb]
  V := [0x210b14aa99380452a89603e6b9ecb6ef]
  inv := [(3, [0x6815]), (5, [0x28c2])]

set_option maxRecDepth 100000 in
theorem n17_c15_269_ok : n17_chk n17_c15_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 271)`. -/
def n17_c15_271 : N17Cert where
  r := 15
  l := 271
  f := 1
  K := 54
  k := 9
  s := 35
  mu := 126788703
  G := [0x203]
  M := [0x10e]
  U := [0x3fc06270400c7e28]
  V := [0x2cc860785b8142a4]
  inv := [(3, [0x105]), (5, [0x1d])]

set_option maxRecDepth 100000 in
theorem n17_c15_271_ok : n17_chk n17_c15_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 277)`. -/
def n17_c15_277 : N17Cert where
  r := 15
  l := 277
  f := 4
  K := 60
  k := 9
  s := 38
  mu := 992339015
  G := [0x13a2800274]
  M := [0x8a1d00000]
  U := [0x41191bead2724dbc9679ae062eb4f1f9e268088702a493692426752b8e51e61]
  V := [0x10165801108ae416e14a8bc270b1bb29445f630903471560f02a754424e14fc]
  inv := [(3, [0xdf]), (5, [0x1ba19eadd])]

set_option maxRecDepth 100000 in
theorem n17_c15_277_ok : n17_chk n17_c15_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 281)`. -/
def n17_c15_281 : N17Cert where
  r := 15
  l := 281
  f := 2
  K := 56
  k := 9
  s := 36
  mu := 244553298
  G := [0x4ac5a]
  M := [0x23056]
  U := [0x1a62e2e148d4a0762e61ab1751798910]
  V := [0xf8810d8521c3f324582a62501a9467c]
  inv := [(3, [0x156bb]), (5, [0xdc])]

set_option maxRecDepth 100000 in
theorem n17_c15_281_ok : n17_chk n17_c15_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 283)`. -/
def n17_c15_283 : N17Cert where
  r := 15
  l := 283
  f := 4
  K := 60
  k := 9
  s := 38
  mu := 971300025
  G := [0x1163b8022c]
  M := [0x8d0b00000]
  U := [0x4639d1eec3991984892b905e43350a3c16714f1bd5802603f0a25f6b1f94e2e]
  V := [0x5d9dc5e2f08c5d4c5d188d5730c13c49aa2065aa01abb409c85e4c870797507]
  inv := [(3, [0xcb]), (5, [0x711e81238])]

set_option maxRecDepth 100000 in
theorem n17_c15_283_ok : n17_chk n17_c15_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 293)`. -/
def n17_c15_293 : N17Cert where
  r := 15
  l := 293
  f := 4
  K := 60
  k := 9
  s := 38
  mu := 938149854
  G := [0x134c8d7601]
  M := [0x921a4d603]
  U := [0x5b310a4af461e4bc3427144f2cc188ed2f0a34be55eba4eb902e8564a390f14]
  V := [0x3d331a81133834426f478fa428b2f41566f545031548a1a1ac4ad06985c56b6]
  inv := [(3, [0x73b9a483e]), (5, [0x132d56824])]

set_option maxRecDepth 100000 in
theorem n17_c15_293_ok : n17_chk n17_c15_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 307)`. -/
def n17_c15_307 : N17Cert where
  r := 15
  l := 307
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1790735551
  G := [0x108c840211]
  M := [0x990440000]
  U := [0x4442524f4402a056027db581e8e8246cc6a46e0a63f2e6c469584510c0dd807]
  V := [0x8f0183a8b2498cd8ea8c32de27536b41ef1a1c3d95ec5494c55eed3339c0122]
  inv := [(3, [0xd2]), (5, [0x1ebe482f5])]

set_option maxRecDepth 100000 in
theorem n17_c15_307_ok : n17_chk n17_c15_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 311)`. -/
def n17_c15_311 : N17Cert where
  r := 15
  l := 311
  f := 2
  K := 58
  k := 9
  s := 37
  mu := 441925896
  G := [0x40c24]
  M := [0x26c06]
  U := [0x98bd2d269a45843ba236b647121b8d5]
  V := [0x136d59325d7f31352e5745c203718b06]
  inv := [(3, [0xf2cf]), (5, [0xe6])]

set_option maxRecDepth 100000 in
theorem n17_c15_311_ok : n17_chk n17_c15_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 313)`. -/
def n17_c15_313 : N17Cert where
  r := 15
  l := 313
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1756408352
  G := [0x1313580262]
  M := [0x9c1880000]
  U := [0x9c0dc24c658044b24b36152666d6ec89ce9e4bacd0a960720d46655c44df6bf]
  V := [0x56ac44a0c773da31253f05d643a20c9256560006d4a13384cc728360b5caf10]
  inv := [(3, [0xf1]), (5, [0x7d439223e])]

set_option maxRecDepth 100000 in
theorem n17_c15_313_ok : n17_chk n17_c15_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 317)`. -/
def n17_c15_317 : N17Cert where
  r := 15
  l := 317
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1734245470
  G := [0x130cedb601]
  M := [0x9e184c603]
  U := [0x81ad083013cbbd21033e281790470021491c3a97268e34907206402f125a64f]
  V := [0x83fcdd311342c7a978e0f13258723c1760e493218f1360b5426b48a1461215]
  inv := [(3, [0x10882791c]), (5, [0x950ec7528])]

set_option maxRecDepth 100000 in
theorem n17_c15_317_ok : n17_chk n17_c15_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 331)`. -/
def n17_c15_331 : N17Cert where
  r := 15
  l := 331
  f := 1
  K := 56
  k := 9
  s := 36
  mu := 207611713
  G := [0x202]
  M := [0x14a]
  U := [0x366853167c4e20fd]
  V := [0x319653c7fcbd0c98]
  inv := [(3, [0xa]), (5, [0x93])]

set_option maxRecDepth 100000 in
theorem n17_c15_331_ok : n17_chk n17_c15_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 337)`. -/
def n17_c15_337 : N17Cert where
  r := 15
  l := 337
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1631322890
  G := [0x1403400280]
  M := [0xa82000000]
  U := [0x1b9ee72ab8d4ece7175096596e4651aa80140bbd0ba884dc7940f504af8787c]
  V := [0x64158565822305de936da485b249c8f192129ba6112839a4fa0ecba848ddd47]
  inv := [(3, [0x10b]), (5, [0x21975c90d])]

set_option maxRecDepth 100000 in
theorem n17_c15_337_ok : n17_chk n17_c15_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 347)`. -/
def n17_c15_347 : N17Cert where
  r := 15
  l := 347
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1584310703
  G := [0x1205663401]
  M := [0xad1008403]
  U := [0x1dfc4e92b38d2749c23808206445107576eb0444ab7202d583d370fd14ee]
  V := [0x843c5cc3236071612b83af070247732c65458a890072b31a09c620202e244fa]
  inv := [(3, [0xb056b545]), (5, [0x1cac96237])]

set_option maxRecDepth 100000 in
theorem n17_c15_347_ok : n17_chk n17_c15_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 349)`. -/
def n17_c15_349 : N17Cert where
  r := 15
  l := 349
  f := 2
  K := 58
  k := 9
  s := 37
  mu := 393807890
  G := [0x408e2]
  M := [0x2b804]
  U := [0x1874295085d2c8a249c1e0d58264189c]
  V := [0x56fb975649b003eafc2246408c48d0b]
  inv := [(3, [0x111]), (5, [0x16c4])]

set_option maxRecDepth 100000 in
theorem n17_c15_349_ok : n17_chk n17_c15_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 353)`. -/
def n17_c15_353 : N17Cert where
  r := 15
  l := 353
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1557381910
  G := [0x10d57e8c01]
  M := [0xb00683803]
  U := [0x2af1283a9e4bcb31d1ed325c6c522969e6027065493645d2ea6d55d21c507d]
  V := [0x74218113d584bda6e29db4e1ca12da4e6c716a4bc08af290581471a8cac98b9]
  inv := [(3, [0x3f9fac0e2]), (5, [0x6795caccd])]

set_option maxRecDepth 100000 in
theorem n17_c15_353_ok : n17_chk n17_c15_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 359)`. -/
def n17_c15_359 : N17Cert where
  r := 15
  l := 359
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 765676622
  G := [0x49e01]
  M := [0x2cc4f]
  U := [0xcae47845171005fcbd2b237fb3c3872]
  V := [0x19642473754b336c89220c347d1db903]
  inv := [(3, [0x10808]), (5, [0x190b5])]

set_option maxRecDepth 100000 in
theorem n17_c15_359_ok : n17_chk n17_c15_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 367)`. -/
def n17_c15_367 : N17Cert where
  r := 15
  l := 367
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1497972245
  G := [0x129c6c0253]
  M := [0xb714c0000]
  U := [0x7fa4ecadb6f3b28365242153b19638bd56d7735083a345d3b97602b3d454f12]
  V := [0x979c5b07ab3580b6894236a5f40290a69afc6f1a0fd0f0408d246c3aa08d89f]
  inv := [(3, [0x110]), (5, [0x24969db25])]

set_option maxRecDepth 100000 in
theorem n17_c15_367_ok : n17_chk n17_c15_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 373)`. -/
def n17_c15_373 : N17Cert where
  r := 15
  l := 373
  f := 4
  K := 62
  k := 9
  s := 39
  mu := 1473876177
  G := [0x12c4700258]
  M := [0xba1600000]
  U := [0x7a214056ba81067e71442f8b03d2c11a2aeda3ba57e019c30d2c2a9cd84eccd]
  V := [0x13b70b43925a7cd2a351d91513d392acb04d822855eff62b8843605b4245153]
  inv := [(3, [0x1d]), (5, [0x954f14e4a])]

set_option maxRecDepth 100000 in
theorem n17_c15_373_ok : n17_chk n17_c15_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 379)`. -/
def n17_c15_379 : N17Cert where
  r := 15
  l := 379
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 725271523
  G := [0x4c233]
  M := [0x2f461]
  U := [0x21007773242317aa8d193301cb51e131]
  V := [0x27a2c47a06260faade186ab865b9b264]
  inv := [(3, [0xeb]), (5, [0x7843])]

set_option maxRecDepth 100000 in
theorem n17_c15_379_ok : n17_chk n17_c15_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 383)`. -/
def n17_c15_383 : N17Cert where
  r := 15
  l := 383
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2870787540
  G := [0x12bdf64e01]
  M := [0xbf15cb203]
  U := [0x950a9c0f610dee352fb9282263f64b882a9113d91d8e30733a0622812f5be26]
  V := [0x33499f0d63fd6dda0fa2bc6623f143459eeb479aae2582cc94e42284a6942af]
  inv := [(3, [0x8ec72fc62]), (5, [0xb70d4696c])]

set_option maxRecDepth 100000 in
theorem n17_c15_383_ok : n17_chk n17_c15_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 389)`. -/
def n17_c15_389 : N17Cert where
  r := 15
  l := 389
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 706627011
  G := [0x43601]
  M := [0x3081b]
  U := [0x130b272dbee367204ba12436c8416828]
  V := [0x1c8bf3c1423a02adac6ff5fb71f886f7]
  inv := [(3, [0x74c7]), (5, [0x8533])]

set_option maxRecDepth 100000 in
theorem n17_c15_389_ok : n17_chk n17_c15_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 397)`. -/
def n17_c15_397 : N17Cert where
  r := 15
  l := 397
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2769550700
  G := [0x1115a80222]
  M := [0xc60880000]
  U := [0x9fae2d0b88badd3e4f6c2f5009392bd8bf8a35d91bc91360a8114e3c2329ad2]
  V := [0x27972b49a95246793d281b189519809ea2d432416cb2b38951dcdda4099fc4c]
  inv := [(3, [0xb]), (5, [0x27bd40f3d])]

set_option maxRecDepth 100000 in
theorem n17_c15_397_ok : n17_chk n17_c15_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 401)`. -/
def n17_c15_401 : N17Cert where
  r := 15
  l := 401
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 685481065
  G := [0x44f3e]
  M := [0x32027]
  U := [0x236f11981604abc3b3a537a54055472d]
  V := [0x74a3688d4d62f16a7a06dbb1d6e1e05]
  inv := [(3, [0x310b]), (5, [0x93])]

set_option maxRecDepth 100000 in
theorem n17_c15_401_ok : n17_chk n17_c15_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 409)`. -/
def n17_c15_409 : N17Cert where
  r := 15
  l := 409
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 672073123
  G := [0x41a35]
  M := [0x3300d]
  U := [0x24f4c0898b671e534dd8c2f1300d]
  V := [0x17121a831700011939c3506ba9e5b0f9]
  inv := [(3, [0x76]), (5, [0x1ef7a])]

set_option maxRecDepth 100000 in
theorem n17_c15_409_ok : n17_chk n17_c15_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 419)`. -/
def n17_c15_419 : N17Cert where
  r := 15
  l := 419
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 656033191
  G := [0x50e01]
  M := [0x34487]
  U := [0xf2e9125cd4a4a414a550db3f5b40630]
  V := [0x33c437f20d56c26d044a4d03fce69e80]
  inv := [(3, [0x15857]), (5, [0x334e6])]

set_option maxRecDepth 100000 in
theorem n17_c15_419_ok : n17_chk n17_c15_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 421)`. -/
def n17_c15_421 : N17Cert where
  r := 15
  l := 421
  f := 1
  K := 58
  k := 9
  s := 37
  mu := 326458322
  G := [0x20c]
  M := [0x1a4]
  U := [0x43e07776691e38cf]
  V := [0x27e8a9db94f26e12]
  inv := [(3, [0x11f]), (5, [0x122])]

set_option maxRecDepth 100000 in
theorem n17_c15_421_ok : n17_chk n17_c15_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 431)`. -/
def n17_c15_431 : N17Cert where
  r := 15
  l := 431
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 637767766
  G := [0x4bf95]
  M := [0x35c5f]
  U := [0x128f8294d624baae39edf5a26830532c]
  V := [0x541da60d59c0d569792f8129630ff22]
  inv := [(3, [0x2e31f]), (5, [0xf])]

set_option maxRecDepth 100000 in
theorem n17_c15_431_ok : n17_chk n17_c15_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 433)`. -/
def n17_c15_433 : N17Cert where
  r := 15
  l := 433
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2539287824
  G := [0x1633a802c6]
  M := [0xd83180000]
  U := [0x4c5acda329166c8919c7ce16a6a5981a176365488730a2a3fc06fe7ead95445]
  V := [0x1de2f4f1418cfe908c1ddaa6b0f104f440395ca113424b7d34dd4d351c9a03d]
  inv := [(3, [0xd2]), (5, [0xad609aa56])]

set_option maxRecDepth 100000 in
theorem n17_c15_433_ok : n17_chk n17_c15_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 439)`. -/
def n17_c15_439 : N17Cert where
  r := 15
  l := 439
  f := 2
  K := 60
  k := 9
  s := 38
  mu := 626145574
  G := [0x41eab]
  M := [0x36c0f]
  U := [0xe0b3d2e89078391eacb7234885ab643]
  V := [0x36b9e5d9e71895c4b8ec362bb8c0e751]
  inv := [(3, [0xeb]), (5, [0xdb7a])]

set_option maxRecDepth 100000 in
theorem n17_c15_439_ok : n17_chk n17_c15_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 443)`. -/
def n17_c15_443 : N17Cert where
  r := 15
  l := 443
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2481967558
  G := [0x11dee6fe01]
  M := [0xdd0ec7a03]
  U := [0x8bc5e8001152ef69712ba61f7463390c3c3ace633325265075be17bd5aa358b]
  V := [0xcc968de2768eeb1723b939184d843c7706fcbd0b5402fb4c368872002d96b9b]
  inv := [(3, [0x5429f7513]), (5, [0xabcba5b55])]

set_option maxRecDepth 100000 in
theorem n17_c15_443_ok : n17_chk n17_c15_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 449)`. -/
def n17_c15_449 : N17Cert where
  r := 15
  l := 449
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1224400477
  G := [0x43201]
  M := [0x38019]
  U := [0x3504b5054eb4da7837c664a75c902ee0]
  V := [0x13d2a28ef5224331a815c48be2276bb5]
  inv := [(3, [0x28e2e]), (5, [0x32d68])]

set_option maxRecDepth 100000 in
theorem n17_c15_449_ok : n17_chk n17_c15_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 457)`. -/
def n17_c15_457 : N17Cert where
  r := 15
  l := 457
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2405933540
  G := [0x142d0c0285]
  M := [0xe42140000]
  U := [0x95a597eab64e156e60c7bc5093a9d339a699e3ae6bee3ac15f3c656ce896715]
  V := [0xd44fa80c4a3d85665cc42055b211b3da50d2429d8df3b5c1e247a4834c1df14]
  inv := [(3, [0x2c]), (5, [0x2d9da5b6d])]

set_option maxRecDepth 100000 in
theorem n17_c15_457_ok : n17_chk n17_c15_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 461)`. -/
def n17_c15_461 : N17Cert where
  r := 15
  l := 461
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1192528881
  G := [0x4b170]
  M := [0x39858]
  U := [0x2fac73221594bc84cd1a50d60c54c53e]
  V := [0x3535061f14938f44d39a90964250301c]
  inv := [(3, [0xeb33]), (5, [0x66])]

set_option maxRecDepth 100000 in
theorem n17_c15_461_ok : n17_chk n17_c15_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 463)`. -/
def n17_c15_463 : N17Cert where
  r := 15
  l := 463
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2374755136
  G := [0x10aee40215]
  M := [0xe70540000]
  U := [0x5ae973c58616d20c025567dcd6a229b60b98d0d8b0268cc17ae68d7125de24b]
  V := [0xa49e38267786c390b61accd202c7034cfcee26c2cc3798355295b01bbd25c8c]
  inv := [(3, [0xa1]), (5, [0xb9468c25c])]

set_option maxRecDepth 100000 in
theorem n17_c15_463_ok : n17_chk n17_c15_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 467)`. -/
def n17_c15_467 : N17Cert where
  r := 15
  l := 467
  f := 4
  K := 64
  k := 9
  s := 40
  mu := 2354414621
  G := [0x10f7476801]
  M := [0xe90784003]
  U := [0x18b8b4832c3af785c3cd6a4ee72ac1e622f63868c183f5c9ac80ab8eca2b41e]
  V := [0x9e59c6d1bb48e82e53aca71d0a3149e73dac323e7a00a3f8105c1c2571226ad]
  inv := [(3, [0xa1507a491]), (5, [0xb84ae556e])]

set_option maxRecDepth 100000 in
theorem n17_c15_467_ok : n17_chk n17_c15_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 479)`. -/
def n17_c15_479 : N17Cert where
  r := 15
  l := 479
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1147715687
  G := [0x48601]
  M := [0x3bc43]
  U := [0x29aea3119f71103cf1da7c5ca458a083]
  V := [0x364eabecd5f066632f55aeb276e28a9f]
  inv := [(3, [0x274dc]), (5, [0x62cc])]

set_option maxRecDepth 100000 in
theorem n17_c15_479_ok : n17_chk n17_c15_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 487)`. -/
def n17_c15_487 : N17Cert where
  r := 15
  l := 487
  f := 4
  K := 66
  k := 9
  s := 41
  mu := 4515448164
  G := [0x1743f802e8]
  M := [0xf33a00000]
  U := [0xf2bec762b637193d50c9b28d3758a769419a1766e5c7e92080f556748e6f030]
  V := [0x9d9c292c4ef73cc3c398470a105dd16c86104abad78ee3c92c18890a0277535]
  inv := [(3, [0x4d]), (5, [0x30ed12185])]

set_option maxRecDepth 100000 in
theorem n17_c15_487_ok : n17_chk n17_c15_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 491)`. -/
def n17_c15_491 : N17Cert where
  r := 15
  l := 491
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1119665609
  G := [0x4cb7d]
  M := [0x3d465]
  U := [0x36bac6012dc87b8d6ee6e40e365589f]
  V := [0xd6594349de9ea66878e884828a1becf]
  inv := [(3, [0x21b47]), (5, [0x177])]

set_option maxRecDepth 100000 in
theorem n17_c15_491_ok : n17_chk n17_c15_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 499)`. -/
def n17_c15_499 : N17Cert where
  r := 15
  l := 499
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1101715058
  G := [0x65b67]
  M := [0x3e52d]
  U := [0xcd21f383d7ceaa227d481092a0eab1]
  V := [0x2a59853f16a088aa87087e3abf2a6049]
  inv := [(3, [0x2e]), (5, [0x15de8])]

set_option maxRecDepth 100000 in
theorem n17_c15_499_ok : n17_chk n17_c15_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 503)`. -/
def n17_c15_503 : N17Cert where
  r := 15
  l := 503
  f := 4
  K := 66
  k := 9
  s := 41
  mu := 4371815618
  G := [0x1717d62801]
  M := [0xfb389c803]
  U := [0xb208e693a91f9c16858cf53a3c013e9594d46d95d864c3a05752670df58d53b]
  V := [0xe3d17757de605bed1c674031492460b638635d20731caf864f0091b5ea53fc7]
  inv := [(3, [0x2612fedab]), (5, [0x80bb5d8ff])]

set_option maxRecDepth 100000 in
theorem n17_c15_503_ok : n17_chk n17_c15_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 509)`. -/
def n17_c15_509 : N17Cert where
  r := 15
  l := 509
  f := 2
  K := 62
  k := 9
  s := 39
  mu := 1080070362
  G := [0x41a01]
  M := [0x3f80d]
  U := [0x1eddfa7309661f3abeda5c21e5cc74c0]
  V := [0x30470fd845f144112c1cce4afe2202f3]
  inv := [(3, [0x3d27c]), (5, [0x10451])]

set_option maxRecDepth 100000 in
theorem n17_c15_509_ok : n17_chk n17_c15_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 521)`. -/
def n17_c15_521 : N17Cert where
  r := 15
  l := 521
  f := 2
  K := 62
  k := 10
  s := 40
  mu := 2110387002
  G := [0x106468]
  M := [0x82019]
  U := [0x418665b8e6405654ede1225972c89d3c9dd]
  V := [0x488fa7d811500be4e15b09852519d754935]
  inv := [(3, [0x2115b]), (5, [0x1b2])]

set_option maxRecDepth 100000 in
theorem n17_c15_521_ok : n17_chk n17_c15_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 523)`. -/
def n17_c15_523 : N17Cert where
  r := 15
  l := 523
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 8409266752
  G := [0x10f1ce0043c]
  M := [0x8283c00000]
  U := [0x55e030889f49025520f732c11180c373d68208b04b8145105d32076668fa751717a158]
  V := [0x2544f1853f1111e2a5c71d0426f5963e9bc5499561513789c30956f654aa69d3a1f519]
  inv := [(3, [0xc2]), (5, [0x6880c51868])]

set_option maxRecDepth 100000 in
theorem n17_c15_523_ok : n17_chk n17_c15_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 541)`. -/
def n17_c15_541 : N17Cert where
  r := 15
  l := 541
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 1016184499
  G := [0x4ea]
  M := [0x21c]
  U := [0x7a204b527cb519c8a]
  V := [0x1a6794ff1c86821105]
  inv := [(3, [0xdf]), (5, [0x18d])]

set_option maxRecDepth 100000 in
theorem n17_c15_541_ok : n17_chk n17_c15_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 547)`. -/
def n17_c15_547 : N17Cert where
  r := 15
  l := 547
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 8040304408
  G := [0x10a1fa00428]
  M := [0x8882800000]
  U := [0x3128078214457a0014b4b1540311757a1c28db1791ff792117b20f82d99654e43b893]
  V := [0x24d7e5ed980258e605ba845e9578995fcef5e51a82212681550389c625885dd6c3fdc8]
  inv := [(3, [0xd]), (5, [0x1b40838db5])]

set_option maxRecDepth 100000 in
theorem n17_c15_547_ok : n17_chk n17_c15_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 557)`. -/
def n17_c15_557 : N17Cert where
  r := 15
  l := 557
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7895954239
  G := [0x128e2b62401]
  M := [0x8b0a329403]
  U := [0xfe037a92034d4e6cdea314fa040a6804c05e0f62c51e3608d345781cc7d1861729491]
  V := [0x5dd7107c2f2a1f6869564b1006edc36bdcd6d0a07d0cf7f93b332171e5895b10e749d2]
  inv := [(3, [0xdc368b1f6]), (5, [0x4b8d23452c])]

set_option maxRecDepth 100000 in
theorem n17_c15_557_ok : n17_chk n17_c15_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 563)`. -/
def n17_c15_563 : N17Cert where
  r := 15
  l := 563
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7811805526
  G := [0x10863184401]
  M := [0x8c82108c03]
  U := [0x7404789454410d7225b0624912fce8710d9508aa2281c54048710d97c1e6151975122e]
  V := [0x6ee226b58483051858c1325aa841270861c804d1358741804a6de0a231be06c11849d7]
  inv := [(3, [0x60d828c8b0]), (5, [0x36dd7758d9])]

set_option maxRecDepth 100000 in
theorem n17_c15_563_ok : n17_chk n17_c15_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 569)`. -/
def n17_c15_569 : N17Cert where
  r := 15
  l := 569
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3864715740
  G := [0x112001]
  M := [0x8e048]
  U := [0x65c4749c668da0d0c20933ce23bd74794bc]
  V := [0x8bdd4549151b1986b1da2b064878010449e]
  inv := [(3, [0x405b0]), (5, [0x7d04c])]

set_option maxRecDepth 100000 in
theorem n17_c15_569_ok : n17_chk n17_c15_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 571)`. -/
def n17_c15_571 : N17Cert where
  r := 15
  l := 571
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 962794771
  G := [0x445]
  M := [0x23a]
  U := [0xb03f87330cbc21d49]
  V := [0x12b8447752db1754a0]
  inv := [(3, [0x24]), (5, [0xfa])]

set_option maxRecDepth 100000 in
theorem n17_c15_571_ok : n17_chk n17_c15_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 577)`. -/
def n17_c15_577 : N17Cert where
  r := 15
  l := 577
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7622264318
  G := [0x13556b004d5]
  M := [0x900d500000]
  U := [0x5c1cf07599365f9075543c1ab3e61885a1663d7b181518a89f8fdaf7ec7f6fd143081f]
  V := [0x4c1e31e5a97bc9a0b87e56d15688e94d9f1724ad84958001428a9b10895319081500f2]
  inv := [(3, [0x107]), (5, [0x1cc9e615cd])]

set_option maxRecDepth 100000 in
theorem n17_c15_577_ok : n17_chk n17_c15_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 587)`. -/
def n17_c15_587 : N17Cert where
  r := 15
  l := 587
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7492413137
  G := [0x11124981801]
  M := [0x9284411803]
  U := [0x80623c6336a21f85c4a759775bde85f17c8e94a1b50a5244a8a09d614eb5c9df4e8a0]
  V := [0x244ea7f56f7bda361e0b09e1d10185859a7278fd19d1711dd11a0c2800de6d9fc191cb]
  inv := [(3, [0x36cda92970]), (5, [0x54c9f27951])]

set_option maxRecDepth 100000 in
theorem n17_c15_587_ok : n17_chk n17_c15_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 593)`. -/
def n17_c15_593 : N17Cert where
  r := 15
  l := 593
  f := 4
  K := 66
  k := 10
  s := 42
  mu := 7416604572
  G := [0x144e4f4f401]
  M := [0x9411345403]
  U := [0x1691d79d34810cc53492139b58a52c5f11a8999755507100e40c4aa385ad4583e1dd30]
  V := [0x2be3f039b44453c609190099b605fc7cc6718575410e15c90f0393e7e15122974448f7]
  inv := [(3, [0x489219412f]), (5, [0x101936483e])]

set_option maxRecDepth 100000 in
theorem n17_c15_593_ok : n17_chk n17_c15_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 599)`. -/
def n17_c15_599 : N17Cert where
  r := 15
  l := 599
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3671157355
  G := [0x12cc01]
  M := [0x958b3]
  U := [0x9461c6688b4f922275c0880130106e9484b]
  V := [0x5012910d304d94d168438e13e15d8c1340d]
  inv := [(3, [0x895b]), (5, [0x17c74])]

set_option maxRecDepth 100000 in
theorem n17_c15_599_ok : n17_chk n17_c15_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 601)`. -/
def n17_c15_601 : N17Cert where
  r := 15
  l := 601
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 914735132
  G := [0x425]
  M := [0x258]
  U := [0xdb8addc848d832a0c]
  V := [0x18a420505497e57605]
  inv := [(3, [0x188]), (5, [0xfb])]

set_option maxRecDepth 100000 in
theorem n17_c15_601_ok : n17_chk n17_c15_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 607)`. -/
def n17_c15_607 : N17Cert where
  r := 15
  l := 607
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 14491092294
  G := [0x13498c004d2]
  M := [0x978d200000]
  U := [0x7c0cc466072bcf85cc0e6e0436e10f4ee06370e3869ad7cd06829941707e6663c23554]
  V := [0x46e4675c6b432120b53c5f17b8c4891da37820126a06a3d1bb460472003f570c6401c4]
  inv := [(3, [0x110]), (5, [0x1e42a475e5])]

set_option maxRecDepth 100000 in
theorem n17_c15_607_ok : n17_chk n17_c15_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 613)`. -/
def n17_c15_613 : N17Cert where
  r := 15
  l := 613
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 14349254523
  G := [0x11062300441]
  M := [0x9904100000]
  U := [0x83e3a221658292a5824850a2016c633b8305907b4c5bd4358873654970787698943479]
  V := [0x7ad360f0692a22e38c1f11c75185011c4d818597910f46112b5b569929ec28601620b6]
  inv := [(3, [0x1ae]), (5, [0x7a80d5f47a])]

set_option maxRecDepth 100000 in
theorem n17_c15_613_ok : n17_chk n17_c15_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 617)`. -/
def n17_c15_617 : N17Cert where
  r := 15
  l := 617
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 14256228562
  G := [0x12326777001]
  M := [0x9a08c23803]
  U := [0x6a661016260b01f3fe415f1a98145e16905224209182989dfb3c847801c5379d9100b4]
  V := [0x199961800c088fd315446b9eb7782c9807b7bc61008707912b2b60f6010402c780f93f]
  inv := [(3, [0x3f4fc9a16c]), (5, [0x749c7719d0])]

set_option maxRecDepth 100000 in
theorem n17_c15_617_ok : n17_chk n17_c15_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 619)`. -/
def n17_c15_619 : N17Cert where
  r := 15
  l := 619
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3552541609
  G := [0x14a56e]
  M := [0x9a929]
  U := [0xe12a079b98162c12262401de6851763ce9]
  V := [0x8898d75e4910a0b731967a9488e87e82d3e]
  inv := [(3, [0x122]), (5, [0x71c60])]

set_option maxRecDepth 100000 in
theorem n17_c15_619_ok : n17_chk n17_c15_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 631)`. -/
def n17_c15_631 : N17Cert where
  r := 15
  l := 631
  f := 1
  K := 60
  k := 10
  s := 39
  mu := 871245347
  G := [0x445]
  M := [0x276]
  U := [0x113358bd248cb17262]
  V := [0xd017953306114118c]
  inv := [(3, [0xe]), (5, [0x1e7])]

set_option maxRecDepth 100000 in
theorem n17_c15_631_ok : n17_chk n17_c15_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 641)`. -/
def n17_c15_641 : N17Cert where
  r := 15
  l := 641
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3430613504
  G := [0x159613]
  M := [0xa0165]
  U := [0x4b84b17c628c126821f4085a346a417ccfa]
  V := [0x41d4d5d0c979c021908a939c39ccfa458af]
  inv := [(3, [0x645ab]), (5, [0xe6])]

set_option maxRecDepth 100000 in
theorem n17_c15_641_ok : n17_chk n17_c15_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 643)`. -/
def n17_c15_643 : N17Cert where
  r := 15
  l := 643
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 13679771419
  G := [0x12c5d1004b1]
  M := [0xa08b100000]
  U := [0x851d1752440a8885a193312421b85411d3b834a42e62022a6076cb9125ee360da0a87b]
  V := [0xe9d046041611fb4b6237a4676121e459e8144164ec0c2b5767ecf683e10384ae9e433]
  inv := [(3, [0x111]), (5, [0x808a489880])]

set_option maxRecDepth 100000 in
theorem n17_c15_643_ok : n17_chk n17_c15_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 647)`. -/
def n17_c15_647 : N17Cert where
  r := 15
  l := 647
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 13595197871
  G := [0x138e8568c01]
  M := [0xa18e339403]
  U := [0x25cb59cca17fe7f421c92008b82d891f5284b1aca081440969021d79fa382257f70206]
  V := [0x33d05049fd9cd4a931843394e20d7a165995599a485ac6d1193d23275a4c2cc9574dbd]
  inv := [(3, [0x49123a1963]), (5, [0x9688922258])]

set_option maxRecDepth 100000 in
theorem n17_c15_647_ok : n17_chk n17_c15_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 653)`. -/
def n17_c15_653 : N17Cert where
  r := 15
  l := 653
  f := 4
  K := 68
  k := 10
  s := 43
  mu := 13470280280
  G := [0x11628b8d001]
  M := [0xa305816803]
  U := [0x370df068b73d607854d54e28c3083182411020a744a2684dea104751a9298c86e0119b]
  V := [0x2959d0506b459454cdc42846605463355552909457a58641e337405458cf9902b10501]
  inv := [(3, [0x781da326f]), (5, [0x3d2408fcf2])]

set_option maxRecDepth 100000 in
theorem n17_c15_653_ok : n17_chk n17_c15_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 659)`. -/
def n17_c15_659 : N17Cert where
  r := 15
  l := 659
  f := 2
  K := 64
  k := 10
  s := 41
  mu := 3336909341
  G := [0x13b401]
  M := [0xa48ed]
  U := [0x20c581605488e2c4fdb32d50d87a80654f6]
  V := [0xa1085a4682340f56485e390ca8f9ff18922]
  inv := [(3, [0x5e049]), (5, [0xa3e02])]

set_option maxRecDepth 100000 in
theorem n17_c15_659_ok : n17_chk n17_c15_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 661)`. -/
def n17_c15_661 : N17Cert where
  r := 15
  l := 661
  f := 1
  K := 62
  k := 10
  s := 40
  mu := 1663406397
  G := [0x437]
  M := [0x294]
  U := [0x12f79e029441088d0b]
  V := [0x28a4ed680a9bc76956]
  inv := [(3, [0x21b]), (5, [0xac])]

set_option maxRecDepth 100000 in
theorem n17_c15_661_ok : n17_chk n17_c15_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 3)`. -/
def n17_c17_3 : N17Cert where
  r := 17
  l := 3
  f := 16
  K := 26
  k := 2
  s := 14
  mu := 5462
  G := [0x155555555]
  M := [0x90000000]
  U := [0x240a621050499209450a94981490512512219064a1a904152a66542912201281]
  V := [0x46560254a9295566aa258a9a402404a0260aa054106a480450a8aa00a68458aa]
  inv := [(17, [0x61861861])]

set_option maxRecDepth 100000 in
theorem n17_c17_3_ok : n17_chk n17_c17_3 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 5)`. -/
def n17_c17_5 : N17Cert where
  r := 17
  l := 5
  f := 16
  K := 32
  k := 3
  s := 18
  mu := 52429
  G := [0x1249249249249]
  M := [0x840000000000]
  U := [
    0x11c0da,
    0x2825130218a446209461c6924e345b4134200d944c2212e441970b25c8426cc90049390c51a11402171925a44b]
  V := [
    0x45231b,
    0x82048b8d14e26d408405389b89c20445010a8421006c02434814927198c86c170070a10472346262129c2c924a]
  inv := [(17, [0x50b0a16142c2])]

set_option maxRecDepth 100000 in
theorem n17_c17_5_ok : n17_chk n17_c17_5 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 7)`. -/
def n17_c17_7 : N17Cert where
  r := 17
  l := 7
  f := 16
  K := 34
  k := 3
  s := 19
  mu := 74899
  G := [0x1249249249249]
  M := [0xc40000000000]
  U := [
    0x8a5343,
    0xb88a8bb13c88d63520aa8b6098c4e5046d7192d19a95491e06e1285aeba0d196dda6395584e123c5ad35b4b476]
  V := [
    0x8822d4,
    0xea6acd86af389644b68c8ce11ad26d42222741a1a44a0c570e21a89660609ac748c8b9e4f447052519c5a57a6]
  inv := [(17, [0x53174298ba14])]

set_option maxRecDepth 100000 in
theorem n17_c17_7_ok : n17_chk n17_c17_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 11)`. -/
def n17_c17_11 : N17Cert where
  r := 17
  l := 11
  f := 16
  K := 40
  k := 4
  s := 23
  mu := 762601
  G := [0x11111111111111111]
  M := [0xa100000000000000]
  U := [
    0x5448aa56687466960754868723a66355869a89,
    0xa3a0a30a67576a557a287a639330913381071253a19a911191945487847a244384884489953820685a910313a6]
  V := [
    0x4a767662700690625a106a66a91a750a562739,
    0x1445868881709284910a97282a433719869a90684958328306a55196958586a85969909691a491111007825253]
  inv := [(17, [0x97531a8642097531])]

set_option maxRecDepth 100000 in
theorem n17_c17_11_ok : n17_chk n17_c17_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 13)`. -/
def n17_c17_13 : N17Cert where
  r := 17
  l := 13
  f := 4
  K := 34
  k := 4
  s := 20
  mu := 80660
  G := [0x12521]
  M := [0xc213]
  U := [0x90089539b86457a867bc425477740186]
  V := [0x842a00a299188c5a38c8956005ba30c6]
  inv := [(17, [0x7845])]

set_option maxRecDepth 100000 in
theorem n17_c17_13_ok : n17_chk n17_c17_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 19)`. -/
def n17_c17_19 : N17Cert where
  r := 17
  l := 19
  f := 8
  K := 40
  k := 5
  s := 24
  mu := 883012
  G := [0x13a54f524e1]
  M := [0x91e3242c22]
  U := [
    0x49ca2548273b422181621aa0771c50549c64484c90585834c6944e44a48080e0f6b203901b0111cd]
  V := [
    0x23189428261b4522c02e4a1c58c5c02bc8840e0c634a3940c9420ab04952725c440ccc70d8c58511]
  inv := [(17, [0x5b20c308c7])]

set_option maxRecDepth 100000 in
theorem n17_c17_19_ok : n17_chk n17_c17_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 23)`. -/
def n17_c17_23 : N17Cert where
  r := 17
  l := 23
  f := 16
  K := 46
  k := 5
  s := 27
  mu := 5835554
  G := [0x108421084210842108421]
  M := [0xb0400000000000000000]
  U := [
    0x1a45304e558bea42d96722e0d43a296a2a22a9c9a24e57a4d1839848c53578d251b90d,
    0x1a109a24c969811952a65a2c8b4a2b0b067aa6282b1cf19a4c385e56b527a40a809ce409a26140c29329201051]
  V := [
    0x11049ac0cb31e70b50b32be864acf43da4f6aa06731d220112acd060108f0180f4268f,
    0x620c84c6633ba5421a004ce608bea83d0a221c765d40a54dea63e242d593350605cea032cb5734f420da52a6cb]
  inv := [(17, [0x22190a04a96c6a2329d2])]

set_option maxRecDepth 100000 in
theorem n17_c17_23_ok : n17_chk n17_c17_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 31)`. -/
def n17_c17_31 : N17Cert where
  r := 17
  l := 31
  f := 16
  K := 48
  k := 5
  s := 28
  mu := 8659209
  G := [0x108421084210842108421]
  M := [0xf0400000000000000000]
  U := [
    0x80bbe26b0bd56f392d0a2fa2aef6465b16c5b224ed725d2fce074aef3e722e1cfce4e5,
    0x14da9f1f205e34bda955f71d7a9b8678bcc49882e25161f887eb7ce425973ee0da5e6f21f6f76c67ee039e1dfe]
  V := [
    0xbf4dd54233b3a3650098c338c8453821886162ada5fd3f22481b821be699e7a07e86bb,
    0x296bd0ab0ff4f705912c2234793129109c0771870ee492a1e915e293976d04944f16cd8c579dab8736e0cf7641]
  inv := [(17, [0xa27b23ee05cb877606aa])]

set_option maxRecDepth 100000 in
theorem n17_c17_31_ok : n17_chk n17_c17_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 37)`. -/
def n17_c17_37 : N17Cert where
  r := 17
  l := 37
  f := 16
  K := 50
  k := 6
  s := 30
  mu := 29020050
  G := [0x1041041041041041041041041]
  M := [0x901000000000000000000000]
  U := [
    0x7d28047cb608,
    0x23881087080600e18c560f49071b28b1e088058c4e061319788b7e070c69c6e14de6c842420a3145105e0611,
    0x19f8603c88a40c911e7dc80c35c6901645a18148c878588d1914c08da52439180b30554024664630f50958a683]
  V := [
    0x7220c52dd89b,
    0x4148c85cd5e109b1968048614488e41488c690f10f8098587d03218d42144594962495421a04056088548165dc,
    0x25e0e214d1166965d445176105d10d28a19a7110da6821607cf7a124d8e349120591d05441575181615134a687]
  inv := [(17, [0x35a08f70445e193808562297])]

set_option maxRecDepth 100000 in
theorem n17_c17_37_ok : n17_chk n17_c17_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 41)`. -/
def n17_c17_41 : N17Cert where
  r := 17
  l := 41
  f := 16
  K := 52
  k := 6
  s := 31
  mu := 52377650
  G := [0x1041041041041041041041041]
  M := [0xa01000000000000000000000]
  U := [
    0x807026095712,
    0x6238345c29304174860e6885ce9cf7131517206e86d85859857e499729331a752447815542997726267a05a18,
    0x272967044092d75039d27cc60e7c51409c19578539a60e145c5990195dd01069670794e39450c6864494c415f]
  V := [
    0x4c83a4668397,
    0x2473816c754970c6e8621466287a041a595f4c660929f4017416450662d58616ce1165da3c49e291c50f940713,
    0x95f54d9508870e62020880a840188600870430a3c515c4871d97167d03d17811cd86009374c14f1192d35dd190]
  inv := [(17, [0x3189074df08e6a625584441c])]

set_option maxRecDepth 100000 in
theorem n17_c17_41_ok : n17_chk n17_c17_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 43)`. -/
def n17_c17_43 : N17Cert where
  r := 17
  l := 43
  f := 8
  K := 48
  k := 6
  s := 29
  mu := 12485371
  G := [0x128c35534c281]
  M := [0xa8aa6a2e0042]
  U := [
    0xc690e,
    0x95b7a14cc91b8933440da29686519a61438b61d91a59a26049510a00015420708b0e12004264098142488e34a8]
  V := [
    0x89411,
    0x2597da1a1a4b385aaa3d732059b1a396529796a21191f2133c989151b11a6411163511c891951d66708638e889]
  inv := [(17, [0x197241a614e4])]

set_option maxRecDepth 100000 in
theorem n17_c17_43_ok : n17_chk n17_c17_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 47)`. -/
def n17_c17_47 : N17Cert where
  r := 17
  l := 47
  f := 4
  K := 44
  k := 6
  s := 27
  mu := 2855697
  G := [0x12d62c1]
  M := [0xb8ba8c]
  U := [0x18f6285aa54d6c88116cbb2472a36a54b4dd94bac7ba8828]
  V := [0x15a5a075528430884ea1aa903671873e4b92314217347617]
  inv := [(17, [0x4c8ad])]

set_option maxRecDepth 100000 in
theorem n17_c17_47_ok : n17_chk n17_c17_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 53)`. -/
def n17_c17_53 : N17Cert where
  r := 17
  l := 53
  f := 8
  K := 50
  k := 6
  s := 30
  mu := 20259280
  G := [0x12cd39738d2c1]
  M := [0xd0bcf4329042]
  U := [
    0x202422,
    0xb33a031e0d00698a2c6ad22cc05cb230145f8f036c9962999b3a68618a47d07acc7a05ec1a0a809e12976423e2]
  V := [
    0xcc47de,
    0x9508c4ae4448aa11836067c986198c2e77d73e8241249c6b18a28b827716ac992e003cd6711b67ca43445659e2]
  inv := [(17, [0x80d15d5ef9d4])]

set_option maxRecDepth 100000 in
theorem n17_c17_53_ok : n17_chk n17_c17_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 59)`. -/
def n17_c17_59 : N17Cert where
  r := 17
  l := 59
  f := 8
  K := 50
  k := 6
  s := 30
  mu := 18199014
  G := [0x14124e14d2401]
  M := [0xe90e7a46a042]
  U := [
    0xa5376f,
    0x4cd6da3500773217a6c1440be32718a0ce256f5d74392df570ac111d7506ea0814796b524a954e1864210c2555]
  V := [
    0x8f545b,
    0x95d8a9ca868a7900246580da87a6a881ab29a2ad65b533c882e17ab314a3bd7895381468349e03d571e552e301]
  inv := [(17, [0xa704df6e7291])]

set_option maxRecDepth 100000 in
theorem n17_c17_59_ok : n17_chk n17_c17_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 61)`. -/
def n17_c17_61 : N17Cert where
  r := 17
  l := 61
  f := 16
  K := 54
  k := 6
  s := 32
  mu := 70409300
  G := [0x1041041041041041041041041]
  M := [0xf01000000000000000000000]
  U := [
    0x1c39e96a2154,
    0xafcf3c59368e553ed0a0920816622782fb1b0d1a60a4d299c31daecb8ca7e999fba8326e5ce8294a966d743a9c,
    0xcec86936892832de11495c47d7407d22ecde9e6407a49c7ec4bd7830cc8760c6f2dc1701a138d8551699ed814]
  V := [
    0x15b7aa20386e,
    0x5b16943b108087896ede30793c911d9fbd58af1ddbb5469cd4194e761434da3da5527ca78929067a8a5eae3163,
    0x238063362ee1b434756eb16da6255f66c7455591923802711ba5d255fa5ed2c288b8c6736e2a4c8a248f487233]
  inv := [(17, [0xad91f280ee67543b9c2b58d1])]

set_option maxRecDepth 100000 in
theorem n17_c17_61_ok : n17_chk n17_c17_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 67)`. -/
def n17_c17_67 : N17Cert where
  r := 17
  l := 67
  f := 2
  K := 44
  k := 7
  s := 28
  mu := 4006500
  G := [0x4201]
  M := [0x2104]
  U := [0xcb56a4624cea572bca2e3c2e092]
  V := [0x5ab04a300cc6be1701a2f4b01f32]
  inv := [(17, [0x5b7])]

set_option maxRecDepth 100000 in
theorem n17_c17_67_ok : n17_chk n17_c17_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 71)`. -/
def n17_c17_71 : N17Cert where
  r := 17
  l := 71
  f := 16
  K := 56
  k := 7
  s := 34
  mu := 241969989
  G := [0x10204081020408102040810204081]
  M := [0x8c04000000000000000000000000]
  U := [
    0x10a02215a6e21b8d1910634e583976a02a054ada1760,
    0xa8d105c5df375c10d295ab02bb76d5d1056c1dc13ac1523864d8b90e5050910ddd0c14b009f322e2844aa592a1,
    0xde31a2c6449906c0a361845f3e4235f0b37093275ec01b6200e3257644d9e20cd2bd4ca91247ebde8a882ce87]
  V := [
    0x588a328123021606209464708607328119e2e557be68,
    0x14712531159774addba42050c6565d4a53869cbe4c54d405edd9341c9c5162f0d2bf36340354601a015ea83ac3,
    0xcb424422dc0b5009df063a40b836c3c22b581a2c06ef6190349dc03886dc4672ddfb138a85a2829203d18b83a4]
  inv := [(17, [0x32c821d6c210ba1895f105308a2d])]

set_option maxRecDepth 100000 in
theorem n17_c17_71_ok : n17_chk n17_c17_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 73)`. -/
def n17_c17_73 : N17Cert where
  r := 17
  l := 73
  f := 16
  K := 56
  k := 7
  s := 34
  mu := 235340674
  G := [0x10204081020408102040810204081]
  M := [0x9004000000000000000000000000]
  U := [
    0x68fc9bb6afc40f02cd1380319b327c92410349982726,
    0x3472676f08b38a6db12086833c76ecc16826c0ab848949354f83aa6281e167add00e3a880c46c6a4163ad4e482,
    0x45dd95728d6975ea01926c44caf860929752c9cac4cd83ab3c01eb76ebdf0144106b308a5da910ed03a548968d]
  V := [
    0x3eddbc088fc329520242b2ce203d10a44812ac18047a,
    0xf943c227d6bc5d11cac081242e60c56a884f03220a5d0aa7a407a938c981f88f9c866b18990465859e5e844a95,
    0x8ccf0f4c6ce8e10961a972da43b40bc19d60f1cbb0c3c49e411d528823d3344029b956304d331caca3888c84a0]
  inv := [(17, [0x3cf08af088a015662134432dc62a])]

set_option maxRecDepth 100000 in
theorem n17_c17_73_ok : n17_chk n17_c17_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 79)`. -/
def n17_c17_79 : N17Cert where
  r := 17
  l := 79
  f := 16
  K := 56
  k := 7
  s := 34
  mu := 217466699
  G := [0x10204081020408102040810204081]
  M := [0x9c04000000000000000000000000]
  U := [
    0x7289fc41e0421108102bd8ea10307c010195630ec906,
    0xa830c0c3811e42510b81b2c6ae4d04d8b3c11fba6c3268015065819ab44cb4d0ce247c1d09f9064f8c5d2933d6,
    0x494eb938bd8157088a0140e07399a20e1a312dd3b0cc993b7ae1e8b3a8d6464f1d2c428ae4858c61b907e14548]
  V := [
    0xaf0ac1524a0b42c99a2270e229588d9fb33888cae75,
    0x193312070219907e6041934a4d7b34c9e6a3894b149e14590b5eb69b1d597232623732397ad612134432417853,
    0x119fce3e0c5957a3d2402d2561274e0d8e7c862ae907198b7e4d21f54a1c3c4b35fcc26304a06665e0c5e51bc5]
  inv := [(17, [0x82cd2971329e2e40482456ea4d8d])]

set_option maxRecDepth 100000 in
theorem n17_c17_79_ok : n17_chk n17_c17_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 83)`. -/
def n17_c17_83 : N17Cert where
  r := 17
  l := 83
  f := 8
  K := 54
  k := 7
  s := 33
  mu := 103493188
  G := [0x14a9d44b509d281]
  M := [0xa4968d24cb4082]
  U := [
    0x571dbb818aa4af085dc8a9,
    0x6221150434a853cca5c4224823d541a1c57c4830f40b842e80594b44ca170476f603b145600d7cb0bc3772233f]
  V := [
    0x566a1939f1cbc89ce8c086,
    0x1192ae5715f4864d44832015d897419c9e625d2096c2a1862abda9b410c8246ab62115eb42270e1d0d284bcf98]
  inv := [(17, [0x82fccb43ce4991])]

set_option maxRecDepth 100000 in
theorem n17_c17_83_ok : n17_chk n17_c17_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 89)`. -/
def n17_c17_89 : N17Cert where
  r := 17
  l := 89
  f := 4
  K := 50
  k := 7
  s := 31
  mu := 24129030
  G := [0x10ac0281]
  M := [0xb014b86]
  U := [0x175d4c36ed16344a1e00e3468533a01654a984ce326009e46713299f]
  V := [0x327a73f54960b4524640b12d23b1147924f5552a0b4470d977d55920]
  inv := [(17, [0x574042d])]

set_option maxRecDepth 100000 in
theorem n17_c17_89_ok : n17_chk n17_c17_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 97)`. -/
def n17_c17_97 : N17Cert where
  r := 17
  l := 97
  f := 16
  K := 58
  k := 7
  s := 35
  mu := 354224107
  G := [0x10204081020408102040810204081]
  M := [0xc004000000000000000000000000]
  U := [
    0x1c728ce716aabb96ae8ce0b78ba950665c6b8940c318,
    0x1140c36293c6b1091b2913863a9a75e129160a565180bb2a650d4e607ec3d68ceca92e44de09b30c5d045cbae9,
    0x6c6356bc0521b3b4059a9142ea39e08eb734f49c906b6faa9ecb03c8648754602a70cace1dc922d4c49a446a39]
  V := [
    0x4f25394540ebba38021b6949045f8f79dd8769eddb01,
    0x6eb95ac9c4439ce05104d5eb829825aa2907184206d660a14302c89b30acf0b80fc554e2416292ca950cb5aa52,
    0x4c4059977e62cb76dbbc71183283e0d782888efcc4a0ed4e1c5eb0c1ec8e822e585d47f6d2ccb40ee126ace9c1]
  inv := [(17, [0x7246522b6cc5c439556857c5a7a7])]

set_option maxRecDepth 100000 in
theorem n17_c17_97_ok : n17_chk n17_c17_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 101)`. -/
def n17_c17_101 : N17Cert where
  r := 17
  l := 101
  f := 2
  K := 48
  k := 7
  s := 30
  mu := 10631108
  G := [0x4401]
  M := [0x3208]
  U := [0x9d8281c997c1153b61ecd7574ed2]
  V := [0xa78d32ec31c6bfbc622a8b678d1f]
  inv := [(17, [0x55a])]

set_option maxRecDepth 100000 in
theorem n17_c17_101_ok : n17_chk n17_c17_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 103)`. -/
def n17_c17_103 : N17Cert where
  r := 17
  l := 103
  f := 1
  K := 46
  k := 7
  s := 29
  mu := 5212339
  G := [0x83]
  M := [0x66]
  U := [0xa14e83e1d45582]
  V := [0x3b4e7cb122b215]
  inv := [(17, [0x4d])]

set_option maxRecDepth 100000 in
theorem n17_c17_103_ok : n17_chk n17_c17_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 107)`. -/
def n17_c17_107 : N17Cert where
  r := 17
  l := 107
  f := 16
  K := 60
  k := 7
  s := 36
  mu := 642238101
  G := [0x10204081020408102040810204081]
  M := [0xd404000000000000000000000000]
  U := [
    0x19796900321d6453005cc0ed25c26501db7542e48334,
    0x5ed90d216c519e452819e51333599123b80d23b4c70d68434ce51f68549af822695d70b07bba0c4db9c0deb601,
    0xe24c9e153e79288985c25e0d45f92e94b1c4ded4900794acd50434a10f748a2d73512c8be144878509cd19494b]
  V := [
    0x9d7268d2430f199590d64cf9e635a2f5531af599d9af,
    0x45aa1770ec0d29096d5c15f2e309893834aa4a90814c58458958acc361d6a08af2102b396df941a3091a410dcc,
    0xe84a03a4c8c5a20213c3c0b1d08608c2c11b562271ece1d4a0e61541e6195a5a95dc1a450e1e8cde41a44e1b46]
  inv := [(17, [0x5960cc50ccaf1f9631c644b4493e])]

set_option maxRecDepth 100000 in
theorem n17_c17_107_ok : n17_chk n17_c17_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 109)`. -/
def n17_c17_109 : N17Cert where
  r := 17
  l := 109
  f := 16
  K := 60
  k := 7
  s := 36
  mu := 630453916
  G := [0x10204081020408102040810204081]
  M := [0xd804000000000000000000000000]
  U := [
    0x5d05f3eae1a5b760f8ead3c2834230ac9e98ee590413,
    0x1e7ce74968bb51b1a0a14d98588622c17442a1ce48a0f48c05d52a99563d5301a814739d188b8c51ea1175fb74,
    0x91c133d7223662f1db1652f9f0d3b5dfd62c087572648005d8cb65e7b8938fd074928b4c21681e85bab840a23e]
  V := [
    0x470e05848b86b21c8038e56e24dc28d1aec32feb15a6,
    0x41e2d078c64a86c44464f4199b2d0254824bdbd5a889284c1113d4176196b412d8bd54ccb1b790219784b33399,
    0xca2608b2def4724b97b6933a2c9917ef0f04f2fd680e438f88cd10f3b9e7bb580aba4675878f2b468aa7881d50]
  inv := [(17, [0x4103013674c3268d98cb9b23164c])]

set_option maxRecDepth 100000 in
theorem n17_c17_109_ok : n17_chk n17_c17_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 113)`. -/
def n17_c17_113 : N17Cert where
  r := 17
  l := 113
  f := 16
  K := 60
  k := 7
  s := 36
  mu := 608136963
  G := [0x10204081020408102040810204081]
  M := [0xe004000000000000000000000000]
  U := [
    0x1095ed7141525e8fb672e2b4e159224f327cf19092de,
    0x6cd641edf4df89554aed8a0983893d8866a6a08a674458fb361c810abcb3528c6d83bd19dda32a5fbbdf63788c,
    0xd22fab2d45a4f68f77c64eb1b30e0fe526ad65bdb3355113b4c6b6b24f698c0ba5d8ed4a569b094012f8ae265e]
  V := [
    0x2c137aad7be9190c6e5cacb95032afb7497997780777,
    0x8ed1beab5a20a7a714989df9f21417c6878113b8738a01dc7115c35b42c70c1528b287100c2d119eb0a161189,
    0x979cd30c5b5609a1e289910c124d69294f949909262ba59e8c69f942ca664f84cc917384e7e48949a519f31dcf]
  inv := [(17, [0xbb25aa11baab425c683639eed393])]

set_option maxRecDepth 100000 in
theorem n17_c17_113_ok : n17_chk n17_c17_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 127)`. -/
def n17_c17_127 : N17Cert where
  r := 17
  l := 127
  f := 8
  K := 58
  k := 7
  s := 35
  mu := 270549122
  G := [0x174f1ef57af1d01]
  M := [0xfcebefe7710082]
  U := [
    0xf555d9df6852c9e0958fd9,
    0x28dcbecd5a5a16844026ba70857db9d3f76cada610126fefdbdbbfd8b314430f20cfd4dccf97cbac6ee951678e]
  V := [
    0x32da15d935e9375ba16302,
    0xb5ccfa336cb1b28d5ad3fddea36fdd7c6a089f29a63b9c9d0ebd9d904f84cfdfec5592321b0a2f98bc891ab1fc]
  inv := [(17, [0x5219a8ee127c55])]

set_option maxRecDepth 100000 in
theorem n17_c17_127_ok : n17_chk n17_c17_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 131)`. -/
def n17_c17_131 : N17Cert where
  r := 17
  l := 131
  f := 16
  K := 62
  k := 8
  s := 38
  mu := 2098304634
  G := [0x101010101010101010101010101010101]
  M := [0x82010000000000000000000000000000]
  U := [
    0x58053c26721e44143e1e404363246e51173106205a7f12815924800460057079355927145247,
    0x50626b523a1147216a7a7c28547c2e2e552881773a7b672c4627031a641c353f5135072c1d6c064370456c7a07,
    0x5c1078117c5357591a1f731431146b5a696b284a73061e2e6f5a5b08027c77543b68382c5e32600b55801e0841]
  V := [
    0x80111f6858494f4729351a5f64806570195d606a5a275d0f7422346b09335d2d2f6f194e6e4d,
    0x95e4147195f22561f37621d1a7317046c4b680a81077e3c7d2a6226594f505a16010c694f1e140d413570324e,
    0x7e76365e5d0c333a78305603645e446b425b79670c7c0c4156370d5358523d1f2c5d0f083f374029471c0f4b0a]
  inv := [(17, [0x4d17642e7b450f5c26733d07541e6b35])]

set_option maxRecDepth 100000 in
theorem n17_c17_131_ok : n17_chk n17_c17_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 137)`. -/
def n17_c17_137 : N17Cert where
  r := 17
  l := 137
  f := 1
  K := 48
  k := 8
  s := 31
  mu := 15675064
  G := [0x104]
  M := [0x88]
  U := [0x3e698030243b2e4c]
  V := [0x2c8160708400504e]
  inv := [(17, [0x52])]

set_option maxRecDepth 100000 in
theorem n17_c17_137_ok : n17_chk n17_c17_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 139)`. -/
def n17_c17_139 : N17Cert where
  r := 17
  l := 139
  f := 16
  K := 62
  k := 8
  s := 38
  mu := 1977538899
  G := [0x101010101010101010101010101010101]
  M := [0x8a010000000000000000000000000000]
  U := [
    0x681606307868413e094d457b35416f6d162d1e6f14152b3e01784a220f5f1b533b7c574d1d70,
    0x1d58582c0333141f2a812716246b183c2986134f2f0c224d356f29635c675e841f1a183a7f627f883947215919,
    0x431458837e1b7d346e1a597e3b52694c222528343b1b1c55034c3f821108897f7b28864c150f2c1d393221125b]
  V := [
    0xc20205e5d435a063b6238587212180127195b3b51675c444f2526744c44671e3f34113c0c41,
    0x7d05804141861d34787d7f611f1918586d3d564d163d032f7d0d506b46656d274366437172652e4a6a714b5068,
    0x1480338392547164441433f086b774f1029442b42406a8458265462736a512d281552395d746b7b6551557d59]
  inv := [(17, [0x316208396a10417218497a2051822859])]

set_option maxRecDepth 100000 in
theorem n17_c17_139_ok : n17_chk n17_c17_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 149)`. -/
def n17_c17_149 : N17Cert where
  r := 17
  l := 149
  f := 4
  K := 54
  k := 8
  s := 34
  mu := 115301136
  G := [0x11e4b1e01]
  M := [0x941e451f]
  U := [0x3b3a8a262d5d2b2c69838c536d025c38708e262d3c1a555f3931026e8641355a]
  V := [0x39897701723c6f8777088b624690663f0b62708b22812b6305643f73653e8466]
  inv := [(17, [0x570f853d])]

set_option maxRecDepth 100000 in
theorem n17_c17_149_ok : n17_chk n17_c17_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 151)`. -/
def n17_c17_151 : N17Cert where
  r := 17
  l := 151
  f := 8
  K := 58
  k := 8
  s := 36
  mu := 455095873
  G := [0x11214152515141201]
  M := [0x9612959613840102]
  U := [
    0x64317d44104a172a3f1a7b5427005769796d90,
    0x2d04188c1c857b3a7b28838d7a1713969595211c54228d2c8420333d1b1c4f5944554e362e19343e4e943a1129]
  V := [
    0x87221a267e6f30822e03322a384d128b0f483e,
    0x23732e1d92248f4657665d6f7c021a6f7932863f376a7131558677457f78903b12440a043750897e2d4a007a14]
  inv := [(17, [0x1916458d0951807d])]

set_option maxRecDepth 100000 in
theorem n17_c17_151_ok : n17_chk n17_c17_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 157)`. -/
def n17_c17_157 : N17Cert where
  r := 17
  l := 157
  f := 4
  K := 56
  k := 8
  s := 35
  mu := 218851837
  G := [0x1145e1401]
  M := [0x9c140815]
  U := [0x21571e57262b7d5f7961488066041c576e056f8b7a8a02993e5f084e6a412714]
  V := [0x6e183b89085d4f901708661533780a1e2c59065617261a3b8a235b387f005675]
  inv := [(17, [0xf019b8d])]

set_option maxRecDepth 100000 in
theorem n17_c17_157_ok : n17_chk n17_c17_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 163)`. -/
def n17_c17_163 : N17Cert where
  r := 17
  l := 163
  f := 16
  K := 64
  k := 8
  s := 39
  mu := 3372735055
  G := [0x101010101010101010101010101010101]
  M := [0xa2010000000000000000000000000000]
  U := [
    0x8443018b87619d908d360c272f9f4601555f8c5d326e914b73786320a2606613791e89052a0d,
    0x334974918d063e682d099a729634184a6f265928838e5e6c10517e7136717f802d3c58502460209b1b5403143f,
    0x9f21a211328c0c22858e17412e7e9b1c89517800689086959d749d67910c00136b5c4a564435097a4e52454b78]
  V := [
    0x26290b6c2c033f5d4c57815e5aa1549b3e5b0f87030419603e679e17099729748ea221657483,
    0x5e47484e9d5f988b9806819e1c129679102a4f868796440a113a823e9f976f4b1b9d109f5558276f2401002f1f,
    0x81a80193758683e14006867155a602a4534203d9b26158897128550158147473e563c1d1f51800327a2472e06]
  inv := [(17, [0x734313865626996939097c4c1c8f5f2f])]

set_option maxRecDepth 100000 in
theorem n17_c17_163_ok : n17_chk n17_c17_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 167)`. -/
def n17_c17_167 : N17Cert where
  r := 17
  l := 167
  f := 16
  K := 64
  k := 8
  s := 39
  mu := 3291950982
  G := [0x101010101010101010101010101010101]
  M := [0xa6010000000000000000000000000000]
  U := [
    0x4682715d0c53883e92648d5741a13f844c18a6770096903746a33818944569205330982ea546,
    0x864c00482f3338494c1e264a6704195a980f33264e2d692c9d92086d602d7842853d392e3c50522a90469b022c,
    0x19a551138b72a32c673978676b08678b206a377533396c1f7a1d0a0765a6121c45a19e6a189574682c39693f3a]
  V := [
    0x4b5c2c1a96078a61888898471f6b65842085924910910ba1162d615c0d5e7284784950972f07,
    0x3461a674224f7c7a9b423d85a4679246940a1809727e24a5504204a69a765f12431c16449a2a405e7e340a470c,
    0x769e379f271b5d191b2e915f5b07436b2b158674291b3b7231279e6978692085246c45571a585e6194099b791d]
  inv := [(17, [0x6c319d622793581d894e137f4409753a])]

set_option maxRecDepth 100000 in
theorem n17_c17_167_ok : n17_chk n17_c17_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 173)`. -/
def n17_c17_173 : N17Cert where
  r := 17
  l := 173
  f := 16
  K := 64
  k := 8
  s := 39
  mu := 3177779272
  G := [0x101010101010101010101010101010101]
  M := [0xac010000000000000000000000000000]
  U := [
    0x618d8353915647095b1c9724a9593a5f84a32b0c460e746c71a5243123558054ab516575267a,
    0x1732031d458359881c783761a424361e8c182d0133254c62860d3908aa508c01645d4433434220a954384fa211,
    0x4d55a0564049325188742857131b23849b0518561d45a0705a7295551c28532a0b558c2d2e28110852a9779971]
  V := [
    0x9f41954b984a979a9a246b415d9f602da52d504f44193589454a9536a3a9a722726a09728614,
    0x50297e3a54411e07491681816a139c5f8d1e44702b714142987f5d153a77319460a1406ba25c9460174452682e,
    0x57668f198f761213557479854d2202262b2d396d5b878d036515a64e0739072651263b1744793a756961051121]
  inv := [(17, [0x3d7a0a478414518e1e5b982865a2326f])]

set_option maxRecDepth 100000 in
theorem n17_c17_173_ok : n17_chk n17_c17_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 179)`. -/
def n17_c17_179 : N17Cert where
  r := 17
  l := 179
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 767815383
  G := [0x1535556a756555301]
  M := [0xb253b1b2545f0102]
  U := [
    0x2f660eb01121ac7e3b1d7fa82f69966a452f69,
    0x2d4d8858558b11ad429a5c547d292234108d974123004d45195287270d3f7c3c6b78569c2950918634348cb149]
  V := [
    0x7d505b11ab3b029c118a91068390831e275c7e,
    0x4153ae609d3fad5f475c139896a27e67a737a47943aba70b4b011f91776b55343b1bac5d3fa13fb17493461789]
  inv := [(17, [0x6547409e14726b4d])]

set_option maxRecDepth 100000 in
theorem n17_c17_179_ok : n17_chk n17_c17_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 181)`. -/
def n17_c17_181 : N17Cert where
  r := 17
  l := 181
  f := 16
  K := 64
  k := 8
  s := 39
  mu := 3037324939
  G := [0x101010101010101010101010101010101]
  M := [0xb4010000000000000000000000000000]
  U := [
    0x8f6eb05c1b5581386f4f218c209b59619a0d840f926d5f105467a2729d442a1faf67019297a3,
    0x589911415e728db130940ea49d89b01a0f0489a2860d605c8055545d34a9785f090f273d9dae882515b239983f,
    0x4b0aab1a4c47147f11275c3a5491876853199f9a7c916b669f305d490c910c3609271d0f6c914d92a1876f6696]
  V := [
    0x94a0ae7e1ba321796569b29285ae2c2079716802ad1b28b28f90637a4b890e7d1e5a18a4103e,
    0x2522f127325311926437760532a29ad6d63549c546a59a006772d6fa3a14959713e902c2e8aa2441f0016513b,
    0x5065429f4e4f2766640e408581349f95ab41a892507a1a2e1d7b74763230036a5427a20c241d479c2f81482475]
  inv := [(17, [0x9575553515aa8a6a4a2a0a9f7f5f3f1f])]

set_option maxRecDepth 100000 in
theorem n17_c17_181_ok : n17_chk n17_c17_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 191)`. -/
def n17_c17_191 : N17Cert where
  r := 17
  l := 191
  f := 4
  K := 58
  k := 8
  s := 36
  mu := 359787837
  G := [0x1125d1201]
  M := [0xbe129713]
  U := [0x6313846b84405170540289061629382bb37f73223c255c7c81b4020cb55f5806]
  V := [0x3e35705c47a4036ab63220256a7917241c001103131384087621698d47a48965]
  inv := [(17, [0x9c635b22])]

set_option maxRecDepth 100000 in
theorem n17_c17_191_ok : n17_chk n17_c17_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 193)`. -/
def n17_c17_193 : N17Cert where
  r := 17
  l := 193
  f := 16
  K := 64
  k := 8
  s := 39
  mu := 2848475720
  G := [0x101010101010101010101010101010101]
  M := [0xc0010000000000000000000000000000]
  U := [
    0x9441708004756eae1709bf401918173997bd0584bc96af698a1ba72d5a1b8844bbb218068c50,
    0x9e0e1c3a642847a347a18fbc97859178a4be9a146a90332c897e490400795aa624607620a4531d524932501d2b,
    0x8b6ba2b3a23bac9b772067b68847143f0e3ac05e7b436c6b4e91919c2aa368823ebabd3b6dbe17c0405a3d56a0]
  V := [
    0x444e8f89098ab05d521103187f9a2a0dab3b6e51335a9dbb8d838f0c7969815615a6236e1f88,
    0x8219055e364c76739229334f20022a1413793503070d4d239095a3a65a9f999e45a75065c07a49b75b72bf8e8c,
    0x4a5a5a52797209907539ac1d148085225563877c28686a52647c6e116e3d163f4673000989783218b6008e3129]
  inv := [(17, [0x22446688aa0b2d4f7193b516385a7c9e])]

set_option maxRecDepth 100000 in
theorem n17_c17_193_ok : n17_chk n17_c17_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (17, 197)`. -/
def n17_c17_197 : N17Cert where
  r := 17
  l := 197
  f := 16
  K := 64
  k := 8
  s := 39
  mu := 2790638650
  G := [0x101010101010101010101010101010101]
  M := [0xc4010000000000000000000000000000]
  U := [
    0x80ae3f682b284e6d5984912c5539210a876023550f799e884476be0b6108b521bf1e8395ad4b,
    0x56b02eb5706ca5135f70739065b33ba59d393649651e05338f8bab80464179927e411a021672ba940c2f9d18b0,
    0x5b044913119a34a256b760a49d71190353a1992a9d3009012395bb4e585b8b9ba19ac0be93af181b24bc37c485]
  V := [
    0x922f85a17da4849a780a98b438240003019ea532b2acb3429a3f10bb6d825c65c2be6e579d2b,
    0x198403b34f6f8d60ae51497b60b98c149076a99236a6a31741945279415f7bb46baf5f62857c0a0491ac151e2a,
    0xb244ad38b11073837b376993641306976b86050e12957c5a91235d803da34803a861bd18567f013c4eadb74f27]
  inv := [(17, [0x8b5117a2682eb97f450b965c22ad7339])]

set_option maxRecDepth 100000 in
theorem n17_c17_197_ok : n17_chk n17_c17_197 = true := by decide +kernel

/-- The certificates of this file. -/
def n17_tab02 : List N17Cert :=
  [n17_c13_7, n17_c13_11, n17_c13_17, n17_c13_19, n17_c13_23, n17_c13_29, n17_c13_31,
   n17_c13_37, n17_c13_41, n17_c13_43, n17_c13_47, n17_c13_53, n17_c13_59, n17_c13_61,
   n17_c13_67, n17_c13_71, n17_c13_73, n17_c13_79, n17_c13_83, n17_c13_89, n17_c13_97,
   n17_c13_101, n17_c13_103, n17_c13_107, n17_c13_109, n17_c13_113, n17_c13_127, n17_c13_131,
   n17_c13_137, n17_c13_139, n17_c13_149, n17_c13_151, n17_c13_157, n17_c13_163, n17_c13_167,
   n17_c13_173, n17_c13_179, n17_c13_181, n17_c13_191, n17_c13_193, n17_c13_197, n17_c13_199,
   n17_c13_211, n17_c13_223, n17_c13_227, n17_c13_229, n17_c13_233, n17_c13_239, n17_c13_241,
   n17_c13_251, n17_c13_257, n17_c13_263, n17_c13_269, n17_c13_271, n17_c13_277, n17_c13_281,
   n17_c13_283, n17_c13_293, n17_c13_307, n17_c13_311, n17_c13_313, n17_c13_317, n17_c13_331,
   n17_c13_337, n17_c13_347, n17_c13_349, n17_c13_353, n17_c13_359, n17_c13_367, n17_c13_373,
   n17_c13_379, n17_c13_383, n17_c13_389, n17_c13_397, n17_c13_401, n17_c13_409, n17_c13_419,
   n17_c13_421, n17_c13_431, n17_c13_433, n17_c13_439, n17_c13_443, n17_c13_449, n17_c13_457,
   n17_c13_461, n17_c13_463, n17_c13_467, n17_c13_479, n17_c13_487, n17_c13_491, n17_c13_499,
   n17_c13_503, n17_c13_509, n17_c13_521, n17_c13_523, n17_c13_541, n17_c13_547, n17_c13_557,
   n17_c13_563, n17_c13_569, n17_c13_571, n17_c13_577, n17_c13_587, n17_c13_593, n17_c13_599,
   n17_c13_601, n17_c13_607, n17_c13_613, n17_c13_617, n17_c13_619, n17_c13_631, n17_c13_641,
   n17_c13_643, n17_c13_647, n17_c13_653, n17_c13_659, n17_c13_661, n17_c13_673, n17_c13_677,
   n17_c13_683, n17_c13_691, n17_c13_701, n17_c13_709, n17_c13_719, n17_c13_727, n17_c13_733,
   n17_c13_739, n17_c13_743, n17_c13_751, n17_c13_757, n17_c13_761, n17_c13_769, n17_c15_7,
   n17_c15_11, n17_c15_13, n17_c15_17, n17_c15_19, n17_c15_23, n17_c15_29, n17_c15_31,
   n17_c15_37, n17_c15_41, n17_c15_43, n17_c15_47, n17_c15_53, n17_c15_59, n17_c15_61,
   n17_c15_67, n17_c15_71, n17_c15_73, n17_c15_79, n17_c15_83, n17_c15_89, n17_c15_97,
   n17_c15_101, n17_c15_103, n17_c15_107, n17_c15_109, n17_c15_113, n17_c15_127, n17_c15_131,
   n17_c15_137, n17_c15_139, n17_c15_149, n17_c15_151, n17_c15_157, n17_c15_163, n17_c15_167,
   n17_c15_173, n17_c15_179, n17_c15_181, n17_c15_191, n17_c15_193, n17_c15_197, n17_c15_199,
   n17_c15_211, n17_c15_223, n17_c15_227, n17_c15_229, n17_c15_233, n17_c15_239, n17_c15_241,
   n17_c15_251, n17_c15_257, n17_c15_263, n17_c15_269, n17_c15_271, n17_c15_277, n17_c15_281,
   n17_c15_283, n17_c15_293, n17_c15_307, n17_c15_311, n17_c15_313, n17_c15_317, n17_c15_331,
   n17_c15_337, n17_c15_347, n17_c15_349, n17_c15_353, n17_c15_359, n17_c15_367, n17_c15_373,
   n17_c15_379, n17_c15_383, n17_c15_389, n17_c15_397, n17_c15_401, n17_c15_409, n17_c15_419,
   n17_c15_421, n17_c15_431, n17_c15_433, n17_c15_439, n17_c15_443, n17_c15_449, n17_c15_457,
   n17_c15_461, n17_c15_463, n17_c15_467, n17_c15_479, n17_c15_487, n17_c15_491, n17_c15_499,
   n17_c15_503, n17_c15_509, n17_c15_521, n17_c15_523, n17_c15_541, n17_c15_547, n17_c15_557,
   n17_c15_563, n17_c15_569, n17_c15_571, n17_c15_577, n17_c15_587, n17_c15_593, n17_c15_599,
   n17_c15_601, n17_c15_607, n17_c15_613, n17_c15_617, n17_c15_619, n17_c15_631, n17_c15_641,
   n17_c15_643, n17_c15_647, n17_c15_653, n17_c15_659, n17_c15_661, n17_c17_3, n17_c17_5,
   n17_c17_7, n17_c17_11, n17_c17_13, n17_c17_19, n17_c17_23, n17_c17_31, n17_c17_37,
   n17_c17_41, n17_c17_43, n17_c17_47, n17_c17_53, n17_c17_59, n17_c17_61, n17_c17_67,
   n17_c17_71, n17_c17_73, n17_c17_79, n17_c17_83, n17_c17_89, n17_c17_97, n17_c17_101,
   n17_c17_103, n17_c17_107, n17_c17_109, n17_c17_113, n17_c17_127, n17_c17_131, n17_c17_137,
   n17_c17_139, n17_c17_149, n17_c17_151, n17_c17_157, n17_c17_163, n17_c17_167, n17_c17_173,
   n17_c17_179, n17_c17_181, n17_c17_191, n17_c17_193, n17_c17_197]

set_option maxRecDepth 100000 in
theorem n17_tab02_ok : n17_AllOk n17_tab02 :=
  n17_allOk_cons n17_c13_7_ok <| n17_allOk_cons n17_c13_11_ok <| n17_allOk_cons n17_c13_17_ok <|
    n17_allOk_cons n17_c13_19_ok <| n17_allOk_cons n17_c13_23_ok <| n17_allOk_cons n17_c13_29_ok
    <| n17_allOk_cons n17_c13_31_ok <| n17_allOk_cons n17_c13_37_ok <| n17_allOk_cons
    n17_c13_41_ok <| n17_allOk_cons n17_c13_43_ok <| n17_allOk_cons n17_c13_47_ok <|
    n17_allOk_cons n17_c13_53_ok <| n17_allOk_cons n17_c13_59_ok <| n17_allOk_cons n17_c13_61_ok
    <| n17_allOk_cons n17_c13_67_ok <| n17_allOk_cons n17_c13_71_ok <| n17_allOk_cons
    n17_c13_73_ok <| n17_allOk_cons n17_c13_79_ok <| n17_allOk_cons n17_c13_83_ok <|
    n17_allOk_cons n17_c13_89_ok <| n17_allOk_cons n17_c13_97_ok <| n17_allOk_cons
    n17_c13_101_ok <| n17_allOk_cons n17_c13_103_ok <| n17_allOk_cons n17_c13_107_ok <|
    n17_allOk_cons n17_c13_109_ok <| n17_allOk_cons n17_c13_113_ok <| n17_allOk_cons
    n17_c13_127_ok <| n17_allOk_cons n17_c13_131_ok <| n17_allOk_cons n17_c13_137_ok <|
    n17_allOk_cons n17_c13_139_ok <| n17_allOk_cons n17_c13_149_ok <| n17_allOk_cons
    n17_c13_151_ok <| n17_allOk_cons n17_c13_157_ok <| n17_allOk_cons n17_c13_163_ok <|
    n17_allOk_cons n17_c13_167_ok <| n17_allOk_cons n17_c13_173_ok <| n17_allOk_cons
    n17_c13_179_ok <| n17_allOk_cons n17_c13_181_ok <| n17_allOk_cons n17_c13_191_ok <|
    n17_allOk_cons n17_c13_193_ok <| n17_allOk_cons n17_c13_197_ok <| n17_allOk_cons
    n17_c13_199_ok <| n17_allOk_cons n17_c13_211_ok <| n17_allOk_cons n17_c13_223_ok <|
    n17_allOk_cons n17_c13_227_ok <| n17_allOk_cons n17_c13_229_ok <| n17_allOk_cons
    n17_c13_233_ok <| n17_allOk_cons n17_c13_239_ok <| n17_allOk_cons n17_c13_241_ok <|
    n17_allOk_cons n17_c13_251_ok <| n17_allOk_cons n17_c13_257_ok <| n17_allOk_cons
    n17_c13_263_ok <| n17_allOk_cons n17_c13_269_ok <| n17_allOk_cons n17_c13_271_ok <|
    n17_allOk_cons n17_c13_277_ok <| n17_allOk_cons n17_c13_281_ok <| n17_allOk_cons
    n17_c13_283_ok <| n17_allOk_cons n17_c13_293_ok <| n17_allOk_cons n17_c13_307_ok <|
    n17_allOk_cons n17_c13_311_ok <| n17_allOk_cons n17_c13_313_ok <| n17_allOk_cons
    n17_c13_317_ok <| n17_allOk_cons n17_c13_331_ok <| n17_allOk_cons n17_c13_337_ok <|
    n17_allOk_cons n17_c13_347_ok <| n17_allOk_cons n17_c13_349_ok <| n17_allOk_cons
    n17_c13_353_ok <| n17_allOk_cons n17_c13_359_ok <| n17_allOk_cons n17_c13_367_ok <|
    n17_allOk_cons n17_c13_373_ok <| n17_allOk_cons n17_c13_379_ok <| n17_allOk_cons
    n17_c13_383_ok <| n17_allOk_cons n17_c13_389_ok <| n17_allOk_cons n17_c13_397_ok <|
    n17_allOk_cons n17_c13_401_ok <| n17_allOk_cons n17_c13_409_ok <| n17_allOk_cons
    n17_c13_419_ok <| n17_allOk_cons n17_c13_421_ok <| n17_allOk_cons n17_c13_431_ok <|
    n17_allOk_cons n17_c13_433_ok <| n17_allOk_cons n17_c13_439_ok <| n17_allOk_cons
    n17_c13_443_ok <| n17_allOk_cons n17_c13_449_ok <| n17_allOk_cons n17_c13_457_ok <|
    n17_allOk_cons n17_c13_461_ok <| n17_allOk_cons n17_c13_463_ok <| n17_allOk_cons
    n17_c13_467_ok <| n17_allOk_cons n17_c13_479_ok <| n17_allOk_cons n17_c13_487_ok <|
    n17_allOk_cons n17_c13_491_ok <| n17_allOk_cons n17_c13_499_ok <| n17_allOk_cons
    n17_c13_503_ok <| n17_allOk_cons n17_c13_509_ok <| n17_allOk_cons n17_c13_521_ok <|
    n17_allOk_cons n17_c13_523_ok <| n17_allOk_cons n17_c13_541_ok <| n17_allOk_cons
    n17_c13_547_ok <| n17_allOk_cons n17_c13_557_ok <| n17_allOk_cons n17_c13_563_ok <|
    n17_allOk_cons n17_c13_569_ok <| n17_allOk_cons n17_c13_571_ok <| n17_allOk_cons
    n17_c13_577_ok <| n17_allOk_cons n17_c13_587_ok <| n17_allOk_cons n17_c13_593_ok <|
    n17_allOk_cons n17_c13_599_ok <| n17_allOk_cons n17_c13_601_ok <| n17_allOk_cons
    n17_c13_607_ok <| n17_allOk_cons n17_c13_613_ok <| n17_allOk_cons n17_c13_617_ok <|
    n17_allOk_cons n17_c13_619_ok <| n17_allOk_cons n17_c13_631_ok <| n17_allOk_cons
    n17_c13_641_ok <| n17_allOk_cons n17_c13_643_ok <| n17_allOk_cons n17_c13_647_ok <|
    n17_allOk_cons n17_c13_653_ok <| n17_allOk_cons n17_c13_659_ok <| n17_allOk_cons
    n17_c13_661_ok <| n17_allOk_cons n17_c13_673_ok <| n17_allOk_cons n17_c13_677_ok <|
    n17_allOk_cons n17_c13_683_ok <| n17_allOk_cons n17_c13_691_ok <| n17_allOk_cons
    n17_c13_701_ok <| n17_allOk_cons n17_c13_709_ok <| n17_allOk_cons n17_c13_719_ok <|
    n17_allOk_cons n17_c13_727_ok <| n17_allOk_cons n17_c13_733_ok <| n17_allOk_cons
    n17_c13_739_ok <| n17_allOk_cons n17_c13_743_ok <| n17_allOk_cons n17_c13_751_ok <|
    n17_allOk_cons n17_c13_757_ok <| n17_allOk_cons n17_c13_761_ok <| n17_allOk_cons
    n17_c13_769_ok <| n17_allOk_cons n17_c15_7_ok <| n17_allOk_cons n17_c15_11_ok <|
    n17_allOk_cons n17_c15_13_ok <| n17_allOk_cons n17_c15_17_ok <| n17_allOk_cons n17_c15_19_ok
    <| n17_allOk_cons n17_c15_23_ok <| n17_allOk_cons n17_c15_29_ok <| n17_allOk_cons
    n17_c15_31_ok <| n17_allOk_cons n17_c15_37_ok <| n17_allOk_cons n17_c15_41_ok <|
    n17_allOk_cons n17_c15_43_ok <| n17_allOk_cons n17_c15_47_ok <| n17_allOk_cons n17_c15_53_ok
    <| n17_allOk_cons n17_c15_59_ok <| n17_allOk_cons n17_c15_61_ok <| n17_allOk_cons
    n17_c15_67_ok <| n17_allOk_cons n17_c15_71_ok <| n17_allOk_cons n17_c15_73_ok <|
    n17_allOk_cons n17_c15_79_ok <| n17_allOk_cons n17_c15_83_ok <| n17_allOk_cons n17_c15_89_ok
    <| n17_allOk_cons n17_c15_97_ok <| n17_allOk_cons n17_c15_101_ok <| n17_allOk_cons
    n17_c15_103_ok <| n17_allOk_cons n17_c15_107_ok <| n17_allOk_cons n17_c15_109_ok <|
    n17_allOk_cons n17_c15_113_ok <| n17_allOk_cons n17_c15_127_ok <| n17_allOk_cons
    n17_c15_131_ok <| n17_allOk_cons n17_c15_137_ok <| n17_allOk_cons n17_c15_139_ok <|
    n17_allOk_cons n17_c15_149_ok <| n17_allOk_cons n17_c15_151_ok <| n17_allOk_cons
    n17_c15_157_ok <| n17_allOk_cons n17_c15_163_ok <| n17_allOk_cons n17_c15_167_ok <|
    n17_allOk_cons n17_c15_173_ok <| n17_allOk_cons n17_c15_179_ok <| n17_allOk_cons
    n17_c15_181_ok <| n17_allOk_cons n17_c15_191_ok <| n17_allOk_cons n17_c15_193_ok <|
    n17_allOk_cons n17_c15_197_ok <| n17_allOk_cons n17_c15_199_ok <| n17_allOk_cons
    n17_c15_211_ok <| n17_allOk_cons n17_c15_223_ok <| n17_allOk_cons n17_c15_227_ok <|
    n17_allOk_cons n17_c15_229_ok <| n17_allOk_cons n17_c15_233_ok <| n17_allOk_cons
    n17_c15_239_ok <| n17_allOk_cons n17_c15_241_ok <| n17_allOk_cons n17_c15_251_ok <|
    n17_allOk_cons n17_c15_257_ok <| n17_allOk_cons n17_c15_263_ok <| n17_allOk_cons
    n17_c15_269_ok <| n17_allOk_cons n17_c15_271_ok <| n17_allOk_cons n17_c15_277_ok <|
    n17_allOk_cons n17_c15_281_ok <| n17_allOk_cons n17_c15_283_ok <| n17_allOk_cons
    n17_c15_293_ok <| n17_allOk_cons n17_c15_307_ok <| n17_allOk_cons n17_c15_311_ok <|
    n17_allOk_cons n17_c15_313_ok <| n17_allOk_cons n17_c15_317_ok <| n17_allOk_cons
    n17_c15_331_ok <| n17_allOk_cons n17_c15_337_ok <| n17_allOk_cons n17_c15_347_ok <|
    n17_allOk_cons n17_c15_349_ok <| n17_allOk_cons n17_c15_353_ok <| n17_allOk_cons
    n17_c15_359_ok <| n17_allOk_cons n17_c15_367_ok <| n17_allOk_cons n17_c15_373_ok <|
    n17_allOk_cons n17_c15_379_ok <| n17_allOk_cons n17_c15_383_ok <| n17_allOk_cons
    n17_c15_389_ok <| n17_allOk_cons n17_c15_397_ok <| n17_allOk_cons n17_c15_401_ok <|
    n17_allOk_cons n17_c15_409_ok <| n17_allOk_cons n17_c15_419_ok <| n17_allOk_cons
    n17_c15_421_ok <| n17_allOk_cons n17_c15_431_ok <| n17_allOk_cons n17_c15_433_ok <|
    n17_allOk_cons n17_c15_439_ok <| n17_allOk_cons n17_c15_443_ok <| n17_allOk_cons
    n17_c15_449_ok <| n17_allOk_cons n17_c15_457_ok <| n17_allOk_cons n17_c15_461_ok <|
    n17_allOk_cons n17_c15_463_ok <| n17_allOk_cons n17_c15_467_ok <| n17_allOk_cons
    n17_c15_479_ok <| n17_allOk_cons n17_c15_487_ok <| n17_allOk_cons n17_c15_491_ok <|
    n17_allOk_cons n17_c15_499_ok <| n17_allOk_cons n17_c15_503_ok <| n17_allOk_cons
    n17_c15_509_ok <| n17_allOk_cons n17_c15_521_ok <| n17_allOk_cons n17_c15_523_ok <|
    n17_allOk_cons n17_c15_541_ok <| n17_allOk_cons n17_c15_547_ok <| n17_allOk_cons
    n17_c15_557_ok <| n17_allOk_cons n17_c15_563_ok <| n17_allOk_cons n17_c15_569_ok <|
    n17_allOk_cons n17_c15_571_ok <| n17_allOk_cons n17_c15_577_ok <| n17_allOk_cons
    n17_c15_587_ok <| n17_allOk_cons n17_c15_593_ok <| n17_allOk_cons n17_c15_599_ok <|
    n17_allOk_cons n17_c15_601_ok <| n17_allOk_cons n17_c15_607_ok <| n17_allOk_cons
    n17_c15_613_ok <| n17_allOk_cons n17_c15_617_ok <| n17_allOk_cons n17_c15_619_ok <|
    n17_allOk_cons n17_c15_631_ok <| n17_allOk_cons n17_c15_641_ok <| n17_allOk_cons
    n17_c15_643_ok <| n17_allOk_cons n17_c15_647_ok <| n17_allOk_cons n17_c15_653_ok <|
    n17_allOk_cons n17_c15_659_ok <| n17_allOk_cons n17_c15_661_ok <| n17_allOk_cons
    n17_c17_3_ok <| n17_allOk_cons n17_c17_5_ok <| n17_allOk_cons n17_c17_7_ok <| n17_allOk_cons
    n17_c17_11_ok <| n17_allOk_cons n17_c17_13_ok <| n17_allOk_cons n17_c17_19_ok <|
    n17_allOk_cons n17_c17_23_ok <| n17_allOk_cons n17_c17_31_ok <| n17_allOk_cons n17_c17_37_ok
    <| n17_allOk_cons n17_c17_41_ok <| n17_allOk_cons n17_c17_43_ok <| n17_allOk_cons
    n17_c17_47_ok <| n17_allOk_cons n17_c17_53_ok <| n17_allOk_cons n17_c17_59_ok <|
    n17_allOk_cons n17_c17_61_ok <| n17_allOk_cons n17_c17_67_ok <| n17_allOk_cons n17_c17_71_ok
    <| n17_allOk_cons n17_c17_73_ok <| n17_allOk_cons n17_c17_79_ok <| n17_allOk_cons
    n17_c17_83_ok <| n17_allOk_cons n17_c17_89_ok <| n17_allOk_cons n17_c17_97_ok <|
    n17_allOk_cons n17_c17_101_ok <| n17_allOk_cons n17_c17_103_ok <| n17_allOk_cons
    n17_c17_107_ok <| n17_allOk_cons n17_c17_109_ok <| n17_allOk_cons n17_c17_113_ok <|
    n17_allOk_cons n17_c17_127_ok <| n17_allOk_cons n17_c17_131_ok <| n17_allOk_cons
    n17_c17_137_ok <| n17_allOk_cons n17_c17_139_ok <| n17_allOk_cons n17_c17_149_ok <|
    n17_allOk_cons n17_c17_151_ok <| n17_allOk_cons n17_c17_157_ok <| n17_allOk_cons
    n17_c17_163_ok <| n17_allOk_cons n17_c17_167_ok <| n17_allOk_cons n17_c17_173_ok <|
    n17_allOk_cons n17_c17_179_ok <| n17_allOk_cons n17_c17_181_ok <| n17_allOk_cons
    n17_c17_191_ok <| n17_allOk_cons n17_c17_193_ok <| n17_allOk_cons n17_c17_197_ok <|
    n17_allOk_nil

end MockTheta.N17

end
