module

public import MockTheta.N77UM106Cy

/-!
# v261 Observation M106: certificates, part 2 of 35

Certificates for the 251 pairs `(r, ℓ)` with `r` in {13, 15}
(the pairs tested in §3 of v261 at which the criterion passes), each with `g = Φ_r mod ℓ` and the
kernel check `n77_uu_okC C = true` (`decide +kernel`). Generated data (format `N17.N17Cert`,
numbers hexadecimal; the packed `U`, `V` of the largest certificates are given after the
spreading rounds beyond the 16 that `N17.n17_spread` performs).
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N17

/-- The certificate for `(r, ℓ) = (13, 3)`. -/
def n77_uu_c13_3 : N17Cert where
  r := 13
  l := 3
  f := 12
  K := 24
  k := 2
  s := 13
  mu := 2731
  G := [0x1555555]
  M := [0x900000]
  U := [0x680119652562569964902a991989aaa400a6]
  V := [0x8615526a460a259961a88981612886169650]
  inv := [(13, [0x924924])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_3_ok : n77_uu_okC n77_uu_c13_3 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 5)`. -/
def n77_uu_c13_5 : N17Cert where
  r := 13
  l := 5
  f := 12
  K := 30
  k := 3
  s := 17
  mu := 26215
  G := [0x1249249249]
  M := [0x840000000]
  U := [0x3116d831965085c41a42010051425264c60a8a2044603260284453]
  V := [0x88228a11842150a06368b0e39034d43200984a02930a1720862861]
  inv := [(13, [0x6620cc419])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_5_ok : n77_uu_okC n77_uu_c13_5 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 7)`. -/
def n77_uu_c13_7 : N17Cert where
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
theorem n77_uu_c13_7_ok : n77_uu_okC n77_uu_c13_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 11)`. -/
def n77_uu_c13_11 : N17Cert where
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
theorem n77_uu_c13_11_ok : n77_uu_okC n77_uu_c13_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 17)`. -/
def n77_uu_c13_17 : N17Cert where
  r := 13
  l := 17
  f := 12
  K := 42
  k := 5
  s := 25
  mu := 1973791
  G := [0x1084210842108421]
  M := [0x804000000000000]
  U := [
    0x6b9075c025718ef304aa8344b70ce10982a794254992e33e044300e124078344c319d06306d715ca1b8892896b]
  V := [
    0x2a80d594b010121109066b928301ee3a4206296148941520ea5a20e705ab3b4a20a4403ba006320c4a5e360d0e]
  inv := [(13, [0x6a4a1728c27ace3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_17_ok : n77_uu_okC n77_uu_c13_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 19)`. -/
def n77_uu_c13_19 : N17Cert where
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
theorem n77_uu_c13_19_ok : n77_uu_okC n77_uu_c13_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 23)`. -/
def n77_uu_c13_23 : N17Cert where
  r := 13
  l := 23
  f := 12
  K := 44
  k := 5
  s := 26
  mu := 2917777
  G := [0x1084210842108421]
  M := [0xb04000000000000]
  U := [
    0x3d4122588299161a1c221a461732a063a75295652a0b50852b2c42ba90b10aa66a34b4b14424c8f49128920d96]
  V := [
    0x7ba6e29e502d142158a3b00c17926454588b1aae525717418d82835ac2a229e8e2b5d6088e9a4cb173a9518e20]
  inv := [(13, [0x3baa564c6a8850f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_23_ok : n77_uu_okC n77_uu_c13_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 29)`. -/
def n77_uu_c13_29 : N17Cert where
  r := 13
  l := 29
  f := 12
  K := 46
  k := 5
  s := 27
  mu := 4628198
  G := [0x1084210842108421]
  M := [0xe04000000000000]
  U := [
    0x86f92e127b691a2a729a26088188f9c3523d312501f15e420680d7c46dec0406d26a5cb26a66c33a92145442b7]
  V := [
    0x8a2653b32d664173f0a26b5bc5bb4a558097eb4dca8f49517870055047530e9ec2e2ea8e4618ba9383e7b605c2]
  inv := [(13, [0xa2c566930f36a28])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_29_ok : n77_uu_okC n77_uu_c13_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 31)`. -/
def n77_uu_c13_31 : N17Cert where
  r := 13
  l := 31
  f := 12
  K := 48
  k := 5
  s := 28
  mu := 8659209
  G := [0x1084210842108421]
  M := [0xf04000000000000]
  U := [
    0x788e379592461291d2e14c5b180485d9c5a5db824e3210dc624a40b074e72756c67b0faa1cd28e7115802b1d2e]
  V := [
    0xa5d1d15ae13c96e49c4f5a11c265660d9c2506de4a79b165f7cf46133198c9326481030f985908a2b672cb1809]
  inv := [(13, [0x99f4e1553c812eb])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_31_ok : n77_uu_okC n77_uu_c13_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 37)`. -/
def n77_uu_c13_37 : N17Cert where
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
theorem n77_uu_c13_37_ok : n77_uu_okC n77_uu_c13_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 41)`. -/
def n77_uu_c13_41 : N17Cert where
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
theorem n77_uu_c13_41_ok : n77_uu_okC n77_uu_c13_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 43)`. -/
def n77_uu_c13_43 : N17Cert where
  r := 13
  l := 43
  f := 12
  K := 50
  k := 6
  s := 30
  mu := 24970741
  G := [0x1041041041041041041]
  M := [0xa81000000000000000]
  U := [
    0xa1f9294a511d08e051,
    0x5cc32a3ea8a509264e3db19e75a0183527466d776624e56845ea4e4516d45c7294957a515e3a295843c24036e5]
  V := [
    0x95e8544cc14f38b267,
    0x3519197512088644d85d31879c752384b5c70c940c650664859a961a73510ea0cc6cf7e64608de5113e0567412]
  inv := [(13, [0x85734391a4069dd4c9])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_43_ok : n77_uu_okC n77_uu_c13_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 47)`. -/
def n77_uu_c13_47 : N17Cert where
  r := 13
  l := 47
  f := 12
  K := 50
  k := 6
  s := 30
  mu := 22845571
  G := [0x1041041041041041041]
  M := [0xb81000000000000000]
  U := [
    0x2187c28c1553b80346,
    0xaeb6120c00296111ce09e349988b4ea099187d36436a3688ae58d180c36a2cf9ea044a2b58481e6c546948a462]
  V := [
    0xb07b473e0a4f3110dd,
    0x58e74c79a30cb9b58d28a1a31ad88c55078c6a240c45e54f2c529ba87ba82aba5428d7248868024de90260a9da]
  inv := [(13, [0x4a41d9ace80356729c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_47_ok : n77_uu_okC n77_uu_c13_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 53)`. -/
def n77_uu_c13_53 : N17Cert where
  r := 13
  l := 53
  f := 12
  K := 52
  k := 6
  s := 31
  mu := 40518560
  G := [0x1041041041041041041]
  M := [0xd01000000000000000]
  U := [
    0x182668c302723d9bf3,
    0x19864a8f0a4854150615e54b38f2eba962cc8983d7b4ab13c4e80920a4cfb740281ac5956262a9413a0c246b6c]
  V := [
    0xa915923538ce146989,
    0x7ec234198b16cb339205d8cb9085a702f9a195ba615651715665a1bd693132819c862caf0432a7192846955a85]
  inv := [(13, [0x108310518720928b30])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_53_ok : n77_uu_okC n77_uu_c13_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 59)`. -/
def n77_uu_c13_59 : N17Cert where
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
theorem n77_uu_c13_59_ok : n77_uu_okC n77_uu_c13_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 61)`. -/
def n77_uu_c13_61 : N17Cert where
  r := 13
  l := 61
  f := 12
  K := 54
  k := 6
  s := 32
  mu := 70409300
  G := [0x1041041041041041041]
  M := [0xf01000000000000000]
  U := [
    0x2a37f982219b5cf77b,
    0x33b5ccd7586c3d07943b945fd96102a8082dd99e0f36c0231946c9ca74a718fa7b4d30a06daebae8f64d370c81]
  V := [
    0xa1842031dbe335a04e,
    0xb9d83798a843c1359f60ff19c351cedc890a6df71958fb477c2697ed861c318cd405288723954bf102d83a1831]
  inv := [(13, [0x39cab825797311282e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_61_ok : n77_uu_okC n77_uu_c13_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 67)`. -/
def n77_uu_c13_67 : N17Cert where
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
theorem n77_uu_c13_67_ok : n77_uu_okC n77_uu_c13_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 71)`. -/
def n77_uu_c13_71 : N17Cert where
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
theorem n77_uu_c13_71_ok : n77_uu_okC n77_uu_c13_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 73)`. -/
def n77_uu_c13_73 : N17Cert where
  r := 13
  l := 73
  f := 12
  K := 54
  k := 7
  s := 33
  mu := 117670337
  G := [0x1020408102040810204081]
  M := [0x900400000000000000000]
  U := [
    0x2ad481004202ad3a8452e0ae04b690d0f182,
    0xe2ca897eca0a1825e31e7af852e50e4b35463e311161c5c886ba2888ca1d428f18d2578660b814d599850acc24]
  V := [
    0x49004927af638b0c30b803ad4cad5cfd1313,
    0x6144a78279724566dea90a9598e5a5111b362c5b78b110118e798228a60a986a48bb390944c44ec9e8f302c284]
  inv := [(13, [0x38e05a7865990542f482c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_73_ok : n77_uu_okC n77_uu_c13_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 79)`. -/
def n77_uu_c13_79 : N17Cert where
  r := 13
  l := 79
  f := 12
  K := 56
  k := 7
  s := 34
  mu := 217466699
  G := [0x1020408102040810204081]
  M := [0x9c0400000000000000000]
  U := [
    0x1e623a6947cf28225473c5486082327e6300,
    0xb16b9224c4433618f130890898480c60630a81283a3c72b5248605667233388454c024143aa4658ea36ca6043]
  V := [
    0x54b572c222580a8ee27213e9c0c964202be6,
    0xb25acc886cdcc5e850214d362396a841c1951a13e52f54a794341b4286862b762408e3c3cf320d285156c642a4]
  inv := [(13, [0xc309183c915306cf2148])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_79_ok : n77_uu_okC n77_uu_c13_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 83)`. -/
def n77_uu_c13_83 : N17Cert where
  r := 13
  l := 83
  f := 12
  K := 56
  k := 7
  s := 34
  mu := 206986376
  G := [0x1020408102040810204081]
  M := [0xa40400000000000000000]
  U := [
    0x8a0dac5a2ae6a596823ae5d4020370069028,
    0xe9c14772328ce3e1925019495b834566d21a4642b0cd20a88905c96390e139030288da28d5c174b639976ac7c8]
  V := [
    0x1531c407c98a459abddbd2655e3e1c7d8185,
    0x2d22b99ad204490a1c523e8462c24acec086cdc2e5a5a63f34ed2a71455306142189834a854410fa1c6407981a]
  inv := [(13, [0x664e3260ce4ccc5831f9f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_83_ok : n77_uu_okC n77_uu_c13_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 89)`. -/
def n77_uu_c13_89 : N17Cert where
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
theorem n77_uu_c13_89_ok : n77_uu_okC n77_uu_c13_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 97)`. -/
def n77_uu_c13_97 : N17Cert where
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
theorem n77_uu_c13_97_ok : n77_uu_okC n77_uu_c13_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 101)`. -/
def n77_uu_c13_101 : N17Cert where
  r := 13
  l := 101
  f := 12
  K := 58
  k := 7
  s := 35
  mu := 340195430
  G := [0x1020408102040810204081]
  M := [0xc80400000000000000000]
  U := [
    0x60a4e4a344dac63ea49494c8ac8eb1388275,
    0xac9661bef2d0503051ba6161d2b2ce55a6ac9e0840d00b504a0eda78e91c3a40b0ac42b61729794ad87018320d]
  V := [
    0x8ef991f8e7979d0b254a2958e23e4022e356,
    0xedd902b308ad286b152152fef0d7a54f875e46d438138a625f5135431922dc8cb2c84014e38e238e3da0d02430]
  inv := [(13, [0x3efae976d547ae9a1d345])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_101_ok : n77_uu_okC n77_uu_c13_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 103)`. -/
def n77_uu_c13_103 : N17Cert where
  r := 13
  l := 103
  f := 12
  K := 58
  k := 7
  s := 35
  mu := 333589693
  G := [0x1020408102040810204081]
  M := [0xcc0400000000000000000]
  U := [
    0x172a11a3a5e80b5a584973186ea20c80bc2c,
    0x354f20ccfe3624aea78dbb4dbd15739ee6089d1906503126c45c1213e1ac9f4cb10317d5c317bb345b29c21b9b]
  V := [
    0x40688656d9a053b13473e96eeba5995d932c,
    0x704e10163c1c784f5b0d8f04cdb997b24b383e562bf2aca898b93a88c0e5d586b9d902a72cbc2f54062c6c60ba]
  inv := [(13, [0xbf5e7c77edd7a73e5c787])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_103_ok : n77_uu_okC n77_uu_c13_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 107)`. -/
def n77_uu_c13_107 : N17Cert where
  r := 13
  l := 107
  f := 12
  K := 58
  k := 7
  s := 35
  mu := 321119051
  G := [0x1020408102040810204081]
  M := [0xd40400000000000000000]
  U := [
    0xd470f99b01d1293402bbb6d7ab4459330543,
    0x13a81e2a79733c38e9418a19a393c953c22033257188a5d0d279cc26c9e5dc88ddf8e7edca0c235221f1e2c34c]
  V := [
    0x74dd9943b874d66b65fba1cf404b80674bf5,
    0x828e8796170adb82e092c884c55ac5539253530be3709384ab85e013ea2793b4b2a9d68987dc3e36be1b4041b8]
  inv := [(13, [0x94a44526242d39318a0a0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_107_ok : n77_uu_okC n77_uu_c13_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 109)`. -/
def n77_uu_c13_109 : N17Cert where
  r := 13
  l := 109
  f := 12
  K := 58
  k := 7
  s := 35
  mu := 315226958
  G := [0x1020408102040810204081]
  M := [0xd80400000000000000000]
  U := [
    0xc6504b30d1cc144ce0442a8fd33734544978,
    0x937501b60d5a3a8a100f48eccb4d602487befe51dba3f30eac143a5867721c70358c544bf4d22166e23528c36a]
  V := [
    0x8c55fc41d50bc38d6683078f2ab37b0d3312,
    0xda591c7149682ad7603f09b0a08783ad9621775817842143bc140b9a05041c6fac4a474998d1a4ae319bf84a49]
  inv := [(13, [0x8666e32112d0e474429a9])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_109_ok : n77_uu_okC n77_uu_c13_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 113)`. -/
def n77_uu_c13_113 : N17Cert where
  r := 13
  l := 113
  f := 12
  K := 58
  k := 7
  s := 35
  mu := 304068482
  G := [0x1020408102040810204081]
  M := [0xe00400000000000000000]
  U := [
    0xf9b12c217b0a8c231b9418d64c02a93686c,
    0xb609a94f67339917ec9c64e9c5f33a07b59b093874ef0c67e1aea6ce09208a5cfa3186f7030c6d9f09277a712e]
  V := [
    0xcc38d6aa9ab081b158755558738a185b8259,
    0x51d2898a0267b35c9a7564348a58003d9ca279c659f4b24cfcc5cddc05c592ac7e2dca368e4c96e0e733542e]
  inv := [(13, [0x34d276822ae2df1089e56])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_113_ok : n77_uu_okC n77_uu_c13_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 127)`. -/
def n77_uu_c13_127 : N17Cert where
  r := 13
  l := 127
  f := 12
  K := 60
  k := 7
  s := 36
  mu := 541098243
  G := [0x1020408102040810204081]
  M := [0xfc0400000000000000000]
  U := [
    0x932ac7d594ff777466a4ad32373086ba0b85,
    0xb7ceda669fbc0b7d4660beb55a2ddc81cad6866f9f38461aab91ddf1987281201c06f6025a4ab2ef5749f9349f]
  V := [
    0xe7c5a21fc467a61778d21320179e74878abb,
    0x39cd514e3aafd78a54e8e79d29e25df890956c32c0b7b3a766857930afa7d6e4b45dc07774ab0bf51c71ef7ef8]
  inv := [(13, [0x4f3ba9d89ac9bac225857])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_127_ok : n77_uu_okC n77_uu_c13_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 131)`. -/
def n77_uu_c13_131 : N17Cert where
  r := 13
  l := 131
  f := 12
  K := 60
  k := 8
  s := 37
  mu := 1049152317
  G := [0x1010101010101010101010101]
  M := [0x820100000000000000000000]
  U := [
    0x5b3a4b0734574006293d72110f781a2941215c2b4b6b4b75523400,
    0x7e082e6a5f040f506f4f412d3a226c4879007e084857297855597b2842377f2a0d5b434e1180817a0d0f244634]
  V := [
    0x16807009774f484c76243e2566095257033213494d137a212e252f,
    0x32727b335316403200023b241a0a2b00162b78737636573c7a0d185344717f3523724c15454803755323084c6e]
  inv := [(13, [0xa141e28323c46505a646e78])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_131_ok : n77_uu_okC n77_uu_c13_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 137)`. -/
def n77_uu_c13_137 : N17Cert where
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
theorem n77_uu_c13_137_ok : n77_uu_okC n77_uu_c13_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 139)`. -/
def n77_uu_c13_139 : N17Cert where
  r := 13
  l := 139
  f := 12
  K := 60
  k := 8
  s := 37
  mu := 988769450
  G := [0x1010101010101010101010101]
  M := [0x8a0100000000000000000000]
  U := [
    0x3a201c22780472316c236a860078336927091552494568147a760a,
    0x26795b565a4b0c58452773305b24145875542f6b052211057e31213624013e6953835a4c8a1d454e232a76552f]
  V := [
    0x435a5637457e444e2f680e287e1009575f383e3c2f22755329314d,
    0x1804813b27443f5e00590a7e335c592e7779006258543f535e1058160b6b027c660e7a5b7e724e0719082d255e]
  inv := [(13, [0x20406080153555750a2a4a6a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_139_ok : n77_uu_okC n77_uu_c13_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 149)`. -/
def n77_uu_c13_149 : N17Cert where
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
theorem n77_uu_c13_149_ok : n77_uu_okC n77_uu_c13_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 151)`. -/
def n77_uu_c13_151 : N17Cert where
  r := 13
  l := 151
  f := 12
  K := 60
  k := 8
  s := 37
  mu := 910191745
  G := [0x1010101010101010101010101]
  M := [0x960100000000000000000000]
  U := [
    0x81a46066103400a2d1f8683153255386845667813073d32855475,
    0x224b0b5f0669321944681b3a210a31860682325f322d41135d1f8d65747570725f966e782c7723019193182235]
  V := [
    0x4e1c0c27475563139054073d5143478b175843381268413c470312,
    0x341c88440e1e43406b551876055368900b057b7a2b77405f4011244b3a05012975144f33571676606676229647]
  inv := [(13, [0x3a7417518b2e680b457f225c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_151_ok : n77_uu_okC n77_uu_c13_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 157)`. -/
def n77_uu_c13_157 : N17Cert where
  r := 13
  l := 157
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1750814694
  G := [0x1010101010101010101010101]
  M := [0x9c0100000000000000000000]
  U := [
    0x568b7d4f0d6f76668c8b856c665306311b01544d320b1717768609,
    0x7c685d904639540e695c145c7c5d4d062e4a934d048c7617772d6201991c2c917e3555125e4c6b976323658192]
  V := [
    0x741f4c66467a076c9a2b123788026a265c8a2611730870640e6428,
    0xa3c2a5908437c788d970878133f0e624e154e6a94054301661f0073055195088a4c550f846d6b685300774858]
  inv := [(13, [0xc1824303c4854606c788490])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_157_ok : n77_uu_okC n77_uu_c13_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 163)`. -/
def n77_uu_c13_163 : N17Cert where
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
theorem n77_uu_c13_163_ok : n77_uu_okC n77_uu_c13_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 167)`. -/
def n77_uu_c13_167 : N17Cert where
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
theorem n77_uu_c13_167_ok : n77_uu_okC n77_uu_c13_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 173)`. -/
def n77_uu_c13_173 : N17Cert where
  r := 13
  l := 173
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1588889636
  G := [0x1010101010101010101010101]
  M := [0xac0100000000000000000000]
  U := [
    0x6578519ea6959e1c936e39aa975e257457812c69863b42ac5212a9,
    0x3c3a697381668b6d498085095770244b9ba020851172613d7b4c481e7553900a398956a4454a9f8510789d988f]
  V := [
    0xac7125a18c6601180505926791359b76338100a5470a0350a5351b,
    0x36508c4371ab352441388d2318889177958b96399a404178527a72316a1a3d136b427772920e7700595587475d]
  inv := [(13, [0x855d350d926a421a9f774f27])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_173_ok : n77_uu_okC n77_uu_c13_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 179)`. -/
def n77_uu_c13_179 : N17Cert where
  r := 13
  l := 179
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1535630766
  G := [0x1010101010101010101010101]
  M := [0xb20100000000000000000000]
  U := [
    0x9c30246d7191845c5f075564105f7c4a16a655671f4a7d9987a85b,
    0x6f391aa66603477ea829af0a260b958bac41af9e908585310126041970724361275730ad0f255120333b6aa600]
  V := [
    0x73499a804398966a52b054e217619057cb23968141c747c9b7524,
    0xae50a9546a1c6988534cb133704e690a16980e9414342348084202138c126473264e2450951e6d5b2c92045038]
  inv := [(13, [0x376ea52960971b52890d447b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_179_ok : n77_uu_okC n77_uu_c13_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 181)`. -/
def n77_uu_c13_181 : N17Cert where
  r := 13
  l := 181
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1518662470
  G := [0x1010101010101010101010101]
  M := [0xb40100000000000000000000]
  U := [
    0x1a136411b4280a08f17a35557653a573d2950500571af6e027e7d,
    0x500c8c5345220305916f8510ae47b434195e6c793395221590960e34845f7f2b9c63354d773864281a3d882a0a]
  V := [
    0x1a054e415428722c931276aa28189117ad050ea17b286000933a17,
    0x54908f35ac98ac2944921c5d326810296b8e8c744e31844e96a44b0b68338e52438096921ea49d8803806a6899]
  inv := [(13, [0xa7998b7d6f61534537291b0d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_181_ok : n77_uu_okC n77_uu_c13_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 191)`. -/
def n77_uu_c13_191 : N17Cert where
  r := 13
  l := 191
  f := 12
  K := 62
  k := 8
  s := 38
  mu := 1439151346
  G := [0x1010101010101010101010101]
  M := [0xbe0100000000000000000000]
  U := [
    0x272a2090b1645b78959629111b408b281db2b503b93799bb507389,
    0x9a4a4a65a876959b7fbe105414148b6132a85c2366168c289ea8922c6b51616345b82fa4690f008831a7248f3e]
  V := [
    0x6e0eae0056ab45235607186216a95baeafa0222b25b78cb095b954,
    0x9a0b299c35b92048a32e598b98355d1fbea633815f415d3026746ab329963a69766375a65f9d4614715f4aa3a3]
  inv := [(13, [0x2c5884b01d4975a10e3a6692])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_191_ok : n77_uu_okC n77_uu_c13_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 193)`. -/
def n77_uu_c13_193 : N17Cert where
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
theorem n77_uu_c13_193_ok : n77_uu_okC n77_uu_c13_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 197)`. -/
def n77_uu_c13_197 : N17Cert where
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
theorem n77_uu_c13_197_ok : n77_uu_okC n77_uu_c13_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 199)`. -/
def n77_uu_c13_199 : N17Cert where
  r := 13
  l := 199
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2762592030
  G := [0x1010101010101010101010101]
  M := [0xc60100000000000000000000]
  U := [
    0x41532faead2d84421c7b276390281ca25566000f27ae4eb34f7c80,
    0x65abb0b218721cbbaa9478593153a2c0062e7455993e6ea2a2481416537f5bc04d1f6b7f9025008bb877586617]
  V := [
    0x52b51241725c3d9bb6893ca2190b59988a0283253d69026fb58aa5,
    0xb5219e9f4032658378be43bf6ba0c245c59d94183eb22e0410416d9816860c6b848f3a948986434f03bd265665]
  inv := [(13, [0x996b3d0fa87a4c1eb7895b2d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_199_ok : n77_uu_okC n77_uu_c13_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 211)`. -/
def n77_uu_c13_211 : N17Cert where
  r := 13
  l := 211
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2605477791
  G := [0x1010101010101010101010101]
  M := [0xd20100000000000000000000]
  U := [
    0x595a4b65c9c5521806b571ac84227ba636777b73612136493d923c,
    0x13a743c8786c1dce6e294822aa367702207b1e2148795d1b369a50036526014aca179abe702456a64a08825fba]
  V := [
    0xb6cb0f2f5557c7c45b345d5a52439b6128b78693121658759a5948,
    0x8fcc739e7e8b27626e3275804cd0671e22afad81919a67d20b5c68cd53517232a67f33773d73118acb12ca2e96]
  inv := [(13, [0x925110a26120b27130c28140])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_211_ok : n77_uu_okC n77_uu_c13_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 223)`. -/
def n77_uu_c13_223 : N17Cert where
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
theorem n77_uu_c13_223_ok : n77_uu_okC n77_uu_c13_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 227)`. -/
def n77_uu_c13_227 : N17Cert where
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
theorem n77_uu_c13_227_ok : n77_uu_okC n77_uu_c13_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 229)`. -/
def n77_uu_c13_229 : N17Cert where
  r := 13
  l := 229
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2400680410
  G := [0x1010101010101010101010101]
  M := [0xe40100000000000000000000]
  U := [
    0x707da24c2684b79162615d6c8bb084afceab2f088eca6890e0c6bb,
    0xa289da2dc803b0708344394bd9accf7714acbc9264a7aaa7af2fa9c1906cc5905e9dda512ea789499d8e1b1cce]
  V := [
    0x1ee14311c65b4e49134dc91b0e24a5b5151dbe888a6e9d08843a76,
    0x967e8674b8073f7ecf85a96b9ce46f7c439ba75f5b2d11cb024bafe1901fbe0c75273b46689272d8559277816a]
  inv := [(13, [0x58b0237bd3469e1169c1348c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_229_ok : n77_uu_okC n77_uu_c13_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 233)`. -/
def n77_uu_c13_233 : N17Cert where
  r := 13
  l := 233
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2359467013
  G := [0x1010101010101010101010101]
  M := [0xe80100000000000000000000]
  U := [
    0x974d586567e848b3d4de19cf4f3b710e8e6a577724395f227e75bf,
    0x136b6edf46220bad152cc32651026d71dabedcb0d3bf1f8d2b0253aa5b152e861551d7bf218d9221c135adbc9b]
  V := [
    0xddcded86e364650869ba193814503919b50524fe538aa0bc07c53,
    0xd526e2ac7a2e0d40899570a5d496a29cbe060e8a7db72addb8919527b09f64c8dac8c6b5b1d532d18c5356cf5b]
  inv := [(13, [0xd7c5b3a18f7d6b5947352311])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_233_ok : n77_uu_okC n77_uu_c13_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 239)`. -/
def n77_uu_c13_239 : N17Cert where
  r := 13
  l := 239
  f := 12
  K := 64
  k := 8
  s := 39
  mu := 2300233531
  G := [0x1010101010101010101010101]
  M := [0xee0100000000000000000000]
  U := [
    0xce110255e64ca1bc7d1857bcea177bd2852c6c21f32d6948a98a7,
    0x3538dabe2cb35b08c1652529cf612f9e51958d643f4bd38c01130756edda69bad7b26cdba17e609a289f06139c]
  V := [
    0xb4897ec6432c381a5ca9947976b60e296a291b1cb1d8b2e1a33327,
    0xed24e76185c769cecf3fda878f2a00638aaee0397adceabba8872ce83c80919c298b897de7a08cc0dba6700478]
  inv := [(13, [0x9337ca6e12a549dc8024b75b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_239_ok : n77_uu_okC n77_uu_c13_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 241)`. -/
def n77_uu_c13_241 : N17Cert where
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
theorem n77_uu_c13_241_ok : n77_uu_okC n77_uu_c13_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 251)`. -/
def n77_uu_c13_251 : N17Cert where
  r := 13
  l := 251
  f := 12
  K := 66
  k := 8
  s := 40
  mu := 4380524414
  G := [0x1010101010101010101010101]
  M := [0xfa0100000000000000000000]
  U := [
    0x281b8a932f5cb589b4cef784315b9d42f8c2cd3b88d8330dd1853d,
    0x90fa48141bcb0f23085cca7cbebfb2ec2cb2ee34429e1251679dcc01dfd7c14930882ff4401522e6144989192e]
  V := [
    0x9cb7be57b788a72ce829936e689c02c6f77166a13698d99db211a1,
    0xc3a9239d77853993719f7355915a1486817a2fa1e6398a54a24b7be2b51334c8155983b321be03f1325b671b07]
  inv := [(13, [0xc1874d13d49a6026e7ad7339])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_251_ok : n77_uu_okC n77_uu_c13_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 257)`. -/
def n77_uu_c13_257 : N17Cert where
  r := 13
  l := 257
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 8556510722
  G := [0x1008040201008040201008040201]
  M := [0x800040000000000000000000000]
  U := [
    0x3a061b6b76791862c9213fc9e5e31b509c450f80c0e88188a8c6df7db3406730701c2e9f,
    0x1a89de26b4d920ae8c7813974726cbd536d43ebacc0b2483144a813813014245e9a06e501484d4e844911984a2]
  V := [
    0x51b9400e51a0dc4a106938d32f9409089a7a7ba457c4943b715cd7759bc42f3161647e03,
    0x41f0b4f9561d09c3764b11522704299665263aec88470ebb8e2ae221b4b80a5b2381439573ad104902088c42d]
  inv := [(13, [0x27a79da3b453644e766284cc4b1])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_257_ok : n77_uu_okC n77_uu_c13_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 263)`. -/
def n77_uu_c13_263 : N17Cert where
  r := 13
  l := 263
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 8361305155
  G := [0x1008040201008040201008040201]
  M := [0x830040000000000000000000000]
  U := [
    0x1a23c3eb65dad81afa0b0910e9022828d65837bc4fc3725195c04157a49520541915d643,
    0x2aab4f0581a041f8567bb84ce47358002a8a052a995035e960508b6d1cd087762bccc103240c414007a385024b]
  V := [
    0x204474d835905f8064f3a5b61d0b1651e0a238ec62121528c1c1d402b5ea7a5188822c8,
    0x4a3b8de67748b96c57473a824c61980496b17f97cc67304a883cad07bfd6a283e17975010dbbd0c553136de49e]
  inv := [(13, [0x5b19428ca3c8a1bc8d1e3c94250])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_263_ok : n77_uu_okC n77_uu_c13_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 269)`. -/
def n77_uu_c13_269 : N17Cert where
  r := 13
  l := 269
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 8174807642
  G := [0x1008040201008040201008040201]
  M := [0x860040000000000000000000000]
  U := [
    0x4d22da8255f828323f013dc624147878800d48ab9bea426268680e2c2d8b67c80be54885,
    0x422fc4a386e424624202ba1c63717928f6b56eb90624930904fe1054ab946e1452960675030451c9f772f5a8d3]
  V := [
    0x2a30cc0c22fa3544e880b2044bf7d839dcb3848115c8171139ccc3140400a7b67be604e7,
    0x80556852432cddce43bb4e0c4077ba2085255a5042fe32a0da2595db65002f31095be7c3f2a5d8454a8e54c03]
  inv := [(13, [0x1f1f174f81499d4ae30a14920ce])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_269_ok : n77_uu_okC n77_uu_c13_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 271)`. -/
def n77_uu_c13_271 : N17Cert where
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
theorem n77_uu_c13_271_ok : n77_uu_okC n77_uu_c13_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 277)`. -/
def n77_uu_c13_277 : N17Cert where
  r := 13
  l := 277
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 7938712114
  G := [0x1008040201008040201008040201]
  M := [0x8a0040000000000000000000000]
  U := [
    0x838289c0b1439500c08209cee534530dac7a770309c863108d64a861369e8005d8fe2103,
    0x78bdca68b6024a0084823347a9630be8168b892242299638fa1a0a369610285350e408c16482dfe7237b0cee0d]
  V := [
    0x7282496cc878e940506c36d1d0b69bcdacce3e3c414b6872482227688221495781552057,
    0x35ad1c41e24af4a30d279a52cea471a848b31537d3c9a3e21dc61f7bb4cc67e798bdfced7c404f0ea6840db0ce]
  inv := [(13, [0x6aa54aa15752a8d42a7fafcfe3f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_277_ok : n77_uu_okC n77_uu_c13_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 281)`. -/
def n77_uu_c13_281 : N17Cert where
  r := 13
  l := 281
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 7825705536
  G := [0x1008040201008040201008040201]
  M := [0x8c0040000000000000000000000]
  U := [
    0x56ba1d2181795dfa89620a471113ec3dacc45e3cc5018140308ec586855788602aed9012,
    0x57aba04b90d04c1c9c693c528f0040b9e8cd411d4807b7a266050d463494821148a884470b121242332408fcfb]
  V := [
    0x2e8453c9216c190e884e2fe008810bd074016482ddce32e9c10ec752948305e7343d726b,
    0x6e035f0d4390c8cc25462359ed753a4e30521f400f0cb1c3e9f4ab3a8dc14c589064765d7b190da194387c183c]
  inv := [(13, [0x36360569781959841540bb480ac])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_281_ok : n77_uu_okC n77_uu_c13_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 283)`. -/
def n77_uu_c13_283 : N17Cert where
  r := 13
  l := 283
  f := 12
  K := 66
  k := 9
  s := 41
  mu := 7770400197
  G := [0x1008040201008040201008040201]
  M := [0x8d0040000000000000000000000]
  U := [
    0x52aa1c62d35c6014882a19814cf292a874da2d35c00594a36e161a3c35526743d0012ca7,
    0x1e1cc06d05a1a20822491a170581e8d10d0a6b16cc09014089b21322ad55c007f9b9c8b8049a4685943b29a502]
  V := [
    0x3c229e270103e9f21388bac61092236088e31e4218c7b07278a0b285bfd3e5928af8fe5d,
    0x4b88c3e0e7a83cad178d04494898813cfea57416c72b84e4004e2a8702c161655aa48e847389046cf34a5cba43]
  inv := [(13, [0x2baba0a414c3bc56826c854d8c3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_283_ok : n77_uu_okC n77_uu_c13_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 293)`. -/
def n77_uu_c13_293 : N17Cert where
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
theorem n77_uu_c13_293_ok : n77_uu_okC n77_uu_c13_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 307)`. -/
def n77_uu_c13_307 : N17Cert where
  r := 13
  l := 307
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 14325884401
  G := [0x1008040201008040201008040201]
  M := [0x990040000000000000000000000]
  U := [
    0x728e9b21980cc0626b6c3b456d871c7a2c302c80d82b2543b8651e5c011dee55da117a5f,
    0xb9f98ebb0f148021f70c0e46262e1ca3e9a4e84dccab25bc1caa17bb50060427b30349b928a5452e622b58293]
  V := [
    0x3eb20e8567f0e6026d0c1b44ec49947405326abc202f27aaddc2de5096a20f15231d7279,
    0x85ba0fb2293204510b303de0eaa78b2c530006b60f8d257becda9e72c3d40677b49d80304e1a5e606082e8a901]
  inv := [(13, [0x3b3b05ea58d979a81746c0c8cbc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_307_ok : n77_uu_okC n77_uu_c13_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 311)`. -/
def n77_uu_c13_311 : N17Cert where
  r := 13
  l := 311
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 14141628654
  G := [0x1008040201008040201008040201]
  M := [0x9b0040000000000000000000000]
  U := [
    0x7d89cde091f0e5422f61294e6e295cc5881e9ac51721e521f05eef0f32d792199979eb15,
    0x72b8cae31282a57c771f8b43aa16bb4d2a1f73a49b48329b0c5c6201b7a44c88d3e5ca380e4851c099a8290891]
  V := [
    0x1323003170a120cc8801ca5f6d258968f8ce1707e193228240350b681d1344c2fc54520d,
    0x2e01cd4be838e668fc94c0e44da2fa3cc090273d5fcbb0a1911ca13fc043efc0a014da9410905cec3942d1ab34]
  inv := [(13, [0x8fc1dded75fa9d1e772f91c5e17])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_311_ok : n77_uu_okC n77_uu_c13_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 313)`. -/
def n77_uu_c13_313 : N17Cert where
  r := 13
  l := 313
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 14051266809
  G := [0x1008040201008040201008040201]
  M := [0x9c0040000000000000000000000]
  U := [
    0x6f2c1bec821499c8b07329e2c9f6085d9aff403e1cb3477449204a7d290983f2311c406d,
    0x97a9d96f43919932b54f2a92f1d2516893179106d70ba0b8f44ca883a09583b9b31e6737339103ee12541534a5]
  V := [
    0x292b4488c6c9f144984f292425d4638de71185484b6be5b92850896ba59581606404e80e,
    0x7b85d565806b2cf8c1829ca08538ecad84b21d8d20633388d41d386604a4ed705474c32f790f1d0a50e3562515]
  inv := [(13, [0xc0c090603c24150c06c3c21120])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_313_ok : n77_uu_okC n77_uu_c13_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 317)`. -/
def n77_uu_c13_317 : N17Cert where
  r := 13
  l := 317
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 13873963758
  G := [0x1008040201008040201008040201]
  M := [0x9e0040000000000000000000000]
  U := [
    0x3b4b99e966b07a21327e1fcf22e191ba526946c8107077b468a0a84faf6070f9ac4e4e1a,
    0x142102b24327566425291422d08ba29f8b231241d48b36ca5530132a34562f75924ee499132274d94eca904b1]
  V := [
    0x74be05e06092926a198e9c85a3791b14e10a2ab816b0e893360ce23947a1e91434454e99,
    0x6196cfb369b0e4167328a9966834e1e5c6a861274d60a6e461023b279887c0a4a09dae943aa68b05c52b763810]
  inv := [(13, [0x6192618920c36cc324550c1e679])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_317_ok : n77_uu_okC n77_uu_c13_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 331)`. -/
def n77_uu_c13_331 : N17Cert where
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
theorem n77_uu_c13_331_ok : n77_uu_okC n77_uu_c13_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 337)`. -/
def n77_uu_c13_337 : N17Cert where
  r := 13
  l := 337
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 13050583120
  G := [0x1008040201008040201008040201]
  M := [0xa80040000000000000000000000]
  U := [
    0x1ebb83e844cc767ce98e536405b1c95620f8773b4c3008cb686202501181ede10495fc7c,
    0x21a9120cf87a1690af39c41d69a8a269c24477410166055b3a96bd812d852ad7a0bc22fb9ba65892f2985cf8a6]
  V := [
    0x170a08e943740a5c4499afdd49d1cd342b1c35c2a5d0754474a4b04dcca6a3a0f4b62241,
    0x36a6628b9838a9d2a015c8e9a6c7eaf9f61344b60dcda8ac3272f6233c654f104285f0bd0dbe4ed249504d6507]
  inv := [(13, [0x9bc7606e967ad53681339346619])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_337_ok : n77_uu_okC n77_uu_c13_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 347)`. -/
def n77_uu_c13_347 : N17Cert where
  r := 13
  l := 347
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 12674485623
  G := [0x1008040201008040201008040201]
  M := [0xad0040000000000000000000000]
  U := [
    0x96b7a78299c26cd69c2951094c42c1f17cdb0f1a8ec5ea2cd822f6a11c2283c5428cce45,
    0x130241eb727b89bd535c1915ea074bc24d2a6153002617690c46338e0b2566527cc4764e6e46876ea17be15755]
  V := [
    0x78d25a874171e0db459518c787015ad811143cb9ce0f30641c56372ca619234422e636f8,
    0x4f3a21ea01d40ceceb9292606779f0e1b303969e9baea7f4f566fa483b257395b2b062494fa2a34df78ac0e54b]
  inv := [(13, [0x28281e1401aa15ab250d1a9750a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_347_ok : n77_uu_okC n77_uu_c13_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 349)`. -/
def n77_uu_c13_349 : N17Cert where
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
theorem n77_uu_c13_349_ok : n77_uu_okC n77_uu_c13_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 353)`. -/
def n77_uu_c13_353 : N17Cert where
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
theorem n77_uu_c13_353_ok : n77_uu_okC n77_uu_c13_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 359)`. -/
def n77_uu_c13_359 : N17Cert where
  r := 13
  l := 359
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 12250825937
  G := [0x1008040201008040201008040201]
  M := [0xb30040000000000000000000000]
  U := [
    0x37ae0a2ce16a30d44d5aa2cf6313c1853d460c87a6468582467a8b66ac6c00405b5dec61,
    0x699d02ca0a8ce1e6ec65918162c35970d2fb59b7ddeb238d5dcf5e76144c61c8fb2a02725a23c707196a05cacd]
  V := [
    0x9750e7acb12821213985d68e68d8c272541a89a50191cae9647f4069030c09a2a474b829,
    0x87b997c1897b98963712d714ce7b3592c2ae5ab92c23e81c867e44b31dc280da28ba8c415ed460a5d52496a808]
  inv := [(13, [0x454506ec1a59b9f01b52cbca4dc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_359_ok : n77_uu_okC n77_uu_c13_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 367)`. -/
def n77_uu_c13_367 : N17Cert where
  r := 13
  l := 367
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 11983777960
  G := [0x1008040201008040201008040201]
  M := [0xb70040000000000000000000000]
  U := [
    0x61b36327e30b2ab61898d00943cb4cf89cdf47cfc7cd035c55b0139dbf8acee31c645b6c,
    0x9207aaa2d843c2a6a838aea10937b3a1faef9e1545c1a749b644caa22ed241c22a565cb2a143d234c83db610a2]
  V := [
    0x122769ca352a92b877a9aa55367a3a81128731a90b8a8019ddd8e457592b28300102770b,
    0x19d25ba71b0266d4771731ded6d10954a956454a688762d1444e734eb2ea9674d2cc44449d0e066d6261251b2a]
  inv := [(13, [0x7f234391a548e26cc52a549c270])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_367_ok : n77_uu_okC n77_uu_c13_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 373)`. -/
def n77_uu_c13_373 : N17Cert where
  r := 13
  l := 373
  f := 12
  K := 68
  k := 9
  s := 42
  mu := 11791009414
  G := [0x1008040201008040201008040201]
  M := [0xba0040000000000000000000000]
  U := [
    0x444fde62269a3c5cdc638cdacf9020384a30ae418b0a32eac2ac31a7c223a22703342a1e,
    0x5d38cec4c059ecc168183e9f0b546a0ed36d9159545599cd1cd4eeac881067811418e87e0f415de3460dcc0857]
  V := [
    0x6124d048c238a5a848b72ed3667a3a2ece1d8a51a004d704d2005a143ec6acd670483ae8,
    0x27b0cfd1f0dda8326714188db6aafca9164ab33506c118ccf2556c27bf262d72b810dcfd758b513184949c18fe]
  inv := [(13, [0x2b2b205581ca3dcb3b0e1c9911e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_373_ok : n77_uu_okC n77_uu_c13_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 379)`. -/
def n77_uu_c13_379 : N17Cert where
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
theorem n77_uu_c13_379_ok : n77_uu_okC n77_uu_c13_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 383)`. -/
def n77_uu_c13_383 : N17Cert where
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
theorem n77_uu_c13_383_ok : n77_uu_okC n77_uu_c13_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 389)`. -/
def n77_uu_c13_389 : N17Cert where
  r := 13
  l := 389
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 22612064325
  G := [0x1008040201008040201008040201]
  M := [0xc20040000000000000000000000]
  U := [
    0x60391942c4790c6cc424359d49c159ded0babca04e93d5e8edd71b9400cb4f8570354217,
    0x1c87d535b585917ec978d3dc67e604f080900d96832669d09d79324313c8c1a413e19b83703d95414c123e2783]
  V := [
    0xb3be861d4f4f1c2570822e476e8b95ef007204ad62bc171d9ec920e3be916a405f2cc94,
    0xd1ad2e99aad004d3c29d65c07a603683a2367b890277332aac8beb9a60ae6d56c46c847c23064775aaa122aa6]
  inv := [(13, [0xb3d26570d77b4566953b964761d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_389_ok : n77_uu_okC n77_uu_c13_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 397)`. -/
def n77_uu_c13_397 : N17Cert where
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
theorem n77_uu_c13_397_ok : n77_uu_okC n77_uu_c13_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 401)`. -/
def n77_uu_c13_401 : N17Cert where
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
theorem n77_uu_c13_401_ok : n77_uu_okC n77_uu_c13_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 409)`. -/
def n77_uu_c13_409 : N17Cert where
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
theorem n77_uu_c13_409_ok : n77_uu_okC n77_uu_c13_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 419)`. -/
def n77_uu_c13_419 : N17Cert where
  r := 13
  l := 419
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 20993062106
  G := [0x1008040201008040201008040201]
  M := [0xd10040000000000000000000000]
  U := [
    0x6f1cdb3261c8ef36ca710bdcc138b93c4c1cb903c718086486c86a37cb70138b6a26ac77,
    0xaec388b9211879877586224dc64c3d696cf31ec981a1c6954eee85d12ddef88a1c0d059392d34242dac18a5e31]
  V := [
    0xce9580aa16a48660af7f892defccfe7ebe59b4455077e61c2194eb1e4bab1970f41e6f41,
    0x8800834a7d00430a698f5f10070cd98a5a23c89905513bf4895b3db934111406f0def1914a642ad74a158cdd92]
  inv := [(13, [0x91284414260902c4e13060a0280])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_419_ok : n77_uu_okC n77_uu_c13_419 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 421)`. -/
def n77_uu_c13_421 : N17Cert where
  r := 13
  l := 421
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 20893332595
  G := [0x1008040201008040201008040201]
  M := [0xd20040000000000000000000000]
  U := [
    0x282148499bc9c214983e387281058d70d1591cb892d720d99f2c06add22a00109281f2de,
    0x822180da42baed8f44c0849e164154f52102b21a938f3210c4e292413f0e0165aaadc238b74f0af3348a848655]
  V := [
    0x9fb3d3ccd5a3f5fb1616cf0a64f5540a64b794e08be2c3463c94881597ac410916118539,
    0x43e51d493c9b893cb7765720c82b66814d68c7b04ac8bcabee2f0b0b54a32f8acde29d640857636ae3297ab401]
  inv := [(13, [0x81986c8c21048d03847110286a1])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_421_ok : n77_uu_okC n77_uu_c13_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 431)`. -/
def n77_uu_c13_431 : N17Cert where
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
theorem n77_uu_c13_431_ok : n77_uu_okC n77_uu_c13_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 433)`. -/
def n77_uu_c13_433 : N17Cert where
  r := 13
  l := 433
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 20314302592
  G := [0x1008040201008040201008040201]
  M := [0xd80040000000000000000000000]
  U := [
    0x52e418548294428a09c1dc359641201a8f776ba8af72c661eeb4febc8a8e66c2f21b3afe,
    0x940a64342120db26772692a6a8c6f39c916a4b860d55500d14920e73985007d5703c994162888a4be613a71381]
  V := [
    0x13a1a3ced686980ca86f3e718875c8db28f53a8015e2f329751f1a10c2f09821712970b0,
    0x41a81fe805168d2235558533aab76d454095c1490838382039c361049cd3b2f9f28c9228b20080a4e9c43194af]
  inv := [(13, [0xa6ba50a21b74294c42c7cad8e63])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_433_ok : n77_uu_okC n77_uu_c13_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 439)`. -/
def n77_uu_c13_439 : N17Cert where
  r := 13
  l := 439
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 20036658365
  G := [0x1008040201008040201008040201]
  M := [0xdb0040000000000000000000000]
  U := [
    0x5ecc03324601f1ee76088f9b86bd4966eb15aeb6cd4b606a36463bc7c7e5e7c8b3b29ed4,
    0xd4c04e2c4ab235cf0360ba73e5773e3b48c535401795d3c3f4f65b1cc2126d26b2154d4677b9aaaeb370173753]
  V := [
    0x884280c55d88f57b5802833586446cb5c8afd3866fe6c8e46e784d75362b59d466ccb320,
    0x52eb13a7a32baed9b3a15dd7b76539aeacef2dab5301bb6043459a5b806ea7007836ac00d6dcc44aa80d1a80da]
  inv := [(13, [0x43c3b2a65765cc86caa8885512f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_439_ok : n77_uu_okC n77_uu_c13_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 443)`. -/
def n77_uu_c13_443 : N17Cert where
  r := 13
  l := 443
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 19855740457
  G := [0x1008040201008040201008040201]
  M := [0xdd0040000000000000000000000]
  U := [
    0x87808b6548c3c444f8a947c5a96be44cc58807aa74a88713f06151b4ce71a660b8ce461c,
    0x23b90ae53a582850fd2bcfb425bd804188c12dab1e430c4b5198470c5b28d8a60b6ad42b91b64547da8a42807c]
  V := [
    0x6288ed576a6000614c8497d87677930d1646c4a6f50061e445e26a4f93880d9ac0ce1f45,
    0x1fe65fb6ad1c6180d7a4452e63b635c12e5663ee4aee8146d4aa67d2d1f251f05d3eacec761e07af636579699b]
  inv := [(13, [0x11110cc8855331dd1099552ed98])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_443_ok : n77_uu_okC n77_uu_c13_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 449)`. -/
def n77_uu_c13_449 : N17Cert where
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
theorem n77_uu_c13_449_ok : n77_uu_okC n77_uu_c13_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 457)`. -/
def n77_uu_c13_457 : N17Cert where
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
theorem n77_uu_c13_457_ok : n77_uu_okC n77_uu_c13_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 461)`. -/
def n77_uu_c13_461 : N17Cert where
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
theorem n77_uu_c13_461_ok : n77_uu_okC n77_uu_c13_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 463)`. -/
def n77_uu_c13_463 : N17Cert where
  r := 13
  l := 463
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 18998041085
  G := [0x1008040201008040201008040201]
  M := [0xe70040000000000000000000000]
  U := [
    0x6b3d8c0cea2921e2b163e26eee4b9bc83f90084a2456a8e71b0ee58a2a2a49c1454c5dcc,
    0x5cbda2c20069b71f464318acc8ed2256358083b369c0b6a5ec8c9563dc099812150d3e903dc1559be072025398]
  V := [
    0x5f310600f88ee80892bc269a4116861304694e095430b7872a12ec77bb04cd1a66a6fc11,
    0x30679668873705cd9a98baf7e90ab0c51a63900fb8d94453a260e1c85cb114123074efb5359fd3a01df44c710f]
  inv := [(13, [0x595908ef9d5a3a80236ae1cd51c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_463_ok : n77_uu_okC n77_uu_c13_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 467)`. -/
def n77_uu_c13_467 : N17Cert where
  r := 13
  l := 467
  f := 12
  K := 70
  k := 9
  s := 43
  mu := 18835316965
  G := [0x1008040201008040201008040201]
  M := [0xe90040000000000000000000000]
  U := [
    0x9b12c432a500471877e1a2eca4f47ad390e9e5371959a6f644d4e12322a4b6043a1522e9,
    0x8e3e249d12183509ce02a32a41988d06996ec44de8cd100131d75039f2966f35f991d22b9aaba5fa28d186824a]
  V := [
    0x6a90f13a0d22a1fc1e430868a7ab6ad163210adb32d4dc6888a02520c9ece835f546cd20,
    0x4394dcb11dc23031647361ba4aec3881c48f38849a3000d10e1928aa090a7296480a03bc3c31f24af0d4a0685c]
  inv := [(13, [0xd7e2ecf438fbedaeb3479ac8e23])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_467_ok : n77_uu_okC n77_uu_c13_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 479)`. -/
def n77_uu_c13_479 : N17Cert where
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
theorem n77_uu_c13_479_ok : n77_uu_okC n77_uu_c13_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 487)`. -/
def n77_uu_c13_487 : N17Cert where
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
theorem n77_uu_c13_487_ok : n77_uu_okC n77_uu_c13_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 491)`. -/
def n77_uu_c13_491 : N17Cert where
  r := 13
  l := 491
  f := 12
  K := 72
  k := 9
  s := 44
  mu := 35829299480
  G := [0x1008040201008040201008040201]
  M := [0xf50040000000000000000000000]
  U := [
    0x51c9b9b120942095dc86950ad78b91b82862b51206a57262f907111b0146188e287d1082,
    0x8c1e83cffdd05e309a7065a34629c6c10196e961b174eacf4fb2051c0be6773e50758d5bc740cd85ea192ba281]
  V := [
    0x119b2bd832ef7ad163efd47cacba17396f55a4a8cef07d4ce77a61af1071bce7c31dff2d,
    0x41f0a1eab864bda19dcb8a7786aa53c6faeadc9c72261baaa50c1dac512d50b740cb98f122c12c8acb263d1bb9]
  inv := [(13, [0x4bcbb8a718467c96e2bc8957953])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_491_ok : n77_uu_okC n77_uu_c13_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 499)`. -/
def n77_uu_c13_499 : N17Cert where
  r := 13
  l := 499
  f := 12
  K := 72
  k := 9
  s := 44
  mu := 35254881853
  G := [0x1008040201008040201008040201]
  M := [0xf90040000000000000000000000]
  U := [
    0x69a2d519e8f766e3e7f67388245477cb5f0a93be477a7560108b4716b01ed4e32a65bb25,
    0x8e210dad26a56479f77845e36e85887b513af47057ef2364496c3dd2b5958b33ad8a5a9bb9daa3ed9d0d82dba]
  V := [
    0x54cc143877f1025ed92755b5883b273b196bf2cbeeb82356086e8d44058096aca97a9d39,
    0xe58e86532958f476ca762ec44ab4ce7cc86782eb55b9f43ba8c9466a0487716e493b4064609ade321956fc4bc5]
  inv := [(13, [0x999cf4ce61356533cc86132febf])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_499_ok : n77_uu_okC n77_uu_c13_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 503)`. -/
def n77_uu_c13_503 : N17Cert where
  r := 13
  l := 503
  f := 12
  K := 72
  k := 9
  s := 44
  mu := 34974524940
  G := [0x1008040201008040201008040201]
  M := [0xfb0040000000000000000000000]
  U := [
    0x6e58674ea253af5587aaddb000f836918d16154d722f68e5fe54bdcad873b77920df1ec0,
    0xdfac6641f582775656b188d6638619f79a428519b687be5f5cf8b08c40201a08ab0eab3b42c1f77e076f3f05b0]
  V := [
    0x5d3dcc8f25037802047c46d3bc01c5b1974585f0965b0ac7987edebcec647c32dab10e4a,
    0xa6131c92849cc4e3f5a0ab134a65e6f12def5b51d2cbee7b3195a38f32d9632be2300edccbded34fd0b8f98788]
  inv := [(13, [0x3a3a2b9d026b066ba91326a1d82])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_503_ok : n77_uu_okC n77_uu_c13_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 509)`. -/
def n77_uu_c13_509 : N17Cert where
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
theorem n77_uu_c13_509_ok : n77_uu_okC n77_uu_c13_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 521)`. -/
def n77_uu_c13_521 : N17Cert where
  r := 13
  l := 521
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 67532384048
  G := [0x1004010040100401004010040100401]
  M := [0x820010000000000000000000000000]
  U := [
    0xe17a0583113c8b7d58434123399236c459060df5b9b0495e36f93f338d258208775f673de15c1330c49d2f907,
    0x3e1065e57527016134555d899718814e48a6f1bc36d737e53269d576f1f12ec594394d7607734c34715f3108d9]
  V := [
    0x5f167ca04943075c9b13dc58089c58dab6347b4787d811316210a6205e171693e18225d4d44c3f2ed7c130ab,
    0x64201021337b813555ac3985a2615c6049d0d57b3d8236d5b82d99769c2d48cf51f4f71b0f668d012209946c1d]
  inv := [(13, [0xa0501e0a0320f0461405a1906e1e0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_521_ok : n77_uu_okC n77_uu_c13_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 523)`. -/
def n77_uu_c13_523 : N17Cert where
  r := 13
  l := 523
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 67274134014
  G := [0x1004010040100401004010040100401]
  M := [0x828010000000000000000000000000]
  U := [
    0x3a5bd17d125b06b284af2cde74ada85cc11518dc5d01c77804271383d9a04e45d26148450f63fcd873cb04f41c,
    0x6f1532954667d2304824110156448f661d622cf2819367087f764577cd1d6f44c1edd55cca17ddd90658a28cdb]
  V := [
    0x3bdb50c5175298a6cd825088880df8191b73b02c15c6241905170bc37df7138e557d6922c3a3358406065349e8,
    0x4d0ce799941a9171acae7e5605989463da52407e5fcf701c5112127740e96b0ce1c0551c4ed66c047f0115ec58]
  inv := [(13, [0x5a8c90a1923c4506e9191e1e2504a0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_523_ok : n77_uu_okC n77_uu_c13_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 541)`. -/
def n77_uu_c13_541 : N17Cert where
  r := 13
  l := 541
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 65035807928
  G := [0x1004010040100401004010040100401]
  M := [0x870010000000000000000000000000]
  U := [
    0x74c82094bf4fc87614982ecf33111a7bd9e7c5dc680f6008916b9533785f684932859d084cd294066ccf433504,
    0x7d195a15e4494f09596521d55f47c3d0a129d086a5017f02c695086b8b43fa155f9c46ee1a4b5014240e17451]
  V := [
    0x3ecfc3c81d12dab41c5d2d068018633321211d814944a77908745fc5f09c19c272c1c014831551802a13f47113,
    0x40941106077e05c784ed4c4fc4d1a2474d803d476f80112888078195108113c4e8700c518977dcb06184b1b960]
  inv := [(13, [0x341a014d237cca65d8293e5c91f14c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_541_ok : n77_uu_okC n77_uu_c13_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 547)`. -/
def n77_uu_c13_547 : N17Cert where
  r := 13
  l := 547
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 64322435263
  G := [0x1004010040100401004010040100401]
  M := [0x888010000000000000000000000000]
  U := [
    0x6741f2c13b4215b468a9299e23a031682177407752dde4d84988a107cdb74e44e668f571904606190acca1a0b6,
    0x321f21e44b72481515f91bd2201d00284ec13d8e605dd30dd02ac520051a0c1925d8d13bd6c2851074922041e8]
  V := [
    0xc1e4adc56851434215229695b188535cb4c8f95a04c6b0756b4fc419023c1e27b9ae35035510f665c44679a2,
    0x4990d260ec14ce85182f249300fc041a8ec20cc2711435c1412084611d95655fe08dd83ac025f48d164ec4e96a]
  inv := [(13, [0xa8541f8a8348fc499505e9a4739f8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_547_ok : n77_uu_okC n77_uu_c13_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 557)`. -/
def n77_uu_c13_557 : N17Cert where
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
theorem n77_uu_c13_557_ok : n77_uu_okC n77_uu_c13_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 563)`. -/
def n77_uu_c13_563 : N17Cert where
  r := 13
  l := 563
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 62494444208
  G := [0x1004010040100401004010040100401]
  M := [0x8c8010000000000000000000000000]
  U := [
    0x7a0c57e2e1b9de8822d03497854d85507118cf98b6182c490879da72d4d6b87a49923165846d6234f08f71dc2,
    0x4448e860087a5d50516e520c93491c4351670607305171c060011887386f891770c62260627648a78b13c19163]
  V := [
    0x37613120e660593049e65ade8794a93acfc36c3c44dbf15c401de0437e294710354d131bd4e1a9216e06f0d4c5,
    0x88a0d4aded7f210304204da0b5eca2034061998370603599df110d678d2a5311e848133ec6b57d6b6ac2354190]
  inv := [(13, [0x6c52f2b42b7715a3605681d8540c81])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_563_ok : n77_uu_okC n77_uu_c13_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 569)`. -/
def n77_uu_c13_569 : N17Cert where
  r := 13
  l := 569
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 61835451826
  G := [0x1004010040100401004010040100401]
  M := [0x8e0010000000000000000000000000]
  U := [
    0x608957dc6b52c2b2e82b7f9145b1b312d2c3189822181855d6489b524c4f305588249960028354b45b54e8420b,
    0x758222ece08047f55c79618af2b13e6211b5f4bb2d61c5ae0b75dcb5f63026cc6111c147202021c357d955d576]
  V := [
    0x8d1e387ce9834455b08d3a8240b0573944d00d193895d2f04635c4388c936b8f20a871091e04be20540c3489b6,
    0x20167549533383f684216bc724902b65d9814496316002506114d0830df34721e4c86c428dc451ee8d84a8657d]
  inv := [(13, [0x2bd5e834834c9e115d066d42b36989])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_569_ok : n77_uu_okC n77_uu_c13_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 571)`. -/
def n77_uu_c13_571 : N17Cert where
  r := 13
  l := 571
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 61618865305
  G := [0x1004010040100401004010040100401]
  M := [0x8e8010000000000000000000000000]
  U := [
    0x4ad620a57a0d84e09a036add2804b43411b880a31bdbc17d52761d03b0e72056f6881f2954f6dc05830e044164,
    0x6e11b291aa284497695217a09025720b4bb5d567134f06f4267d55532ce43588462e1d134112698d76def069a3]
  V := [
    0x73034828b97288620c73489cd4754521a1b678f90e527329eb5061e4cd604513c2ece21a5255890929d0c639d2,
    0x398c68654f601fc4b0c3875887fd8e0145707a017a004254b980d0a2099a6f5176b56486c6169da1124fc3c009]
  inv := [(13, [0x83de36dd8b57d3341cdb2bc8315c2b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_571_ok : n77_uu_okC n77_uu_c13_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 577)`. -/
def n77_uu_c13_577 : N17Cert where
  r := 13
  l := 577
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 60978114539
  G := [0x1004010040100401004010040100401]
  M := [0x900010000000000000000000000000]
  U := [
    0x6de08191283c49e17d19825988dc846d1f8419d16b02f4d1957d01d50da33b480429bf8218459d637a1dc6b832,
    0x750253b1be325f908a024e1422347f6ed7a114977f5bf86061391ad63e052206f7a0710a430139731a079019a5]
  V := [
    0x20a305307d60206608f85886d821330a0973d9118ed191d9b0588e6061b0584263d9210e089441010c8b13f091,
    0x1e8b82ee2c2ea383f527885f52d0cd55c17248fe71c0a5f0192f63322a241a5990b53f321f6098635645200d2f]
  inv := [(13, [0x58c857a10a0b18f2c6144d8586ecdd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_577_ok : n77_uu_okC n77_uu_c13_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 587)`. -/
def n77_uu_c13_587 : N17Cert where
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
theorem n77_uu_c13_587_ok : n77_uu_okC n77_uu_c13_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 593)`. -/
def n77_uu_c13_593 : N17Cert where
  r := 13
  l := 593
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 59332836575
  G := [0x1004010040100401004010040100401]
  M := [0x940010000000000000000000000000]
  U := [
    0xc1af49d5226005159836bce044c6000d5e202253c06a87227739405b8fa2089a581423a9a10e48b08c005a906,
    0x3b4a748d8f5a2232a9c857dfc6be0444cb878925868d2794345f4ce2c0406c896335a3275f439d7f8d84042189]
  V := [
    0x32a264364f4e952360fa4f521192483cdac928af31db1754654c0c83dc3d924db275a336e1f52d52891f162cc3,
    0x21c4c0914f1e5d96ea1e4500c16043600fc2191e3f9d23c4df09d12215644a5d81181506052761591696f44571]
  inv := [(13, [0x391c816d3f88cb66682d445f52216c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_593_ok : n77_uu_okC n77_uu_c13_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 599)`. -/
def n77_uu_c13_599 : N17Cert where
  r := 13
  l := 599
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 58738517678
  G := [0x1004010040100401004010040100401]
  M := [0x958010000000000000000000000000]
  U := [
    0x8e5fd2904b21990601f10bd4c8104e1f955431f02756a479307a919854d10958c2562a144186ad54668ab32592,
    0x18d4561820840ba0881d6364f70972461c45d5932f00d536152bcef260d71a9537b6473c08365451024ae93052]
  V := [
    0x8cc017b243290891105b01ca58fcbd5744c2b5e53690d75ccb81e2e7a00f61d4244c078c90b792085f5f90bc0a,
    0x64d7d894dd4249f7de29525bc7123b5d0258e5155099263d1b404fb078f3664b5615ec828bd1d5b4669a28d401]
  inv := [(13, [0xb85c228b83991450970679cc7ea28])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_599_ok : n77_uu_okC n77_uu_c13_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 601)`. -/
def n77_uu_c13_601 : N17Cert where
  r := 13
  l := 601
  f := 12
  K := 72
  k := 10
  s := 45
  mu := 58543048401
  G := [0x1004010040100401004010040100401]
  M := [0x960010000000000000000000000000]
  U := [
    0x7e07e1541d7508b1a433411b44a4e110935624fa5e4c1505ad955d12619825cb024e420a62e24d066551c5e64a,
    0x730840b1c473d334a0384b016480ee1b0922acef548e45298f2fdb78c2102c9f6285ea60c6480c796548958820]
  V := [
    0x13ce35d0f640d8d2393d3b5d44623264430428f80ce216e03c249b12799f0c8250b46f889f0408d92352e470ae,
    0x251e57092c7001b93db18edd4164eb6d8eb289618994b890f60ccf71c9d27cc2b00e1e535184a0f3724923682b]
  inv := [(13, [0x680e70b9ce4545c7f14322a2a5c4b8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_601_ok : n77_uu_okC n77_uu_c13_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 607)`. -/
def n77_uu_c13_607 : N17Cert where
  r := 13
  l := 607
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 115928738349
  G := [0x1004010040100401004010040100401]
  M := [0x978010000000000000000000000000]
  U := [
    0x9c911465b60083785868a60c55cca104824adae1d63b8e48b1557e080104e15a6e1063fca68e9757bcc54e197,
    0x718584b8b63fd27480b528d1b90cf5685d237d9d95e4e52e581459a70ccc3bce56990b6b9c795cae1820275641]
  V := [
    0x1ca0c330844bd500486f40d9527d3d0f121279ce169876944b2d24f3653c5a95d0b02577a587fc7f78d401b004,
    0x5dcfa539f98d89e120c20a0b37b015615c7372387705361e203da4a424c77f99482096135582a09e8397f979b0]
  inv := [(13, [0x2311869230174e95d6010b8ba519d2])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_607_ok : n77_uu_okC n77_uu_c13_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 613)`. -/
def n77_uu_c13_613 : N17Cert where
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
theorem n77_uu_c13_613_ok : n77_uu_okC n77_uu_c13_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 617)`. -/
def n77_uu_c13_617 : N17Cert where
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
theorem n77_uu_c13_617_ok : n77_uu_okC n77_uu_c13_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 619)`. -/
def n77_uu_c13_619 : N17Cert where
  r := 13
  l := 619
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 113681331467
  G := [0x1004010040100401004010040100401]
  M := [0x9a8010000000000000000000000000]
  U := [
    0x8c5b13c5e66ccf5a2385f1f7759340a82781a5f3b9525f0451fc6d601e4485384089e8989f2e15f38510454f2,
    0x2949011c011a6332f1a7130870a54a4fa4f684ee50a33618bf2dcf85c49599a086cd317089005d2541639109bc]
  V := [
    0x5ec1f3346c0a5a05883d3cd9477ccf63d057813c8097d99d2d04ce43d454549580cc8c4b86c0681493ce256cba,
    0x24cc56c40b4a97326126535b03619c360d87a92707c1878159415e3380523c8904295d8f080278b80a9b4305f0]
  inv := [(13, [0x3b9dc17d4d8ecbe6b02f4760b2397c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_619_ok : n77_uu_okC n77_uu_c13_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 631)`. -/
def n77_uu_c13_631 : N17Cert where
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
theorem n77_uu_c13_631_ok : n77_uu_okC n77_uu_c13_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 641)`. -/
def n77_uu_c13_641 : N17Cert where
  r := 13
  l := 641
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 109779632103
  G := [0x1004010040100401004010040100401]
  M := [0xa00010000000000000000000000000]
  U := [
    0x1d5da7c1457da0d650327b67d96d2933d76188408d44a6aa15751d588d2e802370b4502458f4463825c858d146,
    0x104a90cd204414d504e52fa35544194a05b7adbf50cf14a9798edbf6b4083cca9121eb096760597224d02015d9]
  V := [
    0x7cd08886011261e40212161c69597a0858f09a0b26e7f8ad2446e278390356e13368432487058d075b00c96812,
    0x3a5001566b4ac05969204fc59095757680979c0095e67535ff20d748e2703793d9ade762e251fe343bd95495d4]
  inv := [(13, [0x7b559314318798a3d86293dbb49c93])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_641_ok : n77_uu_okC n77_uu_c13_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 643)`. -/
def n77_uu_c13_643 : N17Cert where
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
theorem n77_uu_c13_643_ok : n77_uu_okC n77_uu_c13_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 647)`. -/
def n77_uu_c13_647 : N17Cert where
  r := 13
  l := 647
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 108761582964
  G := [0x1004010040100401004010040100401]
  M := [0xa18010000000000000000000000000]
  U := [
    0x239f299da1478dc820e62d6260044b2281a261c683de3611bd24199655c79ecb8005732213761d7b546127c824,
    0x1d4000cd8e0f96a744f7754ef5491a5d9ed54a002b18b73a406f0a62cc3f8ac5c34dd12650e5023201a6f1be29]
  V := [
    0x5a08730a461edc89e4ee299d8614664325f37cb408d8804c352210f57c6a37c072500f6855624d9d792542a923,
    0x4d0d4151d29c527431b7694ff1d14105d29971e31b0d67f02ca09d5301d78712c9195f6b511894ec506070ba0f]
  inv := [(13, [0x31d8e954955722318d2a7c4313e1bf])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_647_ok : n77_uu_okC n77_uu_c13_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 653)`. -/
def n77_uu_c13_653 : N17Cert where
  r := 13
  l := 653
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 107762242233
  G := [0x1004010040100401004010040100401]
  M := [0xa30010000000000000000000000000]
  U := [
    0x2b5fb141188a80e1cd08268ae26008434404a2869048c475140c85b3ae10715cd6b979621ab7f9d14182351818,
    0x91cd39887f4ad449fa395b8293fdc37183a3256c834ae5fe5c471b49d5a2725e407503a215a55c147b6774c933]
  V := [
    0xb62f7c4b93f840531bc80e246222f71de776406799373f17f22ddc7b90c6d8679b9312a89505646950db9f8b1,
    0x905186353351a1432e57109c20e8fb5da46a20d326d171a6247f4ce635a1905b48b4a60564695a613b8354303a]
  inv := [(13, [0x710fb0c9f64b4648a15f25a5a644c8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_653_ok : n77_uu_okC n77_uu_c13_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 659)`. -/
def n77_uu_c13_659 : N17Cert where
  r := 13
  l := 659
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 106781098904
  G := [0x1004010040100401004010040100401]
  M := [0xa48010000000000000000000000000]
  U := [
    0x411c22402ba192e3d06b8e9658942b5694696d86429ca5b95f61c122150401a1388c878621b8146f7ca037b66b,
    0x20e914d4f1434278c1f1551bf4ccf36dced36ce14b05e2702c7ec5f1b28873d14599f86cdbb7f06c13c8537006]
  V := [
    0x7d6397b02d808350a687835d82a10d6557d8905487d464b8898717e5fa5842482065790e1d953c110bcdd7f044,
    0x7c08e584f9854f146a0f7e0c66786b7b5450a623255a7899c90b5771117298df71e4bb35562494a98b0c42161c]
  inv := [(13, [0x2613072260194fd6562d0c8ca589fa])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_659_ok : n77_uu_okC n77_uu_c13_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 661)`. -/
def n77_uu_c13_661 : N17Cert where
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
theorem n77_uu_c13_661_ok : n77_uu_okC n77_uu_c13_661 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 673)`. -/
def n77_uu_c13_673 : N17Cert where
  r := 13
  l := 673
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 104559798184
  G := [0x1004010040100401004010040100401]
  M := [0xa80010000000000000000000000000]
  U := [
    0x83c44606850b2725b86190a8106a7256d5c6602c5483b0fa122d5e4425105be96a017a1168f1e4ca4f56859deb,
    0x98562178470749f8611287a37a5938199e1486650860a475252163c570c44508f2fcef758c7342763d949a38c4]
  V := [
    0xa30dc0251e1d8368797c289cb1ee1b0162a0c2473a5191c1b09e0cd4d4ef805b683c073016e215524fc1692000,
    0x8d1e2c289555547328f0d9b80969c5356510d7b3d90d4f8ee6c958598643f1457923553e034351209636014d2]
  inv := [(13, [0x33d9e9b49b5aa3919d3681433409d1])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_673_ok : n77_uu_okC n77_uu_c13_673 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 677)`. -/
def n77_uu_c13_677 : N17Cert where
  r := 13
  l := 677
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 103942015034
  G := [0x1004010040100401004010040100401]
  M := [0xa90010000000000000000000000000]
  U := [
    0x989f98163c6c294218d53a1553c8899923a6c6569d54519879521c14ac7f7080a70cbc485d81623f71e504ba66,
    0x4ddad220f5885864a8b34e94716816a21e991c9d2f2394f5334f9182d56c22a62259c876910a210934d5e40885]
  V := [
    0x15d8266e096b9969f091a85129489f490a5718f85755d9b6788311c75c4b38c5b2e0830094686d136c9473b810,
    0x18c5d4a576318916c50a3c99a1352914e440b8c986d476ca279420b4fd9959dab0b92d3995e51c8a7fa2a998e0]
  inv := [(13, [0xd068270d0411385b1a0752088f270])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_677_ok : n77_uu_okC n77_uu_c13_677 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 683)`. -/
def n77_uu_c13_683 : N17Cert where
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
theorem n77_uu_c13_683_ok : n77_uu_okC n77_uu_c13_683 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 691)`. -/
def n77_uu_c13_691 : N17Cert where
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
theorem n77_uu_c13_691_ok : n77_uu_okC n77_uu_c13_691 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 701)`. -/
def n77_uu_c13_701 : N17Cert where
  r := 13
  l := 701
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 100383372579
  G := [0x1004010040100401004010040100401]
  M := [0xaf0010000000000000000000000000]
  U := [
    0x5de5e110b786a2fa58d759e508a4f8112396b82c7ca4293e94441e0a08af770ff129580ae0b63c5e345e2a8a69,
    0x2805e4e9368c69e854f167503379fd4f22d7719cac68e7a28b4fd9243d062559072c9e84de2751e82aa117543c]
  V := [
    0xfd33a228c71012ac2ad0021433d92a880c37592261bf49cb12ca527cc3e918faac0c51ee361d00986d1222c73,
    0x448c049a4793d96ac5a97815f8a2290a44aab27b0dca92965e4399957a0e6145d23c5f485b95a915614387968a]
  inv := [(13, [0xa1e5186de56bd7950d0d35ca11ac35])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_701_ok : n77_uu_okC n77_uu_c13_701 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 709)`. -/
def n77_uu_c13_709 : N17Cert where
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
theorem n77_uu_c13_709_ok : n77_uu_okC n77_uu_c13_709 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 719)`. -/
def n77_uu_c13_719 : N17Cert where
  r := 13
  l := 719
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 97870297883
  G := [0x1004010040100401004010040100401]
  M := [0xb38010000000000000000000000000]
  U := [
    0xc48cab2a85b4d3b2c237c29ca1a96888f631d202c68342a9f955404ca4b864f60a07b0c46a88d8696e9005438,
    0x555c778ab14e58b429644c8b91888f5729d270ad0758d790d20e22d7f878101876dcb08ac450b2ae870d85800a]
  V := [
    0x16e672c979088295c1ee164139b877648576ba766953b71abb4991c08c71539fd91822092b4ae9ab54ca641e23,
    0x99e3e821168a59b3702f7d8616419da9dcba1a8497ea3241b73051d3c260214930b1f758a6a0eca1ae48b68a20]
  inv := [(13, [0x8a58337437981ba4506ea5df152ca5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_719_ok : n77_uu_okC n77_uu_c13_719 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 727)`. -/
def n77_uu_c13_727 : N17Cert where
  r := 13
  l := 727
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 96793320740
  G := [0x1004010040100401004010040100401]
  M := [0xb58010000000000000000000000000]
  U := [
    0x571cc42a5325dd0669df282aa242015e8deae15c38e63795421b516239c955d5a808852123d431d4476b3502ad,
    0x1e4808a6243fd143619f43e750c10989043760929257a172443b83d67c2c125bfb043258a4078d9a48e0d43a12]
  V := [
    0x4e4240c630afeca85ad53340b4a606982ce2ecd63f4589a532905ac0be7b4e69257ddd991b709920b2a5d2b0bd,
    0x6ad3080d0f8b1ac394d3012699999006a015e0f6a9875222671006c8bd650dc4d801df6f8235b10778ddf3f21b]
  inv := [(13, [0xa7e678bdf76fd8753d1737ca71bc37])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_727_ok : n77_uu_okC n77_uu_c13_727 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 733)`. -/
def n77_uu_c13_733 : N17Cert where
  r := 13
  l := 733
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 96001015250
  G := [0x1004010040100401004010040100401]
  M := [0xb70010000000000000000000000000]
  U := [
    0x9d9ae825d7aac3171062771558d51f560454bddfa290d376afaad8e0983b7fac197cd34dcf7196100f9b53e670,
    0x2744e8053c2bdff3f2bf4a586334c60b62e4940e0557a4ce302200174928988d5b0adc4765f808278889565066]
  V := [
    0x598b9876bc36d79a6c84019eb9b82a6c225acc5047cf1259633922f4b4ce10d8a350a1b411e66141188d7579f3,
    0x166a01e95b8aa62a359b9b613b29be24c0d6b82db3a1b330d1089d9320a90c56a998b76c28e874d5355b75902d]
  inv := [(13, [0x70ca99b1520e1fb386a4628708cd19])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_733_ok : n77_uu_okC n77_uu_c13_733 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 739)`. -/
def n77_uu_c13_739 : N17Cert where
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
theorem n77_uu_c13_739_ok : n77_uu_okC n77_uu_c13_739 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 743)`. -/
def n77_uu_c13_743 : N17Cert where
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
theorem n77_uu_c13_743_ok : n77_uu_okC n77_uu_c13_743 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 751)`. -/
def n77_uu_c13_751 : N17Cert where
  r := 13
  l := 751
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 93700058826
  G := [0x1004010040100401004010040100401]
  M := [0xbb8010000000000000000000000000]
  U := [
    0xe0ff985ce0fcf650ca56d048a05d4a56de6a934374920c12f50ac29da14a3d076a44eb04649302d3016b31529,
    0xa4913291dc799bc704a11b65b1e2be72a6d859f78b82d2a4239e631511a79780c6de378922d7bd7f5096134c20]
  V := [
    0x8141b9b5e0019583769c3125d4e6017cc9722c374691470dff725679c64959a3db11694d8c50ad6607a40934e5,
    0x43a837f498142bd57a4d6957724a80948f7492a2ae9164f6d63101408c9a66e429061e2999501631828e46867e]
  inv := [(13, [0x39dcead4ad6527b1cd5a9043948207])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_751_ok : n77_uu_okC n77_uu_c13_751 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 757)`. -/
def n77_uu_c13_757 : N17Cert where
  r := 13
  l := 757
  f := 12
  K := 74
  k := 10
  s := 46
  mu := 92957389931
  G := [0x1004010040100401004010040100401]
  M := [0xbd0010000000000000000000000000]
  U := [
    0x40846a526326d42f096a1c807409f111843bdd27a4d60721fa893e8a2654b82945ce2a76be8eed6005967a8fb,
    0x2d071529d3bb9f747c6407a0817ec052ccb74d3a44e58b1d6da293b2196d8685db1a6507966bca6313d2d2aac7]
  V := [
    0x12096385f009e9d0d878754471b9f67edc31d4d0b55a6471cd41028b4c3bafda4a92bfad1e30eae6a4e0b73195,
    0x643b22ac8561de3ad97281df876e7231c94b4e195ce8996ec519e1564f2314c502292284a70ad0b36e4a7dda7]
  inv := [(13, [0x831230ea4657474a01972baba744e8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c13_757_ok : n77_uu_okC n77_uu_c13_757 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 761)`. -/
def n77_uu_c13_761 : N17Cert where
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
theorem n77_uu_c13_761_ok : n77_uu_okC n77_uu_c13_761 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (13, 769)`. -/
def n77_uu_c13_769 : N17Cert where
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
theorem n77_uu_c13_769_ok : n77_uu_okC n77_uu_c13_769 = true := by decide +kernel

/-- The certificates for `r = 13`. -/
def n77_uu_T13 : List N17Cert :=
  [n77_uu_c13_3, n77_uu_c13_5, n77_uu_c13_7, n77_uu_c13_11, n77_uu_c13_17, n77_uu_c13_19,
   n77_uu_c13_23, n77_uu_c13_29, n77_uu_c13_31, n77_uu_c13_37, n77_uu_c13_41, n77_uu_c13_43,
   n77_uu_c13_47, n77_uu_c13_53, n77_uu_c13_59, n77_uu_c13_61, n77_uu_c13_67, n77_uu_c13_71,
   n77_uu_c13_73, n77_uu_c13_79, n77_uu_c13_83, n77_uu_c13_89, n77_uu_c13_97, n77_uu_c13_101,
   n77_uu_c13_103, n77_uu_c13_107, n77_uu_c13_109, n77_uu_c13_113, n77_uu_c13_127,
   n77_uu_c13_131, n77_uu_c13_137, n77_uu_c13_139, n77_uu_c13_149, n77_uu_c13_151,
   n77_uu_c13_157, n77_uu_c13_163, n77_uu_c13_167, n77_uu_c13_173, n77_uu_c13_179,
   n77_uu_c13_181, n77_uu_c13_191, n77_uu_c13_193, n77_uu_c13_197, n77_uu_c13_199,
   n77_uu_c13_211, n77_uu_c13_223, n77_uu_c13_227, n77_uu_c13_229, n77_uu_c13_233,
   n77_uu_c13_239, n77_uu_c13_241, n77_uu_c13_251, n77_uu_c13_257, n77_uu_c13_263,
   n77_uu_c13_269, n77_uu_c13_271, n77_uu_c13_277, n77_uu_c13_281, n77_uu_c13_283,
   n77_uu_c13_293, n77_uu_c13_307, n77_uu_c13_311, n77_uu_c13_313, n77_uu_c13_317,
   n77_uu_c13_331, n77_uu_c13_337, n77_uu_c13_347, n77_uu_c13_349, n77_uu_c13_353,
   n77_uu_c13_359, n77_uu_c13_367, n77_uu_c13_373, n77_uu_c13_379, n77_uu_c13_383,
   n77_uu_c13_389, n77_uu_c13_397, n77_uu_c13_401, n77_uu_c13_409, n77_uu_c13_419,
   n77_uu_c13_421, n77_uu_c13_431, n77_uu_c13_433, n77_uu_c13_439, n77_uu_c13_443,
   n77_uu_c13_449, n77_uu_c13_457, n77_uu_c13_461, n77_uu_c13_463, n77_uu_c13_467,
   n77_uu_c13_479, n77_uu_c13_487, n77_uu_c13_491, n77_uu_c13_499, n77_uu_c13_503,
   n77_uu_c13_509, n77_uu_c13_521, n77_uu_c13_523, n77_uu_c13_541, n77_uu_c13_547,
   n77_uu_c13_557, n77_uu_c13_563, n77_uu_c13_569, n77_uu_c13_571, n77_uu_c13_577,
   n77_uu_c13_587, n77_uu_c13_593, n77_uu_c13_599, n77_uu_c13_601, n77_uu_c13_607,
   n77_uu_c13_613, n77_uu_c13_617, n77_uu_c13_619, n77_uu_c13_631, n77_uu_c13_641,
   n77_uu_c13_643, n77_uu_c13_647, n77_uu_c13_653, n77_uu_c13_659, n77_uu_c13_661,
   n77_uu_c13_673, n77_uu_c13_677, n77_uu_c13_683, n77_uu_c13_691, n77_uu_c13_701,
   n77_uu_c13_709, n77_uu_c13_719, n77_uu_c13_727, n77_uu_c13_733, n77_uu_c13_739,
   n77_uu_c13_743, n77_uu_c13_751, n77_uu_c13_757, n77_uu_c13_761, n77_uu_c13_769]

theorem n77_uu_T13_ok : n77_uu_AllOk n77_uu_T13 :=
  n77_uu_allOk_cons n77_uu_c13_3_ok <| n77_uu_allOk_cons n77_uu_c13_5_ok <| n77_uu_allOk_cons
    n77_uu_c13_7_ok <| n77_uu_allOk_cons n77_uu_c13_11_ok <| n77_uu_allOk_cons n77_uu_c13_17_ok
    <| n77_uu_allOk_cons n77_uu_c13_19_ok <| n77_uu_allOk_cons n77_uu_c13_23_ok <|
    n77_uu_allOk_cons n77_uu_c13_29_ok <| n77_uu_allOk_cons n77_uu_c13_31_ok <|
    n77_uu_allOk_cons n77_uu_c13_37_ok <| n77_uu_allOk_cons n77_uu_c13_41_ok <|
    n77_uu_allOk_cons n77_uu_c13_43_ok <| n77_uu_allOk_cons n77_uu_c13_47_ok <|
    n77_uu_allOk_cons n77_uu_c13_53_ok <| n77_uu_allOk_cons n77_uu_c13_59_ok <|
    n77_uu_allOk_cons n77_uu_c13_61_ok <| n77_uu_allOk_cons n77_uu_c13_67_ok <|
    n77_uu_allOk_cons n77_uu_c13_71_ok <| n77_uu_allOk_cons n77_uu_c13_73_ok <|
    n77_uu_allOk_cons n77_uu_c13_79_ok <| n77_uu_allOk_cons n77_uu_c13_83_ok <|
    n77_uu_allOk_cons n77_uu_c13_89_ok <| n77_uu_allOk_cons n77_uu_c13_97_ok <|
    n77_uu_allOk_cons n77_uu_c13_101_ok <| n77_uu_allOk_cons n77_uu_c13_103_ok <|
    n77_uu_allOk_cons n77_uu_c13_107_ok <| n77_uu_allOk_cons n77_uu_c13_109_ok <|
    n77_uu_allOk_cons n77_uu_c13_113_ok <| n77_uu_allOk_cons n77_uu_c13_127_ok <|
    n77_uu_allOk_cons n77_uu_c13_131_ok <| n77_uu_allOk_cons n77_uu_c13_137_ok <|
    n77_uu_allOk_cons n77_uu_c13_139_ok <| n77_uu_allOk_cons n77_uu_c13_149_ok <|
    n77_uu_allOk_cons n77_uu_c13_151_ok <| n77_uu_allOk_cons n77_uu_c13_157_ok <|
    n77_uu_allOk_cons n77_uu_c13_163_ok <| n77_uu_allOk_cons n77_uu_c13_167_ok <|
    n77_uu_allOk_cons n77_uu_c13_173_ok <| n77_uu_allOk_cons n77_uu_c13_179_ok <|
    n77_uu_allOk_cons n77_uu_c13_181_ok <| n77_uu_allOk_cons n77_uu_c13_191_ok <|
    n77_uu_allOk_cons n77_uu_c13_193_ok <| n77_uu_allOk_cons n77_uu_c13_197_ok <|
    n77_uu_allOk_cons n77_uu_c13_199_ok <| n77_uu_allOk_cons n77_uu_c13_211_ok <|
    n77_uu_allOk_cons n77_uu_c13_223_ok <| n77_uu_allOk_cons n77_uu_c13_227_ok <|
    n77_uu_allOk_cons n77_uu_c13_229_ok <| n77_uu_allOk_cons n77_uu_c13_233_ok <|
    n77_uu_allOk_cons n77_uu_c13_239_ok <| n77_uu_allOk_cons n77_uu_c13_241_ok <|
    n77_uu_allOk_cons n77_uu_c13_251_ok <| n77_uu_allOk_cons n77_uu_c13_257_ok <|
    n77_uu_allOk_cons n77_uu_c13_263_ok <| n77_uu_allOk_cons n77_uu_c13_269_ok <|
    n77_uu_allOk_cons n77_uu_c13_271_ok <| n77_uu_allOk_cons n77_uu_c13_277_ok <|
    n77_uu_allOk_cons n77_uu_c13_281_ok <| n77_uu_allOk_cons n77_uu_c13_283_ok <|
    n77_uu_allOk_cons n77_uu_c13_293_ok <| n77_uu_allOk_cons n77_uu_c13_307_ok <|
    n77_uu_allOk_cons n77_uu_c13_311_ok <| n77_uu_allOk_cons n77_uu_c13_313_ok <|
    n77_uu_allOk_cons n77_uu_c13_317_ok <| n77_uu_allOk_cons n77_uu_c13_331_ok <|
    n77_uu_allOk_cons n77_uu_c13_337_ok <| n77_uu_allOk_cons n77_uu_c13_347_ok <|
    n77_uu_allOk_cons n77_uu_c13_349_ok <| n77_uu_allOk_cons n77_uu_c13_353_ok <|
    n77_uu_allOk_cons n77_uu_c13_359_ok <| n77_uu_allOk_cons n77_uu_c13_367_ok <|
    n77_uu_allOk_cons n77_uu_c13_373_ok <| n77_uu_allOk_cons n77_uu_c13_379_ok <|
    n77_uu_allOk_cons n77_uu_c13_383_ok <| n77_uu_allOk_cons n77_uu_c13_389_ok <|
    n77_uu_allOk_cons n77_uu_c13_397_ok <| n77_uu_allOk_cons n77_uu_c13_401_ok <|
    n77_uu_allOk_cons n77_uu_c13_409_ok <| n77_uu_allOk_cons n77_uu_c13_419_ok <|
    n77_uu_allOk_cons n77_uu_c13_421_ok <| n77_uu_allOk_cons n77_uu_c13_431_ok <|
    n77_uu_allOk_cons n77_uu_c13_433_ok <| n77_uu_allOk_cons n77_uu_c13_439_ok <|
    n77_uu_allOk_cons n77_uu_c13_443_ok <| n77_uu_allOk_cons n77_uu_c13_449_ok <|
    n77_uu_allOk_cons n77_uu_c13_457_ok <| n77_uu_allOk_cons n77_uu_c13_461_ok <|
    n77_uu_allOk_cons n77_uu_c13_463_ok <| n77_uu_allOk_cons n77_uu_c13_467_ok <|
    n77_uu_allOk_cons n77_uu_c13_479_ok <| n77_uu_allOk_cons n77_uu_c13_487_ok <|
    n77_uu_allOk_cons n77_uu_c13_491_ok <| n77_uu_allOk_cons n77_uu_c13_499_ok <|
    n77_uu_allOk_cons n77_uu_c13_503_ok <| n77_uu_allOk_cons n77_uu_c13_509_ok <|
    n77_uu_allOk_cons n77_uu_c13_521_ok <| n77_uu_allOk_cons n77_uu_c13_523_ok <|
    n77_uu_allOk_cons n77_uu_c13_541_ok <| n77_uu_allOk_cons n77_uu_c13_547_ok <|
    n77_uu_allOk_cons n77_uu_c13_557_ok <| n77_uu_allOk_cons n77_uu_c13_563_ok <|
    n77_uu_allOk_cons n77_uu_c13_569_ok <| n77_uu_allOk_cons n77_uu_c13_571_ok <|
    n77_uu_allOk_cons n77_uu_c13_577_ok <| n77_uu_allOk_cons n77_uu_c13_587_ok <|
    n77_uu_allOk_cons n77_uu_c13_593_ok <| n77_uu_allOk_cons n77_uu_c13_599_ok <|
    n77_uu_allOk_cons n77_uu_c13_601_ok <| n77_uu_allOk_cons n77_uu_c13_607_ok <|
    n77_uu_allOk_cons n77_uu_c13_613_ok <| n77_uu_allOk_cons n77_uu_c13_617_ok <|
    n77_uu_allOk_cons n77_uu_c13_619_ok <| n77_uu_allOk_cons n77_uu_c13_631_ok <|
    n77_uu_allOk_cons n77_uu_c13_641_ok <| n77_uu_allOk_cons n77_uu_c13_643_ok <|
    n77_uu_allOk_cons n77_uu_c13_647_ok <| n77_uu_allOk_cons n77_uu_c13_653_ok <|
    n77_uu_allOk_cons n77_uu_c13_659_ok <| n77_uu_allOk_cons n77_uu_c13_661_ok <|
    n77_uu_allOk_cons n77_uu_c13_673_ok <| n77_uu_allOk_cons n77_uu_c13_677_ok <|
    n77_uu_allOk_cons n77_uu_c13_683_ok <| n77_uu_allOk_cons n77_uu_c13_691_ok <|
    n77_uu_allOk_cons n77_uu_c13_701_ok <| n77_uu_allOk_cons n77_uu_c13_709_ok <|
    n77_uu_allOk_cons n77_uu_c13_719_ok <| n77_uu_allOk_cons n77_uu_c13_727_ok <|
    n77_uu_allOk_cons n77_uu_c13_733_ok <| n77_uu_allOk_cons n77_uu_c13_739_ok <|
    n77_uu_allOk_cons n77_uu_c13_743_ok <| n77_uu_allOk_cons n77_uu_c13_751_ok <|
    n77_uu_allOk_cons n77_uu_c13_757_ok <| n77_uu_allOk_cons n77_uu_c13_761_ok <|
    n77_uu_allOk_cons n77_uu_c13_769_ok <| n77_uu_allOk_nil

/-- The certificate for `(r, ℓ) = (15, 7)`. -/
def n77_uu_c15_7 : N17Cert where
  r := 15
  l := 7
  f := 8
  K := 30
  k := 3
  s := 17
  mu := 18725
  G := [0x1c0e231]
  M := [0xdb0049]
  U := [0xd5eb14c40d76850221da494c4196cc1ac4723464f6]
  V := [0x85389a399cd10a22c04a269629448d94949e6e0840]
  inv := [(3, [0x10004]), (5, [0x900305])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_7_ok : n77_uu_okC n77_uu_c15_7 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 11)`. -/
def n77_uu_c15_11 : N17Cert where
  r := 15
  l := 11
  f := 8
  K := 36
  k := 4
  s := 21
  mu := 190651
  G := [0x1a01a10a1]
  M := [0xaaa00111]
  U := [0xa17568832544a2793455134092866995a0151a500749a9a1919649a1]
  V := [0x5a42a5991094848851221a4797a013aa5922635082726314a07a9317]
  inv := [(3, [0x700003]), (5, [0x22004206])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_11_ok : n77_uu_okC n77_uu_c15_11 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 13)`. -/
def n77_uu_c15_13 : N17Cert where
  r := 15
  l := 13
  f := 8
  K := 36
  k := 4
  s := 21
  mu := 161320
  G := [0x1c01c10c1]
  M := [0xccc00111]
  U := [0xa84a3891137c4c4193c00061805202847aac563466115aba3091cc7c]
  V := [0x2909c8325092ac03748827b703759ca194c8c0360c0a774ab89a4a1b]
  inv := [(3, [0x400008]), (5, [0x5500a502])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_13_ok : n77_uu_okC n77_uu_c15_13 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 17)`. -/
def n77_uu_c15_17 : N17Cert where
  r := 15
  l := 17
  f := 8
  K := 40
  k := 5
  s := 24
  mu := 986896
  G := [0x18003008201]
  M := [0x8420000421]
  U := [0x8a0d041ef1887070d004ade0785a0781e93b8b008ccf4b56c384c43a90a4080b68021]
  V := [0x320ce008c15a14071cc36b9230852b1a1860b0ca0218d19d608180a09050720cd529c0]
  inv := [(3, [0x16000005]), (5, [0x528001a80d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_17_ok : n77_uu_okC n77_uu_c15_17 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 19)`. -/
def n77_uu_c15_19 : N17Cert where
  r := 15
  l := 19
  f := 8
  K := 40
  k := 5
  s := 24
  mu := 883012
  G := [0x19003208241]
  M := [0x94a4000421]
  U := [0x8012c5246c382466c1281244f8c051726239120462c472384f5056f54569429e35c047]
  V := [0x51c01438cd045a9021260322d3c44e6450e4b4690b4914b1c62c60e80a203488d435c0]
  inv := [(3, [0xc00000c]), (5, [0x7bc005bc07])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_19_ok : n77_uu_okC n77_uu_c15_19 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 23)`. -/
def n77_uu_c15_23 : N17Cert where
  r := 15
  l := 23
  f := 8
  K := 42
  k := 5
  s := 25
  mu := 1458889
  G := [0x1b0036082c1]
  M := [0xb5ac000421]
  U := [0x9ba456d60a01676320865ae8a09e72558c57b046941d3b45d18840c642907d0d10a66d]
  V := [0x200835804c458437b966131958018aa06d09029333c70406ac6cca7a1088b394794e71]
  inv := [(3, [0x1e000007]), (5, [0x4a40092404])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_23_ok : n77_uu_okC n77_uu_c15_23 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 29)`. -/
def n77_uu_c15_29 : N17Cert where
  r := 15
  l := 29
  f := 8
  K := 44
  k := 5
  s := 26
  mu := 2314099
  G := [0x1e003c08381]
  M := [0xe738000421]
  U := [0x2d601416a8ad30f1b4b79c8588354496f6a605447c0100e673bdf34b6ecad38d55af88]
  V := [0xb5b29573218b81b75ec1b65f0390c5d809096d79cf02646b1b2d38689b953becc9a727]
  inv := [(3, [0x26000009]), (5, [0xbdc008dc0b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_29_ok : n77_uu_okC n77_uu_c15_29 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 31)`. -/
def n77_uu_c15_31 : N17Cert where
  r := 15
  l := 31
  f := 8
  K := 44
  k := 5
  s := 26
  mu := 2164803
  G := [0x1f003e083c1]
  M := [0xf7bc000421]
  U := [0x41ba4d6f8dacb3970db53cf20e57a825d6cc725bdeed8c094286ac00762f2498af4a46]
  V := [0xe126790098715234ad0c5f8fb71b2b80b73120f26b031a51cc929eda2b466aafe2e265]
  inv := [(3, [0x14000014]), (5, [0x3180061812])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_31_ok : n77_uu_okC n77_uu_c15_31 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 37)`. -/
def n77_uu_c15_37 : N17Cert where
  r := 15
  l := 37
  f := 8
  K := 46
  k := 6
  s := 28
  mu := 7255013
  G := [0x1900064040901]
  M := [0x924900001041]
  U := [
    0x8910937224a04901574a41201077c968976429260d5c060519d31685e1942208db78234f4546da04e08d]
  V := [
    0x11a1e33c92857d179c55030619b01904625f19e5c134175615342245f25990905b65b64982254d85b849]
  inv := [(3, [0x300000018]), (5, [0x5960001d601d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_37_ok : n77_uu_okC n77_uu_c15_37 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 41)`. -/
def n77_uu_c15_41 : N17Cert where
  r := 15
  l := 41
  f := 8
  K := 48
  k := 6
  s := 29
  mu := 13094413
  G := [0x1a00068040a01]
  M := [0xa28a00001041]
  U := [
    0x1a78e3a198d451020a9a168600862498b3209101d155f0dc0de6e159555998a7096526d62072ce39c884]
  V := [
    0x7e764579448389570c9e20018503287233020955139d83d47d13e30d63593a36e68e685974281a802120]
  inv := [(3, [0x6c000000d]), (5, [0x208000408018])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_41_ok : n77_uu_okC n77_uu_c15_41 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 43)`. -/
def n77_uu_c15_43 : N17Cert where
  r := 15
  l := 43
  f := 8
  K := 48
  k := 6
  s := 29
  mu := 12485371
  G := [0x1a8006a040a81]
  M := [0xaaaa80001041]
  U := [
    0x5cb0280a86063400665505443849132da28c5d151a81e38981e1aa75926a89954b0092477a39dd14a20e]
  V := [
    0x4df2a38216cc4c18e54db9819c57a78872439058a14169c7864421629a1a71ea668485642c362798819f]
  inv := [(3, [0x38000001c]), (5, [0x451000891008])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_43_ok : n77_uu_okC n77_uu_c15_43 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 47)`. -/
def n77_uu_c15_47 : N17Cert where
  r := 15
  l := 47
  f := 8
  K := 48
  k := 6
  s := 29
  mu := 11422786
  G := [0x1b8006e040b81]
  M := [0xbaeb80001041]
  U := [
    0x502ace503513a5874b84440989b30865705fb1f30d18c74045b5cc321b1471b6584a978e49ea55b4d566]
  V := [
    0x5a60451cd604a9009d10c3d74ee82d6d411b46514c519ac6b9509796d39a2c250b6d5b1538f2ab226a90]
  inv := [(3, [0x7c000000f]), (5, [0x71c00025c025])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_47_ok : n77_uu_okC n77_uu_c15_47 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 53)`. -/
def n77_uu_c15_53 : N17Cert where
  r := 15
  l := 53
  f := 8
  K := 50
  k := 6
  s := 30
  mu := 20259280
  G := [0x1d00074040d01]
  M := [0xd34d00001041]
  U := [
    0x2e03cc1670948e6a320704ea15500b16ca892885483536899911e9adf21f66c4180505cb60b1a71c0957]
  V := [
    0x86148a1c766fa1c546319c482c3c5514486c99319f2256c15da7931d13aca8d11fce700c71b574cee9dd]
  inv := [(3, [0x8c0000011]), (5, [0x555000a9500a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_53_ok : n77_uu_okC n77_uu_c15_53 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 59)`. -/
def n77_uu_c15_59 : N17Cert where
  r := 15
  l := 59
  f := 8
  K := 50
  k := 6
  s := 30
  mu := 18199014
  G := [0x1e8007a040e81]
  M := [0xebae80001041]
  U := [
    0x40e34ba1ac2c788741e5a24173203945e6f21f1218d9ce952322f48c50edda7349966daf2a9828060951]
  V := [
    0x16ede76aa0dc375bb3cd5b7979adaf831e07266db57d60c014dcddace6a86931998c54eb5e7a6a4ef673]
  inv := [(3, [0x9c0000013]), (5, [0xbef0008ef017])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_59_ok : n77_uu_okC n77_uu_c15_59 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 61)`. -/
def n77_uu_c15_61 : N17Cert where
  r := 15
  l := 61
  f := 8
  K := 50
  k := 6
  s := 30
  mu := 17602325
  G := [0x1f0007c040f01]
  M := [0xf3cf00001041]
  U := [
    0x8c88776cad1c0bcbeb929451209cc27b5682a83706b339aac94ae1e01bfcb1bed645b5824c7b0a0ea16b]
  V := [
    0x7380c5ac490d4434b6eb2be6c440df41f53272bd28f0710464ab87e0def2a1172152ccce62ece7561dab]
  inv := [(3, [0x500000028]), (5, [0x30c00060c024])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_61_ok : n77_uu_okC n77_uu_c15_61 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 67)`. -/
def n77_uu_c15_67 : N17Cert where
  r := 15
  l := 67
  f := 8
  K := 52
  k := 7
  s := 32
  mu := 64103990
  G := [0x184000c20202101]
  M := [0x850a1000004081]
  U := [
    0x24d461f0,
    0xcec61a3e2dfa6087883f26a860b5835942181138f1ce81bb48f05bf643cb8114b033950e09a0600d48c3aed898]
  V := [
    0x2b090a1,
    0x8384c27e4612b32fc30622589220a010a97cc4e1f368d61830e4b3a128501f34f55b480cd7be6a01e840a881b2]
  inv := [(3, [0xb00000002c]), (5, [0x50a00001aa0035])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_67_ok : n77_uu_okC n77_uu_c15_67 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 71)`. -/
def n77_uu_c15_71 : N17Cert where
  r := 15
  l := 71
  f := 8
  K := 52
  k := 7
  s := 32
  mu := 60492498
  G := [0x18c000c60202301]
  M := [0x8d1a3000004081]
  U := [
    0x28bcf006,
    0x6192104ad95117c0e09a22492060a3544166d54017849ab56815720190c20f08bd89328fcf303ae09841f14943]
  V := [
    0x62a1d9f4,
    0xa3c83b501c8b17c7882a6830e1c48adb147455a3e2e3ccc47b05e9612822b17215e3c123db0c5049b8f20cd4b4]
  inv := [(3, [0x17800000017]), (5, [0x1c38000383802a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_71_ok : n77_uu_okC n77_uu_c15_71 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 73)`. -/
def n77_uu_c15_73 : N17Cert where
  r := 15
  l := 73
  f := 8
  K := 52
  k := 7
  s := 32
  mu := 58835169
  G := [0x190000c80202401]
  M := [0x91224000004081]
  U := [
    0x542e3984,
    0xc3c93004ecd005308b90508d8080f0181068e8f9a2b0d3b2762a11626a87b452dc10140c0a020ad0a12826ca8d]
  V := [
    0x36bc6485,
    0xad8c9d0a8561e1e1868a5655c003e19c8b5844ca90ea620f4471d911821eb92028da1860d2b36cb002118fcc05]
  inv := [(3, [0xc000000030]), (5, [0x3a74000747400e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_73_ok : n77_uu_okC n77_uu_c15_73 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 79)`. -/
def n77_uu_c15_79 : N17Cert where
  r := 15
  l := 79
  f := 8
  K := 54
  k := 7
  s := 33
  mu := 108733350
  G := [0x19c000ce0202701]
  M := [0x9d3a7000004081]
  U := [
    0x30f038c9,
    0xa1668f40397bd6325f078524fb5402a0b140a8fae0cb0b0e0abc88d26c9f37507152f4e8943e28fa64a7e4c32b]
  V := [
    0x40a479a6,
    0xc161a1132cf3808383c50a8c20680d5db164860b4531580758d9828331c19f1c19ba7463e3c928958123ad9d0b]
  inv := [(3, [0xd000000034]), (5, [0x7efc0005efc01f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_79_ok : n77_uu_okC n77_uu_c15_79 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 83)`. -/
def n77_uu_c15_83 : N17Cert where
  r := 15
  l := 83
  f := 8
  K := 54
  k := 7
  s := 33
  mu := 103493188
  G := [0x1a4000d20202901]
  M := [0xa54a9000004081]
  U := [
    0xa08633aa,
    0x32d9b91d1534a893da8a846179c566989e569474e189d9c10084808630e91e5a81cd010167b87f00e0784f4bac]
  V := [
    0x4e68c4ba,
    0x450b0f552ce8f7708bb13d01008350c1c704f5e39a251115283c50a8c6a44542745c74cd293026d96be7e049b0]
  inv := [(3, [0x1b80000001b]), (5, [0x42840008484010])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_83_ok : n77_uu_okC n77_uu_c15_83 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 89)`. -/
def n77_uu_c15_89 : N17Cert where
  r := 15
  l := 89
  f := 8
  K := 54
  k := 7
  s := 33
  mu := 96516120
  G := [0x1b0000d80202c01]
  M := [0xb162c000004081]
  U := [
    0x9435dcf2,
    0xf4870d5b60ac9aad19a3af160cb19621007e09ad0341c148412c7d826d5d4b6b4d5ca8caca47781d42d0d1a8be]
  V := [
    0x3a7c4402,
    0xaae4432929eb82a2ec5182f979e9f4903f26442187282b453aa2126267aa8b0000620860da3100490d34a84190]
  inv := [(3, [0x1d80000001d]), (5, [0x8f1c0006b1c023])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_89_ok : n77_uu_okC n77_uu_c15_89 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 97)`. -/
def n77_uu_c15_97 : N17Cert where
  r := 15
  l := 97
  f := 8
  K := 54
  k := 7
  s := 33
  mu := 88556027
  G := [0x1c0000e00203001]
  M := [0xc1830000004081]
  U := [
    0x6cb68368,
    0x352b248306d1c36e8455942002e961e48036febda6869ea881285ae732040c4cc304e870ea12716e18f82d691f]
  V := [
    0xaa8a0d8a,
    0x61ebdfa284796107611998346284b6d1295b797513a56a444a0deab190504f5e012b81d68ba959551ac688aa89]
  inv := [(3, [0x10000000040]), (5, [0x74e800026e804d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_97_ok : n77_uu_okC n77_uu_c15_97 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 101)`. -/
def n77_uu_c15_101 : N17Cert where
  r := 15
  l := 101
  f := 8
  K := 56
  k := 7
  s := 34
  mu := 170097715
  G := [0x1c8000e40203201]
  M := [0xc9932000004081]
  U := [
    0xc0522e02,
    0x1c308155c33d6f0a5b40a111b5c72409c145ddbe0b1b127ae0e9b694dc4aa4d70db57a20f80a521c09a18e4c2]
  V := [
    0x24358920,
    0xf9c35420713baea71120f69c2f855d41b6915a0d2029ed576b682bba6e123410de516eb4ea446a98d5201d4d4]
  inv := [(3, [0x21800000021]), (5, [0x2850000505003c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_101_ok : n77_uu_okC n77_uu_c15_101 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 103)`. -/
def n77_uu_c15_103 : N17Cert where
  r := 15
  l := 103
  f := 8
  K := 56
  k := 7
  s := 34
  mu := 166794847
  G := [0x1cc000e60203301]
  M := [0xcd9b3000004081]
  U := [
    0x6009db61,
    0xe705b5ab1afb33aae58dab7862a498afc0317f1d2b6b9e445236ab46b11ae2af66acdab041a084c8f98125642e]
  V := [
    0x3aa4a84b,
    0xaa53381e3e15f04e3117380ef057c45a2559825c4b225cce48122653284eae7079314b41c1330c086d09704bcd]
  inv := [(3, [0x11000000044]), (5, [0x52a4000a4a4014])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_103_ok : n77_uu_okC n77_uu_c15_103 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 107)`. -/
def n77_uu_c15_107 : N17Cert where
  r := 15
  l := 107
  f := 8
  K := 56
  k := 7
  s := 34
  mu := 160559526
  G := [0x1d4000ea0203501]
  M := [0xd5ab5000004081]
  U := [
    0x39508118,
    0x98f18672b715e8cb49672ccf364bf90806aa52529284ad8b347851bc91a9ba36e4d905ee07618229d5e762cae3]
  V := [
    0x48a553b9,
    0xf7cf5a35045969cec5d6d5032b84f6120256c10a8ceb34c4a468ad54570d2eac8ac633e78bc1d350b2f3040abc]
  inv := [(3, [0x23800000023]), (5, [0x81000002b00055])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_107_ok : n77_uu_okC n77_uu_c15_107 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 109)`. -/
def n77_uu_c15_109 : N17Cert where
  r := 15
  l := 109
  f := 8
  K := 56
  k := 7
  s := 34
  mu := 157613479
  G := [0x1d8000ec0203601]
  M := [0xd9b36000004081]
  U := [
    0x3ac41983,
    0x194e437c671448d2f62cc0327506e32b5dd8e8648c288c28105103a9304c345ccf0446a6c5573968de1a415156]
  V := [
    0xd3a081a5,
    0x504432a6c09d3934c5a36c80fd7b03e46a353a78f4588735d6e6912c2622c1759b5d060e01c11391ed5384edd3]
  inv := [(3, [0x12000000048]), (5, [0xaf5c000835c02b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_109_ok : n77_uu_okC n77_uu_c15_109 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 113)`. -/
def n77_uu_c15_113 : N17Cert where
  r := 15
  l := 113
  f := 8
  K := 56
  k := 7
  s := 34
  mu := 152034241
  G := [0x1e0000f00203801]
  M := [0xe1c38000004081]
  U := [
    0x2e50cac1,
    0xf1ce862b2809832de0df9d72f366a18255275ef62342561a6bb86cddca08d3411213d3f972b5251c1e1c2e8a18]
  V := [
    0xcf18a211,
    0x685f62215c9297362237b62dcdcc69c56826fa91e98d91e7c7685bac07ec3d053975b3e9e60d91169c31515fa9]
  inv := [(3, [0x25800000025]), (5, [0x5ab4000b4b4016])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_113_ok : n77_uu_okC n77_uu_c15_113 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 127)`. -/
def n77_uu_c15_127 : N17Cert where
  r := 15
  l := 127
  f := 8
  K := 58
  k := 7
  s := 35
  mu := 270549122
  G := [0x1fc000fe0203f01]
  M := [0xfdfbf000004081]
  U := [
    0xb3c4821a,
    0xdf483f52571983ea17641dd39028f741aaa898959516fcc8bd22d9cdc52b4b5ca67a73c4895cbfcc193f7e9308]
  V := [
    0x24e6b16a,
    0x3ab77e13455ca04f9acb391df631af3818e0719a755eeb2566930d370b2c05c210829abb17c3d864f563c95ef2]
  inv := [(3, [0x15000000054]), (5, [0x99300003330065])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_127_ok : n77_uu_okC n77_uu_c15_127 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 131)`. -/
def n77_uu_c15_131 : N17Cert where
  r := 15
  l := 131
  f := 8
  K := 58
  k := 8
  s := 36
  mu := 524576159
  G := [0x18200018201008201]
  M := [0x8282820000010101]
  U := [
    0x7f271d5967707717790250,
    0x475e107781791363333c7c672114372e7e6e230c085a50440532433c7b361654340b05000f393e463d24392501]
  V := [
    0x6723225a6f4b15561c7980,
    0x74502b1c4e2816125b6c787c166205804d15713b3a414a091575781e1209616d250715273f6769180c23145764]
  inv := [(3, [0x57000000002b]), (5, [0x1a1a0000341a004e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_131_ok : n77_uu_okC n77_uu_c15_131 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 137)`. -/
def n77_uu_c15_137 : N17Cert where
  r := 15
  l := 137
  f := 8
  K := 58
  k := 8
  s := 36
  mu := 501602020
  G := [0x18800018801008801]
  M := [0x8888880000010101]
  U := [
    0x234e1f7d2a353b384a0d7f,
    0x672e4c1c191a402d0354222160007004593159486a74866780657a4b682c714543804c662267382e5d07408185]
  V := [
    0x697b5e0d4f0f2b0b421e78,
    0xd7a2d341c8640126f4831593a09837152145e32873c79714a0d580772691558365d5b51502d7d62023136341a]
  inv := [(3, [0x5b000000002d]), (5, [0x525200001b52006d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_137_ok : n77_uu_okC n77_uu_c15_137 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 139)`. -/
def n77_uu_c15_139 : N17Cert where
  r := 15
  l := 139
  f := 8
  K := 58
  k := 8
  s := 36
  mu := 494384725
  G := [0x18a00018a01008a01]
  M := [0x8a8a8a0000010101]
  U := [
    0xf6d2009373a6d1b630c79,
    0x3c6e512d07133c5e613b192a4d637124271434662f600a763e2b6861885e585c280813176b250d3773403f221f]
  V := [
    0x4b4e6f514c1e0a34021508,
    0x4956540e2a2b267840735b528002515a5320227b8928093c7156254e0681030f7c81096558695f3f393e7d0a43]
  inv := [(3, [0x2e000000005c]), (5, [0x6f6f0000536f0037])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_139_ok : n77_uu_okC n77_uu_c15_139 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 149)`. -/
def n77_uu_c15_149 : N17Cert where
  r := 15
  l := 149
  f := 8
  K := 58
  k := 8
  s := 36
  mu := 461204542
  G := [0x19400019401009401]
  M := [0x9494940000010101]
  U := [
    0xc1d4f8f317f4c4a3e4280,
    0x4b7e4b70315883404a236f6482445a34534339101b0f0d187556747d204341116406785b914075015e221b3631]
  V := [
    0x398b30543662234e7e4343,
    0x7236923e592f35088c6d182a2d2738008d648658854e6a1f0d6376576b5c7d0f7a1a6b7b0f411146322d075705]
  inv := [(3, [0x630000000031]), (5, [0x777700005977003b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_149_ok : n77_uu_okC n77_uu_c15_149 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 151)`. -/
def n77_uu_c15_151 : N17Cert where
  r := 15
  l := 151
  f := 8
  K := 58
  k := 8
  s := 36
  mu := 455095873
  G := [0x19600019601009601]
  M := [0x9696960000010101]
  U := [
    0x721a924e563c0c56963c61,
    0x8119080a0f857d04253b530b944e3e4d2d9164820e04697a5624505381830f7d936e8a4d740b2a750b49433d6e]
  V := [
    0x904b5629371e358b7d7364,
    0x60748f128853556f466285202f6f7f901e8f70834d2c6d48236a3a664175854c1e100d840d3c6834802c3f7c69]
  inv := [(3, [0x320000000064]), (5, [0x1e1e00003c1e005a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_151_ok : n77_uu_okC n77_uu_c15_151 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 157)`. -/
def n77_uu_c15_157 : N17Cert where
  r := 15
  l := 157
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 875407347
  G := [0x19c00019c01009c01]
  M := [0x9c9c9c0000010101]
  U := [
    0x78080942718963738f1567,
    0x417f669a72778924464e6f32824129852f266a8f366f730d2f519a577d5f892a726f096d7b124160404e3a9c56]
  V := [
    0x23100154e747a1b4f8809,
    0x33356b2b8e468672878e00577a1a71049b7d198e8b39817b97235551040f2c5b5b1f9c6b248c43087c8303406a]
  inv := [(3, [0x340000000068]), (5, [0x5e5e00001f5e007d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_157_ok : n77_uu_okC n77_uu_c15_157 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 163)`. -/
def n77_uu_c15_163 : N17Cert where
  r := 15
  l := 163
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 843183764
  G := [0x1a20001a20100a201]
  M := [0xa2a2a20000010101]
  U := [
    0x130b80409ba099027e5751,
    0x6d02331a72151c1a8a655e660c1b8e9c8184255d23119e482c481c63574b3b6101a2457a4e531b4a87446a8b68]
  V := [
    0x56481c9c3c608381465f45,
    0x9c3566211f658c095f6e4f64879e432a133a6b78805f8f333e83239854898d93846134184a0b993a5c867b4216]
  inv := [(3, [0x36000000006c]), (5, [0x4141000082410020])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_163_ok : n77_uu_okC n77_uu_c15_163 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 167)`. -/
def n77_uu_c15_167 : N17Cert where
  r := 15
  l := 167
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 822987746
  G := [0x1a60001a60100a601]
  M := [0xa6a6a60000010101]
  U := [
    0x4066a08035534b281e239e,
    0x61773779947283418f9377029d7450400a8a1180752827972c609733954e4e0e2e10068807796792325e85771e]
  V := [
    0x61308b5550556d77061d12,
    0x5673157d936ca2137711227b5378386d1d4ca29f5037a2696317924c122f4f528d689f8b093970833532119992]
  inv := [(3, [0x6f0000000037]), (5, [0x6464000021640085])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_167_ok : n77_uu_okC n77_uu_c15_167 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 173)`. -/
def n77_uu_c15_173 : N17Cert where
  r := 15
  l := 173
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 794444818
  G := [0x1ac0001ac0100ac01]
  M := [0xacacac0000010101]
  U := [
    0x58097342280175a7890c3e,
    0x6592781a884b6307a06a6e910f4b1d4dab7a581337523fa74d03543b7a55657c734c6d70345e33649c9c13754e]
  V := [
    0x14804c184a941786514b5c,
    0x25a28d319e7273835f2279161e2a212d22960e41055c7a8c5628a712561bac70637327680c5e3f8a30692d771d]
  inv := [(3, [0x730000000039]), (5, [0x454500008a450022])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_173_ok : n77_uu_okC n77_uu_c15_173 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 179)`. -/
def n77_uu_c15_179 : N17Cert where
  r := 15
  l := 179
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 767815383
  G := [0x1b20001b20100b201]
  M := [0xb2b2b20000010101]
  U := [
    0xae450e052e47481346af7c,
    0x1b1e179a644303424d4b7858422e705b270c01b2932b03226548771fa99b06206335615009510b7f74a25e5e16]
  V := [
    0x58933853a47110912f943d,
    0x9a7aba3035c009496914864a1542821115f3047400a31a7840b0383974032354a551558843446454f8c080a17]
  inv := [(3, [0x77000000003b]), (5, [0x8f8f00006b8f0047])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_179_ok : n77_uu_okC n77_uu_c15_179 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 181)`. -/
def n77_uu_c15_181 : N17Cert where
  r := 15
  l := 181
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 759331235
  G := [0x1b40001b40100b401]
  M := [0xb4b4b40000010101]
  U := [
    0x86196286a29602294e9e19,
    0x69389e790833a97f6d9da3aa063f2f8f7f1b26185c293d4b1c9a7552ae91815f795c21680c4f911aaa1b7bb041]
  V := [
    0x2128887b0234703eaca58d,
    0x9b4e823435a01b76965f337d624310948b0d606a1e0a123090a88c319e27a64a6156435e1a68081f1fae15816a]
  inv := [(3, [0x3c0000000078]), (5, [0x242400004824006c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_181_ok : n77_uu_okC n77_uu_c15_181 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 191)`. -/
def n77_uu_c15_191 : N17Cert where
  r := 15
  l := 191
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 719575673
  G := [0x1be0001be0100be01]
  M := [0xbebebe0000010101]
  U := [
    0x9c29b0304818a09f51b5b5,
    0x4b23a3023a3c756c0f2a1d9361993b9ba624864756b81fb7194b7a03a18793013d11359c9d871e3298180fbc4b]
  V := [
    0xa021216c2c564f8b9b0d77,
    0x8c744e68467f4309ad968f2558766bbd0322621026986a9063867d84770c6581143f533e72675d488f70800169]
  inv := [(3, [0x7f000000003f]), (5, [0x262600004c260072])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_191_ok : n77_uu_okC n77_uu_c15_191 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 193)`. -/
def n77_uu_c15_193 : N17Cert where
  r := 15
  l := 193
  f := 8
  K := 60
  k := 8
  s := 37
  mu := 712118930
  G := [0x1c00001c00100c001]
  M := [0xc0c0c00000010101]
  U := [
    0x7643795976865838359d77,
    0x18484201092c377d16bc172a223f0abe217998197fac0f6d097e5ba81f388188141c08026b9a378c202dac5574]
  V := [
    0xa11e6392bc7c507378b40f,
    0xa96861ac2bbda7018c24472da8b948baa306036443444a8166516c1e5d1315bf726a960f86a75b5a35164da398]
  inv := [(3, [0x400000000080]), (5, [0x4d4d00009a4d0026])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_193_ok : n77_uu_okC n77_uu_c15_193 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 197)`. -/
def n77_uu_c15_197 : N17Cert where
  r := 15
  l := 197
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1395319325
  G := [0x1c40001c40100c401]
  M := [0xc4c4c40000010101]
  U := [
    0x536b5a2b873f63bec0b36b,
    0x764aab1f4aba0c03ac179b299843500e19a7217ca9387fc48f5d4233198a4eaa0e99ab2b59324f2b171fa9b32f]
  V := [
    0x8850421a1f72155a5689c0,
    0x95bf101a9b5fb4524d23518b5a69312a5f34a36a5535269d2d9aad6b4a8882ba0569584704076544464a5e25bc]
  inv := [(3, [0x830000000041]), (5, [0x767600002776009d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_197_ok : n77_uu_okC n77_uu_c15_197 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 199)`. -/
def n77_uu_c15_199 : N17Cert where
  r := 15
  l := 199
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1381296015
  G := [0x1c60001c60100c601]
  M := [0xc6c6c60000010101]
  U := [
    0x2484010786aea6c53d4624,
    0x173fc3968613a12e418ea405b399b48a6412af90599b7478019c7041857d9e4760b745701977b340859170919a]
  V := [
    0x4a636376f90707016885f,
    0x2575bb98456d3fbf46677d5bb13315c5185c4ab860363f1180548d806551b975862c658e735f30995168496ebd]
  inv := [(3, [0x420000000084]), (5, [0x9f9f0000779f004f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_199_ok : n77_uu_okC n77_uu_c15_199 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 211)`. -/
def n77_uu_c15_211 : N17Cert where
  r := 15
  l := 211
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1302738896
  G := [0x1d20001d20100d201]
  M := [0xd2d2d20000010101]
  U := [
    0xa5047d94ad78a811b4752a,
    0x11196ebe92720fa665c6044d643fc5d19d66264ab49c7050ae7200180a8c06176fb7479024925c429f12490582]
  V := [
    0x23b503cccdcb7b9e111dba,
    0x83a2c8564047882e9604cf5a2685b6c34063ce0d430c83c0cabdb10468c1153bc20aac2316880e679bbe5765a5]
  inv := [(3, [0x46000000008c]), (5, [0x2a2a0000542a007e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_211_ok : n77_uu_okC n77_uu_c15_211 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 223)`. -/
def n77_uu_c15_223 : N17Cert where
  r := 15
  l := 223
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1232636355
  G := [0x1de0001de0100de01]
  M := [0xdedede0000010101]
  U := [
    0xa996b77aaa459794251e58,
    0x8a15af774569aa692480a1a29c7819c7803a78bd9bb6b7a23052b6de0dbd9b3531cfabdb19c45e2e9565463c92]
  V := [
    0x4aa765bf2d0747328f9f6e,
    0x4c0d9db8e33125b4f9f5c350dc600445422357181dc9c58907bd0a68582c2097fd617a53b790c8cbdd84b050c]
  inv := [(3, [0x4a0000000094]), (5, [0x59590000b259002c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_223_ok : n77_uu_okC n77_uu_c15_223 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 227)`. -/
def n77_uu_c15_227 : N17Cert where
  r := 15
  l := 227
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1210915890
  G := [0x1e20001e20100e201]
  M := [0xe2e2e20000010101]
  U := [
    0x838b6792838a51489bad3a,
    0xb24d74481196d553780b5d391e24ad6e7a379a7281c35223de5163db5ede36486a9e03e16a0cc2dfda75c8553e]
  V := [
    0xb99129c7afbdd8296761d7,
    0xc13bb9de3d36e127791b4aafd1b00ad2134fe19a485bd97d3d7dcce1a8a2a4a9a172c5cbc1c974a5df0bac6f11]
  inv := [(3, [0x97000000004b]), (5, [0x888800002d8800b5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_227_ok : n77_uu_okC n77_uu_c15_227 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 229)`. -/
def n77_uu_c15_229 : N17Cert where
  r := 15
  l := 229
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1200340205
  G := [0x1e40001e40100e401]
  M := [0xe4e4e40000010101]
  U := [
    0x3fba9917c1d3d0c4072ab8,
    0x35bf3a9d8ae08d91bf9c3f8a8d6fb8e48d8a1b544d2134b55c5a3b26a6a5803d809ec673d6c787bb62a5b0cd23]
  V := [
    0xa49c8a6ac60cabb751079a,
    0xdc7709a46f80a54f7dcc9d513d26a5beb47292ccdb876dd16576c75541e2c2908bd94dd7a5113374c45f271d16]
  inv := [(3, [0x4c0000000098]), (5, [0xb7b7000089b7005b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_229_ok : n77_uu_okC n77_uu_c15_229 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 233)`. -/
def n77_uu_c15_233 : N17Cert where
  r := 15
  l := 233
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1179733507
  G := [0x1e80001e80100e801]
  M := [0xe8e8e80000010101]
  U := [
    0xc9c401100c67c889c95280,
    0x9524246a11c31fc0557f9e723ab18c5da21f902c693e08983679822689d5310504a2a687ae00400151720941d1]
  V := [
    0x44ba94a31d1207926a732d,
    0xa1d51615b95a6ccb197f3e671fd8d67145cfe54ddf0f4dac6175d65750cfa934633c1b95053e07e417e7d35325]
  inv := [(3, [0x9b000000004d]), (5, [0x5d5d0000ba5d002e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_233_ok : n77_uu_okC n77_uu_c15_233 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 239)`. -/
def n77_uu_c15_239 : N17Cert where
  r := 15
  l := 239
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1150116766
  G := [0x1ee0001ee0100ee01]
  M := [0xeeeeee0000010101]
  U := [
    0x5cb694378f9cbc82d1ac2b,
    0xc6aac6000f3006c0406c7ac4c1acd15ca24f46c02e81112c6806d335a92beae6e50f8b93a0c11f14c3c84f929d]
  V := [
    0xa10f756dd37755ac59be3b,
    0x922c2b0edd913520a0a411ce6b52736b08900f5b24972e8fc523ba577a6239b2e74d8f86bb3b2fb476216d92bf]
  inv := [(3, [0x9f000000004f]), (5, [0xbfbf00008fbf005f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_239_ok : n77_uu_okC n77_uu_c15_239 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 241)`. -/
def n77_uu_c15_241 : N17Cert where
  r := 15
  l := 241
  f := 8
  K := 62
  k := 8
  s := 38
  mu := 1140572228
  G := [0x1f00001f00100f001]
  M := [0xf0f0f00000010101]
  U := [
    0x9c952d61923e6ec647646a,
    0xa7169e44ea12513bcfab8d88caad7d3e4df000a6395e8cb42f130dea810067157eab16e7d7d91ce4b6a0790055]
  V := [
    0xeacdbc94fe54219e389b3,
    0xa79aac2369249657ba0ad0e30cbdbeceb4b78d0f754f9648dd1c0f84519d2e177a126de88fc6a21c0a8d89ad79]
  inv := [(3, [0x5000000000a0]), (5, [0x3030000060300090])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_241_ok : n77_uu_okC n77_uu_c15_241 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 251)`. -/
def n77_uu_c15_251 : N17Cert where
  r := 15
  l := 251
  f := 8
  K := 64
  k := 8
  s := 39
  mu := 2190262207
  G := [0x1fa0001fa0100fa01]
  M := [0xfafafa0000010101]
  U := [
    0x5990aac61fbbc3abd51232,
    0xf540935e73f6d7c73340e056910b57127d3cb8057bbdf5842477422030bfdd51c0227997ca6667511d6a4d575a]
  V := [
    0x8ae9c7204d75cf6172ebd9,
    0xbc37a449c12faad63385e649c9a99549a8d168b6dec86c4e80526d85c4c33d8ad9b10f0b34ae8c488befc09339]
  inv := [(3, [0xa70000000053]), (5, [0x3232000064320096])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_251_ok : n77_uu_okC n77_uu_c15_251 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 257)`. -/
def n77_uu_c15_257 : N17Cert where
  r := 15
  l := 257
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 4278255361
  G := [0x1800000300008020001]
  M := [0x804020000000040201]
  U := [
    0x13b8594473da5d8cbe15324e8be1310deea8,
    0x7c8819ca65a024fcc1142795abe188c4e4e51abf468df69331d05e368bd74f638b74304821121964e35145865e]
  V := [
    0x3602994ed1bb79f4097f3c568d1491bd140c,
    0x6a2c002db0f37584c6602f4a05c650b8e8cd331dc384d7e29924a160020a47851a087c573835d10b24816d5035]
  inv := [(3, [0x15600000000055]), (5, [0x4d268000019a6800cd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_257_ok : n77_uu_okC n77_uu_c15_257 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 263)`. -/
def n77_uu_c15_263 : N17Cert where
  r := 15
  l := 263
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 4180652578
  G := [0x1830000306008020c01]
  M := [0x8341a0c00000040201]
  U := [
    0x11bb1528f3e1783a1a302b0e5057e994d049,
    0x3b82cdeec519e11ac223b49fec01c0f9f4210715d9c791a890b0c72ea44546f279ee02e275a650498358745429]
  V := [
    0x498411c920317cfc8101bd886e33fb596495,
    0x7a2a47e906e0ecd8b43e10cd6134b95906800b2b01efb4fa94c00620ac14202833d0e6bb6834dc2973538c9055]
  inv := [(3, [0x15e00000000057]), (5, [0x349a40000691a40034])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_263_ok : n77_uu_okC n77_uu_c15_263 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 269)`. -/
def n77_uu_c15_269 : N17Cert where
  r := 15
  l := 269
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 4087403821
  G := [0x186000030c008021801]
  M := [0x864321800000040201]
  U := [
    0x31a9cf2b67226e0679049fc0ed436055eacf,
    0x380588e4d2b97d44895fa7484d904244e2c1201b07ee9264318a3840324284e04b35548310179c62a231895906]
  V := [
    0xa8b2160c312d92ebe849a0a20e0a1f05ecd,
    0x62bf41d0057af424b07e9c17c7112a49882f34315925819b5cd46e6926cd4f41f119f0cf6a8d4a8c10eb241c5b]
  inv := [(3, [0x16600000000059]), (5, [0x6bb5c000050b5c006b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_269_ok : n77_uu_okC n77_uu_c15_269 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 271)`. -/
def n77_uu_c15_271 : N17Cert where
  r := 15
  l := 271
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 4057238479
  G := [0x187000030e008021c01]
  M := [0x8743a1c00000040201]
  U := [
    0xc81482be6c8f00e78392312e4c4801c56b6,
    0x369a92ab861bd88644670d87ae41fb855e88773f5ea60422a554902e3d138607ea90de8503c2582a85119d5e4c]
  V := [
    0x593cc3edd503bc1a5f363e0443c75a5d5c9a,
    0x5d9dddef5343791cb33aa7082cc21a2614fa17a193490870d808e86e0851a3a0539c6e4b59ad15cac24be0fe01]
  inv := [(3, [0xb4000000000b4]), (5, [0x1b0d80000360d800a2])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_271_ok : n77_uu_okC n77_uu_c15_271 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 277)`. -/
def n77_uu_c15_277 : N17Cert where
  r := 15
  l := 277
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 3969356057
  G := [0x18a0000314008022801]
  M := [0x8a4522800000040201]
  U := [
    0x35a15682e6588c52fe2633488c56c1d438d3,
    0x642dce8817cad608f005408f2ad02aa10502310a4ee671b449a8b72b2382e8780a7528ba62861dc0e18a2d86cd]
  V := [
    0x5ec20c3002c81846424aaae146531c155e80,
    0x4cb158c018499c9c0464a11329045b7ddc4b1897a269e7a064ccca0b24c7d025c25036b55da784c0a5e1459629]
  inv := [(3, [0xb8000000000b8]), (5, [0x5329800001ba9800dd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_277_ok : n77_uu_okC n77_uu_c15_277 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 281)`. -/
def n77_uu_c15_281 : N17Cert where
  r := 15
  l := 281
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 3912852768
  G := [0x18c0000318008023001]
  M := [0x8c4623000000040201]
  U := [
    0xd1a5983b5aa2d66cb3c41c30052e1349280,
    0x12944c2fe249bdc90502c561e8f4f93824481b2a916d783c05b83b3212174d464ac080fa2da09e4ea54bf57810]
  V := [
    0x7e168a80d14a813a267ac4e1c5d0bc51e6d1,
    0x450158af2499b6204b7d38c61062c2656ada05ad91ecd42059f25d0036c56eb7e81a18bd3e91ca08e492b40300]
  inv := [(3, [0x1760000000005d]), (5, [0x1c0e00000380e000a8])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_281_ok : n77_uu_okC n77_uu_c15_281 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 283)`. -/
def n77_uu_c15_283 : N17Cert where
  r := 15
  l := 283
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 3885200099
  G := [0x18d000031a008023401]
  M := [0x8d46a3400000040201]
  U := [
    0x8a8d60c5338af0807126b5d83072a2f9c612,
    0x5980e2edd5ea7041004e168e62f7c3b525191a1bcc2556d8a53cb743c24a2346c065585568af094960b3a80847]
  V := [
    0x6f16984f08a278b85d2d8a19a7d46290dc66,
    0x3411d6eb758ac54e8d31330f001299bc6e6352a54520b3c85db8fc79c588ebd77460170b6ba28608785ba82c9c]
  inv := [(3, [0xbc000000000bc]), (5, [0x389c40000711c40038])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_283_ok : n77_uu_okC n77_uu_c15_283 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 293)`. -/
def n77_uu_c15_293 : N17Cert where
  r := 15
  l := 293
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 3752599413
  G := [0x1920000324008024801]
  M := [0x924924800000040201]
  U := [
    0x590f9e0902fb659eb51c94c54f78b2cdbc16,
    0x8995cd0e68b2a5beb722ac852ba1298c28292a9ada2d62b925fa9987292042314b09fa876f2ee165612c388322]
  V := [
    0x4b8886e61020fdbed28e1841a671d21cc4d9,
    0x8068bead701f4346a00c9035125e42158ed73239f4767fba6041525a2df0d00cc747c0539c6c8cce1b07478d1]
  inv := [(3, [0x18600000000061]), (5, [0x3a9d40000751d4003a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_293_ok : n77_uu_okC n77_uu_c15_293 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 307)`. -/
def n77_uu_c15_307 : N17Cert where
  r := 15
  l := 307
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 3581471101
  G := [0x1990000332008026401]
  M := [0x994ca6400000040201]
  U := [
    0x4a30c86bf031a5465c7798d0f2c04caa36a4,
    0x1346192b7920f0267549a05989f6410cf85c33184b0fb5e9e90e0d69bc568006c165a8ef690c634c9249c8b6d3]
  V := [
    0x59968a60f7530d022e21ca0dc320118a172d,
    0x6ea154cf127a58e28d864c0c62857839d3204b17893087b09242a61a954b07f4e326532822814c2a337129faca]
  inv := [(3, [0xcc000000000cc]), (5, [0x5c2e000001eae000f5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_307_ok : n77_uu_okC n77_uu_c15_307 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 311)`. -/
def n77_uu_c15_311 : N17Cert where
  r := 15
  l := 311
  f := 8
  K := 64
  k := 9
  s := 40
  mu := 3535407164
  G := [0x19b0000336008026c01]
  M := [0x9b4da6c00000040201]
  U := [
    0x6045a5c5033080381844c552ce53dae08e9d,
    0x5b8992a9d21bb56f216d05d121246415a0e0724d9229f9920e12dc7f2ec5ee63615cdb0405a45f24886a848e9a]
  V := [
    0x778616a8f448fc1f26069c1b8609b245769f,
    0x6c0c5b2b740cd5711a0409596e121cad86be242a5e2a34f96814f83691a44f29b1ad68736b95de3085f35d650d]
  inv := [(3, [0x19e00000000067]), (5, [0x1f0f800003e0f800ba])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_311_ok : n77_uu_okC n77_uu_c15_311 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 313)`. -/
def n77_uu_c15_313 : N17Cert where
  r := 15
  l := 313
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 7025633405
  G := [0x19c0000338008027001]
  M := [0x9c4e27000000040201]
  U := [
    0x4d90558da27938c45b8d1662b065d1dcab15,
    0x21b803c9d4ebecd1377f32092a37437944c51db3e300e87bf24e851d3d10e9e50bdc7e9a3e950f44f32a198724]
  V := [
    0x28ca034551a1780912064a1360a8ba0d581d,
    0x6fb90365e82c4a6831903b9cf0756c1c2ed685c31a8a00f48df8426b44cf4833a9256c077d01a326525bfd3874]
  inv := [(3, [0xd0000000000d0]), (5, [0x3e9f400007d1f4003e])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_313_ok : n77_uu_okC n77_uu_c15_313 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 317)`. -/
def n77_uu_c15_317 : N17Cert where
  r := 15
  l := 317
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6936981879
  G := [0x19e000033c008027801]
  M := [0x9e4f27800000040201]
  U := [
    0x5f2a1945b7e83cf4077129d387506cee2c32,
    0x800a8cb1559bb02a4f5f0e8d69d1bb3c90ea7dc3666f99a0ac423821381c0e13f19e26fa1a2960e929201d2e43]
  V := [
    0x6faa48c559ca5c93244d175227d8e131ee00,
    0x40a80862110d5a03662ba006858d18462486da4c9eb71fafc305c09a40ac307903c9e509d8646b104e9a54323]
  inv := [(3, [0x1a600000000069]), (5, [0x5f2f800001faf800fd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_317_ok : n77_uu_okC n77_uu_c15_317 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 331)`. -/
def n77_uu_c15_331 : N17Cert where
  r := 15
  l := 331
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6643574791
  G := [0x1a5000034a008029401]
  M := [0xa552a9400000040201]
  U := [
    0x77269a6b6092f06e04a2831af44428b4a4ce,
    0x17cb98e2c7aa526f127448e22ad67d2614f5130902afb70925bc779b0b9c2816f8f689355c419f26f4bc32947b]
  V := [
    0x5c27060398d2b492d48bc1dc93f2ccfd8ee7,
    0x968ee0a598da549c806f31928b71c1064e314ebbc041739c660c9a68420e8025316da41f9d4ba5d2549cf53037]
  inv := [(3, [0xdc000000000dc]), (5, [0x2110800004210800c6])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_331_ok : n77_uu_okC n77_uu_c15_331 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 337)`. -/
def n77_uu_c15_337 : N17Cert where
  r := 15
  l := 337
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6525291560
  G := [0x1a8000035000802a001]
  M := [0xa8542a000000040201]
  U := [
    0x52a926e1b4690213115fbf100ed901b9571c,
    0x7ba7c4c7e38b12361b2688c383752be158e1293aca73e8fa08774372284e2a82dc4d970b8f52296af53848aab6]
  V := [
    0x4508078fd7413c566d2180c18be3e2951c42,
    0x841c579381a050d4710d0cd241f769648ef16a26848972ec3a1eb04d3916c6357540ed269d9c962dc5e136a060]
  inv := [(3, [0xe0000000000e0]), (5, [0x65328000021b28010d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_337_ok : n77_uu_okC n77_uu_c15_337 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 347)`. -/
def n77_uu_c15_347 : N17Cert where
  r := 15
  l := 347
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6337242812
  G := [0x1ad000035a00802b401]
  M := [0xad56ab400000040201]
  U := [
    0x95434b06073c9644b856bec56ce872515f08,
    0x942f1df1eac04402b466830ef2a0a1ba6525679cdc311220d16629782823032a4081683b64996a54b06320a87a]
  V := [
    0x8727034458450210bc45cc68293988c0ff2d,
    0x9341083087688271326c83a5cbf0d83e84561a05cca60523699ceea32d25a6a4f1297f1f6bbc1c6e32ec487000]
  inv := [(3, [0x1ce00000000073]), (5, [0x68340000022b400115])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_347_ok : n77_uu_okC n77_uu_c15_347 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 349)`. -/
def n77_uu_c15_349 : N17Cert where
  r := 15
  l := 349
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6300926234
  G := [0x1ae000035c00802b801]
  M := [0xae572b800000040201]
  U := [
    0x7599de2df799f6581b07526910e0a1a840b5,
    0x3c3fa6f032bd6024b1443ad6c3d6c56c6899228cab64b37b7a92c17e1ee9abe2f1c2b227374550cf024185f043]
  V := [
    0x73a7db43e092d9a6553fd05294768478e8fc,
    0x238896d062e86854e02bc5a4efb0a1ca0b1f1e3d096aa529d58f44665693cb639350be4c880127a8d59b1d828a]
  inv := [(3, [0xe8000000000e8]), (5, [0x8bc5c000068c5c008b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_349_ok : n77_uu_okC n77_uu_c15_349 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 353)`. -/
def n77_uu_c15_353 : N17Cert where
  r := 15
  l := 353
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6229527637
  G := [0x1b0000036000802c001]
  M := [0xb0582c000000040201]
  U := [
    0x5e208572a1d220e749af9f8ee660aa85f27d,
    0x1c9e1f5299848e050280c716f134f1f0b530769f450ba41c32b4bb44d35a208799da28e73fc31f72f06a9c4289]
  V := [
    0x60c1ccb2590435b11618d35b29c632ca425f,
    0x6f1a1602b201a90ea9129f9ac5f7808a86b77e464e70f27868ae800118a50b040d080a507545a9cd9274f63eb0]
  inv := [(3, [0x1d600000000075]), (5, [0x46a3400008d2340046])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_353_ok : n77_uu_okC n77_uu_c15_353 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 359)`. -/
def n77_uu_c15_359 : N17Cert where
  r := 15
  l := 359
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 6125412969
  G := [0x1b3000036600802cc01]
  M := [0xb359acc00000040201]
  U := [
    0x91b469e15841365f0f63c22b3249c15c1e97,
    0x99b64a14a68be8d03989be1472191930f8fc55bf1766e119d5e740640ea421d84951109f910103e35a082dab5a]
  V := [
    0x964f06e2779a2e20674385e286c6f19a9465,
    0x414a6a631870123a347691c7b1d04d648ca0a38c1be0179aad57448ab7cd4e9474b9789106a647a3947c3d0271]
  inv := [(3, [0x1de00000000077]), (5, [0x8fc7c00006bc7c008f])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_359_ok : n77_uu_okC n77_uu_c15_359 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 367)`. -/
def n77_uu_c15_367 : N17Cert where
  r := 15
  l := 367
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 5991888980
  G := [0x1b7000036e00802dc01]
  M := [0xb75badc00000040201]
  U := [
    0x33109d6b913f65cc861d9eaa8e844713c32,
    0x5a406b4434014d3e292cdb666eca82c5de537934d0e15452a53d2289c91aa424fac980fb3558e5c7a689781ea9]
  V := [
    0x793768616933ccaa57a52d4ce0125181f240,
    0xa3398c85baca320e7d2ea2ed0909128454ef4f120eea997c64d048b512ddc62222fe635667a11734f0f05534c6]
  inv := [(3, [0xf4000000000f4]), (5, [0x6e370000024b700125])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_367_ok : n77_uu_okC n77_uu_c15_367 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 373)`. -/
def n77_uu_c15_373 : N17Cert where
  r := 15
  l := 373
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 5895504707
  G := [0x1ba000037400802e801]
  M := [0xba5d2e800000040201]
  U := [
    0xa8376e8b5429fca6a38f1cc3c1473bc10443,
    0x8114c14f2559ea02f07e32eb34d9550436c1003b1c04a3eda4115395415968f6b2f42e6b05c368d2d9f460e682]
  V := [
    0x6c02966246fb261c85a1ca21571302a29f67,
    0x8d89b870a09aca31eb4be638a9211944d3a87070a9479dcd815460205c884b29be24542118222232350c4713b]
  inv := [(3, [0xf8000000000f8]), (5, [0x4aa54000095254004a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_373_ok : n77_uu_okC n77_uu_c15_373 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 379)`. -/
def n77_uu_c15_379 : N17Cert where
  r := 15
  l := 379
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 5802172179
  G := [0x1bd000037a00802f401]
  M := [0xbd5eaf400000040201]
  U := [
    0xae906a6681bc80fb7635c65fb01b330dad60,
    0xb41fc8b0b283585f6fb9dde7c2f438eeb66d08c80e86b439098c014fcec5f7689d59acf67e805461ebc24918f3]
  V := [
    0x69b602b688da0e36417f88e3f35674dc632e,
    0xb30ee32c8229a52129a5d79e50c195a662ce52d961e1533185a2944f3467ea46a3f0e01646d5533177b1710a33]
  inv := [(3, [0xfc000000000fc]), (5, [0x97cbc000071cbc0097])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_379_ok : n77_uu_okC n77_uu_c15_379 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 383)`. -/
def n77_uu_c15_383 : N17Cert where
  r := 15
  l := 383
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 5741575080
  G := [0x1bf000037e00802fc01]
  M := [0xbf5fafc00000040201]
  U := [
    0x48ce1b100019b5b4e96a301c4f00437ce734,
    0x6f8a2b22c4757e074dbc2e83ad9701c026499dc297a6279971bef4484301706a71d9ff4d98d85b0338c2ee9f1f]
  V := [
    0x529e2f8914c23922a9679faf2299109a5ee9,
    0x87a48b4e890c580a6a733296b353831c24d86910162e47b5cd0a2767d88c0db6f0a91f74a5958b8056add6a17d]
  inv := [(3, [0x1fe0000000007f]), (5, [0x4ca64000099264004c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_383_ok : n77_uu_okC n77_uu_c15_383 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 389)`. -/
def n77_uu_c15_389 : N17Cert where
  r := 15
  l := 389
  f := 8
  K := 66
  k := 9
  s := 41
  mu := 5653016082
  G := [0x1c20000384008030801]
  M := [0xc26130800000040201]
  U := [
    0xf03ed96084cdda8cf1cd00408253c056c1a,
    0x232884c912c8e04b63b2b80e3682b248f2cc533d893798c94d077f70cad4e226ede468e98056994af71bcde876]
  V := [
    0xb14a5ea5743dd676c594ad4873792921174e,
    0x9a5a876bd8c829e4fa2ba62f06e9c8569e9496541d8d37a98ca87e53a411171400f21d5da4470ba5f169824170]
  inv := [(3, [0x20600000000081]), (5, [0x9bcdc000074cdc009b])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_389_ok : n77_uu_okC n77_uu_c15_389 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 397)`. -/
def n77_uu_c15_397 : N17Cert where
  r := 15
  l := 397
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 11078202799
  G := [0x1c6000038c008031801]
  M := [0xc66331800000040201]
  U := [
    0xb5624e779120e19161a48e2785a51b4dc130,
    0x518f6473612b357ee4acd06ac9563596d7670b1c6380035d319ea01092db0ed710c0b6484a8250ad0170f07c1b]
  V := [
    0x65d253c4626df02a7ca51895a145c451832f,
    0x4e048cd1143fafd6dba978156654a9c1e1e8705402b151d509c007d0913d1723c117a970898911112934700df]
  inv := [(3, [0x10800000000108]), (5, [0x773b8000027bb8013d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_397_ok : n77_uu_okC n77_uu_c15_397 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 401)`. -/
def n77_uu_c15_401 : N17Cert where
  r := 15
  l := 401
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 10967697036
  G := [0x1c80000390008032001]
  M := [0xc86432000000040201]
  U := [
    0xb62cc666a9d150710782b871889050548f7,
    0x250f40ee791a7a6f565f4425b13828c49cdaa2a9555659e431b1193a29c949d0c191940d321168c13b92280813]
  V := [
    0x9d201c85d97ceed6601b0466b28050b5ad08,
    0x52044a8df6116d2f5c6988c5cdc152507ccc9acbabd22b1d865307a742076831da0ca8c41fa097c72025a40ea5]
  inv := [(3, [0x21600000000085]), (5, [0x2814000005014000f0])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_401_ok : n77_uu_okC n77_uu_c15_401 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 409)`. -/
def n77_uu_c15_409 : N17Cert where
  r := 15
  l := 409
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 10753169954
  G := [0x1cc0000398008033001]
  M := [0xcc6633000000040201]
  U := [
    0x246468cd1b908b2201b621ee8d3282d20730,
    0x5487cf28eaab966d248d30d96b34f4771e578f0be1159b9d24824b85e3d193d20a88d304a79b5e62467cb9cf68]
  V := [
    0x1ca81f4b637245e6160883c498763a6f115c,
    0x58e12ff8330b5420cc759ed7991551b4f1106ca867aef382062ae1b2d90e8714ee048835503a4f60a92865e2d3]
  inv := [(3, [0x11000000000110]), (5, [0xa3d1c00007ad1c00a3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_409_ok : n77_uu_okC n77_uu_c15_409 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 421)`. -/
def n77_uu_c15_421 : N17Cert where
  r := 15
  l := 421
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 10446666298
  G := [0x1d200003a4008034801]
  M := [0xd26934800000040201]
  U := [
    0x85dc33a8b5ecc30a8d639ccad379e2902b91,
    0x45b9ec8682652320dca6b1980831a2f2787c81385ee2f5a020bf602d229f53bbfc25f8d8c311602d96d0ad0e2f]
  V := [
    0xd083f1c7c27c42d4e5415b64c3e264c6123f,
    0x2bad61c4c4fca80356bbe704af50350ca16906d1b2c9e35d1b15a300194baf05048c6f1e8a0c99233146503ee2]
  inv := [(3, [0x11800000000118]), (5, [0x2a15000005415000fc])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_421_ok : n77_uu_okC n77_uu_c15_421 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 431)`. -/
def n77_uu_c15_431 : N17Cert where
  r := 15
  l := 431
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 10204284249
  G := [0x1d700003ae008035c01]
  M := [0xd76bb5c00000040201]
  U := [
    0x44296083d340c5d7740780db653715b0e750,
    0x8bdb9129b19e4650456ec11bceb0bd16499877c7ddce52b01d40e3ccaf8716579dcddcd6a65af208b868cb0c55]
  V := [
    0x92cf13f0c913a30d3ec48de0379b94cd7ad5,
    0xc0123b6800d929a1c87a7431138c5281ead5098b0ed926c569f4a0ed5b2af372656fd2550b8e4b2031d52aa46]
  inv := [(3, [0x23e0000000008f]), (5, [0x2b1580000561580102])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_431_ok : n77_uu_okC n77_uu_c15_431 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 433)`. -/
def n77_uu_c15_433 : N17Cert where
  r := 15
  l := 433
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 10157151296
  G := [0x1d800003b0008036001]
  M := [0xd86c36000000040201]
  U := [
    0x1383a9b1f7fdd52eab73cca4d61135f60c50,
    0x41b706583c00756c529cd61e532499916da2d422276d07de5c64d70c692da301f3c87c7b56a10179a0eb60052e]
  V := [
    0x9e0a6297f3b0d2630c05158f0760f8b1e0bb,
    0x64ea83f3c89ea8c4a15f0d978196dbd337a249231101c323a294a91a9f6901f055f69f2a8c0ddceee10bd50a3b]
  inv := [(3, [0x12000000000120]), (5, [0x56ab40000ad2b40056])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_433_ok : n77_uu_okC n77_uu_c15_433 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 439)`. -/
def n77_uu_c15_439 : N17Cert where
  r := 15
  l := 439
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 10018329183
  G := [0x1db00003b6008036c01]
  M := [0xdb6db6c00000040201]
  U := [
    0xa8cb32f45c66b88729366131230c160a4a61,
    0xa69b0c6e150e170ea112374b6014be2ac9225654c984a591f22ed113160795db5e96174d3e24af99f8969014ae]
  V := [
    0xe9c65e36b05d816b3814da0a6505925b23e,
    0xbe5f032d5584a47c98b9a84e33e1ae7087695087412574b5b9909390084d4a548377409464951978104a1d242b]
  inv := [(3, [0x12400000000124]), (5, [0xafd7c000083d7c00af])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_439_ok : n77_uu_okC n77_uu_c15_439 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 443)`. -/
def n77_uu_c15_443 : N17Cert where
  r := 15
  l := 443
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9927870229
  G := [0x1dd00003ba008037401]
  M := [0xdd6eb7400000040201]
  U := [
    0x385f372342a0f65486142241f83570e6e8fe,
    0x273858308366996834c768f50a9bd060752159a26786f9f0299879352730362b05e9b8a7b7ac8f816036a50ebf]
  V := [
    0x1de1ca8ded944eac4876d540036d10686861,
    0x50850593d258c818ddc814f00f8596cad17856b657d86ac0c63d172c5071c65a0005092e31e20799a7c581be5f]
  inv := [(3, [0x24e00000000093]), (5, [0x58ac40000b12c40058])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_443_ok : n77_uu_okC n77_uu_c15_443 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 449)`. -/
def n77_uu_c15_449 : N17Cert where
  r := 15
  l := 449
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9795203811
  G := [0x1e000003c0008038001]
  M := [0xe07038000000040201]
  U := [
    0x708006bb4c83d0e6f8113d67e777d01871a2,
    0xaeb9cbcd26534e845ddf9b6b3577b1edacfd1b1f71d43c94b50e17d798a759386a3e7c7eab8fa9abf611481b8a]
  V := [
    0x980dc39a9cb07320c698a92a335aea89bef1,
    0x8b3b427b0625c01f104937427ad685c82e215f9dc5990712ca7d46cb90990a137dd135836232966415e3c45aec]
  inv := [(3, [0x25600000000095]), (5, [0xb3d9c000086d9c00b3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_449_ok : n77_uu_okC n77_uu_c15_449 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 457)`. -/
def n77_uu_c15_457 : N17Cert where
  r := 15
  l := 457
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9623734160
  G := [0x1e400003c8008039001]
  M := [0xe47239000000040201]
  U := [
    0x9e39a69d4f62da7ab6069b0218610ccae26,
    0x434e24f0d24ebd4ad85540e2af5e234b5d88b4b84bca080270551ddf90578f50cb01cb28681fde6fe5ab0cab64]
  V := [
    0x1c6827b1ae43110ecda39663aeb18d580249,
    0xa98ceab3e5cb241a4c51bb92c262895dd8e5621856ba9df8ce32cddaa8566ba7a624e6f5832090f78001b5a919]
  inv := [(3, [0x13000000000130]), (5, [0x8944800002dc48016d])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_457_ok : n77_uu_okC n77_uu_c15_457 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 461)`. -/
def n77_uu_c15_461 : N17Cert where
  r := 15
  l := 461
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9540231044
  G := [0x1e600003cc008039801]
  M := [0xe67339800000040201]
  U := [
    0xebed4b05bc019e33ce1e8940029b6ec1178,
    0xe369d648164d0c36547971a68036b24249447d8c115424fcd2d07b8bb9ea915df8e0cebc27722cd68d6149e812]
  V := [
    0x8ee8991858452ed490bd470684b1d1dc1af6,
    0x5c88b4ce5909830cd3e1a582b3b31dd5cebc912ede2090dd9f3e8b19ec677bd2226c4a7a61ed89353db8e0f95b]
  inv := [(3, [0x26600000000099]), (5, [0x2e17000005c1700114])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_461_ok : n77_uu_okC n77_uu_c15_461 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 463)`. -/
def n77_uu_c15_463 : N17Cert where
  r := 15
  l := 463
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9499020543
  G := [0x1e700003ce008039c01]
  M := [0xe773b9c00000040201]
  U := [
    0x934363a9522dcb9ce3beddd6581cc570c9ac,
    0xb4d2a1eec10e0e7ca86b05384326083640f6a86b933921f48c7b51c3130a5565b3808d4a8c25f9550a8cd1864c]
  V := [
    0x175820e330582aea0f9e34e9ad6345a5b7ab,
    0xdfa3e73b2b9208292e6fe3aa82e84645075e38f089e1730e2e531bcc5e2bcbb0b1b78e154c465e9643de0acc14]
  inv := [(3, [0x13400000000134]), (5, [0x5cae40000b92e4005c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_463_ok : n77_uu_okC n77_uu_c15_463 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 467)`. -/
def n77_uu_c15_467 : N17Cert where
  r := 15
  l := 467
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9417658483
  G := [0x1e900003d200803a401]
  M := [0xe974ba400000040201]
  U := [
    0xd2c01a70c41bdc599bc90141776a02fb323f,
    0x19b9368bc1e4ed1f41dc5f5fc6283306cae360afe586f278616f696fce4da6bd2cd0d74d4224c12d5998ae300a]
  V := [
    0x3fdcea1985f4569533003375512ce15584a4,
    0xd5d80645edd8c2fadea9be804abb2f36e58b9d1b0f2c771131d078940e650e0d931d7f4f9de021104c827eef27]
  inv := [(3, [0x26e0000000009b]), (5, [0x8c46000002ec600175])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_467_ok : n77_uu_okC n77_uu_c15_467 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 479)`. -/
def n77_uu_c15_479 : N17Cert where
  r := 15
  l := 479
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9181725493
  G := [0x1ef00003de00803bc01]
  M := [0xef77bbc00000040201]
  U := [
    0x63b1eceff1f5c4046d433bb5dd575ca204c5,
    0x5a00a3f0c29e4cb9c1d39870ac10aedf258be8e6d4e264d5460aadef2aae75e20c2218c48d0010f578d87eba6b]
  V := [
    0x14f2a79dc66b852b75cb8c390ee8acf439cf,
    0x8a1d923b810c5217d0541624858ca71463453fd1ebac3e6b771a12424f0ec42a8b3bb0bb6f8155c8d7f92a588d]
  inv := [(3, [0x27e0000000009f]), (5, [0xbfdfc00008fdfc00bf])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_479_ok : n77_uu_okC n77_uu_c15_479 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 487)`. -/
def n77_uu_c15_487 : N17Cert where
  r := 15
  l := 487
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 9030896327
  G := [0x1f300003e600803cc01]
  M := [0xf379bcc00000040201]
  U := [
    0xe28f89d5d3e215e9442bedab7545c6c2354b,
    0xd59df1eb6814d1feb206adfc85125b5831e4acb46ed55845c53339306e9d5cabf6a2859a29aa01cbef1f0a0e97]
  V := [
    0xe1f7b5e19878599afd59494d4816a302762e,
    0xb46ad8c663482a8ba2475a060ca21bab026f25d0377d0552d1aceaba2eba344918ea9633ba0f471ce2074c28fc]
  inv := [(3, [0x14400000000144]), (5, [0x92490000030c900185])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_487_ok : n77_uu_okC n77_uu_c15_487 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 491)`. -/
def n77_uu_c15_491 : N17Cert where
  r := 15
  l := 491
  f := 8
  K := 68
  k := 9
  s := 42
  mu := 8957324870
  G := [0x1f500003ea00803d401]
  M := [0xf57abd400000040201]
  U := [
    0x6767552ef6637ced7d5cd69ccc54dbd217ab,
    0x960adb7cc8b74e4b3aaf585d1ca18f48ddbccaa5a7d405d36f69ab57037c8356c347d4d18776a15b46e2c874f0]
  V := [
    0xc1802c21b023fcb88a7d34de0f422ac23109,
    0x64890a4768c2834b114ae0c64a3dbc2c743bef8d6b2aab8161da617c98c6f475cf0e539cea9401eaa48f34654b]
  inv := [(3, [0x28e000000000a3]), (5, [0x311880000621880126])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_491_ok : n77_uu_okC n77_uu_c15_491 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 499)`. -/
def n77_uu_c15_499 : N17Cert where
  r := 15
  l := 499
  f := 8
  K := 70
  k := 9
  s := 43
  mu := 17627440927
  G := [0x1f900003f200803e401]
  M := [0xf97cbe400000040201]
  U := [
    0xeb3df82aca91e9a51adf6f02134078a220ec,
    0x4872f055ca902806564e92d5c195f7446b6f46c3b6b5f2d83a7589859ab5f41a4ad873bbcc7c9700cb2f3cc870]
  V := [
    0xc1cf6862105e7fd9455cdc876e46eb8bd2a2,
    0x38b2d80a70d9164fac944f93ee872a17498db812156149c282257c745f38c29b70e3c0b1014556cd66f00fa0d]
  inv := [(3, [0x14c0000000014c]), (5, [0xc7e3c000095e3c00c7])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_499_ok : n77_uu_okC n77_uu_c15_499 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 503)`. -/
def n77_uu_c15_503 : N17Cert where
  r := 15
  l := 503
  f := 8
  K := 70
  k := 9
  s := 43
  mu := 17487262470
  G := [0x1fb00003f600803ec01]
  M := [0xfb7dbec00000040201]
  U := [
    0x643d483d11831a5a316cb58c3f5d7a804cc0,
    0x9b5dea618907750190edc8338ed8c5f41aca7626c7cc380d024a08086b38b58838a39280d9ca0732cd9dac3daa]
  V := [
    0x446937c3f0b2a5349961c20996db2404069e,
    0x10670a25e7e85cae475d1aa7338c1aee660ef713b114605377dc41c114138751453d23b3091330ede19c3f5a38]
  inv := [(3, [0x29e000000000a7]), (5, [0x64b240000c93240064])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_503_ok : n77_uu_okC n77_uu_c15_503 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 509)`. -/
def n77_uu_c15_509 : N17Cert where
  r := 15
  l := 509
  f := 8
  K := 70
  k := 9
  s := 43
  mu := 17281125781
  G := [0x1fe00003fc00803f801]
  M := [0xfe7f3f800000040201]
  U := [
    0xbf1213db175480e3e91ca823ac135c872be8,
    0x42e1da4dc4e6e378d110d25b605944e0ba27ad38aa4908d2f76c4191e79e6c3d8914b5860ab2efda4070c7837a]
  V := [
    0x1f77201056138282fd7076a6e601189cf0e0,
    0xf911f5fd10b0fcf7567ccfe22b763f4d6c7e44710ac84003cfbd3f163321f172edf68b48f27721e66848b992c1]
  inv := [(3, [0x2a6000000000a9]), (5, [0xcbe5c000098e5c00cb])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_509_ok : n77_uu_okC n77_uu_c15_509 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 521)`. -/
def n77_uu_c15_521 : N17Cert where
  r := 15
  l := 521
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 33766192024
  G := [0x182000006080040082001]
  M := [0x82208820000000100401]
  U := [
    0x7fd3b4849d42813085ff714ac694d2418a5740e96a09e50dcd,
    0x4c90e0452209d43498cf4a00d690dd3b8f26096826ce24550a6153c395b336dc2415083a1cc438ec6b4ed18d9a]
  V := [
    0x518ef470d9164c10f9e82083b288133c9292603f0b0bd409ae,
    0x3d04a249d7085d42f0fb4350d1d9ba4945379d167cd3b7c5952b897724b212db10f56754918525be151e40006d]
  inv := [(3, [0x56c0000000000ad]), (5, [0x1a068000003406800138])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_521_ok : n77_uu_okC n77_uu_c15_521 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 523)`. -/
def n77_uu_c15_523 : N17Cert where
  r := 15
  l := 523
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 33637067007
  G := [0x1828000060a0040082801]
  M := [0x82a0a828000000100401]
  U := [
    0x801ec19cb6460f86846750cd0621d2028cd65d5681c1113ce5,
    0x565c04f1c124151254357e49e55da014c510785171c8e1d1fb7d48708cac0f13970499634ff1e4f25619a12117]
  V := [
    0x38dd5340e10ccc9299651b8280f9dd6f98475daf6fcae09910,
    0x37d19570d8684da2f4650897122cd40cc1218d622e8615b40b480ec2b5a96c57a0ec887c41f0448835d710f040]
  inv := [(3, [0x2b800000000015c]), (5, [0x344d100000688d100068])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_523_ok : n77_uu_okC n77_uu_c15_523 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 541)`. -/
def n77_uu_c15_541 : N17Cert where
  r := 15
  l := 541
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 32517903964
  G := [0x1870000061c0040087001]
  M := [0x8721c870000000100401]
  U := [
    0x199a9718834e8e074cb8849f14f91907d1745158141cd150a6,
    0x98f57343d6c8a42e559045110e89c3f60151cfc560f76d8d87c2187dd71149a56983d451e92d5525d1e000476]
  V := [
    0x5f89b548874f8e52e5376ad786ee04510626712b80df769a02,
    0x62d0c2b5a12b4e00d1078012271573345146794e3f2075d8c68382534d7f2058d191bc549252a5f47784419410]
  inv := [(3, [0x2d0000000000168]), (5, [0x1b06c000003606c00144])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_541_ok : n77_uu_okC n77_uu_c15_541 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 547)`. -/
def n77_uu_c15_547 : N17Cert where
  r := 15
  l := 547
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 32161217632
  G := [0x188800006220040088801]
  M := [0x88a22888000000100401]
  U := [
    0x1749571cfd4792c5dd6c585d721543106027a46a49d4504554,
    0x38488009622e93c6a61d1b8cf850724c8c3430d221047790e12a153770b512a1d5f56a288ff82d310617e0e9a7]
  V := [
    0x3f4906e891775b266d064298a7d5832b56881169244dd68038,
    0x89352a130384a02ac20059ee65570509130cd173046978dd04edb74a87b02d727401a7ae22091d92580823042]
  inv := [(3, [0x2d800000000016c]), (5, [0x52148000001b548001b5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_547_ok : n77_uu_okC n77_uu_c15_547 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 557)`. -/
def n77_uu_c15_557 : N17Cert where
  r := 15
  l := 557
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 31583816956
  G := [0x18b0000062c004008b001]
  M := [0x8b22c8b0000000100401]
  U := [
    0x3c5ce2397b434c24c90f0e878088b1039811e8d811d1c3760e,
    0x579db66c2076d4d691718642f7aa2906d755b93a6d1fa57c2839d5b209bc45de16060d6ece5204377992e5dcd7]
  V := [
    0x6f8215898b528a51ec0c444ed5394a601d76c9b7160bb5d0f7,
    0x3c2086cd234f624258fe28ca8601c1254e65e9f5360762d1fc8a5fd2fc6827da7300850dd10221e52f5071dc15]
  inv := [(3, [0x5cc0000000000b9]), (5, [0x5394e000001bd4e001bd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_557_ok : n77_uu_okC n77_uu_c15_557 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 563)`. -/
def n77_uu_c15_563 : N17Cert where
  r := 15
  l := 563
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 31247222104
  G := [0x18c80000632004008c801]
  M := [0x8ca328c8000000100401]
  U := [
    0x405f3455283ec346041b535f50e85d24de14b1590b87051dd6,
    0x4e928785eb5b9ae2bd1328d47255df221127d5eb7ecb84d1ed60043649e14919e0b2132c1a4722170cca37fc5d]
  V := [
    0x35328622b4ad9d6e85d8b568338987f9ac6dc6b145634489a,
    0x634c733485734f16a1234e4011d9504dc2e8b1be5c44d731cc2118957ce9779165c518330af2a9ae164e08a179]
  inv := [(3, [0x5dc0000000000bb]), (5, [0x384e100000708e100070])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_563_ok : n77_uu_okC n77_uu_c15_563 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 569)`. -/
def n77_uu_c15_569 : N17Cert where
  r := 15
  l := 569
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 30917725913
  G := [0x18e00000638004008e001]
  M := [0x8e2388e0000000100401]
  U := [
    0x440d013d6d8dce37e61049c07009e640c422663331d6e88dfd,
    0x1284e671703fd3e2cd3c7d6345a96d4906c530285cc5a8dd4a1218a2d19c42966680d77f5863d94905dc000806]
  V := [
    0x224f62510e551a81c92f2414128e111e58d15167596104f08d,
    0x5b452654781f9cb609060ece5674443685d25107304eb264c372d152b42516d06641391998a1b979556230199f]
  inv := [(3, [0x5ec0000000000bd]), (5, [0x71dc700000555c7000e3])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_569_ok : n77_uu_okC n77_uu_c15_569 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 571)`. -/
def n77_uu_c15_571 : N17Cert where
  r := 15
  l := 571
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 30809432653
  G := [0x18e8000063a004008e801]
  M := [0x8ea3a8e8000000100401]
  U := [
    0x150c96195b3cc4e00d820c00b4c8352dc6d29d93296114f593,
    0x78108b8f60100525cea3582b249e25c5af619df41dd707de834627696108c9c809d7b001181d1923c5ed3b086]
  V := [
    0x7d156725153681515454388be1d0f42b5c23d5088e9883fc7a,
    0x260cd73056841a31c19b8ae17115ae8dc102c14b84d455d816261104888416c3007023396224d57f2c10529630]
  inv := [(3, [0x2f800000000017c]), (5, [0x1c872000003907200156])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_571_ok : n77_uu_okC n77_uu_c15_571 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 577)`. -/
def n77_uu_c15_577 : N17Cert where
  r := 15
  l := 577
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 30489057270
  G := [0x190000006400040090001]
  M := [0x90240900000000100401]
  U := [
    0x7e581261243e1ce321f90642248228154f259065801266e87f,
    0x2b13263dac764b461dbe51e1e204b5861bc31da41e55e34048140002ed6261848470931fddd74c4039de733dfd]
  V := [
    0xe1ff20df6794f456d6f342381042c0e835761487181707060,
    0x5c943cc833c02d3c0f80ca04839f11c5096fa087e9751ae19425594060c3918f850c46c4cf581a41f41a08008]
  inv := [(3, [0x300000000000180]), (5, [0x5695a000001cd5a001cd])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_577_ok : n77_uu_okC n77_uu_c15_577 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 587)`. -/
def n77_uu_c15_587 : N17Cert where
  r := 15
  l := 587
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 29969652546
  G := [0x1928000064a0040092801]
  M := [0x92a4a928000000100401]
  U := [
    0x748de31cce57458840ec834757d412215b88711c55c808516b,
    0x75029641d8384ce3f60a60cf891cfb62c9e799391206c231250cc967b16d7b50501e045c4b68cdd71507b80c9c]
  V := [
    0x8b59b6d1ae54e292ca468954989904539ac3d1555720e4e1d3,
    0x31ce5901dc37ce60206067cc77cc3b0b16615c9116dfa1681a071eb5ca0b1d5db241a27cce35c9381fc81569e8]
  inv := [(3, [0x61c0000000000c3]), (5, [0x58160000001d560001d5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_587_ok : n77_uu_okC n77_uu_c15_587 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 593)`. -/
def n77_uu_c15_593 : N17Cert where
  r := 15
  l := 593
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 29666418288
  G := [0x194000006500040094001]
  M := [0x94250940000000100401]
  U := [
    0x369ae2299a1d241790953651c4d21e26de111551305c28d812,
    0x8f44f1c20942e322e0b64519d0fdd7290b51bd471ee3f094313da0d318fb8e91f7a9f50f8ae24d1b5a22143487]
  V := [
    0x275ef34da2625ff19554061d200cd441d237657d8c59424202,
    0x449ea8c4e816d683788839169048a905e3f2ec2f809ac8384012519601f00f9b524d9e464938297a27ccb62211]
  inv := [(3, [0x62c0000000000c5]), (5, [0x3b4ed00000768ed00076])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_593_ok : n77_uu_okC n77_uu_c15_593 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 599)`. -/
def n77_uu_c15_599 : N17Cert where
  r := 15
  l := 599
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 29369258839
  G := [0x195800006560040095801]
  M := [0x95a56958000000100401]
  U := [
    0x2c01c55da11d5170800b2625618910182273f1ba0d03479d94,
    0x11d015fa195f5526b5f6130617ca3f066477080f755673f15f8e17c4ce375f0bf59483728353b91a1acb18ed29]
  V := [
    0x784124cc3f695057ec637ad0524d0f7c09c339c29401902e43,
    0x4051110c59881164799e619f690a1650e001d4641a602798cf48402771c84d41d4c982498f03d142440ea6b425]
  inv := [(3, [0x63c0000000000c7]), (5, [0x77ddf0000059ddf000ef])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_599_ok : n77_uu_okC n77_uu_c15_599 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 601)`. -/
def n77_uu_c15_601 : N17Cert where
  r := 15
  l := 601
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 29271524201
  G := [0x196000006580040096001]
  M := [0x96258960000000100401]
  U := [
    0x6c1033c8ce419b76c0fb0b5d961cbc3a238690ca85da80c916,
    0x7787653c9e931063fc695f6306849a7942107c7f7f6312b40a089c2215170608e17d31431656a4f7689032e480]
  V := [
    0x6706b194b08adfb0618009105330cf7c0b99019b6958f1188f,
    0x6a080685da1313195a3728c073e0f13a4ea9512a7819913d022f1ba338162ad0d6dc577f99b248d2151d748e27]
  inv := [(3, [0x320000000000190]), (5, [0x1e078000003c07800168])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_601_ok : n77_uu_okC n77_uu_c15_601 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 607)`. -/
def n77_uu_c15_607 : N17Cert where
  r := 15
  l := 607
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 28982184588
  G := [0x1978000065e0040097801]
  M := [0x97a5e978000000100401]
  U := [
    0xd047488552220d2b02a14db77823e845bc181176ca5c008be,
    0x45a33972131ac86295c95ec73699fb1d8a9965e73850a385f82705f38547964886c54e4b9b20a468635d3289e1]
  V := [
    0x8ae20598588a4b2034287a958169d30120f400e190da655a2d,
    0x31ca5511ec108ff75251355c34820f4860d340856c0f411c1c71144641e52698860a3b0a5b425c5b08a3e13db3]
  inv := [(3, [0x328000000000194]), (5, [0x5b16c000001e56c001e5])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_607_ok : n77_uu_okC n77_uu_c15_607 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 613)`. -/
def n77_uu_c15_613 : N17Cert where
  r := 15
  l := 613
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 28698509045
  G := [0x199000006640040099001]
  M := [0x99264990000000100401]
  U := [
    0x8bd4b8d2380da4d78948340c63d862254ca081fd8de3e1c1e2,
    0x6141870cca9785d3dd76070231f515568716d4cc13c098fcc5805f32ede84c5974dc2e3bd3e6c5b6214843c0a0]
  V := [
    0x3f9bf3a9300584b6e9709551b0920166e4967cc64b82505dbf,
    0x4ed63858b483ccf95c7a12a4b62c391141392c344688c7507c1262d1d48f74420189590a81e5ac8c108af0f08a]
  inv := [(3, [0x330000000000198]), (5, [0x3d4f5000007a8f50007a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_613_ok : n77_uu_okC n77_uu_c15_613 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 617)`. -/
def n77_uu_c15_617 : N17Cert where
  r := 15
  l := 617
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 28512457123
  G := [0x19a00000668004009a001]
  M := [0x9a2689a0000000100401]
  U := [
    0x179e04611123dc04221b499bf7d4f97d8bb924db4e5fd7ba68,
    0x6a0a090f3974c77043129c988893b294048099f26e0b5c05888dde17800129913e5c63d04a5607b8013d9a087]
  V := [
    0x476156a0aa6d22327415319e955818978b66ed1b681f41d5f6,
    0x258cc77c954e46c7c9682d91c7e0e1225cf2b9d21adb53d14a9515e928f12896b404f510d542e1048dcb135d7a]
  inv := [(3, [0x66c0000000000cd]), (5, [0x5c972000001ed72001ed])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_617_ok : n77_uu_okC n77_uu_c15_617 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 619)`. -/
def n77_uu_c15_619 : N17Cert where
  r := 15
  l := 619
  f := 8
  K := 70
  k := 10
  s := 44
  mu := 28420332867
  G := [0x19a8000066a004009a801]
  M := [0x9aa6a9a8000000100401]
  U := [
    0x29c1897964669212b45411cf753c99630a23f1574a20d4b997,
    0x578f05d6131a0ac4f17d8a20206406949ba51a2138d7a285685b87f866647712094a522608998267399b337e56]
  V := [
    0x53dea674ec8049b508a57fc7588d5f35869769b785219634a9,
    0x42c31114537983a2049b5b1c1490f51812968a1947c7468e315e18745a58128e85be288909c37d78531903cd22]
  inv := [(3, [0x33800000000019c]), (5, [0x7bdef000005cdef000f7])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_619_ok : n77_uu_okC n77_uu_c15_619 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 631)`. -/
def n77_uu_c15_631 : N17Cert where
  r := 15
  l := 631
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 55759702202
  G := [0x19d80000676004009d801]
  M := [0x9da769d8000000100401]
  U := [
    0x455c78c249815632b57a6b22805a1492e499c8595e65c9a234,
    0x4142b921b89350958d3024400745039c48f8649b8989d15d4c8bd46761823257b06442934110e8323b1636895c]
  V := [
    0x38e747297c0120263d5c4690637cd553d4768214454b88ce70,
    0x7f5e33b89a7d01f2fc121919072c941ee401006e4c61c72a7265e6f780e18acb344a1e1bcda344d88b1ce6be31]
  inv := [(3, [0x3480000000001a4]), (5, [0x1f87e000003f07e0017a])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_631_ok : n77_uu_okC n77_uu_c15_631 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 641)`. -/
def n77_uu_c15_641 : N17Cert where
  r := 15
  l := 641
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 54889816052
  G := [0x1a00000068000400a0001]
  M := [0xa0280a00000000100401]
  U := [
    0x2cc5e2c4f62cd6f234a38866f9ae446acba85e03278cd7a155,
    0x311284f2523c1880547a2447b24589824645481e34c789b95098d666496d1a96d135226fe1f5dd476010d66997]
  V := [
    0x7d0a27ca187c998120e34650b446369f59a0118f22c164b020,
    0x7a87866e0a950282312d3c8039f51d98a326861408de46294f445987d9fc54d49256272164c0f673311fe1ec1b]
  inv := [(3, [0x6ac0000000000d5]), (5, [0x20080000004008000180])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_641_ok : n77_uu_okC n77_uu_c15_641 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 643)`. -/
def n77_uu_c15_643 : N17Cert where
  r := 15
  l := 643
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 54719085675
  G := [0x1a08000068200400a0801]
  M := [0xa0a82a08000000100401]
  U := [
    0x28565075e78e5333267b3bc886cc780fc633f833731601d494,
    0x74ad87ca73447a8e4369cd006c59866a4958e647965411db98113b9d24288050225d1851911acb48e5f738ce8]
  V := [
    0x7618037c448216887963366633fe25752374a96c6107c09531,
    0x738584101c7f18e2020f5094113d59838125e05a2a9cc3f11d6e08c9c40a5710d5f17c55960914d755d137a840]
  inv := [(3, [0x3580000000001ac]), (5, [0x40501000008090100080])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_643_ok : n77_uu_okC n77_uu_c15_643 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 647)`. -/
def n77_uu_c15_647 : N17Cert where
  r := 15
  l := 647
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 54380791482
  G := [0x1a18000068600400a1801]
  M := [0xa1a86a18000000100401]
  U := [
    0x759a15c9884e8ef6a0ad15a519aa5a485d61055404da689c79,
    0xa0a2d76010068d7680d475d808e6112fc302093e0d10778d6d2c01024e4d2ecdf0cddb172320ddf1544db46a5a]
  V := [
    0xa10813d17c694457744f65c4878c124184a5ee036b54c81cbe,
    0x3ae2ea00bb084272aa629e8da58e77785513885d6341c321f74d47f495c26412929d113ae22088a6a152f215b4]
  inv := [(3, [0x6bc0000000000d7]), (5, [0x61184000002058400205])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_647_ok : n77_uu_okC n77_uu_c15_647 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 653)`. -/
def n77_uu_c15_653 : N17Cert where
  r := 15
  l := 653
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 53881121117
  G := [0x1a30000068c00400a3001]
  M := [0xa328ca30000000100401]
  U := [
    0x73003a213a70cdb38e511166c908809a07a0be321b4db3d581,
    0x640750e2752a62965ce23d0ac9fdf0791f88c65a721637b4fa6b63008e45680c18ad364ce1f018be90a1984633]
  V := [
    0x448484cdba9c0c4154bb5955f4cd6b735da5ea312c400259ea,
    0x3cd7957a3b9d4c09601720c22170221c5ec0a1516d54496d5e628870601b43493229ce0b9db969684dd063005b]
  inv := [(3, [0x6cc0000000000d9]), (5, [0x41505000008290500082])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_653_ok : n77_uu_okC n77_uu_c15_653 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 659)`. -/
def n77_uu_c15_659 : N17Cert where
  r := 15
  l := 659
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 53390549452
  G := [0x1a48000069200400a4801]
  M := [0xa4a92a48000000100401]
  U := [
    0x299d6715807342d87d0ba1d3f04279411773914159cb94e264,
    0x9e6484fa8a5a6156e28e1261e73218585de1d090078f969a8d63d2c8b25b651cc6b95d070dc6347b0e5ec6243c]
  V := [
    0x558fe705709d5ec8806720cec0305b095dd6d4d23484b36089,
    0xe5d6d07a0286b56d0238c549603b531cf8be6052a4900d3199a645fc996b8c412e1c19cc95de59809c63be55]
  inv := [(3, [0x6dc0000000000db]), (5, [0x83e0f0000062e0f00107])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_659_ok : n77_uu_okC n77_uu_c15_659 = true := by decide +kernel

/-- The certificate for `(r, ℓ) = (15, 661)`. -/
def n77_uu_c15_661 : N17Cert where
  r := 15
  l := 661
  f := 8
  K := 72
  k := 10
  s := 45
  mu := 53229004673
  G := [0x1a50000069400400a5001]
  M := [0xa5294a50000000100401]
  U := [
    0x64de57e41a2d1fb5c9c734c1a1e51b6de726dd6d6fa5e58e5e,
    0x3c0057e9a47248a751c08b0673e0272106243155891115eca10a8fa9705b0e8f09fcbe3e41f9f4967a4842b4e2]
  V := [
    0x1e4dc6666da04456fdfb0acbf1c12e89e3ca24d19f5187593a,
    0x33522701ca0b80f13878231f37ba7f0d03f054798958f1f9161012c1067c7466b29c34211829ecf71f0da80a4c]
  inv := [(3, [0x3700000000001b8]), (5, [0x2108400000420840018c])]

set_option maxRecDepth 100000 in
theorem n77_uu_c15_661_ok : n77_uu_okC n77_uu_c15_661 = true := by decide +kernel

/-- The certificates for `r = 15`. -/
def n77_uu_T15 : List N17Cert :=
  [n77_uu_c15_7, n77_uu_c15_11, n77_uu_c15_13, n77_uu_c15_17, n77_uu_c15_19, n77_uu_c15_23,
   n77_uu_c15_29, n77_uu_c15_31, n77_uu_c15_37, n77_uu_c15_41, n77_uu_c15_43, n77_uu_c15_47,
   n77_uu_c15_53, n77_uu_c15_59, n77_uu_c15_61, n77_uu_c15_67, n77_uu_c15_71, n77_uu_c15_73,
   n77_uu_c15_79, n77_uu_c15_83, n77_uu_c15_89, n77_uu_c15_97, n77_uu_c15_101, n77_uu_c15_103,
   n77_uu_c15_107, n77_uu_c15_109, n77_uu_c15_113, n77_uu_c15_127, n77_uu_c15_131,
   n77_uu_c15_137, n77_uu_c15_139, n77_uu_c15_149, n77_uu_c15_151, n77_uu_c15_157,
   n77_uu_c15_163, n77_uu_c15_167, n77_uu_c15_173, n77_uu_c15_179, n77_uu_c15_181,
   n77_uu_c15_191, n77_uu_c15_193, n77_uu_c15_197, n77_uu_c15_199, n77_uu_c15_211,
   n77_uu_c15_223, n77_uu_c15_227, n77_uu_c15_229, n77_uu_c15_233, n77_uu_c15_239,
   n77_uu_c15_241, n77_uu_c15_251, n77_uu_c15_257, n77_uu_c15_263, n77_uu_c15_269,
   n77_uu_c15_271, n77_uu_c15_277, n77_uu_c15_281, n77_uu_c15_283, n77_uu_c15_293,
   n77_uu_c15_307, n77_uu_c15_311, n77_uu_c15_313, n77_uu_c15_317, n77_uu_c15_331,
   n77_uu_c15_337, n77_uu_c15_347, n77_uu_c15_349, n77_uu_c15_353, n77_uu_c15_359,
   n77_uu_c15_367, n77_uu_c15_373, n77_uu_c15_379, n77_uu_c15_383, n77_uu_c15_389,
   n77_uu_c15_397, n77_uu_c15_401, n77_uu_c15_409, n77_uu_c15_421, n77_uu_c15_431,
   n77_uu_c15_433, n77_uu_c15_439, n77_uu_c15_443, n77_uu_c15_449, n77_uu_c15_457,
   n77_uu_c15_461, n77_uu_c15_463, n77_uu_c15_467, n77_uu_c15_479, n77_uu_c15_487,
   n77_uu_c15_491, n77_uu_c15_499, n77_uu_c15_503, n77_uu_c15_509, n77_uu_c15_521,
   n77_uu_c15_523, n77_uu_c15_541, n77_uu_c15_547, n77_uu_c15_557, n77_uu_c15_563,
   n77_uu_c15_569, n77_uu_c15_571, n77_uu_c15_577, n77_uu_c15_587, n77_uu_c15_593,
   n77_uu_c15_599, n77_uu_c15_601, n77_uu_c15_607, n77_uu_c15_613, n77_uu_c15_617,
   n77_uu_c15_619, n77_uu_c15_631, n77_uu_c15_641, n77_uu_c15_643, n77_uu_c15_647,
   n77_uu_c15_653, n77_uu_c15_659, n77_uu_c15_661]

theorem n77_uu_T15_ok : n77_uu_AllOk n77_uu_T15 :=
  n77_uu_allOk_cons n77_uu_c15_7_ok <| n77_uu_allOk_cons n77_uu_c15_11_ok <| n77_uu_allOk_cons
    n77_uu_c15_13_ok <| n77_uu_allOk_cons n77_uu_c15_17_ok <| n77_uu_allOk_cons n77_uu_c15_19_ok
    <| n77_uu_allOk_cons n77_uu_c15_23_ok <| n77_uu_allOk_cons n77_uu_c15_29_ok <|
    n77_uu_allOk_cons n77_uu_c15_31_ok <| n77_uu_allOk_cons n77_uu_c15_37_ok <|
    n77_uu_allOk_cons n77_uu_c15_41_ok <| n77_uu_allOk_cons n77_uu_c15_43_ok <|
    n77_uu_allOk_cons n77_uu_c15_47_ok <| n77_uu_allOk_cons n77_uu_c15_53_ok <|
    n77_uu_allOk_cons n77_uu_c15_59_ok <| n77_uu_allOk_cons n77_uu_c15_61_ok <|
    n77_uu_allOk_cons n77_uu_c15_67_ok <| n77_uu_allOk_cons n77_uu_c15_71_ok <|
    n77_uu_allOk_cons n77_uu_c15_73_ok <| n77_uu_allOk_cons n77_uu_c15_79_ok <|
    n77_uu_allOk_cons n77_uu_c15_83_ok <| n77_uu_allOk_cons n77_uu_c15_89_ok <|
    n77_uu_allOk_cons n77_uu_c15_97_ok <| n77_uu_allOk_cons n77_uu_c15_101_ok <|
    n77_uu_allOk_cons n77_uu_c15_103_ok <| n77_uu_allOk_cons n77_uu_c15_107_ok <|
    n77_uu_allOk_cons n77_uu_c15_109_ok <| n77_uu_allOk_cons n77_uu_c15_113_ok <|
    n77_uu_allOk_cons n77_uu_c15_127_ok <| n77_uu_allOk_cons n77_uu_c15_131_ok <|
    n77_uu_allOk_cons n77_uu_c15_137_ok <| n77_uu_allOk_cons n77_uu_c15_139_ok <|
    n77_uu_allOk_cons n77_uu_c15_149_ok <| n77_uu_allOk_cons n77_uu_c15_151_ok <|
    n77_uu_allOk_cons n77_uu_c15_157_ok <| n77_uu_allOk_cons n77_uu_c15_163_ok <|
    n77_uu_allOk_cons n77_uu_c15_167_ok <| n77_uu_allOk_cons n77_uu_c15_173_ok <|
    n77_uu_allOk_cons n77_uu_c15_179_ok <| n77_uu_allOk_cons n77_uu_c15_181_ok <|
    n77_uu_allOk_cons n77_uu_c15_191_ok <| n77_uu_allOk_cons n77_uu_c15_193_ok <|
    n77_uu_allOk_cons n77_uu_c15_197_ok <| n77_uu_allOk_cons n77_uu_c15_199_ok <|
    n77_uu_allOk_cons n77_uu_c15_211_ok <| n77_uu_allOk_cons n77_uu_c15_223_ok <|
    n77_uu_allOk_cons n77_uu_c15_227_ok <| n77_uu_allOk_cons n77_uu_c15_229_ok <|
    n77_uu_allOk_cons n77_uu_c15_233_ok <| n77_uu_allOk_cons n77_uu_c15_239_ok <|
    n77_uu_allOk_cons n77_uu_c15_241_ok <| n77_uu_allOk_cons n77_uu_c15_251_ok <|
    n77_uu_allOk_cons n77_uu_c15_257_ok <| n77_uu_allOk_cons n77_uu_c15_263_ok <|
    n77_uu_allOk_cons n77_uu_c15_269_ok <| n77_uu_allOk_cons n77_uu_c15_271_ok <|
    n77_uu_allOk_cons n77_uu_c15_277_ok <| n77_uu_allOk_cons n77_uu_c15_281_ok <|
    n77_uu_allOk_cons n77_uu_c15_283_ok <| n77_uu_allOk_cons n77_uu_c15_293_ok <|
    n77_uu_allOk_cons n77_uu_c15_307_ok <| n77_uu_allOk_cons n77_uu_c15_311_ok <|
    n77_uu_allOk_cons n77_uu_c15_313_ok <| n77_uu_allOk_cons n77_uu_c15_317_ok <|
    n77_uu_allOk_cons n77_uu_c15_331_ok <| n77_uu_allOk_cons n77_uu_c15_337_ok <|
    n77_uu_allOk_cons n77_uu_c15_347_ok <| n77_uu_allOk_cons n77_uu_c15_349_ok <|
    n77_uu_allOk_cons n77_uu_c15_353_ok <| n77_uu_allOk_cons n77_uu_c15_359_ok <|
    n77_uu_allOk_cons n77_uu_c15_367_ok <| n77_uu_allOk_cons n77_uu_c15_373_ok <|
    n77_uu_allOk_cons n77_uu_c15_379_ok <| n77_uu_allOk_cons n77_uu_c15_383_ok <|
    n77_uu_allOk_cons n77_uu_c15_389_ok <| n77_uu_allOk_cons n77_uu_c15_397_ok <|
    n77_uu_allOk_cons n77_uu_c15_401_ok <| n77_uu_allOk_cons n77_uu_c15_409_ok <|
    n77_uu_allOk_cons n77_uu_c15_421_ok <| n77_uu_allOk_cons n77_uu_c15_431_ok <|
    n77_uu_allOk_cons n77_uu_c15_433_ok <| n77_uu_allOk_cons n77_uu_c15_439_ok <|
    n77_uu_allOk_cons n77_uu_c15_443_ok <| n77_uu_allOk_cons n77_uu_c15_449_ok <|
    n77_uu_allOk_cons n77_uu_c15_457_ok <| n77_uu_allOk_cons n77_uu_c15_461_ok <|
    n77_uu_allOk_cons n77_uu_c15_463_ok <| n77_uu_allOk_cons n77_uu_c15_467_ok <|
    n77_uu_allOk_cons n77_uu_c15_479_ok <| n77_uu_allOk_cons n77_uu_c15_487_ok <|
    n77_uu_allOk_cons n77_uu_c15_491_ok <| n77_uu_allOk_cons n77_uu_c15_499_ok <|
    n77_uu_allOk_cons n77_uu_c15_503_ok <| n77_uu_allOk_cons n77_uu_c15_509_ok <|
    n77_uu_allOk_cons n77_uu_c15_521_ok <| n77_uu_allOk_cons n77_uu_c15_523_ok <|
    n77_uu_allOk_cons n77_uu_c15_541_ok <| n77_uu_allOk_cons n77_uu_c15_547_ok <|
    n77_uu_allOk_cons n77_uu_c15_557_ok <| n77_uu_allOk_cons n77_uu_c15_563_ok <|
    n77_uu_allOk_cons n77_uu_c15_569_ok <| n77_uu_allOk_cons n77_uu_c15_571_ok <|
    n77_uu_allOk_cons n77_uu_c15_577_ok <| n77_uu_allOk_cons n77_uu_c15_587_ok <|
    n77_uu_allOk_cons n77_uu_c15_593_ok <| n77_uu_allOk_cons n77_uu_c15_599_ok <|
    n77_uu_allOk_cons n77_uu_c15_601_ok <| n77_uu_allOk_cons n77_uu_c15_607_ok <|
    n77_uu_allOk_cons n77_uu_c15_613_ok <| n77_uu_allOk_cons n77_uu_c15_617_ok <|
    n77_uu_allOk_cons n77_uu_c15_619_ok <| n77_uu_allOk_cons n77_uu_c15_631_ok <|
    n77_uu_allOk_cons n77_uu_c15_641_ok <| n77_uu_allOk_cons n77_uu_c15_643_ok <|
    n77_uu_allOk_cons n77_uu_c15_647_ok <| n77_uu_allOk_cons n77_uu_c15_653_ok <|
    n77_uu_allOk_cons n77_uu_c15_659_ok <| n77_uu_allOk_cons n77_uu_c15_661_ok <|
    n77_uu_allOk_nil

end MockTheta.N77

end
