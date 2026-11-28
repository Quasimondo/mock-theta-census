"""Addendum v36: the matrix identity  D1 S D S D1 = e^(-pi i/4) S,  exactly, in the cyclotomic field of w = e^(2 pi i/240).
   S = (2/sqrt 5) [[s2, s1], [s1, -s2]],  s_j = sin(j pi/5) = (w^(24j) - w^(-24j))/(2i),  i = w^60,  sqrt 5 = z - z^2 - z^3 + z^4 with z = w^48,
   D = diag(w^-44, w^4),  D1 = diag(w, w^49),  e^(-pi i/4) = w^-30.
   Cleared of denominators the identity reads   -sqrt5 * i * D1 M D M D1 = 5 e^(-pi i/4) M,   M = 2i [[s2, s1], [s1, -s2]].
   Every entry is reduced modulo the 240th cyclotomic polynomial."""
from sympy import symbols, Poly, cyclotomic_poly, rem, expand
w = symbols("w")
W = lambda k: w**(k % 240)
C = Poly(cyclotomic_poly(240, w), w)
sq5 = W(48) - W(96) - W(144) + W(192)
M = [[W(48) - W(-48), W(24) - W(-24)], [W(24) - W(-24), -(W(48) - W(-48))]]
D = [W(-44), W(4)]; D1 = [W(1), W(49)]
def mul(A, B): return [[expand(sum(A[i][k]*B[k][j] for k in range(2))) for j in range(2)] for i in range(2)]
MDM = mul([[M[i][j]*D[j] for j in range(2)] for i in range(2)], M)
ok = True
for i in range(2):
    for j in range(2):
        lhs = -sq5*W(60)*D1[i]*MDM[i][j]*D1[j]; rhs = 5*W(-30)*M[i][j]
        r = rem(Poly(expand(lhs - rhs), w), C)
        ok = ok and r.is_zero
        print(f"entry ({i + 1},{j + 1}): remainder modulo the cyclotomic polynomial = {r.as_expr()}")
# sanity of the encoding: (sqrt 5)^2 = 5
print("(sqrt 5)^2 - 5:", rem(Poly(expand(sq5**2 - 5), w), C).as_expr())
print("identity holds exactly:", ok)
