# v35 §5: coefficients of U(z; r) at z = 1/r, -1/r, 1, -1 (powers of r), exact integer power series, against the lists of the addendum
N = 41
def mul(A, B): return [sum(A[i]*B[k-i] for i in range(k+1)) for k in range(N)]
def ser(sign, shift):           # sum_n sign^n r^{n^2 + shift*n} (-r; r^2)_n
    tot = [0]*N; pr = [1] + [0]*(N-1); n = 0
    while n*n + shift*n < N:
        e = n*n + shift*n
        for k in range(N - e): tot[k + e] += sign**n*pr[k]
        f = [0]*N; f[0] = 1
        if 2*n + 1 < N: f[2*n + 1] = 1          # factor (1 + r^{2n+1})
        pr = mul(pr, f); n += 1
    return tot
lists = {'z = 1/r': (1, 0, "1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3"),
         'z = -1/r': (-1, 0, "1, -1, -1, 0, 1, 1, 0, 1, 1, -1, -1, 0, -1, -1, -1, -1, 1, 0, -1, 1, 1, 1, 1, 1, 2, 0, 0, 1, 0, 0, -1, 0, 0, -2, -2, -2, 0, -1, -2, 0, -1"),
         'z = 1': (1, 1, "1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 2, 2, 0, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2"),
         'z = -1': (-1, 1, "1, 0, -1, -1, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1, 0, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 1, 0, 0, 1, 0, -1, 0, 0, -1, -2, -2, -2")}
for k, (sg, sh, s) in lists.items():
    mine = ser(sg, sh); theirs = [int(v) for v in s.split(',')]
    print(f'  {k}: 41 coefficients agree: {mine == theirs}')
