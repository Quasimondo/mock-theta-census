/* 12*H(N) for 0 < N <= NMAX by counting all positive definite forms (a,b,c), b^2-4ac = -N, in the reduced
   region |b| <= a <= c (b >= 0 when |b| = a or a = c), with weight 1/2 for forms equivalent to a(x^2+y^2) and 1/3
   for a(x^2+xy+y^2). Claude Opus, check of v244. Output: N 12H(N), one line per N. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    long NMAX = atol(argv[1]);
    long *h12 = calloc(NMAX + 1, sizeof(long));
    for (long a = 1; 3 * a * a <= NMAX; a++)
        for (long b = -a + 1; b <= a; b++) {
            for (long c = a; ; c++) {
                long N = 4 * a * c - b * b;
                if (N > NMAX) break;
                if (N <= 0) continue;
                if (c == a && b < 0) continue;
                long w = 12;
                if (b == 0 && a == c) w = 6;          /* a(x^2 + y^2) */
                if (b == a && a == c) w = 4;          /* a(x^2 + xy + y^2) */
                h12[N] += w;
            }
        }
    for (long N = 1; N <= NMAX; N++) if (N % 4 == 0 || N % 4 == 3) printf("%ld %ld\n", N, h12[N]);
    return 0;
}
