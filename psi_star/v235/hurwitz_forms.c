/* Hurwitz class number H(D) for odd D > 3, D = 3 mod 4, not 3 times a square:
   the number of reduced forms (a, b, c), b^2 - 4ac = -D, |b| <= a <= c, b >= 0 if |b| = a or a = c.
   Reads D from stdin (one per line), prints H(D). Claude Opus, 18 Dec 2026, for check_v235.py. */
#include <stdio.h>
#include <math.h>
int main(void) {
    long long D;
    while (scanf("%lld", &D) == 1) {
        long long cnt = 0, amax = (long long)sqrt((double)D / 3.0) + 1;
        for (long long a = 1; a <= amax; a++)
            for (long long b = -a + 1; b <= a; b++) {
                if (((b % 2) + 2) % 2 != 1) continue;          /* b = D mod 2 = 1 */
                long long num = b * b + D;
                if (num % (4 * a)) continue;
                long long c = num / (4 * a);
                if (c < a) continue;
                if (b < 0 && a == c) continue;
                cnt++;
            }
        printf("%lld\n", cnt);
    }
    return 0;
}
