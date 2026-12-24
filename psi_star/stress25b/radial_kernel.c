/* 25b: the q-series of p1_radial.py summed at one point Q, with every product carried in log scale
   (the products (Q)_n h_n etc. become astronomically small and then large again near roots of unity;
   in plain double precision they underflow to 0 and the "second copy" of the sum is lost).
   out[0..1]  = sum_n (Q)_n Q^{n+1} h_n                 (re, im)
   out[2..3]  = sum_{n>=1} (Q)_{n-1} Q^n h_n
   out[4..7]  = sum_n (Q)_n Q^{n+1} H_n(x_k), k = 0, 1
   out[8..11] = sum_{n>=1} (Q)_{n-1} Q^n H_n(x_k)
   out[12..13] = sum_n Q^{2n+2} (Q^4;Q^4)_n
   out[14..15] = sum_n Q^{n+1} (-Q;-Q)_n
   y_n = (Q)_n h_n: y_{n+1} = (1 - Q^{n+1})(2 y_n - (1 - Q^n)^2 y_{n-1}); Y likewise with (1 + x), x. */
#include <complex.h>
#include <math.h>
typedef double complex cd;
static void rescale(cd *a, cd *b, double *L) {
  double s = fmax(cabs(*a), cabs(*b));
  if (s > 1e100 || (s < 1e-100 && s > 0)) { *a /= s; *b /= s; *L += log(s); }
}
void radial(double qr, double qi, const double *xr, const double *xi, long nmax, double *out) {
  cd Q = qr + I * qi, lQ = clog(Q);
  cd x[2] = {xr[0] + I * xi[0], xr[1] + I * xi[1]};
  cd sP1 = 0, sP3 = 0, sG1[2] = {0, 0}, sG3[2] = {0, 0}, sV0 = 0, sV1 = 0;
  cd yp = 0, yc = 1; double Ly = 0;
  cd Yp[2] = {0, 0}, Yc[2] = {1, 1}; double LY[2] = {0, 0};
  cd p4 = 1; double L4 = 0; cd pm = 1; double Lm = 0;
  cd lQ4 = 4 * lQ, lmQ = clog(-Q);
  for (long n = 0; n <= nmax; n++) {
    cd Qn = cexp(n * lQ), Qn1 = Qn * Q;
    cd e1 = cexp((n + 1) * lQ + Ly);
    sP1 += yc * e1;
    for (int k = 0; k < 2; k++) sG1[k] += Yc[k] * cexp((n + 1) * lQ + LY[k]);
    if (n >= 1) {
      sP3 += yc * cexp(n * lQ + Ly) / (1 - Qn);
      for (int k = 0; k < 2; k++) sG3[k] += Yc[k] * cexp(n * lQ + LY[k]) / (1 - Qn);
    }
    sV0 += p4 * cexp((2 * n + 2) * lQ + L4);
    sV1 += pm * cexp((n + 1) * lQ + Lm);
    /* advance */
    cd f = 1 - Qn1;
    if (n == 0) {
      yp = yc; yc = f * 2 * yc;
      for (int k = 0; k < 2; k++) { Yp[k] = Yc[k]; Yc[k] = f * (1 + x[k]) * Yc[k]; }
    } else {
      cd g = (1 - Qn) * (1 - Qn), t;
      t = f * (2 * yc - g * yp); yp = yc; yc = t;
      for (int k = 0; k < 2; k++) { t = f * ((1 + x[k]) * Yc[k] - x[k] * g * Yp[k]); Yp[k] = Yc[k]; Yc[k] = t; }
    }
    rescale(&yp, &yc, &Ly);
    for (int k = 0; k < 2; k++) {
      /* both members of a pair share one scale */
      rescale(&Yp[k], &Yc[k], &LY[k]);
    }
    p4 *= (1 - cexp((n + 1) * lQ4)); { cd z = 0; rescale(&p4, &z, &L4); }
    pm *= (1 - cexp((n + 1) * lmQ)); { cd z = 0; rescale(&pm, &z, &Lm); }
  }
  out[0] = creal(sP1); out[1] = cimag(sP1); out[2] = creal(sP3); out[3] = cimag(sP3);
  for (int k = 0; k < 2; k++) { out[4 + 2 * k] = creal(sG1[k]); out[5 + 2 * k] = cimag(sG1[k]);
                                out[8 + 2 * k] = creal(sG3[k]); out[9 + 2 * k] = cimag(sG3[k]); }
  out[12] = creal(sV0); out[13] = cimag(sV0); out[14] = creal(sV1); out[15] = cimag(sV1);
}
