"""Choosing the line for I(u) (own code, round 23a). The poles of 1/Phi_b are at -c_b - i m b - i n/b (m, n >= 0),
c_b = i(b + 1/b)/2. A line y0 + e^{-i theta} R gives the same integral as the line through 0 iff no pole lies between
the two parallel lines. valid() checks this for m, n < 80; best_line() takes, among y0 = k s/8 (k = 0..8, s the saddle),
the valid one with the least cancellation."""
import numpy as np


def poles(b, N=80):
    m, n = np.meshgrid(np.arange(N), np.arange(N))
    cb = 1j * (b + 1 / b) / 2
    return (-cb - 1j * m * b - 1j * n / b).ravel()


def valid(y0, theta, b):
    P = poles(b)
    rot = np.exp(1j * theta)
    s0 = np.imag(rot * P)            # side of the line through 0
    s1 = np.imag(rot * (P - y0))     # side of the line through y0
    return not np.any(np.sign(s0) != np.sign(s1))
