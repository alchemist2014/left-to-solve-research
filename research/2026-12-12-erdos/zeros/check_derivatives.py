"""Finite numerical diagnostics for DERIVATIVES.md. Python 3 plus NumPy.

We rotate out the linear phase in g_n and use y = B z. The argument
principle is sampled twice, independently of the local theta approximation.
This is a floating-point check of truncated series, not a certificate.
"""
import math
import numpy as np

ALPHA = math.sqrt(2)


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def model(m, n):
    """Q_m and the log-radius correction from the model zero."""
    j = np.arange(-m, m + 2, dtype=float)
    summands = np.exp(-j*(j-1)/(2*m) + 1j*np.pi*(ALPHA*j*(j-1) + j))
    deriv = np.sum(summands * j)
    check(abs(deriv) > 1e-6, "small truncated theta derivative")
    q = np.sum(summands * j**3) / (m * deriv)
    lam = 0.5 * math.log1p(m/n)
    return 0.5 - m*lam - q/6


def polar_terms(m, n, direction, offset):
    """Terms at m exp(i direction + offset/m), scaled by a positive constant."""
    k = np.arange(4*m+65, dtype=float)
    logs = np.zeros_like(k)
    logs[1:] = np.cumsum(np.log(m/k[1:]) + 0.5*np.log1p(k[1:]/n))
    logs += k*(offset.real/m)
    check(logs[-1] - logs.max() < -70, "short tail")
    phases = np.pi * ALPHA * k**2 + k*(direction + offset.imag/m)
    return k, np.exp(logs - logs.max() + 1j*phases)


def count_circle(m, n, correction):
    """Direct winding of the Taylor polynomial on the predicted separator."""
    _, terms = polar_terms(m, n, 0, correction.real)
    for size in (8192, 16384):
        check(size >= len(terms), "FFT input would be cropped")
        values = np.fft.ifft(terms, size) * size
        check(np.min(np.abs(values)) > 1e-8, "near zero on contour")
        steps = np.angle(np.roll(values, -1) * np.conj(values))
        check(np.max(np.abs(steps)) < np.pi/2, "coarse contour")
        check(abs(steps.sum()/(2*np.pi)-m) < 1e-6, f"winding at n={n}, m={m}")


def locate_zero(m, n, correction):
    """Newton in the log coordinate, starting at the uncorrected site."""
    angle = math.remainder(np.pi - 2*np.pi*ALPHA*(m+0.5), 2*np.pi)
    offset = complex(m*math.log1p(0.5/m))
    for _ in range(12):
        k, terms = polar_terms(m, n, angle, offset)
        value = terms.sum()
        # Divide by the mth monomial before Newton. The common scale cancels.
        derivative = np.sum(terms * ((k-m)/m))
        check(abs(derivative) > 1e-8, "small Newton denominator")
        if abs(value) <= 1e-10 * np.sum(np.abs(terms)):
            break
        offset -= value/derivative
    else:
        raise ArithmeticError("Newton failed")
    error = abs(offset - (0.5 + correction))
    check(error < 0.25, f"large position error at n={n}, m={m}")
    return m*math.exp(offset.real/m), error, angle+offset.imag/m


def main():
    for b in (32, 64, 128, 256):
        n = b*b
        radii, errors = [], []
        for m in range(16, 2*b+1):
            correction = model(m, n)
            count_circle(m, n, correction)
            radius, error, _ = locate_zero(m, n, correction)
            radii.append(radius)
            errors.append(error)
        steps = np.diff(radii)
        check(steps.min() > 0, "unordered radii")
        print(f"n={n}, m=16..{2*b}, {len(radii)} circles and roots, "
              f"min radial gap {steps.min():.4f}, max log-coordinate error {max(errors):.4f}")


if __name__ == "__main__":
    main()
