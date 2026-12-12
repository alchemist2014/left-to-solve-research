"""Verify the coset product and phase distribution using integer polynomials."""

from collections import Counter
import json
from math import gcd


def divide_monic(dividend, divisor):
    """Return quotient and remainder, with coefficients in ascending degree."""
    if divisor[-1] != 1:
        raise ValueError("long division requires a monic divisor")
    remainder = dividend.copy()
    quotient = [0] * max(0, len(dividend) - len(divisor) + 1)
    for shift in reversed(range(len(quotient))):
        leading = remainder[shift + len(divisor) - 1]
        quotient[shift] = leading
        for degree, coefficient in enumerate(divisor):
            remainder[shift + degree] -= leading * coefficient
    return quotient, remainder[: len(divisor) - 1]


def cyclotomic_polynomials(limit):
    """Construct Phi_n from X^n - 1 = product_{d|n} Phi_d."""
    polynomials = {}
    for n in range(1, limit + 1):
        polynomial = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                polynomial, remainder = divide_monic(polynomial, polynomials[d])
                if any(remainder):
                    raise ArithmeticError(f"cyclotomic division failed at n={n}, d={d}")
        polynomials[n] = polynomial
    return polynomials


def binomial_product(exponents, modulus):
    """Multiply (1 + X^e) modulo X^modulus - 1 by cyclic shifts."""
    coefficients = [1] + [0] * (modulus - 1)
    for exponent in exponents:
        coefficients = [
            value + coefficients[(degree - exponent) % modulus]
            for degree, value in enumerate(coefficients)
        ]
    return coefficients


def check_modulus(modulus, cyclotomic):
    products = 0
    distributions = 0
    for q in range(1, modulus + 1):
        if modulus % q:
            continue
        coset_count = modulus // q
        for a in range(modulus):
            e = gcd(a, q)
            phase_step = a * (q // e)
            phase_counts = Counter((b * phase_step) % modulus for b in range(coset_count))
            step = gcd(modulus, phase_step)
            image_order = modulus // step
            expected = {exp: coset_count // image_order for exp in range(0, modulus, step)}
            if image_order % 2 == 0 or coset_count % image_order or phase_counts != expected:
                raise ArithmeticError(f"phase distribution failed at M={modulus}, q={q}, a={a}")
            distributions += 1

            for b in range(coset_count):
                left = binomial_product((a * (b + j * coset_count) for j in range(q)), modulus)
                right = binomial_product([b * phase_step] * e, modulus)
                difference = [x - y for x, y in zip(left, right)]
                _, remainder = divide_monic(difference, cyclotomic)
                if any(remainder):
                    raise ArithmeticError(f"coset product failed at M={modulus}, q={q}, a={a}, b={b}")
                products += 1
    return {"modulus": modulus, "coset_products": products, "phase_distributions": distributions}


def main():
    polynomials = cyclotomic_polynomials(39)
    rows = [check_modulus(m, polynomials[m]) for m in range(3, 40, 2)]
    print(json.dumps({
        "odd_moduli": len(rows),
        "coset_products": sum(row["coset_products"] for row in rows),
        "phase_distributions": sum(row["phase_distributions"] for row in rows),
        "by_modulus": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
