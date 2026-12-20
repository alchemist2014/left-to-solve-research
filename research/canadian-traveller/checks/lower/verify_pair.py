"""Full simultaneous-observation solution of the ten-vertex witness."""
from fractions import Fraction
import json

if __package__:
    from .verify_physical import solve
else:
    from verify_physical import solve


def network(short):
    edges = {}
    for vertex, length in zip("abcde", (55, 56, 72, 55, 55), strict=True):
        edges[vertex] = "s", vertex, length * 100000
    for name, ends in zip("ABCDEUXY", ["au", "bu", "cx", "dy", "ey", "ux", "xt", "yt"],
                          strict=True):
        edges[name] = ends[0], ends[1], short
    worlds = {frozenset(w): p for w,p in [
        ("AY",111), ("UC",7), ("UY",16), ("XD",4063), ("XE",4063), ("DE",4063)
    ]}
    return "s", "t", edges, worlds


def certificate():
    result = {}
    for ell, name in enumerate(("free","unit")):
        travel, optimum, count = solve(*network(ell), failures=2)
        assert travel >= 203468400000
        assert optimum == 67814800000 + ell*28820
        assert 100000*travel > 300035*optimum
        if not ell:
            assert travel == 203468400000
        result[name] = {"travel": travel, "optimum": optimum, "cached": count,
                        "quotient": str(Fraction(travel, optimum))}
    return result


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2, sort_keys=True))
