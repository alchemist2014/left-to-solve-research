"""Independent checks for the equality cases and the cover-five proof. Python 3.10+."""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def clique(n):
    return set(combinations(range(n), 2))


def triangle(edges, base, vertex):
    return edges | {(endpoint, vertex) for endpoint in base}


def page(edges, base, vertex):
    return triangle(triangle(edges, base, vertex), base, vertex + 1) | {(vertex, vertex + 1)}


def constructions(n):
    """Generate the proposed extremizers, allowing repeated isomorphism classes."""
    if n <= 4:
        yield clique(n)
        return
    special = clique(5) - {(0, 1)}
    if n == 5:
        yield special
        return
    if n in (6, 7):
        for edge in special:
            larger = triangle(special, edge, 5)
            if n == 6:
                yield larger
            else:
                for second in larger:
                    yield triangle(larger, second, 6)
    book = {(0, 1)}
    for i in range(2, n - 1, 2):
        book = page(book, (0, 1), i)
    if n % 2 == 0:
        yield book
        return
    for edge in book:
        yield triangle(book, edge, n - 1)
    for split in range(5, n, 2):
        edges = clique(3)
        for i in range(3, n, 2):
            edges = page(edges, (0, 1) if i < split else (0, 2), i)
        yield edges
    if n == 9:
        second_clique = set(combinations((0, 5, 6, 7, 8), 2))
        for first in ((0, 1), (1, 2)):
            for second in ((0, 5), (5, 6)):
                yield (clique(5) - {first}) | (second_clique - {second})


def qualifies(edges, n):
    """Detect spanning cycles on each relevant induced set by path recursion."""
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    @cache
    def path(vertices, end, start):
        if vertices == 1 << end:
            return end == start
        if start == end:
            return False
        rest = vertices ^ (1 << end)
        return any(path(rest, v, start) for v in range(n) if adj[end] & rest & (1 << v))

    for vertices in range(1 << n):
        size = vertices.bit_count()
        if size < 4:
            continue
        members = [v for v in range(n) if vertices & (1 << v)]
        degrees = [(adj[v] & vertices).bit_count() for v in members]
        if min(degrees) < 2:
            continue
        # For a spanning cycle to be chordless, every induced degree must be two.
        if sum(degrees) < 4 * size and max(degrees) > 2:
            continue
        start = members[0]
        if any(path(vertices, v, start) for v in members if adj[start] & (1 << v)):
            return False
    return True


def check_equality(n):
    """Compare both sets of labeled graphs at the specified edge count by orbits."""
    target = 9 if n == 5 else (5 * n - 8) // 2
    bits = {(a, b): 1 << i for i, (a, b) in enumerate(sorted(clique(n)))}
    bits.update({(b, a): bit for (a, b), bit in list(bits.items())})

    def orbit(edges):
        return {sum(bits[perm[a], perm[b]] for a, b in edges)
                for perm in permutations(range(n))}

    expected = set()
    for edges in constructions(n):
        if sum(bits[e] for e in edges) not in expected:
            expected.update(orbit(edges))
    seen, actual = set(), set()
    classes = 0
    for edges in combinations(sorted(clique(n)), target):
        if sum(bits[e] for e in edges) in seen:
            continue
        labels = orbit(edges)
        seen.update(labels)
        if qualifies(edges, n):
            actual.update(labels)
            classes += 1
    if actual != expected:
        raise ArithmeticError((n, len(actual - expected), len(expected - actual)))
    print(f"n={n} target={target} examined={len(seen)} classes={classes} labeled={len(actual)}")


def check_cover(count):
    """A row misses a cover vertex 0 to 4, or misses none (sentinel 5)."""
    complete = 0
    alternating = 0
    for missed in combinations_with_replacement(range(6), count):
        if any(missed.count(i) >= 4 for i in range(5)):
            complete += 1  # Four rows are complete to the other four columns.
            continue
        orders = set(permutations(missed))
        possible = set()
        for perm in permutations(range(5)):
            pairs = tuple(zip(perm, perm[1:] + perm[:1]))[:count]
            if any(all(z not in pair for pair, z in zip(pairs, order)) for order in orders):
                possible.add(tuple(sorted((perm[0], perm[-1]))))
        # Five rows require a cycle. Four require a path between the chosen endpoints.
        if not possible:
            raise ArithmeticError(("missing alternating path or cycle", missed))
        if count == 4:
            forced = {i for i in range(5) if missed.count(i) == 3}
            required = {edge for edge in clique(5) if forced.issubset(edge)}
            if len(forced) > 1 or not required <= possible:
                raise ArithmeticError(("missing path for cover edge", missed, required - possible))
        alternating += 1
    print(f"cover=5 outside={count} K4,4={complete} alternating={alternating}")


if __name__ == "__main__":
    for order in range(2, 8):
        check_equality(order)
    for order in range(8, 14):
        instances = list(constructions(order))
        if not instances or any(len(g) != (5 * order - 8) // 2 or not qualifies(g, order)
                                for g in instances):
            raise ArithmeticError(("failed construction", order))
        print(f"n={order} verified construction instances={len(instances)}")
    for outside in (4, 5):
        check_cover(outside)
