"""Finite abstract checks of the recurring-triple and consecutive-index tests."""
import itertools
import json


def rows(palette_size):
    transitions = [(last, now) for last in range(palette_size)
                   for now in range(palette_size) if now != last]
    # Each transition can occur with the single power absent, present, both, or neither.
    # At four colors use the already proved restriction that unary marks disappear.
    options = (0, 1) if palette_size == 4 else (0, 1, 2, 3)
    examined = connected = survivors = 0
    for status in itertools.product(options, repeat=len(transitions)):
        examined += 1
        signatures = [[] for _ in range(palette_size)]
        outgoing = [set() for _ in range(palette_size)]
        for (last, now), mask in zip(transitions, status):
            if mask:
                outgoing[last].add(now)
            for power in (0, 1):
                if mask & (1 << power):
                    signatures[now].append((last, power))
        reached = {0}
        for _ in outgoing:
            reached |= set().union(*(outgoing[v] for v in reached))
        if (len(reached) != palette_size or any(not vals for vals in signatures)
                or any(not vals for vals in outgoing)):
            continue
        connected += 1
        def valid():
            for c, cc in enumerate(signatures):
                for d, dd in enumerate(signatures):
                    if c == d:
                        continue
                    for (i, u), (j, v) in itertools.combinations_with_replacement(cc, 2):
                        for t, _ in dd:
                            r = u + v + (i != d) + (j != d) + (t != c)
                            if r not in (0, 2, 3):
                                return False
            return True
        survivors += valid()
    if palette_size >= 3:
        assert survivors == 0
    return dict(palette=palette_size, masks=examined, transitively_reached=connected,
                surviving_masks=survivors)


def return_rule():
    tested = retained = 0
    for n in range(1, 9):
        for word in itertools.product(range(4), repeat=n):
            tested += 1
            if all(v in (word[(i+2) % n], word[(i+3) % n]) for i, v in enumerate(word)):
                assert len(set(word)) <= 3
                retained += 1
    return dict(cyclic_words=tested, obeying_return_rule=retained)


print(json.dumps(dict(mixed_rows=[rows(k) for k in (2, 3, 4)],
                      bounded_returns=return_rule()), indent=2))
