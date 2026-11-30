"""Compare period-color 2-SAT and a 3-SAT reduction with direct route choices."""
from itertools import product
from functools import reduce
from operator import or_


def outage_unions(stages):
    return {reduce(or_, choices, 0) for choices in product(*stages)}


def direct(left, right):
    first, second = outage_unions(left), outage_unions(right)
    return any(not (a & b) for a in first for b in second)


def binary_feasible(left, right, periods):
    variable_count = len(left) + len(right) + periods
    reach = [1 << i for i in range(2 * variable_count)]

    def clause(a, b):
        reach[a ^ 1] |= 1 << b
        reach[b ^ 1] |= 1 << a

    for stage, choices in enumerate(left + right):
        assert len(choices) == 2
        for option, outages in enumerate(choices):
            selected = 2*stage + option
            for t in range(periods):
                if outages & (1 << t):
                    color = 2*(len(left)+len(right)+t) + int(stage < len(left))
                    clause(selected ^ 1, color)
    # Compute transitive reachability independently of the production SCC algorithm.
    for k in range(2*variable_count):
        for i in range(2*variable_count):
            if reach[i] & (1 << k):
                reach[i] |= reach[k]
    return all(not (reach[i] & (1 << (i+1)) and reach[i+1] & (1 << i))
               for i in range(0, 2*variable_count, 2))


def check_binary():
    total = 0
    for m, n, periods in [(2, 2, 1), (2, 1, 2), (1, 2, 2), (1, 1, 3)]:
        for outages in product(range(1 << periods), repeat=2*(m+n)):
            stages = list(zip(outages[::2], outages[1::2]))
            left, right = stages[:m], stages[m:]
            assert binary_feasible(left, right, periods) == direct(left, right)
            total += 1
    return total


def check_ternary():
    clauses = list(product((0, 1), repeat=3))
    for subset in range(1 << len(clauses)):
        formula = [c for i, c in enumerate(clauses) if subset & (1 << i)]
        true = any(all(any(x == sign for x, sign in zip(assignment, clause))
                       for clause in formula) for assignment in product((0, 1), repeat=3))
        # A variable choice disables the period of its false literal.
        left = [(1 << (2*i+1), 1 << (2*i)) for i in range(3)]
        right = [tuple(1 << (2*i+sign) for i, sign in enumerate(clause)) for clause in formula]
        assert direct(left, right) == true
    return 1 << len(clauses)


if __name__ == '__main__':
    print(f'{check_binary()} binary calendars and {check_ternary()} clause families agree.')
