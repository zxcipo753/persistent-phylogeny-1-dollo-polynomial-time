"""Small checks for the shared loss budgets in Appendix A (Python 3.9+).

The enumeration uses the original unconstrained completion routine.
This is neither a general SAT solver nor a verification of NP-hardness.
"""
from itertools import combinations, combinations_with_replacement, product
from verify_1dollo_polytime import completions


def size(mask):
    return bin(mask).count('1')


def pairs(n):
    return tuple(combinations(range(n), 2))


def low_budget():
    # Evaluate the 2-CNF by truth table. Infer single and pair feasibility
    # by enumerating the allowed completions, without laminar closure.
    instances = 0
    edges = pairs(4)
    for cols in combinations_with_replacement((3, 5, 6, 9, 10, 12, 7, 11, 13, 14), 4):
        sizes = {tuple(map(size, loss)) for loss in completions(4, cols)}
        for mask in range(64):
            graph = [edge for k, edge in enumerate(edges) if mask >> k & 1]
            vertices = {i for edge in graph for i in edge}
            base = [v for v in sizes if all(v[i] <= 1 for i in vertices)]
            direct = any(all(v[i]+v[j] <= 1 for i, j in graph) for v in sizes)
            possible = {q for r in (1, 2) for q in combinations(range(4), r)
                        if any(all(v[i] == 0 for i in q) for v in base)}
            sat = bool(base) and any(
                all(z[i] or z[j] for i, j in graph) and
                all(q in possible for r in (1, 2)
                    for q in combinations([i for i in range(4) if z[i]], r))
                for z in product((0, 1), repeat=4))
            if sat != direct:
                raise AssertionError((cols, graph, base, direct, sat))
            instances += 1
    print('unit budget:', instances)


def blocks():
    arms = (3, 5, 9)
    loss = {(12, 8, 4), (8, 10, 2), (4, 2, 6)}
    for degree in range(1, 5):
        if set(completions(4, arms*degree)) != {x*degree for x in loss}:
            raise AssertionError(('copies', degree))
    two = arms + tuple(s << 4 for s in arms)
    expected = {x+tuple(b << 4 for b in y) for x in loss for y in loss}
    if set(completions(8, two)) != expected:
        raise AssertionError('two blocks')
    for b in range(2, 9):
        left = (1 << (b-1))-1
        right, center = left << (b-1), 1 << (2*b-2)
        sizes = {tuple(map(size, x)) for x in
                 completions(2*b-1, (left | center, right | center))}
        allowed = {(p, q) for p, q in product((1, 2), repeat=2)
                   if any(p+x <= b and q+y <= b for x, y in sizes)}
        if allowed != {(1, 1), (1, 2), (2, 1)}:
            raise AssertionError((b, sizes, allowed))
        for x, y in product(loss, repeat=2):
            ok = all((size(a), size(c)) in allowed for a, c in zip(x, y))
            if ok != (x != y):
                raise AssertionError((b, x, y))
    print('copies: 1 to 4, two-block witnesses:', len(expected), 'budgets: 2 to 8')


if __name__ == '__main__':
    low_budget()
    blocks()
    print('PASS')
