"""Finite cross-checks of algorithms in the Lean sources using Python bit masks.

Run from any directory with Python 3.9 or newer. Only the standard library and
the supplied reference implementations are used. No Lean toolchain is invoked.
"""
from collections import namedtuple
from functools import reduce, lru_cache
from itertools import permutations
from operator import or_
from pathlib import Path
from random import Random
import itertools
import sys

if not __debug__:
    raise RuntimeError("These checks require Python assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "_refs"))
from verify_1dollo_polytime import completions, general, tower
from verify_hereditary import crossing, recognize
from verify_structures import check_buckets, check_hierarchy, check_colour_writer, check_projection


# Greedy full-gain retirement and support-indexed bit deletion.
def retirement_closure(cols, F, H, L):
    live = sorted(F)
    events = list(H)
    for _ in range(len(cols)+1):
        hit = next(((d, i) for d in events for i in live if crossing(d, cols[i])), None)
        if hit is None:
            return not any(crossing(a, b) for a, b in itertools.combinations(events, 2))
        d, i = hit
        loss = d & ~cols[i]
        if not L(i, loss):
            return False
        events[:0] = [d | cols[i], loss]
        live.remove(i)
    raise AssertionError("retirement did not terminate")


def closure(cols, F, H, L):
    answer = dense_closure(cols, F, H, L)
    if len(H) == 2:
        assert answer == retirement_closure(cols, F, H, L), (cols, F, H)
    return answer


def dense_closure(cols, F, H, L):
    H = set(H) - {0}
    while True:
        if any((crossing(x, y) for (x, y) in itertools.combinations(H, 2))):
            return False
        add = set()
        for x in H:
            for i in F:
                if crossing(x, cols[i]):
                    b = x & ~cols[i]
                    if not L(i, b):
                        return False
                    add.update((b, x | cols[i]))
        if add <= H:
            return True
        H.update(add)

def greedy(cols, L):
    F = set(range(len(cols)))
    count = 0
    while F:
        for i in sorted(F):
            count += 1
            x = cols[i]
            if not x:
                break
            while True:
                w = x
                for j in sorted(F):
                    if cols[j] & w:
                        x |= cols[j]
                if x == w:
                    break
            b = w & ~cols[i]
            if L(i, b) and closure(cols, F - {i}, [w, b], L):
                break
        else:
            return (False, count)
        F.remove(i)
    return (True, count)

def sat(m, clauses):
    V = list(itertools.product(range(m), (False, True)))
    t = {(a, b): all((i != a[0] or j != b[0] or p == a[1] or (q == b[1]) for (i, j, p, q) in clauses)) for a in V for b in V}
    for i in range(m):

        def fits(v, a):
            return t[v, v] and (a[0] == i or (t[v, a] and t[a, v]))
        t = {(a, b): (i in (a[0], b[0]) or t[a, b]) and (fits((i, True), a) or fits((i, False), b)) for a in V for b in V}
    return all((t[(i, False), (j, False)] for i in range(m) for j in range(m)))


def check_budgets():
    cnt = 0
    for cols in itertools.combinations_with_replacement((3, 5, 6, 9, 10, 12, 7, 11, 13, 14), 4):
        sizes = {tuple((bin(x).count('1') for x in B)) for B in completions(4, cols)}
        for mask in range(64):
            graph = [p for (j, p) in enumerate(itertools.combinations(range(4), 2)) if mask >> j & 1]
            live = set(itertools.chain(*graph))
            for b in (0, 1):
                L = lambda i, x: i not in live or bin(x).count('1') <= b
                (ok, price) = greedy(cols, L)
                assert price <= 16
                if b and ok:
                    clauses = [(i, j, True, True) for (i, j) in graph]
                    clauses += [(i, j, False, False) for (i, j) in itertools.product(range(4), repeat=2) if not closure(cols, range(4), [cols[i], cols[j]], L)]
                    ok = sat(4, clauses)
                direct = any((all((v[i] + v[j] <= b for (i, j) in graph)) for v in sizes))
                assert ok == direct, (cols, graph, b, ok, direct)
                cnt += 1
    print('Greedy caps, closure and dense elimination:', cnt, 'PASS')


def probe(n, cols, Q, rules):
    m = len(cols)
    mask = {s: (1 << n) - 1 for s in cols}

    def trial():
        F = set(range(m))
        L = lambda i, d: rules(i, d) and (not d & ~mask[cols[i]])
        (ok, c) = greedy(cols, L)
        assert c <= m * m
        return ok and closure(cols, F, Q, L)
    if not trial():
        return None
    for s in cols:
        for r in range(n):
            old = mask[s]
            mask[s] &= ~(1 << r)
            if not trial():
                mask[s] = old
    B = tuple((mask[s] for s in cols))
    assert all((rules(i, d) and (not cols[i] & d) for (i, d) in enumerate(B)))
    sets = list(B) + [x | y for (x, y) in zip(cols, B)] + list(Q)
    assert not any((crossing(x, y) for (x, y) in itertools.combinations(sets, 2)))
    return B


def direct(oracle_rows, cols, requirements, allowed):
    """Independent translation of Direct.program, including charged failures."""
    asked = []

    def ask(i, b):
        assert not b & cols[i]
        asked.append((i, b))
        return allowed(i, b)

    def dense_plan(F, Q):
        H = set(Q) - {0}
        while True:
            if any(crossing(x, y) for x, y in itertools.combinations(H, 2)):
                return (), None
            forced = [(x, i) for x in H for i in F if crossing(x, cols[i])]
            U = H | {y for x, i in forced for y in (x | cols[i], x & ~cols[i])}
            if U == H:
                break
            H = U
        bits = {}
        for x, i in forced:
            b = x & ~cols[i]
            assert bits.setdefault(i, b) == b
        return tuple(i for i in F if i not in bits), sorted(bits.items())

    def plan(F, Q):
        n, m = oracle_rows, len(cols)
        live = set(F)
        stack = list(Q)
        done, log = [], []
        work = 2
        peak = 0
        for _ in range(len(Q)+2*m+1):
            peak = max(peak, len(stack)+len(done)+len(log))
            if not stack:
                output = tuple(i for i in F if i in live), log
                break
            d = stack.pop(0)
            work += 19+5*n+len(done)*(27+39*n)
            if any(crossing(d, x) for x in done):
                output = (), None
                break
            if d and d not in done:
                done.insert(0, d)
                assert len(done) <= 2*n-1
                work += 2
                for i in reversed(range(m)):
                    work += 20+23*n
                    if i in live and crossing(d, cols[i]):
                        live.remove(i)
                        stack[:0] = [d | cols[i], d & ~cols[i]]
                        log.insert(0, (i, d & ~cols[i]))
                        work += 17+15*n
            assert len(log)+len(live) == len(F)
        else:
            raise AssertionError("queue made no progress")
        assert peak <= len(Q)+3*m
        if len(Q) <= m:
            assert work <= 920*n*m*min(n,m)
        old = dense_plan(F, Q)
        assert (output[0], None if output[1] is None else sorted(output[1])) == old
        return output

    def try_plan(F, seeds):
        plans = [plan(F, Q) for Q in seeds]
        for live, bits in sorted(plans, key=lambda z: -len(z[0])):
            if bits is not None and all(ask(i, b) for i, b in bits):
                return step(live)
        return False

    def step(F):
        if not F:
            return True

        def first(x):
            return next((j for j in F if crossing(x, cols[j])), None)

        def one(i, W):
            Q = () if ask(i, W & ~cols[i]) else (cols[i],)
            return try_plan(tuple(j for j in F if i != j), [Q])

        for i in F:
            if first(cols[i]) is None:
                return step(tuple(j for j in F if i != j))
        i = F[0]
        W = R = cols[i]
        while (j := first(W)) is not None:
            W |= cols[j]
        if first(W & ~R) is None:
            return one(i, W)
        while True:
            j = first(W & ~R)
            T = cols[j]
            assert T & R and T & ~R and not T & ~W
            if first(W & ~T) is None:
                return one(j, W)
            U = R | T
            if first(W & ~U) is None:
                assert first(U) is not None
                return try_plan(F, [(W & ~R,), (W & ~T,), (U,)])
            R = U

    result = try_plan(tuple(range(len(cols))), [requirements])
    assert len(asked) <= 3*len(cols)
    positive = [(i, d) for i, d in asked if allowed(i, d)]
    def stored(i, d):
        return not d or any(j == i and not d & ~x for j, x in positive)
    if result:
        assert probe(oracle_rows, cols, requirements, stored) is not None
    return result


def check_masks():
    R = Random(415)
    count = yes = 0
    for n in range(1, 7):
        for _ in range(1200):
            m = R.randrange(1, 8)
            cols = tuple((R.randrange(1 << n) for _ in range(m)))
            Q = tuple((R.randrange(1 << n) for _ in range(R.randrange(4))))
            al = [tuple((R.randrange(1 << n) for _ in range(R.randrange(1, 4)))) for i in range(m)]
            L = lambda i, d: any((not d & ~x for x in al[i]))
            t = probe(n, cols, Q, L)
            u = recognize(n, cols, Q, L)[0]
            assert (t is None) == (u is None), (n, cols, Q, t, u)
            assert direct(n, cols, Q, L) == (u is not None), (n, cols, Q, u)
            count += 1
            yes += t is not None
    print('Direct three-query-per-column bound, stored replies and bit minimization:', count, 'YES', yes, 'PASS')


# An independent flat representation of the search graphs. A bit is one row.
G = namedtuple('G', 'b r h', defaults=((), (), 0))

def edges(g):
    return ((g.h,) if g.h else ()) + g.b + g.r

def total(es):
    return reduce(or_, es, 0)

def grow(g, u):
    for _ in edges(g):
        for a in edges(g):
            if a & u:
                u |= a
    return u

def clean(g):
    for _ in edges(g):
        g = G(tuple((x for x in g.b if grow(g, x) != x)), tuple((x for x in g.r if grow(g, x) != x)), g.h)
    return g

def play(g, x):
    if x not in g.b:
        return g
    d = grow(g, x) ^ x
    return clean(G(tuple((s for s in g.b if s != x)), g.r if not d or d in g.r else (d,) + g.r, g.h))

def batch(g, q):
    return reduce(play, q, g)

def maxs(b):
    return tuple((x for x in b if not any((y != x and x & y == x for y in b))))

def skeleton(g, a):
    b = maxs(g.b)
    u = total(edges(g))
    return G(b, tuple((x for x in g.r if x ^ u not in b)) if a else ())

def rows(g):
    u = total(edges(g))
    return tuple((1 << i for i in range(u.bit_length()) if 1 << i & u))

def inc(b, x):
    return tuple((z for z in b if x & z))

@lru_cache(None)
def feasible(g):
    return any((feasible(play(g, x)) for x in g.b)) if g.b else not g.r

def safe(g, x):
    q = inc(g.b, x)
    d = inc(g.r, x)
    for y in rows(g):
        b = inc(g.b, y)
        r = inc(g.r, y)
        if set(b) <= set(q) and set(r) <= set(d) and (b != q or r != d):
            return False
    for order in permutations(q):
        z = batch(g, order)
        if x & total(edges(z)) or not feasible(z):
            return False
    return True

def candidates(g, a=True):
    m = skeleton(g, a)
    xs = rows(m)
    choices = []
    for x in xs:
        q = inc(m.b, x)
        if q and all((not set() < set(inc(m.b, y)) < set(q) for y in xs)) and safe(m, x) and (q not in choices):
            choices.append(q)
    return choices

def parts(g):
    return [G(tuple((x for x in g.b if x & u)), tuple((x for x in g.r if x & u)), g.h if u & g.h else 0) for u in sorted(set((grow(g, x) for x in edges(g))))]

def trials(g, active=True):
    if any((x & y and x & ~y and y & ~x for x in g.r for y in g.r)):
        return []
    return [parts(batch(g, q)) for q in candidates(g, active)]

def deg(g):
    m = skeleton(g, False)
    ps = set((inc(m.b, x) for x in rows(m)))
    co = {tuple((i for i in m.b if i != s)) for s in m.b}
    return co <= ps <= co | {m.b}

def check(b, initial, x=None, following=None):
    g = G(b)
    assert candidates(g) == [(i,) for i in initial], (g, candidates(g))
    if x:
        assert candidates(play(g, x)) == [(i,) for i in following], (g, x, candidates(play(g, x)))
    return g

def run(g, active=True):
    count = 1
    for q in trials(g, active):
        for z in q:
            (y, c) = run(z, active)
            count += c
            if not y:
                break
        else:
            return (True, count)
    return (False, count)


def check_search():
    tiny = check((7, 10, 12), [7], 7, [10, 12])
    assert play(tiny, 7) == G((10, 12), (8,))
    for x in [10, 12]:
        assert batch(tiny, [7, x]) == G()
    assert play(check((7, 14, 10, 12), [7, 14]), 7) == play(tiny, 7)
    for (b, x, c) in [((3, 13, 23), 23, [3, 13]), ((15, 6, 12), 15, [6, 12])]:
        assert candidates(play(G(b), x)) == [(i,) for i in c]
    assert play(G((3, 6)), 3) == G()
    five = check((29, 3, 6, 12), [29], 29, [3, 12])
    six = check((59, 7, 14, 28), [59], 59, [7, 28])
    assert all((not deg(z) for z in [five, six, play(five, 29), play(six, 59)]))
    assert play(six, 59) == G((7, 14, 28), (4,))
    assert parts(batch(six, [59, 7])) == [G((14, 28), (24, 4))]
    assert parts(batch(six, [59, 28])) == [G((7, 14), (3, 4))]
    for x in [7, 28]:
        assert batch(six, [59, x, 14]) == G()
    split = check((15, 126, 6, 12, 48, 96), [15, 126])
    assert parts(play(split, 15)) == [check((6, 12), [6, 12]), check((48, 96), [48, 96])]
    star = check((3, 5, 9, 1), [3, 5, 9])
    for x in [3, 5, 9]:
        assert not candidates(play(star, x))
    s = skeleton(play(star, 3), True)
    assert candidates(play(star, 3), False) == [(5,), (9,)] and safe(s, 1)
    assert batch(s, [5, 9]) == batch(s, [9, 5]) == G()
    stuck = G((3, 9, 12), (7,))
    assert not feasible(stuck)
    for b in [(3, 9, 12, 24, 15), (3, 9, 12, 56, 47, 31)]:
        assert deg(G(b)) and maxs(b) == b[3:]
        for q in permutations(b[3:]):
            assert batch(G(b), q) == stuck
    print('Finite mask assertions PASS')
    for red in (True, False):
        r = (7,) if red else ()
        seed = stuck if red else G((3, 5, 10, 12))
        layer = G((63, 96, 192), r, 15)
        middle = G((63, 96), (63,) + r, 15)
        exposed = G((), r, 15)
        assert not trials(seed)
        assert trials(layer) == [[exposed, G((96, 192), (192,))], [middle]], trials(layer)
        assert trials(middle) == [[exposed]], trials(middle)
    cap = G((24, 15), (), 15)
    assert candidates(cap) == [(15,), (24,)] and deg(cap)
    for q in [(24,), (24, 15), (15, 24)]:
        assert parts(batch(cap, q)) == [G((), (7,), 15)]
    print('Layer transitions PASS')
    observations = {False: [], True: []}
    for k in range(9):
        b = [3, 9, 12]
        h = [3, 5, 10, 12]
        for j in range(k):
            x = 4 + 4 * j
            new = [(1 << x + 2) - 1, 6 << x, 12 << x]
            b += new
            h += new
        n = 5 + 4 * k
        s = (1 << n) - 1
        for q in [(s ^ 7,), (s ^ 7, s >> 1), (s >> 1, s ^ 7)]:
            assert batch(G(tuple(b) + (s ^ 7, s >> 1)), q) == G(tuple(b), (7,))
        for g in [G(tuple(h)), G(tuple(b), (7,))]:
            assert run(g) == (False, 3 * 2 ** k - 2), (k, g, run(g))
        if k <= 4:
            for red, graph in [(False, G(tuple(h))), (True, G(tuple(b), (7,)))]:
                full = tower(k, red)[1]
                assert tuple(full[:-2] if red else full) == graph.b
                for active in (True, False):
                    mode = "active" if active else "ordinary"
                    observed = run(graph, active)
                    assert observed == general(graph.b, graph.r, mode=mode), (mode, k, graph)
                    assert not observed[0] and observed[1] >= 2**k
                    if active:
                        assert observed[1] == 3*2**k-2
                    else:
                        observations[red].append(observed[1])
                        if k <= 1:
                            assert observed[1] == ((5, 20) if red else (1, 5))[k]
    print("Ordinary calls k=0..4, negative family", observations[False],
          "failed K trial", observations[True])
    print('Full retries vs reference, both lists and both seeds, k=0..4 PASS')
    print('Expanded undirected masks for both seeds and both cap orders, k=0..8 PASS')


def check_orders():
    """Compare the two-span test to arbitrary unions of two rank intervals."""
    cases = 0
    for n in range(9):
        for rank in itertools.product(range(3), repeat=n) if n < 6 else [tuple(range(n))]:
            choices = sorted(set(rank))
            intervals = {0}
            for lo in choices:
                for hi in choices:
                    intervals.add(sum(1 << i for i, v in enumerate(rank) if lo <= v <= hi))
            accepted = {a | b for a in intervals for b in intervals}
            for bits in range(1 << n):
                def span(rows):
                    points = [v for i, v in enumerate(rank) if rows & (1 << i)]
                    top = max(points, default=-1) + 1
                    bottom = min(points, default=top)
                    mask = sum(1 << i for i, v in enumerate(rank) if bottom <= v < top)
                    return mask, n + 2 * len(points)

                outer, first = span(bits)
                holes = outer & ~bits
                inner, second = span(holes)
                assert first + second + n <= 7 * n
                assert (inner == holes) == (bits in accepted), (rank, bits)
                cases += 1
    print("Two-run orders including ties:", cases, "PASS")


if __name__ == "__main__":
    check_colour_writer()
    check_hierarchy()
    check_buckets()
    check_projection()
    check_orders()
    check_search()
    check_masks()
    check_budgets()
