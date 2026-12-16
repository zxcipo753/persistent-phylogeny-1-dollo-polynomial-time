"""Cross-check the sparse and dynamic primitives with direct set computations."""
from itertools import combinations, product
from random import Random


def overlap(a, b):
    return bool(a & b and a & ~b and b & ~a)


def inspect(t):
    if not t:
        return 0, set(), 0
    if isinstance(t, int):
        return t, {t}, 1
    if len(t) == 1:
        a, family, w = inspect(t[0])
        assert a and a not in family
        return a, family | {a}, w + 1
    a, x, u = inspect(t[0])
    b, y, v = inspect(t[1])
    assert a and b and not a & b
    return a | b, x | y, u + v


def cat(a, b):
    return (a, b) if a and b else a or b


def seal(result):
    rest, chosen, placed = result[:3]
    return cat(rest, chosen if placed else (chosen,))


def walk(t, m, z):
    if isinstance(t, int):
        if t & m:
            return None, t, z == 1, True, 1, 1, 8
        return t, None, False, True, 1, 0, 8
    a = walk(t[0], m, z)
    if len(t) == 2:
        b = walk(t[1], m, z)
        return (cat(a[0], b[0]), cat(a[1], b[1]), a[2] or b[2], a[3] and b[3],
                a[4]+b[4], a[5]+b[5], a[6]+b[6]+14)
    _, _, _, ok, size, hits, w = a
    if not hits:
        return t, None, False, ok, size, 0, w+16
    if hits == size:
        return None, t, hits == z, ok, size, hits, w+16
    return (seal(a),), None, True, ok and hits == z, size, hits, w+16


def check_owners(t, ground, family, weight):
    """Label every top-level subtree with the address of one leaf."""
    def anchor(tree):
        if isinstance(tree, int):
            return tree, 2
        a, c = anchor(tree[0])
        if len(tree) == 1:
            return a, c+2
        b, d = anchor(tree[1])
        return a or b, c+d+4

    def paint(tree, i):
        if isinstance(tree, int):
            assert tree not in table
            table[tree] = i
            return 5
        if len(tree) == 1:
            return paint(tree[0], i)+2
        return paint(tree[0], i)+paint(tree[1], i)+4

    def assign(tree):
        if isinstance(tree, int) or len(tree) == 1:
            i, c = anchor(tree)
            return c+paint(tree, i)+2
        return assign(tree[0])+assign(tree[1])+4

    table = {}
    work = assign(t)
    assert work <= 20*weight+1
    assert sum(table) == ground
    children = {sum(x for x, j in table.items() if j == i) for i in table.values()}
    assert all(i & x for i, x in ((i, sum(y for y, j in table.items() if j == i))
                                  for i in table.values()))
    assert children == {a for a in family if not any(a != b and a & b == a for b in family)}


def check_hierarchy():
    count = rejected = duplicate = owner_checks = 0
    for n in range(1, 6):
        full = (1 << n)-1
        leaf = None
        for i in reversed(range(n)):
            leaf = cat(1 << i, leaf)
        for seq in product(range(1, full+1), repeat=3):
            t = leaf
            cost = 1+6*n
            for m in seq:
                _, before, w = inspect(t)
                r = walk(t, m, bin(m).count("1"))
                assert r[4:6] == (n, bin(m).count("1"))
                assert r[6] <= 32*w+1
                cost += r[6]+2+5*n+5+2
                assert r[3] == (not any(overlap(m, x) for x in before)), (t, m, r)
                if not r[3]:
                    rejected += 1
                    break
                t = seal(r)
                ground, after, u = inspect(t)
                assert ground == full and after == before | {m}
                assert u == len(after) <= 2*n-1
                check_owners(t, ground, after, u)
                owner_checks += 1
                if m in before:
                    duplicate += 1
                    assert u == w
            else:
                cost += 1
            assert cost <= 2+6*n+len(seq)*(10+69*n)
            count += 1
    print("Hierarchy triples:", count, "rejections", rejected, "duplicates", duplicate, "ownership checks", owner_checks, "PASS")


def component_rows(d, edges):
    graph = [[] for _ in range(d)]
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)
    components = []
    unseen = set(range(d))
    while unseen:
        todo = [min(unseen)]
        unseen.remove(todo[0])
        seen = set()
        while todo:
            a = todo.pop()
            seen.add(a)
            for b in graph[a]:
                if b in unseen:
                    unseen.remove(b)
                    todo.append(b)
        components.append(seen)
    return components


def trim(lo, hi, es):
    new = []
    leading = depth = 0
    for tag, delta, gap in es:
        if tag < lo:
            depth += delta
        if lo <= tag < hi:
            new.append([tag, delta, 0])
        if not depth:
            if new:
                new[-1][2] += gap
            else:
                leading += gap
    return leading, new


def sweep(i, es, lead):
    depth = 0
    for tag, delta, gap in es:
        if tag < i:
            depth += delta
        assert depth >= 0
        if not depth:
            lead += gap
    assert not depth
    return lead


def check_endpoints(d, labels, traverse=True):
    k = len(labels)
    starts = [[] for _ in range(d)]
    ends = [[] for _ in range(d)]
    furthest = [None]*d
    edges = []
    sets = []
    expected = [d]
    covered = set()
    for j, label in enumerate(labels):
        s = set()
        for a, b in label:
            starts[a].append((j, 1, 0))
            ends[b].append((j, -1, 0))
            s.update(range(a, b+1))
            if furthest[a] is None or b > furthest[a][0]:
                furthest[a] = b, j
        edges.append((label[0][0], label[1][0], j))
        sets.append(s)
        covered |= s
        expected.append(d-len(covered))
    raw = []
    far = None
    for x in range(d):
        raw.extend(starts[x])
        raw.append((k, 0, 1))
        raw.extend(ends[x])
        if furthest[x] and (not far or far[0] < furthest[x][0]):
            far = furthest[x]
        if far and far[0] > x:
            edges.append((x, x+1, far[1]))
    assert len(edges) <= d+k
    assert all(x in sets[j] and y in sets[j] for x, y, j in edges)
    sparse = component_rows(d, ((a, b) for a, b, _ in edges))
    dense = component_rows(d, (edge for s in sets for edge in combinations(s, 2)))
    assert dense == sparse
    if traverse and labels:
        adj = [[] for _ in range(d)]
        for x, y, j in reversed(edges):
            adj[y].insert(0, (x, j))
            adj[x].insert(0, (y, j))
        start = labels[0][0][0]
        seen = {start}
        todo = adj[start][:]
        order = [labels[0]]
        covered_by_order = set(sets[0])
        work = 2
        fuel = 2*(d+k)
        reserve = sum(len(adj[y]) for y in range(d) if y not in seen)
        while todo:
            assert len(todo)+reserve <= fuel
            fuel -= 1
            x, i = todo.pop(0)
            if x in seen:
                work += 6
                continue
            seen.add(x)
            assert x in sets[i] and covered_by_order & sets[i]
            order.append(labels[i])
            covered_by_order.update(sets[i])
            reserve -= len(adj[x])
            todo[:0] = adj[x]
            work += 13+5*len(adj[x])
        assert seen == covered_by_order == next(s for s in dense if start in s)
        assert len(order) <= 1+2*(d+k)
        explore = (3+27*k+14*d)+(1+14*len(edges))+work+2*d+2*k+10
        assert explore <= 16+66*d+79*k
        prefix = check_endpoints(d, order, traverse=False)
        assert explore+prefix+2 <= 1198+2378*d+2351*k
    assert len(raw) == 4*k+d
    g, es = trim(0, k, raw)
    assert len(es) == 4*k
    for i in range(k+1):
        assert sweep(i, raw, 0) == sweep(i, es, g) == expected[i]
    lo, hi = 0, k
    work = 1
    result = None
    if k:
        work += len(es)
        if sweep(k, es, g) <= 1:
            while hi-lo > 1:
                mid = (lo+hi)//2
                work += 1+2*len(es)
                if sweep(mid, es, g) <= 1:
                    hi = mid
                else:
                    lo = mid
                h, es = trim(lo, hi, es)
                g += h
                assert len(es) == 4*(hi-lo)
                assert all(sweep(i, es, g) == expected[i] for i in range(lo, hi+1))
            result = lo
            work += 1
    assert work <= 1+31*k
    assert result == next((i for i in range(k) if expected[i+1] <= 1), None)
    ops = 2*(1+15*k)+2*k+12*d+28*len(raw)+32*work+10
    assert ops <= 44+40*d+1136*k
    return ops


def check_buckets():
    rng = Random(693)
    check_endpoints(0, [])
    for _ in range(5000):
        d = rng.randrange(1, 26)
        def interval():
            a = rng.randrange(d)
            return a, rng.randrange(a, d)
        labels = []
        for _ in range(rng.randrange(21)):
            a = interval()
            label = (a, a if rng.randrange(4) == 0 else interval())
            labels.append(rng.choice(labels) if labels and not rng.randrange(4) else label)
        check_endpoints(d, labels)
    print("Sparse components, discovery order and endpoint buckets, every prefix:", 5001, "PASS")


def check_colour_writer():
    """Exercise the dense writer and the specified forward witnesses.

    Exhausting the source colour vectors does not exhaust arbitrary target
    certificates. The reverse direction needs the mathematical reduction.
    """
    arms = (3, 5, 9)
    losses = ((12, 8, 4), (8, 10, 2), (4, 2, 6))
    graphs = tested = 0
    for v in range(6):
        pairs = list(combinations(range(v), 2))
        if v < 5:
            family = (list(es) for k in range(len(pairs)+1) for es in combinations(pairs, k))
        else:
            family = [pairs, [(0, i) for i in range(1, 5)], [(i, (i+1) % 5) for i in range(5)]]
        for edges in family:
            for b in (2, 3, 5):
                d = b-1
                e = len(edges)
                rows = [(0, i, x) for i in range(v) for x in range(4)]
                ports = list(product(range(e), range(3)))
                aux = [None]+list(product(range(2), range(d)))
                rows += [(1, p, x) for p in ports for x in aux]
                cols = list(product(ports, range(2), range(2)))
                assert len(rows) == 4*v+3*e*(2*d+1) and len(cols) == 12*e

                def pixel(r, c):
                    layer, loc, x = r
                    (j, a), side, kind = c
                    if layer != kind:
                        return False
                    if not kind:
                        return loc == edges[j][side] and (x == 0 or x == a+1)
                    return loc == (j, a) and (x is None or x[0] == side)

                matrix = [sum(1 << t for t, r in enumerate(rows) if pixel(r, c)) for c in cols]
                graph = [(i, j) for i, c in enumerate(cols) for j, z in enumerate(cols)
                         if c[:2] == z[:2] and c[2] != z[2]]
                assert graph == [(i, i ^ 1) for i in range(len(cols))]
                assert all(matrix.count(s) <= 4 for s in set(matrix))
                if b == 2:
                    assert all(bin(s).count("1") == 2 for s in matrix)
                total = 326+151*v+778*e+1584*v*e+6228*e*e+d*(80+192*e+2376*e*e)
                assert total <= (8192+4096*d)*(v+e+1)**2
                checked_laminar = False
                for colouring in product(range(3), repeat=v):
                    witness = []
                    for (j, a), side, kind in cols:
                        if not kind:
                            vertex = edges[j][side]
                            witness.append(losses[colouring[vertex]][a] << (4*vertex))
                        else:
                            heavy = int(colouring[edges[j][0]] == a)
                            off = 4*v+(3*j+a)*(2*d+1)+1+(1-side)*d
                            witness.append(((1 << d)-1) << off if heavy == side else 0)
                    assert all(not s & w for s, w in zip(matrix, witness))
                    sizes = [bin(w).count('1') for w in witness]
                    accept = all(sizes[i]+sizes[j] <= b for i, j in graph)
                    assert accept == all(colouring[x] != colouring[y] for x, y in edges)
                    if accept or not checked_laminar:
                        events = set(witness) | {s | w for s, w in zip(matrix, witness)}
                        assert not any(overlap(x, y) for x, y in combinations(events, 2))
                        checked_laminar = True
                    tested += 1
                graphs += 1
    print("Degree-four writer and forward assignments:", graphs, "instances", tested, "assignments PASS")


def check_projection():
    """Exhaust short masks, including reversed or overlapping runs.
    The owner tests include missing children and nonconsecutive siblings.
    """
    def prefix(bits):
        p = [0]
        for x in bits:
            p.append(p[-1] + int(x))
        return p

    def project(p, label):
        out = [(p[a], p[b+1]-1) for a, b in label if p[a] < p[b+1]]
        return (out[0], out[-1]) if out else None

    def points(label):
        if not label:
            return set()
        return {x for a, b in label for x in range(a, b+1)}

    def intersects(p, label):
        return any(p[a] < p[b+1] for a, b in label)

    def outside(p, label):
        (a, b), (c, d) = label
        return (p[0] < p[min(a, c)] or p[max(b, d)+1] < p[-1] or
                p[b+1] < p[c] or p[d+1] < p[a])

    cases = owners = multiple = 0
    for n in range(8):
        runs = [(a, b) for a in range(n) for b in range(a, n)]
        labels = [(label, points(label)) for label in product(runs, repeat=2)]
        for bits in product((False, True), repeat=n):
            p = prefix(bits)
            q = prefix(not x for x in bits)
            marked = {i for i, x in enumerate(bits) if x}
            for label, s in labels:
                hit = intersects(p, label) and outside(p, label) and intersects(q, label)
                assert hit == bool(marked & s and marked - s and s - marked)
                projected = project(p, label)
                assert points(projected) == {p[i] for i in s & marked}
                if projected:
                    assert all(0 <= a <= b < p[n] for a, b in projected)
                cases += 1
    rng = Random(1117)
    for n in range(6):
        for f in product(range(-1, min(3, n)), repeat=n):
            reps, seen = [], set()
            for x, i in enumerate(f):
                if i >= 0 and i not in seen:
                    seen.add(i)
                    reps.append(x)
            p = prefix(x in reps for x in range(n))
            cells = [{x for x in range(n) if f[x] == i} for i in sorted(seen)]
            assert sorted(min(cell) for cell in cells) == reps
            assert p[-1] == len(cells)
            runs = [(a, b) for a in range(n) for b in range(a, n)]
            converted = []
            for label in product(runs, repeat=2):
                s = points(label)
                z = project(p, label)
                if z:
                    converted.append(z)
                touched = [c for c in cells if c & s]
                if len(touched) < 2 or any(s & c and s - c and c - s for c in cells):
                    continue
                assert points(z) == {p[min(c)] for c in touched}
                assert all((p[min(c)] in points(z)) == (x in s) for c in cells for x in c)
                multiple += 1
            check_endpoints(p[-1], rng.sample(converted, min(len(converted), 8)))
            owners += 1
    print("Interval crossing and projection:", cases, "labels and masks,", owners,
          "owner arrays,", multiple, "compatible multi-child cases PASS")
